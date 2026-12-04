import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3`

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

def rootR114 : Nat := 0x2000000000000000000000000041000000000000000000000000000
def rootB114 : Nat := 0x3e820000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 95
(br 117
(br 91
(br 131
(br 118
(br 92
(k 6 9 0x131a9c94456a69722a274a9d368227d2b4ce0a8f0da569524b9ec4ba8c24a9d47a6c86a5a43d2d0e681d064a0f23ed0436ac62a4ee328b)
(br 134
(k 7 12 0xd246925a9944b50e65392534ab40e727cf32529d3a29d5a1f42354e5954c444c4f24753146835cdc5f29d5a21c8d2628ea7498ac2aca928532ac43e93746827ca7a5cc44d93f4942b049388799881c9d332f9034ac5650a60a6c3face6e12b4290e7308d98a8d4e564874754d4ee4aa1)
(k 8 14 0x1febd14ec123a1c4a788a7423d520f3112825113709f39d56622c2631ce511e418ce64fd5622714ec9423d6a1f4428732ccfa8f5496130654d4e714ec6445516455258188abfc8f274c62a697a561c4a798c4443a6e388874dc8f50692077371c663151419b83ba9c64aa95347a6325398a2c444c5419bc549bc644f91e1c53b2559ab45a89686395a669ba4a9b478a094f1907131c741fd663dcc7254e86328dfe03ad24fa2aab0cde121c4599034cd4331aa73729e63150714dcc64de6218249d4b4298c75a4c749993e599371c4a7a9c6443856cc72fa68e74dd459d93ba9c94e6a1)))
(br 130
(k 8 16 0x2428b10a48502486d67326e47676a327e23656d308d236bd28a48a760227ea310ab30f651a9d424ad2d4652725aa2a6e3794f1d7493729c9d1522053ae91d242a84fa0f6378c6851747492242af4194634591b4852737a742e9d234cde429f5734113f3d8712a5161176b39ce60e78ea5f454b454c6d3f51874cbd271454591f2b69ad41723ea74c621a404e9465454351a3e972a90b9434a69121a5ca14f6123154d88522286a32a911a3e97a588bd5cc5516304b52c486aa442a8aa11163e93d5350ab92566f2929e89d809d22149d5cd64e733)
(br 136
(k 8 13 0x2c43aa3ab51f48c9414ce028d08b29d624cd0946ab454d7a27c9b28d533e8496a67d8c8bd808b1266506a6bd74a041d2755a8e92b54d999091d2b538856ccc96ad6021f4ad92a3c4cce250ca37794e2667129c424a7399a7555694125ab515a5ecce025048494f4328ca6a5a5eccdd2ff28a4ae021465f3e8d340c8c9cd4e25d271170311d2034597a5651662939cd6a0d2554c6ad0739d8791c4c6e98493b2f474a034d9992f0b31ce968192c8197a554b31f68e7398c399661f439cbc398c69fb0cec5994b398ad0b5349c69a5ed4e4a9d26622c7325652e7779079a5a7f3353899d1d5309fa5cee4b0d)
(k 8 12 0x1434d102478c54e98cbd09ba14c13197a7d2324dc7162c243898a07362a05424e8a328440a7c9d9d89f5ec9493a1214639b14e9908a1314ad8a91526721277090b92b6422e4698e6ad8ad05624cd151554f477d35424558b0964909131998a69ac4089f3e98e131514e99c857a15b319f4b509d284c70929e3aff05c8e27304e9cd732111a18cb356c5429c8b2ce770d589192427d050c551939ccc1cd424f4e30909f2849d9dc95921cc29e32a48a7988b43e98a508a184a4a630fa5098a30451a06715aa4a758e828e9627d0b211024cdff1510a62c749989d26e061c4b91f5461229d59c957ae7))))
(br 119
(br 136
(k 8 13 0xe9232a0ab491c344b5454c4e2b523695a9c0b273a192b74c245884d9e4815a89f13653b04b53e9234ad2f29c53656978692c662b52ca4add30925ea989f4be07254e89d25c45ac55a4ac25e56e94045a88da8a7313eff3ecc49189f26e07255e9043e895a62b52574114787c94e608d24487a75d2424e9435253e8912128d569ce864c42ad224d93b25136b59183889d2f54e50cfa73246465254c50d9f9313a6564ac633ea6e0625e84a4481a367d5995ca093a7f88195387a74a99f64a0fb535163248ca1a57093fdd209fa764a5ac8e1b1d)
(k 8 12 0x3d445c7455a3b2503ea6e4a22c45937338ec0c2458a4652550c24435621ea2f4fa8cc0c549821373358c347a9313ea1b09948999525aa4224b234cd4258c34434a18dc244b93a4690a50d25489622ad43038eb3c4cc98ad57a28c5be6673909232672986933266bd2672905098a914c47d468ad58d062a2f49ea42c9236485934d22a8d91599d042c4bd175720e28d2458a1634386ca61240c9b1928516a538a7a4a849ba670d10938a9a1f4a742b14a094e848a999ba63aff))
(br 128
(br 136
(k 8 12 0x2b6632313a56cac59e4697a565e95b410754e814e4654e1f474fd7a2bc9440e7e4fd538da76274aaaf457d3ad340e4e2f486c0cd395a9c51d4524697a4e4312ba69653ac308723440a768a25f5925f454c486184710e6819e536b517a569524e89d2c84fd1a5eaa48691ead1617b94593a74d62d45a94d54a345593e4d855cfd22bd1224791622d0aad0857b94593a76b6234bd11a5eaa41cd0d42ab49b116618e739a765733)
(k 8 13 0x85ada571b2b698c548da4699a57091099ba362769f03890b318dd4c46d4e5a94984d942ab3b4dd2b53a66236134d7f90912242a5e918ada46832573af416b2f186968a70794eb0e574d8792b0df2f08162c962a055a2ce659ab4a282829b9466273a69372a52792a74534ada0a345a891a0834a749192af636f92565364646495c3d27146698509bd671ba082764e2748d95b4d4e4ad274bc23da71b48d6a21a7525a86a4495a3443e564dd2b8d8b924e9197a75861524e98c4e9aca69cc4e89d4794509f399525546922431424893a0e44fe37415496445846aa446a8439a7491959bc91a2a9b027dff154869a0e6b99787fa5e8b09146cdd2b8d92b86a166705))
(br 116
(br 127
(k 7 11 0x7bab67d29c81941a18c34ce47052461872748d2b137338287d30cb50c33691a3ea9c3e986b994c342d4c34cc99d0c5a98699cace24c4a088b5ad0cc325733ad84891a94d0d3153c447bab60e6a926e660e69d0714daf439ac4a093750666a9458504ea46aa43dd2eb1619334dd4f1d25e91a660e25cc8d1da1899c766e2f5054453333e5709)
(k 8 12 0x2a42361a84ac40a19294f1d8784a64b0f7b85092513b375e94906b1c4e73758c8e12cf13a0e69d92839d0c4e95aab8782ba66710755a8574cd3a15d335ec949487393a9e062671909b9997c5aa662d499a7662276327128613a7330e4e1568d2328199a9c23d6a1029b5e899a6c598e74b4ec95ef11133a2a52a49095c8c34cc5454513b4d2695112f453eaab099b8618a758ca41b5631527719267231411525cb0c5c9424ec24fe99cbe064ad2f12258d24a1c7497a521f5721051d2e47d9bd040e27d94a1a1ce6eb50399c4b9a1a564766f090e669a52a7878478e66189d99d15290b1398735a8b161d6c3e96a5ae66598b112246aa587371862529127666b910d6998627c40a743e8c336a3a9139a9e4f05))
(br 122
(k 8 11 0x4dc9bd04a4a6ec34940da2851b4d9bc2492937848b52925366f095890d424a1c0e52cf26e43c94c0e8240e4a40c91304b1206a708b2361e12938d0e06b51224c53a5084c4d29d192912860725678a90ea819c4a095213b0f40cc640e5281103389434bd0a2349b8e29729e9ab161c7424b239b925978a09a6a711f2593856a4b3702ad4d39dbd159bc6e1216645447a8325a1cbd2724629a92a849b50e2b37818a4c6ca99568dd6c5a855a46924244eb0ce34319e2ad5a2d58211e5d142468a74255a29d8a7313146902b5a6cde1ef9)
(br 134
(br 136
(k 6 8 0x13e54ccc9383aad4ad738a5ccdef2513b938514f29fbde6615c739ff1d23227e5982cce864ccff1362052739c0e56a7)
(br 130
(k 7 10 0x11b1da61cac21643330c313b3348850d0b335086d1d4206758ed348e9228558d2458876a84b1908c38d8b15445a9daa1a683b5428d2c5833709dd364e99861c6c8ea374d9b90334c53522c39582d4b2812063985954a4442922c111a244cab108ec6499c850aa1a1a9c2e890d0d4d3a894a43753e881a86a71434894358b0c58ccd0ab9)
(k 8 13 0x1434d9bc240e681a9c91a37099db9c262a7172c317309a1bfc1f53a1656a206a73051a29d095890330c5c8a781c243dd222e49d40c95ce4dc9b92b5386930d734d1862d4c32c4c19b89112246916b121281539330f258c24c35cd0dff29182a694d61840bfe66244a12125a986b1a48912c467a8450d34608a1a6bfe6e21462d3414743428ffa6a8414281b9cffa1895986592869a8108d6188d67ac54e1e4b52a41a4ca910652d6a281304679ee54502a192c749b90395885939379492115a5c944c110a40cf2b124e95a869a49c93a52c12c4739ee252857f97c4a60628460963495442851e2fcc460ca5ff37022d5b3128828a15821e432a149da35620e68523542a70989e562535421f582b9a1826f0332cc440e627910a3cab4a92e426c9f42b04a59ce39e76545598ea864aed)))
(br 130
(k 8 12 0x1da851b42054ec110aa90a2a34e61ac84d0d0225f1d47ad429d3e73911619370e681b9d2f848a8d0e3a40c5398684a66469cd229d12355839d3a7116a5f1ce46a3b371564088539a9e862c29d4de5e27e8506f29d226d0e73890a9d14e4de128d8da8497a6e50d1116b6140838ad4a94785196a4448154db44de922867f3d8d8489c4508a28510361061a673fad861a673f53c453a7d048e7f330d6479750a11e4f9ce4ce5e7111e5d2153a17561214619ce10a6b979ef491224292b37cccfab9)
(k 7 11 0x2769793727646c91379d95619291192a167c742ac9d2e6764dcb997bb41f53b24b236483e91acf095a764a2667d29e86e79487399e2ad4f43038a746092948b14a17387d23ca167c963a2344756a6194e9d2da4cccf9284da054e7d266ad88c0c2e64a8e9259488eaa44091eb5274519239288123cb0a767e7d2be2aea63b52559a4699ab622f7))))))))
(br 136
(br 85
(br 119
(k 6 11 0x2b45e9ec0ae8ec8e8e93874af5ee532ae22677a38c92b5ee8b0a1c3c9295b13a3c244a93a24f437fb44898ad818474e62447393d0dfe40492ab446ce681ba57aa7)
(br 137
(k 7 12 0x15a4a94e3bd1c928afa552127486a0687769a240c5891b0d53c9c234ed4a893bb55a13b0113a76a544eb448e24aad12a465253453b4312a5690343cc4b32e898d2c84d0c47903a1ccc2cc54d2e6240e67571da68c9c8289d2b61259d1d1210353d5d4707f769a32786b9c98a1a4347c9ce61928a2d5d5f08d4295b474594e4fcb307ba5c344dcc5daf7)
(k 8 13 0x4a93b03099d6dfe0879da66ff186f74187fa068d53868a130f0be4189d20ceeff131878bd235fea7a1850d7b0f40c26d7a5f552f792ba4274ed938c329c50d4f0f1a253c9c0d2ad23e6634456a9e86e781859c9c5685490ae74a9360b274a75073312a92c8c504c38d9313042e91a4c4d2ad15a549928f3a6664c448a3cb393d6def19186538a7a3a06125429470373820d5a4e91a1ec8f4d92514d53337b9331ce53d0dfe07f215624eb0c9090e2b53aed344215864c5da95186275cf25133298850aa48ab49d41885304ad10a9da1a9e4f0d098bde468d91b39c8da4a6188b4fe66f7ad8a940ca9931a5c3c2a5ef332324c55323b38ad1825e95a2f4b211b3311ad130d1e494a7344c386a1c5395a9d18668ace4f01)))
(br 97
(br 116
(k 7 10 0x3fc43c348290e21d027d093c34ffa690e8d1fe14f29868538e30524e7bd3486a3e8746ac43c88996a1a3dcff175053e87fd6d0123e7b9fe8346ad4939ee8f91f0977bd0c7bd4d0240c92bde5223e7128c80aa4aaa9e3628ca193147c3e90b4338a7c4c426893434f9464c54353a34b594582aa5febd)
(k 8 13 0x9d29a94c0c5888d4e8a69ed52ff1521ee714e88d21251a754e11b45535274ac7c174ed4a903102f74ec944ea525188ead495a751e2745491b5a93acf16a2a4fa286ed4a9434693b297b8939cc2356a8f12a48a8a49c5f50b3f3ea760b1915249e5a174815a843a9aa928c21d6a8f4692f47c87a5e25e3e0bb3393a3d3a46c1c65e4c4918fa8d7b01034d3a5494f3f29a3602fa354e9d031a5d0618d2a53ac452d197b9274ce0aa9a184bad44b882a354e2567f50c43afb274aac48fa4e2341fe5f469642e8aa1fe7b97cb234a569a49d1f43aa4f62d49d2671f3fc1128d12e815a8bea0d6327479470a781cfc9fc7d470d))
(br 103
(br 134
(k 8 14 0x1de734a90a7b5381cd4e954fb0439c9f2050a50d1b0d33f13e779cd0351a7427c7b538696884a9a5da28c43a3ca191e51b9c4c50a478fa9f14344d4e50d13689eebe247454ec1cd3b43113688a31ed4e29d1376cfcae2143e9ec769a2758e88121c3490e50d3e852fa8f0875360a7b99aa44f8e727d1e1d56147d4610ea925c44eee951524312a8e90e2a8d23ec7cf6b5266349ce4953309520d6a2d48f999a4ed3d8a1c9d2307ba1907331da8547d3ead1364a895c152d4cd161433f9368344da212a7b12a3a89554a3d6a15a7913350ce63da54329de69a154eb1)
(br 78
(k 7 11 0x7b9d4a5be44793f40d4725162ad0b1aa9090f73a93ea39889f0e65191c40cf72b93e8e9f64aef25e29dce4f873589254788fa4a8151b4427d5a13f73c0d4719146162d1a1a66162d14cc2c5a3430cb2528a28e7e27e87197b92b1629b3be124ad2f4253329e0ae9)
(k 8 14 0x44d0334ca90f23b54d54899c955a7b07d10169ad4d1938a19a6b58fa7c5184ce4a7d5494d3b4929f56a810fac91a2b124e2072715af78c92f8082f5ef2309fa18f7272032f778ad24e779eebd2c5d226c1a69f56c063e405191a28cd0c898b3bbe4a1eca38c9f480c7c5887bd0d1f5eba5021d292a3e89aa4b124a458fa68a548088cccd4312f133d880c7c4fc9da6b51d2144b11da849a6a2224511a66992ab51f4503dd2ab5689d2232b5968d10d2b51a207b549471934a62957681ece2b5266465daa93e83dcf72514658ba57b29202968e98e868a8cb50f799a3aa93e853be4ef2625ac044d93e518a353ba57a152f912a4790e34c734fad4699df091ef3356c6ca18952867d474b1988549f425d625488f5ac75a207b999338eaa429cef3dab495a6629c5ea2e86b1748b5276a334e02ff)))
(br 115
(k 8 14 0xb31079fc0d2307fab49d8087d2b6333323e4fd068390713b0115a4ec666611e4e899c05fe50e1a6921aed3184ec650107d3b662d116b0d3adc44a93a848a1cb447cc60e0e6409274cd434ebdd038c93308b99ab48fa4e9d808a740d1b47d2786d7c3b64e1f43ea76664ce0249e1b050a93e883a3d292764a2542a5ee7d27632c91da20c8b23c83a1d5a11e43bb44263e8994583a75a250d290f33128a346868f08b31ab61ab120e22c5abe5091db290ad3b4b57ca3c4385f1d686212ff0ad849db45afc1e6215e0fa7b23d524e88f56ccc4395a4ea9c5693aed8c8831cc81a1c7fa060f7458397c4cd0395a265160e8b1624f9524e9d5a213ec12b46896a7108fccdfe262a2ad51e870a72d451b4533a2a760214e51ad418ebead48414f3f51a7444e6249d1f10645ab4919ee8a122832147b9fa1e1a8d)
(br 79
(k 8 12 0x276d1096a0e762d438a744ec1e0ae90b529d3382c342b51623f3b53847a349d1353cab56af90ff1fe4ebbcfa23c9d9288b11e8d9f632c908741498a4a9d26292a665987b97d1493a624c6be49c93c9531a6a0b53838254eb5309d24a989d6a70724693a67058c8496670720f2720e8fa4f4723f2386bb429ce6838999c493a8699a0ca72741ccff3ebbe621f49d928488a72d662711558f92798c6c8fa662d53398bfe0220b273bcf747c1f6862b92715ba0bdca1d1ce71b1de5491214e9293149612ef3c8a722ce29d0f7a181e4e74340d4e1c493a3e8304dd54e3315a852ce22bcc415ed7433e8398fb4384bfdd2bd)
(br 127
(k 8 13 0x53906ad14f0d1033bd06e912e39906d110d77ca4868ef106b5748833bda2750ef5692b4c451531948739da35a216c469c5d21de6996c28a8d68c861a7b0a2a35a2515274b5d28f87793354d0374811cc22cd75a28d1de4aa741cd4e4cd0745ab6622072710677a0669ced3386a1c468fa1f5dec91063894e14e519f5de20ca7554ef568b54cc9995514e5acc6a6871319996a63808a71520e2b546a0c94aaa9b08d5aa8c9d96299a0641d31a9a1c7b87ba6e663be12267311f498a123ea352f5a98dd2bd)
(k 8 13 0x131262d13a50d1da569a274cbc9882869ba2bde4a42492bdcef7491b808af13341d16a91de83a02a31d280a5e5ebd11a5e9163e87ba2c549f63211e9128ca992b2412f49d31a2c1cef568819669dc1da22a7337489529d1f09529e4e96c1cef1da77c8e1a2349d22c26cef599527d12f4a95e1f5524ec9415259a3cfa4ec65924bc3ebbd0707b7789d83c948dab429cb58dc04818ef39899c6d522c493ccc939de83d4c83c0d3a49441553330d7032ce5e4251f16b01494ef91ba57a87)))))))
(br 116
(br 103
(br 130
(k 7 11 0x11d26e476870f26e4e87d0fa911c493d455210c8526e6f26d4221d2712746d0f3758ccc05db8cdc91a4f511378da4f01549372a44ac29cddfe9758b0c34e36276322844bac65612346a8448d2eb19bc244fc8c89da1ca44697b3516246987378d8468ec215825891b50d7a7310669a04469021cc834fa764ea7)
(k 8 12 0x4248a9493be1a135236ae8311b568872161a4ed24515a60976994e9a2b414d1a979acde12b10a930e022349b0a39bcd612bd0b187851a344648d40a744b93a4d91a7787f27430d339ba35eab186ca42864a53846aac5891a9d688c126e53a8487a4eb11335093358bbe1a11ac1266a126661ac50f7b8689228d26e91a849baf4afa6a435a6779353bc22d2ed39bac6131d1012030946846cb477839c6e6b09588c308d538a961c047794d26f3546c257a23446a74bd2c65227450952618a9123a4a85a2752624884794552252ab2a5a228d8250a345388d28e42bd186688c3344a7a9883106d130e5620d237792d12eabc8cabcdc4294e4b52f4345ac63aff))
(br 127
(br 94
(k 8 12 0x13750d6154423442d26364ce4610e9b23652b112787842bbd278d82d4c71f9a881102b91164b9a65a05192ec331c7caaacb1b43e630109f4194623673a986311b539cca5a8df62a646a9c93a748d94b5560e9b998a314f1b61c843de6e4c686274af2ac339ee9b1435593654a2e6610a94ac52121f315384b89f28cf246c845585f4dca3a6e469c5465387154cc44a51ab161c74a6aa27791d628a68a39aa349a28cef2669b24298a36d64d453956518b2ced0f98b148ebbcf221f31247010f22249a98428d2e5146c844d5464d92146a04c709)
(k 8 12 0x46d211372191b53c2490850d4e8d8dcd46293a0f729d230d46ca42069d4d91b548a1a6f3329d1b0526611a4ed7485a1868d0d333b899a0dee234c5266770a945bde6e3bca1b1419e868d53c741b4759a87d21527829050c23890580a356a0c690a1248509a0a35291225c4a1a448fa6e8d518a6a528d53810a779ba35571d628a6a350d04dca28d989710eb4528e7ba6eaba0c7423602a0c1552c313a46855a74ef23e46eaa8da0829c87b7c6e6a213234b481a662e4a7a1825d873729d1a09b20d22298f73377ca61a16a711272eceb2d1234d9b448d3654a4e9d107999530d026cb49b94f2948895c6d3584a360a1ec8b15246a0c20c9ba0826d051610649ce7492bf41689d424e9b9be8250e121b48d53c146891677ca47b94e1cca99b88b29e8677aac1453ad0d2e25e4e1454b9d55212b4b9c4949573746b0e3ab1))
(k 8 15 0x47cb11194081952f270539ba3562f70c6558319568523e14e4bd7d4d2ae6e8d58840d151b112588974085194e812c51b375ec244b61e20e732ccd38d8a727453c364e16a84d6c8dbec8ac1d49103a09035aa13370973891b4748d9b6925c9ee5e51c96c1c2d4fb424e269cbc20d6a0da81538b97dc9d3e4dc21e6f332925cbec8d97250d3a21c979bc26464a453c9c4dce659c6c3996649d3a13339c6d5222c87172973dcbc0e29d2e64e10ab328e939ce369f26ea8933172fb286216929bc256224efb80c8d7a29d331433b96747233030b12361323087ada6ea1851e871d48e124752953c3d5616a5ca7c5c90ea90a90e2b12e4fe970b18aa3228ca70711f5169f94e0de2ea6b6b3baa636122a312eb120258a66a991cdc538975a8a727d720eb59504a0c041966e86d455220c91a5ca758c9d8705)))
(br 96
(br 103
(k 8 16 0x46455e467fc34779cf031ee26a94c6455c76067f8245561bd43198284dd431d0852355613737a35430511d07f9852a32cc51a27c8b77894984bb4dac61b3310d948f51df0d588f524f010fa9b7c90112a40c6449caa4dc360aa71054366650cc623c40a9e2610d58a5486a7ca7418ff21a7788f8cc0d1621a40c4cff1ff4b40d4613782c647ca0b012522363a51d3714f2782c34e6b5232948b50a1899ea2ae06758e91340d9208393a6b010fa2b4a17b9355ac4df3250ff14655c051a1f50343440e3228e1a8d9490f43411e75558a32ad1b031424d8ab46bfe3ad111d7f925818a10f6a70e77c8e7819eea30a17c9ee9b1f249e0613650bde4aab8985387b5091f2153f270fa43d3316d99d5c539ef4342a6c26e6e4845593737a1a361aed)
(br 100
(k 8 13 0x25476a84578afa0b131cd423ed4622caf12ab31daa143cbc8ca0a44d05a2905146fb948f78d8af236a143c8c1f69512b253d482c65021db0f41c7d9333ee3305478b324b073ec8c9f7058da7c495f228c4f94251c660624a94c4cafa7628e53197d92524b1d051a04999ce768e87da0c660ee72663ea0a8e91d7684ac8449e43317d895285deff1273ddda779211db257d893c8493c947ca3b131feef508fb0db052067bc76321de8b3ecf910f42c75eaab)
(br 115
(k 7 13 0x7fc7505203351057d90580c9c36a3a4d4a19f68182c6420b1b7da02184851f24ce0a76c9c0c6ed4050544859c95ef3523a7cb162620627a5d82cd48ea0a476067da0632ab2428291356ac41cca38f921415f6031a8da31d838a11353090a81a2c56a0c82a9681a8c2e9121db317baae2641c8ea6b03146fb0ab286667dc16320fb90a33050a397cd6028d)
(k 8 14 0x12341cfb1274a93e256470d17224f3313751d364a6861b64ea7868246473511b99a35278089191b330baa72662054f271579994ef78c92346d19242598b9a6c9df6ab08d7da02286b926e8d8684cd1b0126693a86129a1ccd1b0d828d1286a78e8459de7dab49b898a1d2a2526520a94a55362872977c3562ff0a7569273fcad7d92321dea1278d9ff01039d1e3650c63485fe40c6320a8d9cc8dace4efb4f8a721ef50ad53c0462a4e818f789c947f8912364efb55be410eff4d9214355a06387a0afb07516638d4c4c4c6ff8ea0b070f257d433693142921107314690528e91a1c224852c6925c98e4f0d4f849d4309ba3c961efb246a38f99b87cc964e4a446cc44da6a93c95ef1328614e4c5297bd2d0328e9b85721ea7a1a15362533726f434683fa244f9627911e48512509b42aa149b890d16868d93c3556ed))))
(br 131
(br 115
(br 94
(k 6 11 0x14f01212809fead10124905474e240e4a2023fcc990cf47f973311019ea4a3fe622e6836d42a6c3fc21536519966242442c857256d0c8d9411ff318a838cc63a45602a90a7909258096517682c5)
(br 100
(k 7 13 0x59b1431a42142858c9f428541628c59081f5524f9424ed044ecee33331462550a23442a74a0a773d8c93d8abec2773d4a84ed541cd13afcf438c75425051d26e4ecee33091318a80e263afa863a20428682a9a3c42a7632ed04ed050e204509cc9d1424eb167725)
(k 8 12 0x2328524a7508540e329d0511d4e2b50d23a90a2827d344ba4c4e2a910a96a424648c974712428ca1667051418f850885a0c7d191431db884ce33414388aa4b472631d23292d04ea0a0ae6333382bb48ca6221b319d8a1849510e3315a9510a339873a89c5a223e8ea842770d8ed445a8871c44de1a855089bc550d56cc49b93a13b3f8e873152585464295156c349d9dc65da08590c348ac0410aa74ced64cd5176c660a8d25e0712b68aed8f8738d83fd1a859088d1a257e62ed262ad8a84c50a63121a9bfc1068d9886313141a355b3b8688da5b0d4548d8ed8a85c9ce427110d90a160ab1)))
(br 127
(br 94
(k 7 10 0x485152148b14354d365310e3ec98ad4854d88accd16d3090ab44fc069a4c63a13f159da0cb38b291b159d8b53b6a6212ef22a90d4cde2a4ef4fa8c8aa1214656ae228cad76c551d9889f2147da8c7d916ad90845a7c9e88da6c260263)
(k 8 14 0x2b4a12a52f29297a5aa0a63430eb1d1522854128275a1c7c414e61d505419514c54131c9c1a250a14ad1c4e641856c84f645434c7168c7495a6642c34ea46c96a822a4851c5da1df413b55b1511a428e249cef56c8499aa70d4388d46c1da851c4ad3989f41c54989de2628d76c36765250d2e49391a2e49569d845c90d34e92236428527a0f67327e925c9c60ab1146778a3628fa52531115a4c1442c86660c5a0a631509f26d0a51c85f60a1a4c54a48c71d04a86350a162b3176876a9a3be7a9504ad551a23a73388854dc8e9c4953187377a8410ea139846a3aa131890a3a6351b1612c9))
(k 8 13 0x23cbd424508e2214713e87d2f64a496369f14286837d2411b453da84b997893967012024ccfb5ccbd7a4bc4665efb64849e029d1f63e8e2b911e4cce2429021f6999c68eb11198d839c552127a4ec65f6c94fc144a8a9a569a23c96aaa82ac2416a6733884a88b38d0d275c84660b5364850552b95e9451258191959cdc939274288d2072756c3449d199987b18c8b89854c9454c56061533723d672f4388ea4b4523e8aa4ab926226ca999a4b0d2329284fe831914333c551e4745ec968a0ea829cc455528ca8c455529396327f438c98d732f21a173318a84e973411d48a85d1c48599a4f058c850a14989c63a49c50572bd92d4d3eed)))
(br 86
(br 118
(k 8 13 0xe3317fc544c4b12f5ce11ef96794707ccde6290cd44dcc6424f9339093e4ef2355c4c4dd4257c839881073798a428d679270a114371939ce6324e91b3d3e1312b8ef2311b2109f234e798a432755818dce48d27559fc3fe624dce68d58c349d91e212e74f99e154b91419b9cf0955c6445433c8781a4f317c8b10a4c8d6287172bd0d347b3e1244c2f62731485f610e9f26ecf13efb8ccbc439ce3e447c0c3dc359e044ae57afb24e91c353e0c2509fc39cf9988fb90a8250c9c7dc655725)
(br 124
(k 8 12 0x24737848877dcbc1ce5ebd2268aa1222b2f2033547909286fb589094957ae723e47c9ac565e43c84a1efb1f65396aa0c7c8f8a234c053a9f10143c23e6b135a93711e4693723e6b13849432028188f89c9c4e91e48cd64acf14e3ed0e1f72318a93952875e8512c48711651af5ce0fba3a3446a6b15167272021ce3e10efb9aaa53e28c9288f9a89aaa5471367c6c1f7278d927496263ec44c4c296f789c94939277d92789c6e6a2263d66f093ec629ef2591aac5e8b52831b80891a7c39ac451af451d4651ce71b24e4a8288c69f05739ac445af4e21625e9567353d0df6ff)
(k 7 12 0xb5061244599bc2427e024dd1b84af484ac440c8dbee3246c8dbec46d171384a0212397a3648c45cd627090fb42523a1c3562051d0636fb1139a91b090c54d5565c851ae65f015eb9c50df64c612909094cd4d8094314efb4068248414e739aa4f1b2134334c998ab21e829091b84bbc98c3562038d0df73111b7dc8428e97a87351a646d35f646ddf09135848a69cca37d8849f654d4e7328c8b8dc057aff)))
(br 81
(br 146
(k 8 14 0x1ee314df231525e93a4d4a98f91ba39ee9f26a5498a44deeab12f7da067b8a3bed033dd3e44d56ed2524d4a94f8849297d9ec5ea7e5e21281aae6ec92063b5f625309435011f276a52fb202a091d3e4eda6903436524057a771f276a52214815ea9e3e13b0913a5e95e2f44e97b0162be4346131d9b862c0476c35eec30815d8ef8a935464ef818d34b5094068e1925ec25010bd80be66e21a814749fbb42f6aa9bbe54e3e50d44deecf1191724251940d3b359d8ed4743b4e24250d26e9aa33034eca5862069d16a4e89d86ca45a9428489d286071d068a74a181bb440e862766af967876a843ed03a1a7440e3a76c6476847112fb4ecd5561424a93b0919e19e50a763303252769294ec81a12634ebed922047bae40c72f819ee71048902b94d881d0c81cd4e2fb08fd05234d842c7d039ac057ae7)
(br 141
(br 66
(k 7 12 0x8c9f6f73fc8090920253bedfebd040cde1a3edfe29cf71eefb4360ac31099b91d3fc86a030553894b45eecf26e048d260afb7bb2411709898469930941632097abe9d8cd053d2872125ea387522ebf351424d5293263282cfdf642490c161ae7)
(k 8 15 0x1053e43ed3ac92f430ccf4e868b3d36778c33258a2851b4d13a3d4c9255013451a30c80bfd8a5d11a3ee0a3459e4750561873bed924057a711f620ac39b877b3c315f2c3538c32acb3068cd4e24d51a9f3bdee4648ca0afb13782c35cf6f2027782034d46b3c27ccf46b2477a02bd849a26185e98b0109f7fbec324bd849863e5f66895e8e20a7caaccf18ac39b84a91a5eb3cc35388cb248c91aa134411ac984850d1df6689c5cf15156247015e98617b017f9010fb7fa0a30c80af5f277a3882b0c30df2579b81f4bd7cb0c7f8a1435194060a26f31263017cb3d4e3fcf921a17afb43693051de89c75ee26250a0a23b317cc4c82c649e91a2e57afb435cea9))
(k 8 13 0x2247113a9513af51f65ac04243057d8fb41632ed232466821ed133d51984884c65da2125260b477db24398ef7f876c4c535214bbed721f689be43b9de7dbfd8a113485f7051217d881214ef234c584bfe02bd09098d2e3b84f8bdb3a5c629de123b4c5819058c88ec0dea11b4d22a2448d25e3ebd416023fc2f52984d1c2f61290894c65da82a5df6c3044e0a80a12bb0c33b4d1a9a531508d8f9df03339011093462644dea80a328108e9da713d6068f22611af544e0677ca52e1deb5344468c677c24405a2234bd8495e6ecf04a53146c244697a17ab982c85f60cf2f662f94148520a5e9da849a3150bd2e5da688a13443eaf4fe1fc6899c9e8ea4b0e26367c0e2620a102b59ab3c57a344681fd3a48974468e671212859a91554af6024146789d6488acdd1b0913f5c93a1229d4692964bee32e7)))
(br 141
(br 66
(br 115
(k 7 11 0x558a9274ab8ccd4629431d12968bfc9a9624685554745cd6262349dabec98cc244d6121cc4eaac8d0714eb0e33051865b4e6142c92c50e13b35504ea5044858a5ccd5562aa92a74559633d94855453cd5414ec6450cf60a0e253cc429e42c5136b918a4fd474dc957afb21291850c263a484fb30e0b0d)
(k 8 14 0xb111af710f4e9522870f58bd430dea4de120ff273ddf6226f70f761bd63ac90b18e88ec4c5496250c35ee3448ec3491a6c68cd450b4c9bbbe1280b3c2e5f62a47d96687136539ee022842850e49e467bbec5250f0d58849d0efb039a84b3438f7196490d404698b314e73938a993d919cdeefb4f8f7142a74349394e4de670108b285334268f13135a3a4efb558a7424a114f0d1a7016789ebdc9ba4e5393d234a0a75ef191492b3372e522525630d61c145e98614ec3135958d39eac5a2284c92c5410b945ca44d8a4a84e669c142acb14588750c2417b494fa0b27162263532ad7a2a4c523446c2462c850561a9df61565334c7da3b270a639a9dde3dc24efb55c144c53db584f94755bec54ce6a7aaaf602ff))
(k 8 12 0x12f1ee93aac438e65993e0deb355be4509522a5661273de33054f90547556c911f8a88abe48cc166e2322d49d80c1427602f993b0c30e2a34d52152399870516a34e02f99b8405a640587050b580a4af99384dc86a92a6589cdeecf0d3548a980868a02737b82c5a2809ccd31565889f5a93ac393bfc5590554846992a12c4a9898ab21a2c62a1f4899750d54a2c8c9f686a4b5329846a575f1fe23292a7d921921c53f5f25d0c2dec9454f9163057da1a92d4ce62350d1f64761a92aac20b2b93a7586e7))
(k 8 11 0x40d011134764eab087bed039793749d56ed0f993a1e284a90735091354876aa566870a9399669f97b2416b5715727818192a0a758b1f1014e957277c8b924e4d52781a75dac30a9819137b992142f714303152693263a2a4a1226f77691540c54e4e7bc4c9ba3f017cb3c3155643440d0d5c96a81948912848144d0913e678d128557038e92726c36a3aa118667a7455b15f22e486a4e81a7486a261cc9ba6e06a176850c4c4a53589c24a092f49d0e94bed92e7)))))))))
(br 125
(br 106
(br 97
(br 92
(k 8 12 0x8193a6a6d06b368e20f719e466d7ea4453451e1e1b5eefd488913faac34e8e4a476cc481c8dee9b031cbd17415121a60bf2938cc48aa050a07314d3790ed3979b522a722a47c42a2b3f2b92f4fd4e1367ec8dee3f47ed3448a62455035f8ba8c42519a092f4d4fd8085e86da6c043fc31cbe3e534bd91c2494c3494a464a4bd97c647e8fd36c5ea248c8ccbc9890a4fe6b172f843a528b9fc2534d848ed8c9c43e8e253bf61e97)
(br 90
(k 7 12 0x24a8ca12495194e8f74d909129a3a6a919db194b9c417c38a5e32424f927c2262ea392a0444cfa21f4745c4790f2710da4a5d121f49744cc205e9a633c9d1e3fa749b1234d4ed8c90f84a5ce3310f240931389361f28121a46a25461667cd14978b39aa4709117398872e27193cc53a49d31047a24815ea2f3524e29731878bd84cbd2f01)
(br 78
(k 8 14 0x12305424016c6793d451291059c9ea225cf7a49c60a22f0343cb08cea4c9df33d12244d273e8a8c9d09449131177cc9c1454f0938c944bc51c5c51c8c9740893a9d2309393accb5ac24a65e53a5ce31904bc64d23e522324910f7518f94654e513e83fca3093e443e6a44c76a9ca31944813f2728d548d117698a745e1e29c679397127f2945d2f1938cc41f23e54e8bc6c599f21674745e630f246f7398f7247178189199c8f135848a8c260687cbd2e25c9aa828bcc43887f55c8c1c4ce479418dbe44489aa8e734792e1c5263face4f01)
(k 7 12 0x43d1b0da3dc9c43e8e21286cc64eb33f925464a5cc546950da4492a2554645446cfaf924e82a2a26e1a8953a440fa1a73144893c648ccc4e29f226ab0898c838c3e62a7428495a6891317c9c444c0449cf780aad222628c9f48c88aa3f31466928912f44c045251249d2f80acc25f0111a8ccc51246502a74b88ca627d26248d2540ba43e52248c8bc549740c0546bd))))
(br 127
(br 105
(k 8 13 0x11f2124f6031b49ca492786893d361246c8dd3602892028693b10da68b1a4c9e12972268b94d8784397ac7177178d863d351b14d2f53f27848c749d1711743d272eed697a1c2864f4d86cc4292b14a9415c87b18d1b49e1286c1c1558d9c4a327444cfab59892717b1b80845c8798c6c3b6629ec9c41e62a4cb542f907d9888928e025881e66b011de80d0420e93234e3311f55a1db490c68ba36a6a0e49c99a376d4395423c8398ce6434ed2828d43cc4a4a82989f542405615253108f22d420da3dd1d365193149d3b4b94c5093b4bd6d7315)
(br 77
(k 8 12 0x47c53c5423e638aa5c8fa2691aec2563e89a1a48e121f50d404a1a27318ab1c898405613a8f6678a90e263131461947d60c554e434438a1304c71528ea690528f0da8aee0e4243d983010bd80c8d131822268d1d48750c3444c3e98d825e83e98d1350c558f33039c1cc1a08b9283072932310e5ecc6122df4d51c5eb1e0217a732edf240531050d34bdb48a12e6ca284b92f6a65307d509315edc482b062b1b)
(br 81
(k 7 10 0x91c048097309142102ed5cc545ee624064618e6091343523499687b3051348e6652491c24a4be50118e8bcc6362827d19331032a447da4a0232662c18aa34297318d85358f3386941237492373114e4c47d2458e1daa11f49173cce2aef)
(br 93
(k 7 9 0xb10a64989f112a731ae42369318d0ead07d4f8a713338a7ce60e69f9184090ea707d4252a2247d1d5729f3189f13e7110d97a0e6349c9c80871182952024aa1c7d4f83e98d4e11610e717ccc43486343c055a8d)
(k 8 12 0x26b1514398c3c98931469de9ac6c8d9152870f0e280c6ce689d1c2e4c622b43638c720e73c8c739ce366b22a25f3587a3625e989319ac3c9a8a5a1f31a1c54c6287314551b89a9c849099a85395b0914e73c0463a0e53c351a14e63c35de1f477ae438848d05de4690ead0639a8c739c6321dde5054910f3146a841ee2641ca0a6343304c6a78accc4c62639d078a94d11ea1c5416aad449430e28f3694d3dc245250938c1e4e1094c6de61202851ce60c5424f01414f9aa9093e5013c8a4c15ce738d9094541ccee53a345360221df2405318acd44494d98a2a224b64c4e94045894e5b36c9e1e20f1525ea188d2022c6627136c3c7795b58555808e2426921c52b83c9d2e93)))))
(br 92
(br 67
(k 8 14 0x7ecc65ebb20e1318bc1d7639c98c5e36263174ee1e27c6341cab93897aec44a2a5243f9b66283c6c9da6b0fa99cc338e643d31454414ed8c9fb074584f9c48389f12756512a79798d7733036c6cfe4d90f4551614f2f45d77130bb9784d892cbcc6bb9f93b45e2a092d465e3b682bb26e0f0311643cbb9785dcbd4739e3640c8b83893a1e732ed12119a4cbc8ca4f074ba4c51c4bdac53c167620e9511621a8b839533685d1b48144a9c7e90d83a84868818ca5e5e1123689fcc60ea722a83a84435315893183a5e2ed3)
(br 73
(k 8 14 0x252f749c4b9054a5ef5310f4b876d241c4f75f93886a0b4328def3b23224f4328e1a2f4752147d17a718a8d32aab3c3c308e2a716253c9cf649d0f1c52e0fe4dc3487bf5821831b21aa694d99c9e0b4711b43d4e21b49938bd0bb16aada6c9c5ea9a17a7340a9d1210da6c9c9fa3687a4ea76090f0d352d3f9d97b190949c63286d252f2f21a56c215fa86d7e36504488e329414f64bc7511b9aaac96c1512252fd44c31929969fb1960b9c23275738928791ce4e3a88b5e9c492a4f4d97873232971fc9295f8a8978cbb6762ed192333b49e0b07)
(br 85
(k 8 12 0x147182f72263f6664d636e7207171ef2306d8b86d7b88a92986bbc7ba6c2f9234c4cafd4883698291d544a5823dc350a2ec7ba2c37a6a49c98bde46769cc9aa8d124510f538a71054492a47aec7f938a31fc539763fd7c4291649c8f5d8fe6d8b8bb09aa2f1b49e62732367f73842c8c42b0492a628910aa32467f7bd8c1ce1e0e70f0fd414e71b0fe7eaec8da7ea38b83f4e651c5d0525687a2eed1312c4e64d90b237b88b9bc53cd50512aed0e61fddb434cc48891339763fc8e4f4d)
(k 8 14 0x1137ba2c839ee9b1eea314212ed322d4e57c9dd3546262972ec3693183a2d62244bb11b569421cc8f7ba2ca6931b1915232c14c6bea337c5c22aef51899a2e0e939274b9ec2147327e91bdc9f8c61d646bb26a40876c960e21a752f647034d89aa5a8912d8cb049988cccece46ca5a6713778859f9ed46e722e978539ce36879178191525ea713b8c9fb079992548c3f647314edee41c51ce691898a467373c6c8290591bdc919237392383c0d361153ac9c23293a047da08899ab9c3988c9c4ea41c9749cc6424fd109436672724e63a6cbc47e5a978891f4a6a064f051273689ad8cc64c54324e98d8ce6515414d607171023e9278a840d35d2a0c8d7625c8905db9ec71911226b1f45c414ba4c4a22ac8d22fd2669786f4d6468bbbd469f))))
(br 132
(br 115
(k 8 12 0x13b12545af43e94e2467d29c4960e9d45956203232029109d919f5465111b3f91b45443c1e062068712a735581c52691cfc8ab1c26b259fa0e91c0d3628e3994749a471b0fd98919838b12b62b330a8ced4183c0d166d0955181354622d4e7d1166393f51c057a21a81404715a8710e2870c28aa4e91569ec2ed0e18d7a26e4631c8b1567313655c0c9192540a8e7617b1982853a742ed0343ab439863458a3c6d034daf66a890e20bb43ab4bd2763247d237e8bb11e3f52a4e9266d1624a8734ed264e254a38bd8fc044e9c45dac536b3)
(br 151
(k 8 13 0x15a4ea2cb317aa32066984bc14bda7859b4e4e24eb328c2e902d39d8a31124bb4d2229ae91927d1d2539a6710a7699b45693a8297a4047142871184574aacc2c481268ad8092a2cce251d5b47da69739a7c43cd31c54e938ad17aa744818d5a717c89d21b3b24b4d838a697b0114d4a55a714b8c92cc8994e92a044e929569c4fa0ee2b4779394e6d2241fe764957b0714e8092938a5d22932668192e1c4a73e456a244aa0238a5d76206194ad3188b3885460f033f9b45a976890ad808e297498116712054eb50e221a974aac5a640438ad438ac4808e2ad2323f4d35891964a556687)
(k 8 13 0x12a122ad255f3270a69fb0f988a1a9d138689b9290f2b436c94e214e2462646ab4938e62c4f659a555624f1924ee98285364f310b39393669c9494a62495499392583a4df34714e25c4b94e7b57c8aa9a4b8fe4e838a7115488e6c70fe39c9d561471f2c298c9412aa334e3e0e63eba64f054f8b30d394a330f1671f206498b52c4a769867525672724f0743cec2ed46488714053613e9b18e7b17a26e4a26e9a405faa38f84f83fa54f6b30bb4a89513b0148aae4e2765ea7c81a44276b34a92e378c624aaf9f4ad2be3a69a71176954f9cc2c4c65ea6e0f23)))
(br 137
(br 72
(k 7 12 0x14e50a1c8b91b2626140c53c55ce3e456c550e8b081c55ce9b0854564611a2bced2373a8c3de464347bab477a8dce7b1ee49cc114628e1a56c550524ef9a39313e4850b7271277cc0e5e4d47515a86ca48ac15ce9327e87a6643d331fa779936f308a343c94c6d33428e707fa1b1c51a36ef8a94748cef45c4391b3fb1e4e252c11334d5cf1507f93be606ab)
(br 77
(k 6 8 0x29c14242cfd56c71331471577899aad8f470f6a3894b05562853121646f716646d0a818a140c50b1c2a731af8a1a3c6e2ae7)
(br 62
(k 8 11 0xf9274949f2ad05d916a728e328112649cf61192d842cbd1693538465ce7b24d46c11279e869d7e4a4ed2f45c73a2e91d143d8d3439273d8c8e71da458459a72f59a1c28c8b738f7919eca3a7640e5e93a4a842843b5426397876a8e878b87390e39cf6a70e73d90ea145856a1d7603f916215a72f50a1c93b9d660a5a66ef739ed4649cef3e4878ed7bcec3f9164297616cbb93cbc9787bb04b3116ad2d4a394b9d2731)
(k 8 10 0x4e8bb22c7cab4e36121a8a88aa7f0d059cbda695a4ac4274f945e4e40c8b15abb2ce5e29cb51033f9174bd761e516ad0d3448d37ca766b01031cbd17698f621481a4e650fe459ecac94776b4d6608d8295473d662a2968aa073524a9e9474be932726a274a5bb64ad37ca84a393a0a15aaccce167272a64552659c6cfe4cc4aacd8e2848792f8d94799a14a3c55161fd4716aa712f44a744bd179a8fda3893cbc42c5ddaa169847d1d1716a58853cfd2756cbd7731))))
(k 8 15 0x9f9f2a71ec435621127ca1a434db1753a1c29e2e27602868893a49ec050d828a4a4a80d1c2e85d2d8ce16e36a77ca7c495019789295580cbcda15a1c52e7b50c27ca6a1cece78a81ec591b5de5694f29414284ad448ad3692e60cbe1a0a1449f260cbce70f9698aca9aaa96e5e739b4809ce9490182d7e3621b0521a21ad39f8734fa072f83a4c39e6619cc79191b1fd262371731c1b49f80a342254e48e0239d1748d2afd2c639d17a18b1c6c21b59554dafd91bbce629a8924a4a61a80b04405498dc8c92a02f981aac1159fb1cf755899c6476c551f1ee2ee6647df307a38779ef0d0ed99a7f194544ccf776c1e7651c7ea1a8d9018fb1c5be36216665355f5dc1c41dfa80bde462f4fd1429f977191437b9762ee470d14148d770717628e3e83c544552258942126fd948fd2f66a91c6dce9b))))))
(br 115
(br 126
(br 132
(k 7 10 0x41d312cc589422cd0ec924a80a62bd133648c92f6364c4b393d0499849956a12ce4e4953117a898dcd46192624c99a2e62172bd324f623c5dcbcbd3256729142284f647d2746d1247c50c9d6705202948a0a1c2ee864963729588712532564826d13250854d946b913a63c057b23)
(k 8 13 0x156ed0e2b11235191963a0648c898daf4304b13993a47c0968f3a9234d5054f9294150d3dbdc4a61a935988ba8ebd4a486ac4256330511259cd557270934ce0a192c194a1a2ec469ce2e233052f60e4641f4752349d8ca1ac918a928918caf64630473047c5d829348c28491435922457a82ace4eaf11283982544a130443cc44c5278c8c18ba4cab76894c8d070852f8872ac9b368bb83cc56226a894c483903988891ec98a16469b20e4c523214f6a35eae41c62e8d8b15ca1a4641224ad04bb1b434f613546aa41ce3681946bd0711ee3997e3686ac6622a433a747ba069b12a19d3aaf0b95e8bd24a80a74b928a8e464d493abc4e9270313a868949ee3e91bdd66c3))
(br 131
(k 8 14 0x10312643c6cfa46be43e4e2b1053a4aa386b245d90d49606ed0a348e36bd13a4fe1a22e45d8af91368cc147c90d4660a8d0c592a32bda2abc26e1a4cc519762ed27458284ae8a98c34277034dc945dc65da24226d03262858ca8d7ab90b946c9dc356224a9d236ad123a2a35f246c28e7a92a7491851a9e7692c35920af2b49d29d161027d2bcb951c642154e5c92392a6d7b090f911a4dc14e654d2324c282a4c5553334589b08d999cc8aa4d5e26c86949968ed296f99895f52e425262a8d0a0c6e0a868829db495062aa95189310d9191548526751da4b5217c9232428accd926325e4be6610b5191a1c5494946c1576ff)
(br 96
(k 8 14 0x1627316264926b31f21fec659aac454f93b5463e42347f1c55a46cf7539434654729498a129d920f6a3166b10a346b2428c7bab6521f502931059695a26696d0d7946aad23130ef51976938a34168614594a34a0856a447d94c549695a25255d251a2ad8af941636ff1270939ec5e4211b2911ac98c88d2c60a25a49e7a80c5c5891b052524a51a49d931997889a4cf90e2b112745d133eb2424e4e225deed92abc51a5e4665a5695649e0a494ab2624a62649d1392a4ddab9)
(br 141
(br 86
(k 6 9 0xa29113145a1c3dca40feab21e6210e8b9185d9164d4da878aac44392548946263131358abfd16bd26a499434d5271558192749a1e1214c932aa5493550ce2a37f9254c44a52249d5643cd626f9)
(k 8 13 0x9330c6491a2f4892e6c217aab2c4a92e9292c4c92f4e292cc4448e25588d588734348d508ff1171354c545888d5085e9c66244c275272713ac313a51d7a9b92be461992469255e8ff1427d24a9111ac38a89d23445c75619fec911589915849ff05448754a4bd1de7317a2e5133a93f82a1aa90a92860a2851a23592464989c57b153d8235434911a968715ecc42f6261354e97a716189d2f537257ca8c9aa1220b0d1262250d61c9c559260f649c1451af5364390d1b48961c267e3fc4397b099182c52a15653b145897b25acb0c9a8bd94c4cff09ec148d509920e73d43562504895ec262a08b284da10e8ba2ca164cf434452ce6a19aa34284a92262fa36b30d172136711fea745864a469b92af66285))
(br 146
(k 8 12 0x17a76c4c18d7b0919226d7a226f722f274cc284db0376cc443876a85925892723ea3a6d7b1526a6382f68f137b889d7d2f8189d57c57b24318e2bd93acc44d8e26e062ba47ebe0e29db09ccc7162559fc45d865990945d26af93be442481c4d27499131232755881a1c3dae430abdda24e9324e3faac93acc1fe062ce122ce4e870dab958887244246261c55e8b093aad2223d5eb35eab42253a21ab92744e8b93da06524549b2bcc311252cf6b9769090ad2761230e073526df21869518626d42ed1474ed232533f4dc340e64da85f244a75922e40b94e946461f4918a9671908aced5e618b33e448c5626710918989157bbcaf8f7a3a3e2ce76455039f91f3dd0328b3f91a6d7aa3)
(k 7 11 0x7b0f64c5da1726d58c341ed221ed5e1123dae43dabdda1133da8d7b1909128aaa9c6521fc93588a35ec24848c712949c0d2789be4404b95e8852a54b1191523ac35873f3d89d3fc7fa348c8ff90bb42e66684a7f0521ac9448af12257af5660e27312624d23132bca5bfdf224f19103898b0c9e2ef91fe76931948ff0e248ca5f28d07cc0d162e5762ed66b113340d161ec7fbe4b351af55b2f))))))
(br 118
(br 131
(k 8 11 0x23f0331c435767bd1c8698f3b0e24a9034e9038698f232a23248d8c858c34c73d90e494a8c35194984be1a939388b861204c192a4e8aaf13649c45c5cc6116ad4392f26693c8cf62a4fd4649994f310989c47b91a6c378f6a35e891cb491c3450a827e937250718c8bb2072f0f640d7b237e85d8757bd1c5dc8d37310e621cb131a47274f8495fa8c93f2336743492c0e4f2f263171513f8713053643525938ad1164b9c6333b49ae42569b2a61a042a7cc60b92ed442e90a60d25270d9386096254943492aaa4a62952e65a0b1a1cb4162713053622d3b54d5333127271734114b0e353193334d8a308d31b1e8693cc62aff)
(br 126
(k 8 16 0x26747246f70a3a3cc74fc7c11ac18b89314146646ab93abc2bc87978c14662e52497aa258c944392719028cbd0f314e92345d2724e8ba8e2632791a1ca39ee9b55c4ca889b28c7b4be621052f6922f662878a7d2e329726250982a713181c9c54cae979124a5831749896c5c87d2491a4f1912f1ef238ccc53e465230bb2b88f8b8c14c5ef5311236a7c8787f48e4e7b5592306d4b52e3dc4c48c7b89cc562b90ab588b09c4558e2b192838a74b12529516225c97c0c2892f270ce51bdd3b13988612522a294a5d3a710f749d3b318c84aa3c93aac12e938a37bc4e6249d318ca75a221e5f27e87a4e7b21e11f3f24f31819b48f9033de2625f4b0f24a4fa38cfd278c92d4d52987a5d72c3)
(br 96
(k 8 11 0x8b87b29e5e9312929c9dc9491bbe1a1ee931eeab89a6c468c73dcef49c93cbcf64bc4365f270fe46c5d260eaa124e8914586a3556af055498b50a786a15361334fc35de344ef15543527279788bd2c4c54b8ab1c8684f99e2a14655c558f3325b0f11a435053988ba0a712bd2727a1bfc9883ac55de2064e2d53640d3f43cf745c4be2e7f26c45e4a2532f3881fc5586ad4ada6c9d260ae7524e4d9141be4e4dc944d90f455de13e6f93d3556b9)
(br 146
(k 8 11 0x47c2f5175493640cbb34d0f130b193927978a9284b18babc559624c51213693a7ca9927a0aacda49cc73dae4a38af05cd04a29d0af1cede5ca1ab193b0c3d8f745d264d895224649155ea04a157837c8c919ec7b84495e2e932ac38a629f5c90329c4554f1f22a215152a67f47089af50a44d5281bdd86a303f976574987ca4c4487f50aac5461ab1438b121cab24c4d52798a249fa668798e939ed7221c891412892f1ed4130a4d5ead)
(k 7 12 0x7b24c4ce2690a1aff0e6af2324b85dcfd038b90525d174f881cc4975eae41134650d429533f21b033b886cfc8ca1b2153871345211a2909054a4b938d252ec31261ec3dca4f928298931504fb157f8ab24c27c932ae628927e8792718eff999ed721ec309274551790a4d5e0bb2ba4c8c87194a1a8721a1df0d90bfc1c52643cf686887a7e9392e9308b38af632b90c2909215eabe5ead)))))
(br 124
(br 131
(br 94
(k 6 10 0x22e49a474514e224612a50392849d2c91aa491c0ce33113a5992727069a2692224ad3154e0c281a6cc528ed392c249ea5a146c527aad908ad0a3a5a4e699c662ff)
(k 8 13 0x92a3d1b31c49c9c4967e90a4e2ed0349e8a0a996d1e3650c93ced8ef5073274e21cd8a0a139d1439a7456b1cc61c54524692a4ec79d8b340c8dc8d0f092c62ee460549c5471f2968fb1c8ba46bb96851d2e421532d8d896a7b231769393bfc9e91e27b313889ec24a99178dcc490949969171a693a1e7aff4a84ecc469c244ea77279291b4946391e48c7190a34989471267192a747f89322e8f4ecf491a2e45d8e22e439c44db05ff2d7a818ce643c2446d0e14f3118f2d494e6f51314b498a352739bfd5ab116d7aa9a316425b446c51bfd2a1febb3684aac4a11465d9c51a136a34ed36624c4f54245dbfc7fc9e7a29a5d11e8d98e7d24e51a764ac9))
(br 96
(k 7 11 0x4f62693a54ad09156bfc287214955a46c3abfc49c5e5af514249e7a0b324e9b277a88b9f64ac90738d98e49d450a38bb1c4552da398e22b4d4b64e49cc58bc6dea48d271010e6c5a6c8426dea26d278088d12275a4cb5fe9f2263d61e2bc1b68662bd62e102c50c528b018b92d2b4c563a35fe07a9b526a12b43687f56a447fa2a5698a80a364eab)
(br 86
(k 8 14 0xc71256398c870a1927929c53a49c8745e3622ea363bd451a4287a4e49d0f0e228c5449e6317a187328296a631721e36ff2868d9299790f49c3d94f2f0de49c5dea49cad94f354bc1ec933891b437f9171ecff1178da4d2211e63c9c9f8899fe971ce1e5d929274ff9388f4a6072f091b1c424e7479a8b324e4f1b43ac489a4e15e3ec4c6288d58c2489a4a9194943638c51472452713127278d887a36a92624c4c743236931478d8a72448da2a71a1a8dfebd11b2462631d1b879030bb40c4aa4a7345686f58b848c5429ce70f0a7af853d0453cd58b1b7f925286ff0fe282c5176338ff5f8da1c4c69a40682254a7a186f4d4933149da7aa0a6b5f929cc3687f14f1bafa464eab)
(br 81
(k 7 13 0x1874712d202bda38c5324ab22abd63bfc48501619ea3fc81952c398c5c5587aa7c27f290af1ba384fcc69d2f54ec38f881a44a598e54bd449956af05498a2bd1cc91528124e968fb0e2f250c53989fa37177a90946dfe11b7a9fe9ea54a9314539318ba344690962a75920e6c514e49849c0ce215d23132bc4858a80bfd7b2f)
(k 8 12 0x2c41234d58c9c34dfe638ff2ae4e4248aa5a34c9393bfce2a10bd388710d37fa569a638235fe61d3449986718bcc4324ab48863a4e4d589294d62625a5d0871cd1a24cb3939a74d4a89312da3b4cc930c39986b138bd48984e97a55a464e24c5864e5eb4dfe12748af49d61c042ed1b34e8e638b121259af457d6622a2f6134769a7c1cd3a8489d2f68e424bd3690957a4c2056a1c4af5e96253436d1c174513987f2590931d7d3ac30bdafaae4e30c8995ea91035d87f618c32acda0e23fb0c9357c9e2f25)))))
(br 127
(br 131
(k 8 12 0x10a54a2c4590ebb26613b058d91a5d8af25cbb4d94c4ec87388bb4693b4d8a91ea4aa347491560a6e821ec8530449e7a5265ae925a46d279e9c60a730bb4d93b25a45637174151a1cc9f4ac39a564fd04a0aa30593a4c4b4ea4388d12a5d214ada089521ab9344a0a7a8525a9e9c60ad312d1171ba4858ae42987d2b445946699c6e3318a9314f4a592f4515a749734d84863a4618b5518e669b18a93a4c4d98aa317228c9b24e933889356b4e42bd1053986084d3dccd5e4554348c8690560912434f6224c65eccd8e27c31642730a9438a69cd3e5353723044ccd3648c90942a8ccca0a9b274f98d762350543498a7a86c2418333a488fa36822f4b2a366315266525314689562c8546c9)
(br 116
(k 8 12 0x5dc8c2e46991885608f72918e48e124c4c14a61e3052d4a453953358da348d8a927499a3647050be25cea1218bd2c84c9c98c6c4b953414691b9484b95f2782b0c609239489388b5398f1b16539c3e6225ac11279e8b996c8e0a11ab2a6b3120a2b66b2384ac48da8699863538a394f0f31d3649cb889ba6c3d2613e53c9d8643cbe0d21f545adc8490a027782be4e930af93b0eb7091168789b2ace643d1b49987314489ec6d2713e4cd564cd3610a5151b1e4616331d3461c9d050c628e2f21146535864ad2f90a46939170909b31862cbc5349c3d2ebd)
(br 96
(k 7 11 0x48a63150ef26d722e4c53a90d348488d2ad314d146ca46390d5364e4349393363b4493c051b0508d11b4348662131389cc34c855a09b3be522469226c8d98d0e1a26deab10515428d1f64203192b4d246928d8a89391b4d4566205dc9e9b317a92931c4c529a1a9c0f7436391731d465da3425e3da9c3db1e66ef14e5dc9e1ac9)
(br 141
(k 8 13 0x90af490cd493884cf50b051721a434d7aad18664a8e421262b5a6bd24ec38487792d69af60224e539cca324e53b0c4a98a53909508c751b24f74d14110a51d3453912ad08528e2e53b0d1a0934e9179ea14938c73d9a6ad58893cf44a9275092729ce66188ba35474d6485c953536028511669ab429d4d4d50a34c54a2d5a895ecc42ac35a2d0a518a35d8ab0d6569ccafab64faee4e202852ed8f230bd2acc33384697a534ea324bd36a7e4e1c48d2a62e1925e91a8b26a9f15ca714129eafcc49f1711a6488d5eb1d4614f0513d40a0aab127263179eb24438698e26d8bac428531648f5588c526aa09013d69aa155a3494a92234b9226c226aa9a2e6241498a3602bd429295044d48d45af4a094231c469de8745ac55b15)
(k 6 9 0xc584a42c92f494a0a53509485a629aa5c2469c857a9703da46521ed15a083db1c848718aa2c469094a4e27310f49d2e5d9a72f58838cc458c2458a6221f4d808af22ca312ed390cbd7aad)))))
(br 130
(br 97
(k 8 13 0x103206434b99fa9c1273f12948ce303a4a5c8a89d4489d1fd662ccb51669fa744ad34da1cc8a9fe2e15f4d51257e46f745d462aa4a6c29aa9aa08d136c9c68a829ec5c9e889254b9172d1a693d91bdd0b1b09d2e89348d6246c5992f1f3de921ee23d2e5989591a4448ce6478b3126974e9c63248c2fa5d722ac7bc6c47ac4558f73d92e28af791a549189197d2eb968bf440e468d88195e8729c919453985d47972978f881a7e8f46c8aa7e4bae42b653c6c4bae66b598b8b115e0db5b8d8b1949c45a9530129c3dae64ee9)
(br 85
(k 6 10 0x3dd1709142c9c899193dd7229b3327a96a9a6d2bca694d42ae64ec1091a162648cb97b860abc96a47138b884ac489212a128e608914a94550543190918992ad1050c8cf660ae64efd2122be2ee9)
(br 100
(k 7 11 0x4f50d0f64fc645387ea0f1938a4c8b9150c73dc6527839fa1533314950a1b450389829353c9e5eaf0a940d220f643cbe3626d0d60816687544b11ed433d2461228f2765f197ec4c27c7b50a461ec38acc8dc665e25e54646910733d8b34665e91a85fb09)
(k 8 13 0xd12547122ae91d23789549b043a5a64987b10a60c345992634c9a4f49353ba523270873d90d608a13448f26ac77ec4ca3a4610a8731c43887a3cf5426889351c51e36a1345fa49c27aaa9c64e51d0e51d4f1b0469ee761ee46c774c2424f0d3d92d283278393b0d324ec32724e49d2e9d74842c243da47297eae489a12808975c838851934a784848cbe271908789c044991548d16b98d8a289393c648c8970baa91c68a93ae60e49c47c4c2464e2a32f48e26710f61272f11991a0e9f20e466467b48962b97e88389397a2eaf0b316323269274bd4f09096c5d2e515278390112d4592eb191ae5d2bd))))
(br 100
(br 139
(k 8 11 0x58a4c4c62a4c64ac31621b54d98bd4435861c44ac55ea15e61a264a8f2262367123d2623d861568db0c8dbd44f89f619c64611eaf05dd451f1344bf40e643cc44357681a36937ac1c2a503929fa28a7352d15578fd434534714a8fd5090d3f5224a51b31c989318aa8498a52714697dea21492a4490a820b29523685236625f1318dc5448636545214c64a8961a8c3693d3f50d27a869b55629c3f50d49a46261225191eab11a464fa86a4d5e0be4a8e33107fa687d92d444f88523d5621a6d49c9c86c642a32f27c3ea4b41508479574148bf5eac1)
(k 8 12 0xc71eaf70e6244a12ed0e618a15589f254a6a84f7272121259fc4c92c24c3a3884a3f25639033d5eea302ad23278a8af15e4f9573d8c8f713155c9d197a9471572707b77a4ec786b04639ee1c5253dd861421ccab1568548c664e1424890e55c64a2a5271495ea49d4518e5dd462621c8d8a15197747142c7122244e2535432784bf413693ace361fc84a8caf49e1a212a32de9b638bd31d0d49c929256389586c244c5258da1af54f8939317a8a1496131b0fe57c350f07))
(br 94
(k 8 13 0xad23c4795aab0c57e92f2ad1b56a4c55843a2c932ad5a4bd4626b01156917ec4c838de69889a3d560e248ca4fd3a50714538a3d262ad0745546af236749237ea0e51cf7378479d27e9cc9ac0c749fb234f825dfa83a1da61cc7e9d253085399171b22681a3d562248dc54398e93f52e6995c979fa7491547abc7e9a707499232ac839272f22a839de91857558d33bd274122a2f92e4645f83a7d46b918a8a8628e2939282bce325479014949897c3164b1525d4631447ae4404e6578852450151c8c5457280a5dfa1b48913e5494f270735392647c0c214894f926f708f44abc9f88591a8c4785f29e525ca5dd2c3)
(k 8 12 0xa913a853a44ba3c8a82ca5438a149191848dfa86b152ea309d9484bae45792eb54789716a4e92f35518a907d4b8a6a9cdab974a043152e08197d1562a8c2a5ea6882fc558a858d8d1152579446895e971ea689b5fa28d1b2028f26246e6aa90a728e5228e3646caf21480a8d56c574a34868958a89529ca0ad2389a646a4cbe0ca4a8e293234da25d1e12646a8285049bd6524b5355ca1a21b594d51e97091504a6282731fe37237e88d11b2310a15f2922a98c6d1a5f094c55266d07129e525ca5dd2b1)))))))))
(br 129
(br 97
(br 141
(br 137
(k 7 12 0x11d4151105f8889abdc3f4bf577f85eaacb52c44f6ae1b6a6252c51ef35a5a14a373cc429dfe2c454912a30aca3b3dab935a98c54d6968573c5488acc5a96239d375e862b9d3a4149898b1d2be1c66a62a7480a6262af546405aa7ebe42d8ce27e5b4294627aaa9b47c94594a6b5f9394b7b854cbd27125435624293551d7dcecf)
(k 8 15 0x262ff49d170e98ba0a7c8629fb317fa9c8e92526288a54a786893c15118c8889aa47a1b2f1fb3180b3c74a323e64a46488b4662f704296e8723c7ba2d3a0d145a1552518852dca35385195c8b8a373a9c761aa4c4c57bc8c29cf78c898c461ae74d83460a8559cdc14e92b3e5233cb3137379924923294a8233d373de9275166b78282dd461cd4e3b2628aa6dfe2dc8f28c3b09d5bacc9b7cc7c4d8afc9d261f36b5385bcc4f97f90d2525597b3110d588ab29d0a2c4a929d6f153e5ce08b88aa5014648c87f23c67afc9c345194e90d42b9d9f2b))
(br 149
(k 8 14 0x67b9c498d6a725c5399e4a4ab73d5c98859a74bd8c83fe9aa927ea699e9d689156299c2a5a26293f86cbc589664b891b9c73ca48ea0a94a46b9ab8a711f1da5e5e29cb325c4750548d7294d5c445ce4b8bd129869b49753cbd0a0b94d9564053ae70a6a9c2354e9768bfccefd29a2c44bae60a13667071588bd5c8ce977fba433eae25e5e136b9274ced50d54093a5a9313e4534f98fa5dfe202355118cd5c8ca22275ab276789345494be4589354653acf22a7c893598b126a9d67c4486893599f2fd73a3c0ea4090a39a5e3e29a812448d5384290d368e6b11f29d09d32839ca54d38a5d260fe9d07d8fa5c4fd0d4053a494749c4b958a4c962cc80a7533071979ce1d2712e5fe9345898931534da7c91f4bbfd36b7)
(br 85
(k 8 13 0x12744c8ba468ca27570fd1163fa26622cd8a23a5ea240d63bd5deeb38c92786c444491a3fd0a3dc46917371fba47487ed5113629194cc80c8c8ca032706593c4dfa13b016a89e97a46c8cff7499c7e9d2475353b51518af92cc435620fe8d62c44fd7387e8e792ac59e8f21a7e91713735c8dd23e49aa624366e8911d4653544c94fd7390117ae92024949562be44dd318891926f11222227118ccc50a404a998b139aa25ee1ea8ca1a39e269d1177e91792aa59ea3)
(br 77
(k 8 12 0x166ed16652e631316d475314ec64919ce25dfe2e4e73fd0afd1ee47d237fba43a5017b93747c7ed51318989d8c8e7226ff7e8ff748246717493780af4809d2b96a99c355119b933223370e93f63e977f82ce233773a3c888ce224f95389ba9d1f4b83fd1b1125c3aa0a8927ef90bd749253a6f7237b882c44f973a8c464368f7b9c35310afc75ef259f9291d492a32494ea82bde4606d94cc474a4b239982061b4d21b111413a93194c966e3e46d2a691a5c1be523183a96c25e628a9f2637fd2e3eb7)
(k 8 13 0xa76792e59bf4e91d2549311aa4eb3c972cdfb2f26653a3e4659e152cfb991739c45d264c47d67c44d504ea9d9e3fd2efd89a8c1114761a1d52594a6e9124a9ba3e9d59adc3a63e3f44fba48c9224053ad5ab8399729114e9d15221d3a53a1423436a448553ba4d59789f2629f9017ca751e3d50d246e92229a8f97eb9c8c871103015e925404a754b3d466b0f99a88921a355118cb3e6621ab311d7390e12ed3948e75ecc47e9ea17b1180888962fd12ed386b3e5e23ca311e519ac5ba1eb31d26aa5e3f5113552a354a323e024bcd64bd674f051c047b88f67c962e1ac25dea28c5e9fad580b3e5f7306a9ae5e35499c451e5196f370ff7e8b36a91e51c4e968b)))))
(br 103
(br 122
(br 85
(k 7 10 0x274c92848f13550d62495f2ad22e50c89a4a4754e559383a9231d8c9dec1246345fe48c45bfcd119eae23cd193898c754e0c98c9a3432328f8bbf48b8929a31d1a28d9193d14e92d9e4e4a4235a31d9d8489432523a92992475828b34686b7)
(k 8 13 0x8523c7fb04949624d5f2ad11a478f9408b52b6521fb1729dfea30b3979193f51e3e492c752f23a27652b35b9353f4a725e7ea5c495f28e8b5949feb75196c868aaa86f9568398fef94760e1923491b2925268c756e698949f2ad1225091d2c53ab75984e9435aca44e8b52a29d34c742b6aaf921ac90b53468683a35473b09ac662e234b14cd2f94839ac53516e4088396eb14ec8c45d0792be423cfd2a298c1c25add3b1d146146c92c5fa2871701764a9d2d4972f5bca4a188bcd4a1c75822871d7ebfe9629ca1c5cf710d8e9f3071fe77b04236521232911ad18e8d14a562b79da2c41d623063a12ab128cad94858ca51d11a69be51e4d45688758bf5febb))
(br 127
(k 8 11 0x304fd23a14f1d60905122498751a5571d5b85b9f6232b11b49898bf51b5184c5fa3ea5c875d856a3423e2efd22e689a557131338a85b9aaa13463a06976ab42ad824756ed1948aa9431b849431ab552aad18894b08b53c6c548a755962fd1625d88d55b0452d4e4ba8ca6a528aa2246c95a7711aa8fd91ade62ef13a54962444b17e9433b51110eb1568ab22d5707355917436084aac4ad285aa2531f4cd2b15a588bb2ad2aa4c9d1e55d3b276a73dd4620c34cac1f46a9967695a2c326863451a48c83424d134aad6f0d)
(br 132
(br 72
(k 8 13 0x735ea8c6885b3e89d9f4e6b7222ad0b7258b3958bd45a3c28e4a6888f0e6ef56ca48c9de5b8ad2dc1fc735bacc49632a39d8b720e1de5b5ba4e5616e88bbcaa8b7a5a468cc1d169d1622aa9312669c4d5a2569dab602d5119479aa2329d5b81f53ab716ea1232778f9838f94a65608da5cc4a11aa7cd5626ad49846a84589aaad698c923c20e734f94285162ad1274e93b4bce6b759883a0289a3491a6a82c6457ce6b70aad7e5288a3aef51c6c7791e3bd01428a109d73a8c939ce8f92a2211aa15b9aa46493a2e2347f73c4c88bbd5aab)
(br 67
(k 7 10 0x5b96cd30674bd5a405136a8ef5b89315a4e9ce0f3b119405aa43497bbd6e2972f48c4e9196aa1b3b83a2c23d6a5890d25ed523d5abb0ef5a89d2b4829f2a1898b52c47ca85a612646ab5764354f12f5bbbc919f307458809de2d4e29f1aa7c962ad20a7ca85671b)
(br 57
(k 8 11 0xef23e77adc464ef5191e3be5e24cb12b498a360e6b2664065e4bc8f1deb714e34562194a713d3b07a5a2c35453906b7868408e2d58c828cb75a88d24cb756b5602274ad0a75a97a568b34eaddde14653ad453ac42c68a6aab457d062dc8c99d169d83cec569aa45d465b9deab0ef0ef29e9a48e9327b192f26a58d2545af80e2f998c1c4c65eefa5849c9d5f17a2dc5eacd3a56bbe761199da9c4997a23da653c9e9f1b)
(k 8 11 0x22686a52ef1de274c986adc7ca52ad1928e8ef949f3250a37696a5e8ad4784293b56bb4c986851cec769f28b4ec1c778a39288f5a889a3d5a16f2b13b52dde5b13b77a2d3b110a12d89d27d6611aa11929f5d8ef45ca72333b04b7391b13518b746464a22ef4588ec94a716e53a4f2b23b0723a88bbc469f257d4b73c4d271b1138c89dc951124a4b9c56a12628c8b40c653a1274ee4a89c444f873c4d07499c55ad5))))
(br 137
(br 72
(k 7 12 0x15a9307d408689c53aa3146d512623d672b0935690209388ab53a24daa34d1e344a739c2864a6a9fb17088c653a1f5026aced465b14e07723c877ca3b25345661ee16dcf2529cd1518518d53e55a26af91cf1d50c9439e3a82b44324b640a9d271b15a23dfa378e7142f792860b9da23047cab48d96c9391a7e99d4e08d2e9aa8315a7f0be4c50637a8c2b4fd2da3e2eab)
(k 8 12 0x25e83cec538b5598a118256ad4a749c6c8d868ac4b50d142aa43550d76ab65e3b4b534d1e0b5aacbd3b83aec20e6a8ce9d23d6613a6ac1c3fa3c1fd5a0b27f4ec6d262be97b9c4e87c9ce9d204e22055239c8bb56333b5189d23c46d3a4451ed325e1cf2b1cea5ab51e2847ca3af70f956b9ca78da4c356322331739cfd22e73c447e9ced5a587ca4c94bdc24ebee78da8cb611e86bb450a3264c746095a51ca47ec142a4ae40849cacd347c441271156b55767d))
(k 8 13 0x2232520e88902495ab01222949024ec648888cc168a2222864a936acac929a24f892adcc13554224b5522319569055391749482a9da6494d159c6c8887eb243054f0514f118c88bb55118090568aac1fb1b98a2e354329428b11e6acac2868a6acec2c4ca648b322c93508fd34e631b9284995645b553d14f8d91b91cc43e931156a92c4ca4a52b1671b2ad92324d550c95de28c838b329d6e4a54649507444c19d9cc5b85194f119d8939582ce4ab741ca29cf1120e5bbf5169d08b45d2525925446568f2222864aab8c8a911eb31824ed1b51a3427546932964785d2365208bb9adb051172320e779ce36b71194c5fa4647511b19e568d6088c8a1929de7526252e9a8d5baada31d)))))
(br 115
(br 77
(br 131
(k 8 11 0x2373117b2511b848c94f458bf4ed0fa32972bd98d049289d84875234ed24a76c36631107ed047e87cbf4eb25085a88b97ebb4929fa5caf6621dab910a872f61323050b550d958429aaa11c6e20e331262ed15fa4aa32516a4e9311ab4913a46ebf255092b48cb55cd04ea4953d24a5ccc42464a5cd057b1d23a769093b4a70de18d4f25648b940453c957a49498ac24fe4aa75b8bd324b51928ec248ec9498a2a8e93192bb4e205cd05031d07f8494ebd212c913192a1aed428b530e339166b17a3b5253a90e7f16a6485cc752576aedab3b)
(br 106
(k 7 10 0x4464a893e96b1d1358c9119289d8b794c350136c24435198e90d2831924b019d90994835a83194057b23094a461a465015e8424cb0d5883e9db13475431517a869238082f6327121a778752ae4aa18e85724e26b3)
(br 126
(k 6 10 0x12321aff0a0a864a2533f283238cc744a45ca1cab349114a4a0aa4a13a91a48d0d58851c8dda46d014657b31)
(k 8 14 0x23a5991d10b2998c34425665051d2f6631922a7c946454f95b877c8d153e4468ea2c517312528e9378a9317ca3ca324898ad48a9f24163277c248aa0a48e3ad13888e85ecc633410a1262bd3691291c248a8ea46a0ad142c6c3a891c7502649154c57a474b13b4bd17a76c542f6522f63a3de6a768b149acc1565ed3d5f89be51e3b50d2020de2b9c566bd5180c92d4eb29869da5ecc42f653090ea435624c57a76876bdcbe1f5673b12268942389415453a07136ca4ab17b1b0bf3b988f72f64624cf717a71344434ea2827555a85667cc756f25125848ab24c9aa4af98992911e870b5ae9d4898c9aea34468b34794616a5f5bc3416eef5abb6622274b50d2b21b3f10d4e98a2dc715a9a27513a68aae3b11))))
(br 92
(k 8 12 0xa5adc8ec6c4790547636892264643ac742b63329233059583e95b193f51d8db0413a512a2758e892a2e3ac7637070929fa204916aa7c8caf4d62f41d526081849fd7b1b838829da6b0fd1c63a0eb1d416369310280b55124a424e271d13e1f56f3b1fa075499c4b78ec6d82a32126890523284cd51d4ed4626aad06748b546a9fa29e368510d48adcda4749a9da3b61a8cab45886d5e8d18ec6c5657a8e8a376844c4e6a3b51d5bc94539dafd9892922e2163245dfad50853f6330514e16e7568c74779273be26ed60aac4d54656840d0c7d40458aa30d6a89f1d4ed2c6620b17e8bcc050d6aa7e4607d3a87d4084d6869f28c7d6ac64ef60841ac49f119a0898a4aed8b8a32163a9310d6a92576a1e0ebb)
(br 127
(k 8 12 0x16e126a72ad831d0ab60c44314b68d86497b311f45ac6d462b4a1088ab4fa455424d6628d0f98d93188aa51615a468be7cc44284d14698ac155c4c5b86d2f4abc7636163412831d7e8ab10e55a26221ac8b9192918a688a32ae63116085e9ac8b2acbb13d5261224cab689314f6831b8abbc6488b2ac5597d6e4a4a1bb55a7e8519d48729eab1574b176458bb42853aad6e5f888fd0fd35a8c6a9fabb9193116f293562b0d)
(br 132
(br 67
(k 7 11 0xd12cc4c4a1434a229c932acdb1b0d1559668f2367c88f4a4f94bc2c51649c6cda3b4f94451222cbb59ab4b3a322acbb20e1a15b198a9270ad9aa771959b5409dd15314351b512b2a09da88bbc4edab194588d4657707)
(br 72
(k 8 12 0x8d1debd35a8c4951394a4c07d2cd6e5b11a32492af6326b51cec538469058ccecd622e94a0b430ad94a0b1349c6c22e5ec1c5ecc50d97907999011016a95f83a34ef2de9620e7f29c4dedeb18712dcefa59cc23486ac4bd3f94e49c4e3609d8c91aa310d928bd0fa9d83966b717a5891aad11580a1a266b783b56768b15a6a96e4945eadc44e6aad988bd355114487793b4d6271b49511106b78a83fab5f22b5110bd92add66ab)
(k 8 13 0x3b4c92f45ea3c4a4e250adc889da5ea24465aa5b84e97a469ac8951c8c1df1b23cd5162b74595628446a2547153e42dc80b56762dd56b323657d174586b29c5b895275921451aa30d6b39dc1c234b7498b724c9497a2f5de6b5189f09d5b91a4644eadcb62348111a5e8816ac64d6a39d88d29c4693e1aa5ec66766b1294168622a7cca50589a4e3615af926f0715f4ecbd83adc2f60e324a0af5058d84ea0430903416ac64444c62cc46c1e762ce52ef45877a8c7691a28d02a1324435da4a51aad09dd0e0e8cb55767d)))
(br 137
(k 8 14 0x538c14c56b1b152b311e3b49898333338d5112ad3faac1823895b1b498d526286ab4fe33a2c7b8bd2d91909dbdc968d1f240a62bd51888b146a9828389d47857e527ca3cb72b105509f24a64a475293444e90eb52592757cb71b4991120420667191023151998af47c911568652060e455aa60a3429d82c915a609aa5189d232d5838306bf2b11d60cbc82cf483d144a58b4b8da4d167d11e3e9a217a5b1a23e4c11a31b7b92d4628c97a0f2b11d15b299290568c6d2628c8395d4d5f2ad30460b24518f956a4c839f23158281162499f24751183a745693326a7f3dd7a8f14286850c566a2850d77b551611e51c945ea522cd159a94314f357cab411a9aaca5f5696608d53ab5f3111de9ab54476327788b23ad146b055691)
(k 8 12 0xd5304ad21a929a2b71a238a4a4c5df1b07527c933e9a2b312524a88cc488accf9308c168aac3dd6e4f9a241d0d2871b21a25319166b792ced461ac8bc1c92c345b94216e60ca54f2b0a17790d53943928a3256c168c6d262dcc149494a36519494ed6e285aaef0d546e8225657ce725a286b29c8ba4e9629cd59dc1c2dd07a29024ed2341d3a47c644ed6e52e226ac351611653c6453c349291924a3aadc8d60b45571d))))))
(br 105
(br 91
(k 7 11 0x4762331127152d9312629122a4bcdd060ed356133759cecb989b9fc3e522a71d83d5f2a72223d5f3371ff1f2d92626e7f47d671b083a4d1f3e893929a23e54e3b4f912e7ccbc5ec1c5084b4bc7c494719783eaf60e930e69da9e1225c839094ba4c5392f055ccac7a972131369673b4e9074ec1c50784897415732b498849ea5cc55072027abe54e8b)
(k 8 15 0x1ea8f0a17e91e3fd5a142fd2b44451e3fd5b0d4fbb443636172d17e8a7055cdb3d8dc2491ae5d23f4ad76826c84a1ce3077c90d08798c6c94a26436467c886a268798bf427e468a92ead7fac448d365c9fe3b44f99c35a6259a1c4fc5c49646172938bc1ce226cb9262ff125465014393e7fc444989b4f86d2cd0e27e2f1b1364988b8bc1d0a26c83a265ccbcff4790927ced13e20eb949c5c89bfd5abd1222822f613074d88692b0917635ae42929ec1d162c577132261da5acdd362cd2509d2cca189cbd1b3f89b5dced0e29a7cc9c8e8b1848975c856c248aae5d222ab9778b90bd95c260f2f4985090d48c749783ecec9b9b9238fc253e20e8d9fc2b6125c9ad1f0975caee2e142f923a8aa22ef24623e971f937478509634997c35fed5))
(br 119
(br 127
(k 8 15 0x10d4750926f1121a4a6228e82de571147450d0d7e8bb5694624d6f29b4a5c5d87e2ecce504458bf571625ea9e3629cb123aed0b1459762c4a0aac7e506368505d937415897a677e810f415897b1b0c5468d129d3a5897b11748ab12ebd51858d2c11ad12fc451d16a26da226c2c4a1a0a4cdb1b5bcc41fb1b9891b949274c49788b26d6229d5629d335bca61a4ad4118b354a421a8b589561f4bb2b98b3188b040fd4dccd6e1ad468dc8c5da6e2acbb568bb136b12ad821269714e4daf4ab5185597aa78d82c4a14da364dd174909321d7222c9b24c632368750d05aa29c49c6c2e488ab4c64c494d0e368b28291a6eab262918d19b828682d507550d34bd99a6d6f15)
(br 106
(k 7 11 0x3eced23246ab20e223079d8599172f4387bc95113b5571305b9f4a1246a31074989dc1d3e5ba2c3261a48d4150aad22434839664ed2550d044cd6e4ee0f1914911ba4a85ee1633d14341839412d450bdd335bc8d371d0b58d85ba5c5063a8cc1e7627c8e9dab75192323a94a46ed4d8c1018e82938ec1c41d15439272f119afa77232464a494c35199d9418eadd1616f2322a9188960bb556b9)
(br 118
(k 8 15 0x5195b5510a56cec0b5436ab2f45956870ad08ed7ce643c1e76282931267316641c59ab516879790d1414455a47542731115692b21b3b5093a7d5bc24055a24b392a1a15e63114298248cce4741fc7321a8549cec21a2153a8727e63238394626731474306524463a04f4e87350c1cb310a58b064b3b5ba6c282455632f5689b1769f28293839290ab98c8dfa4351513144946ab60822e5f1507d8aa6222d832907da0c756eb9)
(k 8 12 0x1091299da368723646c4ec1e769320e41e4641d261cd3e9b1360e92bcdc74a1e1213643a254eab13a275622d47d0fb410c12bb451a1412b9f43e8e2b50b52349f38a9d7a4acab131495ef3b04e9f6624ee1a435312ce4a68a6e3a09b8acdc4d9272b0bd4a4e643cbc4b8b159cee12b725e1ea9b91894a232f136252f545c8c92a222631b8ec1ce23f44d91655bd4a9a5229298a829f8d87bc6d571d11621c4c5369f3e89327cab84c450a27cab1360fa9b2368b2adeb23609330fb2509d5394154c9329cfb1103ea6e4a45bd41cc9d494fa4ecaaa8a7362c24948738d84f1cc979d93b5987ad342cce7290f74b9673b458f50ca21542915591b48c276b33ea4c9da9d334dc756ec9))))
(br 127
(k 8 13 0x1310bd38ca6974313152e86b708f50e966b11d435826a9d220b0d5bcac7aa271b131889ea1ae1a898f544e36a3226869133d6361933143622435aa434a1a6e98c45d248c7c94b98d0c25e1b2b5ba2c74a222dc8ea2289a6894a228e82f91d5c9d48898e82b79890d4448690d588539730d5bca44a61a88a3a6316e468a1ca61b05608c122206350cd5ab137c84a56ef53a6469b131889114d49898b1d6091b053d25318eb05ea23b11137378b75391d0dab9535dac1869232530d445d2ab)
(br 85
(k 7 12 0x24a53c6c9294f1110a5696e47c5c64a0a88c6416ea782c3453a22928609aa88a0d25119608c15ba9e1b1d08eb0592304b3888c16a8c126311355257cc4c3788ea46d516ef9928c12dd4e23cb71831376a6c4288bcc5235b82454f1d2271760bd41411d632c1828c11d3236a86a86d60c35dab9)
(br 91
(k 8 12 0x48d194149292c82cad1b24a68acc4ed4659853c351912659c94b64348da96958d59dc1d171d11d4a6768d9232872945bd450e76416363b460c165650c83a6291c6d464ed3109dc951d76c1c6aa0a0e9405ab679dc8d16b91ea038af526314c72512976a823e64b1f46d338e88c86346d4d12240af64b1d12946929296634e9f3313d6460c13e92550a1b1d24a3050786bb413a2c48d86d9e622ceafc960f1108ea5cc186c16769b)
(k 8 12 0x1317c9d23d5829b136bd050c9549404e94db546a8f58d8f51136a98d171720e41d417c9130c14d9254757307769134348da0ef56491341c1425cc760f4121a30626494459413b4b54dc760f5f6a86a8b960c360a0c9518ed32447be4fb133d4494e95e9dab90f5a1c6e2e9320e479aa29d2545e365982772529cd645c1e3a4051941493b54ed5c93b3048bc6dea19c7697b0746c8eb547c9436a8494e2f91252d63ad583ced369f)))))))))
(br 105
(br 127
(br 141
(br 131
(k 7 11 0x355052f45e8a16ad362a90ccc5e9aa5896a8bcb4589aa416a616224c876a97b215aa1223a2856293162285aa878bcf41a56e0fa6b5e9651a31d5885aa6ca68b5a9a4ca9a2e876a8b545df3310a1498952850e11e3b2026b0d7175b8524ea9b131a283c8b26f1847d4aa4c5c8ef509554c4a14aa1dab41)
(k 8 14 0x1334241d53e28ceec31524f83393e639ed6214d509ec3da7d6ed11295a846ca5a24c43acd43bca586098d6d6eb516ec37cbd41ed1545d6e3451516b3108d5493a8bb0c56b3e2228c8f11f23c8fa35524eadc4f56acf82898c5c49e8a2366296ad49693ac37c933292a0a8aa119e8a863cce9b1f11a4ed545093a144cf45cbb568ad22ea10ee4fa2e8d2ee9b3110e33d493b8a14c53e2862f3d6a84ce9a96b142d65a8f048a7ca36196b550a305bad8a69f26ed6354b730c27ce2b5aa8f947cc57b010f92627c9ec3d9f3473b8a326d8f130a18a82850e853f66207d8ad54405114253e45546c51264dcc57a2433d22a454fb490b5aa91550c04998bd10ea13e9275a89f28e2f316a87d1dd2726249c5d9eef))
(br 131
(br 93
(k 7 10 0x8b91199aa444d177ca8449ab44c5a28b8872d443b448b0b924cad96c5e96424d110f171724f5313895a8b9189b24c5097256a2c8799ac4499175052a4d94b5244d92645ae445a2e9558843a6d6a12367d9c3e8938498c4bc5c44cf649a2d5ad5)
(br 69
(k 7 14 0xbd0a184b3c19e49c867a33c9396c5c455622850d6a90da69315ecbc2d4b10c6bda3c4ca08b1849412b4a914256b5468ac44c50184af4d645c2c6630967c8c354bd80a2244456a22b119e2b4a1224fa34972d513184a4288af4285aa2b57a5898696283054243f5aa11b015ecc4262a16a9630d21b11428b70b91f542d515abd142b18a880a9286c1498a1b1121a43622cf2c48aa228091198af55333)
(k 8 13 0x162d112f090ad88a0a22aa16a887588c5242ad4057b3307da0a1223aa96889d284ad8b87ca84ad6788bc04498849a47d5bab421d123bd01a08878ba85aa4244b6224b537a8c5c45d0943a844f5418bab44b9262828543b45624550114721444224f99ea031715e315015184b8f248d153d11b4d56c257b4b1110b1356aa82c9c2c622a9998424a4b45632f4f4589ab410a6c455267893a2aad285aa20aa0c7c68d54a158cceb607518cfb4142447552d10869d49eb516a688d13a8d121268bbd0eb11724a95a1faa13e8b12b4a199a1224ca15ab54888a1848690fa1f5424a93d6acfa59ec91880817ce34b98af413e96d55a8cf11d9baf46797b238481d51521cf6414e2b106f7798e284cf2790a0eab92862ad5162848b91f64288834d4e024052118b113aaf6669b)))
(br 106
(br 137
(k 6 9 0x274a122aa312a42a2a8705acc4eea38a1439ec455571da5721dde63a6c4398e242f910a21e97311725895a50c568e0a1142b142863ab4a130cc45687b21d431599a2c2c4ad1579892a8745a2ebb)
(br 128
(k 8 11 0xcf2131527a1ac67a866b1722a88818d124fc269a44484d36631f13a5087e4251eb58b55d90910eb53dc9c469422e4bb908a59772119e7cc9d6a14d988cf86c844f99e27e9b1f8489f2dca319e8b10629aee2f3b23e1771f2228fd6d1207b569426116e63a2e850d6143713dc9c56aee621168f2b45693651ae443572a18accc2996e67ab62bc84a5c59e96a32b6b73586731d3630d0910956adc8fb1cf65d8bb0de9b098d2cbb359094d9a44151626d6a618c326c569ac2b69a7b84d6eaf23)
(k 7 12 0x1ac7d9ec853114950842cce631d07d568b10f32104d358fb415c876d2542296a198c5416a7d98c442c467a62611428516221d43154588529b154d91721d76525372ae9b1724aaee4629290c8c50a5f15050cdcc624eb54cd2f4450f3126e4cd37a8a422d451286634da595124f0948490c8c568955887d50b3ca4a431510e398348da8b1cc49a0c6e2e449ad43da84c62c4b95dcc6770d)))
(br 126
(k 8 13 0x8f9de7b1313390e9b045d5d372de6209b86ac59f5d1622c59ebb26e1633d33e2e33dea2b4b930c25e6e61c444bd3794ac61a475114a54d0b9619625e8971ed6f3133e3f4b0b12dd2e2842f57297a5c77a8c17a975cade961731f0ef588f55bd6cf623af516e678abca5630d4586725cc73bcf54353612a9f12e1ee1ab15dc8c25d3a5c91f1747b4450d033a2d763dc8c50be419d163d8abbb50d43cc5624b5492b4c50c74d88945cc57a2743dab486ac59f13)
(k 8 11 0x6b1ec35a66b5856a0d3723ab9a58ed9dc34ada76186a09a31547696f517a22eb622c4291a7b2f66610a8fc1484a3ebd9dc041de86d2d3b4f88ac4c89a5d863bd135e886a7c45898a2a8b2267b9dac445af55a2848f27c475055c8d6970a92b6527c845ca63af5266b5937474ed26f4d26e345724dd1729a5894c55319dc356f2f03dd6d8607b588975bd6da22f4cf17a2f52d9dcc5de13799d349d8b12de673109b9b84d916b19db3e1a0bd33d872d1865d8c33dc9c62829c5cb55e8b56788a8b3310f71f5bcec8f852d871f048af51f5b4488d8a83da342253a46b0c2f88f44af663338085a95a4c5a27b099a2e627caf43e417a8999cc5162a486ca5053db0c3ea024ee1a56b3e2711)))))
(br 119
(br 103
(k 7 11 0x11122ed5223070a39191121ca78d8d51ab254460e9b0a78d829ce71b489620e71b0989431b92a6e0e0b153c6c496370786c748e9458887b14b88a469b6a83b5114da74598fa98b55fa24aed3543dc448d8ed3da1c3554e9b86c4c4090d768a35a9291253d93e2572509faacecd3110e6ed568b307d8da7c46cfaa30fa2367348ab57a13746dd291129444e274a6d63090ad949072d483a863af5)
(k 8 14 0x97404a30a398a031b0b93598afd2362bcd7071028d93149c4990e48d37079296a2be2e27ca29f444c9459ab4244599ccf62bd0e15b3b4991b4fb16131121221a284e709569272b4a3032a1d627b09f44d2b56c262248caf1631d0a1978b12862f0910f137ebb410f4b12649c50cc50f1b97893a274b16b98c6e2e22c9b1364fc6c63a4e7b919310b32982dcfd319793126cb38da1c48d369f13f10e4dcc636930c749e4a4c523998589425721dda7b9d857cec4d9255789b1167b5cc8c28d5e5346f236875cc5e0227c142875c88589cbc5193626d3e4744dcc5133dc8c146b944e464752f177e839c742e6562268b43cbc17b4b4d84bae45ea6caf0afa5c9457cccf7230e64b807a87a592e6b5788b98a3a1174b89c5e0ed5))
(br 131
(br 103
(k 7 12 0x49474a4ab116292b545897b111538d8692a71b92be40b396942f992892a0a88cad4f271271ccfd9291b1d28d9ce2e2c42c5fb254dc741f26aad5662cd17488a58f6f93e84adf3254dc4c4ad4e2455a26c50838ba536b10851d2b14db56462c41cd4ed58b82449b74ac446a863a1aa28b4b39ab622224b11313ead42dc938d91e4f502a17cc2453916508bb5a8bb2269293a4851d143255ad2df2f5)
(br 91
(k 7 11 0x11104b95c141ce4a46d4ef90752f517a585f12c6894b7e9cc3452653c9e5649c8b9ce371d0b514b39ab62210e39ad4245d2b104bc5ce645d22ad6a85397a7d039c9537a584f62e739591721e36a17cc24a09fa25c84a4ca71174b92c8b94249c6c919ec45d23568959cd4e8b6a8a2a668b46ca0858a74972a68a4f54d5154193cae0ab911624aa12d49da589d1434d27e59a1e36f5)
(k 8 13 0xb924648e4e5063ae9039c95093d92311b848919ce4a7b508a14c426e46499231cd0f251768d95f1707397a461ce2e43c24e2f90b98291b7c81c5262bd1331cf6f9979531ed0507da08653161226c9d2a64af99184ea0c5ca2c102af44cb9a5a36a3116871018492b5787ecad1b5ca4e2ebd256929215c8bd3e66217af98492b21253ba63a4254b21289a2c99a26bb2124597621212ee95c90e8b23a21e123a55e6ba58b92bc398af5ec265693978489728b16a5c9623a8fd4057a1d50539a6c898b12cd2a244b95085eae422d5b094b863a4497578b50739296a754144292ebd4d9ee460e658c2425e4629d02b90a708153a5e5623576af056ae5160e6912e5135384749135d2d5e6f10184933424a5c4d1642636172a7226955da1e2ed5)))
(br 141
(k 8 14 0x1eac32128998680b548498689a02cf14e30d3f0526226e0230cb77abe435488a2f3113ec31ab09808adcc474c74ad8cf56e8f097e9f23e5ea3a5013d47c9863a59f371aa7c901162e967a9c61a027c92333cf912250ace123e5eab7b79cc27b0958884ba51322ebd0b31cc8784972b717284a26d5058a1c9b848a789b3c4f9622e56e4c4cf53b0dfa22ebd212cf17284b56027aa141133daf4cf30e024c5ea3d5f2a9)
(br 149
(k 6 10 0xaf10953b5445d015e9f2425da0fc84cbdaa9304ea3e221f2a77e89d25ea76ab0c4055a26d097484bd4f0910a93a44c36ab3c829f23546a8b342a4e911667c9ce121a26d13af961880b544ec1572b7)
(k 8 14 0x3a476c35013d42a586835cc679ab1316e3a502244af44d09948b75c8ed63893adc2e4af426032305790a772ce8f136ad6c30d12988869d3093d59e1867a986ba10f0907b6a96eb93d45bb0d0a3d55220ab930cf58a880cc492a02868e6495014350b093d4425d2426027ad6e4608543bf4bd1153e50ed509d7e9aac389a2c031e46bd98c06221da9f0da2e4f67cb0c222854e962cf25221a5ca150e3398f237e84394ecf74a6c1630d768166a186c250116af55b833cb79b8b74ec06220fcadcbc4f99c4fa8e4398e7b029d6291424b982adc29ca17ab3dd212b0d12b1905c922b19e848ade3f05098a1c7b50be414e4d53e8bc9d222342866a59a1c9316a7b578b529c5bc5c29d0a8b5c89f29a33ebb1784c05ab3b))))))
(br 115
(br 97
(br 141
(k 8 13 0x4742a63b310a728e621ce2b1f055aa4a31369a9528b988a92ac98a8c4c5528b8ac4c28d9e449724542356e42aa45488b51a8713112399471f68854a241f5a22457b151465e9274e91154b3e322b28ea1444552a30d15190a50e22cf86c144163246622919134645190b0d6789aa3b1325a8ec448e94b54e230d98bdc474bd988a3928bd27447c4d8af9222153317c82eaa45e8468baa988cc428c19d0e314eb5b5497b230914c44a8fb1154b3e3219e98c461afd)
(br 126
(k 6 10 0xf747c222a38f845aa48caadef3108b2ad52cf1014345596288895599f2739395f2b1ee1461365754ca44294554a4e9d1da28d7ab98c8af192a38689510e9d23456541147354eaf60323)
(k 8 13 0x1168ac4c8f8cf45627052628a8a986bfc11545af646246a945666a5c047fa02829092568cc1416673939ef0da1adc0ab2be4e0e34b51c4df249c93be42964dc8d46bd80867a6286a14b77bc9440444a627c90133c4e952f9a5c4d46454ff1f280c8c18a7b3e4c2548f91f27f9ee97135788287b55cac41656559fc44df21667cc4cf6af938225562253a15e51a54a192b3ea3ea968c14225a228cab98bfc5496a628af28c98a2c98aad1a23d234ec06660a355a24cf0ab8c95b80a3e7b1199484da8d9f2303164698aa4b34586333d3621acf2628c98ab355855a24cf11655aa5462970d21acf131496972914711646d2d8aab3dc4def11)))
(br 93
(br 141
(k 8 12 0x869f21d48d354b17e8909023f464c954238c1c2d4c9989253f54286bbe3a9b08ba4e3a8688ca62d52c5fa10a5056d6a9f4fd434c11621f454936814f90e26cfd1371d49c1e0ab90429fa3f51aa1828c986898a34ad19e43a2efd838ad102a110733d3e50b2483962b926c28d9e5c89aa3542285927377c243989b0ada0a62a9266848ad10e9509f82a8682fd23a909214c5417cb160e5253d45423692c11413aa77071922c4474e6c99984a56257e12714987551cc5deff)
(br 145
(k 8 13 0x3fc255aa1d4c92342355f29192c71824ab546aae5fb1925e12a418f7436a8a8b55fe0ad469ab312c46a962954946489558c244284aac5aab97ec34468ff7ca2210946abc9b1464d8954fae5ab0113e1094abf5623b450c251a2bd094082a29576c261a27ca2a12af0ed5896a9b6a8b11364fb5426d623f50e4fbb5724b4a08713556a4348d84884a54b9435db5116ac513d15752ee331768a8a973184887a0bf5ff07)
(k 8 13 0xfd3541dab12d5ab070a2b05fa7c8c1356021292ad82fd77862a4a39a048ba4d0d06324d2a28b1746b560eaf0d580876aacb10c18ba4dfa26c4a93620c9b76ac42d63a475da25aed4762e3f60a9383ae42b47b889316a91147d0d7e8809cc93608a72bc90a8a76a828320a5a90d76a4e0eff0d5042c7572c1828b906fa2a3a5cb04cf1731f7e8b90cf569fb097782255ad51566aabc4c421d5b1f22efd6aae6023f42b67b4fc4482846c158231422d0ead08b98a362222a93ab498a2a27d828d6ac048a88ecc5fa1f582ef7f88d18a9288d6a860a4c88a3492ac4e74516a3b4a12c4e612a8cbb4fd6ac243f5aaa08a8aa4fd82931192c51daef8a8c54164207d98aa43a89f43b1622ff1fa10e8bbf5aa47c42c64fd829094c5252131976ae60f33)))
(br 137
(br 81
(br 138
(k 8 12 0x469424098c931ec6aa6a2850d46cec60a4aab26a204752ac46912509eddf4b07fcccf613e361c4a11fe7cb0516102688c7354338df1b50c16324cc3dc1c999a31b548d51da949aa8b19e9497a6ad2c8ea531b779f42b4bd8d855d4cc72624c50dafa2d1a03e93338a2d7b058c88b1ed3341c999a31b5487511d8db3c3aca486b54bd21292aadde912124b531768c91925ec24d18d8c90e2bd9289123280af4a7a4a76a85aa9b)
(k 8 12 0x8c9fe77898a3519262ef84d5c6aa222331182ccc7c8809f2af9a83dabc7d4682d9bc355114a4fa579edde0f6ff4045a8b976a4b074d87caf4245f27fcd43e87b21a8b0f67d7f856a4444662a19f5f28d05b3784460e60a34ab4587510d33129444facf3dbbc9f4b1314585ecc5da46c83a2c232d5509ec908ff98af4fa1df4b3dc779ec3be12ab09333cb6125a5bbcf71b489052ad070fe8c8a1779ed7248cb333d0715f11b07318f65e87b0bd838ae63abc24678f71b17a67bdd36850c64da76448451c4c93d9661db070862b99f11a581f5ff11224cf082bfcb93dc1e661ec4687d3d93655c45ee4147b855c75ff311decf0b53463a524d182c1c17ab5988b54a53556be636a9))
(br 85
(k 8 14 0x3e47f9097cb1c949da2c61249c93ab5f23e4ed17a589221b5725b122b3172ad7bc9422d8a2668b3444abb55233cb315ec52a454a2d1e22cc70b352d3648bdd0a22c599f2c71271fc8d48bdd5b1120a7fa4e08b3b51e81172809a2912024cc45d2d8a8d1f253ddaa103dcce6aa5a255e1a250c1418a93a7be44591d235a2ff63846c442989ea6a6147c5ca718a509722b52325172ed7bb04a58af9388b8484463333119849194f6672782863d2c8c91b3322e4d613278084adda9b14b92a6226d433508f8b9db277bb54889294d456c46123448b1a2cf11e4cd09509a31526668b060a22ca7182d17f88f304ad11e4255a897c919116a924e464c15c937251aa3d98242a9def1b)
(k 8 15 0x839822a51e24a8f11ead5e88f21c7b22daa2ba8aa2c15b091f282ad4f7272022528f7ca0f4b49abc7ca125890e4141f5f34b498abc549345b1c4798224c444bd5a9da52cb10fa76af64a8f2d8b12f4589271145894bb494b049489167847a457b250fa768a9868489534b94c44f6f71297c8a90e292c5496a3a9291d324ed2f42457b253d8f9474bd38d2e0e2a43e51e234754a4f74b889072cc5e922588ed22d422f49121ab128697156a9112120fabd08cc14fa92a862ad56385c96329162cf10abd0b159859a3c7b3a83d984a9214c62a41f4ed478f6b367c44988b53d99e4c4cf19e98d2d0ad57b8c70f94788b839842c4ce4591e2c4a16ac543d96a68aa43460a2f4934490586846cc4cf7ba16369b)))
(br 89
(k 8 13 0xb724c8b7e85bc364af70f941482a1af73e9a32718e1da1d4bd3b63afd7ba6c649155e9264a47ec1486b24569fabd7babc434f731c9da96639ef253447ba2c869a327488838c986aae3f50d8ea8cc70274ea5ec75fa4b4fd162ed47622f74d8a10438eafd8c8d5838911aaa186b24245fa52e0e35602bd578508ad5e8956aabc466ae49455e02d59d8d5324cf122bd4d87ec045b9fb0da5a8c3d936c70d24390d41c6ac069667a2e1323)
(br 85
(k 7 10 0x49c9b2e4609cd2511d988b68e71d60bfc93888873a0cc5277e844982b98287309328ca1ada870584c644945cc5ccf7b8d133e0b0d117938c52863a13725989174451d8684c4c139a9c1cd6e60b45fe1155690a930852dd7a2f62a5559e730ff428cf398738aa8e12ef)
(k 8 12 0x29e6268a4b074341be0e868afcc4a1c1d0d39bbc1268b2453b428b72771917aef276918a91524667bf4f919212a9f45df30720e284bd8a96324b4b67bbce70910a41552109779ec8c9fac10bd7ea13230ea2de0b0739905153079dae417b257e8f941c8390967bbce621a7ecc477c744764a2f6830720e4167e2f5df09428d13248c9233f662bd54807d67a850264882a851a5ec262a9b0a97c8a7648f928825683492e4ea26284ab4b95e860ccd210a95cd060a2674312646cc4456921431d3f4499f4b523b33989d4608304fab7236632907d2667598af5deff))))))
(br 119
(br 93
(br 103
(k 7 10 0x11b3f4305da6487b88c34236a35a91b222932355a2b4649daa13ec2444d2e2371d18250a1aed83a6c64a3a22658ab652f509388927748938392d52c96a62fd2421ee97078988ba8c3ea1a9889b58bf458a3ae90a1848a19899258c1e660faa323b071a249c9c5193196c5e36ff)
(br 100
(k 7 10 0x44c57c5e1ac11133d846cfa7b84c444f91b44d561d45354309978434ab579eac18bbf42133b44486bb52646d3e07349c6e2f0713344e624353144e222269713350a22897e88322e768f713136284c60679d9cc4298d3e27c95262893dcce0e41c8b94f1b252909ea46d079883da9c9f20e9b86ccc4d956142ed3dc4d82ff)
(k 8 12 0x1fa1a47b88c4c689264754128e2e15a696387353c6c74a0e1ec476c707498c7283078d85f23a33a4efd23ae910d2855b1509b98a1ac12764ec49c5e8307999294c47b46c3dc1c3069e305079996b5589ac4569821ee1224c9f45dfa45498bf44f8b198a2e22e9f86b05fe45c979157fa2e932121d5175c87545dfe9f838b907b5c8b949c1c0b15cab463973074987b55c241ed317e98223a96a4e0eff9581370d609fa4c60eff1113f52e15a285fa51a5e2e276b9262ff83a4c608c15caae26ed)))
(br 89
(br 145
(k 8 12 0x7d24a9d13ab124a45892bdd2258c7487a967b87346cfa26d6abd2361371b888f71628ec6e4a2f56a4a4f516e274752adef1d1eeb145b3c52e227e89b8d91141c31cf63d536fd0c73d9371ba086096f0f16221cb7575830d14b86c445b91dae8f5a0bf5160f67e8fd41edec7252639570f15e51d8f4b1076787aadc475314dc1edf1b92b24458974fc24a7d3db1c1f458a2d6e638cf14198dbe0f1b4d8a157b5422c3dca33d9167d899113f47ba8c515ee8786387b7bcc697074d90717a56952434d5509ed5eed)
(k 8 12 0x5e96256c241fb31284fa9296a2c61216ea120e4256e9109f2ac7b48c9c2dcfaa91294c64a0fa9128682286128564c74678b78e8f72f42ba3acf2824c50d8eadcfa5a848b149daf44ed8a56adc74a62cf84c440a0adcfa5ac4498a1a2151583c7536d50f68d8f7559251263e8a5d1e4a2f6131164888a0f1b20ea32524a48d9363dc44fa4456af767894a6c49956254a125e8525f1543a2c2ad8e4bd0e4be0f2519e4450eb56a89307b4be1a43daa8703da6deecf10e7baaddb13))
(br 85
(br 141
(k 8 14 0x952e662fd1fa84b3c26c7bae4c9a082dce686b54f592893bf5a3231ea62942244a95b8fd262f54250a44c1374150bf50d6a81d264bf5223a56250c94989d2d14259f1d18a86a2613648a4c5ea4e2463a7313622d2313539a228d13225150e94e95acf84c4433d160f7458feb93d64616e56c5449d225c91543a15261528ac74f50f76aa3ab951884b3c1465bc266274af4849eac9098bdc86a626d5cb546aa628a874a459f1d39c5c33e2e53a4610a8aa9e263a4ad1128515b154983da45131a32314142a4d8e10264d051d15a4754e2b48ea86121431d2be5051db7a35a2b70346526d4686095a455426da0931214e98ec5c283614762e1ed555054e52c314a14288d56d561229a8d68c9ce608a8b9ab9ae12b731c67c5d46ff)
(br 137
(k 8 12 0xcf48c76cc47b917111113b5ee4458e3b516ad0a734622325162bcf776b0420d5e2d93148ca5c3498bdd16d518e56857ac48d608af3ddaa4c51119ead30498893254852461a4c5eed52d858ab47b8b998a2ad510d588a3c35aac14594c444c9489317687bbb5110a176b555e52c172a76a8a71428776c3c15ed5142fd76a232713128522f72d90f0ed3561e870b96aa9c6abdd167b088bfced474a58ed7eb568e3046091267d2e2e22a51e4ad522aff638679da88aa5eea3)
(k 8 14 0x60abc8bc3c8691a888c93b4af7e8af6ac9c6a8c54c5fa4653188a4af70c7a58345fec70ff7690d608ed6aa22283177ec9c649da22e9128290ae5ab0f3987e860c55fec70af63c3d174321e3fd8e7b87bb54878ff639ee8ba087ac3c6a8ee43abc6495e8eb1c2bc9b6abde4a6883b90eaf0778ec3c21ce657c9c2bc9b869fec714247425623314dbddda7b07ac94d11728b87925101459fa92bd4b90d51aa9d2f4a192a6deeb71ee4450d4755e1168b9eed51fa7bbb5723ddea22f4b31dfea3)))
(br 81
(br 141
(k 8 13 0xc1182a140439a2ac52465062a25e75152429a6631d18214ea97a8752468a9827d5c83e8b28d62ca43a8c5434d18ea124043e89111727a348562cc5ff111095b88ac248a86f83ae62e2124b6024ccb798c1c3e87d3a87d5bc55febd0de445295b8fd16e48942854563a22b2f48c4d8de252fda590a4bd018aadca5a2b175ca261ecc7121a4a7a98add1729c4c4fa1ed4e4f5318b9cc27a80c5e462dca745e62850b91f56e1f58e1434d2f54e4053d4c62f157fb543f4f76a8f7948d58887bc46263dc45d25c09a242a2a2146f0de689cd52910ea46838923255e85e8ea91cc511548b7509a29b8e89b0b79b9cc1ec7388a534b11d5097b15848952a45aa128ec1c4c4a996907a5c5c45942a7252889aa1a63a17b314b6024b51d50addfecf)
(k 7 10 0x10a8aa2c262ff4d8814c449503113daf47ba2e214608bd98d2c14f4b31c55fe455262967bc8c52d4eff3db543a9023487e9f5aa35453a0f333dc3fd114a54e4bd2cf617a6a90286c9488a5d0726250a1a6abdd36cf))
(k 7 11 0x989427126286c4425e62fd21ac1131839fa1f463cc622bd21a7b84c57b23262ff7e8bd2668724c50a62ff8383dc3582ed10d888854990d31d1118efd41e46243074444cd4288bf453929436664c50d76b05fec907b3f52e11b8ea2258cc50d20e8da85eecf07b578a721d8e4fd3331cf71ee838c77f99f4b278a70f67d1730d11676a850a076d254298bfc3feae8dc362ad5)))))
(br 123
(br 97
(br 141
(br 89
(k 8 13 0x62a4444aa42ea5449526116b14a8952ac710e219ede61157270e2734892708fa6a9f3985ea7c2da4e4e714e8ab1744d891a6a67459d40bb25489234452a7b54bf494848ac4122fd3aaa63a1014dd12bd88ba418492994734883e8ca8b548f9203114a480c153ab7098a3292bf6460512c682e926f0d1629095f32663138e88ca74bd05ec4e6b750a221b3744d561c49ac4d7ac5055cddd286c762227a93c649bc360a85)
(br 124
(k 6 7 0x77131a6a6a7ea7c22e4a2751d08ba5bf66217a8b62c4c49e822a65a1275ba74a998892a9a9d2f58b01)
(br 103
(k 7 9 0xd11234455251c64889a2446327d12913b118c953898d580cc42a4b18e868aa4d52160a25a3b9174f50c26ca942cde230d10a0e3114f89b589254b47faf44c5fb351620be38cc5fb1d0e227c8b9bc4552e9)
(k 8 14 0x15301105869eb4347c6290154882c351f4d868c1486c46861d31d18a8093722f2d748a2af6331120213f1f68c16b68901528bad871a9bf4192850c955d2d160c9428e2a91d6a7138e8b7a2cb711655a26221264f14e51854a8cea254891128d559dc3f53547480d04ea55a7c2a4e23f5721c47ea55ea8084d9fa46a14888898eaa6268b7f8531ea74a1b430e93c91168d6e2f3106ac06626289f74882c648c9013c9a213c770734e9725890a54a2dfb312023c9116882449d80c44c92f5fac511a1fd1245d464d88d314fd224a326c4463a6885f7eaa5160e24d9e4d14fba6b609b27dfb191fe1c5fae900ea40bfd169d2a65227d9213a4aa2c9b58bd68723))))
(br 137
(br 106
(k 6 9 0x15e539274307d325222f54e519ec1ed224a93a4c5468b09d9384890ab97e889468913f48d86aac4c43e4a63dd2c9e2e50d4c50a9b)
(k 8 12 0xed48c76a1a48e524c556a914e50d6614b19e62a913a5497ab3458989672933c6287118e32bd4d9190898ccc50d03f4486759b15561fe4b53732902a921a628979485498d9e12e811023e98d7a9b2626290d3150aab51862a5aff131a5c344b5fe2a61acf2021f63262af422e862f42b9f4b38c94b86923296b39290d234ed98ca45e92a2548d9894b869272a48504f429174b62aacf7110a72cd0a135a1a5c59a153a44419d5219d2e48d3142a748e85ec8c339473176ae44f6467c85a4a2b12a4a398bfd1644498bb4f91f2ff21a22dfe75146cf2028c9fe5caf53633c2563e8698a2c662324b14c44abe6be25aa967bfcf62222c5da9523a76ae44b53188c344c53a3e52a4453142b144452a488ce2631d263232631142acd56fd))
(br 145
(br 116
(k 7 12 0x7fa343fcb9204d15487ea3288d0c20552b7a5a7c4f8d58ba8c58946549ec4295b1aa5cd0cb7a5946166bd2d440ac47eae52e405372e4ad95b8ebfd528b0d50fa4697a92ca62280829b317ec75fe9b091202628a8a0d628d3988d56c7b246964748ec4492972fd42826c750111d92a6227f1d9bc4492a628083a91b418cbf552ab)
(k 8 15 0x1f25ec0445dea8c85cc660a1fef513a46c069a14545c5d2992adc12a628c54ec95a20f655d742aebb3126e1ecc555c744b88d1369d5b9052ac38af4f7458c93749c5353b3180c449a88d98a4e2e49391a6b47c9a24e6b47cf2d50b13fcb9445a2254b9988d1928ab24b411fe255562a4b108bada741455258aae3b317a8ada44950f55492b290af2dc515413aaccbd28eb611d67a53310bd2de964bd15164c5454da7498892a158a314b34aaac4a93a42916488915eae632314bd13188a74b923e1569d98b5602fd))
(k 8 13 0x20a9b2ac749aa23a9f5b946444ff10b173586aa742829d7eac488aa48c89bc4552a3458ed0a93ac75110ce5b9462de9628c8cadd0a54ca5363b458ba4359164d956d521a3590d458ff43536b736cc41314ec6482c3486aac4144e957194288b26c9baad52a38885ebfc5e9531d16a2355229c8b26d7a2f557117484f9165593651c342ad1a4d83fa5a4f016aa247aa4a8ca1a3550d2ad0a24a7aca50d548869aa495571d136a5957119890d35486aa435d347f901a6d2c6a8ffa6a7e9b8f91125288a0b0d1fe4a623311054288ca1b2954cfe861ab0514d2f5024c556405ab1120211682c4512ffad9ec2c498aa498a762215226ea951c442ad5222c9b1566728d3afd8c82868558bf5ea1374316a445527b3544d8888ea40a6d52a386846936b1086c5d1d25a194819bc4488903194591d44556475194daa5d2cf))))
(br 137
(br 85
(k 8 12 0x4748eb24f903dd2d36ed0cf8e93126c98aa4c57f9f31b18a4a448936b10b32a5222a49b50c759e284b130423aa160a6cb97685684da84c560d2df32511e117489eb1d67850c742866a8ed445385ca2ca78ecc5fe29c50848c651f1764826d42c50a750cd531122284a2cc647257c849e8a8ea84304b19894748c2dcad4259a6c6086d5086d474b198ae5dafd262434c54c62e12a44cc516254894343d87ca3cc23e516c55788933cc11f267982434bd30c942c58252cf6a70b19887b1d48559bb5360ad309528b1f2a72622a5463e51f1725a5e95a98a1a22d672548c4452e1a3e52a1ec76a6a46b041ee4e9a91af950886a3453a2efd24a1928f8bc9d223b5230a18ea4652c8548c4a942ed98bf5724c446b0432a84304da3c93a5083b5830d18225b254893b310ed3c8f6a127d2caf886b0452cc6a176a1536d5)
(br 77
(k 8 13 0x31bb451892ca4f6bd02d4a1279ee4a1edda1425e93eba42b5459a021f6321255ed2df210b070aec17686390d2843e8da3dcc49e0f250c949a8da27ad68f4b6aa4c14394d2d82444fd305621ec4c56a5c87b26ac1222222b5989317c93e964cc4c542ed4298c429d5aa354405ab2318af95ebfc429253467e1826121a96c94d15888d2c48da4b1d24af90858392b92bb44e852cc6ed4284ec94ed27b554246c285db070ed50a1458902348b131a3c7f9025ea7ea310d4a64a445a23fd0d769ed52444888a92863a285f21857a23d632522244562d1107429462f51e51d4b3dbb566cf)
(k 7 9 0xbd33c6497a5b1222f4fa7b1235e83dc8daa142f52459246c7b67a1422e2e7f8f6236ff0ed7f9ed9246c7b67aa46488887d8caf48887d8db25261ec3e636479a29111e838f93f5112d8519d47ca3a938d854c7492be428ce249553291225190a52d53113d9f59eb3)))
(br 89
(k 8 12 0xf94143a4fd8e9daab1362f47ec141cc94a1aa948a2c94bb63ab71258e8ed151142ed83c7536cf0b72c6227c882adccf14d57e0f2520ad19385b956a91cc9b16e2de1a7d2d45b832c1ca116250a6d9f258e9eb1b2322dcbd9389f2dcbd0e6cf2ae4a68892a743462249562cf2222dcab928b727cab7ebe4888cf83bb4a096a27ccf22233cab7ec65da2dc3aac42453a8daf441d194ea36cf1daab92c75360fa76c64bd5791d08b6890792ac44a4aba0b25eb23)
(br 85
(br 145
(k 8 12 0x1432522f270a1315fa888ed98a6c51462c7622315450f7277eabc4c5da10ac182ae4495821ee22285aa3f4222fd9993d8ba464e2dcc52831b7f9253f4a6c142156e93b557246cfd24af9137111fa266fd5c8fd4db56630110f08d5bc5e9a263178d820c952c5fe62941325428b12950633177e91d2c64af50a941a6e3f64a4cc889626a8fd4463b254d8fd1825096325163177a8d55c901475371025893759c285fa4dd5b2e5528b8e87ad24834dd0146d0427c692628d2c5065c93580c5dfee9)
(k 7 11 0xad92a539cc6288d1f2c5a28f9222a08c557e9a8d98845adc98aa428e62c534c041cc9a5387e84d54b3dd229c2156e1133354c05fe105a9a2f0124a4c4b9b062f0d0476570d538c133cf980a4e4e910a74953e10a92b1c928ff53cad26202ff474448e967aa6669b050b054e4c62e4c4809354c54ec17fbd47ea2e5b9fe11e49e1b0520298b551221b0522e1274b49c82a2e8586b5582b9))
(k 7 10 0x1faafa6a262b7ad8f5a1c5c3e64a68898a6b171aa7cc94d1c0a7c277075e8e92e48ba527ecc5aa3d592404a0cc47aa03237f91d3fd9e851017f84fae4ff5e882ae4ff3d56e3fc4f9168bbd5921371d23a8892d80bfd9ea9)))))
(br 127
(br 97
(br 141
(k 8 13 0x5499d1749c39a9c5395226ca72a662b70f94f8f9274d15b8b71027c97ac55383b9ed3116f1514e4a52af951c7c3b8cf3e464c54ce1fa519313e552770a982855a1488aa6627c8a9314c98a99eae0f93ba8d4f1314e19ca74d855af4b50e29d938d511ab50f9ada4e9d5b85b8bd234b751c7d525348b846a567ba6c440e74d4ebe4399153e546bd62c042355234652808a928c4299c42947171214a6b6b791847ac5010a4972b745845947438bca62a1528b0a6aaa85ad99c5189556d0b170a319cbe87a9c2c52653a3ea188baf68ea347e91a4ea3ab115242b26b6b79889d04a95d5253a2ea3152103294eaddf2f50a739854c14ce09b429526728626cfd3386754a2c5051a54c5c4fc9c2fa9e6213626d0a23a7ed6d52671565187e9535b45c5d279191711aa714e4891745ac45393619ca745d460e2671fb1745aa59ee9)
(br 149
(k 8 15 0x23a88b44e2fd354a497238ba46a9d23a50d7ecbc5a9622d4b13893609e2bac5fa8f054a2cf98885c95258d447574894ac45396351162f90a2589d5fa7b0b93445cc35268fadc478f6339aa749fa0f6fd0ce8bba5525bccc426964b820253b169b4b3d8c57c86887b3e553637e84bc345a89746c05aa2d4a915b6295289121b187156d169774abc889111ee9a434d53a5110f6b798888c05f226eaac4421a88d45d23dd3480be55e21ad50914251a3aba4534e649adc2d5aa2d4b1749f25b9ed2f270a79899e23e0245c43526970ce29b0d3da9dfa4049d21a52d5153602af0f6a76a93125c53b44888c5274a9a6c056f0f)
(br 137
(k 7 11 0x54a2a8b1319689499e7b1f2af19e7ca62a3a59170a597e62a30a590b431463daa6628b99c445794628caf3d898a345ccd51622a670ce53a8d36d50ce538f9579174c43b94e8bd2d46131a5aae7745d162468b25a9892d4c53624d170f07ab3e5a1728f9a85c8b12e523389ec5a4652e96cafa8e4997a8b98d2d2efd)
(br 153
(k 8 14 0xf6af0f64da8c45d374588b33d1e49ca73d8b123c539edfa22c39a9caf26daa1cc5c91154a2d6e26277042a24cf2a6233728717136a70b917e6229cb93d8912e62ab751c341318e9dc4c63a6721ea70b167c5dfaf51528a851d348aab62349da6c156e23e29693a3eb689047af5231513a146a9146c52e851aad1a23d7b318884e88ba3546579ac319ec8b9154696e8b05ea2e2a9b6ac042454e1126b1ed5215b46d44546965591145eb6895784dcd6a1d2c2a4ce5396e9b091a14893b9438baad462ac1b4894d88d215566711b3715e5585a9134351c5c51962b721a0cf312dcb8923a0cde3a33d312dc67cde220cf225574316f5b8baa516e9)
(k 6 10 0x28cd628d3645a5e2970d3d487c069ab72964d8af28c7b16a1ad5b4696e8b26e02d50f65195e2b74121f317a931286a5ca61afd071a196e4d8f617a4751f5c88d2f6034b5189f25e4ee9)))))
(br 93
(br 103
(k 8 13 0x8f41c83d8c3a4a6a22ad41907498e9105475270715a2b527113ec9c8b8e90ad93c06a615ae912b45e4f011175688d5ac1d262031751c6c2849b60a222548726e3e26d270955493711136d50b1aabf61a324b115a6491d45d62fd7a8a951c54a1c50c9dd22b4a10a122ea3a8a3456898a5562fd034ab6222c65a5260aa90a93491a6a88b58a6e0f3309abd50126c86a62fd3545093622e9e284a923a86ac5a2e9ab9010fa971ea80c5d4649d018d8ed068bf50645ac4a11498e87158874a1a68ac50ea91093b43b662691f51aa31162c6120e2a176a6e0f230234a98d9fa67a3868bf52e1524dcae0e27afd1527e9f62f13)
(k 8 12 0x839fa508989494353191c1d721fb2362a7c7e895a4689bf5421f2fd2268d56821df2ad2563e627112563e626fd11d44ba58aab0e225e4e4387343443c4d1ad50d5222a386883a62717a90714e1db311cd468d1aa27e0e9b4a846937072464b626fd50b243d53e1da7b4a883a55261154c60eed4b46a8a1569d3353882547149c1c44d5a8746898a0e831064a90738a4c41d2a41ce31b106214a15c9314352b2311796a6a246d198c4dfab1))
(br 85
(k 8 12 0xf519234468d351a3d4d18eadc1171d7a8af49c76d24b986a02c103463b317a9093242c59f2986bf42c62e9b96e109ab99ca8901a69631712946a3ab78788ba351d5184691d7e9433f62e28298bf5a21ce135b2b73363ba431d26398aba34235a2a90be770e623a8d2a4bf170b17e91aa72b653860a62a742b1dd224ca326285127270a7aa8c5949a3157a9052348bbe44297a13a9328c34af498be58ac780c6c7e87729e3608dae95250c47bf697175183162a44a14429f3110d250ca746853a34f962ab4448854d83451242c74f96288745c569428b2ba4a51d44696d146b04888c58ea5a1f2a19a88923a58b44a798bf58f13)
(k 8 13 0x53bf4889fa971073066653853cc43e8a798c1c9991b41d4e855e843a844cc99a869290a627d09dd2cc64c498d557a82a9daac711607d60c551a7e8538c19998d3611a7ea2c53a6d920fb4b12398898cd62a8b081538fa9b5e87b26c25dfa1317ea0eed27809744cc4a176a6c7d318fd8bd2d9e1f5171018b8bd3554e3d05f1ee62919335060e851921f57a3d51a1eac92f5360fabd62c5441c5b9f45b8e640552b50e6429014c62a3a5014c552a7a985bc044291d2f48d8a9014151d3e553074593109ad2ce246952e9153018bb3e36a3))))
(k 8 13 0x50bb42a5f31b4cc5ed534d89ba58c91363f50a64c251741414264d4e4a4962626cfd15a7384be445e6226ca99291734468a34a92129b7488ba1260ba5310e62268d54b45fb1d8da8c26cf54269621276a6c7b8987aa12424b1869aa8b1da3b52586a6c26e132b13a21dab1387839b444349d356770944c3f9232b9389b1923f56227c58a6dab09227051131232724e739289b1cd274dc2dc7392d1d3b84be42449b1cc98bf64a247273f6121f43a8d29168c7636b30d11aaed1aa1668f088a4c8d56b55da7d8984c4e29f0ed4688d1f4769c53eb50e93f4e2b11f2768f93b5112c51e0e2f9112308731fce2d5498f907198bb51aad10d76a86123e4509fb1d1926aa0a88ccc868f950963092662362630449502a1a2933869aaed4d8194e9919f3450c912ab191c35eabb)))))))))
(br 119
(br 105
(br 121
(br 92
(br 88
(k 8 12 0x8b56a7aff43ca0a624c5430722e0d71747c8bbee520ee438439b54f1b0a73b9a248d370f98bf443d264d893142978b90748c83b1c8ba82974589331c988811ee3e976886d117071024285d3ca954f1d09b1427b5789721e2e26295a7aa79b4ad45843d3c4baf44bab5f611640a14a510226d6d4384b0974f459b445ab54f150f63b94d438bd07a1c4a241c9b1dd426db284b204a513ba4a6f1d262bd17a29c97368a71ad4b3d14a1dd26ad23829c9b409164990f150774991d14e6d459370714e24c50a2c9b3384714c6b43a969e3eca689325e82e9126079a6a154e4bcc4bb09)
(br 106
(k 7 11 0x21ca3107a0ab497946bd20e41e8241e633d23e40cd629e5e50450cc5461dcaf29c9887b26e830774c749e8bd4f50210a3eba4a30fa8798822d2e7928c9e8fa87a091722ca70f25190e7d50c548fa324883ee7719b08204878bce452a4719508872ac2f91650a8c7da5c2e9464cd1b43d0ea798bf4438955788b5388ea2a9b0a13dabc8ba5dfe25c9312e7b0a52048753a2c5062a4ba6e0f21)
(k 8 13 0x3f47eca44ba622433f4bd2b83c743469a24284a52e71d22ed04879418aa134d1ce31652fd408c526e8ba8c50c841dca787ba63aab1a23f66212f4d90898a427908768890b1c9721e6b190fa7ea84f62323a4acbf54d28cc4a69317ea842d61242632d10a70ba974e8a72b297568849f67928453ad69b219789acc487c642b5a298c2521738a321e83ba4a106d4592f28e3231c9727687a9cf21ad43312324f49ea3cba42546d11422869a285d3218ea9423e323ed2e3fd0912f2f3589306b8b93b849f69722e52e12ab3c91907198a83151198bbf44cd2f8cbec4c50a4b8818ac2546bd)))
(br 88
(br 80
(k 7 11 0x5dc1e4241e4a8aabc1ab2790a948f82b6aaa590939504a4a82ad3b62aff1fa3f47ebfc7eb1c7eb554a535152068abb4fd355373108322e9298a564c4639ab49839a241d2b57898bfd030c33725c4ca4a4956b074dc7429e36525fe29b152b58e3f4ed4389da4e95b1d5e23a8aa76ff2af1b2064bcdd3709)
(k 8 14 0xd52bca2a3a8486535467a76629b11d23522578813554a27698c450920e41d771d4dba47ea2a28aaf22e0ceb52abfca59088aa0eaf92852c55d214e5d9aa4550763a9413b07909da7ea2a6aa6c8b88d8a9fa3f43392e63c55daff988af29445ace6b14aacbec94a0e31e9b2514a3fd1b4d89b1da6522eff2ad9229e83a4d8f311414684569e83b1e9ae984a543a525888d503dc85150f645c46aa7db1d4a4ed2b0a563bec63ba61231c769161ec2ee426923d545187b5d8d54dc7c909295053d22e2afb7fab447e8a3ed1fa0848526ad3f4edaa8959885ac250e0775d9b47b25d361033d484aea9b1114f1d08d9087f1ed5a22284a1e8b23a84a226b53b1d4ad1))
(br 98
(k 8 13 0x9f74c44358a7748a951c7427c8731e368b82b68255a3499262bd8a9494c44f976265573d8e868a62ab2364c696a388bfc88821d568d156c927a4f946bd989672828893228cc75e9f45093e558ab63838a654e7311a55a1e2a11e7f98f4127a53b2411f4b51af60f0916a439464248ad0445682409a32927b1d5587fa06849ec89283150bba0c1d3227a4250eab20ea764bd42128aa36822ae5243d07425920aba5a2507889294a9094751108d2262250c554608988a1e8baadd2af)
(br 94
(k 6 9 0x464a0c54ff24b1d262a0c2419e3dcc5111c64a4c5091033d8ca8c426821571944488a9488bfcb3a2225e9748c24f246511222ff12548c2546ad)
(br 90
(k 8 13 0x3d450c74569a274c442b4a123a55b45fe0fa50a7dea254a15788739ca0a427f8e988887819b5372310f24a74c455e445fe7a88d2571112f3990eed069235574d84a24848d12863a3fc749423fc8f56c244951e50bd4569d3111431d4c87aa9c7faec7fa6d921d2af2429b6ac1c4748ca3b037a92144425eed8c9ea81222ad08dbb50ea18482ee421a622ad23aa17fb3c9089eb546ac85118c853c85ea1274e9574d354516ba29c8fa6c45d208fa4c751911d4cc84e912d476324ed4b25635c9e42d550827b1d479ac4269a8723a23e12a309ec7632909748c893d3612e90ba1ac8f1f50e5189da349f74c45a2a5)
(br 93
(br 82
(k 8 11 0x792048d8897f8f54cc848eba44663605d90cf44ee3655cc512485ea1218d9029f242889031d74a9c4edd222e83d144ec8d53c6c1ed5e3f83d9e52eff0b274aae42ad1ea6491b398f508d27cc34d325fe29d561d34d40873c25170e745e36a29cc1cf3d849091f60e8124eab22e27c8e1ed2f079a6a7c8d3385d2b52eff90a548ba4e109739fc7a92a74a7c4492f8c9217aa9e362629511da48c998cbc849da3594951d61534ce4753256c85fea1)
(k 8 12 0x7a881a0ef568a644451d74aa44be127a87b1c43ea643e9932f7f84bdff1d21223b494c5feed3c8af42483c75d2a107d76883c24f514b399123ebfd323d44b87d83bfd1a1a3091265587d4c91b212e8ab111485fe25ccf849417aa64485fe2927d8483ec85ea8d3c846e129974ab4849ea3d47f8ff7ac54485ff074c8ab2047a9a28d1ea8a99e999488aabc9e8a198bfc1dcf627d2f0976890bfc4653181a0ef520e49d2f4bc259295))
(k 8 13 0x13129c53bd45947b3566289049d3176a127b3550ea11ea819217fa122330343d093d9036aa543549b3e9453fd12508fb0b623284d2c84a428cd6cf61ed567da850eaf1ea74887244992128894ea56891b06aa96630f23687bd4ff0d1aaa6274c252a3d51d23a7ac3c8aa3aff42542274a528c55915295f641c55c5546a10f5469097390713b52a0f196aa54455074c9aae95787fbb4849fe245daab115485117f9ea3a47d84a34889d222a8393b3dc8488ba55e4551119e509f63ec85fe0fb2f19e4bc8441e820e6cf4566ae984a641ed07578a3485fed525284851a3cfb8c942147190e71eeb2979470968845a8e221ec2c8d53cd54258973d861459f4a114e3f8f6fb90a955ac7)))))))
(br 106
(br 92
(br 127
(k 7 11 0x3ae725493726e8f8a99c1be363db9c2247ba58b545e36759dc4cd13458f68d82c3332990d1f4ff157da1ca086314c90a966b8b89188797c551d484298d71745897c340ae3da8697157da5c1f42994717358a12827d3d81f683151264bc85d6af15d4388722a8e9d682226908755895c25e425046d8aa1a874591b07f2b92e1b4bd43c550d7d890a4c7510d90a1d6a9b)
(br 139
(k 7 10 0x8920e8b116b11073f516a50d6459f61f6892963622e0e871d641ceb4890eaf031c7df623f3b0879dc049795353dd2fb3386b276a5c04206970d0a52c4aefb2988b14e31bae0e97044d0f3345835d3c878d86f7583790ea77da8c4c4e98081b696a78686b1d29e9fc48912a78d90d40546ab)
(k 8 12 0xad8aa32fb40c81a0f1d15e3ed2e47458c6d4e262599f6fd2d70d43cec435164ec91236fd538a72268dc34899625ac0e3aab116142a727298c4d197e88b2d5330b39ea3244a9e1a10d53d2d134ce0e44c59a6244c3429535508bda0845a9c5295e63197d9194344565703087292978c89786bec45521959d70749cbc25cfa41c770ae974587e8ee83a6c2f507a0a5cde49c5187b28cee1ed2e8b11640512b555c8c2590d48523474d613d909218ec1ca592b43d1f48d073ec068240483abe6626c8f41d2106f4390249c344855643c056a43d1f11b9783e8da871744da06770d13b8fa1e22443a9636fd0c643c1d4ee7)))
(br 94
(k 7 10 0x21e2216b113ecc439d2383a062a5150fb0388c9441e6241cfb439463eca3a46712045ac4627190ff43846e468abfd47010889f6621c4b11363e9131192844cc45a9251e4fb11073c4c874d9c63228c9dabe02b303e87d3cbae823fd621c632103488a319f133ec95178891b3ee02ad)
(br 90
(k 8 16 0x4c4a78b883a9cb3738814c51167845d477da84989192c30d15986cc5114484f6372f4ed9e4bd1183a9c236ed9da6a26a83a1b319790788acd0f130a5ace0e13d30a1ccf22e45df6a78c883cc511449212bb1174876c648ca0f1d50a9455a4621d66276b348e0224c087a2d2cd6e783abc8b88714f178c92f04f6671953c5e0e14247b3c9ea7c5894293051ce4a740c5c50c8c5390e588ab33cada1e7e22f1f9c851a1c3c9469f23e971186bac146eb88a0222e4207e478eb518872c6630d0cf2d94b1cd172114b4394b51c0542ff23a10f1b40d3e29c46e2281a7c89a068da1e7623a4de231b4048ec0d5640447533079189cc4d1d22610f318dced2323e4ec9991c04439213991d54c1c25692c46268ec0dce2630d0eb114041dc570ae37c1e9616469284759cc8425b0d888434a18393d3990a1dfe9b)
(br 99
(k 8 14 0x4354e33c4352e7b5689d2b453c3556285078ea444e94246d0e14e76c6d56284992ae3a9b19e4c822e5ea12650e097a849586a1d6239c48936cf5693b14e9b0859da46913f5571329e33e0e0a244d56fd4487d94748d2f4edda48d2f4ed2112f9dd04fab38c81ce1e89a0efd20e4c49dd05fb194a8918a7b3e3b0722629cfb1f66221cab8cbf54248c88b3cfb56a941ee762b451a6e4626491a54a1559190ad93a47011234ee4a48ddb0d73abc869324a9075089c843b26630d1fa8ea1aa15891314afb14658d2458a730d147012771105f4ecf621aed04f2ba65365147d09745692a545c855aff)
(br 100
(k 8 11 0x3da0e272ff3ac3420e9186a9c899fe12f3d12f0790822d2eff09798a44919fe1ed072469798a6e1a9520e7594a3b536a112a475420ed45ca789a85fa22ca129c44d12509294aa44476363b4a789a469b86aac919ce41e323b47d868495ce4962f072770d53891c4c8e87599c7b90bfc4cc91a6639c879dbb4f70d1ce267217f86b3ae2f0750abc21e261da870ed43cbe320fa39d37254644da4a8cc760609d9868244c644be328e88789a85fa07da0a4aeb48c27a96c4e964c51d4db9e0e29c54a1c25e4621e761531310f3b73a6c1da7b50abe1ab3)
(k 7 10 0x8eba4494cb0d11d7489b86a9c27aff9088da27317e8eb26c899d67fd561a9509b8387b28c8aa6dfe0f29b86ab48384dab5157f8ff8e87fa1c9b86a842a4a71fa9915250bb48387b2b6222764b20f23206ed509f6261472310f1b10e53dcf132464963b074d823689945133122230c6450a228cc0c8891d8d8994d92345c1d4ab3))))))
(br 115
(br 131
(k 8 15 0x1314545cc8509212868bb5c91b485fe344b93f50d919254c4a1344ad4347ea1ab9acac489a121ed721acbb8b857b14b30f6b916a92a6e4648c98c5426e4701425febd11b8c8b5495362751b8984acf49ea1b2f8485d89b27abb4cc8490c25fec9109568ff7e85992a175212be8bc25733d4b4ad2368bbf54a047a36959e8a17ec24909faff648fd1f4a12b4569431b2462b4a13162a344c590bfd3246447cc43e95b0923226e12b95ed041ac9b9188f0b167a6e62494d113792ab6122d435b144baedfe25b4b4e4344ad5a8a762d1627110b931682172a5988c917a9b2ccc53585dc0d2b9782e5262d4c5469c48d9a262a66421255e99e9b1524957a5cc6d464e45998a3157a2f53745142629a2ff0b54d84d94ab553c6c4d90a5eae6271d)
(br 126
(k 8 13 0x32484a64b91125ca94648b352856662a55c846e62a51925ec244355a6297aff14a425315eae696790b33e8c92f491acd126290f48d1b45d72166c93142b33152ae67a1ec8f17a6290929d731ba5a1c46e621ecb323246d76a5a08bb314b30f64bae65228298b1c8b9318daedda9505e99f0918e5ebfd5a2b4a10974c542ff14298a95764648ca9439c25664744ec8798a94bd5ccbc9184c54a57c8ca5c6d8e23280a6c246127fab57a246814045290945d7b6728572a315e4c5362bcb31312524c6770938a6e1a5048f94a59c245299e558a563cc52a4e492c2431d1b25667529373150827e3e598cf86c242ee3e86bfd5a2362ce52a714a28e471726a2ce5207726cf32998c2572b1)
(br 136
(k 8 12 0x47a1d12688b51525aa1ca32c5373112f24a4cd2d66156ad588449a34b484b1578d152c9c5998a68a422d5471d1665a94b2d5121f458c0e4a23ab5688cf59c8b07b23e971f0cfa5c955b0916a58a022d61a264b56290d1332f28cb1568568439ec6b2ad8a295312b56b4b2c5a2ff14e2accf5a8ad4c8b34c55bab8529662b59f6b1a21ed5b5f1564dd5c6885991eb531467ab61a84d6e8a1164db44449a2224b556c24344ad315564d88f2ad6703a38c92d45a9f45888f5a92d26d672516a538872248fa6d670d16ad1156539322ad1e344f6c50ab1eeb69194a26ca323c7b6788f22c7b59ab69713)
(br 141
(k 8 12 0x4dcc51322698ca4529415e95789c6417a855292f89c54989a22e434531aba6e7a2aea72ae9b89c744d972648912e49296a51a6e3a0b598c4c9108528e3a9b76c346895a44c629a33d8e858a541f4e2ad1322658ea1142a0932c518e58b462a2d49cae42ed4a9990bfc9a8b13245a87121542ed125112854daf6622c44dab42c4995095abb0b156af62a4543b4bd16b3d439928f112162bb5097268840962b93467a851429927a26e6ead52839ad4b11924c57a58a6c4c8995a89b5d962a11225089aa850d58ab59f09)
(k 8 13 0x22aff1730d1fe86c4c5c82e6528ec4e1a156a116255ab43b512b520256af4868ab8eae5fea322a8e858c4cb91da2e562ad86862c551d11547542bb172a305d926ed2c61a282bb8aab5fe2d71306317a5c9ee275b16a5c835ae57a86d2c31cff8e85da54448fab39ea648ca1a898992f445a5ca518e47a1a7bad886aee2a284912c59e1ec3d91ea50bd266827d59ab6132f0912863a242b328489ab5da52d9226c45626a358843946bd8085e9db1306789159ca62626e3a99099474ed5991d123132269b5ea3e062531513258891264a30de8f5e94b2c29964acc6497a2c4bd51850b2529475322f49d95647d36b156b3e1325)))))
(br 103
(br 88
(k 8 12 0x194a7123329929b111538ff48c88c6c2a64707222839ec4e925444ca4744ba0eff48d1aa34dc34869214c47fc360e3fcac9ff3108d9890d7fca5fa9522e5388784892c248ebfd321d46545d234248e89b9cbfd4626d0d45c4ea128a89b86bfc265371d83a84889334448dc75234d8a129c94a6691a6dd644c8da2ea511b91a6dfa26d0d45d1114a4dc760e2448691b55a14a529e83a3421522528cab310e4754aa10bb8da229b84ba47e917495278892314e92c45364a51117717528b349423d550d09d91c9faa893a57552ab3b195d311123178489eba446dd31111791a230d758a30ee9b23e50a643ad465d90d55c5c8f94286c25fead)
(br 89
(k 8 12 0x40424a9b83b247e845cc5212d60ea511390a027aa6446452cc5fa264912960610352a9d25242997a8bd294266420e67948ab61329091a5e25ea58dcc5fa1fb318189a94f1b0ad9488786cbc4bd4efd8989dc6c1fc85508993993d4c5194882bcc4fa2d4a524499236a143cbe12ed0ed25e2332f3e8898188b83a966241c809d24ed4e3a52f92a464e15a2b4fb4b4fc8c95a86a0e69122434fa4c93f51dda7b1524c8ed29c7495a99488a2a24ad5291b434fb2f898a5276bd2968d92f9b9f42257b253a428b1352e5e52e6e9289114a4ccbc74a7e76ad84c441f56a26d523d49b4e91b41c184fafd3a54a137250a94dc3456e271913a52ba6221ea9d10974a94849ea999090341c838651930735854c6d472525e41e2651c6429dfa83bd483a12e9489131367aa643a932a33a44d9096489b4c8c752c1d431d)
(br 94
(k 7 11 0x7fa3b070ff425114c454c063626280bfe0e872227e91d4460f1320e88871245119290723b118c88dbfc4c89946c8e02a31fe11f1312e791fe84a8d2211f13236479469f14a899454961275cbe22236ff3ae02ad)
(br 90
(k 7 9 0x88a3aa70ff90a024b4ed47542991da264ed0ea4cc75423b5114754ea321a10e39cbe1246dfe4943fdd644d4aa18e89f4744394b2f88a3c42490a6aff4c834c842768dc84e7097685594628d26694bc3992f75a7e22ad)
(k 8 13 0x5094f1b1124a942990978992a46d427b2228d8f24a929122ed21b1128f1d89a3c3d932748993a54e21b293b44cbfd2a089c7636993a4a3508ff4247fa1a5389184ca44861244c4dc85fe992125090790a9443486c85fe4bd2184bb4424f64852f44c89a12e94c848d13348f255d9d3b2772f52c455ac71362023260eff11d3ba0e9b549070949db317ea5483ba54a1fe938a58bc6c2434d7f88dc842669f138ec1c8688dc25072653652ba5420aaa1b0990ca43d6524a501284554d3217fa6445c83bfe42a521225f13508ff43642ed1322ab2115647c4c84ba4d224a9dc243ec4cf6424a597c455abb)))))
(br 118
(br 126
(k 8 13 0x1120a4a1cf7135093d44c3da855e2856222649497a771943a448988797a84b159b241633148d3628d130e2b38c8848b389c645dd0e21d6731449093fc7fa8c48a23132127fac55abd256294a78d814f1b98a32a5978ab89816250cc6368999c977f889a329eabc68a7a7d27a28632a58baec5597a03e9ed0e4aa5f1908788a369792f3e91b4acc54a1633b48d5e4bcb13463a1194c52a58cec98a3256cbe12162952b48db45fec7)
(br 136
(k 6 11 0xbd09b5ea244d84ed0e9b5ec9493859aae26ad3442f4b54481ec9f8f9672128d1312b44d564fd555b0909b5595258844abc9b10e8f5a8af44d5b0d)
(k 8 15 0x1471740c45d470d21a21ab54a90d1461a5631523e7d893868fb2156bfc45c5ec4df631e1231dfe0b32c612951217f8bb2ce12a10484faff5db453223281a9494a1b130c7448bb4b8bb528bd31cf618e7b59c2421a8b6384795c52a2a6714a505213ea5d76ff56cbc5d96244d9226c2b4a38babc2f65e58c4df6157131671d2b444d7a8f81c9421d27059c650f1397898a962e12a44d5a68ca42b8bb2ccab27ca721cda26c5a97b2f47cc429e62509a31d8189da1c63a4455a469da6e1a2ad3b31c8a9122254aa71925d96a58a54638a74f89921e5e26453932879dacc5596628c995a8a50f63e94b270993994b175da8431d1249cc73d853aecc75284bd3e6715cc759ab6124c42957613e52aecb52c66295047aee62a11324f9314f51e63b4411ebb94852cf6129091f26cab63ab5ff1b)))
(br 100
(br 136
(k 7 11 0x11eb529c2f50e23d4e25e9f11e87599f44393e5894e41d6627c5e9eca720eb33e821ea697c1d13250f67ea0e10ea7978b545c43956a789c641ff074d907538488fa2747d4dc94f612755a5e7fd2c7f9571347c3420ea727e1225c9f7f844abc3e8bb2adfe99908af0bd98c2486a62ff0ff15e7ba5c1d0e29c4bbfc4b95e7b15eab0b32ad120f6ff83a1e26c5)
(br 126
(k 7 11 0x2bcff07fc4d5e559175396162a045594e0d643abd8a09721e332359a44539235988729c4a4ab91acdea10e7fa648115e59a458b411fe8b8ff086d6d66879789caad2323a132af2ae72ff15e5d9571789a8414e4a5234d9c61a2268e88b7fce47fc2542b1)
(k 8 13 0x3fd431d0a72cceb62c2489a127fbd4919418e91347c9413ec52863a2271d266ff7a91714226d3d7fa2e9f0a15593659a1e1218a50bfc4851350c744a98a475430923a21dfef54c90944c5361a84cbc5067a4c43ad6a529573d849294cc49c8798ad5eaff47c6c588eb1427b97846d666b07d21ab5989ea9b2366387aabe663d53221a639525e9629b2be4a7b9192b0a962bac359d662abc8690995898a1a9ec2636a714e2be1abb8b8508f6425d6970995092175884a84f6af1324b81d6127b4a87f2426325a868fa4ca127b50aec8d9419693d84871868b144e3a0eaaf1429990a6dff07)))
(br 127
(br 94
(k 8 13 0x1fa8890710f113ecc42972327b1b4450e21c972369c9a547010874d91e5854923a4c51525ceb84cbc08729937159991d8bce54612f2c5262630951bac84a6e0e22658a6c35c5c97891a596298c25fab90fb2c2eb519614c44793251c063647435846cc52d51c0446c98bad4709839094c5fa55451a271729651c2622c50b98a929075957373cc252223eaa9f71513d7dc25623acfb46e0216297cec47d6289c5c9bc2622ad)
(br 88
(k 8 12 0xfd28c1c56b0713d8d9314360e4348b91b98d05fa9521a8e88723a999789d13298c76362750d22e4cc760e4c498c1c4ca12c77ea84454ce282a58ba0e0af29276691099da2e9493b3ed1790a952e3ec2f90d9d9ec4852952a2cab63ab48e89b155154bd5a45c7727cc78d95507b4dc7c3dcc48fab6222b45d93a56d95092ab1145450c760e22e8ea3e9748ca091d9cc1c4d92343cc5fad110e52c4bbeceb94875c3426cde48d171d9c87b0ab3f8f645c543f8f70d0a310d4b9ec86a2c9394cbd5a077559473d22e3b98ead11750c763650509454459431d2664bd1d84a2f0d839350a22468b45d43390d19188b2ae3b3122e8f8b4c26622ba7986ca5fab9)
(br 82
(k 8 14 0x87518f547c6c505092631d4853707030a1cfa4bda311107449213f490a83077a92f262a0c1c3d68250662fd4a89714d42a427ac6c4244cd093dc869a8ec1c4aa26fd5088da552f284505178d8a1063524413e8b22964f50d060f211324852f8fa271156aec262fd4a8995084dc45a245422ca34be2b411a27aca451a5f0914b26e3f110f6558591e6aa1fc7950a3e7d90746cfb2156b1c0d7414c62a84a424c63a11715424d118e47d2f21568f523d2745c5190a871413452611fa09d546c78d9094c43d9432124248d1b98c74485233f88f28637418384f6c3092be9ba5a28c8f28cc4a7a6284a85fab9)
(k 7 13 0x12144c90a26991425a92950425e271d5ca8c7a9a250a621a58a0eb2910b1d5c8629333d9394d18b3d4c62e504b5135535412e93d4250ac5438d118a50a658f1b0abcee129188731e360f6d1898b9252c58b845d42989394c5a3138ebf410e8f5a90d16aa348513569374c5212631368868a3d2126e8da8c8b87b68c4d8b11))))
(k 8 13 0x4bc83a8c4d90226d1e8712f9d9d6556264eceb28e0210f1362a64938ab7594613e9126c4c87b23d3687818489d63ad0f2f0874dc8e0f2511e839075982247198a6ca380ad44d9134bd1223c1ec8f4393e21e5e89928a344c27c93399d72f11f2ce5e89cec479262cd560e6794fc955a27d1328c32a0e2bc9f1133daad128762c243ae0e25c932adfa2027ea62ab3acfb518809acfb3acb92ec83abc43a7c21e36ab17227c878d9157d9091730155849c1c989230975a8d8a202589fc7d97697172a31f61d6fb51962930f23ae369f2ad5b17))))))))
(br 93
(br 115
(br 92
(k 8 14 0x21a931e62249751879c843fceaa34f8f31e67926241c2d60ef3909743e87d2d66241c2d86f38cc4ea50a8d271d09ebcd2e3f4fb28d82304799833d3f66a3f49ebcc1d5124ba8c07d2d672a3b8a8225675287173ce421e7210eaa34fc1e3a810fd4a898bf44a8953a9394c5338bc1cc14f81760e56cbc45e0e9512f4ba621443b9d499c5e0ea349bb42771f26a9e9fb178093d4c47e95b352368386156d06121fa1673b83a3679cf47989318273b19672f1e61dc6fb1935504c185a8e3241cf3081ace632f107a08b398a8e3a47447636a322f0710941e3af309f2869796a7ac190a942830790879a0e853b450d2e83ab61212ead22f078684aa8436a623b5178394a7f2049ca6294a15fab1)
(br 127
(br 81
(k 7 10 0xbd1322dd015e9f42524cc3616226369b2622644c9faa5306824c62294a548fa2225cc194880a73154a4923ed2f47c3060685ca6cead08d9a897c553111b98c1dda4ce3a1498a94997a6225f4f90bb42727518c99a4a631d3e9074c46326536a1)
(br 74
(k 7 12 0x42460c8446d078485553d4ca6707266c190b248da4241cfd98bb422a99978a507d60c8456a7b158d82666685c542667b2183883a631b7ed04569318d858cc5fa60ca40753ecfeba505fa52e5a256c50e649d543a927318d8a5cb5298590d4c60711)
(k 8 12 0x1154dc6c284c58d92d839cc83ccc404895e8894054a28299628891154cb14ad1264765699c1cf33d07328288a4d32234bd0c681a64a522294a4d5a282991323984c9f6066b50854a02992224ce02a50a4a625d17a4c9ae06325292f4a98f6993983895a8d2f4a096e50a64c67d53cbc2254a4c8c1133076290750862c4495c1d0620e20e7d95a367db145b92b838ed8da8526112a516e83932609f43053e1825060e7d4cb146093546a3a4c5daa199c844c9035ba0e45507098c560eed43498bf54206f435370323e22a83d54d2425154454a83084a2294d54d252a4d5ab1)))
(br 87
(k 7 13 0x2569993659a64a510762846c1d42445073cd4a29450a35822dcc19486092b5b9e6a15582cd330b41e1b211da109a1ca55a0a5a2c5d0142c85ca58243452c5d097e9254a484d0c55cae220e7414450d8394114a4950255c44599564c8c1468c140ca5e6951078684a612f322efd41c8a98283c9483c352a3cc8bbf50743542b1)
(br 82
(k 8 14 0x12f3cc98c1cfd444c10c11ecfa4d9670111d83883c85827ea847990b41c79c6501609417e8f388a541fb099e92d28cb712afd446024f41cd4f2f28e3228c7e937011194860e799196091f465fa88a54465214756e7ea868a810733ce421cc6090b3b8c93b4c536484b091d4ee433d2127d993314489e88bcc53b46c8446511969194267ac94a88ccec58c255a2c664cbc8ca543b4ad849fab10609e6fbb69da4c63b2150c6c45d2b808f34064228642d6e424fb24e36475e7215090b28d5a46cfd3cc40e6295c450b1094ca2279c852aab11b518fd2247e89da25e7194056623a9921285adc8ca2a8ebcc79962fd5089922a848a18cbcc22eba2665a76c44989475153b50632fd4a879967272368f88b28e66939333ccb397c255ac7)
(k 8 12 0x9f2f4992222dcf32628d27a99649311019791949546812624c5931b5ea9c3cc4f9ec79acc86c1d92950bd2668288ab42cd8e20486a6486a0f21119436c631e9ea38e85ba3679a0f211e683a55920ad2665f0d1218684fd06321dd0798c6ddaa120e0e2812256a133152257a25e4961699599072cc4360e59b252a324505591db4b8d88d475e62665f1512f4cacc435924cddb07509cc162fd41e562770d819e6284bd1e6c916a4450d649e427a76a830764a54444a14697aa313e4456a4ee1ab18d84a64b3f0f390a522b4bd92c2c949fa88c7c193259dc1c509624c53b838569e45e942a321ab1678bd44c6e122642f499819e66b12b839e64c41c56a4cc34a4a62a18dc8481919494679330d8590d17b3111a4c99ea18da8e3a9b)))))
(br 100
(br 74
(br 121
(k 8 12 0x20453d192b9032911e53c6c8388d8cb1c3ee528d91b89a6c4f5f631cab889610f6a10f7110fb39b0632a50ab9888b9f676cc42b8ed3d91758cf64220e8f29c4594e3ecc622ff1fe638296ed53a0e731f4f60ae1c51e464a7bed8e7d599190fb176634d1633d5283b67f3125f1912f458819dcf52f090ab348f61ec8d4c4e21f498a3441c9c8e70ba5a272d5091b25aff609074c423517291568da5263c2562f5)
(k 8 12 0x4849ec250d10b1f626759ea84885bd458616eb47c9419f1312731cf7097687ab1e1614e63c841f67a52c2494a62f57f8f5224cf2962f1b19e8992f0c749cee123ac4b5eb1b12d7ac362e12563c4ceb142a0bd6165053113199c349e92b4184fd2e67092123e8a5cccf652c86a16834cc85ff0704654a75bed0d23627e1af58b8529d7190fb0d07d8c84c93e8f20eb3a96739693986bd61644c731f5310fa59d1396bd4539f696a2e267073ec35fec113b305315296d2172d898b545c3991e23d57257587d24b5d24b4d8493b4bcaac0c45e5b132da1528bd2e9a41d1396b15fe19f4f05341cfaff18214f134ca6e1b11))
(br 88
(k 7 11 0x20e8da163a4361623c9779bd41d419efd41e6684a3446e3a79ad5ea3fc42d2e67a3c98b043fe97072664ce96b786a6c3f682758fd1fe8b9dab710b45e1a7fc1c84a4292bcd5e3ac5bb3c868fd7f8fb799d5363d484a3b070c73fe42f33f54aa1)
(br 137
(br 80
(k 8 12 0xeb2521a3ea3a768ff18f1d8d90d4265e99117969254c5da3fcc78ec1c9795624cab8e8972950712e83ce5fe25d072962efd11e23dfe20d9e23d563db0424a4c8ab60c2e5a2647b8695312e4591e3dcbc3d91e1f5830bbe8839faff1397e8ff132c73ebceca1ec9b1321327991cf67d7688f1fa929ec31c973ea663a4115620eed6790d23cab8b87e98283883bb4f73b0fd9cd4c86cbd1d7f83e9ec9da6a8d23652cbde66b)
(k 8 13 0xfa992943d926af0891e68b52b1c0e2af1827d3d5321e6889f5528f0c11824cc34f5858c779a5c235e61ea5d3fcf63051145c468c752d324c4de264f6ff0992b9074c51a3d51911731263253dbccfa444c1183313d41ed568952a9c20f318e947888eb21a47c445ea522661ac124a7698f0785888982305ea3061a577f88f46c25a90a62ff4450ba590707678852627d111485317fa366913f55e8a94c2c46e327aa35e69b11154931558409fe7d4b890a621ee22ff262f35392120e41d1a22eab44c455ec5))
(br 144
(k 8 12 0xff448a5c1e1a992167fb0485899a34999961a25ceb2167fb04fab711a262c125cfa1f6ff44bcc16e8d2661a3fd123fcfb5291120eb71fec107fd2cfb86a64fa11a892329288d989f5e6a710742c29e3663bccfa46c85b1d1210b3292f23b0b3ea661ab32362cd073989f11283a642dd074f9074c9cdfe1567fa65d62247fc1cb757b147f845e370918e476370b23b0d3fc31d0d8e8837fc1d322cd820fb093ac398eb23537335b845d3247442bb56f0922efb41c608734c90720e7342841c1cb730666ff073848a5d352d20f557fbccd6a1)
(k 8 13 0x10d4245784d8993ec6e12ed21283c74579073e94a3d444abceb62c5c8da3aa0854932b714e5bc6ea645c4fc1c83a9c8698ab799bfc1f6363490914eff3d825cfb0911747d32f511b3ea6e82f30474f55398b1b1417abcdfe4951d838ff2369b868c526ca51f68396e79cc462d061221683a6c29e3645e0e504c185bd47a898c1c99b05ff0d0294f6a78d90d1f475b156e434a0c5c62bfe0e25c234faa707b2354ec579c24538cf2dcff3ccfa3ac4d94e3cd1e4f9f64a26e1b11a59e42654e0e2995994211e97232888f398a9c1c48f5a9414cacc928b38c8b71ec99868e679a84fa224265294461a40cf3989f4999e62dd325053120e6b4f881264989f54e4bb144b9e6474e6a17f9092c2992a44250b41d1eb30e68e9fea1758f31e73122298acc8ca228923a8ca854b2f)))))
(br 125
(br 121
(br 82
(k 8 12 0x45d1325231c2c542285671b98bf4938b9172b11fe89a4ea1a48b90fae9162ad948a118eb398c544f5d227c691124aa36623a4ad589334d53150c2444ca32551a14674cd53e30449d4eb3978a130617190ab10b9f9358fa5eb90beff4b899a6aff26a2b6528d0e67fcbd4e4c5431728cd2c4a97256d145793e58cf62e254a12b48cbb49aa533d0ee9e88d448a156d364e1427711a8946484a264564e0c6378e7557fab58f21)
(k 8 12 0x1a2950dab913d2e8b93169a2bcb9a08b92be16424b53142e9fab94fa0425e12455fe242484d2ff12aaf55a348b93114256c564e2bc56bfc9fae52e2bc85ae5561a22862aff1334c5278a9278cae53eed0953a62a42c8d2ac56ca445529a3a6c484d1306527d898d113d554d2504fb2114976a52242ad1f683157f850a428918e2b652b30fa9784a648c8a72ce625151b28a8dc4d3626b191278cba55e7f8972cc235128129a25d3659a4b3184af43b53d4a8ed6887f569131dc949fe974d8e924e49c9ec5c4267a97949fe951fea15784553e15b1547c9c3b4ad8ac5c4591547b1c1da71174da4288b56a5d72b1))
(br 118
(k 7 11 0x4a919509214655a22ea128c97a32fd12150b0662a50fd09390ab4c18babc5285e9329729452c5d264852f18325858c112156a9557130c1859175891946c7e98327233174f814656ca65e9714a162ad28d2f17498ad3044ba8d56b912e15a2fc549751856c8485a2ea32665891751ce5820c12b94e0a14c9f52f0d979551633908bac4e331060ab455926b93469a23c9b26493234e3290a5538a563c8636ff)
(k 8 13 0x899414055aa522658abc51bac2b486a8d2e15b2115e5cc3463c562612b74a5e9731e122324652974c4c25e5e9284099c7725e9774c257b0b242898c75185323c758ad17d8e45d2ea358828d5ab11014a82b4a6a59090b17a4fc7cb1a971751d35825350b10156c245389729d5b2124e28c934bac45692780af65e14b3d12a58a4c54e7a14b3d80a4317090b0490ab497a422667a505014855a7344d4a4057aa705698e42588bd17a55cd45894a55ca62611a2b4de2547d224bea52c546c78d84d54d8fa36a5025e9b2d8fa36bd18e14689a5c267418da5ea752c848d96214f3d079909422425098caba0ab4538978f89393d354a2634d46c405319aa9b275ec25d2ff)))
(br 140
(br 118
(k 8 12 0x5a8b750c6c28e719985bd0637071471d10742cf34aabc9385692a4bbcc52e771b83859a84a32c659a55fa2422b52b3b85a944c4fd798a32b4f3858952362670779a16a34990746c51c2c2849728c798389525dfaf34f898bf4799470b55ae42ce1611539a856e484a15688ba0e0e20ea112b2b7e890b3c5692a90a948399e1c56eb516e27c48682b7af849ade764bca367a842b4a15b98e93aae3620495242ad13b63a5c40ad4569314aaac4bd274ed2e4c556b914619f354c6969091b14ab9978792544a89751a4cab20eb7a0a85e70911e2052e1030b4d90b09528502284975cbcd4a57c859dc79c9c2e54b170b923907070fd2b4569c572974984a936fd4a483c6c2396a8f678a1146568f350a9442de67eae55713)
(br 94
(k 7 10 0x156f314e4b94b2f1e65995a41cf3444b31824be22ad529e43cd362169b8e8b34c4496170110b4da0612a304bbcc848f33ec2c79a9d021e6b3136719890b608a714eaf16a9b23629d0233cf342d1e7d88c4c37a0e848b5055a9d4a2dc9f3ec0e22444889025058e97226ab7988396e4a440983454b9f489ad45989740c2616e9)
(br 103
(k 7 10 0x79a84b507956823e12ad398a31133b92ef34da342b442d134db047591385b451b2916a23cab0fd46aa5a211f1311e55a8c47936e90c751883a8d368d50c745696a2052e12e55a543a556ad15a47a1ab5758ad15a974dc44285e62858228c31e168b9e55a74874a863a20412e7d2b44ba5616c194894a5c74a2d172d622a5)
(k 8 13 0x27745749f4559d2ad1421d6ad3c87a9d6a126d468d0eb6095a2b4e952ca4508558eb3aa84a574c748594a2b5d63ae5e2942354eeb5181d5d6b51d6ad0ad8595d2b606a574c4460883a55261467d2844ba55021468d9a851ad451ae63a888849eb21136a315f114a450c756e3d4af0da3d4af46cd44a9727aca51126293c755631c950d6a728429e3648453c458e5a863c4ce94754247046a9e36409722858e142c78e8c1949bc4d51d5c8a74258e9715a14f1349d093d8ad254a146a3a29f29296a7a2f3514274a5b4785aad4af3))))
(br 150
(br 85
(k 8 13 0x44488cac2e5db1b052dd71186867a55fa3d4eb51c5c15b119da2e0b774c749086974c46564f517142b7056ade4274a4c3b58e2856ea38dbfc8b9312b4a1528d145dea4f517262909d218ab79ec6dfef30a62dd06798f5088ab4a15bbae863b48b98e992b4759ff111eaf34a8529d69928641b0450dd65c94aad18a1ccaf295423ac8ba955ab715ef390888c344c8b93ad6a768eb68d2451dd72505bd9dea2ddd74351c2c8b8a5678254bab97688bb149528456942a579847a351d0c5254b92d8f32227498a5c95b5790a5c47532c77f92947460bfc9aa522863af37a88895aa52225a9da9724a68b1c52d46928a323d8279c5e1713)
(br 75
(k 8 13 0x7b41d3d0a0cae0f2115b2f23e47e16a3129609fa88c4c63886ab5d64f488c848eba4519324451d5aa2eeb7f81267d628eb294bb211d618ead529367904cbd4fa508a12d536a385adc1ee268b92f28c31623138592f216a323a75ba43a4b631617137faf4474e91d3117f90d090ab62eff758f53ac88a422952a831ea2d5fe50dd64da8e162d47fa22ad04ca84d18ea5242e227d182889a29b111223174a8c1508ff31d5aa589b3c485fe2e52f45c5cbf45c8c13f50750bfe26097a2651bfe92a1182b985bb47485ac4444e7e9b22674abc42d134cbd51e344899177aab4a5948d13d456942a5638aaa3f2f14188a3a8fba4a0cf53b26288a2e45c468f54cd0450bb60f4b088ab53252e2e23b214456a136a176c4dfef3)
(br 90
(k 8 11 0xa128c1d297c062226d01859114048da0e23c9f88ba5febd046d47317f898a8428d264fae60eed1133d4a585845d1f132962223e0e44c8ea4288a2419d42a52422351e4fc1dfef308f8884ca854a22301435d6475ea0d285c44478ed51890c7532a113288ab5fecf2621431d83901216a152890bcc52c2dea0f226d470b10d4d8e947c45d624c1c51a294fa9b2425d08f20d424455a262838ada6c8488d2d36790fa4189920d4246c80a433314d90a234b4da8c136eb0d32b88ba5feb7)
(k 8 15 0x992951d23a26483529e44c9ea50e3aa322e4848ba8cfa3a54f1d33345e3a12f21680a8ce93e8a37ad04909d297c753241c8389f8d8f65bd2c808ada0cbc5b93313383a374128317568a58df336085b9072dec67310763a4c834cc844ca2f1352bfc3fdea18eff3d66a23663c2c20e9624c60cce4289bfd4a13652c1c90bfc23e262347d51ce48d868c1d8e44d217fa644d8997fba63acf22644c8d7a8468b74cbd6362644851346bd58e14b486828d22657c89d5e62a4840ba69f1d107296f5a094953e3a997f91716e5691d48532c725e8994b1bca5c5e42ff52bcc7996eb394697a2e8991d2e51385816e73a5a27450a5a5a271b0f622647498954fae60e20e42d469782654d85adcf390897abe23c1e274911b41c8aade963044dbcc959064dade4245d0789cc5feed))))
(br 90
(br 165
(br 136
(k 7 12 0x17a839662b59e2dccf09f92af4fb0916e9b11b2add2a508d5b8d14950233c9295a74add1e1dc8f44d1749d562de1aeb083b46aa628a54c6ba16f1f0d3550b78fa56e931451cc69a4044191e44ba57a2dc98aaabd0a32de635d3e8cf0d2ab095a5f553c8419a5d2b75684dac41d4fa75ade1aff)
(k 8 13 0x40447d3da6c24bd2127a89741e1a40492c2452c859e25ca0c94295d3015e839c6c75c346794175c9452c856f0b047ac5ea173071354bc4e422f4a72cc5bc1c398facf17a2c67aa51358b8b99093d93a5e12f313986898af456874ac420c7d74a967b4125e45e37350b78fa4eb79d6434a09a33d8bd361226a9908dcf5d2a511746d464f53574af6020e9266da2655a1d2a50c54cc1e7b411a262852932f39e8cf56cd4424749a53228436ba54a46ca314af319f0709b1a53252adede13252cf62f4d90bfc28451cc5fe3cc51cc446d36264b739a845999ead04f62e93bcd3eb9848ff10b2de422de369b0a34fae61aed))
(k 8 12 0x10108da8cfa23c7d24cab74898c0d1b20274a945687d74c243a4fa56bad6f111363a54a0d13d63a8f75875ba57a284d1424f50e950a943d4c58e84991e4dd164aeb5bc2c85a0e16ea12b61228d0b1470723683c2572ed12e838b325e1213225d628f2adea24eed0970972ec1d3e55c7572f31e647452c7c8da67311318e8eb8fd9d461391963ad104c9e693c1e3af558899c750924e14b1799c1c1f63af30de55c6e7a1bc971330118a3e95b119789ea944b9621073d1f54b0912b49e9a2dd5a1e75d3ec45d229c41936b7142535724ad3d74a944c9d21f4e90fb635b8b7093a6ba616519e6971734984c92e4fd6e939584ca5e162de665cc1f43e976b69779c1e42ff))
(br 133
(k 7 12 0x7aca475c9494a5692a541d7179a9438e94950e523ae4aa30a13455e7592b4a51d22b257a92945447a871d5cac426475a34956886942416e59aaa86a524aa1bad5a55425ca556d0d722dd0916e79abca6982b90778d88350d6ea5039ade86eb508ff24aa1bac5babcb962c8490a56928ff2e4287215ba94a1bad5a4257a4fc5ca5c50a9492877284d1a1bae3ae9)
(k 8 12 0x3acc53f50118a5689092b74ab54a31495578e93442c64ead75c44286361215b95aa515a508ad15aa1529731b84851a54ad18229e36b981bb42b4c52864e22a9518a50c5d5e131584ea56c9c8a93150d3d8ec0d722864bc2424d63150a250d2e7ec5deaf32429393d47517b1874c74a58c5908b774c44314e92991e4848eba56f63958d12b4a116ec525454a0260ba42958e5ba4c17d8e5ba8e3622b4b0f5a5cc4314952b62b3d1d290972536622de7b1b09718b5b9ea6317799314ad6724e14aa72de373d3a606ff))))))))
(br 89
(br 100
(br 122
(k 8 12 0x12258c0c2c56e5060e2644c8b15bca4ab818a110ab1898a10f7af8f787cc442ac6371d1fa091a0962fd948a1b044b9eefd21e265eeb755825e8697b0421e9707097a5848a5d32244b145ade1a1164a5325a96f92a1c92885244874c8b145adcf78dc8c475294c92d2825d212851612e8fb2522646d294365e23b417ba6522214429eeb723625e1a995082ae82854356209718f3b2665e0733aa3c0e7413ab1d2a31e272d096a669244e730d60c2c83a268790744d0fa590f12d4bd2e164bc58c4c52e4f0942c504b17ec0e521631342c89a13271fb030b192941939419688710e8b2324b519a0a5c7fb7c3d564242132f2c4ff2708b489093da1c4388522d62b7212878b10c11760687a1e9a1f47b4bcb17ea9e360a1849b487925859f48785052f2f0a1a0d2e1689cb46083590f2f508754952958bf58ef3)
(br 117
(k 8 11 0x7d8a0cf44f50efb97c6427e365b892a32d52de0626f1b4bc8cade121cc4f8915bc6c7ba5e2656e8f1319287d28682d583c742ad6a10eb54485ba6d073e86528e5ba6c8941e4a23ab513e5b9f42ad6a27cb73ebde331112d42444c55bdd331d50883d042f6c3090974cc858a26e5725226cea13e7d475325e99c5e8ca48536b706ad2e5a8e97b07928284952464a1c4c15acb51d0c1245414789741cd52de7625f371aa972dc306baf7949f6330b)
(br 137
(br 77
(k 6 10 0x11b1ce8f33c3c46d0e73a2c1626acedda43494b55cf0301ee9657a3a0e07d889ab4b1325e943392a5ceaf21a558f342d1e971258584e6172596a3a48dfa1cf5746c1f4754ca3e1ac7)
(br 131
(k 6 9 0xa5abc9694b92c2c24a87818a9133250f6a10a13d8ed1ad0f4b57b5429e7d232fd475099d92585b1c4990e125afb3e3b1b)
(br 140
(k 8 12 0x7d1952221d2ac10fb93a1ef30913d849a4422de61e697a2cf67d5383dbcd2f43c6c22c3ccba915387b46d0312d3f4a3a96ed3da2d0e2152eab085ced2f0fb2d79897a3aa1295fac7212139978c7a3bce6212a5288b46d4b3ea9c85a3ab5888872167d6088eaac5265e29e9652e8ef31f6e718ecf19ef725a9f925a5c2d228f11e638c722d4e46c7ec0c7db1c304714a8a49c5521f5428b43849d6a6714e2861e39e068b14e3f5f6c752890a9429ce2a911643a855ed5)
(br 68
(k 7 12 0x2bc296879a83d9ab357990325cc797bf43f442c6cd550c74608c124697b1c97438fd216c1578c148c3457925434872bd4242d83390ab81876b044598ed58691b3563b310af31dce858e709757c2d828d8ab25ac779c844754e23cab62847ad457a649da9c8b8685789163d2d2740e4b11)
(k 8 12 0x7e87d4c9822427d6aa8421e3655b1425c6f3e8e72ad2220645cbc48c6d0f0d12114ec14c9114988b5086710646d2655916a721ac74888322c7991693578ed3f5490bd889fac517a7e8672bddb2523631c8b97c350e0fb97c0c40dda6731c6a8ed7390397a2c14e43c6c73c0cf7768ab4bce731c97a1c73a168f86a441330b11ee7212549ee1a21c42e1a7b50abec26509162884ac4c12452a46cf34c4264ae2bcf6911e6979cec1262264a760b54fa264911823ccc1356627d13248b148d8e76090f22c97799aa95208911e6fb0c1538a74890f0f1da8ebdc2ad2225f1b3dd0e8b1521e61f5ab213053248abccb3d)))))
(br 132
(k 8 14 0x10b1d125435622445b90e8516e739e8889ce975318a1ecb11bc90962b70fd2168221562877692113e132489cd6f3d8ecec1cc854c4919e8a12164228485588444fa73a5b3c10aed98a1a49c739e8858ccbc2f4b0a664a27a58c9d2f7ebec435ce10d76c6c495cf074450e44488a52e74a8ed4943889b5bc35620e721d0a08786a4b614c9941ac7b86c1e5f030af097a5d324bd215bd3c04ca5ce72f5ed858a23663cbe32057d2e2231e427d2f64b0b29e1f421636ed039c9f298783d9f7294dcab938850ff278dcf52a2ad3118f2104dd36631b5089121caea5493a372f05396e9110a878d8872bc438f69193cf58a3f4bd2628896a7d9284f636979ac195223b5425aa1c2463631cfa11e8525cc776a5632f3)
(br 142
(k 8 12 0x4853226c7b6a93f43d6f0d18e31d620ff0f4dc1c2dce66388cb1d163f4b755bdc26262c849d99e1233b246cf3f93b09191b3ce73d8383d96a4cc84b11322665e58a461a434a0cc444a0f49282505321570f42cf46796e215574f29e21e899ea95ef1b10a46d3253ced6a98a2661a49562132c51330d03999e7d22e23197bc2c4a6624a45b9330d46d2221b1141c26692a7c6c8ca6210b4f8daac8ca95ee26d6303)
(br 87
(k 7 11 0x3f50f3b25290a32e7052922515ef197ea2214b35d0c266427b8694b83c8c94a0e354879277dd2e320fb19496220ed4951250b1c92a3283b5642f312e03dc35253eb55ce284a51123ea658e0ea25cfac135452912f3a288ca3c94b05ef0b)
(k 8 14 0x1330d09986c442661a8cbf50722292a0e8ca1a434f655c0c25efd4f4c79d8f64451955bcc0b12d956f3283237e8a721b2f10d4cbde231b10f799ce5853d9491b39d2f0ce63bce3239d2f86bec4947d5b8d543c3e9dac7838609aa7d494b516b110b739bb41ac7f33cfa5a833ce74b76c1e362528dc3de60d586b1d0f18f1b7d9111cf292f41ecb7918b773c346090a21b074a962ed81a6c4f5e68592346d27838a17e88b1168911b79a067b9f62241c83c6c4f5aafb1aa8d8a5c3d162158ef322279c0c21d52428a74595646d0710e97bf4e62365b5413ee1e3f60687116a76a8a0a5efd63cec83a060f6c7798fd0285413ed95fb2f3dd3d8d863bccd527a979eefd7dc9e32a5)))))))
(br 106
(br 117
(k 7 11 0x21e4b9075ac445a9f72f10d7d8fb97888ad498a230f3ed7a932322228cc0c4651197c1d6a3a45396b11879197da7c162b98aa323a5198187d94eb986a3a053d2d130d88aac21ac14c8ab0998783eab28750850a1d56c19284e50e8cb04494a5c343e9d2bd43c456b0b12947525050c967719818b94b429e3aa1838568871f543258591d0a18ea52a72321431d83d044e8f250c961eb7)
(br 92
(br 125
(k 8 14 0x40ca7c3c4a42ac45994a14394f318da1e1433514f3914e93cc626fd0a2a263e4be3626a8993c0428dda52d477983a4ff3725279a168721691a5e9e4a45e93176d1c9aa52a789874c8c3a4ce5252ef393c54588851bcc10f2b12990125a5acc51248c27e81ac4f32946d370d12e216732168b1e6974387b43c7ec0c919e7271da7989785d2d2a11e5396c8da066711b4394e8b898870939dcfc1168744d4f1b14715ca724eaa14e730ae5392697b2c9e5e27c8710b27f4714298bb50e739d410b133d94b0c73f43a9d4719)
(br 90
(k 7 12 0x20f4913d81a0f414c49aa7aa088b46d2327a93bce0e07da0cf4a0c760625a76a1cc185c6425c8b9e9233ce0e24c1965a8725e172109f39cab8e90308b43c6e5e10f4722646d0eed26290a4e761199fa369ca5a8704be97494b53943b045650e49c86163a6470d0878d90d8583ea7c4baae4701)
(k 8 13 0x85c844ecbd9192185a5c4b8f3435033592185b9c919e62271d10335c65219d91d3cd238d91d484498a32bd0f1985a842950e5b90b14b2c56f234b887a4c819e643616875088ec2d030a65bc355644c25c58ade07230b18ec3eba8b0209bc951e48e9f67a22c6f24e321369ec8e0225c8c89387a2c4589722e97231431b8386d1462ad631d22a0e728cf63a10e5b926972849db9e327d81d04476325590f738fd474ab8d87e95641d2f1939c578ab4b8b107d1b69e8745c3de6a709dd2c9dc3de6918c12c61612b0307f8dcc489a5ac12c55641ca0c3c87c4c8cc2c8e87d1949b94c0dce22a86a06751f44fd038ea5a48e2a6520683d0426e368683fc6e0f311e64ee160fa9711b43a2e5e42d2f10f25de683a5f4b4a92342c919e6859f475518a322c3d8eaaf89c6542ed)))
(br 87
(k 7 11 0x284b52764b521a589986b9c28d7a0574c8d62f5367d22dce116305014cb9c4da32a13dc8c30493a86324b51d49451e5a93c65218394122650697191da92a2a9392f213a61ef31823052e10ead0ca992f492932c17388b1f43ea643e8ea1ce7d90bb44385722c874cb1d422b2485daa108786a648ca0274af56b0b)
(br 82
(k 8 11 0x10b4056a48d1342dcea31074056a55c9c9888b88a029394e1da7f20222b2d83a2d424c5214449ec056b1b073c75422d60228c9aa7a8b2849ead6330314615a809d30f4588cbb4a308eba5014661e8b85856aac76a423b6628ea8636283111d32946450c7606b71418ca021133140479a1719202797d83e85144cc4ad1e685851185f7191277dc05ce08b89cc443ce6368790db271cc618ca5488a42ad1413ee4f01559151e697c647dcb422ca0a1e32506421cd138aab44be3689a023cca0c8e6248d2f247418cbf448e0e43c3ec1e6210b138cc7542c7)
(br 77
(k 8 12 0x22a28cc78fbec86886a856e2dc5b8ea5ec1d2e25cab07551a858f2310e63876a1cb731d5614658c8c2b8854396e2c60eed5096b1b20e0b7869faa310d4c90750b1e461433739c48542c70a10c739d42992d5473f858c72d48389363891a827d10aed5ba8636282a10a191ac6071d0875187da1d078d843aae0626a76a228722a90a1a6f55d037392312543542e72ac9195611d9ca852173a64508a13053255bed8f13)
(k 8 13 0x91828df687a9cf61fca31f6a75e852e22b524640e32a16784c91e37d2d2743c8aa3a456728c87b8894760c0dce1ce90841e468329ea350a647388ec654293638519da06f3e9daa38ca8429d118da06216a3a5ad48582592976cec446967b81b9c43cfe2c45ac4546bd09ac64ed50881d7c42d4645d2d6a40c8b55892c2d270ba9aa224a5db037392905acf5e74729f353b61ec1073cbd4221ab1089868faa1216284faad9288ca84ad4590b1e70f39d320ca4a5394555ab11e6466163f48cab66aa17db1d0f13))))))
(br 103
(br 115
(k 8 12 0x22c26e3a52c1f487a5cbe1241d1d9193f11d4950a8a925a5a7f09859114941f4de9d21288a3e26a307ea95164d893c448a85890e3dcee4f0979892c749ba7692a2309858888ad15a9158c940ec9b8589b86a64274ad79a230989b1c42d2f8e89dc35290a35e82b61aed50894d2e227d07b4784c9da7b4e91109f2555a462613d8ea52f31322457a0cb594d563251252b68a08750bb61a274992c4b0994ad94cbc2764a4a45890f2556c46121017e852e0e7d406223f5118c95b451197e8ad88aad4b03)
(br 90
(k 7 12 0x7ba365e90d15f52dee53c6e224344bdda88c6d0f130ed4466e3ce4e818bd08590f254495a2b4fb1108b28c3893256c6d0eeda5c24242998ebd4809014c919474276972342e0e23a518ed4760f31116a14063624f217990715751a2440cf728d3746cfb1911b5ec0622a5)
(k 8 14 0x244f51f5090a389bb41f62252c732969176a74276060a789d2c84c2d46bd14640e764261614f52def0b0b79dc0d16a510b46c7b9469b0f74dcdc81947199293784851c8d1b09b8ecdc89a1248c91a6e3ac74c89b0f34dc248688b4d845a75eb23588a721648e2a8cd3d091331d1378d8a5c55092c48ca6f1d798990ad9bc261691b1d4a21aa30a5c950789bdd031238690d40c9b07ba16470798883cc5138c92f4d53784c6ddaa111147499025325445227ba5bb5ee638fd4245393284c44509194c4f75281ee96f78993784bb43f64a484f7285da133212c4a114ae9848a5284e996c763629d2511e5bc744594e52c46063a43a4b7a7a94f50a1236e98e889b1cf796a64143198e9eb250b10194e7592b51d8dba66f0985863d0c6388ec94991317bbb52231c4c5eeed52c6c48831dd250c747bbd5323d4a545ade46ab)))
(br 94
(br 115
(k 8 14 0x1fa97bec42e1210191bf484bccb75c92f25efd44c84bcc2e5e697bee4e0488fa8f89a63150b991c047e8f341d0a4c9295691f5bc2696970b979a162e50b43931217091e67eae562172f324a7996e270f0fd41cfb24b0b43828a5a1f50711f258ca4494b0626af2123f5019184c63309131496134b89884a26a717250529a5c7df64a50912d89c64479134269725404a79f67688584ae616a309725297a3c2d51e5baac1e5224053a7b1629b04898313479254388726cce2dce76f2b82acfb2d45b47c4c424993d87b2acfb479e45cac44da8e8e1373709932a32495372918a8c897c26029d1e6ab1dab93582273d466527d09aab32584a1c80a9444e5210f3f44c8396f3b8c87b5063ab9538b90a5cd64b091258cc761703)
(br 133
(k 8 12 0x2e4495ee74c7421c9327e4aeb088ba4ce232733a56e445253a50f091095b90e5892524b09749133b4929d3098ca0c1cce9438671017490921325a5a1d463a4495d337578a2a5f19227257bbec5b90943815a795bc245bba4e644c43c296373784ba4fe21cad0879bba4b71d24dc53438e95bc95d60918e848adc5375c95eeab18223c3e88726e8a710e6818af28a87a5a262208f3e889a3d1221ca2abce3110a34387357b0632505194249ba36297258487114a399d67914a4d8e67595e89a2c45d23a446d0eeb42602b51ee748ab4a496c44609223ec66264b52925a992d5d6265411ee89c4424c7d88c64e98e87950497a22c54049ba5ee9161979d3198483c8fa3b47d43a8c8e82ea4632f33a441d19a09414661276add7297)
(br 121
(k 8 12 0x3e8ff414754658a6c588ae3d9372c43a622b54d9154244bc4d0f2825292257c9df68f074c456a2c5114c61e21f3124a2c64f097d828937310f649c7b579371124e81a46329d16f84a261232729df629ca526d6b1b07b538b18488da4e82504588b61bd370f13b4bced48820a1479a0c652e21f312365064f090b14b9354c5413cc545794652d2f4bc65f6b90915b8b52dca7127a396e5b819092c5133a4fe27f1323a47646e92c48490944d5a9105d14cb73c94142ae52eab)
(k 8 11 0x7b253032131b1074993e4c5255bbac2333b8188fd2e4675a0c9d8b74d899466262dc9f26e94a664643dd6972361ef1b9191b1368dc8ea640c8fa031b3ae5e40ceb1d31b4984d9d6711198d9f426e062949b8d9d6e94fad444dee27c3da1cb7818f72dc53758eb13144844c0c738ca954e22444b041e54a8987975ba56a15a62a0675d2cb144c40e8ee984aac438b94b8a5a74b9839117b8b952cb110a43963093dc8c87384ad636444839565acc45ac2491848adc94a62fd55ae60648c41e464665e97087888718cad48788cbf51114b48c95ee81846512a7232f78daae260af25f1394ab44a6367eae43dca32be27251468a8fd496060ca5aa4a8729e37310a344cf77e8f78d82e52f3f0e653c6cf797c65f6ed))))
(br 118
(k 8 11 0x2d450adcb12067baac738e73e92150885ad4509f61a4353eaf11e8d8e746d125085096a871f65092e7d86821ccb0d12e73ab56239cf710aa722a3dd0a7f25c7b92e9b11b428a5d652d4494205d459ed5a8755c4c5096a284ea42ce722a9691b98a856e10f46d0e7b94b40e266d21e21e267b9d556b914b87a4611984858c3d195cbcc2b5198487d0fa8724cb15cc2d2e50d2f2c452962fd23a849094393214a58adc9ca3292ab4c19dc2dce1831b4748d92a5690b22a4850b1b3ce32a5232466168dc25560e790abc799fab922a908f33f66246cf38ca95f6c7)
(br 115
(k 8 14 0xfd25e899213ac748e843c2cf35788b49d032ae27112067d911a586b97a3a4a52124e81c4626990a35b840e26ab8887eb1488a52af0fa41c55a24c588c4d320fb49d5a9158b044da22136758e96211615e82fd5284050d3dc9c4861b1d4c822d5ab12724a51d9288b978ab26e2299045cbd3226aa525e94a6ab156855ab6230989894a832f1724c87ecc5194854a1232558850d3d218ec3c48889aad3228f1345c44ada7656d3b9789d132495295894aad8985894b3b08756aae4f0979856d052528292cec79a7288856ac64a21b210ad348fb392232d4cc4c466822864a48492a6d331d0fa25d3a4963a2648aa944590eb156c2616089b150da79362455a4268299125869fa22b394255a10956c952223efd5cac4486164651f7ea95f6c7)
(br 121
(br 99
(k 8 12 0x13a25d7250c74489ea15b091274e9134255a918889d284918eaac928fb748a0c550b2855e10e89242ad0911f72156ca4568ad55c46261d228ee93d92185c3c568ad9abec7e8a7a84fa2937b24e8ad3d5b41848e93140a724e934f3c94657a863a9908b8e8a5d74f6426162427b27f0b0ad464f648616797d825a7b47662891fa8e87b4ac643d90985ab49690f4766290bd5564549bc2484a3211537ab6430b08b4293214e853c93735c7542a521642c43d3e1215b25475130e9a795b093d5561231347483a2c48c96462ac8720caea3a650f65351d45c1c929254894a4a52512e8729612ad2425347ed064a29e8b276a78ebd61e2948ac9c4a4438ff2784a2b4f194123298994f51e1252ab5f6b1)
(k 7 8 0xe95b85cd05571d0872bd6a22d571103ec24f5a0a2221c858b78e88f52e82790fd29cca4ebed229909155893a26ab8887d95f27222558c594c4c25c8789793d0556f54c86543c2b62a4dbec56aac49c21d172355bd562c1))
(k 8 11 0xa54750923a84aac55c0c1f582588b1264c58e856aad4b230fa26556eb18a2e5822e49089748b1492a863a31455bac62874aad5b09889192b55d4247a8f52b68215b2184aac1f50e21e12a152886a84f529e439297a8a0bacf596856c245055aeb3d61e2b4f52423d48e994ada0bad56c5028c734da863a484ab28612c74c855bac1be4a4364624aaba0bd42451d4248eae4ca8384e5f71314255a2a4b90f0956884a3a21e4b0f7ab1d630b))))))))
(br 103
(br 85
(br 117
(k 8 14 0x3a612529329b20640d3aa7121529aa24a4cbdc91ba4969e622ad14a21b176a8f723291ba4848de4ca8e3aa1091c3496a42a14c8409321330d6aa6c42daaa12b64a2948d14a4650d6aa844654a88ab62e4a489c44d55388c8ff42e42a52027f88cba47491f1785cd45288f13785ba51b2925a3688f56c45a2c123a8a88aa3aff14623a94bdd070d4c91d1470b688831425353941a8e2e01963aa347906e9848952b4a313d8d90d3a55a4c4f550c5c569d220d46d191ac44688ba0d462dcd55384461a994a89935427d0b354a59a68686c455a1aa58c35091aa53c4440da31d135689113294b0b202859628ebfd1eb50a3c4e4a84885c944c8b545d194951f114a88cc5d2542444cf78d8f75bc7542c9)
(br 129
(k 7 10 0xd12b44455a6881ee22c94a9112b491b44d2ff11d8c850ade46304b764bd47b94613176c4dce4a5118c8952121fe4a91ab5622b43564aa10a18ec656e232c12dc6096ea12229564a44688f5284ad146d11295395a5091f19608c1254a1648509467bc656ea5)
(br 137
(k 7 12 0x7b23c48c9cc7076a5a8f4892d23d36f70ee49425492a84ad48bb4f624a912d51e1a256a443467274a6c858b1305ea444fd64a3d2e1dd6b63d2c49464bb4b57b89fa9f1147496bfd8f1b11e254a14c85f11c5a93d061d4768eb4b4b9ce245ee15a914249910b4a51d4888952b458ea3)
(br 145
(k 7 12 0x1273fd3276ab4d139b1c1ce4e26dee2c4e90d54aa958e5312a588b18b898b458e10a9508d3b582474ed42a842f8c77fab522304e918e9518e7ba843b8d163ab54a304b13dc3c9257b92a494d174b1d371b0a5638c741841bdc3a4909d2d163bfcf556852bdd421d2c709d7491d355ef2512152ce94b9213a58ed14dadc42d4242c952b54a2c4972dcf77a876b1c63ab42c62e76a85fea3)
(k 8 12 0x1933d254b122301142f70d17ec74948c92c4d1888d524cfd126f776864c363a9b15a509d24c495286ad22ee97e85a9376ac4602a50c939d213a5263249b34486ab4e9398854547351c24254e623d461cd3d48463a8ce99693d15f98a54a164bfc589d27a874a2cc75287a94a2dd36f74189b8951114aa42d1a1b1c90a1a28721688424b2869e55a4a9d31b23a305eaf73988ca844b5190de39cdd4ad10d12b54a2b4e70914b968689cc52e4a9c97e6e52c344e72da1bd44a51d9bbfd470b)))))
(br 117
(br 100
(k 5 8 0x2322168f88ad484a4a889623fd823fc92c2d6e9b1822469b13390bfd030c64be0649c256ea1)
(br 90
(k 8 13 0x222950a1a5f1156a5c88adc889aa7fa3c6aa22222b7a5a9c4b835632a999868ccce60976aa84959192381a2c434a76088993e991554c93f1156911284a76a94b234b13546abfc2c5ab1d0ca7fc2c5153f8c8b13550ba5c451e8321a8083eab44ad1ed18885bc741a55a4751f1135632932162849ca46b122e1f53191b561a17b2326b0b80897a5c978d192d2e1220ca510653a0408141a8616d58c84ac8c538a72b46894e7d4391f4b21a9711f569134c51f68a32354b186d7c86a6442e7e968a71ab1345d1f1194bc2e961ef453550d91a0e220673a949329ea4e449b5632a11238191e4ea369bb463aa3)
(k 8 12 0x88ab488c5c56adc5e89bc6d3610d60a6cad15b17121476168190160b45464049993274c34ad5b8d526cad10d28d5b171d256946d111756af45296245d5ab74bc8c7fa1a40448dff215287fcb49ba470d6a8d542d1d1aa1f5091bc998ea8c529336a8a38ecb4265ea475154346ac9451a6537235b86311d47a0c426167f95921b4d8b89b3d4d18ea8c42cff9088d13268ab4f58a84d8cad54cc51b463a28cb786c8d62a123a6aa225494a0e985ccd0925c4ce163a64688a95364754e5692f3dc84a1ae922e28e1681b554208f85a944791713741b4546216d145d5a8d14e22e42d0368a8d1a23503136478e941c2d4b2914a1f48d5187d508a786a06d510b21d46434d553c458319)))
(br 77
(br 137
(k 8 15 0x9db9c58849435828388d14ed5085a049d3550e538a746af6323b4d52c5424e4a912583a134b1314249687a32c9696bd73a8c52a223cca358885a23195e9096483d460a227d649a3390bd409fea32228fa5a5c0ed6ac1c76a4a9493a6aa8e4607d94a343ea944baf632f709752894a344ba963214a6a8d146a8e46246a564923212e7324223075389a90291a34835192f195e8991a297074a34d59a8a125d4a88c64235a29292583c8c86a1252ca52729988b9d5ac7)
(br 121
(k 7 12 0x8ea631142c3a4b12dbfc739930910742d09455d28c90b64842e526ac647fc5582454a132563332128e90742e5a42c5e90b0e71d5bcce32216bd73847450bfd6e83cce46a316e1a2b7918b11fe8492d8eadd420fa39adc54ac59210951af484ac5cf1b)
(k 8 13 0x13983858cc5ee13d8e404809f50d3456f230ed354b1918ed08d4c8b76a96276c8dfe04ca15159191596ade3aa110d589255ea3a122989cd1584b9c639ee2dd2e7391b64822c74c256e9716ef7418c73dc35516b14b4528a5608e95e8734251d5bc6441d824856e2dd6252d8ec9998f70509eeb18ec6c3de4a15552c84f599c1c21b3314d5951ad19090d25dd23444bac41f63292bdc7b92ee98e894bddeab7919153d509474265ea13268ade3a4bcb4a4a42748d51d3298689ad3e022c45b9630d16ee949463b463a142d124ab1305eb2321214a35542b7222bd8ec6424abd84b9d470b)))
(br 81
(br 133
(k 8 12 0x4352512eff3d58211a7d4955a1295bbd423e735b87d63c75a3232268491d5b8d1244a514a6a897889f4f56091342421d064b89aa4612ad5ec642349491b9a883888bd92ab612344ad0b16889d354609628f56ccc0df254cd5a2966b68b1e26e7034bfe22355115689d1373992581c2496bd43e87d4e8e74788d9ce6f1d68ad4608815a9155656223232ad5aa31cd54891518f193e85acd49bac61222b37106489153ec8c1f56b2d7f85ba649bac5ea1feb50ff4dd191332d3e92d0df3734446c6522b72c63aa1)
(br 141
(k 8 11 0x1d2ad07ea06b78eb444a96e4d481ca4ed8993584c6440d1168a3a3443eaf4429354a6062c64aad8490d1f49516260ab43eb442f6bf251d626e72068890740e3a0fae752c4387d539111d52573c0c88aa6264d4ad29c11a58d2d4e27e87222ad345cf0384931404950d26a90146ab5feb51157f9da2d4b78e886d654d4d4ed073c35196a91939dda1db191da84b9e6b132729aa629183ea6498b54ed96bfd0e11560bb44b5fed5068c8d375bc7522a1)
(k 8 12 0x3441cf4b83a2c919112469bc1eb71d0b548e0ef52664cdce56e6e4dc479425e87d5acbe970908aa8490ad483c8e96ff1ea738e745873a325ab444a44a55abd7391f26b2524b115ac2458a322d4b72c64694bd425cb791bfe970317a638c78c8d5919ce25c3de526a8a75ec648187d2b57ae73d8751a241cd61d52f232226a88d3558207d23d0ead129444faa75ec641fe8d3b4464fa43b558258a841f5a24251110e3ec955a3b4a52227d2c4bd3589295abd3db9c739115391e6a84391ef307d4e91f11354ff2dad69713)))
(br 121
(br 69
(k 8 13 0x7a897324e70ff3552e2228acc446c658e952164651a4652e4651173b4441d1512d9dc65aa1eb1563891c85fea152b04266a58c84894a43a3446b254e206a507fc8cd28ea5c296320b2a59090b3fd0974a35a2b709720d4a7a90325dfe1ea8d4a89511121e12d1738953d5924548abfc52c244ebd42154a3fe471d50ac42863211b358fad1888446362365d81b463a233037a846c5389f4b689cc95a5c1c4d63e86b2227d689421cd1f038488ec25110976892a50c85feb5)
(br 61
(k 5 8 0x68ab4a11da3b6127a8889aaa76086392ead29d7b1921229d8229d7ae704b98e7d2127a9cd4ec9)
(k 8 14 0xb529c0d184ad53f4b1fc2d89d9294646496a73a59ad4e4750b27685a1c284b6b15bc0c8985096dfe2c4849fea19392712358bfe063fc58c444f56a58c2444cff2dcfc8e8b1949239e86acf633039d85696a5b9a42b4d18892984ac4d515a5e8b5252ad3493e6a8b50a1acc24d15896c5a97a304d12dcb53493e19493a268f1a25ebfd626a9ae9644d1d3d4899197aad44dd422527d56c26169712144ce92125b56834b45622b48ca3aa15b86a91b19538898994bab48ca9cb70e7324d232522b195896a32ad232a7076c655a6916e5689153a347fb541a5fe488c97aac696c718e2b4d14b9070ff4bc4c4bc4488c6d6a276970bd3567b030915e8344e7094456b1b0e95eb1e3225c4ac0c5bb1c469114a90950c6d9211b88840c73689431b84ad5ce93)))
(k 7 14 0x24511226a75e91b0d523e27115a87acbc40a1a8d8f713464a1255921aa5293544468c7489a7a4c95b098dad5ce2967ab24688d546d423d5924c5ce4a46ad2c9dcf632a511a4c87720d4a2948ea9e324bc92a327ad2d92b71ea25da25087aa1a95285924c468c25ceb10515a31114268c74223455b91e8d9ab195284edcea7264a59a2b70fa39a3e124645bc8c8691f1d7a9091631d297117fad51703))))))
(br 99
(br 121
(br 85
(br 80
(k 8 14 0x64a2468c8caf8988d2c5fe29afb34485ab54b21043a1481324a395ed5898fb28f1342d4b192627f93548d3129626fd236235412c61e11b35899412273985bd4264ad5289993890a94e7091271d251a15221332328d5e28c2b7237f92387ba4e61aa429ac42c4d4b1d1325284d50e48c4c35a95aa3689ac4cff1ff310fb519d2910d6a529a4c9d30910b49e82f5468a31aa8710eb1568b129ea33a4a0bd63b15)
(br 98
(k 7 10 0x28c87ba495a128aa3a34509445312228aace13242c75d34134bfc15b418aa224552924a4b496d2da3118984e913111d2b7a361287109889824e8e940891a2b114a925304848e74b64b1144abc504d18e82e94689b451a50502f5)
(br 104
(k 7 12 0x8d4a54d0973491aad12195a123a63a263114242651a2649756c84a0c74d2ff1114a46b3ed311624fd2d46ba6260f69512ead226128712d948874e9824c49758bd48c8609d28d1d2ad9a87a94e56a352d948ff7691313ae98ea4443c88c4e5a1fd5a4450943c87cb5193d9192430912a90c3c2b65313113254db1146884cd493a5a1b6631173896bd406d35cb6971385889132731746b2864cc4c35a8e3aa5)
(k 8 12 0x2442964223b31246268919226aa59ac87cc54a58bd427522e910f4550b578891aaaf246261634d848ed32457b549b8ed3ee8e35453c44fd3ee8aa58c8a6c95412826b0c95061222ab145d0dea1aa48d6313222ff0b14e91b097484894324b2d212ed3db24739da286a73b4f6a50f63d476a468649ac4465fa242a587836a9626d598a547a852c84b184834ac5fe242ff0b1a0bd50925229eca496471314a15e225050b7a9fe4a627672c911242a5222ff21e8aa4af5069588a51ce43090ee418b622a912951713a19194845062a2375590bfc43860d15478c8a29a4a590c4c56522224972964258c25f63ec88a44505321332d88bfc4ad2e8ac25d2ad))))
(br 81
(k 8 15 0x9988b147fa26ad23a89b442f4d5a58c10889648f1827d569a2a51095694ebd14ab746c642323447b8ec1d1348eb629c3d60e7fa266ba587693784c66169710b7aa1222b1b2329bc2e3a20e8ad051342457c7532216f5475091fa8ea2b235888ca471323691bfdaaa12368895b0ad43c6e1206b52b444b9478ac262607d8cae48c8a568c744b8a0a8f198ac2468a8f1385b9c48d0b5792942c2f4b1a7c549187b39e66858a7ccd315ec657214a58c8453a463b4892b42b5aa58d3e67157f89ba667327e972361ad0b9f88d06958ab48caf667158489a9297fd2c688d74f0d6224ad486173f1259f858bf67218a8d252ad0debd8ad1e26fb)
(br 69
(br 138
(k 7 11 0x629722352aaf29c10a1f582975c825b4b50d829713160a352aa50876a896a447dbfca0c253239c44e9644e8697528871f6849ea95242a487d296a1a0e529ac4c91a6a84ba51aad11d4691d12f7490ead4c8e90ff56a1daa1ac9521611ac13594d4a86a91a96a6a97d3d0f6d52a847a92a56836ae4f525697a46a0ab52e29284ab5ce1ea9512f4a6267aab51a41cf511d959b452ab542b1)
(br 75
(k 7 12 0x83cec5896f2b2971307aa54a1588f54255a5c8b92c4b735e0c4ad1343d7293113648899f4b9296322bf3b87a9c839434dc29b21a1a928ccee1e2e6461628881ba74ad94a6a96d2c7a9725684b0dd833b89dbc588b15092144cf5292a2a8650e9b0956853612a523ab12328ebb5730b)
(br 66
(k 7 10 0x123568fb1314264858c85f6ff182262306830f58992f50fb48c4764683a8562b923a46d1314f0f9883cae4ad3d4d1948ad10f46b462246cfd08d2850e3b55d3cd2c8daae3f696aec4e3243cfb1ce29d1ad12e4469f6ad07dcd55a8e8c1a6a8642a5)
(k 8 12 0x1f6b12b464a243ece723436a85633104191a95588955791d2e47ea3ab1508952e4ff2424c9631356c8c568992deb111d536de798784aac4a7232ad4688eac543070fd445fe0d5324fb1957972325eac1084bed0f948a18e9138c9071f74d232aac8e421f719226889138cbf4649ce7d9318cc2452646162a69ab3398c3eba4c43c8f53447dab51a64ca43c8ad469931111a3eca15688d284c93ee9a15a8d76c8499a163b6de2e68d1db0b3e8873f4ed2b5ab19a5a9423b077498a508d53254e14287106508c146a54419f641e1ee95788d1117fa129920e7fb555a2b4a125221f29848c9236225555d27685d16329523284cbc4a61e142870c1469429516e6b1fa569da539e6322347988d2c42c79a18fbb190f46473c2c7f94efbb78ed26a2860f33172689423dc2c41c876096e6b142a7a5c854a73))))
(br 73
(k 7 13 0x74a845b841c973e88357ba57a17a76ced720a79da5d4a474a53554319242899623d4a54a8b150b24838b9aa85892aa798887254b15098a74897224b61cc74abc588b14a8b974cecf61ec892963617295173211729291d495eab185c3c1152962285a555e2844454ad15884a53b091494c52b90a271d0b184bf572e7)
(br 61
(k 8 12 0x127172a51ea739093d64a10e74c24f587ab43d51a24ead344f53c88ac9c93c25f6424f564ac443da21f676a549188787b45621f6b12326b090c2d4a344a4bb5630f5c884a328591ca5a764eeb63d53b85c3d5a971253e98a245f642c7d9eb1544464c9519a584ed0f4684f295f6ad90962234ac91d4251b0f109455624cbedd2af12f212e93544bd214ba9676242ff1ff150a593c64938a5264e70917a5895f25095484e63a4d5242a58ccedf612b270fa39cc48dbd4426622563223298a947d7acec57c959212b3350c325eb4b0f55888d74a96af2dea1a8e2c4e93d48c962b92624853137a96972714a23298a94f54a8f51eb31588b2d6c56d353190846abcb974cee1ea7)
(k 7 13 0x2bc64962a72dc2dd5a5895e2b4af2c4fe42666538af1135698a74913425436f15e3a4b184a0f330bd18248b54c98991974962a79d92c5895e212ad2c4af9d96c42484b243fe671d5b83d696c9538849eac939d626b044cacaab094ba6474af4875688abfc9112f095885ec248a9827d1aa58a454e1d28d0952862a45612b119258a1d5efb))))))
(br 125
(br 127
(br 81
(k 7 11 0x1612e5312722f49cb563e294bd272d58dc0429616748ab3b4b19c91f29c5893c3b5325596339162768b92b54a858dc843992f090ab94899983217681a55b290b994ce56248dab0d14b96a7e14a8d9988d1ecab1565e962ada18284c156b9cab1721a55ab19c8a78ed2c6bf332bf1f17a58a9e3613146b0498a9c14da4a628d60a8453602a0ab5ab15)
(k 8 16 0x2263452176a6490a26ab0ab22ca62e4f6b1084a2aa52ad2a15729898830718aa2c84a1a22e2a7b58d0c8986497a9b226ab2991314a64c844c5554ce4289a2cce22a1e6674b2c42ac4aa969a53464a6e67213d92943485c551313986a2ab1226aba1b04405214554a4543ca157226494852d5553caea0c850a8aa955a2432315b1558891c8426485528a52f62b134d884a2b430ff2102b69f298ac4d571b14e589422c5135689ca62b186846d5a8715a9580b544b63625a8daf426c7b46d5ad580841ac44c5124baf612e9))
(br 115
(k 8 12 0x2663991515b2522ad521a91bf45c93356c6eb28715e46d4a237234d8af418fd216d52174346d5695132234ed2e4a560c848da125592315f1524a7ec2506b105eb055e16d33568588b19cab4c1047c555ad546d1617b2546c8a97ad54d89ac6d571310d91a161aa7e868a15158da96621237ea94465fa8daf572135506371525e1218cbd2ac4b856aad832912e46521529296094b273478ac2c929159cc8e26a3)
(k 8 11 0x46d56a110d44d827ea369b0a55688c95aa526c529364a95b135589515622a9151c4c80a322ad424055aa50afa8ea32f66246d569b91b54338ad354833d83dabc578b15ca2c8d9213dcf69b16243a8a2c662a39189194c232f7a9a467b15e4851552d0c4da4f1b28d56ed056c24a63048cb54569211574560abcb9424e6182c91624555ad502850f152f4c16aa6c354ada1aae2623292af4d515a48e1a2b62a5e8c1183190ab5086f56c55ab1317a92c25470b)))
(br 85
(br 137
(k 8 13 0x449fc44a4c649cf6b0ad30616739aa0a1529dc748c12261a9b4c8d553888b9c50d5a60c2da34b0894c8a1254896a90d1aafd60890a955a1a41fad55095aa5428ff18256b9c56b562a8b262264d54492e1aa9b344996086ac3c93b9ed612e6909344abe8619234963113fc688c192c2c609a24b4ad2230d4cb9c859254d486ca531b5b56961628ebfc608a556c2c609112955ae71234a8912955ad54594c3262229d2513253cedaa425ce29c68b9c8acb5ff1b1471fa7bc8daa454994248a887246472534616142997f91522b252649892e8ac245292e8a82965b4b4e4294d71585b45cea3)
(br 145
(k 8 12 0x1db0d1da4ac4480c6c648e93ddaa6887bc450d0f76ac6dda9b080b552a344c53d8c5284d15b90b1db0d51abc98a022643f662ed1013f4ed98b552a568fd42c5b87bd0636d5509a2a508db54528837b9d2b7216a3508588a5286af142629cd470b688d14343566250bdc21a996aba5371d1d21cd5a254b13a5a2284ad3a4d15b94f4063650d1b15a68ba48646cb1236e93f8ad3150d4045094950d5a628a514aad80d0452521568ad86bb414256c856e9ca36254b1a1b4616ff)
(k 8 15 0x1d27ba444c512285eea50d574a6c284ad24ea71ce5348842c84769ce95528689ac31922a712a53ac4a0922e97fd0c1fe9518a871329b9c90a21c74a6d270c94da1512131485128552895142b13a62a931098890976909738ed2728aa4dfea307934495529ea4b52914156ac44281a45d2c6826d5694d22b41252a54ca55fe51c4a98a7b0a1a38535a256c8450c65259d8f795835b147ba86a6b70a13441331d68a945090f56c26421fe849ec455fe49612991294552d7f92d4a52152ab4d54ad0ce63b4953143b5371b0a62848494a95a18a526e36991217692a50b548a9a212f216291550add263fd093d43b61a3b686495ea0e74384ab47f9ea4563a45612a10a1d05fe7a9154de12c526e39a2a4b5377a88915f3914a7318b158eb45470b)))
(br 133
(br 81
(k 8 12 0xc51fe89ab43e9da1f4eda4899354ed86a6cd10d15b8b73550e475134257b191157aa121bcd11d63a24741424398de48cd12fc75324951d23b152263463b235880df1943c4cff26e91a331d23a996aa845886b314a15b8438f594adc8eaf4fa23aa14c85257b198485251d5161b23465da972268495e23a7d42542505093b5722dcb92953628276ae422aad29bfc92c24a4a8a9c860c94d1a5a67130f63b5094b94a5ca6d0e11960a543066684ae44cd09469133fd0958ab48aa128eb4652226c128430626d11129b4c88ac948ca1276ae476a1244d0992ab57ae7)
(k 8 15 0xb716e87a343de1e6aa8460b244b99243c6a97a9714ac93d9ce233331114949960a9a4ec991d60f2d050a94ea4c8a53067699c8450a1ef75b9cc4a8a17b8ed5c91b1e4950a1436b60a5354c9b7ccc52b445b82ba854a99aaacf217f83a933494343e849532b750bde3b232460fb191234ca85aa25d7a182af24abd648990ad4c97b2514b1114a294ad132a18ab55cf131155b84ca84b94b8508a14badcbd8c8a12250729497648a12544555e52973211425c91952bdc46d72495eab187913095578975c8d158ca44fdaa8da1c4b9132555e22ad12850d58a65ce93))
(k 8 12 0x11948c49a46c90c949a46d512e132d541e461aa35583330fd1832d4754286a6452982264c1356964ba9d92ff12345532455aa5c892933095e84ba2a8d2f43fe2a9921288a955ae724648daa25d237f86b26c23aa110ead8aa2c2b51a2b5aa22d624cc344b85697b2f8ac25ce354bd1294dadc354ed4da3a7fc8c8e923475325885bc744c62a91bfdaaa1172264ed8691f7f87b0c1475424cd5a23b333b572ff9c90d475132aa12aed98bfd0a2264390d4dc245e92a5691d2b542ff8ab9e36a3)))))
(br 91
(br 117
(br 100
(k 8 11 0x10b3592343c6448c798890b9291148e3223aff9e9254c6427d12916b1d58bd4879414961608d47cb43ecc62e07d3587d85cbc859395162ef78c84cce68bc1c2aeab0b0e618caa9ce66ff9084ba4c97a9a730e699bfc4863292c2e1242445e63211ea958998389cc5cab8cbdc84a2eb18ea844c61e14347bdd29859314a62e41c4892eff20e81cbc4f52b41e8298bde3a24b4b10a4e8931cd233d0e20e7414c9314e88e9cd432f8488e8ee3ea641f50a1f52e2173309920c24e69d246318974987fa17334944ea3b0939a8642c5)
(br 106
(br 80
(k 8 11 0x1f4ee4dc2c4b5177f925858931ce0f211fe959368389b4ac8ba6307468506469b3e8e91e4b11f55b1528a9689397a061bc4ec944b54539c5c96ad48b9f6171928e28e6e998fa103acc952d4656a7f87d137332b298ad64613374939a59cc4667298a8e2f0d2768b9595055621b2126e436e6a3216e93b874bfd03958929570b40ca09f486a06b54d898c3c25d2639a074183896c2d2f10ba288b8ea3ec2e72a0ba6331d)
(k 8 12 0x975293b190a0d4ca0d2ce649c3c5051752aac869418c92d5153f52e22b521a48c60c2c60d0632058c8dd3414b83a523255591d21719131389393fc98c8d8248d630d1ee52e321c47d92892d2ca3c8e1a2072b27e96a8b2374c456a9b0929d31122f0d5a8e91d27321a234b574a4e1e1d2b511d5ac3632a722e1078a883cf633410e651c5d2e2074121ea71312461b1755ae445d41398a1a471540d16444a0a2f21242505d286c8c48666a08738bc651a25b110fb41123464e7174b9255048bc8453a2e1ee9111e7992c45562334110d348e21cd030e64dd2cf2127257b9415152d74c456aad))
(br 94
(k 7 10 0x404e90a380b1488a02ad101858ad888ad8b82b49b85d051791a5c5698a1f488ab484ae439b14f22227d315ee2e45c95a539cc29ea645d7229e52932524252e9b74c3c85a022361245d720811030b92a46e94d848c94399271756874c4474c748bd054eab22e11a43cc4438fb258887d8e8889f485a230112585885c9492c8d2b88ba536b5)
(k 8 13 0x49440c734a54b19096d0556b90a52655625aa521a995a83ea5319252e92530d46a6c07337d147d8c8a6c947acb50d4c8f5484aec654aa11561f48d29a9950a020a755ca61aff0fa1f51a559014341fe61439f56a21aab081868fab553c44a29078a923808ad8492d2ab237a896c1cad1254b60248d4b8692343cab909dc919238688f8aa5af50ee5196114737378358ee8d1f50a12623ce6ad84d05322647aa34b082ca8dea970999098249502ab9481deb2468774ca8450899a4907a0bdc48d2241c39a1299a0ba4a4a865244694255d0cee83c863a4351548490a2a0ab39ab61214b3ea132120e1cc9356c551b411463a446c5d092652e2350929c84a65572920e978b59e840a84a0a9a8d0ab25e92999084caac2ca129774c75fec5))))
(br 121
(br 81
(k 8 13 0xff30425ce7988989c4910fa8112240cf63228a7fc8c97748446468d3a4f517a06546e8294cc51b1960a6c7a91a76a844da16a589b9194217b4117a76c2c1be831d55885af521252fd0fa98a831d2328ea630973ae48ea0e4c5417a8266b31d50909474609093fd1d83c456a23aa144488943150d22863a46cc44c91ac155b1440d114686b2221ad1b1b2ad4a41c9712e9b10b1ace646c9740d0255a963a46c475418fc0ca5c1c9493f14b4b96c2dea07d9ba3223b1b73956a525e1252c35c8cab0a58eb9d72d1)
(br 116
(k 8 11 0x83a1684b44c11822530b52c6414a73849097fad43fd0942d564450b2d49891d7fb45094d8b90ab2e49645d0b39c2468a1288bfe9697256839fe42ca2c45090a5cad2d88bfd6a13641af632424a0a3b1711d306828cc2d56af0235a31149492d05561ff114956a1728b2ac98a2a92a6e462f494929988d1a2a942057b098cc0c4d81ce130b0e73b20e4ba3a08d8eb454a8b9b90b14b3b24c11ad1528a58ea2c5292e60a6e5211aa524298898a3c9b4bc2426d2e29c4b93750ce6d152c7556455214a43c92e4d91625ca555c75730f)
(br 88
(k 7 10 0x20e60a062d52e9b7a89d2129721241abd42c91234e53626e1e21ca524c36a6e0643c40d365c9ff231fe5cc1c4452173881469212071d5aa9516256931ce91a966b1fe48e062e61e8b1fe8f92347e0656d1f87a6d2ed1)
(br 144
(k 7 12 0x76cc4f51eaa72627a9413b5fea108b25d4ab90ff3e84b87fcc5827d4d90915e27e6b4bbfd42c90e748cb54d8235ff2310aa51fe23536c1398ab10a9b2628394a73878264ab2e61e7fc8c3fd33071721f4ab2d5fec115611a3fd6a73ccd0f3988d428ab2e49589e39d4e359ccffa5a95160e65cc1c2ae97090e64da52295722b498a6d570f131558d611a6ba5bfd2ed1)
(br 67
(k 7 11 0x3148d9fe991a246572ed1821a3414c88792ed17689714184b15923d4ad236c50b58189b2ae1ed121eb9ac83258a8b1721b4ad445a262aac2d5162e52e6ba59a443ce657843dea84b149192e4c61ed15581ace65590f949fed120e2ae2a60b15168d0fa50881aac11b29529cc4a54a8b6883d65a92d0484881344c155ca457c458a2e4a12064a52587b445591657b16b30b)
(k 8 13 0xc92d426d925a85c98a812155673068a95ce1a3095a931305928b0e26088bd2d722949968a5c1a3098d8b926e1e10325dfa8abfc2ad5a62c244c6062f52e22c98aac9b87ae68246d0325c5c9314dc3d3e09b87a067eae4649a30973821556b9206879164c556c5036ae4b5266062652ed18e90b12e43c85a5ce7093fc2068f20ca525c4b9ce121a48d40c977f9030bd489cc29898af51e35a5d72ab11541d8a2d5a252888b45fe1d485a943993eed5ca2e9679))))))
(br 129
(br 77
(br 116
(k 6 10 0x46a2cb59dc8c576564ae121f425d0f478b555a3438af66311129494346ab199d91984c2c27f115a86ac3646ff)
(br 123
(k 6 10 0x1f663111318d9aa4951147488cc5574111d85c648ca4a1f42347d68cc6224040911ee92aca832550c75ab23)
(k 8 13 0xed32424b31649cc768889db31688ed50a1b59031bfd821db3125c3186923662c1649f44a45ac650d496765250d445fed51ce4c4c176919126e72ac60ad5ab3d23e7f91f4c5da344a185888a4ab522ede3d4ff1823d92eed05b53c4460c2cfa0b58ca4b3b22aff6a85ead4a096aed1fed59e8689255090d51e62ed03e9a28d0d2b598c441eac19ba2a94a4a86c2c1f4d198898942f56490d85c8eb2872166a851e63111aa3d51d948ea4257b0b8c8355418fbfd112831d12e60c2d6a16b312823f666ff1a2405255ec2c4550d7f9412d43aa863ad5918bd2944c57aa72524957b0b73a8c3b45abfe1a7a8ed43c94a4a8aa62e723e12e751b4791fe8d988ff50c8c88a3a4451d7fad5a212ea12527e8b58ebd48e8f24889d3d88d6092947d2f0d648495cead2e416b498ea4aa11ce475922471d5ac35aab1)))
(br 85
(k 8 15 0x1192b4478ee42d07092de4351145456ca686ff1da6a90b4a686b914a39e124a51d2128ea1aed1dad55c8a0a3aa7282937fcf424aed508d53b5723b511688ed3567a4c525091569722b48d1b4488ff4255936a3d3168ca468c8c761430b41a1c4750623a94bd4ff628a088d84c2ca0bfcd53b42174148cbf1d508d54750934498bb572a32325c8a70b29d95ad125709889192e492c261648dfee90e9284ad4654a246d529c8ebb57209153b25eaf7)
(k 8 13 0x11d23a24a8ec1cf56489ec761e3a6333b232314a1648792c5cf1b0f564929879ce8c90fa68e78a91d15b294652f0b0593c9ee5884a562c97a9193261243c8ca5c8e8f258b9d720fa970f258b9dff2b1da39c97849ea47ca77f8d11ab1917229dfee73d8ed314a71a23fd8ab51a218298cbc98bfd4ee723a6a9094c5da4e5317fa86361eac12d450c64e70992d5ea2d4e768d0c13294bd58a4952929a94c2494c75a28385a8c3b4e753858a0d5a20cb50e68d3b4e70e7538fa445194a5073b6893b5348789973992c50f2518b152b463a22229a5366f1168ad45a94a39b9c39e624c58ac98488ea52c511a2956ad113b53b25ea27b1d3b50b246163418e9297691921d2985a5d722b43f51d46b445698214d95c4491c75a2b5115569154748ea22792624454ab168b9c2534b8694b7ab25fe8b)))
(br 133
(br 81
(br 104
(k 7 10 0x11a8aa4a11b4e6468d948a5aac46956990a1d055955a943988d295572996bd42535d1574d52a2b0911a4b51914b378b82864673c6c0fa56ccaa12f94b374ca522347b45404d348e743418ee35a95571d)
(k 8 13 0x2c4a52d4948e925c4b61ab57f8997ab04a096a1f4214973e8977bc75098ca021064bc6425e3b2374af43d53249490bfdda48460a47254644569e4856a76bfc39d23a794d4da331d6aa8426d1923a96c5c45e327d6a8328eb2d768968faa53b48b91976b543b65a0bf1f1ac48a3a839f632bd4b941085454a58ec5c9ba330911996bb5563551d3b476aac60ca4809da2149784af5ceb90af1331d132ff91813c534bbfd09b08234bd4755741142252ff2e5822e5094752f3722222b411433a4fb297f874a4425d22909e63a2f57323a7852e22b52e488a824445092f4d505325abfc0de75265424bc760e1ccab08d8a93748e1a96896bfcaba0a64265421ccff2e4aba0c740ea9748ca5eac5))
(br 73
(k 7 12 0x849ea5cc3c64a323fc9b738569727aac521879192e487bd5ee1a2b12869cc855f3f0e99ca42173218d8d17b823296d8d33308d154abd062bc3fd1657a65cf070838c82e64274abd5615eb1738c51424dba49096274ae4f587c54425d2484f73a4ff6a83ebd4d55081f4b540993210b53d5099790921c8ea12505fe7d90cfd0f628969f456a323e832cb52f21eb176b544a61e3b65a8caf57297)
(br 85
(k 8 15 0x10f14262c6c25ad124b0957a0c345727ac8c4b529569423b8ad314a628492b14d13586aa4a2858a5352d14aed68abd062230d3d488b447ac96463fcb9116689ff2320c18b2d7f92d22f295c862ca525849ccf34b15a0f231502975c85934412ba6d554ab92aaad21e3455ea10af6092ec50af5090956856a5d734339852a2c22ac5469435286107e6d50abd064050d284ad09953c977f95ec5056d3d16b901755f4d7f88b132af8eb4647210ad2e4949cc4d973234b84d9cc8aae415d95a42735292b4852f091a25c9363454a4b852a0c772769b39c761e2849b344a5a7e234bd608d1528d14262a8357ba43044b9ad723b4f52955a495192954250519495364fca510d49519579eac141850c945c899495421d250c95371d28292bd646f7)
(k 8 14 0x13b11525daa689d4992f494a5a57a1e2f52f530d13a932306761d4991831b43cf3212322d497a592b4ed2987ba48ea4a0fabd8cbdc1aa3aa5e9617a52daa974387a9a250a1aaf15a7a8b586a5d0f58890a4b4b17a2f6969fc641ce530f74894b0496b55ee831aa5e982354c12f4873dc6094a6a97ae941896d342655f15121968af8cb5419c73529aa76932c150823290d2dab072027489bd35a2a50afa5919309213a4e6c15a84855f072321ce1ac1648306b2872128ea2a454c192ac492bdc11b4d3d94a60a2ae987ccc6a84356ad511ad19088d7494d434e915a3557274d14689d2ff1a2f5948f73a4b90faa11424bac4368e94bad4435627f9eac90ff3d69a15e8dac4e98eb44ea20286bfc2372d52bd47fb450e4844691b8e890d34e946dfed11a280a1a435eac14c83e9194963af70b54bba57b23))))
(br 85
(br 145
(k 8 14 0x1ff011fed1434e94d9724c4f51115a91168a6c7fab4294bd7f9aab9a5a5c22e45b557208eb15326b7fa8c5c942344d6314b928486272a30a568c84b2205214d8908c5284a6b462aff12564a226ac3696af05726c19299508ff62972235a26b398b92846898a5c9ad471b14a4d84350145b5572314c94450e2849b4445cb564208687956a2daab9475d30f15e7a8fd22e2be4ad55088bb54f55688b1316ac5d72465312628ec944464a5ab5536f7)
(k 8 15 0x26c8b14a7a8855cbdc22cf798a2a930d5538f5424d61aaa70ee4d8a6c451549529222768ed2f5cf31539e4888a58b8c5345fe6ba589b2129da2e505fe3fdce8ea9c3554e870b9345da738b93462e29cc5345fe6b9e86a8d1285da8ecc40b28b68a947a8a1315fec1908a114a629726b1da3d9316a864cc4a58ea9c4c62276a6dee730ff29e68c75423f51739cff10d3a85f48bb42466250a8268c75724445a9323b89935bfd8aa3))
(k 8 12 0x2223fc98af498a1a2f4fad591a6c9484ca6e46d103ea0e7a9adfec509b7f862bfe9630460a9c8e8c188b14d139952b525a52e829188d608af9724c5217fb05da57c7ec8c53e2a21d821f6468b9dab91317e92386c749889b969174ce46ff6aa844c6122f5fe4249087b45692988ed60bfd4223a94c25a2182a73b50d0bda0853af63b070a53990b090d6476824a51d53a1276bfd72284d126284af50717268a94509a24c4715ec5536e7))))))
(br 87
(br 117
(br 100
(k 7 12 0x3fc1327d2792e3fe0f2102bd5c1f4bd92d1c8ca5a92c1e1623cfb55c4cb10fa5591e11f171197bc2cff6084cc2c4ec5c20e42ff838b120ef703b9ee4b9ee1619c7b7f8ff45e0f2111385c65aaa1216242ff23a90a4e0ec5)
(k 8 12 0xf511a48d6b0d04de728391f1d5ab440b174c251d12ba5c456a485291a31d629013a4b52843ecb586ac49490d8ba4243646ab60bfc608fb51a0e274a31f696a8294a4c51aadd2147252e451b145cab426f1d848899296a1272987ba61616b07304809019c880a34ab8aa8c9ca5a1f71f84a3ae97f84dad4ab2465194f010ff5a89b1072987956e92b622bd0b553888ad492a1ea7748a0c543a61f115684a94b26d6a55c94469563fd2310ea75ac344695645d4e42d172165162e8d4ac643fd07a59238c8ff2332386a85820f72323295a4c8c88b45e5a0c63dccd1786a840eea323e2eab10248d0b8cad572d5))
(br 121
(k 8 12 0x1710811c62b6114e29e4a454d556a8cb103eb5632242d51f7292221f4fb9488b2167d6ac652a05d899467d146fb56919484fd2327eb5542c10a59ee4a4ec9d9f721121515393d917138c8891f4b14d83da7413b21425193d9168721292ac542c9051c7493c243ecf651c657a23ca10f67d1021ecfb2107d2864251c741467d8ca2efd6aae43062e85a0e4a62a20f4b888a595630507a2c452a1748e88d2065315126494f61833912946d2d1655c4626c5)
(br 125
(k 6 10 0x2269328c899234554739089a3c91a2aa35e88f64c945ca028ca1258923518bd6290d102a0cf4b164bf49da2a4a85594ca59ed439088b1654b898999cc76ce51516490a4a236534b51892a5562c1)
(k 8 12 0x316226a835d2d824941253dc35931135443d212772d4e490a5a92d2d92425154b492a326b2c451e4b4b5ec1d36304136bd83983391725e856c45216090d1ed2c56a4a08b5693550bfd831551c4c1daa1226c56082e4a118a8918ad1a5c4cf61828aa97134786aa5491ac422e72b48c92f60e8a8894548f1aa445256497a7b41e97134d88f090c760e10f076aae4c911323e2244d5a21c8ec5e0ec5498b1444a5092a25571d20e1571d9c9aab912341d725691522aad92af411e5b1ec94a4a6ba581d57250ce53f0ed5c92d3b5a21ae4b4b278768d19accc68942928b9494d1a1d2ce61fe7d23c7687d465aaa18ab05470b))))
(br 96
(k 8 12 0x2b4d10d179d2c819f6b124e284978594f4a61e1daa11ac9aa524a5da88a9e061a253cd5113eca5c2c569a205d88ab494a62ed53c0d2313131405154647d90b76c85135090f4651b2330310f2723288c4d5a0a5cc6062631179a1c8d87325e8679c8481a8c7690b9a9354b4ad88c4da2a514385862c84539a276963438d84a55b0b2923b5431b5192918a68c4494a6e3166315818ad0d6d131450a8c18485454ff1b22294c0e26ff27a1b6327e93d3f43ee5a759493d4b481a2651c6450d2e9ec847da2efd52881a033d4b47d93d8bbf5aa46c21ca38d88743e0689ca5dab9)
(br 98
(k 6 10 0x46c43c819aa52f33f41ed2f1111322703888a77e894a8243a4256d57899fc8a9ce36ff11d428bd475fa21e89c75e6b9)
(k 8 14 0xa52228e90e52a3c88ab48e91d46c8ec454aa31da8e946146a55681754b3d2b49c94628ca92ec75e64045387d9da8781849c6c5a93d2c5db033f9473f0769270d1dafd0933b61a3b5fa7f8d9133ce1e1db133ed47310485e70f40c21e6290c6ce611d81cf513484fe4c50148546a522e50d318788ebb60614b9ac5ced8583cca385cfd277da5daab909729d0229e623548f28e0211e872366a93179cf4799220b642c6c8dbccd598c4d1216c7f13d849138ea14a18a73b6627d91d46458cc498bb4fb81bf48da2644d4e25df6d52064c4e62831d2629ec252ef310b44c8ec5d2e3f51b52a8d724049116248c0c4562611f15589fc42e864ed2723e0679884a2ab189a5c45d134b8791a492a462a28250e026952a8d5abd))))))))))
(br 125
(br 99
(br 127
(br 116
(br 130
(k 7 10 0x48c41d432d0c38f94e346529c92d48c8fa467725b07346a28d097186c1969078f86d41cc18d8bd17abb91a6c162a1186b9968b1368a1246b1469231014da5d7b3514e2c41734d83a7d7613a46a5ab12f50616257a544bae4a6a9d8727)
(k 8 13 0x55cb446cd48d896ae5872915a5951a2b48d94844d2f3596ac413a56a6cc514256cd55612d40ae5861ea1a4f5a093925e6aab0af60b0d1a2b4a748c970fe46c1caaa5b2918a4684bc4d5b355353217c53a24971074f987271061f54e8d1461f51228d2e11aa383b1420c6511260a34ce3e84498283d2c51a0e9712e83aee5a9b5ec843a95615b3521e61d35324cd4d089aa89bb2a9b311764b8c5a6cb425d729892d4f88122586098a6c9789d0c10a8fa6d2ea334cd57a0654da6abd0d243927988a31ec419471744e6aad6ac044e955568c31234baad1a0ad3f8ad23e95d751b4158862d157a5745887326c8756d045e83c92e9b56d15aa136d507330e6299a345e8f317a7330d1b2107fa18d52f5362ac20eb64bab51b2315a4c846ab57a122ad6ac9e9a25c3f8bd2b577231131b0a74697a808ad6ac9e6b09))
(br 131
(br 130
(k 6 9 0x8d2670d136468d586a841424aaed3e34d4a52476d0562d114a5e87b2c2839382ed35494e43e93a3fd0486a5ab12f5a6b9)
(br 144
(k 8 15 0xd12b45094d569175358af915a2dabb688ad07d51b15f2990ad29d165d94615aa69e431a343c91a0ad2e69a7999879235476d4d8bb1722b5774d938569734d14d4aa661612d4aab49692d17682b969a94689721e6f51657aa84175ea3cecad14687cd5429eaa7a9734156851868991a6ad2e65ab11e65366286898d344cc3542c90fa42c41cb485be46989b49df33156869a164bcb57234c96a6caaa7e96838a468da2a8d8abd)
(k 8 15 0x32456be46294220d5a5ccb50d2a29c8a6c7d278485369234cbba0c9e2a0e669bd4ed3565a34ca0cb4c90d10531ec99859a741529411c50b76993151924c5ab0da5a54529921428d2b44fd4b56af5f2282a50bd20d5af99689da831f1772384923246c98693129223662c92624d9314694985bb440909489434d07aa16950ad1f5a6b95288d648ad2e5db418aa8c2b5ea12734e82ad84820da25cbb42e5da56d042e5da2e50b56ce4388bd698a129d1b318a84ee4e286b991d242e67657e2f392e2b29233f839d951a69cc61a099a59cc9c8f5a0a547a87f49cd33494148a0c3894a1c5eaa10714585e9c50611629c2d4669ae65ab1)))
(br 121
(br 130
(k 6 9 0x9692d9a923454a546a84256b0d564e5854f69ae4528da095a0c6d2176848d3228582ab0f684ac4459495085d19d2aa5468992e461a94fad1)
(br 144
(k 8 12 0x5053258b4458a84b2a82a683faac4cd167720d5a294b12acbb688a6a244ae9aa545430e9b31538f511260a845d87b25d62d1a8a34295ea2354214a9d2f5720ada651aab2e44cc6b46a95a227c5d8d68d098aaa51469355b35131a694d262a4bb5a25144fd34234a5aaa54536624ceaa835681e54b4d2f57222a2569b4922a2569b550b1afa973153c9c52898cb5622c5a229aa51124baf57229445af4b10fa96d555ad3)
(k 8 12 0x254b911a8da1ead087d5452a352ad106194b4b2c6522c52d8792914e34c53a354a29d934b25296ac636068cd48d52ca626f51314488d7a858cb47d26a44a343565a46cc4588a6ce54146bd5421dab117b351da4a9632714a5e962d35c8a52648d28669ac4a690e7ad0414f3534d4635626234871a61eebea19c56331568bd11b2911a29ea32b5334162c54314bb918569a34d93a5218b231423555a2f58a53c55462b434d4356850d5b5568ca4568ad6acc45c95556c556309)))
(br 106
(k 8 12 0x8dc14235465888d2f44697af989cc46182f63e9b518650999ca634317b358988aa6c61c9e0b010952c68630c93c14b13d860a6d3151c3418cfa4688aa5b134d83ea649b0911f62a988571f46b1be1a8d5189894b2d1a634c69a1e630d58a8458887a0848a0c8b28c3895f4d5068713543c4e625044ba2a98a8c1c4d398ac6121c48ba2a8fa0c8f94ea304c90f619a8bd2349aa1e63137c850ce4534f643838d0cd35889529d4611b4321e2731869414e434e82287353c88f9ed1b43d2ca1a960f2a51ec874d91746c4f8c63dc7da62731f85a8c21e62264879c8bd264879ac4e02ad)
(br 141
(br 81
(k 8 12 0x42a2abd0beb9162a122a30e72a709d5096125a4e9da8916252bd57229c21d625e9c55b350ab22455bd4be4d55a4c4ad186f51868953a349684297cc325ab122abd5c842a94a156b4c53931a79314b535448c122444be49e1f5014286991aa53248f81e8ce755c8769948d53b0e72404891324091ac111a7697ca3961a5abe57d131f11a2b9874f0bd6491aa78a8a6a6a8911a50a5a80be44c9da5f5da6c08d2fc542faed56405212020fb5590be57ac5)
(k 8 13 0x29ac30bd318f94554d61c0414b2d2355625a9b20a7d5d89b136ab80a840ff2149d155587d30c9b5db444d94e5581f642635db144d8bb319a626ca76188aa84b9344f55887cce45ecc418abd8a87aa6cc57cca4509a23e53a5ecd626284a72be2daa52f4fa3e4bd80a6c7a89b688bb2ad422f5733517626d7a154f555b16420faa10f634d4a4dae44d9415253ed11565ec060a851724a5151db3916282c9d4e17b132c43b9a28d459053b48d20a8990544d1aa124ea7315561295398c94894a9cf2c30a761a722f50142c84485397ca525ec4c2f603054db04aaa86a79764d89a8bd62c843d66aa1ac4a629c53d0c53a6a5593952d362244dbe414e794d89bb68a79aa9577213185ea6da610ebb0bd3195318e6a8b0997c86321d4a1948d5ea6c14f4e5f3439495b51c4e4897c89cbe5eb439aaae26ad))
(br 96
(br 161
(k 7 10 0x64c3486ca44045091b15529154359222ea521a9914ec90c92361b2961a54122c386898a52969e48d14eab56ac480a524fc4a95a6291b298693929e2e59ca0cc52909980c8c35a1653cfc2fa622e4a794d2c3291a234ab50cce2aa3026e730d6482948d266ab56ce5f2272ad2aa236c315192558993248d61c365313)
(k 8 13 0x17280b0c30e027b101859154d89b648a726c4d94c4054a43501539ed86950ee4d834aac7b26cc614b0b15a8598aab0674064625433a147999a6ca61a30b25a2f6029188d2547999a6c1a64e406464046b99aace62243da545789552b44b961c844ad862ad425c8ab029a54b993b0da24852d187014dc1407399c85232031f08d33a5a80c55364a42948d4dd241734b96c7e1611246aad8aa3058ab51a14aad2e4952c433c4e16284a72b46895a8d1a256c2cb141446a1713558a508955a351315e950954153eb92262c5210f70593a9d86252c332461ada54ca5b0e17212030521642d56415861f50d64c4d3617c7d2b41f51a5c846c7d5b0b0811f48d5288d6482665a951f48d61a6d4739))
(br 86
(br 161
(k 8 12 0xc685a2c9b12d4a6ce539ec5591a22ad1405320f2530ab809cc8aa2e85d2d4a950e286880c2e4629e2e234a50694191abd10680aae2aa30b4aab352893134855ca455be51a4052926af94c9010ab809f2346530b27294bd54a584f90e33126296c057b130bd1fcb90fe694f87317a91a2e531da3f95d161dc173394a44f8af31288574b9c491a354620c7f0ee418833f9a44190b4a94e7355894a6b0907f94c3428ece1cd4e1065594deb1504568295559321dc7f94c2cf6b1)
(k 8 13 0x156589cd1314a58b4c90822c7328c85f213689be5562167cc849544d321a69524e4d8512861669c844d851284ab8592942da71352841c9c55c2c4592e52b4d62531a63b44cd3e55be4859559184aa350b99a9452b4e422ac99073aac909eaa11a28d9a89b2ad298589b69a94136a1528809433542d56f98999c8f8d14052a10e8d05155932469a6ed10b5591a69a9485a02f9909354350b023cee2a86b4d627b11f38a16558d32adda3e445531769f2710abaaa823e662512851a1a634c8d18c845c944859370152852a34899730b13b418f65288b2147b5cb4d62a3))
(k 7 9 0x40a9486b244c446a24f56181ed36952627aa359223562a721a469313d50d6488a9f2d34c56242c7ca469885f7aa3556a11da225863d54a20ac3115a7ac4a7912ed38881086c569eb1186a09121874f299eaa5698ed1da75204808408f65a76a9536b9))))))))
(br 97
(br 116
(k 8 13 0x55967230bb91af434e2a28e3fa363617b35899350b14684d51a895ec266e1355e877224d1a6c246a97b190a7609721594acb48d14f4a91b4d58c564ef311a578892548aabca74c85794e8108faf9565655e8d6085186d06d7aa5e6a815c83d62a36d3449cd34a84b9753547cb40b79ce5a9560a46214951354292a5f11e754bbf44a8ca688534bf1525dea8d5889f25c93a6a305fa27e328f0814d632a75ec5c8d91b9b92b183390af47cb62e3443052aaf2cca79391b4ad370b93f94f171726887f598955794f2726e1fca722aaf938a78fdacba2531b4ac25d153051b3715e2c4b90c12c52ab33f9764e51953c9cde47c7f2ecb929e468da1b62eb10a7368b14052ebd9a89f068a6e7ebb04aacd82588fd5c9fc534256a2fd51c7e4705)
(br 104
(br 121
(k 8 13 0x12da7c4cafc6c89a120c12960b212df133f87aa132985cdc2953e22497041c1556c116282acea23044cacc478fea524889bf47ea9b091825994d52c14eb271320be47d1c81948972266a23d31588534ff210be47c654b170fe9592b3b64e13538a9a7ec9e120853f9770526aa3bf63614a58a349a87f5282951b6d34cbf212729abf62e3f5474144e8969fd4a2951b358987f10593a5a59e429f156528fe304a54f9acb3166529dc0a536c164e34c8d94a3c227392ee5a13a46bd65214a1fc794a933599097e173f0955593125d6212aab29494a5a8c9dab326296ac68e156c113e47a944a5194789943ace170f)
(br 126
(k 7 11 0x91a4f599cac44fe461829593d0426567350a34a8832544189197cc14ad053225cacce44ad05621625c87aac51e979ac5c12b41938939bc12f4f8ba4f59968992e66a12b09034a568b1991c1418327859278c94b13e47c9ca7a62f78d93914748d7319163318f84bcb45ccd61eed)
(k 8 11 0x11922b294d48c91b23099448aca648d2f849112428fa4697d4b0b0fa1c438a1562535194550248c6b23c5f4686b1f48f1124291a34cfa5f52c5c4663e85bb4294994f94628ca522a52ac51e11558a3c8aaaca3738b32c45da8c58a1447d66588fe17d769911e5190a468857b92711a853fa960a0fe939770509bc154a20a8f58a144a84a95c9c93142a2a5dd7cbea376c6c4668212796d042554a46d362e4b49691b411154b52152852c851b4d858368994a94b2d2270d0d64a913558378be4d51a3652051c851b5f23e91d450b09126495294a62951f271ee8f852c9cff1b82846a2a85a8cf710a26d4a28c85aad1b2111f4da162bcb92964e57d278dc15dac1)))
(br 92
(br 121
(k 8 13 0x1214154f27098a750e22b1346c5f51d3c42d2a44d052430b4e94a5184852e51c5c69c5435977050f594a422750e3d5470b2fcfc24b0b1fa52c5c5ec569645c2f5a71512549dda52c2eb222b270e23cc2c85a2efd589294d48aaf45ea6afd8980eb6194cfd3749c3acae0a51c829da52c9c52c5e328f0898590542e6e12e204f3350f2a58b885a2aed282951e45ec85192330593a7c4e8ed0f3354f869a3c38a5e8e2547926a94a428ca5c8c92a58a3c5891976a1e163d5192529ac4c5354a4657b212c54f0f)
(br 126
(k 7 11 0x1ee8faf443880c7d7b351464ad6228c975eca45287aa1d6228cb11825191ea594887146970b14ba3d7b0b14625e6a2749f28c51a5d7a48c91a729a84aa3e5a97588ac96251a1e97051ca4be7952c5c92887254b13dd5f98851c7d278585652f2d4d4a4ca61e24f292a323028cbe28a1c837bcc632ed1661752e4a495a9f39589192558305)
(k 8 13 0x9d26caca2681216ac89b89af42ce1673ac442c58c9c58c3eb2ed0a57383cac5da13b3f4542e8deb32960a4343f91e53c5c588b34e94e4d9212c54b0542c6c1775f829da20294d1d1f28e8fc549a936bb3a8b8a9a94cfc968f5a6c7c80a1a8cb9c8ca9e112d319519afc5c9b90b292d326d199f91922ed3a7891c66bf0529e9fa46859198fbb6721448113ab10ca4d9238caf448dee9fa3eed92a8c4d8a33a92725b1939c4a65a11f2b26cf5a6c2d4a2168ca5453d3e519d496a960a4a50b216a321a14a9b94bdc49c9b52c15dac1)))
(br 89
(br 126
(k 7 11 0x1136a9da0de7182a747b879989137a87980a94608e242d238690b48e02991494c5823060a4c5da2527124652491cc4ea2333f20b270ff4f37b05aa136a7d65234c9190c33124685c054a9525648e1a283312632b4a91b44d0f2969fc2deab1)
(k 8 13 0x1133e4ed2261c52ac91ce3d49d8595976ac48081c53a3ebe64e4d8872d67319c589592e9928f85a645894b2c53a244a52c48ca4e9d828b17682c53af923286c144c5362548f9ef318cbb50a0711f5017ca0b271929b4cc6c8ca1a7384d87a9d52ac924a8692d7aac41f64a8088f86a66161eb2d09b8da42899f5f22444da551916f4285d2166f4ac360a0fb0d24b0b20a24a657ba6ddac11828c90b8090e12942a6ca520248d0b86a648088f8ca76264344fd2786a644fce22832780a760a4141fe4682c9c2731b3f9014163e9b076c6e5282c6484ab247ed64e52b4651f0b4ab545352d8a890a252b8582766a8914e711278aa267f988ed1f4990898988990a746492b48616950fe1fe1651ced38ac64a13b3529629496ac67f0b7a89119276a548594ea3a94878a59386aa5513a3a7632f3))
(br 83
(br 121
(k 7 12 0x485311132509d23612f50c17ea4284a2a22551226f99885e9623dcc4893e444c564a2424a8a582d7c60abe33270a5326427c87c9944e97a899285ea24c129690a963208d90cdc1fc7358d1c2355f4b7ac5c9892508d3c92b31448a1c85130d58a94a608a53244ab56634b8c93126b4b0a5d351a69cddeb0f)
(k 8 14 0x1251821468d64c344e9471910f11b497e89b868a58ca54085afbde620b18d87d609ab310914d912aca4f258a8448c125489acc961e262b1095245aa1f5832986835652954840bf5f8d9fa47d5f6acc632ed089946898d83e93a5ec4daa49c4e91309044937539f8bda3c4e4a13a49d7b2113251d354e97b1380858c944ec6cc17abe447daa7e9598d84dcdcafc6c9fcac6a894a4583278688dcdc9ac7c6a93960c9e020c1a2c7c8d8717e982325ab3f0a5306bf278cc14206729a939869152822f6b2c1226acbe64a2c4bd32486a36622b30d0d52952a82c0458cc65632451c54f917a6a8d54094a9ac046a9930d26a19502355932544832672a33f42052e44d12d510111e817ea944087d6495d3f54a44d0528daac18c8b130498852962859ac6c649355898211f2952bf5eb17))
(k 4 5 0x324505faa530452896a9582f9))))))
(br 121
(br 87
(br 147
(k 7 13 0x99749cc62aac21d92b304cab4b9909622128aa65d27b08d12ac555892ab4c50e7488b147ae4f64651514256d6427d5a50c84469da950bd5cc145cac456562e941ccc438b12952a24b4b398773155620a5891eb93d856d644955b4b142a5325670b0ad166959096282850aacb3898b1749fc3e53252895588a55987c9bcbd0ba25a3474a4a7a8a1acac50629423633051294c94d4d51ae913246ac4f6a7)
(br 139
(k 7 11 0x4d4bd22ab12428ca4a08990af5720bea362d1428c589f2839f88c9125f1827ca2c83a58558c92bc64f9a7c4c2c48d11f0ba58b12949fa188a9fe9e324a54fc6491a5723d46284955589f2c456a3446992589fd06f51354e51aa1a56a7)
(k 8 16 0x22a485058cccc8c909247192322558b152b85698b1507d5d546294c182c66674f21608d9a8ae2acb33a4ff132429585096290996264a5eb0b9c891ade1ee6709046d6e6b130f59483dae4ad90c2cc211b350d3315463d95c748e9419462b4e93d51a1ec56942749eb6f0f6611b5a6254e911a5ea8d8b33135898b6699fc959555851228d1356864acc7b28deb0b8acfc9aa4a948e94d485962a0c9453a172129e56a33293092d485332433b13552a4a90a534b398b112d4a5194a8a12e562466422c5d33b25229e6b13141968b11634199bd62b0f0b19283dd0e4248c2550591c644a96f3b563252472d2864cd43b7c84e62771913e4a8d358c9521a58649da58c94a090513a46b24a59dc65219c834d4199c2428d0b5290b2356223592f50529933329e322f58a85cee2b07)))
(br 92
(br 79
(k 8 13 0x1e4749b4fd1274d6124e5317e8a18a88ba8e322b5351073c9434d90a9440a4628292a7441ab41ea839e4f641d364e0d12b507a6c8483c9456c56164e5317eac44c5fa25c91ac493ba6121f4691c4912c62a42d275049a82ea0e4e4d6167990883a2ea313548cbe43d1748ce69d92320e4f218caf49ca620f483d0444a0e799294f283278a845d463c9074f28249517a5c9e32ed0ed68a9e1a283c861648dfa4ec99a77078c85395599c64539591f6c30707db08babb0a729e5d8c87db0a0e4f05)
(k 8 11 0x47a1e972326f05f5192e455194151ed311e838791a3059f9191a62394e79879ec3d8f53450e2ecb31ec9495590a8cde1e44aa428b25c90a1e1e34c42505465a6d12851f0b2428288f8c8438f65f23dfae70de43c6f4e8999e46b42d4a44ce92943d9133190569a751e44ca8c9c3d92169cfc85c3d2e232628c741082a3e4e484e9879ed4e0a783d048aa3283a3c92a768991e22a90c1cbf3f119456827388cc54af4f51af4828d38a9394c5fa20c7ea1c429212e85dc8c5d3b4e2970ed858831e4857ea8e7e10eb31cc699297ea0c768fd4569e2b494bf4ed39a2c948a739929494ba7b8785d3b43d8e2174c6415db272128290792a2a76c2c44e7220e5298bf51eb1))
(br 122
(br 88
(k 8 14 0x23c9f3245f15a7314a4552d344ba4853a174a55681ce430727ea3c4c5da4296c5ea27f0d129c9584a2a2564a20c949e43b8fe5391329d1f47226538fea55683fd05294953a2545da3c8307f4a52a81097569424787f5754d5252b4714944cfea596c9c689294e927454ac90fa0c944fcff2956840887a7e929ecc1aca5424982a513f2594aad11e41cfe1ec8b23c7f599a25d96c2c23e8e20423e5a4b4b8a3a3d3f11e53c3cf622f15141535a32d25229ad1968a78ad1c98a2ac92f90f1a257d5a7f1434b4f68f52a3410fa0ace4a12f1743c87d065a14a14e73a3c3e624fc8ba0e52fd)
(k 8 12 0xad09756cd42ed426285128438982a31270e743544ba43d279ac855af90599fd3a628a6cd50249d0f21e0bad1284bf4729a8122e3a69a98a1f35468b330444e1644cfe46a8442d2737889c9c89c3e6aad1464a53589b15f2ab1765685f5994e22ef922e526173f43c42cd35090b68d650e123372cc85b454609f9691aa124e3facc4ed3e4ecfe34e6ead1f24ed3e0ad4f9ac5d46a9e42242d322efd25b0b1a627dfa14339858d14c51b4d1fa3d861204d146a17294a890accd111e28460943154d67f0b0ad3448f94a3453921569354e5422851af989a943f55623ca311a955d87d294938f69522693a354e24e6d095859f428c8750bf566c9))
(br 82
(br 104
(k 7 11 0x12b0f0fe69a0e87828d1b4943e764acd39387f13f9adb6272105dae9274dc4d11a95a688d1464acd358cdc1fd0b0c2d3aa9550c34d46a54a2a6b1356c24918e74de4226f4d84a2611a8597c7f2163faccd393c1443c9f268b3304be23d2121c4790f472766b42d2a2ac6f43e2719)
(br 86
(k 7 11 0xb14848ca433b2329f8b128c878ba1f310a12c6121fa69ac434d624d9887f0fed390cdc4a61249e4223c7f0fd378fe8b22b3b43e6221691306329510f98a324c52a21f2911e4f87387cc5620739ba4e9d9fc45ce693a769f0e6424c70f90a9c8a9296083fcfd0f9093f1474dd4f9493722b3f909fc94a3ec250d471429d87f7ccfc2cc8ba394f0f9888f28e53c3e3313)
(k 8 12 0x13b271fcfd0fe1e5fa7d2423089144d131909f3c87c93e234fd879e5123548f22e93a769f0f6908d589c3e32a70d3588fd608a6c9cd321e83a364245c6991b0711a7ec3e62182c911a76c86321627f42cfd0e72c5fb312ca738bb6aa42309231959a542c4b38aa424b485bf51529b2193858d348d3f61212d484914567f61224355fb4f8986322684a424b62a7f34c8990e5352a23d628d10f58a26fd989211aa9517637a1e47c4c53dce23d1a4fc1632a1)))
(br 132
(br 57
(k 8 13 0x628fd4aaaca112a4186aa569ead1325e992838993d882c9df26aa9c344c53a556254a112ed158890be43e52741e4274a64439d2d524e9b9274dd252e927a38929d36f91ac55a7f17a1ab5917a6aba55a12b83c5483c94555252f4fdac8d13a4ba64c9d628f1a215af915a2b5f3211a21fd5b239b858a0a629d34f0c53a57b1912ed1123589d223ca73d89aade834b892c84b17cab64e14246aec68942b129aa093337a46ad83a7c4849511ae95592511a505aa95061a0ba49ac855a324d50995697b210ad225195e9196aba54e28441e9a92ba492ab494b45630f)
(k 8 13 0x2644c8993254220b274faec28437b1532119aea5592b30ba4a4f9468f9284e90fe92891d552e5dc853213e611c5aaad1465d8a3629411764bc844f9855a4ed2724e8f27693a7c419170f53af49187b2ce1e074ab68aa6c8d251f22c4ad3d9675d30891dbc3a5499193589cfc8cc3d2e11f470ad8cd3c9dc1c6287142d5a59cfe2a1061d29947ab420d5ab129c44942688b11063fc4d5aab0e94c80ff25acab56264ace4e910448baad28e5dace4e284c534459cf641ab4448b168836c9c9756cdd3e18a56be4b30ad99c54bb0d1418f9568369f2ad5597629aaed1cbb0a67f59c9e9e11aa112ad11d2c5051454975086d25c7b68ac43690620d253d8a09b47f106a38a8834bab411f273168e858d5246b1324feb31a22268d62891ac49916238b555abb9f8d131468ac429a89106f928e7b9392ead0c5a388985ace1e87))
(br 137
(k 8 14 0x14715a5891228494a6aad8a89aab5f214258cb49a9357ca32ad162fd59d3cac856cc66a1fb31a39498583e556216fd59a847cb1482905262fd58b44589aa7cab6da21646a84c51aaad8a81a33555a3482ac42866ad574cfc4ed5a2b856912ab0b156ace8f0f08a9827ca9ca318a2b8c573925315f223e16b31a23460abb4c8a70fd4cacc8a94223662ad6a8256327eacc1bc8b87a9d9212e18a6f518bb47ab4464466768b87a9d7a7d24a51e2a969271195691347479271a2c12ccf9059c9dce156c146c64598a12b45095b19166c573c569e135749a3051255592556be4588c551846a85562c5662168f56c567e0b12b51623556571298aa4a8c9199aa9e1e91)
(k 7 10 0x47ab4b329c32499598ed3549b876c3e4b5956a1c29a8cacd926a892a322b4d1acaadda950acace4a1f3314b5150fe1eddb2556ac45993e6a81fcca4191b1558ba420c955585865ab1748ab2cc4fa9e3305)))))))
(br 115
(br 92
(k 8 14 0x3fa47294c61a84ac489897518f74daf4506128ca948c91352886aed62232ed10d414e225c9dace16b1276504a0cee3225a80d048f4da95473911952b045655f296306b3177685dab459a8d6227c8f2963d91e9b11926cf6a35ec9420aa59c8bd42852ab57610a21d773546452a6d471b091c2c3de4719232a8983177687b3060a48c7311f4650eb310b48d0e8b93146676a30c151967055288f22ea314a4152948d17a794c0e287214795184bc5d2341ab44b9054188f59cad6208121646f7414479594256282a0c2631f3d9315289fa631f48c85a3f3b4ba8d7afd)
(br 137
(k 8 12 0x14ad51563454ac11562644067296a2aa54d9150fa52ce516ad02b62a5988d52a8e722ad8228c51acc4d9665f6ad3c22a9193926b1b7c93946d4aad4d86725a9b07cc953252ab464b0443936d559818e8e3567691a6c929aa509a2122b12f48d2955b350b31f487296730b51c7c264bd22e3186342d7a22d32911397c9468726c858992f53651a955a26456a168ca9442d474cc9493a3247e6a30496a726516260c5616d559a3c5e94a48c4ed667cdb45091b151f22cd324650111b1552ab6721f259a8c869664da6426c919f2715eab64a20c94aac64c94479664187d2b48d518c555ce582af)
(br 132
(k 7 10 0x10d4644c96251c8c58c9c234bb519326889526ea1ac48f89b8aa8d5b1b1623e5464353211eb121693a6566146bd1665650eb156c9449e025044bca4832764cc8d2a25ca5588bb13b8fa5c5888d42d23155192717685cfc2c50593a3c3d923324a55196282c7d66d514132546495315056282891a9449d2380d6452a8c48ca352ac55a13f51c8c828f642d1f271aa529924c56282c7d66fd)
(k 8 12 0x14358ab4609aa6895aab1f264ab2b307ca34d55086aacd922469a9f28d236a588f9edeeed13e43876c7d460f70d7bb555a28d7a9b08d11aab609aa24e988f74163273203237e91b15651b05a223295404589174a90e9394c4649bc55167c8fd2731512b199da8d5a42d190d18aa0285a32a313110f278aa32d503d90147c9e16525014c63e41451cee32fd59a949188d2f50651885c850117a5299319608419f48d2cc42ddad131441966465017bab44555a0fa52c55a24561a1a47d1a259a9632217211f31748c52a4719a2a8e722cc6289559b0441966ad0ad2ce16324bd8c8994da8c28e462b5827c885a6567451062169959c9e4a2cc48d062854628d0559ce42cd23b79ee7314659892a46a3608a148c42d4682852cad237bace72216b322ec11ef2339d14598b34a96282c9dfaaf))))
(br 133
(br 81
(br 143
(k 7 11 0x3564664c24f517225e1347080ab412b219dbb54a17484a26ad29a83ae57a22684a849ca96f564856c4c2029756c25aa5725a9197a76819626b114aa2972ed9c8ad34452bd45ca02bd3b5fa13f80c2450c4daa87097272ed5c8c91a2a51fa25d7ab99da120a63898af9325ea9f)
(k 8 13 0x4248ba6ef526ea3992528ad6ac4ca39152f48aa12d52966e872326884baf48391941d7b3b5c92584860c94496770724b3716f9da6f177aa7c1927a9ce864a41925f9cc8450c967625a94b0451509918f594bf43d65291ce4569565897a64c940df13b7892cecf5a5c566e29464a245ca2a8c864a85122c4c9295ea225a25f23e2e3d53b27c516de4b539a588bbd66e5fe766f83abc4d86b2f8fd354b65d8284be17c924647b3903d9ca0f150958c8955686b1bc9c97da2a502fa1c853f437c1d6241d7ab99d8bd2ac4d450cb6c20faa18cb549a8a4a949796bf46494a0772d8d12b4a6b115a50b550e1a48aae456b54c90b1569a2a5378d12b4c518a68abca555ce6263f4d52ec6ac5612304ad182a50a69bc7b21e5a0f6fd94ac48b8fd94b25eb3f))
(br 89
(k 8 13 0x21c8f9ec4ac1c9095a3de4b450de21d427e8829be0ea50c114afd9fa1eab1093d47acfd0e3f46093f7ebd43f4993790f2729856a94568ad529732702561e8f9cdfb0924a7ebd4f606f7ab04378ad3b50e42533250defd47820a11e51a6ab2b937c9c93a7e4fcdef583ac421a3ea855e255ea1f4af23c3aa1a76a664a254914ec86bd60e21a992943dcae44cdea17eb2421c952c44a90f0152821e3e4e51915a50c567e6711f0ca69cfd0e8f898569231bcc94a9c449d3247cacc95194a93f1a72743c049288710f2556ac612d5)
(br 105
(k 7 10 0x1ed4ab11625784cabc578af4faf44f8f6b1568c9226bd47c946899212eb95e90912e47cf6b9588952c41ed62b92854afd11507384c3c84a5c52a1289a3d5ad511e5284591ebd5c9ea324b117a4ca0a589ed5f07)
(k 8 15 0x20eaf2ec2be0e23e7b84a6c3d60e192f58790f4390919220e7e97d62f511f275d8d108787ab4a50fd9390f0924e87bd5560bd929fa48dab0909564bd536531aa3255e2b51e08750ce4c13244555ad527e6091e12f3f29af5362865897aad3f42649b21e7e8fb543f5422c4bd56a3d760cead15a0a7612b5aa7e87fa1cfc3453260abd57130c922eb17aa1226ead424284ad58bd41e4ed2f55a48dfa60a0eb94f8ad04ab54f9568ad34563093d43b4a5568bd252a57eae61e264ad3047b23c828689948d768b9285630757847bd44f8f947c9c919f252c7c908b913358bd53f075d8a52f50f41c6a992953dc3dc7940495528c9578bd5c9ec5c879415f25e90f41d929f4d8305424a93605358bd50956a7c49cf77e9273dd82af0f5569aa2947b54dfa1622b64309162f5a1c3d5673))))
(br 139
(br 85
(k 7 11 0x264c12361fe86ad4149f8c5299464fc7f22c2167ea348c4c3563211ac13f4d5508a368890a2727464fd43c899fd5aa518222651a85fa314a728cc112546cde0ff4352ab5f2f50d119dfa1ee82a84c5608bd7482fbf48d31546af)
(br 81
(k 8 14 0x294f52e46a962142c97a8ed5c86aab54b1f17214ec97aa268f0a546889ab4c51ee91ae4122c55785348d73410a757a357a11aaf3d415442bd5fa46a85923d4d3315f22944694268abc41da648d077e851da67ed3e0a494a7bf5dab91427cbd5624049896153cad488d352c4daa6f06fa78b13e55e2847c9aaad3163e1766f2bc2e4c54b8f9355131f418650fd64bd4d131418b415e8d30a52169efd58ae4be1dab12f49891b15224f92327e91aa547a1c6a9167c8951fa8c9ae76688c13b4839f2c510669b441c4f956846be58a68ced5e3f4918c58a9158394a314fd4baf44166a47d2512e9cd3dfa4c632ed5c88d242c5325ea9f)
(br 105
(k 6 8 0x2c4ad236a71aa5e88758c4c6a94e68889a2c4aa7c90962465aaa756a947e9d2838fd41c975eae42f55a19289295fa74a0eaf)
(k 8 13 0x2bc5683094d5e0a6b113ebd5cc8c154fd2355a41c8f57856a343dca77eb25ea3f4588794fbb446543569d254c9f2c5fabd5c9cc30662809195387cc8453ac42692153ced5a286b1325ea1e49f0ad76ac572630de2c430b54fe578fd1aa5898d1f131925e892a86ad3a562048a347ca1d5ad5047a1d5abd11e1f2ad48ac6261432eab2ad20e1755ab11fa1ee89962c153b25ea20b0723c3de32ad30420f397e850ca2ad2a238c1c23c9dc1e72fd76ac441d4e29c875690720e43bf562286ad3a4478a6fd2322c5fb074faf5722c474992670a75e88d13a7112db7a72fd58c1c7e9d2454f947a1c7c9fa609d232434582eda18ad3a49ca2b3f3443b672fd83a7d5e8320e7e8951f3015687353883a7c47843ab44aa3ddab15c856ac41cd4ea507eac542c97a8b117aad14afd14a2627ca3d0e53b5626bb))))
(br 145
(br 106
(k 7 11 0xa30939fa95080bf5327d5988344ca314d4a9d227e0e11aa33a63e7356c2424eab5083fa2c589d2ab28c51c4d2756a441fa959894d146fd808b12cc8c8fd899eeab50858c251326e4252a89cc489c64a6c055aa52de7b9099f874cc451a0a2b5d3098f87f1d289cfc3fbdd561c505262f717a2f4bb84ba53e9b)
(br 100
(k 6 9 0x12527226d1992a8c93c6c09dc364e953f92757c1c44d0d4c94a58bf4535824c5198d89d928bb838c128c5dc1e1a44d0d21289c95faa1)
(k 8 12 0xa19cb04344a193c6c4fcaf68bf41a48d9f89d84ba45d8e924f07136fd5caf42461a46d0750891051439664ac25d241cfd6891b24ee941c41e72fd5cac492a36286c124aa32124164f1b508c146c89a124957aa362851c4c16289aacfe1559bc253f43055a8ca1ac61217a55cfe27251012c64f1b568a512d4fa8427c4f9325ec844ed4384ac6aa92ab4519215eb160ef915e0fd4ac654a10741ac427dee9b083cc66e4553113e50d23194aa944891949546465ee90abd5a26c147199ca868da0ea527249c573de864660e4e505465faaf688ad304a0a8c51927829ec7e9ee23e7b50546bd0fd26319518aec65ee273073f4c182a7c8d92547d435194349e0e20f3920f317eac572ed)))
(br 85
(k 8 13 0x4c5fa4fd368ca542ce26e911912a89c9cde4550d46d133f846a4e91232a587ab41d315435199d8953f48cb5425e328aba61222ae93f51b1aa3a4fd338a1345464d539273538dcfe2621a80acc235826aa8411aa560b464f0521215b098a853c263607f5698b1b15a24ac551cee26048ab52192c2428deb1544c51c6e6e3d43553ab328460b148d892a870958892c24a590a26ad93899c4c90a944b47ac8686c10809424055b3589b5429e271b87be43064246dee26315277191a28cc3d4a304fd57882b04d512aa5182d110d43eb24550d588d12552152ab64eed)
(k 8 13 0x284b94645c9274b5a28cbf422a969948aa4e96b4562e917211b1f49d0d4655a0b356ac64a1a659c3c6988f9ed6651c65faed0a13163e28d13568b31093dab49f8ed8fa8e4af909b0ed8fa1e83076a0e3ea3569274fca3c3c1da64a54a53d850a6d19232fd51c7d66d51469991947c3449b28cd38ac6e1234e4e236839fab90e98f84d9a29ac563709a989b34c538c11aa74c7d36689ec5c9a2a30a58f8b9938a514ec98cc1e7622a8c883d2d214dcc47ea2a8c88cc1d1b82ae426e2a8c8d39388ca3e8da4e631195690f7e9827305f8d882bf5198fa8d73477689b15a870f5508f54255ab112746d4305038c255aa32126a84da84c53d58250c6aa870f07b92887c8687095682266e3892584ab54614682c7c7ac9c589472583cedf29f)))))))))
(br 115
(br 97
(br 126
(br 92
(k 7 12 0x3de3286a5c1ed4723232c10f2aa959b089b36cd48ba6aa511e4b91b29f0325d0e21c8f29c8ca3e4654e979788ba3e9729435c8d461372d2372914a17d2f197baf458495937318d92f25e25e4e98bde32ed0be8b894c344789ad449a97d2f17a789fc6d1f48d364e5294c656b1127598a7a969f8ba5f4b9224a53958852c658305)
(k 8 12 0x5195e54c6494c346d202425018f9298684a67f458ca5c8084ad1632a523694a0222e8d9ccf7237599292b4fd1f8cb041ef298c87bca63e2c61a4fc58c945292b4fd625f8dcc412b27849051054aa0297202f78f92f053c15299fabc9789382c9c24e0b031414a55e919298f8952765ef78c8a90e291a6497ac45892f48b261ab30ab4ba3615e59a4425cb3498b391a645494e5790d4b83dabe4681948f729c48abc0be875495f2309186acd9240caf3dcb32329710197959233457bc8d7ac5))
(br 121
(k 8 11 0x82a132f23e425a223f05425733f25e8b91345d7244d176888fc15092e67ea312f45d4e253174651562abc8ca3e4c5198b92946414f1740c558a47c8cc5d72bb08f2763e255195783fa2a89be58a2ac8925c3fb0482acc4e94a4926a42505ae9d5a22744baf5732708f2953a23d7a26ca314a8f2121573f3049fa960a7f68817d571511f438fef962925152f918a8c9ccbb22a608c57c93c529314693a5bc52cd4c59e9fd4f1b)
(br 96
(k 7 12 0x82cf4ed02067f1746e7a225da1f2206533d3b444af49ec14e3430a29760a6494a4a43dce657976c93e85792e81214895ec64416024065e3e4bd9292f4144792f94b2447a5ebd8cacc146969d6324851952927828b0c4d2523693c15dab9117908a54549ec668225a994545592f578eb19236521564654b3d2862964f2d11e519568d8285792e5191b131572145446890a94af938a528cafa1c15dad1)
(br 141
(k 8 13 0x1fc434fe9b21a5f23221b3f4d91f1bc449367f92a8c21a930a097e327ca1d521fcff4d8204fe9b1dd565842fd0489be42ed233e56a1f27f3fd57214cb142beb1294be2e4a54d849aa4ab13626d624844dc154a0be9b559fd32152eb2941c4957594a6f1593b53544871255d6529fd46d1232465d64489aa742253ac92c48f9299f889afbb44fd02bd9287d136a4a74bd7c921315314348fa5e4867f1913527eed4388d152ed9493d4362e14b215045cac60a5f26a1fd623acb1769313149b5ec944e97a9898af942882a2b3d090c167e2265f0d05d324ff2508f9ff21759418a9f2c54ca9c2254612b7c9c475a628d278b11f292cac92a628924b3d3f88a9d64f8c876baca510575cac768a4a44bd82a243b4bd98a6c9894a275d7195c828dda82ae48a89bc5509435d6b1135425059b9194ea95a28f)
(br 146
(k 7 11 0x2829795f271f275881174c93f87f4da9c5d9d621a77286a727839a1c3dce6b32eca79787ca521dd6653bacbb8f87cad48a9f275a9c2eaacfec521a4fd0d3b5924248927ef911994a2eeb4e87c881cd5d6711039fa6d195e87f4648185ea6e7e7b10376a244d4ed3f92f8cbad72a31f22ccf95789a8b147ce6b393893bb5153e495a6e9793524e4eb3818ed23e9391997acc435199491976ae5d68f)
(k 8 13 0x1193b47699258c3494a0a7692145d1f7c9f4404ca448c98ca349f9017ca749fa463b5521133eca53244c715889bd05232031752b448ca528293f48d3a968afc161a0879fc7d2376ae480a322335198929414b12f52e242ed213051318bb251248d3105ed452e5291717b2175d841da829c52f4f26a769014860a8908f758871bca79fc6572414ed11976baca50874a67e21d1775d9c1dab92549d3d9053b5123b5d611e3fc5d4a4916276876bad3a46d45a24f50114b426b6224712c495913219fc3449e0a4f61249e021cc38a024a55958aa61ab323e3fe4224ca50b14b95eff8294b12e25d233baa44a552b32da17eb2b186b4448ceb8087f2cc48a5c59a42c986b15332f))))))
(br 93
(br 92
(br 106
(k 8 14 0x8694192a7c97089296363f5e65060e41c9fa0f1baca1c55894c2cfe43459c94accc483a2f2d247191368cd053e2624f2022b26198994ff24a8da0e8cd050e951173f88913348ecf194f9352a50b262b394f1921a9b22e8cbae7e4641cc6b8ca7c4a6163ce468b9be9e14a40a8f190a543ab52d2a245d29a589f22e8121ecefd8f90d7fa8c4b871538b35285f1523c9c4434deb34989729440d5240d4a5f14a54e624ce0e495514cca39fa9c84a1a839278cacd0f2f0613f8e23c92776896c1c17d2e41cff43257270a39192b9fa0f0b0711b475969293ca6e1a53c9b22e98c1c49d2f2b7eac493840c66da4e4b128a94b05fa27294ac5018689b12620d494bcac3c91240d84a0c1e5b05)
(k 8 13 0x3aa8c91bf4518a33052611960cb50d12e25582fd40ca42cceb1fe2053f075188da0f0d42893ada9313e956084b97d07102a1102c17ec143ad461c41c62eeb5694124a8ccbc3f95f17142a0c160e0dea320a75146ad6088292afd2322044b525a59c60ea310782b053e2b445dd6a320ac155bb442c1be83190409d6c2504ff9ccb41be32ed51890db5e620b2724296883cb60b0b46582135b3c0519569194c53526241d1b45e5b590be50983057ea941d61a495da10583c350a1d525087838ff4d90b0d3b5467989b27298a84a52541fc9795a15fa252830638f91f42d444286d419bc45e3eb387ea5c9b3694a839232870d759fc3c897a0f514b94a09f4f1ff0d36a1d5ab1))
(br 127
(k 8 14 0xd5304c72f05ecc46a9333da9898b54c131c6c43932829054188920a8aa42988d59ea550d31c1c9f8892428fd4480be4c6a311f48d1a868fa4144860a49e7a86a665e414266928d1362ad0aed09f294ab4283994a918bf274ccf63622a7ca0a8d3b5823b482921afcf44ad234c5da1c5924ca0b0d83a84435323053d17af90be9196d7c9451f583218d90d3e44c97a2f68a2f5413ec860ec50a76088329d0b2364ce0e874a41c50e1c4a15190b0da279164d6da7158ce421e7e508a5887a9c6d17318a8b14c5298689aa952f41ca0a62d584853a8d2f0c691c1c1fc9b3894e2c49fa96a9cc50f1b7c88728cb592351b54a092d4d57a43cbe02ad)
(br 117
(k 8 13 0x48c53c5c94c7c1fe2e0a38bbb61a0af76c3686ad0a0c64c59096211b1982853c5d1f4654625282c6686c118a53876aad42325294a843aad5a24e62a1c76a5295062d4e2f214c88695694cfd1f51c941dd26469321da994088cca566252931258ba02996295b2f142a0919829da4645ec9476a84c54092513f76c5c95c161b0712949451c667e5ae4e1419ec663e4944a94b19978466828ba0b071198fa8d4e1c4a724a87038a1e3221e4b2f087a0a128c883496471f24645d23868718a89921c71929fd5ad5)
(br 132
(k 8 13 0x2f4fd12f48dfa990b1255fb2919225efd5887ecbd330d1314beda4be1a2c49549d1f14a43cbdfa1071949451a5f015eb54869fa439361e683a3446a1ad55a8988818c9f497c0418c9b21c738d843cbdaa895e838ad48d146799aa9512583a659213d39c6c992368cbcc3ce36fd1318da3e97b554aa711b828b127ca579879b244bd419ea647988929637053e8993cd072db1b468c912797a661a24a4be8a9eb2455cd493901918a58dd0429d4a59c15faa10714052e50532185015e8a324f2f6a894a3494a6451af41964a8da1ab1099808953886f1fc91a5d62d54d8a09e6d52ad4a0b39491b7c8afcd49acbdaa7111f14a59cbdab01091bcd2f94a3648d2f8691f4bc97295aab143826566714355ead)
(k 8 14 0x3f4f31db07103929e67eca45660e649da28e530d13e4d5538f84fa3458ab4bd13e2fbb6be1f28d15ab12f48697ac99fc6c4a4e2192a5c7ca9a7f1b4391f21b3f46d2a1671f1933f5187ec1d152530d58b5479982465fa3049ebccfd2b421cc13992f79a9e360ad8da1c3fc85562b45392b193f44bd6645c8dcbd0e8b119799195997daa3f425e8780b54609057e8799fd5612a771da7e97e36a1083559aaad93a943cd2a254fd11ac16289ea0c41a555a304f31e6c5558c92c491966992b61a2cc9194e435672f1420678ba16a1528a1919274bd66fd1194b96686ab411b216287320d2a538c524a94a561617b21256322547e9da46a860ac109513d2e8e6a78ba0a4142348160a5632f320a294a7254c514a4684dc8d32a1398731198bbcc42c4dc8d32a117ac540c1e8aaf)))))
(br 89
(br 87
(k 8 12 0x1e683be45292726c76c2d3211ea51054364e999792f2330520b0b83b4442ced5c885bb4232939d573050755c91911979c4cfa5692b29499051275165a3452576c2c92a464164efd4cb04939277e8fd12792c5497c649389ac9e4a4bc5d4d5e7132b883b14fd07d274899fc654e173054843ce4282c9c90a0e3b64b4b85893c6426f4549e16515278cc940ca38c2d19a283dc664efd7baf4839277e8a742e4a4bc83a5ea71470b232f7398488bd38884c9d0b3ec949392797c651e244859f41fa651ee7d48c647eb165249c3dd2f4892f50bf421e770728c4a5254bc97c9ec256492a72979f54242c9b90a661ac9)
(br 117
(k 8 13 0x9f47c5293258a3c4cb142529aa1562485154653b5293264a8c23e26828996289332632c117a26c5e9dac91414a63ec54c8f9315196082031f9aaf44667e26b298fb25461414d63ec947c94435199f93e21a8acac53cdc8aa6aa085ca4e0b274789da6a49c9b2a683154245ae7a13128cd5291933b51c663ed512682a8e455523258a485054ee321da27b196acec4f6764d915548b962d063f071aa274b9354ad5e8b1354c9146bd388264c62f460be4ae304d12b52713938c934480c7d52324bd20213b0790a658a1832908f5ca945052949982d50c128e5214a3ecf454a72ed6ab26332f)
(br 147
(k 8 12 0x3bcbcc13546aa3c33816d327721e5e354fd1aa5e8de58b051e571225c862c4cb99787eae51e27c8f2d93d24a6aa74354f989ab4fd33a4c2e5820cebd9287b294871352953a5ca7c529055c99dfa2750d29486972879792f23282b0416c4b5ec94564b92957a28b0d64bf51ef712f3cd263ccc5305325e9aa15a86cbcfd156f33550e24c4c95a5723d0d2628c95a5588fc15a25ebcc4c9628298a23d7afd4887eb04b10c647cac85d3386f478634297dfabd0f323e9642d092570d5886f828b0a1a8c95c86a4e5ed55ca5c5e992162465ee85af51e21759324b960892af4a52162031f42e9642d1f82ae5aa058a0a534f91f0b27694a6a2e4c182c7c4d63e19253283194f8c947bddfa182bd21a991321326fb795c91bde5e73)
(br 123
(k 5 9 0x4bcc1324262878c8a59c84d91947af64a3b58212985a32bd23e8cc15fab911e0bda3a3e4b13)
(br 129
(k 7 11 0x2c46aa950918a163073561a273058cae497c4c929aa5c8be1ab0912a588bd51a6c839aa7ea94de4945ccac4a5356a983134782f4b15cbf4c59795c83907294929058cae67e42462c4e5ea70fd41d363b49485f21e5f0d14f82c65724952f8494f23c5c899548f962cbe2693)
(k 8 13 0x4551e5727707121435724943249efd84cbc51d291729ca4a6acd51f1313a86972344b994913478b94fc2c0df255e9256482f66309405156a89da94c93546aae552484438deb9273131ab09859051295c9bc27c875cbb44057aa5212c97ec7c2f480b563e23cf389841d36406167eaf61244c6a9fb4f41c90cbc58898a0296bf57a217093b494a76fd6ac7d729704a9631f6a8f341c4293256858a6daa2b519405fabd848ed414bd09b42d7af3080a157afd1dac109395a4652cb11fb058f894bcd07859072d683c1443cbe32d55c8bd17a86b241bda26aa9426d625284b90a652757a2f4214cafd4359246501325ab0910a15c635e87b53919107464ba465daa70ba76c2c2f66a1fabd9185715267528d53f5db1f4387e8bd414754ee331f10f0b4f84dd1c356324a53b7e952354bd4dc7ca709b53dab0b37ae5473f))))))
(br 87
(br 96
(br 121
(k 5 9 0x815e993192b4c518aab0c98c846c4c4647149a558a12a8d56ca449a0ab9)
(br 88
(k 3 3 0x13d3f41c62725)
(br 55
(k 7 10 0x41c8e8b12a629cc5392a12ad12b65218b21415fe3b44ac15729311a1430510752a54f7398c51eed1408769fb055ca0c6491a22a85a33293fd5a25235c2c82a53196885162efd0c994c654e4a44ac151711982a7d72a3)
(k 8 14 0x2667b8d66898a539cc8c8b9254ad92893c5c3de53191a25cc86864860e93246928d139a2aa312155862c56660813b57223542ab2668b89846b14d1284e60e2d10ed3a8813b4fab912125a9ea048d94b1494ab52642c689cc5c95a508c93891a102b92b4a185ce51551d8489913458929a30b11ac5398ad0ad948b9829c4769154b4ed11e5cc1447ca5a256c2c8d1f24551325b434be52c549849c1449ca445d294555a8d0ad4f8b93465a344b9908ad126d1948ad2864b0b51d2c8a9452ae3224f197e927156c57c8485a30b3f43a8ad344b98ba4c49e261a32149616ab769252771901cdfb453a94aa164851503192b57a59))))
(br 98
(k 7 10 0x24af90e649b242e4a6bd1434be5245d2513b2f41c8091b137c848ca441bfd7aad06725e7b4092f246f75e844a463da0e8710749cbc91bdd92fd12683a321931726693c651522af94388aca45162e8abe52a25293be626f3)
(br 100
(k 7 10 0x485153f48aa0ea2a2641c7184c9426d322047112289519fa45c399473b83c3425f3f7e92f4ee0e21d130f6399165d7990711a48c548951c643acea09b3e9db254c89b1cc92a1a1f4a59ea0e0e14c2950e589237ba0c4256248dee737e8a2c944fc9e5162efd22f0d1399f8a29fe2e27a7490a2a8c8979ee1a8d518fd1363d90951a75e6a1)
(k 8 13 0x4c94a2c485a94869621031945ddab951ce44c846572ad49871465472f12182824e32ed090c2d1951885c851949c1573071e6809070ba514e2f31025288184871a2bf6323f45189f995329b0faa29c64a0eb51c944d91912f214950651c1c07b97a0b3349e3205fb0c2d2341e421c49b92bcc4b83dbcc20491829628328e7e1628328e0e3dcb128e46fd5c897a2c7ba6c8c90e3f519359ee53075cbd17132262267b5cbcc5c9258086523e7a1d7433ce26831194890124471a58479fe911fe718aa8d5abd))))
(br 98
(k 6 9 0x236f981a6cff1307f25cc1948975eae460890c954312149c6c9e26c7cab43e626c10ad9a856c4df31b3fbac18242c8636ff)
(br 96
(k 7 11 0x125485d6ed14a2ec04fd1d652c647e91a545134c5da414ed7f86acf48ca34929272868590bb5d64fcff23c909ee3b88524ef39e9fd4aa12260ed92bdc46cff1323689bfd224047c8899fddb25465d6232f711a85c4c89bfc799fd4aad0eb4f95a4151e4847fc14828a590bb4b202fcb64f0520aa579b444654a6a9272c30b8291346d2703f93ef792c2dda232f741482bcdfab9)
(k 8 13 0x4d484ca5052b42949b3f93e7f8a54795b1b12784bcc52882a1a1fca376a3e363aca325c529fd3946d5a799031ee13ca55188bc0c85c9d2e119a9c5c2a5463b5352a49f3775a3c81a3649eb62a71b1ef17988afc6cafc5c538898190345d065190d4d4ed31cddd67f1529391b49cfe49d2e49c51c6c8bbde621371b45c9994f1975a7c4f9333dc4190aa721c9e1ee87338a710e42cf25f4b899a168705d448f23aa7d4620a8ba168322e4365292c0c43c6c44a8cff3f6aae49f8fd80826d0b1b3cc98b5484a62fd4492113e7311e23e4a19c9f23dfa21dab031aa47bdc20a9f6abac4867e42d196a879a073f7ea5c7f8834f8a547a8d724dc4bae49126629e062353351a1c51884a27158d88726f13818b19392744ca57ba3c589365c94349451c6dd69f22644ca38dbfd5abd)))))))
(br 97
(br 123
(br 106
(k 8 15 0x24685a6c5354a27d034dc044a67e89840a5e2e28ca50da870e22732f22f2d14b292f92941894c2d0f45ca697a788d9fa46ddaab1312f9d660a8c215468704a6cea7c2d1743c85a468b97dfa093a797e0a97328ed4148289f214979be1a912f51246d4142d05086cfd033f90b47d2f2920a8185e9fb1b4153f234dae48da4a86824aed9898313037cdd27af89b1dc6523460b267f0d15f9ec3e5246c92a022ba9e9948998c3c2a4993289724ec19e9311932744c365e07d2e6730d4049ebf480cd49a91a4f5faa5054922469133186b262e252172c19c96b1bea327273172b31b0899e8c9a2c7e0aa7)
(br 118
(br 96
(k 7 12 0x1fb3109b32c943e9254be161ed1b4dc3444c2fc6e620e6409f48903990a81a4652979964a12244c9c1950a3eca43288993cbe1aa723625e9e25cca41512495050f24092e3fca536b91461fab325282a94a8a8d2e43446c93ae683054f90d4a444c155ed1)
(k 8 11 0x10532457cfe651524a84ab253f1914a598a52cd054fb4487941929398684d91a5f09bafc96621d652a635f8ca9c57abe8f8a0a9a94abf259f854c3519978a705f85a329715f8d91997a3e632368f8a4a829cc7e329f1294c63647d239c93f48e4b035c89d0858ca07290a92fc349f90d4652e43606b92320b19797cb986ce457c9f2fc6da2a327a928248bf1b98897a5ca58c92512946e9e46e62950c22a49d3892946d2f48a63195984dc949291b94d848dcc44c4be529662453129e9fa8c27a0a94882a524f4e9c52f195c859c6ca4a722ce32226b398a742f8da5993143c48d0f19233054bae5a2fd))
(br 130
(k 8 13 0x13d09ec9d3b011521c50193c3486a024f87113e9529286a325f42c6c8fa364a91b27b27808bd8c9214dd2715f3fc6c49cbe1ac123646e9217c951264e9c632fd27a86848501a2a253a24f3d4050d3293f27f1712e325132f518ab47c8f93d93c0423f4539957192322464e264c9a2c358249c3993a558388a548865255832747e8b197e880a74c13ac448cb598da9c27e361669f12e13295518a1a54835292750d5ec10be5985263e992568afd3994510117d2e4355e9946c57966fd1462555ec132b440cab33f94e13759295232f92329f2f2322065f8d8659cd7c47cba1272f4b919758bd1230327e47495184992e52a73612368fd2448c6428a978cb45fa4e468d0424c6f42c3494bf582b9)
(br 133
(k 8 13 0x314d1252f512112664ca56668c34628651cd0f0f53ca7c39abd672521a17a739085f45c9f5c890a9486aa5a20c990b143d519a08a58b93eb91122354ad19c88992a8c0a5a6ae4d1908bd4a6324a54d13ebd928b3344b13242bda24bcc959ca61ac1162608ce2533f51857a9697c9491a4a13258a765e4fd4f2932f94bd44a52f4c92f58848cbd930d5989cb24968b392d058a0bf39435a24e4a524abd16613fa197c329ea87d9d2e4bc2fcfd673f81952e8112ebd2969f295cbf42e5622ad4a9a839af41de7ea7aacb99089a8afa2af6321fa2ae9a99166b11524f8b357af64a29e971721fcaf60817d2aaf29e7f52c5c9192f529dc418a52f841a95a22c4ab0fea54a8bd0befd5ccfc5c8e6172294f232d3dfa19c935eace52e9)
(br 139
(br 83
(k 8 13 0x1fa6089ac96b69f23274d4ca0a9a9a8f5495196088c94d92a05d27ecfc4344a90b292e4566529aa5c809298c972a57e8b9748b12f457906328fdaca044a632a50811ce322548986b2583431ea4644ea347aac48c95b7aa052e46494a32f5528a51617aa04b9748652028690d4067a971019ea942960286a24b0a8290bd53224c3f67a3c8ca8c9ea811ea8ca947aa321dc7f252be9ce1ac960cbc3b91229b317a88d29432d849aa2411b4d98bd42947eb26df3d2f817b353ca7e4a4c5354f4f587c6c5e962264435333f2bd26274b112ebd2366a1d75f2bd022349ca2486b0592a3)
(k 8 12 0x6094b1b2ac7a9574d16a3f43f92ef5588815794d5754b290a0bf4e9468eb21a4ea5d323a4c10ee4a4ca9a894a6a6597a655e08386a644689796ba43b9062750d4bbf56205f4ba645063246b040fe83236528dba54a25286a5c6096251449529fc52a7c48e72af1fa9a9625295f2829aa6494a1a8d9949d4697d46d104a9dd5610e2153e2ad2ebd7e85ea7c81236ab7491b1d6a905f4e8d18d9129f10d548e95aa5c4baad3207f5591b411015586897e37351d64baf48688590b2546c51463a4a33a82fa8d0e3f52e3f4a31d27e85f519fc27296a0c9697dfa975884e97c8928c3ca7c485d24a4969619497dfa975e90f0fd87a0c8c92d464f57e97c609d27ea7c3d5463d5823d5d27e9fd4ab9))
(k 4 5 0x237190a2a4632fd0a38c848c65fac5))))))
(br 127
(br 83
(br 141
(k 8 13 0xb1099234b61e4e677090cd57a485da20279a6a243f9213a4ce9b0672366a4c69af518a13ad52f4a692a51a360224294af48d7484fd1b217adf498846c0446c85053b82e98b4d0b13f9468d172edb089f13b3f4d901101a6c14ed9593f51c95a2e4a67f4312152890a95d3351178aa024fd5b82aa4264c990b167a534469522058b290f248532409622c51b357a97c1e4952c44a98b3d848a5cc53d80899304629124d8c59ea164229b317ac3c50e02629ea5893f17b534d45d94617b5542b16420f54ece43197b314a47acd626f9)
(br 116
(k 7 10 0x9ac9d391123bc14113059fc4c5291a4d53d939514e45054da1852d0c8f9ec9e0a7ac5c988c59e93d7589aa628d2f45297b4d0bd9aa9a891675297b3d93c24a694d4c94b4fc3acbb3ccd41e5129ec9d4a3d449ca24d54d40a951a1135503bbad8a0e6772264e7909744a357b21)
(br 106
(k 7 11 0x45c2a4bb43e6313172518a6c7c3cebaa6c9d2b0913f52e6205ea261f3189864cc4939f67b1522a8b89545d2e2729ac7d2b26a89cbd764bc8ba564e26218e6b1309716c659ea561f0124e8983267b272632b4a8999791751c344551722a60aec97a592b9f9d60b986ce5412728ac042449944a0286d464f05)
(k 8 13 0x908c584a1a971518488990aec31642175212c61b3f1010e656ea33d848328f64bd848986c9c849ea868c5436d243495c04893d69b0f0314ef4b908a8c14122c550e530d18a7a93544c867e47c75a428fa2677090a3f4d4c515a598c588a8c16264c62a1f4449ea8d4d6433f12a3e889648a92750d129416973d3288946c5e72a312a2548590a0a4850f9791744c949da58a0b0d9c82261f3109f9961b29094abc82bae1a4361f2ba190d07ba8a874b2421f6724367ea30ed1467d9caec4c6870f4d85e9db3124276a0ab94044c9da25592245620cc244ca44d460b0d93b04272486c71f2432f5d90913122ef546c844f62f15a58296973d173052929e8408a8cf4a289a684998c241ce9715939154c49b149908bd14b90d36628914d4c612063256c727095a6d2e4227ca5c5e2b3d14b98bd61ef3))))
(br 75
(br 116
(k 8 14 0x44d172264a5358bcfc45e5ab114d4c9176a88fcb57b011826898a1f4d14c889a2444a6cb95ec8462a9a535aa4f562246ab12a68936b109b4d4688509a8d0c59b88f80a257b0912a26cbb9185dcfe2623c938b96325b4b2b7278fc144d42c4e24d5513f98a46a17299f818b4d11b61a5c5e5a132102b92969a5ec7d1326b178089fc4c49c5ca5c7e0a29ab905d1f58a9910b559355356a8d0b926e6a53616a512f0faa3628236173f52d36bd9097c56e127a91f45c26e6b21b688f13649e6b0914b4fd37215e9012468f8a593c142952a2d441629372124e4a927255126893709a694d2f45d9515b5278fc1429ab0a8d8a47c5c24e964fd535dc4e5a75)
(k 8 16 0x2bcdc4fe26484b187bcca694d7c962c114f1957a3b6723b582425217982826d1a69a8ba545e9098fa2ea36a90d1634920a86cfc8297b210b11493fc14ba0ff05868fa76ce429b0b52885cbdda50e0ac10718b917909178abcc8aa5e4e54182b54be4a426d4b4d3b426caef3086a0298a252b97b561eb92420fb21828bb1764f2c61a4342ee428d0f2ed24e2ecafa8c158244cf50add0446cd44694b4d8b89ba7e7f87c844694a0e36558c241d64e49d7649e3f0579b441ea3bca4ea405215e929534b52135143c80a128794c3894d809dc4d6024a61a29ab59097d32c5))
(br 71
(k 8 13 0x11b52c60c4c8d976b10774fd473717652d3f519136992f44cce27ea311295bac0fb154a6727991522a9fa8c9b6ab4e6e4bd052c44365e82a2419e0b2b938790b15d87151d2c4d577131272367fa083fc0673058bae44c8d3528bb468f222a992967a1da9d2ec43d1a3d50969a94af97849e12f30f54693a76c6d6245c368a8a651229a755290d1da7521b5160c9e0ad11763d63608591a77a590b9fabceb9b882cfceb2622bd059c87acfc22672af3aea28d0afa595b8d95b14a7f1465794af59f93d75cd62e26a6a8c15ea7caf27a3aa941766d304eb4f8c13ad623055e182589a2491d54b0516a57846abcf629ab529aaf448a0a7b7d29a7552c264ee9)
(k 8 16 0x3cd1b11546cce8b890c5c2ed13277984b51548616939374d22a93bb44da4f0560882c9c45cfe4550533d3c20e5a28ca24d4f249e0a8926daab91272ec894c85dc843e5769512a90a141f3618ba8e3624f09455e6c51daa69218b8775260a4052117693c14829772f4c849d4b090ed448939fcd352c8493c15e64341349509993d36428d08d90bb44364f0560b443acbb82a121dcbb3ae3e4de424d52d8d8c527a3165a828c5224b99ac6c9aa0aeb8b85a8832554a5cd34bd14a9a9aa5ec042e4da3454a2f4bb44c243b9322e452b45070593ba42f4ee09593c2515798671dc90835c9c4c9de5e2260a535054ab05a244c18b4da58992f5d71f09f10b2a54a609de964a5219f84d4a33bc7dd73717aa6a023054d82836a449926a8d25456e6a892943452b4d84c9c8289cc152d0fe14c799dd1b4d4a890a24eb62c5dd2af))))
(br 135
(br 83
(br 121
(k 8 15 0x2a3351159284b18e932908d948a39754b6acc445410f47294c96acc4fa354258f625cc625c79324e7271412e93139bf43e515318f939b4c94a826087eb5662654a864c25150fa84be58b3d2523189288590cdd3e9b06acf62a9284bea33d081a6c96121594269b2504e957275285e94b4d84cf45eae64227a4269aa508d3c85499cbabd22ac929a8dbe42569a9eb5662892869794752e3630451d4b59983130fa4e94a46cc6525054312e39d1c97d4439d2dab192de305358d9254d531a588dd35319787318c58cfe39c5c3e4a5698b5be4a539a7e6ef5)
(br 106
(k 8 11 0x5ed644667e5ec244493a46852cf4a28b8852257b312024be623e44365f3125f019e89ea62f920218cbd98cbd120c65ecbca3a9660ca633131319793120298cbd1213ad31da73192769ec215a67e9531b1122a4c998cbe7a1c469ae49792f98aa498a76328715d3f6620eb39c9452e521a66397a2f3195897d650922f31449413e41c5a67e8fd3da372924e2166317282244c19491349e0232443a1443a52af9be632f9e94113143cbc528fd28f0d98ca43ae9642c5e3295)
(k 8 11 0x10d3d49f9129788911285338992f498b243fa2ab147c944c921429317ac6c4051927b590b99abd52e15980cf4f54654afd1fa8ca868d8a5324794788ca9aa5324b219c71132529fc5297b194281952b3d1faf51930d58b0423d2a7a89e93701a1854af53518a215364c5134d26af58dbe44e92a5c8bd0e29d232b9a88892cceb48832d6562054d0444d664a868afbae32858d92526a1e652b911b97a53197e8948fa0ab2f4f35944c9494ae493a5e94c3582ed)))
(br 75
(k 8 12 0x10d40449b147a9374a58b0b08f3b4809eb0b5990b3b57245cf9a1876acc76ae65ec114f9497a16281163594d5a221aa7ca480cd5722ac4aca4ac8a7a1c7929e7aac66a94ae616156d112fa4868d266a8c94f94ae5dafd1569b876c64b54dc3f4f558a3c58e8eab1ea51e629d598a3aac5889a94b214c8ed60cdc264c1188a52cc8e39ca5a2103291fb353b48aa620d1a4bb4fd949351da7eca6334722a94a427aa330b0a21fb29504fa1c45d54c7d72f32024c5014387f4a4ed51d0b4a851d2b3128f197990d0e24acc43892b191098cc065e3f494a6aa0c64b591979898a243f65285d3eb2871297e88cca4f38f8a7ca5173f9194b61695202989014c512958418ccbd72d5)
(k 8 13 0x225193d43d566c50b33fb4435517498d53f96ab90d18b9174c897acc8b9dad12e58226eb31824e94ad114d2eae5e72126e3549bc6d0b26e225196acbc6a90b9bbcd66166f33b5a23f4a6b043f6964bcfd9ac5c7e91550582ed14a4657a49ddaf31354be32d55c9e47c9da0c53d636f90576abb48aa5e3d55992c2c698fe3e4ed2bbce6e3e4929fb0b29a2e5da0feb36acbc3f8b92bbce4e24c355734b2144094af38ba542b2ed4790b21699978232c942bb4629eaf98d9311dab37e8993e48d87cb14d19bcd444a2a7ca04ed0da4651576ae5e616a7116b1f1313e92a7f0712a68e8f8893fae5aa870f34aa1a2172f9b84de17253f4f34384392a0e28725652f3628859dac122e76bf5a2af)))
(br 87
(br 139
(br 116
(k 8 12 0x4852d494495621966a29b014549ac854a0d19694190cbc6294e2c84551b3f9a99c3291aa340cdc4c91a2366a31446a54a7498a70bf1524228e72eb29a2f4ce4ca5c5652a4654ec14087d27239a9c8c8c146a554b291129e82c6759866a8d0fe3393f79a058a3cc519e68114d2c9e6a54aaac2e8c140849c15154d4fd202b54c93522a5d3f56226a408e33f12efd060956c3275e8b0a6f415343e97b7d282a6915a591975a4c25af54556359058996b2b69eb354688ca53270812c5fb3926a85a528c880a35199c90b1ea8d8a9397e97d4a8f)
(k 8 14 0x11327e64d0c1928992a02225012c61a485eb2f0b1869ea2f4b10e2c992a3c92a1a7a87aa6469a047aac52e103193d54afd192408b158c649c68651529495011930d9388114540af4a58c8b10ba254e7451632919258c35fac118275a2a2049d2c6727e840a75a6648894551aa31a632834d93211a6f944851194c99285ea5c94b0439a963258c236434b7abcc25e8148e526488124440a5cce2ad292251504e9749540be5e63e4eb09d7cd2c448717589d7cce4449231551b1475921698932a4d34b81948ab4d32588408fad352ce5462543fa644892b0524e85a32a56094147c2752f3512a5589547c1428e461028f4bac5fad1))
(br 147
(br 116
(k 7 10 0x264a52422264abd24a14b4d24abd33cdc329a219cee2f56729095a68a5949015e860a34bd212a524909a88bd92a3c8ca2a42d19a288122a8d092a594bcc25cb33052a454c10feb39b84aacc4a8c1296eea6d1429ed685cdce6304589833f0cab31261a26752924608a59767e12a489749359d451f05)
(k 8 11 0xb12f42c4a264be4648b5325f2b312a0e70b8090b86838941329930b929094050d3e54e435a2991198284899c97193236289111e89a5f0b024cca911c633055988f1d489a8aed12a5591f0568bf41330d13295858957c8868ca9111e86a242e92637a560a2250d24a80be44a912224953988940519328552461b055389929486a26ed0329d52220c8f528a1cdc3aa3d2b0568b048c864a445e932649c6c214a2967a8ca56520e24a8bb254653a424174c1a8c143fa8af925205d1be0af99ea541f264a76128ac9497a825068a2944ab065319539132530953425652b34544ea264abe58af3))
(k 8 11 0x18a39bcc4c8a362899688a31a6f34aca4799a2749663a5d6152fd1024d51ee99f8d118aa3105689631cd66fd18af320a9f9d6e9b3a1c42d821a2d30d1828f647cfdfa58de626a8f1194553f47bcc5282e94b7747c142f84ac16cf2974a5c224871dcd1978b3217254793927e4f8733bb154642c85b45822974d2129f2133f03e995a24fd1f0574cdc4784ece4c9519823f519769093044ae8a9fbf4a293f47ba60a28ad358de6a7)))
(br 83
(br 139
(br 71
(k 8 15 0x529fc2c4a53f97675a0c7ca5c1fcfa3e4e2c917a2f4992c66a3e458cd5592e8b12f5021fa971f27f5288d9fcfd1f32764904a894b5d860c94f98d9253e64e1e505235d72b1512b33982943273277c8c17e8b12342e9aa5ebe66209ed7d5d28e9e963615664ef9182fd928829f29d3046092ebd80854502d52b282ac46088d98b261a6512e4fd1b0ba40993513f818cba651e41cd2652c143fb264e1933149474c15019a93126252c045192e3fc351a89162409922949d9a88dca409f4d8dcc48d9d31528a9fa97351e674d451a40c7f16240a5ca0a94c17ebd4758a2305024d51a4d425c8360a05aa2247492628d02c125d7a1768917651b059225d4b19)
(br 151
(k 8 14 0x28cd30a981af4d5206195a6519aa8d08d5188d6ab2492925436c254486d667a26a7f215ea126d32f4aca6a8d354c9989b42751a8288d96c732ed7a0ca4351a8ca05aa4d48d34d321fcbb1cc4e8f54c51aa32429923298b55928915916c732e94d49832a64b12c2274d59e9eb3517293206a21aa8d2c47aa6446886975620ba731630d4cd642c652869729307aba4fd2523d5fa71214a29ea99a5a064850d464749614cbd67e812fa5c5e962099399e52621a654650210d39c9c5d87393c64465224cbf4264812c67e8d873939fd92c11a627afd818b92748c9ce4e3f49fa4f190a6c6d3f3fbd4921fb3d3d5191eb4b04e90af54693d7ec6c808accf5fb0326274a322149d354819eb4cbea5)
(br 79
(k 7 11 0x55a14731127e893a6295415aa21582bb27e6a9fa1c493b04fd3c844cd4c190842a6b3d1ab19829273d4505023ad566aa14699d6172791aa8d9fcd5d2671d2988873a50523429602749e6c24550d4941e64a98a1474cd5121445e9e4c9079429214c5599f97e7a234c93e474a43357ac6c2ed7a46df23f47ed643cbe50246d2717d151a65da266a27a8cc9c3e4f2bb26252e7a8cb4d4af3)
(br 143
(k 6 10 0x4e53d2436302964345b1b4ca29fa8c8d52367225ceb9a83fcdcb91325ed1446b547592e234d526513352e87724a5c99446bd460c644f4f5758893d5327f408a29ea9897498ce44e91a3fa2592a3)
(br 63
(k 8 12 0x591124853149cba851026498a4353d28251593254c68ea328ea694d24b47b094d449314ddea564409922c6b3259ec6c1f34192a4e9bbcc28ca2a62f3698b08ab9ee4c516c29ebce4e354e91392e902a375826481609f23a54a7720a435632b13a40531a6a1a8928ea6a8a536623a5219abd6375f064b04d5328c929481192d51024e9314d5aa5d102648c1bec367a3043e62682b54e944838cf4f52242067ac135492a7a7abf4529726a82e9e48d40ba4ce24285132468b1414cb6124a98a1a74a24988b1ac97d113353264b3d0566628d429219a8990ba8696d62f58d93149498ab2434b9589746a96227532469133527a8688d2750d988b12350d305ea27512c908d274ce2787490489192f54ca05473f)
(k 8 13 0x1211ab2546c3a6425164a356627720a648976ac643f636f52c21831392a620c93ec95313b8f90e2354fa510c128df26a9950507151b267a234c9081a8b56333912e8d87aca4accc4354c932c95470d1297e8b9205d2465826a8fd15640ba5033acce21412640a150e2a4992148d434ef6110d3a6c298a24a2a62216b33d08533bd6364643e91b391412c64a236622c5210855891b31ac9744ba7216285162792e91a2648d44cd41948d8d87d225724148d2c61a9310d4a90e2549d3c91a2349d44b25465f))))))
(br 124
(k 7 10 0x24ec10448a59e9fe4e75b543f85867b250914060ad593a3c425034fe4a3d4ed28e949f481a767209b3e9133f6aa8c355130e65287f3ec164ef320a9a9410c93ed850117b3154884c95011da3b6da3566b314d96d4d54d7a85d44c64c858b1b)
(k 8 13 0x12a92c2449d474d4a539c647e87ec2519a584b94a44c25a613598c66372f147456c61724f4e96ac545052939c664e35494a6aa3a946ac55a62428c9eb7d252a0a9a9aa8e5f0b132567258dbcc9e8ba0f3a8cf480cd5120e9a9cfc80cd4448fd354c18cb242663634de67e9d260a02a5a291b14afd17a23d4ae9192d58485994a3a5128f0895c8f634c7379d9c29ac92329edadaa23c6adadd20c139dade75193c14484b120a4a5fa90cf52a1dc28a24afa6a4bcd53cda61f5fa5f988609e6505ab1523660a4f0520a4d9314e4cafd5c89fa8cd315f2fc6c699464bb5479a362cf416ac9c4a55f8d843d05296abae321479394b4fd4669c4c29b2734d124dc549aa9a24f4d1524daf6823f4d394c0e4aed)))
(br 104
(k 7 12 0x2048aa4274aac90a2a236024552abb062c8e4217c832548d9f62a4549780841a5dfa2eca31465f0fa28d2a97106eb081102bb4ab051b4113a4f52d3f4809ea9d4c8970f574a24518fd156e946d525f46cd42e64634cbe46ce944855ba45cbf52e2148f9772324d830510a0fe4bc851912ad37985d1194b91a95608afa344a8bed35194d0a934cbf3d11b2fa35d2a5)
(k 8 16 0x2d479aac53c90bd66e234fd8da9452b5423582414d50da1c5d7355a889051468e3312b249b057a3f4830ce224928d52a3c3a65a7e96a0f2e93f4da12daca829c915a6a8c8c94d90a2af31ea8cb048cbf449c7fa69fa485eae9528c10c1448fd8c8e95ad7c838291b3cce90f33a4fd4b94c8912e51c657a0fa9720c26a6d4b9065853954482d04834f21a968f282a2428cae3c92e0ba9738840a5d0e52ceb41c65aab91fa9691a4b480a35764856a177230fa405fa970a33a4f355a368222af30ab9fba49693a9923628c4492ee955a366a40521202908b9516333522a2e4e93f52e28e47411123b88924285558970ea3ea8d73595e92112f46e7e24a895da64fd0be44a8d9250c672424850b1b038d84f58da8c144b540bcdf2c5)))))))
(br 105
(br 127
(br 79
(k 7 13 0x3556214d7c9da3d5014cc6c9f94a849eaf313d80858cc61ad55a82b94d0ea8f2664e8bc6c163492564e8bbcd76a12360baa512752c2493c144151247c5f4baede6d12424249e8731f642f94c90948490a02bd24e97a6a90be636535090a311a95a0c55e6c5117485da425016a98a162519c53714d4dcf24c5630911645d273893b52d5b419172b72f9bc8451c057aad)
(br 75
(k 8 12 0x3cc3cd62d10fa2c60e2942fac5e6a112f25f2144d4a05735a26a52c542ad3149094f26cf59c851c55134848493b90cbd5a45456a9b211a30579909142a0c545688b15a2e8fe9b2128290c160e0a31ec8b94e7643486cee5ead25a8b90d4b60b072422b62a4562ef35891f45d0913122ca1a58ad58c549da4e8ba5f0d24e5854996c15aab924222b314860e1631529a534bb217990920298c55aa28c2e49990c1d8a425012c2988a679c844c62a2c6128093b4bc9ba5f0790a2d5abd)
(br 87
(k 8 11 0x21aa111f4dd1750b24b922e4c94aad13d3d444b453229490af55b2f2421733f8a8ee424649eca54fc5c92a10e4a96250d267f1593858cf62ef314d0ef3d84843a9ac986a0a2a6a087ba6c24a09a3058f85060a7ccb62e0a199a6f4d16268864d35434914a2e56228593391922e4ea1727b2724ca1d43418a868a9468882c341ecda5dcb572b1087264269ee7a8687b62b2424ce21bc93568a326c935caf64307)
(br 71
(k 7 11 0x355420a52ba8c8da1d051f29c9014c5ab134dad42cb1522a94a128123627f1583d054621d2708b2768307828a54c431c7ca6902a38868fb3f43c5421e9682a3e4fe269b6aae453e2a2631b22ad54d92d4c60e22687cc50156af4498f945456c4cae2b45695e4e1363e5533f4388b20a3561a142c92f4d54f5058acfe0ebb)
(k 8 12 0x62aa4b517a851215a9724fd1558bcc849f28285a9733990858ae421572bd8ac1c14798c4d6a21b3125b1b16727886a14791b4868da7f9f8bd45c5572d520e1db152730d13121b3958898c3445e73016aad54224254b241c5017c890be65e14b38c860ebd629310fa8122a1f673211059c88394b399688aa7f3910b0786ac42f9214560ebd13f9690d98a3617e2e4b5354c480a62690651ea1a3e9fe2ad55ca8c5c9364bd322122562ed1314b97989521aa911284a948da6daa1c521132c53444150a58858a0b2d12da8a630d6aae60ebb)))))
(br 131
(br 121
(k 8 13 0x212b5136bd1274be12325eabb115a6a0a22a92ab5aa1318aa8ca489da0c157ab90a513684ab5aa3557a15b1525f05121859091422fc865f4d20a2b62ab121249d318ab544da4e45915484bebd5ca5ca290912b49c39cbe12f9628979f2b5528a6c25622627a8b51627384cdc9d64852aed27073294879792f2c5924ad255349390e204e72f5ac25aa2434d4145350e2631574a0ad5109494e6494ba29aa0c552556ac572a714a5e897c9519649214645e92f64c94f54e88b902bb0815da9428d8abda2884a4a6d24a9d212455465889b25ca2a7e93909455654182af572af)
(br 133
(k 7 12 0x21ac91a2a50bd52a5c82a1a8aa424342ccde49d3496c164e15159a1d051498aa3220b1f49e5a976a919115a7d0405f93d060a283278aa3290a5d7ab90b364bd4508d10a33792624c2ea1a7b9387bacae562314ad12f929194855a2749323290a058b450a0975453d88aa3290d3d4549ae57a49423eb282c348690d97bd592af)
(k 8 12 0xbd8aa32b90f58d88f92be42cc648912c61aa7939d649c4852626649c850ebd5c92712759a3c64a9c24a8f5990928b2753a1c5094ea9966315263d5451ea9ea4ac917ac52ccf6af7c80b138c154d5ca5c24f0524f4d5ca9c0bb4ac256649c4950d5d9251030d5ac254e0e7472ec28531504205fb518ca5c92925a69fa4c55986a9d72876acbc2f5d60de4b5274f12f17d26bd145409455292d5148acc50e22c96a627337b557228a8ab5411539ac44367e8720b456aae41d282ae5aaeb538bd324588ad2e57a649bc172bd325d6172bda2a4d5f17)))
(br 87
(br 121
(k 7 11 0x17a484b15ca5c6496252a2aa714e5cc3c82915295d21f32543c74c15194e921314e941519a281c50ec52b42b57662a548a9f2234a53e4763ba9e5212e175272113fb0c142e86549ac573272428c93f14ef9928c513252ab4529f28ca9e52324a53e45e8bd4b94aad1f2c5a2849c84a324a8aac57317)
(k 8 13 0x2e64e494fd769f33b0f647864a8ce90c951a7e6e3f4e987921049c857a2b45e992b34c889af4c947c943dba64f0b0ca5087b1d2975c887688b3133276484399464a251931451ae4243614964e27e6ead5e83da5c13ab974c9e0a12e652246494b191467e932b30f6439467e89bc9532a109959b442cd323d9262653e49d375eab5da2544ea24f526ea129ca310f9ea4a325ea50a3df32f1923245dbb54215144c14f94943b64aa11dad1978d1494295772f0674993e1cc379266b97af55a17a4bc33b14a164a2476889ab4b95ea5c3254256a95fa4bc978a6b97482864af926e14325a2886cec53dae7eeb19227dd67c8e90c9759f3251ed2c4fc43a84a291aa76494a08d62b25d6192a1192c57cce464a52868bd5cc554717))
(br 83
(k 8 13 0x32612529d6d51928f46ced0b52e52627cd57c9474eddb0f109214f51217aa65f21671317656a95da424295622633d4650e25298a32a50c639c249896246612875a8712953b155545418ca1d730f6acbc4d9352648ab25ea46515102b15c839bd5314ec5da343a62a2768128632d5256354ad31ac48c8d55da7d4a14b3d236389ab311aa27b09464534bb21528f57cad427b093d5f2c512998845a1ce96a8ad58ae61ef3039cc5aa62874ac44fc91519fac91457c89121c64a8e7ed5898d52428c89ec65aa355d2b507ccbd327e8f911331465e63cd5a4648aa7e458897ccc5aabb5282c67227d5aed06551a1e4c476cf5194fb54c575849d5ab10c61fcba21497a44de26a9c9947ea1a80a0a890a39f9d71940889c654a4c452c64979468943b557317)
(k 7 12 0xf5494fd6492f314ad5e8344ad97badda3d426290ad5eb1b7c8a3bac4c51b59be45088710e759fd662cc732948ca4aeb56cbdaa4dc3e66f09137529f2f50d1528f57cc9c938a59baf44249abe66ec5798bd0d5041c65aab52ed426892120d5aa506aad542688833b48d9aa2431b3564abd56bae2e9f)))))
(br 93
(br 121
(br 127
(br 83
(k 7 11 0x8493d8ac9c8ac7c2668242456c848487d90af490a965e0ad52c8490d4452a851a54493c249ec55aa6311a978d52362a52e26294bd3548d8da2c4c8c164921282f54c51a4f5316ac5c9a917a585460b1f2829ac544da829ac86664252197850c54a5115414c68908da6bd44689e9db410cf4d50c1e4e9f)
(br 75
(k 6 8 0x13f07d6887d50889cfd365cd4444c8f17e7e0d2d12e62f351a25c81f692d1262a4a54ea254711dab95087122a9f142354ed5c98cbf27)
(br 67
(k 7 11 0xa90fad12264853138ab4a0a0e1347184a2ac513e1aaa9768fa1173156ae44a8b16884ac9d5a18d724558a28f330e22436d4a8d55ca273f4d9b42a5722c55a51c8988d4a9733f4da94648c917268c165e04d255a25cc153e2a2c513590ab4d1469090eb310e25cd45aa890b99a94725b3f4d89513d5360ad10a531ae64e099a0c558a5f)
(k 8 11 0x898234aea18acfc8a8b11f6922acd52c5732727a8f85c9433f8ac1c2c4a12e62a264c92268d2c5eb1729a2562a4f4b914a448b18ad267e142b1136c920a2b642505215252a8d2828aa4293838569eb132829527a5cac62eaf1213a69a1d2c53448a94d29612a1a48a1224485415360ad13d52a20a36d34ed5c85c868a352b4d096d354182c7c2e54905f50d460a14246d36132311a20a4a98b4d50c54254b92864e4d84aa843e8e6d146c860e26ab93149a8b9a0bd43e9ea4a935ad87d689355cc862e9f))))
(br 131
(k 8 11 0x4945096274c9c4959226d7a455194bd1b09141175324b496a4a38975624683ec9592f522e7694a0ada0a646292a8d578952947c94a76ad43058a68a353e2d48d24a7ca0a993b426e622bce2bd4787ca9c29d4a5ec2412b0b7484865e85af4ca3151aaf40d143a63e8a89f999259f8e9232a712e22a7ca354f3152874a7c2b4e9a6c9c98c544fa5f1902f4cb2f538989628f56c9612d510552895232876a89295ea125c49e2a90a948ab5442d4a24a8f24e97589769a0c6971361e51eb108b4b91546525438b124d1ed55681e53e43a6213e43d964f1913e23c9f989315264f150b1578b129c4fe829f3c89f50c95dab9)
(br 139
(k 8 14 0x53d3d509ce36314a12555647bd4232d53e85854f8a9eb4d36939465fa22b4f34498c65dab90c923460a62d53e92107ecbc9f2843f942f993cf44f91a455aa49df33113e49dab195288c93ea524a98a2a195fa49e32d55c8c91324394af923e8d24e9f7aa9c588a51134c94b2956838a1d136292753ca09dc25cc1a0d1462a327a8ef294a84a962a1478f923452deb290973047ea42a59791a7cd154e11f290ca50a32ed0fd29ac572af)
(k 8 13 0x74cfcb32f459b24b11d24852a2ce4a1d27ca06268c84089560ba60b4503bc4d5a21c2c4a574cfc774a8775383787143ab4a5132c959ca4588a09dd2a18250c4c3e6829562aac608871db3f5583ec14ed4f8971b562b90c9439271bc569668794840a5c5291a2364e4b9bc4a9029f1925296687a281c45d4bac5723d41fab38997a1517ec4d3164850a62fd4654b2f262325ea52be41f62653497a28c926e6251d41325ea52a3429a7ccc545529414d5ea29aa524f055ca7c828878c8a0a9b051154667a74a964e2e4464be7ca96624a47ecbcadcd42ce4f4789b554f1f))))
(br 127
(k 8 14 0x506428d11f808a122e8d90a94b39678a9412ce8d90bb45295647e2a4c62ef907cc5d1eb106327e3e4353d14a769317c962ad13eb929e2ea321a45ca7908b926e0a146a7095478952e4a7a8c5c9096229e0b279cb0424eb98288f2b4c584cbc8b8714b841d0531435090e298be50e20a931471722e829369f20a22f0da8a5d7220c4c62ea353b5418c9fa692f27d7a4f49713687828a514ebd1456a89fa0a9a31c7c5692f2384ba44cc1365ad1b219f9214b62e8741897a3e8ba1c9f518546668fa1c136b9286669f3180a12e53f273569b0d24f1514214c474a9721c48d26d6226cc55ec852707)
(k 8 12 0x8727df26ac7c131869ab15495da15a5089f5c81c526b98cbb42a64a25e32464ad2121c6321c64ab34390946438a9ab914b8cacd3ed597c1c868b15c8b96a8d51199799221b5158a4d1e21b07126464e68f10d464e24ab4446447c1dda4550707938c65aab94f8d103e906937697aad093298ab41b042ad0612f68bb4c92c5268f08f49c1d5e23c41d1a40d3eed0315474127e4abd0e61cd1e27e8751be447906898b911b190899889fc65028751b554f17)))
(br 87
(k 8 12 0x74973172463a62eab0e95891f08d9cc84909630d0613f899a851a4dc158222ee962bfc3fc4688d62c5d82f90f745d4625f2117319568a90935cc660e13e58d0c5898491905273217fa6c9090d56a3582ed09b928b0b14122c58bc95466088bae421ca326b2f8092f90bfd5a2a5151215cc1462c5c84849b1642ff83814649c858a2832554c5c47e0284a5223441d26519074b08d49a5e42ff74af48392541c494e254882a4d298ccbd66414f52329ca8c82a32c125e23ca38bc948a9154660a274a38b91513641946424e33d7fc1d42273233dd2f3fca589d9289ba367317146485157fc1d8ac9)
(k 8 13 0x494e93550f10d769ab0717a769aa3b4d5839192f482a368c97a1c4a911b3892b1964bb5ef2f1d246d4e479da29daa1724bc642e50d5887f6a91e2e65f0512511e6a9731997bb60e119649012e57b2f236929259a9522e48d91ec98cbb5ee9311b7c83fa32a76a82267f6087f51d5f8dbb5eeab092c1c92cd61214541326323052f17a465931b2364fd2f9093b93893126c98cc1e0a08f6a81fd359eb565e8dc3df24651f24a1ef5351e370f0869aa4c57292a6e8f071923796290a1e17268c3e6a13a5cb446aa0ac98ccbdda9f)))))))
(br 131
(br 105
(br 103
(br 89
(br 132
(k 7 12 0xa53241d24b4c8ad52b5492886a84b181819532195224dac49596ea116248942a574c74588bd449ea2445ecc4fa23a650fac750be41f696818bd988d55691d1475162635656ad74c44a28b13566223aa5264bd21a2b50d74ac4459364cb5692356261326b21c42a8c50ac64a5bc22ede6aba66e3560323)
(br 146
(k 7 11 0x34a36f92221934953453d653d7cc9c565236aa221cd2b099254e70b09092b6b56617277cabc9197a649aa276224bc2f637477cc4c4790b6488f142c70ea2ea75f2f51165da5626464a443567aa1358a8d3c4e9362649d244bb5f8990b099245fb4b1231b5187ea6d631d)
(k 8 15 0x39d2d2f4ac255f2808e61cd77212427c89bba62225b0b446032712d85890a5f3d7c897a4f4528aa5cb6231325a7cbd449d11a5898be448c763626488a3a912bc82a96563544f64f050fa95917112425353d93a36f9b5a9c44d7615ed5a592746c3ec4e0a24e90c4c98c6df214a3a53237977130c7354d6354de244a1264529327312f45a745b8ba748a12627d42932c713a5293250b54974b13d4c6a71b8e85dd445e9921c63a6acc4142b8ba4f58e91d3d642990fd5294b4dc489c63a7aa2e463a4f54747d21a296432f22a16e50916e98ecdc7a8f54c951284fb3985d3c2849d23cea51c47d2cf64c423e0a7c9ab0137882c6c829f288a3c4f68e88b550e09d9ca4f0b4ac264e64e880a65ab4b57931224a1528529331d12d4751e4c452cf7214ebe5eab5)))
(br 86
(br 136
(k 7 11 0x4852f25e9b8b759ca92ee66e911e41a2e539254dcc4929324996e5286b132e95792b53c9ca69aa3a458d545894d544b7749ac9b9b8278e939d2c3caec97c0e8b0918e31c8fa5a4a42503aa84e98ea323c4cab6a72ec4b52148c4eccdd29ba2c4c137335893326e24e9985d56425562625ab545c8496b31137848990ee695ad5696ff)
(br 106
(k 7 12 0xf31ce9626577210e65d9154943ec8d373111e5392224c731ec6b57c9c53885a470157890906a55d9371309b9289b9089b95835c9d2513721a68af07f5d8e69b918af296a72ee2e2eca88a52dcaf29c8f24e9a11ae9ac9ae5f0907d2c62a0fb159884c536b1849311325aa2f3d808830f6264d6af2968da4c4a9262ce6b4caec0e355234798491f27b6709ea14ca6e42ff)
(k 8 11 0xaf1373597691a5f0908f85bd40f34b4f6020695da0c9b08d5b9ac4da8642ff2628a92f244a18491b08384a2e4cbfcc79088f46c8daec7991548616c7aca945d94e26e46cc7a6c25222126b2ec44e2e84a8c8318e45ce6a7529fe132928378e63b2de770e62788d3bd6613230ee434deff4dac45793624ca326e36465091e7314051e22e85c042966253612f3639152a64ceca7ecc458c248991742547011061768307f5d95e6b4c86b5192625a990d68d4dc85febd)))
(k 8 14 0xb722211f138293d6aad41331311aa364976204a5096c4e669293d43612c91027fa641f3253d8a385880a647cc240faf94758f2535adc25a6d528a58e92d0db4d1271d7cad44761a18c8ea2dfebb5094d11546a5ec9256508a5264c90d6a15b92b14a8b5ac746494222c4ecad6e2428b11f2b5abe54ef51363544e50305475114e80d72f45daa8150845c751123aa9264959338588e9318ad3c7345a941334b528a5a9516a7091a2e6b42d4a217276a831d0918f1735d2c1075984cac8bc2e3aa15b92d4749515e4151d3e936a91028d91d255aaa514a22c4c94b098ea857613982a165d9324b62eaf063d65175791752a1a45c45a963a21c20c8d8eabe12a123a93893c151127b1712246c769622e2848d97c241cd4b1d459051231d8da9c4c50d07186c264627296c4e0a2750d8888b29d098ea6d62e9)))
(br 91
(br 92
(br 130
(br 117
(k 7 10 0x9fc9c6a9632b24209129ac65a15f9cac65697c5c1ed2229d264590147ccc4593a13459e9a9e9742ea751e27a5d24e9d7492b4bc2ea9c4593a27a9d3c93d429bd665849092f39db42cce73d1612ea7274cb4fb41)
(br 69
(k 6 9 0x12343d2f4e497a564b11e87a5e7326648ebe29c9eac36321c7397d147981cd6647cbe160ff2d9189093c8f1be674f07f9188f43666ff)
(k 8 15 0x27247c8324cba214a5274e64e44192e499748f926733ed04a2a4ea712e3991e25c933ea1ad11a2a087352c9115e930f22c71f3ea5e8a4b14a1cd3a0fa8f97d4611d1ce9d2f9f526354e728290c74535225053b1f272a2921acc354e1a31d39d1e0c6a759c6ca4a4220327a293f0a2772ce722948514b2d14a4d23a9697426a7474a4e144619c92710629cfc772ce9e474ba12231cc31d1012ecb4e67da083b8be9314c2a4a53791e57a0e6602f9f526418e745073282a294e5e0760fa97274a6e99cd3e2e1529110aa302fabcfa86a4c1cd1ea568c2c8f85d276162ce3651c97a4c39c7d1b11f475272c8c72cce70b3e83ed14519225053a23cc35b1522a5224e94e665254107da487da0bfc7e8a925c733ed15a27b)))
(br 106
(k 8 12 0x22c8594145dd697109505174b898da54142c9891e59bae5e5d1092e2acc3447d06972128085e9ee828f568831f43e9668b528474eb252827d10b419d717509e45087f1cd4e459039787b22dfe25b213f50185a1c8b91612f1f848506127b099cb6624b61a8b7f859cb4a142450cc5fa22e97167154245462f0d75ac4848a6c25d615b212be4269b15435161ec1de9a8b91884cac52cda57cc63aa2e3a22c8a8a122e1b338590b122eb14e3794f3fa2e2ee9)
(br 94
(k 6 12 0x1615043d9d731027abd2613d3a2cc419020c4613e9752f2107fa2e85a0d2e22d1e20d4a14d3a3ad0b599e4459fe3f50185a1c3fd168d91f2cc8ea3290a02406827d8592125f091cf2510b29c5dd6a3)
(k 8 13 0x9d0e9a09a26315246d0b519214ec5c909d220c7d3448b51bcc74847e96ada3645bfcc61594e54174c2e2e3a4505d251c2c8b79a04274a19088f2cd2124a216838ba84f245d41122a0aa40ff1785a85d222d1b1161d26f1f6829282fba62f0b519d490917969ce455e622e45cb43da84f30a145cd1968a190c2e9a146749d41a27b22dff5f25b4d116f3116484e985c5e3a4844394f8ba3ae90a33a4ea43bd485896a430b3acfe1eca38dbfc4b4eae7a0a942945d96a3a2cca19c8b3167151598bc35d645d0d0ada6c54a081d54232ce452a7f418bc75d22831b42c86a12eb738870a68d9d709126d108798857e92794b61a8b1d645c5dfe5049ea849ea9b0921645c9442d065052e45885a0c8b56c5457a3e0839ca82e9494d1858ff45c75e6b1))))
(br 104
(br 127
(k 8 12 0x2648d0997ea2b411325a8993e885aa61a45d1b11046c455a475327908fa68534c88ad042ed0b3ec450e22287152568a952d34474e29935cbc24ca0a355a2828d508872b697035a5c8b3e8ec1ae9685a0d4a1cc8b0a0aecfa531335da168328aaa8b6a0e8215e528d2ad24634a369a56e3a6b4cc84268d63f51d2f84d1c42ed2e3cd174997d5a44426622ad131a0bf4549270d14b56d264cc74ee424aaa631122a3ce428bab4fd043a2f11a5c3415b9cc3531a5c748aa228ec2d06b10d6a08bb21a6b11a1066b5283e9ad33219f90d5242ec6b0d68fd2696132531526b1415497eb67d9784c9545491b45149505524c9f49111e1f4d641a966705)
(k 8 14 0xa58aa1ae9043cb54a22a17439a36720a28d1746d96d349b92f47d0532f5212e714508d1fcbec74654a18ea2ac4359634d84896d34968c790847cb533417abcc1acc71ce96958831cc39906478a756cd685d352d938968b52b4a5a6ba435856d3499a58405327d2b577455787d28a23e9a8d11a6394d11b37514e6ad84c445096a152f52451a528a92c4a5318a509baa491295d30b25ee73a8868839bba62e3d44ad5e11f4108f9388fa5cde16e94c85386b3991ea50fe1cd162729fba617370e94c87a8fa6b508a123c9fa9ea593fad9ad4ac779c74434399f4a49ae962657621a83132435ce7d95841a94910fa14180c2d2252cb448c364e46c19476972565151ba49cc32a360a72ed661aa9149a5a16071a4d150d95abc5394b4ad1e52d5b23f2b39885a3d8e8da963b05))
(br 86
(br 88
(k 7 11 0x10b3cc4c94f11041a2e227985f20e2e1ccd5538a793a9473a2e22c6b79881a4e41a45aa4bc74c4474c5cf339c240d7092468b798bb2e2a994ba09ac294d641a2e2e0e26b0d248a0d32ff26e2641c4ff179f89926f17978a0a644dea7177f897a2d66127172f88b1cc798738b9fd4eeb)
(br 116
(k 7 11 0x22ea528a8aa647aa120c2f563896bd43ad2b39a8a63c253242d4523d4af30730e7275154a20299132b516a1ad33455793731ca294b4ae6e738494d13253a9a9d15b424b5348a74cd149994f0d75c44246668488aa22a50f249d23090a788baebe22c84c8c8aa430ba681228ba6c243f8be53bae2ed5)
(br 144
(k 8 11 0x42c45d5ed50e631d4a11a859774557bcc4dc63a3682f50514d659a64bd8581ce83377989d14f0d888aaaf55f42ca697b2f14e35c5daaeb1263d87624c8b29a0ee8299ad88d25c234bda58bdad8ba932f8d5101848a5b562e9717a425aa930f33e880d36128ba34468d580828b548d38a2c11b41a49112ab4d38a0299359331ec6b14135d6cbb0d224daa4694a4c8691ecd53c91122ed50ae6a91a34af4a6a829935d2c4cd7a10d1f4cc2d06ff)
(k 8 11 0x4247da0bfc22e4b533417fa945062e798a9c05febd1d622f3150421c05fed5080d05fe083a0bfd4a1ce79c24eb3fd7a06380bfdaa42c3ce6288a948b8a6a3de623e2247dab0915f88823e4b119fbac534d58494d9885f22a98a0e8226f550d61a5073188bfe96790f5356a24944c9fef5466822947faf42cdd6d5988a52226ac245e8beff0be17ae73551159bacf228284bfc849d6d5098b55d7171373fe8288a643fceb98824c8d1c5aaeb88af4d72f))))
(br 89
(k 8 14 0x5bd1f1f246e0aa7082c04e947c2c2ea0a1769e2174f459323245e9327928cb19291b53c743e47c9fa6aa6e52d07410f93ca9e6221d371aa85a0c991f20d6856aa9d4242c42e9e8b2169929dd2a50fa12b6aba5620ea488fa43b24f9508fd214749b47d4c86ac640d6997ca846aba54a355015ec245083a90f415284ed05014c89948c4cc2d920873eaa414e9298cfaa111b23cfa9910e4ca94539014ca75f2f52122864a534bd2643e8a58489d2864a53b563a2849fa1e7d21e2449929e7f1d07da08bd848992f64b2f7384ec042768f2510d4388f4ca9e22404475d246c9d80d0421a8ccfe9643656a7828475d2714044e91e4bce6475193a66e17a4ecfe03411424e91e264bd97c9616eb)
(br 83
(k 7 12 0x95c15092221ce7d11e8d11a73a760aeb0d51ce120733c8814ed2d4a3cca5a2e889e70914b52c75164451d22279a9452b5576047d4e4e998b54367f1124e99c1493845c766ef31373f89d434d59fc5dd6e91414c8a6a34648e94851b410a128c45ba452c866f1d7988b2ec1ce5e0e6993ce432b0a192a6257d3f5189d0e69913a8790c6df2f5)
(br 80
(k 8 13 0x38c74a526431932f90a0cbcea1257cc24b5a695b0a09f63a50643371f325798f94748ea82ff0af9191d798409fc8f102af7c87120d017fcf44b94f504fe4856138a4b2f4c9ac494f63584cb25417f9e62029924b5925a92d061627296a42929ac0e321424d62764b4b101a7a122764b1b25a92c2df28713f7986397c63a093f0faf93264a0faf9848f95a83b87127c2c8ebad32a31094689bc25623ac46c2418e834dd1af5a09170d6c70f52947d3588f2727f75cde3a1ea7ea6475ac4a69faa5137799450fa75cdd3221a830fe52d592f8835794b39cde2f1d8583ea4643617270834ad0b8bc744be665a81fcd7378bbadaae9)
(k 7 11 0x23ad5415115041d6228291d3adaa7d1d68b07d82875ccc445d68ed051a244af3adaaa9038a02eb82854bacaf6a838952eb2be22b523284a3a204918288d475e62329123a2060b418588b26f092d622a52562ee4e8e92f475d65049b922a0c75e6474eb1d7010d645cde2249d1145424e831e737a0c761699)))))))
(br 115
(br 92
(br 94
(k 7 11 0x7b0f6a9274858f68f08fd04f621c47d23a09eece21675d0485c5cbe970872154a3ad3a05d8592175d05094bacca5a6652e1292a36494908ee47490d162ea7a4a4754fa09f61647d2120b1710b09495d6a329691858c7e721634710f23272504c26f92859647312424863e91d06129b)
(br 106
(k 8 11 0xbb23a84a94b12267b1097f8931ce821272512658c24a7af98c4865a24296bfd2f868a124c89a6e3a751220e70b4a8eb0e6a51d6b1538a2c7ca2c2c56a7a47e5a4f61aeb4b89712a434a72bd2e810834b8fea55dc5c465255689b282eb2ec47d762bc9775c867a2d49713125e425d0a14b936798ebcc8c893928ff5041f45da0c648bc067a9692f143177e95945d0b3fe1a87266a28538fa912c69212699cf60221a9326c53ca73ea5e4226695abca721cb321f3d11e25c9b8f87559cb447a3e59c768305)
(k 8 13 0x1ec4d9023a9e4958a23aa2e4fd2f4ade65d2168da8c45d214e89d23a9592b3ace213cf6af1393aa8c1c485959d6a73e83ae671946d1d1d68ecad1e4e4910ba38c841d68ad186c144e95a10e8bc25199ea5a0fa59cb53145dfa2568f28c4d966479467545c262853c946345312ebce3a11f39256206f24792db389d42e3e1d68f59d0447c9d23f2db0a7321073a090a1763a112b325e5ad182a941c5a2928f35067a9692f0ba42d049ea3ead8489292398d65fa48c346468582ebae2f59868850d23a8e32d02ce7271214de9d3f422e859cc360ab1)))
(br 98
(k 8 12 0x1e6af0bb999216896aff12513b174855e46d217fbe45484e91e5d1ad5e0f3255a88f1e6759754f1d0b516a877f8af117a2a9e263cc7fa1c5a843937135388bc452157d15f2136b522e2eabc31890d15512162e79a9e3a8d0a73f89687d56d2d1e4d88d2741ed667d11a9b7c8a5c049b93a53c85d64545dc8501177110fd4f576f97f91324289ad4bb1d64e6260f3250de47c4e8a23e6eb312244c39c85d64dc1fd0f39c8536a78ea6479857c5c539214da663a2bc8f26c3d9369d46e26474b513a505154951d47abc42c92d051d47acdd6264475329b10e47532b508a9ae6621e82af0fa5a8954caedfec90ad27626275d67f84cbfd7607b1228b42d1f133ad66246a09fe6b0eba0a467fa1d360f635936813fc38933494f69d0ff2825d3ea3d5ebd)
(br 89
(k 8 14 0xe648e1b0921a4e90eeb0eb2795e0d18e9d64752b48c80c2d5f45398eb474475d65d15a8e897bada3114788e923130d652d0b3dabc4be221ce428e87392bad3a9907ea844b51d4cb468a2228c8998eb453a2245190e82b451ea50eb438eb278872655e44c89a6d2b42c25e8edbcae8fa16eb4791d25f0986b2442d0e578a3c4d4b28e8b4ac2b8a3a39058fa6c8ea270b4785bd59579d72513645c642826975c053abd2024ae0a2f4a5988a1264af0959c60a9b8e82863290d3d2529c5160244606b58984a9d4a088b2ee5e872462ee5e9908b978909629b91af61224a9924a436228716a848a12564a47532c915a14137a649d92af5d6d5)
(k 8 11 0x10522282a3445d0515e9fa1e96d5039abd32212996aaec1e67fa1a8d0d64da66223ac3586ba5abc89a6daa2950d13647d2f8495ed5084b54c62128a92380d05114cbfd762469b2bc3ad46425414dc6c988af4268242e028f12f4ba26425d644c84ac53650489c055ed522a22a8b9892d2473d8093111f58a63454f612ff5eab44388ea3d4a21c8e9bc52a3dd610589a1c43422e5f46d16222363aeb11d4151ea553886ac424e2e23c9d4350f111271d0e624cfa8692d4752b47c155ed1))))
(br 127
(br 104
(k 7 11 0x82a3abb20a07d43a0a7b578af24c8b1115055a6b63a94829064c5fa10a93868eb21a8b13f568fd4350e4c482c3572bb4b8a12543590e45d05499c4990416433f4cd063b8fd475427b578a891f3a9ec3dabc1330b91895284799ae5e45505436668b172254d610d4c4d34b41a4d8eb1)
(br 92
(br 106
(k 8 12 0x1332d4988fb4125a998a0cfe62831422668b4249ea5ab510a36d06624ce1a9b23a8a90e4b5338292d4c62616a4be12a0d9c4351d5acfc3da2d768f20290949137214b4eaa887b508bb8b813cf6a12429326d6a10e4ad3448cca28d26121f42e90e8f0faa122a90bac37a6c4792a24c873eaee82af09b3ac7da089b4bc18e3f410eb26ea7518485714298a3e6314b29aee2e52c2bac531262a08579bc8445e9685cb44551e4850986cbc85c8d1697)
(k 8 13 0xc70f596a2a84a3c4e62a45dfa11f3d84a845092346dfb311165aa5a25a978f87b50c849091722e6217717508909f445cc449916a126d8e44c98a8d1f1d10e07bb09f51f90c142429347d234d8875da1624c29a6250a1c51a0a8f8d88dcf451c7446d0b5190f152722e95b2108f47e3705216f53fd0451890cce1641449c8484a5dd644c87484a9c15094d880a4297272c713352d4625cf25950f310f282a268ea3d16bd17a6390d4381c4bb216929cc360a0ea43a0a6fa0850506243414152eeb266284af21e961e69729aee2e043a5f4986a7a434bd98d94434a19ec74214799767a56d061250443cb44e9fa2565b0525a7e917126f38ea844552db2915a08712143693a42b1e3b312469687545e3a5253982c3516b1))
(br 98
(k 8 12 0x4751107d26536504a09bc899f4994783ed0517089c76a2994b827a1c47aa41d5468992125a4b6271143a6d6a09997aa44cc4c348fa84a54970954d898a232f2629ebe41f4be4ad0552875d9334252111597a43410d643cdc8aa5a21229a1c6b9791d4b5155187b3e67a712428896a1ae2f1357b243ac17d5a6b4b8eb222909f25153d5862e849ad5e26449a5c7ca1c49a2e84abd764452144c31cdc98a5b01098be4e2594f980c6ca79330b08d90a12eb51901484809f29920210e8d88a420c92350f31485f33328a9ec2536bd)
(k 8 13 0x474508a18eaec2644cd042568225532226994ba857644c505314850e9b5aa941ac7b504995789993313255761133aabc5dd0496a3aa0a645453138ad536c90955d98e486224c4a14442667e48d168bd0420d4288883a0abc42d4644d1648509117110a32f92b41358994db1d4a07b09e9b90abc3e87da08638488d8b86b4c91717c26e4297a2d2e21280d3484bcc80a651ebb0f624250d2c7b42d2e254ada1699c851322a79cbd1603995e42994db1daa22d170d63d917518992428abcc44e631745b1d6206b4b8611c5372111e0a33d3ec042bca324c3f8fa46a6e4228c9b112499ac4c8fa84a3e024912144435c05328b94514ba6cc53d84d9c9084db1e663ae2e5f2aa404fa242899e42fcbe624b47d13390a2355226a5a673163842e270129689a5f1147a2d7aad))))
(br 121
(br 99
(k 8 13 0x88ab495a9c53c745e84192a539cc4acfed1589451163dd044ba4e5ad5b4ace6b124e565413eaf43d9162469749d2256ca0cace6d556c24f511d212952224c69a4e45d8ea9da222c458f685a3c49d1e9fa9e45d4f344adc265e6b0a5cc5334ac39cbd1653d2f35a9d5aa50f685946538a717c8ac3d162752622b5926250d341ed0b3ec144b91649898a7297a2d4e28d0547c754a13158a4c85a8c2fa9e8b1161e5053d897d06168f5eae41fc52a9cde31447ba526162a131449ba496296979ce16484a309124cfa4151e58ae451b1426509ad8a6ab35b99ba4f6af)
(br 92
(br 94
(k 6 8 0x6f4d93342d16a324e24dd64d84d9bc8592175c5cbe4bc8f45a5c12e7d9094123ca7a827d828c51f48f0933e90339103155188bc7d62af)
(br 106
(k 8 11 0x126ad1199e91574a0a414e98ea6c4754222a90cbd161029b37898a7aa2c849ea8298c541e542175621cc5f52c762e1d65d9172f10252a3e1297145505022832f4ad2623c4ce12e9a6890ba47487d90a4d5a24424c87308de951192ea0424dd624d7648d413d9f67a204931224991e5d0a11774140926e9141245d250ac63aaf1d227a8ecacba1f423e3a22cfb051194867a5d22a5c5418ea42e94081f4bb21142e9528a10e6eb23e9b0a197a9e8b589174bc9b0da3ea2d0ea7)
(k 7 12 0x11546468c1451c748ca1620c74a848597e3a11f2f47612415a297105258a11e55941516535055d850a62790a148531bdba45d8ea9c4c5a21165dcc4e922e84a844762e4c5a25f9791d23ad18f895cbc759170f0a7a56759b69a12f52a2e3aa109792fa69b62a0da8b8eba44d921505d71f539094942ecf445d3d50850d3474d65418aa122864a6d24a9d14e8b881509595049d74c755eb1)))
(k 8 13 0x3a4ad3445688e9454aa70957495a11f49dd2b153ad47ca223a52f8eb145e8c5578a51eab53154e810f94752f3a4a0a4a8884acfe4b2723998e3ac51d2b108d849364ad257ab254f370e923a2831d75b14c95388292788ba451992c557a74498e93d94141511475360e64451d359d6a76291149c93a4b090a7494344a192a4e82f51a31d5d91d14d88ba488a3ad15291f0955d92f5ac95370578875dc9ceb3d44685d49e7b09b0875a8c9b9bb159226f311230910951c44578af0df1d0852464a9bc2546c55ea3c5382784fa289393c855e1414c4458bf217588b84a5c25c9926e42af5e92108fc854ea504cd1642af1314bcfe47892aab2157c257604be968b84a9c516329092f4ae1229e4eaf2124251e121475329b242ad2424861295578992048ca6220642a553aedd2d5)))
(br 133
(br 87
(k 8 12 0x869422744993a50c3447672c76888b9a30d21a50850a0a9d9cbf4504de435151271d8bba572b1132494b51bd05265664dc8f434499471762b244c95121aa15a8b545c496029956843c944e927478a143ad474915475423a495908b5d160212a6f21e4a995984cd25419669524423c919289123e667b24296a4a479334b52524b59418b549566871013a85acfd0e13fa79f440ad60a935cb543560227293a741953248a1e4a17c63c94485aa935686111e23cc73d88f202c7499f58a0f649984174f627eeb499f572bd)
(k 8 13 0x568812b572494b9264549115a9328729566d5132628a516b05097c95d6505ea9959b2421c919291380880c4d8a44d5a14649c0572bd0bd3e9052f572354bd1ea455212f497b55728b43859b24438b3829392730558ae4de0e911d74c1572b11d67ab242428fbad8a56897a3eeb22d72bda0844ceb5eab48992f759eab31d6898eb28b135eb15322b43ad7ac51fa8690520b0d06da6c542f9271d749133ac5f10a8725e4bcbe935e90148490a3b514b421cfa8f87d37d15aab98ba5c132c92f45ea46265288bce449cf649af572325eac7))
(br 139
(k 8 14 0x11d455d6c52267595abd1aabb1265d8e94582fa4dd60b12fa4c17d268b07f4bd26eb5e8528a525c7c8b21a9890ebb11f4091f5285337badaab91223456211689b555a5289307f53dd28b11649af572c70f90e945ae4eb5887d22691294529d644c9fbad0eb514a43aec22ca11cc9597d134094a2452b27a5894d4f54aeb3785f494a114a8b2ed0eb96a84ec4ca7a1a9121d92a7037ab5aa325f2102528ded57484a9d24b17a648e92b5aa6b053a05aa6498c8292a58864b14d12b4d674a4e562c4bd434b90fa56886a0440a5486a1d72d55d89d09d74ae428c9362841a4d72bd10e4093ac90a14195a254174a8c3502635cb55d6af)
(br 145
(k 7 12 0x2f4d52e46497a1371f5cc24d11727c97a2b429a562cd160f24d2f5054dae5aa6f0f9166d5458849a2b1294ad2e4978fe8facc47c4cab5aa649055ea6cf6c7172688c50c55ea6df21ac405663f5729b6a85998af920256892a7492a02c762972bd10d629eac91014c95a20a9125d72d53dabc689722ccc57c82029d7cb14b95e89b13284842525869ecbb57b144950986acd9287)
(k 8 13 0x314314a18da9c5ea060eab974b542c4e929dab110b512a53ac5d21f49994e4cd2b6aba44cc8ecadaa8f5cc145d94e3d49b2bc8da1c4d884a3d5ebd62be42ecc72cc63a9dd214ac7689413448712b74a1a93116a75c8ad10947b143ad73055e8a70266a6eb479534ad4e2bc2bc992f6a68f3d8a788b145d9d623cc73dacd9231c1ed5e53b242ee4e8988f2755e63889aec7a87d848af92d2d0eb30ea23c3aabcf63d5092bd4b15e44d3a7b2ed0e226871098898e112389ed3aaf5eb15f23ac358b547845c4d4ebb0fd538a75dae44255e0a75cd2d1345852bf5031314444bbdc4d76454b55045ec240e299254a157c95d6b32124ad5e116a75a85aa3d762f447aec15e6b5ebad5a07d74a9c47aec5788296abb4794f2b15e5342e9c51eeb5ca4dab2f)))))))))
(br 103
(br 89
(br 90
(br 133
(k 7 13 0x414f94451e6a9272ec64a22f73ec4c0e748d3b39909ee4744068a731426884949e39d1642556229d08750932d5a590d132d52a268a4288a74809ce4eaf222355422751b23da223cd580a9449437cb5f22971d52992f5)
(k 8 13 0x23c82a1a2972390939101a5d162252e3aaf17621ef9325ea4e55e404f52846abcd4a15f39226434d591aeea27f113828617686894339143258e82855f4b46c89a02bb40daa3547b14a398d557a1e81cec89a76bb20b1b2386a91e41511236ed176d543c4c2074748daa648bb2367376c2491822e96d579abce3191928890152882c343d90e3e50533c6c4a9014c9cc82849cc5017c94a8f242988a521caf50891cf602d52a8672ec730ce398a5c45235da1c3ce76223133d91195abce2254a53547b2226494b2b23a9190182c6c3e4d549a2252895648a58290d35646bb3fc9c3b488a0a46dda8f0ed50a6288b548d85db251e7d89931444889f48888f8eb4488c054aa9))
(br 100
(k 8 12 0x1e69b49c76932f71224d94b84a8c9294649532af13626525859cc958f50b1254e7258590b518993b5ee1da52cfb13216f5425768f119489421eef99891d4c8f94754e17a93a26f926258c764a48c98942f98483ec650909ec253b8ca448ca3a46612a11424a90a07b4aa8c50a153628c4291538d0ca59eeb70e691c65233176c6c0952eca398bb536264a77a8712429925649616a157826ceab115e5d946a184c341c52a414f9475420bb2d475222550d4c87aa3a86c9d193f54e132af1324aa6c93a5a8ea442e95142e2642d2a7d9284dcdc868b17ecee120f691a544ee321c47d2149598a45dac7)
(br 115
(k 8 12 0x4dc8c8c93654cec3463b0b0fd1367ea764648ced2a492a1276a6e261a292c4c929a31d85d2c84a269d90926e1a4ec732128b6ac3c98850a463a0714e94a5e88b6acee324651d7e88e9ec8c8a38ea2d530314a1da9b4261a0ed988f29b07d25483a79daa50fd978588f29b9dc25aabb076a6ca942e961faa5136991330b39885c1484bb61a1c452e267b212768de9b20a4d87b345532b132929a30b4e84d8c213725424e2ad0e29d202388c29508ed44e2908919460299222a9152a590b8aa85aaaf)
(br 80
(br 106
(k 7 11 0x10f40c85b1c7f0fe2a47f76a1c26313768ed4589963a6c8192d53ca7639153f891a333d4b43a69f1d4588d9fc8b76a9418616a391d1277ca3b1324ef325a9b84950f37939374b6970b378f31323ec2d4a4964648c0f719a5c4ddaaf)
(k 8 16 0x38c4c244af1265ba469b7b8632ed462071943e272526e819d3091069ba4a1ee2646cc774b44405363d6162dca3246bb2165bb1c63abc89a4a86a6e4958e9b8ea644345bc6e468593742c9b93b1d0bb8487f2ee4b234dac449c4e98f133e8af18e4ec4d4e474af18e96c4da30516e24b2d24e968929329b8e95b373292726cb74b44996e49499969f45b93249d0b37ab58e24ea71253a89b3789b5bcdc49e130f4ebe484a0a859094050b13774c74ae34499127116b179a174d07f26e4685ab42666e214998994f1d63a9426dee578a321c91a6caf86854c4c38a1224c7b89a4487294929133de6e0e33191925262712624c5257cc4cca9b2121ed5389c66360519ef4b43cf71322681a443dabc519317b90f07b7b9474b89a6d3aed))
(k 8 15 0x48d0b15e528af08b4ec264685b54a597613a638a56ad2e76ed0af44d312263990b57b4452dda914e94b3dd031dabb206399d29114674b454b1d1034e90e0ed344d2434d53eab468a755e1da1ed3a5ed2c9294f270bda2c0d221ee59697371a3453554b11073918d531c2bde62dc639aafd91a2e9618e6ac44f9226ed958712dd190735b8528c72750d58d564e7e8a58cc242329d35626ed09d31e26475d21cc8729562d19d8b12364d89b3f50a26d3b1fa8e9317cc6ce62471b354919ce964ed2b93c24848fdaca222b246cc7a4a643da763ad13cc3c5497a8892216215e711d2b137891a44a541c75160afa5c752711d0f727a5c4c5787cabe4f2b1222dd4a294df1b5385da1e8dc4dda15ea92449b9624aca4c6e3a14d8ea5b378590b24e8f41a95a305)))))
(br 93
(br 104
(k 7 12 0xad0ad1f42647158a1af51da86a1c4a8ed4391d1daad23a43ac506ff91a341da815791d7a8ed8c8ff05f18e834c9da7d0b1868837fabe46a1096a3d0d7a9fe434418499a55aff88838a267d3d424c8f20e96ff8ead424c8d14281142c721e2616295102a1578f31272a68b2b1522352a508b141ccdff05)
(br 86
(k 8 13 0x4050d484406627d10d0c331485360c3312627ac844c4f558c3507331ea3fe0317056642d5aa9314069a4c46a9c4439594dac68b0921a0571dd367121a8798bb48ba12202899f51722e97a47096a92744c29691a6ce289cc5da0c2858a58bb54899d31104db1cd538a22ed41c647f863bd4ff588ff7c8c752a323fc42536c70d60fec74d9069925e4c90d46bb44248352884c34ff4dac646a103887143bb4f9849ea1072105bcae97113b490885c7d061cc29b31548935b97c9c8699688d98a0e96f97f8a5a1c09f4b3990f0914b47906ff6aad448dda4c54a1dc872469b84857a12ed868ed20218662a5202af25e8c92f21d1a4dc25aae7)
(k 8 12 0x21a0e30d84ac492858bfc1f5ff4b21b239992384b2405741c75fe3e51d4343a9261f56e52b1c859f280a26534afa4e22e169941bfe5a07d968a5c4e3ac726620e2eff1070d648990634aac498a428d23a2551a26c5f58994418b14a95c8594d469315894f8ebfe46a114a0c735536bd212a51368890b6094a44cff514a558c150606d4dc8c7aa122bcff3d65ab114d91a942dc93638f3a4a268c80be9b63a644c94a8b918529363fcc741c8e131d15e5290b3ec1542e9)))
(br 77
(br 121
(k 7 13 0x11948d0520a46506304bd11ab135646e91921398cced06738ff919099b91941482a32831eb3713a2b86097aff2b4f5468a958c8e66a311d266d58c9928291514f39192356323fe0b334188d354f5919ceaf2463b63223b1974bdc163254267a1d311998484b139ab66f0f)
(k 8 14 0x2463b542495093b5cead23a2c484a3a8d91854cb437ce448d163794f1d82ba49b87fcb562829ce1d2bd2468a952b18787691aad23a76a84bd1ea74942b17b89929c53923415d3391cf152a4828ed265423b51ac113b27aa62132346899ba60a0ca8dab5cebd24a848ff99b25464852b1da4e9fe39daaad1f28e899bfd92f51118ca1e1aa7fcce0ae9578f947420a8126482a355e20b3320a91a357ae908ea62f98793982992a72222128d26646ad63c4c8aa4a28c2658f13968485ff331626ac9646222f78c9ce21b33050c767235441af66719057c4e670574844d3748e4a455234b666a107ea5aa331e4a13cc7182af99b25eb0b))
(br 81
(br 133
(k 7 11 0x4f96d2d1511da991663ce42f63222d1722733828b14144e5378bc7542e9050b1e66162a139e4a564a58b9133fd115aab424a8aa5a83588b5889195284b62e495154e6a6812745092d82b1e262c458c8c96a72b57a88ccec17e922968d63cb48d80de7d52d262a23ca4ab283a5cdc739425a8f511ea546ce63ad1)
(br 141
(k 7 11 0xff3e446a6e235ff05054c75420a9458b199a2e8f18258a842463a7fa9e0ae90424ed9d9ae463b542424131a5bfd0946952f95a8f9262ed17a58c2435a95cead20a848285825b9f46082869298a456e8d07d81ad63a39c8e916182532326b9d96e8d212828b6a24a4a727d8ead54ad1)
(k 8 14 0x1239ca04999ec475059cb1c27632739ee23246ce51563cec7e98e21264d4c568c950c5c2bd4215f175392d68a04476a617a64a44f58ba3c22ee9829921172a92227a34a950bfc8e896a3aa18ba4a3f51d20a8ea354e47511415a2c7358b554c569a2318b527a745abfcf74b0f59c8e7a298e5153725e4266ec73588ec64549054745ac4633451925a952ff232c70d14f868c851d2dc8ec658e6ba585b95215a68d1633670b55688cb04b568a7c4754248d1d4551a2f446a2276ab48e94a39a72d18cb1e762844ce0a0a541cee322848391ba48c96e2428ea32a53d6722dd0a54b4516f301ce8a4eab435a322c5ce534a693b1113b1d5ab44234b75a992f5a591745473c9519232738a729a889438eb456a50d14232b5689112c55a23ae723b1953a742c476ab48ca9e127ac367703)))
(br 121
(br 69
(k 7 11 0x5a91b0f103589234de864b48ecde16a112a21ea73c87fac44761ea7468b723a16e46cee1e1cc52cee32a72766a9338291d1ab3b8cabd064651d23ac122a2963ab150ba47f94e14246a94f53fd62444a6c24f514581c74ff5a8349628e91b452121a4b12341ce971d87cdc91a0aff5b80d71d5086b46a9452adc4194227242a947346ac58ed1)
(k 8 13 0xd5142c710537853abc6899250b1e9623b032bdcf2b0398b56ad2dee2334b39e06294a70dea5a858e6b0b781858b442f4d58cba43c91d748af58a858e2dc1a2b5a29ab033dc5895a4154e2b4a15bb1c639fe22ad55690574abe560c114eb54f9cc14ab56889f3555af708cad68a6ac0c4654e2447d508a5cb4246771956b1cd60734fc9c20a8ca95a2f71d23555aaf85a0c5e8ff206d121e81bd56a28456af4689eab54f8297035a9cd4e2c4235eaa70f587ab58e3242750618f0f46ba452dfea11da6a9062963a67646b1e1e50888a74ff038d354790942d55a8d573ab55e7b))
(k 6 10 0x3e51d5a886b251943ce75391d39c0e74b8ead5a216f093d420e2319222869ab0f0b589b9d5a39d0916214b1d5a88d2d51942441a1e8c853a956b1d5bb445b8b114eb7878f9474b75abd51703))))))
(br 99
(br 121
(br 93
(k 8 13 0x1fed12e48d1ea5c86b17dfe29c9f52a840e29523c8d7ab245694a0957fb448c8ed93ae60a2648e9723ea4c17deab713217d6289844e3a469f4b982bfc9092a89a0a8ca95422272d2cd924703ea8450a94fe1324ab448cae4c91324654a5c92d414adc75fea12f82854a7f59c8c68896a825f56917162d1325ea283274bd3b3252311764bd468a0a5e9931303dab4a7938a7468d12b56eff3e884a4298a5a8cab54a424ed47476a4f0514a23c9f76c657297)
(br 133
(k 8 13 0x15f3b44c44d5ec523ad123227cb74cced0fa0ba3e93ab7a091949dda6f5c859a445b87d4fae42dc9f23d4a8d093acd4a48459c9d726f68c1427d161f47aa272d4984c96ea30b94092f27d4a8b11311ef596a3a93a58a549c2952a518d589c547323b1915e529136891d5cc14de49c82c4c5891639a4af50812946f27d1651c766ea106f28e5a49452a64a093705d57d2e4a7d3b566c90ed48913568295823896e56cb42b4be2c4c94ad05ea2c4a09db190b74e97a0b39fadcfa4652776c157297)
(br 69
(k 8 14 0x5f44c7a94a4754d5cd2c1aaad296325b98a731ea5b91d628b914ea58ca144f93315a47572f75b856adc3b5729f07944d7274af6328307fa3ad103b507338aa42256f78eae56e17b1312aaf294418a5478ed59ae6330510548c91c754a13ef925a3d5094569ab122ad52723a5138a9fe86414d50ad6a8f7244879ee9ca96a78ea96322658aa112153919475ee28aaf3d488a42ff9988cccc2f91989cdc41c8ede20c3d542254b113eb76898a119a29eeaf3fcf556d2ce61d30523290911484519ee538d71956a9487bd50a44cff0fa50c7444d5ec511d7f92314f1952b44f59c884a3a7aa8444e1e8cab4748d64aa26c52324c52f87a9e2a8d0569ce127a92d7f891d35720ff35ab4a7468a53d4ff20ab95b8ad15b0914ea523a8297a76ae63297)
(br 61
(k 8 14 0x1aaad2f47689f23d7ab91da2b5aa484e95eabc52c74cee32057ab4b9998e923a76ae5263a4b153d2e4e2e4f523a9d8b929697191664cced5c838ae4a553c9cf30f0a58c93327617a6f93a9dd2688a0d8493933a28832ce77195cc148497a43d195384b4e743688ff25a7f1da53c9c2f4d58494b19568768ed829c4768689db1d5061e29e77195ca5c1fe994256243d5e2bd8a11e4852aa521ef56887f820d475557c8c4452f528aaa8b234bd41578979d2af9dc643a4f757c3d5a25e9da94476963a676af14b0508aa4ee9579ea46497a775511f4950d3152c3d4e8d24e3e915469093d42967719091929253d495a6c9d66c9)
(br 53
(k 8 14 0x28adcfaad1132dd5b173b458844e5f51528a55bb443d64211b415361224eb11f2b7929273142b72152ce93eade3a35411ad17aac4474fa1bc56d1ad104bd6e3a56df27d046a0da2737aadc475a2a596a84508488fb277488d44c46c747f8a58eadc5b9622cd4b2768c1444cfa5294314e8d142b77ab2464856af4c927d2245d1d1a224f49599432f52827e8297c2424d7a5b89752c76b6053a4d2224d4a6f17a649262b4a72cd4b2f1aa8e8e95e8ad398bd488ad52a7e7719)
(k 8 12 0x1193145098a688f73ea34326321f51aa7074a34c587a4c2dda25c8f7568af3444b562f5aa868ac456a345cc645897256ade623543f87fafac48292d4751558add421ea7f1195396f0f0a15bcfc8ea5a93a32af74a0c294de264a53e8b14184bcbcaf03c964951423c9c43c9f483b2a9f0f49acc648af20aa7468ae15a6497a1227a9fd6229d1b5f2bc962c4b90ff4cb4491ab42e4af58a856e2849396e2dd721632723a5cadda30514ec9498afa3c6f2bcb7315672b))))))
(br 127
(br 93
(k 8 14 0x4844cba45ca4c3b5470b0c58b93313074ade8206344d5aa51139dac516254b91628344e2e1cca314c749469b18b130e9a09627ca3a834ca842655a5c98a2e44cab4c5a0931162b9768b1688b70c645a9445ac42032d534f92b71d3983e6b7213a4c6995086aadc519212426356a94bd0769c66218cbd21a999098a8d07d5b91352862c84a33a51329b014ca853608d90b54bd0d25cac42648e9f54210d2ec84e92c55a29a8ea6434ac5a2b741c8c5e8bd2c47e8a0a667d5ba85d226441ac49988ea0cfa0fa5f08d3ea0d42b768876a4c9f26c9ca92fd5cc1428c3ea548bc4d420f74b44d4ec9)
(k 7 12 0x3a4c526c58a842dc9b5cc143f54ec912e9182724e526b174bf60a45ca7648d517a9748c5c89ca3497355d30532537130304d5a5ccd265194b459320b94989d9f49951d04ed4b8ed2845058a5c8b1265425f1da628b126542531da505213151a1d49950a6e4650499a6d930b))
(k 7 11 0xc91730548c6485ccee0a2e49b27e468521e64a471307a9ed92326463b48ec14285f2648a7ae60b1b137235bacc4d98a6888b8c852b444d8734f92f27e97d2d260b72c4e65321a76a4cdeb9828b716eb324c48d6e9b13649cec5292d89a3a990930fa99add7305508a31134cacd930b)))
(br 115
(br 89
(br 117
(br 106
(k 8 13 0x21a82a3a88a9c4c63a88ad488993090ee2651e4b53eed1154465650511969312863a0fa45abc2f612a0a7e424444452a43d464a3b43cc744aa4b1115a50a4a5cd063e9b131888ed8a91f4c61a8eaa44bdda499524fd2f4ed4a4941265d9ed0497a76ed5c94144453a7ca0a5e936089e9f45092b2542444d4221c2ed0f3b4abb5931927e4365a436422232d5a84acb5da050a1eb221e9690abe4b0b0fa15a8b1f66e465215c85c97b211725697b2f848232ad2e4bb2f1164c50ab176810b0d95ac42157b2111e4591d173214650a10aa13ec154e2745e9e64ab7)
(br 134
(k 6 10 0x109344689265b8a30a76290b68c85331d0ea58853cfd1f495320ea9f21654a3e8711f438eab1152496169968c444395e4953e24a9913f85a1c54a3e98ac5a2ed1214ad3305)
(k 8 13 0xb70ba5b8b776a9c8ec2c10f6f27cbc2663a82a16153471323157b6f979bc68899648c524b0b5eabc18b6f278c53785b8875d98b2f0873454a2167d444629a31d3b5331f0fa2234324b3b4a8956091968a7e8a7303e95b45888998e92d475198290b7683e8f22ec042e94e499134cc758a25a5d4548ca5aa525e56a5b110629e5331d09baa47197bb45151576a5ab16889cc9484919496833d22292a6f2d1254cc7412c9397919496a685bb5928f1455449f8e91d48616475524bc90a7c428baa58c844d414863a996292512b9e853c164292c0490b157a9d13d4b68258851d0421683214245b8c526eb3255e890a327d049ade428ca9cb582896c14a089397a7682c6497a76122a35ec95dab9)))
(br 93
(k 8 13 0x246a17e88729e3ea523a24a99256469f14252825646a14cabc0ed389329f4d88cced1d4bc5893213d3f23849053b41ec7550b2492a56918a1546768ea129957c3424a448b538a629f4d9191e7312322553e5391f27e033b5288c9fb2f12f1f11d798891f47ea56462c4959da7e1210e38ab443aa43890b92a029923292941969414968a84a555ed502ebcd5e1f4b5126754f884a428ccf52d05d79c74fd529593f50958886a3a92c0c4667a1744f9e63af314e84bf5aa10e5793f0b29c5063e42e420bb418ead60a21c4992343cbc43abc496161d48791a7ddab9)
(br 129
(k 8 13 0x13f1d0d58ebf413e918eb14a1a7e0c527c4c54a1c649ce5e2e48705a9328f62c4c89a1a5ca8c848a78e9ce967b0b784829496264e72f8e9190915eb16268b0d11330d3563a354ed2f43f4c509eb73cc75720bda2972c589cac16f2f3d87b03dae61b0f0fa5154a6f119474e69fa384fc6452bf4c5358a29cc4894a9d10964c34b953cec3c931588a313150592952c45e90e244715192558a3cae4349d3549f359269b)
(br 87
(k 8 11 0x9d9ca7617a9b202c5a59ac4e53a6a8f623cd54586a9ac934d8648809ad7a9b1a2a931697130c924a8eb169614f191f288a3ac54e9050f64daf5721ec45c64a926daaf32960babd29499121a28c53f4a92e9ed4e26486b24315014eaf48aa96d535899296a2a3af30fd5c9a30549cac264f345479932950ed3564a96a1eb24054925c68aa48ece4479ab15898d5172f39088ed64516320c137ae486972d18ec1425e8a4343aae63b219f84468a23c5eae4d589cb4264d52f68b211aa504c95e8c91aa752264aa64689aa5ca1c4e972bd76c943b572126b94dda2344ed8685ed14d1304354c13a8d14cbb69292c76970b)
(k 8 15 0x23ed51418fae5360c93556a9b0b54dae6562424151da0843b556a4148776ae6162f447dda47e46d50d1a4a1a0ed6ad25371d1365b9fa79c248ea4221662af4c947c4c1aa5ec8c9db1495adc9606f6a97a76c7d364848ed044b5aab5043ce63e8e85ed265aed85ae6969704057a9d4343b4bd8fae6961534b2124ecec5493a47a6c14f1d466764dae5e61368f09b47d2e2611f1323213e2f51f4b928992949d688c986c74928bd8e82949f2f6731d17b254869e4151d25a10f619cbb63e0ed5ea3c21e729fab9194752120a8ca429686f8ed04b520a4ee3ad1272a2a5a8ebb67eb985a8c8497223a6abcc9293a6ac4d162e4f344d3623f0d0b726d2e2c4e6b90978f94e1ccf629d16d59d8d5053cedab3144caca82769495055982ae6570f)))))
(br 93
(br 92
(br 88
(k 6 9 0x25b0b262fd25a829598692d415597ec5c7ec94a09415694327691a6e1a7ec2491891c2505a19423548ba467108321e46fd9889b24c3ca1c43cc436a864a0da9b2730b091d24f2509c61aed)
(br 106
(k 7 11 0xa71fa434c6970ea79a4c578a1c5cf34b9434f87d2949f13d2167d79a5c9f2112e1f5211212fd0d3e505012125ac85367921218d177e87d13f1f8c9514c61a14376cb457c96163cd1750429a2f2d1713ac36429514e16a972f290a9c90a6d024cc80a42b5498a0c7c2836350d6b2d4848f8fd3eccd3f0524a14f193e87e8fd5490733232f3988830837e882a0d533324282bce3e27f0b40e1a87)
(br 82
(k 7 13 0x96c841f6468bbf447d094655a45c8bc25212768b90f199e90b11f43c065b410a32884dc84ea07d51bf62e0ee2fc2ca926de71d182464fd2b50b4a89f0a2609f5315192d425192333143bb447d368c8ba45c518bab59683ba14b529e3a085a0c64a0a02a9272b08be8f93e58546585012e90b0b3e9614643e881a1ce4c176961304a49179ca85fb05)
(k 8 12 0x2d48498c6094642485174fe57c5c97946750be1755ef3182388919d485936f3908289f4b551a7c176867994e0a33ed662e50c85881a1a8cf35a92d1fe2e9f4fd9988ec2c42c64464fa7eccc8687fa194214dd67e9823ad0b17282b091d436722428ed0cbab549c1428e3a97925474ff08e974bf2f3183ba8c1fce32f3a92f23675a1657e5657d2fa19fcaf8b8868af4be8a7fce48cd047ea84c18288ba5f032633310d4c4c19fc6d0e1f52326221ce2b5262389827922e3a90b4a91982a853eed))))
(br 98
(k 7 12 0x1d48d21df25e9931b434264f290c743e48d2f66626e46235e623aa125499a34e686abc9097a133250e690a9e3a234932661aeb096ced3e15e951414f51d4ca9e565043a90eb523a859218da569949890a7d410954f936b52a290a021fa9540682999189312aaf13211a6498c7525a8aa7a994a96d111506da7d90a7c5a93227cd6870f639846cc4a0c5446c44b68fb2131a9e66ff)
(br 86
(k 8 13 0x3190ef92f4ed12a538be57d193f662a50f95063e3b4a52c5631c458a1cff0910945dd610e495328bbae222768ba4697c242651721e7eeb246af76c3438962439414648fc04798f343cc54a1633b94f2f0b72028d4668aaaa943fa6c8c8fe8f835d451997a1e12505012222973380d14438e30957876c6492a3e1ae5f094343e9323c90f4112a2552f388933b50f311318a90945e1ab10fe21eb218c93a5850d2e4698c556068724e5f1175b548f92d8581a53276ac65642c96a7a98c6c505332b4991f10653cec4394f1b42d4627a58a0c7e8a0cf52f5b98c88955859fa879985561280adc59e030b0b108daabb6722c6123e4234bd3890eed9882ca623ea1c99a0bf646ff)
(k 6 9 0x888eb8285b9cd4a7d15e52bf48b9f288a0a8d09eced4a5788711a7ea947e91aaf99b542f53d95831932829f4bd1053e97aa925e7ca222a36d82a3666ff))))
(br 91
(br 117
(k 8 13 0x10524282892cfcff51af44c47b3c941404d622c459370324c9da825054b3c835a2d099783fbb438a2d62636aab4a094628dda0ed506328493b929e44ad2d86ac40fb4131c85aa494929e52126c5064227e4aa35e851895db5267d0e6868a3272938da321f50d146398f74390a9c2190a958a62747d498aca3c9f39ccc1cd398da32ed82ae44fde612f3b3cd925057a18c5053af33244b93abd0bd5062a11f419292514e92d063b4b3c9151324ce3292b242764abd0995aa4b1d9783a94f1d26692b249292d276820a739d0c938ea644e82765f33459534daf642c5)
(k 8 12 0x109294829fe4744ebb50510abd5386f4dae490825c8eb4642ff4c88d8a1cfd2b578478faaf99ae60a484b922c629729fa5c82abd364150120c76a5a86abc2947120e0b1d1628e9da24a41bb4ea3b452ca93e90ad182852ca67d12247d25a0bb57ab951c2c1e5a2518ad16251b454a097b5516ad1625192f458b1398839db46122124adda4ac758e9e48dac429e76a35c8b931493132a72c4a34dc0c9b881a6caf6290528c90a0a40c8b28e3aa5026e8d39d2e22295378ec25a22bd2b15f0b057cae3a93119485251071d85a8c51a6d72f3))
(br 117
(k 8 13 0x1524ae86bd14a2948d3fe22769013fcd55eab442e960faa1a04ff14645d1943a3e722228ec2d6ad112d4944bcea8289cc2d198ba4dda4356246490c2cb127c85a5c86aa42a4ea7992d4360a9b0979091911f2d24285a327d4360a7b2323b50d3a8a0a5f197987d4360a936a87b20a20a90a0e167d2561f4ed9689b2828325e43435eae40c63dc4c7997447a4245c7535852d1f173ccba938e88150489c04274a0ae4f7215e9170bb412271922f1d4844751e4ec9592c5)
(k 8 12 0x2e4d11a25ca673b1a25c9ec68a2c569a3151a25c91b4b1214ac8ca02ad5e83b686bd5c8319253ab249c95a92af58a9b10e7f89d47495a3a90bfda248499a7e8708f76c5c3b4be1c495b54fa4b4d58692d2af2b47c157211d35c848745d8a23c7f88b47af4829da1db431da8f5eae476a0a529622750d3591d47b454644c3b4ea8297ab922644c953a9135eb15370b17a6a899a968ca221763a9d07b24c499763a0b54093b257c89ca34951163da1e234562844ca38c841c2c9b90af44f63225c9b4f642d5242216514f7338cc1485890c2cf631490c2d2613f0b0a89c50b2a5aa7b25648616932e93926d0b51c7572f3)))))
(br 117
(br 91
(br 100
(k 8 13 0x1c4a088f8b88d8491d45d0951cdc399468e8733ec94147259b92d858b557c998ea6c42d154651d07b9f63b1b0fad5a088aa32d57684769246e622da3eaa4918cbb4e24841f5520fb0b48c644f41f4de4cc76824761210a488fe6510ed523a21562859cddaa19b89b2649128c509227f25e2663a859cc1433743e7a27ea310a3e9233d76a171b10e1f4f28f076a1cfe21d52d592acc8ca3a465211328dc74f3132ff0ff4ec998ead446cff51c5cbe263150b598899146ffa8c749ea3b0938884a848ea1290a74a591d4265e90a643ce7a13299bfe429b12247532b323a8aa42475214c91d5a8ff1331d8487f42cada167713a4c90a469ae2ea39b887a5e7307d25e6b4c91d5091d4da040bb4179a16127172663a8f0691e485a5a4e28e0621e47d4d0342cf339a764ac5)
(br 90
(k 8 13 0x127051328283ed6e22bb26e219118192f52487d6ce649b542664a475e620b2b46495a661772d38a031174a6c798b121a43577050fa1f61a56d378cb55d2a11274ad26398444ed869ab3f3fe9628c8f3fe6e414ed2f4d5378f31023ea4c8b2f4d587a9c799da888a5bb61a3b4a59d3117f81e53f4b125a092588c0c4652faf92e0e292cbca787838a341469a8ba3c3594e87a59cc494c2495422850e936aab4465251d21bd33013fc84a3292bce823dc266969794b4dd46ff14e13a35a067a52d370be35cfd467bbce3ac5)
(br 80
(br 106
(k 7 12 0x1330ee97c951726e8a90f9292f0e6871e632ed2324cc738293312639c95179691712639c14fa0de7f8a6c8437d260b330fb2545e1a46418ccab125af776ae41c47f95e47ae5372329790d1ce0a6f99824c7393a67050e71d538a5c652d8bba482a3a1f47f9b90520a7d5c84e8fa43cb59bc9f42c154e1fc9d8ea790a91fc379ce5e879288acbc9690ab109ba5f318a8a78c8ac9fc1d65e7392a1ddab3)
(k 8 12 0x4b54a46d043991e13739c5d1a45ca7529331d13736873528489b4a52e65a08f1ce2e53ba63a29c852661a4cc4dd464dce71746c14215253286d194858689f4bce61f4519d424e963dcdb0d41572ed0a093301494ed1011ccfa53c168a4161a29c265333b69280cb5febb26e7f8f77988d28a7fa6f0b11ea28a31cd1a2167356d053256c424e645d0951cdd250a38b94e8d06b8b89bbce4a1eef353a04ada1e242979cc318ff1967ea39ba663ac5))
(br 130
(k 8 12 0x1f57a8d14e29daa21458994d5868bd80acc499e64dc0e6a96a9be660adc750f9685f40657410df334d80deb12a5ab4159852b048ea4ebd1418e8934cdaa8d12747566475e6999bd4ee925a869da52459c8428c853e885a185d2156652d2774d057a2669f2669b6a843ccabd0bd4994614de6175667d14617d2717079d04fa59bb52e0a64fd37333cc53a1a74a8c429da1d44e9e44e97a46d274ae7a850a27da0accdeb9)
(k 8 14 0x15b4dcc126c6aa9c4461a40c93071a59cdaaad0fa489014de8a51537798f314674a97171473729e3ac518a3cd1e5982b4c52fa034515a62bfc2cd6256b547fa16b9a0879ab47f848bfd46c50bd51926b98b858ae5da14562a34f318b1d444ed22e4d8769c4a9598ed26c8ba5f095690b1263b5672f45d72d58ca5c49509568a69cc935c8e94647d1264bae50915a4ec9566504a7282464e9505253cace3a166568a774d4c4956616725568e953b562229d21494568a7748e9629212c5361254857b4102ea9cf31d2c5662828eba4e7371215e96248424c50e428b5e9e682b979897a5a714648d84451938acc1cd0e8d0ee796aab47b8b358886b0430526399033cd1e45687413cae5db0f)))))
(br 93
(br 75
(k 8 12 0x96a3276b4426c6897de6e931476992324ed859032cd170b396a6459b25e68f25a8291976c34798b18295f2bc1c4fa59cbc2865ea50e225f0b49e0ab12168c8f393a7ddab9131448ed26482ad61a10e718c896a32ed4a92f2167996a3ce2f2d2169d8872962e2cc52bcc9397c655a24c18d19a0a125acbc9696a29632f342dd21da8bcb485a7618ca527e2e2ccf31027698c9397c641f6828bc1572d52568b845e5a82ae41732795a2e83082963279597d261da6327c4698b175186898c9f45de6ff)
(br 65
(k 7 12 0x4644660a76857bb61a20aa9076cfd4f196aa1c648af1928f4688f3250554853b5633171da2c61a414b15c8614948cbb5176a88bccc2e56196a3282cfc2d65a172933b60ab1119998b52645aae4ad96b54929eac947c2c45d62768d52c474a643a54a5ea9c17b014364e96886b462e875a895a2e908b193ae495a3a2c64ee982992ff)
(k 8 12 0x24c79a3c49d3f42d1e871e6868ed2d45aba5aa3cced16a76c15729f08727de60e996ad45cc1526ff1da6a88f11e232b94fbb4ff5086a917142ed5ca7c13e58ae5da8f13e7fa9e0a0876a9fea70e6232ed5c84dba48ca0ab96aa7c889113fd62226936a8b976a3d6a3fca098a599fe3162e8f64d7c1175cac4994783eba48b8fa305dab94f8ff27c9b5388f3b44451e53b5505468409268f1174793f05102468b127d72f305ca1a7b57859c34608e2b94fbb41ed1e2354e2e42e4a793c153eff508d13149b22e21dfea722e45cd188871254d17f85cbfdaa8f1a25c94e0e2ff4d821ce2d5598f343476ae4598935cb541ed264b51d49de6ff23a7d6a22ef52168bb14578950b5425259792f769c53ed504cc850943bfd934b)))
(br 89
(br 100
(k 8 14 0x1622a51997bb4768fef312e57c2c3f9254144aa4aed1592650537c2d3f1b20a7687b9c63a929053b49f212928a9465da3b525b0a4e5e07d4189192d04a085492238c65da4661292cbcb10d24ae5e589251ef19a0cdde618b2d2a31d0c14465a5463ab523b41048c1454522758cbb47989526f2f4cc96168f099389253b5521fca91c52642497c65311522569b25505e61db1907da5c96162d44f51d5a93176a244bd052333d5a9f4768ed3ea84a689da5f1976a552e2648e8baa91265494b19113769e64947d3b50ea15788c851484a18ea0a7d22a8cbb41f6328316a4661227a22a8798d1c98a2a52e332f769c4465da9524e4c9424492f2653b3e9114ac953ed5)
(br 106
(k 8 13 0xfa84a5c24a849fe1e506329f08ca5e5e4b5194fbb4465db0b0769c476aa61e24a27c49976833d12eed8cbcc4652627c93a0c145c80f27d3fa7c9292f27878a724e1e5734182af44ed2629d3e3b48cbcc4f9e61e0938c927464dea7828871e649a9c8294196a1a10741494a78ea7c4f90eed50b0443d1f93952464a91c65e2e4a70a78795e12eb997c649b1da82aa5261730503acbd055cc64a5a6c82a5e76892d2e2221e8e714f8a0c9d090719ec75250a59e9da5049f24e97a4d831979823292a1e9624c9947b043a57a43c4616b5)
(k 8 11 0xfe4fb441bdd229e1b0520a8e88eb456223ab516a4753243d6223ab552b451e132589192d54ad14e8b1232a55cbcc7990d2e60a172930829d5729f5081c53e9b043d2e1b0b5a896bcc4dde64ed2652d3f1923a969524bc97a7e329713e436a254843cde161cc97a4c9f8ca85a2ed0ed5c8ed0ed1ef414b92528284ba4c54e92113f2518b415cbce1e13af313e889d280c2d6a0fa7696a9f0997499407193a7d0b8084b93f4342c4f94f2774a74498714f81761693a4c9f085939be8242c7176ae60abd)))
(br 100
(k 6 10 0x45c4190b3cd368112d495e68b892bcc9945e168f226a98928e353498899eca324e1623c4e846ce49d23e6ea38b892d2c92a75e6505150e309485fec5)
(k 8 15 0x4450d14b26f3941c7616b1020d271976850c54a912125f1979a5c18c8aa43057fa164650525de69b0fa1f4ed508479374b5a850642f34b9ec174549bc8ca7e2e12554c3d0524319799154843fcb445687057f892cdc5aa2a4bcb41f6430508bc3489bb5031985a0c2a61e5a90b828f34ec47cbc86c1632936aae424c9b13620e17415a91d2830b82879926d58c85a8434d535ad526294d51da6aad4769d30541c2c5c89f0fa936ac643fc5aa4c9f82a6c7690523aa0bfcf374a369616aff1fe5cbcc46972ed042d064a91ab111ea574973059cb04c51fe2d497234ff23a0ff9cc760aa9082a1e9d1214bb55e68584bcb5057fa6dd23fc4db54242f3445ab0f568283154952179c3c20e1612179a1683a191774c157222e7fa5d8abd)))))
(br 121
(br 93
(br 75
(k 8 14 0x2f9f43e92a425362f4a553ba4324b793a263b5094c5364255e05d96ac496adc9894145e5ac97a8f502e97e5a5787696b2d4dac444626579112c4814daf4568f52f84456ae938ade8a8f2828b92d1f5d245d4e688ad0d2414fad1468298d6950689da5f5692a5398c4251d3d54212a7d17da29f938b504f9acfa504ed2fa84474be475053eb441c4d6344ed504bead5b89da469698c9d95791a2c84874c851d5acfd36ff14e09f21d6b19389094a9210af3fe424c4579ff5584c8c7c8ff9091798cb4294a22bca5308af38c655a15e3e937411217fad490a4ea712f8c89b91c25d2d50a0b564223c1753e715063a3546a9da3b4c727109589096aa6e46344ed0a58e9da9b141484fa5063a76c2e0a1030513eed27a28d0b8e89f76a94243455688fcec499034145e7a282798e8b323d3176b5632b9)
(br 145
(k 7 14 0xd115a07d1c49539a7da21c457a551362a346295a2f936344c526c3e98a814fad4388f629ad13b422e3a414fa76a841da71314be1c536b54fae45a83ead5661212f936b55c890a355ed50639398a3153e314ad2856e0a92dc264fa268e24aa7d1ad11215bab43464e45ca48fe9f5ba8432612c5358a0cb45ac7474c145c98a74c241735199c8536ff)
(k 8 14 0x1fed114e3b53e31ae46294e44443add1e295aa14eff82a343d65a46876a7d722dc4b4a635a7dfea115e17a46b16121747d1623dcb496a35ea2bdaa29c538a743b15fec915e255132b4d147843a42af6a83fe82e90b72428ea264852a8d7fb444781763ad14f9dab98283d65ab11ea8d3b42c51e294308ce3ca0aed4fae44745793e95a5a262b71d23ad12e60aff50874b54828519f4798e91d465215292776ae490a5aa588722c9b5b9274752d484629734b4fbfc126b98e82ddeb41929051da7f8ed43d064e3fcf527f139682e63b391ea89c947a8b1446272d49ebe444c51f51d14d92a4e50438c44fa45d114952739c248e892d1d62163255bbd41d63a24daab90f5968b9938d13d4b98ebfe968f5a884acc1f64a96bd4d52264d93d2631362bfd9247)))
(br 92
(k 8 12 0x29652d467bc74519eeed15e27685ccc4f95f4b51af44d8b7c74f7282b1458931da8e8e69b1415e9da45521a68a1dbc286815396f49d2e3a8b3cc3c2f6128e859c7476a6c506423de3a8b8788b93d28b0b26c3c9ee8ba0af442e96519ef1d1312ce967bbb632970f71ee52902792c44da169fa8e3a76a8425e3e588d18e852d3341abc58a3a9723a73958f721ea717b333b5360bb1d2745eccc5192e0baaf28d067d23e8ca4eed282465217b9194752151b46163052b48c11e37c2c9f99c643ec840c637d04c1346962de533061e1e46f7bc751705)
(br 127
(k 6 10 0x1cc2b506af105418fe192a122290ab42421f63b3f82b452e296a1315466b2664cd23579092d52e9b020e66bd74874a428d56888941536424452182ccda28b)
(br 155
(k 7 11 0x85c9d03085a3dd2569a2971921ad4256842e4e9f7481435f93cac27e4f0b689cc6492b42cfe2169121d2eb30c57a8f5a59039d82867f1d0a18ea4af585a8c4784fa7816a8fb7c26661d319047ba56b0924af58184794ee90b17a92252b4474b144194e848b17aa3a629cc235a262a1e1e8b146242f52d50911d62a16a39f83ca147320a908ae9787892a32a32c6069b)
(k 8 12 0x42c8ca0a8b2bc3792e9b0d1418831d8d625c68a0e172727a116c534696465d30924a11b4112e45ac65a52d92f50b329c82a468792e9b749921928c9bc14b7cc96124645ad2c45c8c7b9170f8edbd8a9d0918c83ca427bc655a11e8b2bc20d5f0511147ad45288357936977488c8978e9f4f5073829213d56aa72cd8215f4b29c56d467bc8c57946458e614e92d04f91ef1d3783ca6e4613ea324a53a2c45abe96b56291f0e72b0a5519232563dd3e833987f2969f23d2e6b11a3ea3a12320e667ba7ce64651d47a2da345)))))
(k 0 0 0x0)))))))
(br 89
(br 115
(br 128
(br 106
(br 137
(k 7 13 0xd30695ea6c31e1a15f0b18e9b34e7242c414ded32731f057ce617271396987d5793723aea6422b1957a1e10ab969a9c10e379371f216cfa584dce55e33caf23e4c8959d4379f55f39698a5abb3534e1e0ea4790e2b4f6af13242d1115a4ecd51ed39393507b9ac9c1bc8738cbe06b50af18e57d0e4643c26c8769b3c91a32af9d9274665e112bd0f25aab66b09)
(k 8 13 0x10324a49482cad5f0b05b93f258185a9769f9185ba5c4faecd38f8b72d4a787885a8c2b4fd8faec8aa33030b7a0c3d4a10595a425664b0b0751367d519254ac8d5f3b09b8f8b5504255730f9584ac3ca523e9b91cc4858ab09595b1c4caee825a92b087caeba43d239e9f4255a627d772520a224accae1a2ad5f4167ab55c84ac8d0b0d61f4991bd2b2b57c9c16f3b8f85b9599ac952716f2f8183cd649dc7c9b8cf4fe6b190e64383ccd69627443cf2adacc94399355ec8616233570e657cbc4da7610b34eb2a0ab49b4c92f679e45a93a25c3e95a44a7caf9d97a2f444ab59e2249b4ca8c9d8791fb414ca564709))
(br 136
(br 137
(k 7 10 0x28ad130c3160693c344cb1c618d11eec38689963c7c689864c8c31d40fa36cb5a299868c312b9ca4e1c46d1d65a9963abc3145d2954e0eac534d6a31cc524e2b67242e5ad34c84db1c8fd2c55a57271370361a3c2b6067b8b525a996986196af734d561ed0307b93bdc5ab4e1a15a96a649694a2968756b458ecf)
(k 8 14 0x27e4fe869bc2c67833cab92ab4d2314ea1d56a31d4b311034ac750ad85a1c63b3c29aae4a42c414f635a16770cf31e16216c734e96979eead4ad3218e9bc8c4495a3eab6a592b0b13282cad5e1764ad8e992d45496ed152c9c11f052ac565325293a3f52ac78794b09b31eb299132cf918435332f43c55a8a86b3e06c325e2663e21cc329434e5a1f682a1a644b61e97861a44d31ef4393879254991870595d4c34e4e978d31a6ad8fd151e24aad27f0b079568c13453e2b54347c9c50e5a59c4ad0d5b0f5591f4ac2de0b2724e97a3e41656c326a519277b899979274bd1fa2b453a25b0b2865b8d32dc42b453e20ad347c9c2553223e0b2b1a261834ce5454cc7e1aeb))
(br 130
(k 7 10 0x12712747abc23d6a4cbac4b56ab923e25e1e93b0c2e61e618d1264c393896c3c4cc9dd6b7047addd612b47bae4e256af27f3b3ac4348f294af4cc9e1617263abc67a8e27390a521eb715212e39bdd6f459589a95268c3c4cc9e2613b612d487a334111e4853a49d820de7d2569d5bb0dd72f)
(br 124
(k 6 12 0x2ae764bdd613e47c964f15256090addd661a745692aab186c7a189d31e5f0f2569da4e24e4bcad862f4609868f24a9d75c7c1f59e5e88aa7a99978bd17a55cf5824e44cd74988ab9aad55b13)
(br 94
(k 8 12 0x3ac6795e6b10b609fa871098188fa65d72f24e75bdc8586f4bdd6a3084cde0630cf795847d2551c26164b5390699ccd440e56464c545cbe268f22649ceb4256e2471907193a325bcf475cd65e12327122eb0f787d6451c264a49c7bb0c51c25fa9d216213031d684c2d3e3dc1ef3560c4d1e2b4619747b90f253f61eab20642d0e7b91f232a71138ccbc34d1926e468189f2be17255188ca1447d467b92b3ae5f414242765e358857b92f51c956e276a713a4bd22c325e8cc25fab9)
(k 8 13 0x12347d4510bac88fa874b3dd2f48c9c50d2b87a3ec323e0699751ead05d68a740baad47a1c4ea8cf79290f4b42eab49d97bac0c756c8dfa3f65f0903ea764248e7a1ef2d21f3da08ab1099aa82c75685bc8c68c2c4e9a256cd46391f7b9231d69dc7d47419c863ab4a08cf212a0b1d5b191a221ceb4ec275a299a0aa43ae824b4ea9d8c718f414cade5e42d231238498735123136959570f6190b10e425332363d05faa5))))))
(br 134
(br 126
(k 7 11 0x4c4914244e9522dd22c30c348a640eb2384881cbd0b0958498630d7323ac861cb434e120a3ac8a75bb4d727994ac494a5e7ba4a4c851a5e42dee9121691a855e24697a44b16188fcec51942071a29d5632384b2458891a855e4ec2de473112f4a49da52b195a9d7247c26d632384b5448e9e4bcf71ee0cb5962a664e48c42d2b4cc9d5e12f2beb68f99f23099a7c0d8711)
(br 130
(k 8 14 0x1d61374ca863a5cc2c1bd622859f1322644d622bc49b0c4751368aa489c9d332f1d642d0327ea7abf2b5c857d632b6182660616cab93a4424f293a893ca52142ae412e47c3dd6c3a1899345271da122a769881ca4489d44ee528568ae44ae06c397adc5a85ac74eba890b3ac38ad4959a634d2b5a94eb9908485395c93918e4b95f3f8e8b92be4f0b0b55cc0c2bcc749e731316eeb509133acb958b5405bcfe562dc8f9bc0d8616e2f93e30d1f2714e578a75b92747cadd640ceb18e75a069b19e68aa497b4c4c8d35a8cf2648f15e7b6189968c9e2711)
(br 123
(k 8 15 0x4c99f2b1330b19e1368596313689da075689dab930ceb5bca46797221cb9688af64875c2dda1621f5326798628da264c4c68bac53d2b5bae652216cf32453e16b78ece4679131d633e26a11d655875b44872aeb30b7680f313a383d91f1340d2676a6c2e56253d270b12b5c98675ade521724c8c5195225ad4489cc431d325ba863b2524e30d2794a3a2dc990a7ca56eb9132af95cbc2acc98e91d4d91949d2f4dd86495370f648c9c9386799339a7a7e19263a644db3e6f1d8590b13285d0c296c30d699a19365195d545395154b3dc7c21635937434c8c951853929496bf4b26cf6af09b4c8a9129a7c2d9210e4da658a8f24e131a39ed524dc21d474f85842952651ed36cf89816b434cc7ca1a7e17c9f23e4e286998984cce5458fb45d711)
(br 129
(br 136
(k 7 10 0x2ddd66190e21c4fa5537591da57c53cfc51d3e3a4fd8634447cadd74b24e11ed14add623d86b10998e825d274caa41ad32c52dd872f286264c51a67d30c69a1e5e30c52d864db151e15695a4ea934d9f13)
(k 8 14 0x11368a1329131958cf94bb468a52649464a562b713b5b9921632b768769c451a26d10d130cca64ac65213626e9e33e26a38ece45b8b791a1616f3b42d920de9b34cb748c75c2dda2650b09ba89310915599e4cabf5147c4c649513453267a8e3a50cb0adc87abe8f1a243d6e1a33750d1f5919ea30cfafc4c4da8626d4626d1e26cc35bac653250c33456e1869124e19626d14c8a30eab713968a663a1864894221d2968aa4d3186b7768256c32d31324f09b0a644ad6148add92186a934c4883ab45721932b61add632f0978b594c4c9492997c245c91d9ed44e20cf9d88797c4ceb1234e56a26e4a25f4976ae43ca5e33d4643c6f33e271d5084bda64dc4c95a52eb12f6996e4a5254dc241e61276ae562d5))
(k 7 13 0x1464c96f2923f1d2868984dd1e3ed516e47c2be8619e57ceda713131133212c53628c4db1caf0953aaee87236a90f0e6c72ec142cf91c64b7085509925896e08f89b3cb1568952c5aad397892c542e4eb475aa3ae233f2b20d1a18d1a7c74345d71f51963390d38981d592a307550b540fca3a78329427d224a59cc7ba1a655e0be3bcfd1f75c8616ed)))))
(br 104
(br 130
(k 8 13 0x42c5297249d1f0305ca8e171f13f9490f5591d49d1e0ea9125c855ccac81a4e1272b5790347c579565bcad722bd0f6190f2be26c109db4e3e2bc40d1e63b0c4c91e63c741ef6d1524892eed4f51d5bae65625299182b9085528936083eb4d32c789cbc4de061b436a947d16e54d65279592d1624cd1467aacc789c444fcc725303619215c8ab31c8f27ab993855cfd271495ca530304bcfd6e93b1e3a28af714595a6f030cf9b849c7573278c8c347493a3c87a4e4fe7a25ca4c3d278eae63e25c55c9c175521373d5c8a949d570f21e968529332d93b1e26f3)
(br 129
(k 8 14 0x12f768b194c543e8ab98a6e94c44133453c81e6929916b292e65f1d22a768a1a5eed948993063a4e54513a94cbc10f4554b3e231311328e3a4e451bcd4a294cf0a5a2bdc28a9d67c4e231909d26341588ad2129d9485589b3ad1ead085a65d66190b26e129d88849891559a44789d978c1899d444ca34f68a08f3ca446296ec316e379cc9b544878de478d651d06de1a65b99652998e88ed44b93ac1628f5cc2c5c986b711348b4c37a1e28cb147a6ddb25)
(br 123
(k 8 11 0x232f305bae6532b04cbb64a94bac09bbcd4aeb8c8265d6ed92c2c4b5620f356b1c798f38ca766a0d2f330479c6652297293042e44c8cf3da76962649d42c95db1304ed163226e6207b5653ac30ad276b29b92847a6d2726e6391f4eb0de68594515a2530b49d3224f454ec949aa4a576522b41c5329da2c7dd6264a91527d2164dab426616265162c4ad24e85a6496aa6526526e949e68f89914aa31ed5e4e43dd2d9e47c49d322954652cf6af14b3d936cfa2a7457857cd4c5a5845a5a9933e164db1e2711)
(k 8 14 0x49447e422949ca8e3292cec265471d146173394463e264a326e8792bac8f89d2e55f1324a5689d42c97c4ca2a531f88c2428cc744d2711f27d3aeb90889b1c89bac5489d4c91952a8e3a274266531f162948a59ac4c2b45c96f899754b1918248c6f4c85594a31cab4cc4c9e2e4a0abb251a442d1363a64f214b2f47c244c7274b9a5875a665f251194e956528c54c953132ec761e27449c349e4a392c7449cd6438855192713a56cd626a5093cf50a4a55a1942149d87a4f5992ac61209fb0e5630d1d8fa5c85a3ea3085cdd4a4fccf61b1c639094c6530f2569ba4b2709493b0f49e4a23e56275290b14ed163eeb0992958e28aeb8f80ca3ca1e96c767c4e22f3))))
(br 98
(br 137
(k 8 12 0x1571d2f437ab425f518ea64112ab8e91d4cb044a65e4a49b2acc323a4da651f11047a65820691451eab11e9911ebd928a7a3cc313a63a3e21645d3cad26d1e992ae22f7063c853224a0f2ab5acc55a272a2a3c4798e31d3223d571d15647c7d4ca744953255ab6221f4ab23a1948f31cfa992522d556ad60be421ec13265263821e7ba3d22bd08f98922c98c82ec3c43e6260aacc31ee57af44a61e23dee24c9163a663a21c9929c8e91d4d53ac31523dd0f4598f3118e5591d1f532c17c84393a558992ad1ef724e2d4c34e92d12da7d2c61c9e52af08f4cb1e22f3)
(k 8 13 0x3063a2e57a6490e3252a0a0d6d2664bae5f0f44464a222f67b030c31d6229e85b9872910e53987110a72e66248d22bd1868e922c997bf449492a6e9f798915b861cdcab13e1f56e61ae4ea2152108b2f98640ca0c9e4a3f4b75ca457a0eb47bcc4ad22fd64881a47310f39295727206859e655c74275e643d56c388bdc27b2923ab98789b24e444f387b0c23e2aeb7c9294449b2e42658298a5f1d14b4b894cae1ec37e8bd324988f38e93575c3c7984e9ed864948ea8af313ac34dc45ef1f))
(k 8 11 0x3dc989ef1d1eebd2c426e06ed242588215d70940c3dd051ef1953ce4215ee23e07255ea8c24cab233038e8938939ead49aa4e8cb0e0a2073542ddac11d613644af45195eed848a10d39ca1ea713d5092760ad509828872330f0fa5a92976a3e06d520a416324143790f82b0ca509b61ac53a2c453e32d50a175a4e3061f059e8a30ea485aaaf31c3048f4994af71268c9524dc3e3a43c1bd366194f210a3214ca42cf3091d687a4f0524e5788f7b8852449787c657af3)))))
(br 123
(br 97
(br 85
(br 137
(k 7 12 0x1d30b474ed25a14a2158a671ee331125af316b628ed444f98d911798ed4350160929444a7c75d291876a7efd3cc2a622e9969fc14e3fb04ed9295f3e460bb636065afc741ee7b237e9254652947432662c579c3c2968c9ee2226488a16363d44c9943da55fa2149aa228eaa433a95d2cf)
(k 8 13 0xfd1354fbcc14f1d42898a161e23a854fc449290f26e96a4b0b298f60ee6090a9f09a4ab3c2453e1fd820cb1d41454a32ed19f1142cdc829da8889b4f8dc340c13fd3e363f51b24ac185858c943fa1e26b044c4c12c6cefd91bd48290f8889bc14678999bc463619e9903fa457ac13f647011190ff37888f3474152cf9b82a66f1d2f52da7c463603ca7d4f92d042f53f4f99f1925211152d3e3a0cf1124b590ba3ac753e4345894b1d67cde161259f9fc88842b14758e8852257a475fa9f2167e91912afd4054a4f52d3f422c7526a4b1d54b3e46e9))
(br 100
(k 7 11 0xfd11979cdc58622444a78984fcb4fd8cc6c6382c49985adc53d4985bf6522144750ab10a714e998eb0636f51371ee226096e0949774cd0e9653d1615f4b3dc46262dc24489af9214cc744bd1f53e969b913110a94c895225821f44c922655bc163612a94b0454897a534f48adc4b9069b8af27c4fcbea7adc60a2294cbe9625f4b0ef3763a66170d)
(br 90
(k 8 13 0x17a112af4ec04a5c3488a267a8713145e8bd40d274f854cb53d67c6e0242d1d20a8ec6c80cbc0ee69254712794b3d89709e4592e42d5f4b2b28ecdccb1186a647692e3e51911347e364653b1162bcc5e91d7a92947505089348654cc44ed869053b572c12828c832cd5298985c94a7aca44963629652bd09994c361627c2be8642e9e8d92d2f66e5705d96844d374c92e57d157a6505a46453d2f5793f4b27e9b34c3622e9)
(br 75
(k 8 12 0x1131778891f1d3291fab991d0c2747eae6472f1d215c9d2e632f3058d2652868f54e886a32ed41572b72263a499133233cd5e246a1bf4b713a5cbce1e074cdcca3d4d14e973233ce5e8b0438673ac8dfa44d43173236091348dd213a5cc8d6e274e90ed1a61eb979a6c43488c653e445050f34453a3b57319978f34463e20ab712968c444e972f387bac5c85bb163223a96ac42874191a5a990b17e8589733f13258d0d4f5bca5ea50d294dc8e97ab913f3a9375ec65d22dc94a64195331105bd3e53190e225f4312932d3d6e2526560c161b0b)
(br 65
(k 7 12 0x3f4889fa5bc8cf319e17263c8e861db0d1fa9d31cf63d56e0549414ebb64ad179d2c50d8288876b45e6eb073aca525c93a4d52525ab97ac2c2963a768af13acf888ed0a574b3ca5852b3d175709d639ecb79184fa1e8fc45d63a4c115252a52b78584ecd49498e4ec444dd3a129a59d70f42d72ed21634572a579c6427de6858eb8091127ea7ade1b05)
(k 8 14 0x27c5ca6c398a72de3625a3ec6d8e990fd5cc646788fa5e99304b73982753eeb25a9ec6e4f01172638fd1a27aa648fadc7ac2c7a96eeb3989bc2c39ac6eb0432f89e33c6c8588717c4f8dbf446616759638dc8475a26264fd415a22371d42deb6f0b72a6476bea78d8689eb1b398f5638bd4157381428fd2dc7ec4cf318e5ca26274b979a6c31deb0bae87aa029907b68a74345e614a4cc6d3613ad13d4f624c304d2529323da6c9ec71327588ec6d2f498f544cf6a7111538b90fac14d83ec04f54ca1c2e49d68a7c8c858a232568ade970f))))))
(br 103
(br 122
(k 6 10 0x40c5a99313119818e93f45896a2ad432589c742d652494d109b58a84b54e880a64b50912863a58c9557230d1418a7a2c24b2324b2d58a655649492ac499295422956a2dc991164cbf5930b)
(k 8 13 0x3cc3d05137929daa18e892c76564de169b1111425a932c985abc3e4a52d66228491a6423d4ab593c042468795d8ca966242c50cac14b1b0a59bc2d574f8e8152910ca4dac63aab0b18ea864a10b4188309b5890b88c955621e9b295431d4cba415a51c66460b18da6f112848c9115a888c6506a5988a5216a108f52ad44dc8f20d0111f2b5291b3f5230593b442c4915589b2c4f950888b24fa1e42a5d256854ba54a11196c6d36ab246859f242c92a6e3aa121688b25322861429b8dc3cc976813aed3d893122ed07d8894b76a7442d3aa58ca0c5690b5290b14692c8d621eca3c94f328ea9c6ddaa1689251f28ec6c1ee4e1567b8ca161ed52218a59a91b15e7b23e97110932762252bcd6b13))
(br 117
(k 8 13 0x2d4f320ab1087a0a9f0879ba0b0b86bb421499868a74961e3e42661b0521eed50adc474ea889f24353241482c9d192dc79901829b54e1f29b0ea82c649f93e47c2c4f91f275a8829298790b9bc35daab08f92a3a4761e21e1372e9fe271d11387be55624b0b09d29c972661e2749955c7487be56ec510d5089312587a329f13e21e32434439332550c2dda3b4b124a5ac2c24a9f5ac4413b114f89f23ca120d4b190b97691b275114a4328a94793b254c8a14445aca4479424d52941c654a12f2d58c3de6d110f2d47998a56aae264b4b526e908428f34192c3c0f3258781de969babd6b0b21e27d6a4b6262d487aae4b11748b51418da1eab16a49d0f55c445b91b5a91b55c1602bd0f389823d570b282f38c855c4c96a3623d1b4753246d561334394c2deac9)
(k 8 13 0x8e9e4c90c9939415c83e906b92ae3b19216476321254dc7492ae61ee92522863641441a964e0ed92c3c5290b25ddb1924e4fd4f958978fc1572d11ea7c8a5202f92e41cc4ca6e4a5cc756e3a45748eaba8545c4de6246b71d22c6268cbcd0612b5cadd0108596241add72d182844cf543c2cf923629e4cc6c8e9332b3460a24af585adc21caf2165cac4a589bcd4211b42ce98e9ea184a748d2d899fc7c9e61370d3a63a899257ac3d5612b5bc7423a9957c2d1314f8da2685bd592c7))))
(br 117
(br 135
(br 91
(k 8 14 0x25f1d324506b6929723e6423e50e08f64d24a72e562f505055a992f65e2f64204eb0cf33d187210ba3ccbdf225e79888a1a235d2869b91b0f229c6f2eae657410535724e9e44e9be56c382c042c458c75aa4a450c84426561c6428eac5da2c55d3b45894ed5037d3656a1b0e0b0d2525589d2b5096980fe3cd0e824fc53d0e3aab24b2924292a52b92ca266825887f0baa78ecdde64bd1d264a1a561fc8b4ae6f411624de8294858879a0cf63aa725709829292028cd042e65e90d0c9491e2ac5e9724e9e687250ca84a5228465928a0c76324655b378584f52b82d05250daa70734e89d8c95a95c25aae9)
(br 83
(k 8 13 0x3e4d51623d5f26ac6c7691b5e90d465aa931d208f50e4ee94360a7c8d17682872782ba5196aa7c1a7014342267669ba60a434d1465da315f20fe69c34415a6e9465aaab1da3d47abe4ed416361eaf93b4a1a030560895a335313243b4622256a1c15aac31564d547071afcf52646457cf4de588b1044aacfe27cb993af493952448379fc719ea32d5748b923aab28ec37a87aaac8e9d224cf2bd1417aa658a0ba1bd322ac3f9bd4b1d09d2e8993c8ed43b0c8e93a465da9f05d9e9da8eac5a2f3)
(br 75
(k 7 11 0x3443453b01186f5043956c57c9daad15661894b0c80aada3110a1aac2ae861fe5f0525ea1a6f0b5eba40bab14e8951351364898a26ab0fe85cddd22c458ca48f0e94c89ba276527d629d0ad2c4a9a38ad3faada22c4425d2bd5cbcc829da61894c2cb91734121679ad451e868c93785c25d2d5)
(k 8 14 0x6ab0c2e4d52e8d54a8bd355d2324c31868f1e6b93562a670d5799dc649da828e92665232474a263ce3f290ed85cdd1e3b61a6aa1c3565e23aa0c648ccec6a8d569cbc8ca024be4b0bab90b1aa8691c8da1a77a38ab9aa88a5e74ad5253464e42c859dc8d9721928517a6a9e486c1442484aacb55e8856aba4ef47192354ee1aa79c94869ea99344861923ca0a74a5e689e6773fc9e8642d053b4c916a3b8c321679b464e9d286928b530e223e449d8292c2c93bcdea24b0b24aed24a80c448ca4a93bcda2414f31a31174aac748771ea68c9de6b91e634d1984b56ce2168f3cc216366a99c7991b42c68bccf27716a64a1a6aa1e3e9f))))
(k 8 15 0x1928f7c9aa464d32e50d3553e17ab51374c9aa4bca35eb4c518997ab243b4c94c9aa6f0d38692e9f0d17697a6aa1e16304d52226aa5c4aa5e435826a8951da88a1d1eb51eac9618b51137ab2488c65e63e4d523269a7c88b0c5aa32f353c7c40dd2050b4e2af90c934caba08e992c2dea42d1186874d04bd142504795589f23da6f901d53a56b4dd311808711824f8b91b465588b9172b12a4afa85aaa71725493a1c495ae52ec310b9b88ea74509b423b1969a448e89da09e54e0eaa92945c92e916193743532e928207f959f450656a70fa5293ac3af8478de774ad3301828928d3848c322c4e8ca990de4ca2b3711d61a133d0da4ec64aea2284cae0ae90b98591d8c9421734124b2924a991524c9421432585a12f969894c0d092764b532266530b64bd4889421bd4114a1bcfa4653d4ad3ac382c065eb7))
(br 121
(br 99
(br 122
(k 8 13 0x29f4b4843fac414258c9e2a255251622924a8bab161a5cab858559431d25e8e956a5097619a2b189cb414f2f25e89c748eaad4b1912d938929f61208ac965e61cb62624a7d097a4e95a08b1182956192f92cb61642d1b2169ac4c8990958c9c10e4792e75215625055129c596329c897a8c4d432f7eb24186792859e5b9213a513558899a2ab3485d29e8724e52616629e419ead9ac4df2244d14844291653d0e4aa842548ca4e7ea9e62909e54a4ec7b2ac1a34996a3a344a10ba8e9e64b0b10a92a5a14ea50f2939894f24a5d24e82fd0ea5094b56c689173b41add62494989b4929f49796230e272d1825092558bf5930f)
(br 116
(k 7 11 0x61c9c61a5c4fe2661aac2dc992c42de3aab9b850cbc559622c50e7f33e4615e4eb56330909d8984ccbc48932c39a847572265872b5b91d4ed1b05da64d19693b13132489095c8998acae4e1229d8cc14829626a83c92e4453249d626aab612445051254e95a49e5a992c48c98a4dd5b53d6f1d488a10a193a6450b555e29f1d24e4248b5bac5730f)
(k 8 14 0x2ac244c18290f14f4663aa15287ec147ec3d62244892b47caad8b1311d2ae1607f4eaaca58892384848c245ba16a51625284bcfd6eb90b7a593f53d0a4fd2ec323a2965a2e52628499294cf3ec9e0a1223f50b61aac2de993c9721744e90b4c9e5863b49943876956c32e5630f92861897bf50f5cbb41f5724888750c144291d4154220b4f43d56a58c90b2227e85d8e9fc9a9fa2963aa112f7e94a5895667c8c2b62222237cfc4bcbccf4c9111b46530d622163faad4b2d19e2ad4b190ab8e87eb0d2903792e7d7e98b1d4c8ab529273f5630f09924e910fe2664ea59693f42d198e8992c443d3f4bd32c32e5fa2843f94242a944fcc34bd517ea16993ec1626d1)))
(br 103
(k 8 15 0xa540d271325494a18646d2989a64ca30c3dc4cb1131588c38892740e3a794ec3c549275292b23a1172b529bc93a0d1e2a4cb0520a859628e889bb4b14e8ed07b89c1476a444c9da828b758a6c4590544cfea58da844164e89894c4d0e2248b14e93a7420693c16568f52ad484884a94c3a5a4e23b370a59bc25421a284a3b3725697abca3aec2dd3a6aa6e619a33f03a94309a394e11d52b4442d0b0930e6f1b09d898d59b84a90b46c5b9b9067f2bd8607f489948f6894f27828b123a89a6416c8b48cdc215362169126cca475531b0264f220c79529375d2790a5487b42e4e9d121125aca855e5290b49d1984b561ee9089a3ebb0b15dc9d9224ea5127909a2b50849ec3f6972f25a1dcb7a5c2d224f52d3f562c994893a16b51462be969389528e07192164596e53c3d3af5)
(br 91
(br 135
(k 8 13 0x8488f27522618a0af572790b9a09928e84e9733b18664c6e3f3d1054451da5883122798591d216c3328971052c58665948a11224d91f619e6361225694b0914b310829d45d4894b1d55811e753cc7492bb42d92f0512eb15cb447c896be69e186c93e6365c868aad1b05d8eae6420a4a15931b08b4192eb958bd49284969f0914af514a4d87726e86244a5091458ff6fa7c75560d114e55d3e3a9123a9b156a594849616848274f232b145595d32b463a9110b4588b42c2a63aab68a966e474485413caf572e9)
(k 7 11 0x12e4449ec74282918ec9556475118c852aac3f92e2da3c17d264792eb923a4fc660ad10a11f2ab3267a908a121253b2562f510b8293708f9590b9bc14fe23d372e44893a479732b12b194ad9bc2d2ee91924de0a162d1324428c354c163628420d92b110b504baa28b98ec160603e93f53d0ab982b4450992f551847b24c32e4414ca20ab14781acfb055cb452f1f))
(k 8 13 0x11b0c564c0c970d58c87ca82f564a0a2e52ebb09123d922d4c91125caee26226c97a86ac6488a16b510b479aa1bca15dc15d21115a992c5052c64b56192964bd63eaf08cd2d1ba3a3e0f71b2ad4e10e46d4f1914f1362826e794e9730b0859e66f1b0feab0852a43f50a798d81e52267162899fd56a71474593644d56976884be3a90a6a971470b1486924ad0d134b94752d4eab14e0bab14bae418a97a629a9e4c953c6deb0f))))
(br 105
(br 135
(br 91
(k 7 11 0x35428592142b96abf505043a8442ac612ed2222125cac5117e848972fd8291947d1d76b442e6424250e2e60b01095c4488a4b0b29e95c140e7378594f82c752226f1135485bf42767655a57055292553c80b544aca09634f4594f055c83f46d294ad9bc2c3f4ad8599f2b84ba41d2a5264a18e84ccbc17309a084ed05321324ed063ae98589921d9246c506b653cbdf2f5)
(br 103
(k 7 10 0x27a4255a484a16abb44c4439370958bf42f5fa44c132875ec26364162214221d324ed2aaf0993c90f096ac04156999285398ea526448b25faf51ea354874dd4a404f54c87aced1b538d523afd23af59288e9aa9927a4dac458a226aab414e9b9ce3629d566aa9612e9)
(k 8 13 0x264d50274bb5b27ad5919279d9ec354b24be121ec3db56768720a4a9d23b4bd3550f0b11f3d89b0ed91d6c91a8f1b21a649f2435da3a5ab3b438414ed7e9d2294876a876a1e375b1aa22705748f58dd1d561092e562236a5475dad101e53251d4d4ac25ab01192f585b1c0f99b8e9215172f10d44c8b97b5676356363f47e913091a3c75d3050fd68bb442a227ebe444d0e529055cb5556a71aa4d9254dd235589b90553bf4e92028f92f345013a66f111d247d0980b567626b093d48749c494e993a74809d27aaac406b258a5e74cde161d258a4474a6c404e9849ea870ee3d484d3d0e20274c252f4ec74c2e6e13d464d19dc24f5539cc3e6628e89b1d34f47c809d223cdc3a5054d9dca9a76a72329e90da792f1f33b42e6e878484a90ec97aa16369f)))
(br 129
(k 8 13 0x589d23a6de1d282a3e8e444f9257055390143486ac486c144c887245a24f925424d12651ee98590905d5388b29d7284cac5c9093567a222994255a0d541516b91326aa0b0995ba4439054888f11f2b217375282ea1b055cb44a0894d254a11f254c89921d922643ea1df2f5978d13d46a909859e4535234a61242da2b102e93291236a51224bae5a3058fadc444f6538d52b464a84b18492f3544464e25498a22a92c4a197c4d0e46d1117a21dab0907d49daa29c5564e9988c4e020f9478c92847cc0533251014c90e538c9264a78fbf494adc3e4c9296622b48f0b77c9614ca7444d3253ca52250cbdeacf)
(br 103
(k 7 11 0x88992af11d23a89a6448963257e852c9c0ee569cd633784ba48f84453274d144cd666e4dc23d0f1126e43b54638c78f95d2232d9ba66262b45e95a911aa3555eb52565e9139684b4f6af26a96a455a999381e55aa6cdc23d5a15b2726a91cdd32d5135938a344e6ebd84c043f47d25296a6425efd64c94294c997c24252994265e425d23264b274885bbe4a532499509273e602f5)
(k 8 14 0x1464bd32f509f9b8994bbf46293244d0980af428c8f27c4764a899139ba65a2ed0a1768a309da39ec6f0ae37a6602d5132569d252888c057a132f564823c6f4c856a64f643c05ab270fd748479aae9848d116282a12e95c94927468c6c6892da0ae4c910ef914a4e8478b943a94c249509488a568ca42752923e4a997a84163a2c612d120a2f4d584c04a699218491346524c89ca74b9344a53252910680a6546f58f83451e48a1ae9242265d2264d182c042526d03ea5aa543d249997850c7468a9420e52a0a65d2f593adc898649ab138685cadc25f134389d5cac5a27c88fa6e4bc2fc651f528b12663ad17682650593a12b70874c81be7223f391ce8a2b64e995788fd54ad84b56020a59f8d147d460a6a5b41345724254125ad1a4a9450be65eb72824a855c95221fa929d4ab50b25eac7))))
(br 103
(br 129
(k 8 14 0x132af8a11ab270f6a78287b8795f15f8dc150f43c4c5b897c9cb791a33090a9589aa07b93aa482ac556354a3c456ac31aa558a530d1343461b561e106294c355c442b61261b5632132a52f43e986f90fa43d4b23c996194b11097b0c9ac4cee42c88c650e0ff1307b87a1e4ed55ac044451d5488785897c2451c74979625190ea93f527156b791841adc49d06ad1fa5b9471d09d8994b118c87ec7519494889255887ec7626ab1da8ec3430d13928a597ca61e14f1b3f411e559754ab72324ac39c7d6f0910e3f54ec30915b9fa0c337c6cab53c9c2163628f29888ab7ec4e0ad1064a1e2d4c997c2d32216b525286b24529931951897a64b124b0f2167cad51956852c743452585a1b0f0992c4ee53880a64d12c64eab021e4a53ca52229d62c97e8b12ac58a840a797ca4ab4894258b256ef5)
(br 122
(k 7 11 0x12f4396f4b15a7e84cb265e74852c64c921a4ec8d462c46721d77571d25b86f48c3eadc58a7542252a52656a28cfd2dd933f23234525a595623f2564b1c5ba4624a68cb463d2d56296ad202995a8b704892a58a3e5b2522658bf5932724a254b17e925475d224ab13a4ee5b8e923a92a149a8b1929dc3a4fda493592c9cb74e925162b719258bf58f0f)
(br 128
(k 8 12 0x1322658e1847d6aa84296d5ab8d59bad428451ad66e444993545a956d152cec55c74cde3663863848aacb58dcdc4dcc74c9ab0facb0c97823cd543ad4d19f8d516aa39b8122d19faac6a9379ca5ea163c4c535425a88da852343d353f48da4687d354a1d23cc3ca51465591948d0f3cab414b4dd0f9aa1c39a655ab56a84cad57b090a53c98e6a85eba4d53460a30c2232d95a94929fa415a246d114955a9155852a64d524a748af6acac495f24254a6aab54214b8897a52a3c8697a95a64434bd29512d50e62be227c88f296876aab56b27)
(k 7 13 0x12761c444b586b1029f2f4cc455e18e9989962c916213b113c89393749e4ab124f13558b144e0ad108494b1b9b8d10b184832d65a3374a4136ab8ec961e0a1244af9bc7421cb79f8a197a4e08f2dd594ea4455906274a332ac4328da4ea866f09058c6caf9b8a51bc8393b0c87a524fd0e5b8852848eaa452d0f46e3aa52be6e0af328a52a4e647cdd0d93b460ae9))))
(k 0 0 0x0)))))))
(br 137
(br 103
(br 104
(br 77
(br 99
(k 7 12 0x414e70f796a3273a4a4fc73d1e223fdfa4b43de22e721b05b594c509562848ea528d0ad418c74b11a2663b0f7f8a1235ee14aad08d56bddcf431424742148f057f85291aad73c6c468a125291a35ee3dc91455cea3)
(k 8 14 0x11b3f4f3105738a51cea9879fc43dfa07182d2dd243de6971113b52e264e952bdc3ccf74690d8289d46cf773a8c4161a4a4879fa4d5ef194150208187a9ca33c8879ec569a4a51e6a59ee1d2a1a961e814b8871ec3e8da990ed12f1d7fa95420ae86bac4d43bca4ae2154af721a43dfe0d2ff2054a970ae465237b92ea34687f2bc5290f46a5c5388ebd68e474ed9bbad56c103d7b9d64155215a79a84759ef2d08ea63437f87fa535d2a5e70f23705095bdd5a1ef2b79b9cfe20b1120afd25a82ba55e115919159b9237ba85051ee8288d538ad8ab9d4610d7b89fa1b437fab47592d7bc442974321ead1edfefd0a65191d4a61e3de5a4fe0ae913d1fb394a474cb50214574c8d0f4e89ba0b3f7fbcd2eb11e6414f3438f34b846bcd1923705a3843c15febb))
(br 93
(k 7 12 0x10ea315a45d46eb3fcf311a4a5ea28ca10fd8ba4eab8589716256942c779cb42acee9398e21c972aca1a0cb3a8e8ba8dd63f5fe23446ca44bbfc3bb1de7230c72ad2a5a8ab31d5a8e8ea2ad2914679ad4a1409da4e475a5276ab4c13f463bcd1b1911a222a94492a444fd12ea33e87711d23542c77988d2a44992a4bbf5fe1fb171d27712a50946c7858c11fefd09558952e9046a556254bcc41a8d0f05)
(br 85
(k 8 14 0x5aa5c7592e9523273a747a8b1818a5bfd03206b11fec7888ff434b131e369911a29d3a4a9320da3aa5c4c5fe8d1033f95e8315e9529d621fe9963bf43491a3ad620fea53f47e83bd0cfd91bfd8ead0d25688c9dc7f52850ceea514aad4b8fd29c831ce6b435323b440a9c49d0b1ea93bad03a1a0d2228675287053b40ff51829da889643f63ac70af25dfa5acd5120f53ac75051223acfeed23a3b90342d063ad1b4e4fea55088d8ee4bd2c878ff8d86b4b9d73511d415fec746b04415375790f22e9b90f52ceeaf2422d87ba59214c52929e1e9723a948476868d3f6463f494a6a8d82b1dfe4d42bc7f41ac5d6e910581a6e52ceb233038b90b0811328da591981c5ca5a0652d03a7b9cd64fc4f272eb2164688e294eb9c91981c5cc71d64158e81b9d06a3)
(br 97
(k 8 12 0x63c14638778db9c1dde695a5c11a7f31d2a2163da0d3a25a7b13150de64b5d225a7b7ea0d2eb1052e227b7389d4688da070509d88a36e74983a9ed2ea91d213afd09ac65ee63b045294b42e0ae94181d4ee7b4b87ba643d90518ef735b05ceaf13a63a4645c4ab1e0a31c63c14979393deb60e246a048093582b1e96e735a8c94a2246c46b1de61827e9e67b11b1b87891254254f6971fa8da341ed827e90f7990d43e366514a46c35bcd1ac7828f307691a8127696a30f6af1e70f088aa4f70314681c6dcea7)
(br 81
(k 8 12 0x29485a043b476a0696466769710b8e9daa121652c147b8859d7173dc7b84f859d7374193952c82c0cbe8d04ca548d206859f65215f0521635a94ed0d68d11a85a327d408a714f038db9c5687e82fba51a83918216173745ca7828eb086bde1650dd68315e2b50d235d6a77385693a7f13a275030b1233d4be4e50343a3542b129675a062052d48dee0f7391027593d037390d4b886c2d03102971114e6164e5d7372728189cc2c8d75c5c81bdd0628e2366e8bbac8dbdc82888a751b8cc0cbe20aaf236f311943c0c4e8a9589354650246bad4eb501aea3054683ec8d057e8a52345291aad8c93511b23465ee3dc9a8ad296322947ba451a6b7387ea728d06f1f672a111a4087ba36324fd4b8293b50c3ece54b739ae16c7)
(k 8 11 0xff3bac4b503f532c7568a50e2569a4815a9231faff1317ea1c4ea9562830b1a5a1e3d98ea71024e8204e2837995a1e652d438892d43c29a8679cddd2835883cd02e72d4b11e6608f31528cc456a7b5387393785b0443d62e912e474ed50852d3b115a8264fb292229d435ce7b57bac18ef318f190ff11ac75295f0514a3acaf408469ad8ee76084ebac7f2a41a622ad2322951a4a49aa05d6c1081274ffa5873a754b938889f4a57b850a943f9f6362724464e54c6d290be9d75bcd6a93))))))
(br 116
(br 105
(k 6 9 0x16c9b2b4538ee47536ab13252877569420faa92b4a147aec6a9215289fa6e93a951ec30979594e4d81b66e9729d5a08d859dca72b49b7e92b1dc2bca59cc5c55b0c3ba6ca78ee4da9e0ab1)
(br 130
(br 83
(k 6 9 0x359334fcf631e36c321e4a51d4b88d63aac4cd5e4e53f4ba1e24c811aa8d63a6c57a4e87a3623293d2c5091b1b63bcc86a3a27e9b5888d43c88a744d90646b557aeb)
(k 8 13 0x14627e9731d36bd14619c7731d562ac835d857aaca3304c724e8ca16bb508a3162eb12775a162c50ebb31d1e3ac86a72af2ec51875aa4a3589823fc479473f5da1c509513eb1d373317a106f33ad6210243a8e4d52ebd26a3b895bad2eb131d36216bb0eb26d1a4eac5430909aa726b22414c899c85ea3e6b0b5184798e8d26a9cac51d18257c2d562bca3106b127211aab60a842967228c9aa72ab60a3dd71718e2bc973889728e6e1dc5da1c7fa5cc77985489758c34d51764b946ab858112691d52ec11feab0fe4dd4627ea5c2d2ea524e468a32ec977f88d11d4b9bc1dd2ea585ac51e2ec870a31c5fe159478b186c2cff9fa5c2669ca8d1a1828d5eb1d36c3))
(br 135
(k 7 10 0x54c6c638b12b4b68312e578ff46ca59dd4e7b083578bd498d52869b9eb1d4a54eeb0ad5898e26692bdc265fec741892c742955b293b894a3aff53aac5891b798a7242bd7f90d1635d3ccaea4af7948a19e650d1ba39dc970ff14d1b998b12864af71e67f98223562a71825e9214cb1e3a9b)
(br 140
(k 7 10 0x30c60a8caf2ec204529571d608d584bac2bc26b4b84a5d7a2bc9ba5d2746d8647484a5d7617aa32bc25d7a46a9c3550646ab48e9aaa163bcc5084da355a2221a63a9d2b48d5588d07d5283ed751b290a34695652c75820fa47a8c4ba6d7a0c1aea951117a28d4a54a6d86f7)
(br 145
(k 7 11 0x162eb014e16b11faa54bb0c6195a494812c47f98e4b9069929542bb0c1216c34683dc86bad1b170b131d1b095688d18e31e9e469331d354569eab150a8c6385dbd4eb58851a34fd618bb31c96a4af7212eb508bb31ca88b19a8b17ec5c75c255aab07aac461a128d4397627ea3c25d627eff1fec31d6275e7094b823532a308d51b0d8e18ea303693ab150c95ee9b)
(k 8 12 0x11d212f31aa15e489ea84a366a0eb42d62f58ea8c212a5a3cc34b9335793323a52e6b175184f186972bc5888f6195e30d1751cfc57ccdfe4a51d1fb59354a9152418ee63a644a51ac37b961424ad2528ea2ef514ec175aac4446091d4457aff4d8bd5d8758ff3f576ad4c8f70f558bae2e0f53d976b1058bd5768f0bd2a47aac5fe0f659ca6b17ba6d8645c5684a9371115e26d2e26d5253589351221fd629b16288aa5aaf712a0fe4bac55a18658a8caf136c72a29729976ff55855c743acab588ab2c63af70c78e9aaf311746932589aa132ab11746b04b118ebb8ebfd432d))))))
(br 122
(br 86
(k 7 11 0x10945c3ce12284bb2ae2ec70f3308f31437fad469b1ce214655d0cf348ca425c79c8cd37f89397d561a7210f390aee52990a13f48bd0d56284fd3cdfe42cff26a53aad82234469429b23250aec46686ab2167e8a197b4d8ea51e622e97968f312e9b1e6bb28e461d6a71fe9b8791722e84bf491c9556b115642c8d479fe213354e451ad47f8b5a1aae6e264b54bc63bce1ef9)
(br 83
(k 7 10 0x1fe40cc73ad1f1d1f2304a13263a325fea31298c992474f969c94879a72f0ab64a3a272c97fbf4279373fd2e4a49d3fd5e1ac3e5295a9927b93852d869d3fe1e26ef9474b12528ead5d6464a1324649ad8ef3)
(k 8 13 0x494ab30c3cd7625c31d02d3202fd21ef361a9431ce224556244f318ea30ee9957b243898623532146c93de4a4940f69787b0d097eac43fcc7529373dcc7418b12469a8798ea952e0f94294ac321e759ee995590f11d2b90e474ff3b87d63ccca398f2564b04234c7578c75d88ebe56a2bc9315ed318e0eb9ba4709265621331d5aa8e5e0fac9192274c769be42c51e51d173dd5628d8f1d9289784d9766d25b5985a942670b3a885cb4da8689b1ed2f1370b3eb2445cda1ecfa2871718f2518e7d3a88b96b43528759373de164dcf74dce5331d09ca86ab0eb9b9d44dd566389bce5fe6d2d63a3fcfaf96086491abb2d43e56a9d0995888ea8d6b3711d4c91d5abfc2c50623a7d5190923a7d5db1de6a1)))
(br 83
(k 7 13 0x44505105608c388d2c6a936af0889ab4b5aa0aa3136c743c4e60b1b286889431ecd557840ce51122e22f3531b55463561ee717a0a5c451e3e6365b5a9191825eb9d4625e43622e7618f92947e982c355c0c7ea0a46df21f4ad10eb5888c30fa46d0eb56ab4c6091b13549cf6465cec1828b515b39272c116a5ec6df20712a43ec656a7b3e495b9e22eb)
(k 8 14 0xc712e73c4473be448d36698d35db544465a42e3223cd531c9ca5aa3739a6bd1262346ab9d3624e73a6e6b26c971fe4b6168f6986a9ff2334c4465a50e475d5d888a2a9c91196b9c1074ba1a361c4611b672a12ec3fa1a50aac3e94242d1ed363a6431c11b397388f1f632bd518910e79aa9417ca15294348b1d56354106d552c657618e7e946bd4441f576578234d23ece546d569c5c63846bf66a31c8f3f51b5e89b15ed328c559234d5a6c724669aedab091fe17687478ab23d4311f2f4c87d1fe47a1cac847a1e8a998889bce49b8bb7fcc4518bb2969bbad1e559ff357c8931465da1c265a651abdaab5)))))
(br 99
(br 121
(br 98
(k 7 13 0xa32ec24d4f0f28429d161131d262f92ca2bd0f8ec650620c53cbea315a499170f11157841ab5231946af41827c8be4c8915ea2d5a22a7ca4c2f97a609f22f62a8b57b9c11351969114c9a2345150811a63ac11823f8de87be5ea42c8486b17da28d102235a260ca40689165f46b069e7f92525a46a16d19fc44224ad9fa1e28485304888a19aab69ef94387f22c52c8b4091d4fcf9889422348b60a0d5eab)
(br 104
(br 82
(k 8 11 0x474c30859ad462de4742d161bd2622cfee714e3585b1acfe11d0f8ca5c3e85691d609f5164c48e9f54612e42a2cee12c9320a87a2d4e304ad0de97c6430485a79271ff4b2ec144d51da7a5ee735a3446a5a39c8d42d820d73556835a16c18e88ca0a8eb0526a123a5688d1fe621ea8ea0a7f1059fc2d42465271fc468fe286173f14746c3c4151aff3b91d15a2ea354e23273a4f4f0a18590b82cfc9abfcd6ab)
(k 8 12 0x2e44ba1225d3128c60a0e5288ab451845a5d5a07d4bc1450c8d76990971ac4693f8297d462350f4154ec3176419260fd45c3e6217c4e5317ebfca32ee4648d2d25b270ff29d862fa344760a30cf5969fc17cff91bf52eb115a448186728b6088e8bf231474451a414fec1a7861bf50b0a1968a1829fc4c4a17e9313a62228446ba60a5f9f898942fd2469a882a52e94c68e56d473b8574193153a361e060cc63a9aa524764682a348293191bf5feab))
(br 116
(k 8 12 0x15b2d12356a5aab25aa114e50c141628b25ebb4b892a5a8eac4d55092d55d0c5c8ab0c161c157a2644ca5a6aaad5a264d550cd45888ac152614f056192d28450c15772715a45d5e454895386091eaf21ea7498c115a60cd54614f4255b230ad87c5456a5cc14585894f05618a11fe8b27e579ff4b2468ec3c4a5115693153d44224c11ea5f5092322b4f4fcff56cd5568d23a0a78ec3c60abd1a29caf618ad15ea16a860ab498982a714ec315660abd7b19)
(br 92
(k 8 11 0x15e4b9831d119276524663a25cc182b0c24cc322d3a25d5a12e91a74ad93847a5e160ff2bd072303bbfe722471d98a5dfab10e71cf498c88298d3a25ce75690b12e5094e1eea14c4de4788b87c663a2465450f23e32972921bcd63e91f051628581f4ee8b1397aa9c8f8ea85faa50474f293276831317ea2e1e20ca37394914a42c718ad860a454479e411ea551b9c91a2a830d64585b42c8b4788b87a5e32bd)
(k 8 13 0xf930460837a5e6b23a7d23d4b1911b49986234b1459570f04bca51525e9dc64584e3351153892f9cdb51a224a526ac17eb244b8912128bc851a45c469070f5890b1228d0fe879feb129e87be556ad1153063a23a42e73377c95922c8ba124b6b30b2342b66a9cbe45654e858fe1fd565d8a7a96932acbb3c8a7b053914f55cdc1be9f1935c754a49442cfd9bc752d5889aa728d11a9292725c47aee2f2d24a96a6a25ea79cbf592a1)))))
(br 115
(br 104
(k 7 11 0x4b546608a1aaca1a6d5aa509b2be462b5822b435cb54b11098ac4a526457b058622244532ad08756932a54d89198252abc8fa1546f722244429497455571d4c852a2c8893252a6c9aa5288aad5a4d51d4a44d55ec308d11b5d888909dc8d9acc511b35ab66a11a89112c51495453985a863aab60bfc1aca54554613242a963611a96a962218624d5e559466b10b235471f11946a858305)
(k 8 13 0x11526c85936a5246888f945536991168c88b3892d858a323c23d5e23ca33ece5a6133392124cd0d36bd050ce5433f89ad0e1e44533265feab04491d4154ac34d8a547847af4a526d5a23a8904da17394bd7a7fa0a970bd8c89caf6024651b13669ce60a34c416729b7fa95461293ea0a11f0b8ea4c9aa3a8287fc750552b0d82b90c1578af1015eab5a62e4bd09cc05255eab440480c5480a22f956a653618311099445122bd82f7182237354455a21e3fa653657be41f29b4cbfd56c5))
(br 127
(br 105
(k 8 12 0x139518a57eb0c55a8453c9b519113f49955b146191525c0df4f8a92ebd10b18e724da948aa361eaa52244b9dc2f4d247d0d3a8aaaf5029b9cb0d4626a2867298936a504ba734f2627745ac44d88b26d4a26d2e1464daf662c37eae44849088b94bd54a45c9c9392ba2d621ac9716b35a16a326c989314b6028b5e891a6d324e5172648d069296730b2c48598a98c4556ad1fa5787e8852b6628aa2c35a5d6244499050c85164dab54a264234fd46e6a9493188ab556d1)
(br 85
(k 8 12 0x2257ac13e450e6a247357c8a1a232d85ab4509462528d22ab13e55a2c452a72a17e8f906d215171d2b4429129b26aa760bd42b66a26c8d8e91d4d636475317e94313685b048e8a19c91d98bf64623a4d55146b0448d42fd82b44949f223496ca4f924696c744b63a7cd5d8223a9911d4c86753a148acb63625a98c7498be5fa0fe6092e9988b146885698b659692d1465dcd461c4414c4ed0e622ed3196c751222cc326468937051314a54f0f4b8459873525b290d1a48a196c749a88d5094e1868ea144a51d68a35370560869474545062b46728c246a2834682fa0d63172864c5fa9c8fd5db444a846b04bd4db0e46e9)
(br 100
(k 5 7 0x9c840b0d362354ea31864b51d4db045d91d9c89ca95364e54efd)
(k 8 13 0x569329b15a4caec51a2a1b45f29576b13544ec3e916c15c885887a7a2d17568c53a445ab57a2b4e915aa31d256a2d62315323f4c10bd4d92958ba44d9fa2f5d20eea560ae5869718a45a1613268ab4a11aa4ca8c314508bd569a2fdab8c522e4cbf546835d880ab453d5a748e946af4d51d215d42991424688d2855ad14d8b111a9b0c13a6522a298bf4e95eae44d8b1265fa2651ad161c8c7e9065c8d5262fd0fd4291b1b538c1264b923a3e55a4749926aad24298a024691d50a1636285317ea941f33156931315fa8d88e94c53a5c989828d74af5370f25e30e6a0c145532c3355363047eaec4b9824e4c17e85da5c4bb054ec32464b885235826a84baf44cd1ac161a6dd214a5556126d7a61a8cc117ae90975894952825c839cac4c161bf57209346b0448dfab10e9306a23a66a52545183357eb0da305))))
(k 8 13 0x3a60a7c9aa870f98d8f97e9d26aaac3e6366a8b92949a8d19fa62611a2857eb0c404b12f428d7a25d6252bf572146af15651af58a088a2515619624e54aa315e55821cbf2358bf5a235428e02bd1019faad5a0b952880b157a871fa4554652b0d1f0b093508a1315f209ca224dc8d4648dd28d5e891ba5aa2168ba8d92136e91823454a222a72e428da2a52f67e344e957c645c87cc6d4e3e5370f325861fa2866ad51369abe43f54a30cc960bd4029a6e3a91af41fe6ad5448c360ba49189b44843cce51a0c8794c3f61e9b146af7cb1556f7))))
(br 115
(br 98
(br 85
(br 121
(k 7 11 0x21e6a949351d6a745c3c2661e23a8893d3110288be5ee24a5acd42d49f1d093205f3177583094240bad168f11130e367ba2e23c87458273377cc5dd67f05d8e8278bb1d75a2a0a19ca05f2474f92d4949f21125d8ea2d82044a3672f908b44b0622af)
(k 8 11 0x98bfc0ba5ec066aeb0a71feb598be47ba0240445cfea17cce4878993f92913675c74205d7354788f4c423e3a9abadee2b408aa1569fcaf0bd26cad98a3df32509b9888ecc51e09abad4f0f1318ea3dee0d181c55217f8619fc879fea709b3f9217fa648e89cc74bd98a3c539165a92550ab5f31b0857f82ea04758f746d0e3dd4357a366a23c47840a3d720d647a055ef70af40d12958af68bfe3a26b3d1d657c74272af95827916aba1c9aabe9e8d135758933fc92a3645cd50ead7cb044589708d98b4d1e272d33f83a91a8f3055e0c18b9368f08b4b844d9c8b3d841a3582af7b88f11dbca9e23e629b8189712e5550a1a2af25e9681b04344b59a8852e881d9c8197d1a136b52064bb44eb317f8a7937451164cdb44ca742144291e8110a99619034d92b26c52cf68957c744d84ce4a4f45c8b43ab5f311))
(k 8 14 0x444ad0d17fb043dcf90f9a59ee7b8883fe02bd56a6c11af92f55a26a80a340b547d2c40ce526f960bac1ee2226df27584e51940bac8eb04465831101f656931049b4092b26d3af9a28f90ca20a324da0492a4511085c5d064594914f3e91653c6526c194848e32bd5cbcc7c8468877ca9e362a4224d17f89b7cabc8188d21df2a7889010d17fca4819ff111fe80af55a1fe7c8d188aa488ab488a067f91d222a92f5f29b202758888de7d2369b7ca9d32d309b989f21ee7fa6c9497aa70bd989fe8f15217a8553be6361f31b2027cad4344ff4062a46df2a74c89b0f94394b4b87f4da642652e7fa06475f28f1164d82fa652e0f6f72364ebe50ea9040d0a5f4683dc0c3dbdd2e2651d192514ca9d7ca9c7f8ff3d9f2af888f72bc2365cbdd4e54cc445c544da221ee87a6d521024ea36f75383da569d57be5e6c3))
(br 92
(br 105
(k 7 10 0xbd1561a3053fd3640d0553840c145ecc482bac4c60682a951f1b1624957a22ebeaf6020fa5a8bd4a498c7587397f95b3ac529d71b12e2c54a75ce60aa30d18484b94a4bdd7095882633575c245191f015eab429d027f89aa3c9b28e0216b353fe621fea326e4640d4a554850de2455e47d2c94a6a9783f95e331d66f5d1462455e4d8815388147c15d6d5)
(br 97
(k 8 14 0x24e9a9370307f5ea0a2f51d98887a9c77528a50717f85acd51981cc51f1b10a1054055333263033d899af452a630314e295235ebdc1eceb0520a4d4a9a5935558194eb1d4a50512ebd4dbfe7223c58a42a526a76a3b318d8f726b0392a8c8ea367b91d146bd988a343c26e3af75289b25e479ef5143d2ef30f78c8a33aa6a4044b6028ccd54a43c3888f20cff2d828539467121e7ba0719236829ee7f8e8a31fc971568ea4af74142aca711eb59ac0ddac1)
(br 85
(k 8 12 0x494af3cc25ceb7687f52ab48494e798a1c055a5191e12e3fab457bcca311b84a4a46d257687f53a3eb640c819da8f1e70f14e76bfe6229c7715a7f2bdd6bd146879013f8ed1daf72027b9fc2d5523fc3e6228454c3c849214056a4c5da2030f3dd4e7f528509527709b0ee618487726dda21e82d0d4e7f16a849da3b56745d06af1264662e1760a12329769099a9254249ac5c54a4eed85a3dd6d50ff4f4405039e9b41fe02ad9a9431fe6b23c759487b87f80a333d4b5aa464a1974344fe346172d8293d3fc7ba07191177b95f0b0d17f90b7b9fe3a08981a36ff20b2720a7b9fc8e893a3c7f92c2ddac1)
(k 7 10 0xbd569466a840a6c892127b79d6ca19aa1ee7f9175ece54626de7232163d93546476c2d4620b4b3cc3ccfa474ed414d64747d2b4ed47c2d26c10464fac194a0a216c1769620fb01272a315590a0af35e8831ec2b613351264195b0b0f6515269cc6440853a06729b21a76aa5aaeb))))
(br 104
(br 97
(k 8 15 0x3b5050eeb120aa525282a9c48c20e1a975884348d7fcc552528972ac0c74334d19579569d11a4e9053e8ba4b5454a88fd148fd2d0ea9051cbe8d7f8ff5160aa53dc44435450fe57cb622051529f50d8188f86b1ed5f117b90d2371d12e52c45fe21a932b68abfc549a6a503faae5a1f4a5a2c44225563b90d53c6e0a9904694b3509923491a74a59c87f2be5b118095b12342c944d47b26e3e274a557c449894b1b7b898a6e496be7f22a98cbe0614b111171b82a8c7ba362865721e58a045894b53a7487aad2e222a9222b19889b29c8e91f1fe228108b87aac1ae128e91f888a78ca754af31163fd2e0ef1b3f88f8fe775181f4f64a4d6f74149abfd5e1033d20a8194b1d085a1bb54e0ff432448c8f33fa94890ff988ff35a3556c1)
(k 7 12 0x21cad29c80a0aa3136568eb069c5d3aa551abcaf8a54750d14e34cbe43937317f89b57844abd4621ea53ade64c4eb0d23fe6275c455aab286949fe1323eca450e0a7ba054610b3eca446494bb5ee81759033cc3ae0282888bade67f26241542414b22347f79c3c4d54a405054492526b0550abc8e8772844b929476066b46a16142a5ce49987787d0c50cff1b9abfd56c1))
(k 8 10 0x11e55be44ad1e55c449c8c2d509d4144ebe5461f27d2341f52e81a9425d035292b7ca7622c307fc54f93ac8acbd46455aabd1aa23cab368f9354fa0a5479fec307f4494aab5eb04136ab15e998885793723137316a8f906345d1e8d22e7fa943ac91a1847917a1cd54a0fe7fce421d6b357c822e96ff1d6429fc1a4c62d51a8f88aad823aca1936ff11926e2ad5216319368f11e28c8f7f931246af122a36ab4c7f87fce66224434ce51e23d0f28c43e128ba5c84a2e7fa1aad7aad))))
(br 105
(br 127
(br 75
(k 7 11 0xc30ab8b8bd47586b914a21ad15889ba9e8bc057aad0a8a658a689292645cac476af55b2f1175e87cc5c5582faad122ad36c362846b14a515ab10be2ed16c368c4429586648a114a4c57a27296d3d628b0a15456317272163394c5160817ac748b9363bac447af6a2c35c888a6432491c76a27ca223e4bd98b0d8a2628698aab1725d956c311f2864686a2211b1f2867214446aac8798ac5a2fd)
(br 67
(k 7 14 0x7cad48d9fa50b2494a0a42d4a42d7a22d1758a5e41416a7b47a9428c8f99af4b18d822d1750a62a525a98af42ee5a868a59ca62b17e848489858f73f0ef3111f150f68aabc48531529173591ebb0fd1b5164c56a9b6aae44c88509b28d7a7d192b51f2998d897aa2c93e5fa0ab5a93228af98ba242a67e7c93252d3f11af95aa6e22c51762d49fb1498ac4574faa58884c4f6ab0bb4e64698ac5fad1)
(k 8 13 0x18af91a33f12d515354e48315a889fa6aa6ece671063f45e9326a95d37370ad5d8abc8c4f5faf935c5c142c97e85ebf4d55c8b127499059d574c963239cbf5a235444a46bd569dc2edaa116d542d7a0a152ad48d9fac31fa22c9950b25ea16b112367e8992d622c92f4406367e8ab26e9b17681a2622c3629290f7052367ec747e8818e91594a0ac3112988578a8fd2251561af409894516a330c45cbcfd2b8b5a2c9b23aab2367eb0ccea50ea82a2a5083a8f6912869280861944bd98b55728f)))
(k 8 14 0x1d23e636202b52e5aa0d55c96c7c87eae5aa8b978ed1fa16329475d30510a7ebe44056a41572d5559050a91f2858d9594c4a53e5fa1f3016ac3d8617274a942c4c94597655d5c5297261874d3d56670b132516294c32e5772f1aa2e60a7cbae2ea70ed1eac93564604c9bc8f1ed2e30cd13b4af3f04c9ab234a6ae3b4eb17a4ca8c758c926647572b830d1275a8ca29722e5aa7ba39de16132569ac831da7b0e94c8d53a5115a8e9619da8f1062f4c324a88aad1f2b1f2889aa2f55a0f705749de4e0ab30d2ee90b934672569aa415d2978a51ac749dc629d25f51cfcf90d55c864956f92b58a3542ad730574bae2e494fd0b93d94755ba411e7b13547aad720eeab74b561eaf))
(br 97
(br 123
(br 83
(k 7 14 0xe9354abad679a367f06762982749e6ff086a527f9ec4a6be7fa6c4d64aab608ab1564c5731d262ff7e89a9ecab6a89ad4e3626a94b45e70f03a4c54697a304e931502f39a84690f2bd4af39485c95698bf49898af312e9f89155ba43e8e940956c18e88d93194b45da25c3a4c5408c54e9573f1533dabe231923645c9cbfdfa1fb356091b23a8bbf44b8f711222f312a3f5114ebe58ac9)
(br 92
(k 8 11 0x1da918bd354ed9faac305da2a460a6daab51370f13646ce923a85b5494a3a76b04305370f1fa74aae51c8c529d222444a449b6a9472d559253a493b0449d4a0898ecc55240d36d55a9fc0ef234b5195e886ca485a331d3b58222d0b21625aff4590d559dc1ff3176898aae3a4652d5ea6dfa48c96ac496ca49189b96af48588552d562f45ecb53645c75d20ff2f64242e3b37263190714f65222c9b8ec3de697)
(br 98
(k 8 12 0xa920644481548a951875246994dad4749e6888a33cdf22265a918f9444f34182dcfd034daac91881274458f68db25523ccc91e692be44087b8684c8f74b4ec456a3cce920485a46bd1fac910d5f5259fc4448e4a1fcbd889faf955a1c8697a55931262f911f3fd06c92f47c97a40aadfa25a8123a5ebfc4697a8eaadd20f62f53632537434be1372d7faa44c88b2f936b50f6ab88a5c74a22156e93cca592d52d57111e6c91fa74a5eb62ac4b9922acf6fd28e463f43253a55bcc64a8df2af)
(k 8 13 0x4fcc116a558fd4b8ab60c748d8972aca52c5fa16b1d60bfc918235632311ac111a8ca96522349b8ca4dd231950e57ad442cbe19516970a557aae222adaa44488c652313f2265a222a91ab235a9fc5297a4652d1625a9948ca5a579492d869350f629ca4474ea4857b2308d1d56a27ef31d562484535ecb5fe27f192969fcb49fc8d56974dba44e81ed3aa90f65293560abe3226ca51da4a5e6a91e654a1caf8788ca223a4fd1ddff431fe58bcc9f8811d21d5faff3b9ec4c5da3f5d23fe221fea913a7fa95e68b03abf66a3a6523fdda1ff2913a87888a3ca4295032d21f1979a6d2ed1))))
(br 127
(br 83
(k 8 15 0xa1a2222351749351e688d4488b1543a5a5c748c508d6299e230313526cfd4ba6644426cab4bba67e292294c1749a2fd818a526c52bf5764fc9ca7ebb1397ec0ece081a7ebd9ac441dd2e1468d136972ae7eb10bb26d2e55b04999764e52b8dc04444fd11aa98191b3f8952657652c4bdd33f4bb44be4ccc111a26a94d3c7b2ec9b4b8bb47956e9074cfd2e45d3f5d91f252e91772f81b46a3050f3305364bd1b3cd52253393ccc1a888eb05514e5fa26490a627cc6cf33f42ee624ac3da6d2f1162b24404f626a7b0f61a263558634dd0d822863da57016a9e61a27acd44bd2b4b92220b3f6893560d24f90d52f4b15c8b168cc5fa1821314498cfe6123a829357ca521f2c5908c5346628508d98aa6370f)
(br 75
(br 116
(k 8 11 0x24298c4490cd47aaba26d7a2361b2923e959168582f91f3f11747c0c1131d9fc2d573713909b909398e9fb575d845a3e9b23e2729adde167723a2f4a3908589a3394c5fa5fa59551552fce50d09b5ec8429e9b3a8b1344bf1d9fc8c5ed36136559fd6f9f89b09b94c7c93a587107a9d4955897afd1293a97ac50f3588909a4815e8bd0b67aac4ea9b5dcb48fa2e17c9b81a7e1265b0d13a9ec49a2caba7e0fa691d4fe55d038fa6ce2206ab47e6f05)
(k 8 13 0x649d42ba3b2917626b2d3267e87bcc388919933940962fd25a7c8fd9a850cb2a51f63ac117a4a4bd2471d9c91d3b4828713d63b431db3542c436524360a286a58e9294c52d76a6d8223a90ad5051370f7993122e5e832af5361570b3bd440ee47d2d161568baec8f9173b91f4ba8cb44582c91eb19cc141567f2634747c3dfab911d2ec2ad36c10fa869358f91f9c8bb98bf646262f3156474ed2948d4db0498bf61e1f4589525d99486b049fbcc9ac44a1a3e47e46fd82b448197a202bb4c891d4531262bd091a8b2448e62f97e88f156475325f055cc4be264abaab24859362ae7f55cdc2eea22acbb52c9b2fcb622c5))
(k 8 13 0x8d11b3fa025886760aac3063a2c652475f2b50b130516518712c4c15db2407533a6cf2183371aa5da6a7e9bc52a0e0a5449c9833522a5453560bd421e7f4d5833742c9ca0a182f5339398bbf5564a440d4443dab012526acc476a0a21ea5d463a9a84dcdd0b94b056ab91ea5d8c111a85a8c9f9fc294c146c0e6e44480cd485ca51713952ce27a9772d10b519164d607375a9170b128e7e609c460a7f3782ba41e53664822546222c95dc5c236628a8fd7c99d561e674aed014c44b5175d93781c456ac51825292a0ef3f1832d4493f3044d53f969379c90ba5a3d6a0ee1c53747b044796f4cd513bcfe0a11774a2422546c91e67e88ba25d28308e993514467e7ca2a8f6288ba6e3a4c11fb233baac27ee9419334fd4b3bc15a2af)))
(k 7 12 0x2ad37162328b1408894e956d10f65593628e9b11c7e8e28f45ae48d97646c94aedea172bb46e0a146c924eab11ea59ea8caee2e262a5aad1b2366387a9c2ed928789fc140a5a5a0c978c88f5a9190ff2d55c5c8c8d523e0b277483db24297115a841cfd9209d93b25f3451f32909f9f317409194b52788aad8aaf)))
(br 93
(k 8 13 0x1aa8c8d582c5c648bd324d5918ad4a4b92acd5049a0d82569ab570ef2f10e3252624a6aae4c555a3e2eaf08aa6a94a34f97a8b93460a474d50f97ab2447a3a6aa5f198b85cc8c5cc149488729d8ac91057c8e93147aa0a315928f9f9291f2ab0ab28646b93a4ef270c9539560a146b251e23c08da5bacf947b242351d449d67caad8a11d559ab195cc5d5e3b42d4ed9fa3c649295a87ec157225a91ad5d22a288b2488ad58a1353f49b46c8c91a7f0568a1c11d7a93526dd2b53b42fb467e3a43f6ae3f696f511a4d9fa8287e97e96d145a5c3a4d1828a923696a7192262c59684bb449abd4c591c5dfef3)
(br 139
(k 7 12 0xf311960a4a79b241514d449ce51f0558825a9ca6a8f82a355613a6ac157ae91d22addad1047c2d56588ab1d3055e88b2d48ca848c8b0c2ca9143193791931a0c4a93d48942284ee2168cbb53547aadaab9252465294686094223d034b8e828672a33ccc17c8971e6ab5e80caa19ca8c28672296a2a730b139a2be5062a539129469f34b47bcd92c5)
(k 8 12 0x1aaa11da6a8f6b50a362b242e57a494c128484b15926ac8c628775e92e2646aa1d421aa6f1359f8ee875a83d8574da64c564c2c628c59688f4a4c564bcc3b64a5681de8e539ec92a4c438eeab60855a5ebd748284a93d92655ae5aa3a49aa3a22e52c517a5893529719232a96aae5e70f0f93556a648355dab91aae9315563e45cbb4c93564611e4f050d5e4aa19111853996a322b4d517ae99ba2c156d55c97a649de160d54a686a5cb5193046488b55b1448e423b6528cae5e6f7))))))))
(br 83
(br 117
(br 143
(br 105
(k 7 10 0x5cb546aa7c5c91180b9c44562cf18a445a2504d529492c74a0c45d2475ea13a28ce94cc4602c309f4094a355294aa42475620f5a0a64d52c44fa95d20a590b0c94a8ab10d114552c658628a9f5aba622f3)
(br 115
(k 7 11 0xb10a394bb451b544a458c45e63044a88d58ca488a1a8ea6488c249aa528b84ecd54388bdc0f29d2aa8d28b1950e22f361b4414660ce5257c84cb0cbda08f711a2e57aa39a8a315f0f699a5aec434ee95b0e23012867987c9417ba642f5f31b1f27bbcd86c5)
(k 8 13 0xd551c5c51bfc0f546a8d62cf10131506518e93548711aa38b8999ec3a57a830d52f672a37f8c5798f91d2bd0ff74b547a91174bcd76276a33cc8e9eb3d0a19cca3889ea446034b67ad41aa949dde616a730c17a92974a0c8ea53031622d4468f23d91d39ac5a217a792843566294a35d2f36783cc74ed0c57c9db1b1ea404f53cb04d50792528d68c449e894bb5111631d68898d3535505eaf361c3c6a88894a6aaede61daad1da3d63aa311d68bcc28aad28e031135440a52406221eaa58e9aac167862bcc9d0e9819ee86ca4425d279c748793a8ba523a63aa53544b8a525dd280c4421ef368bb48ba3626ea343c7bb144d51d87b45e66a89743caea1aa2bdd0188886c752908f81cd446de71174a358719)))
(br 149
(br 104
(k 7 12 0x58bfcf31a6237173b43fd3294c461ec308d983212c5fe9d8f71ef1b163111fe25586c1948938b88096d888ff8e8b186b0d3279b9c8d87988911222f3738f3446321110f2ed3d9870f14b19232e76084a9ec9aa22811e68d2956a39d1b1ce1ed6b1116a73bcd62cf)
(k 8 15 0x1ceb70c16193339c244dec35bc1443d055b90561bb469882a156e56ac416ee77b8a12d49db9dfe1365bb0529464619a6266855bc860ad516a11b4d879862dc5bca48ea65ce45ce711a7bbce32c5013d3c9ef535b8485327961c3df20c187b0c132d39f8a10de3f9f48f1870daf9ee34c2cb0e1eb78285aa5469a1ef922224cd35b8bd575823048f61c159e23652e22b50a6c84a0a9af75b879222956789522252e9a7961c3c5d97a444c16783d9cca0abe935b85054d87c443cb042ecfa4e94d46add87057f86797b432827c9214c9215e90d10f399874382adc7c97a2f60ac11323dd7b25132678cf4a8ff2750d82c45cf0110f12926642d35b8a6c6c23446ac47987c5d860f95ac948ca1e86b04819a6b767861c5c948c33e4b19bb3de6f5))
(br 155
(br 116
(br 127
(k 7 9 0x141283051626a858cf5870d21b2908da6a6a8693d13f52d5161cd60b1719e558732aca12356e314689353ba3587210509cd6e2dd5611aab618c120ac3448bd314c315650ade7a2ac1758a1fc7746b0da31d)
(k 8 12 0x1eed510f5b83ba32911e48c8ee8d61c1416b82af4d54185ec1546698474e628c234fed36ac24a091b031398ea061ab1999c156e236146d35791947c24468fe0baab2328d47c0c5491a28c46a3d1b9a87f08d47d454a23c47a356f0561c5c819ee0b7545867f2325ba3d038b846c0c770ba3c96a46a2c15abda0a3a589cc0ad5ba66821eb414a51a204458e6b78e845ad5aa47562d387bcc16f0f03c9cd6e34e37098e88e96246adc46a3215ab1698a30b1458eed31cd6f098b8469825885ec74b13991d35494ac48d45c3de64745b8b111ac39ac5c5891d2c4e61bc1bd52608ed872717a0a354cf56261c6c8b9e66086f234c1182a561c660acf))
(k 8 14 0x7bc745ba6a7bb9c2dc5bc748eb0e1e40cf71ef0f46bcc4156e1aca33b42456e60c158626c852b5621ef291335b86f1dd870511982c5c41586ff6a846ca37bc7427a51d356eff2365b8b7948ff4cb9d8b0d07bbb41032581c5d8646d9e0a52366a8e9631b3dc2963223caca6461bb64b03738b1186c17f90f264cf21e3b606c3052c0d1e22e81b0e1e23a609870f67c65e6d1046c3d6e46d9e0da5ea1a5bc9d0f46d8621ec324230e0a414b5c861eb720a304b7878bd1468d48461c1636cf7c88c8f9264bd92c0dce50c50e0ab730c519055bc542ddf22dcc382c85ff0115616aa340c87b4d6e11e608c1558f7485330f236f916e43cab92a37176191d3e430d820d3a6be56f0f24a0815091aa35bc5d9e1463f91e0fe8ca3d871733c2668216f218e94b4851a1833d0a160c85f210e4a959534f317077036192758c3de6f5))
(br 161
(br 135
(k 8 12 0x8e91ae709ec74619ef3540bcc618512adce4459e12a90aacb97991d222222f74cb9ccf186314b930d0230d32f309f7999e3cd56ed92b446a858c9dfe19e5b9e4b18e890b45da4860b0d24e3dc4c97b2526b21738c303dab54d67986951255b93561bde22254f70c1678735b987217c86096f2113d6096f2782c0412149516484f6d5798558ab6ac440f27393bfc1ce4f0508d172794584fa3a793983c903412343bc7556f35b84c63aff4148e91d7f93148498a3ab16abcd9ee9)
(k 8 12 0x15674c1480a0a07b41957114151d8cc0ca5a320c34fc041869f2dba60a20b0d20b015587493d81a03190bd30c55b04da2f4c14187318647186970e64093a8374c159f270b788a1a30c46d275b91b61c060a20ab713f949e62e60ac38cbdc475d24a48dc0449e228dba56a187290c12dc0bd2c9de22c3938cf30c9faae37010c38688b4fe3a8d85b106cf23aa588914d1a27c8d4192ec393ba60aff21233e063dc6798b038c8928c5162d194c0c76a3a445ee82c6e1a3fc8889ecd5118cc0e02e7))
(br 122
(k 6 8 0x16e2de3a7cc9c31474b0cf32de8221ac31294d5d2cf8cc5c588e91d258ade3a4c4c12631b7c892a62ab2e498c6de70f)
(br 116
(k 8 13 0xd3414619a667861cf4d3186588c32c67a30512cf868619a69f4fc1cc836088d29586cf8cc9c4fd8624eb513f61c6622f724a868f34949ec268221ac308d61bcc27a8ea958630dab098c82e9260f2bd172479766a1fd4a16261c9ca967823e9620557335bcf48e9336a88eb059e11f334fd3561c660b17068b0d1a45d1b9e849d6f1124e94c356a4cc2ecc344c9c8e823e6ac32de2e8d89327e5862e4fb0e4f3d82bfc47a3644498bfd055b8ff0cecf41815ab798a7aff08bade7b05498093204ce8dac4b79ec15a62ce24c8eade2e4853f3d16e5e839ade3a4f9ab2509f5e88db4d62172d36a8c52f4b746cc5e70f)
(k 7 11 0x42473bdc132e727de70f1ce8b8468a14f88f8e846d1623172770f79835a62c37b88b8e72771d2768d87bcd8b190d5878d58b888b0c5191146d86e77b861b048ba4e45e66b712187a2e4ce4ed521e738b76998699c6e0a10560a2249daa531298ba664164e8f10539c82a42a5c3d264166661addff0d)))))))
(br 121
(br 122
(br 135
(br 173
(k 7 9 0x4d93ce9136b10e9485567f1924f874a963a23aa5589f27326e0f71d7fb3c9b9723e48e9f29f8d9413e474c7556d310639842a4e3611a6291d235d33310a3988d7498b371f25888a99d1b31558e908e2f8fb3103ca94b198bf464c64f6c7)
(k 8 13 0x58b1c30e6634e7a34c54a96c398c6c649724947fcc56e294953a44c5fab163a2c8aa7a0a1a0c564a11a748f962b1c7cb4e6610ef99a8f93a4c334c4a9d2588952c4e946b1e62ab18e4c439a94548e690be46394b2a4c13188f4c4a64c4f930476c38d85ca94c914a588b7cec2fa149d9cd3ec70b12351d528c9609217cadc3a56e47481324f92c482cf45860d04a6a3474c74f91fa46858bf48d509d262b1c4754a2dca5326624f51b475217cb4c6991a34c7f478f962b0d563e4b12a4338c62147f254794fa06c34dcdc29a3e67a588c390cdc8ea9a3a52152962b94d8f9536371f))
(br 105
(k 7 11 0x1091218492b81b3c4c54a4c450a9636234c93e44d632a5848a5325413e62a3250311631d4b3594531d2995c2463a571567cbc8d956a0a560ee63a348da7c8dbe4678ab4fcdc469f32b84a072726225ea532632504529926b04d663570d755528c90a53c92ac3a6c6c9e9d2bb14a4a8a574a6e071f)
(br 100
(k 8 12 0x1272bf1b4941b48d8d897a358f152361fd565d96e2568db0cbb8f9194a59f03095294c514a4ba343e69ebb8b89ba56f9163275b86d1f45191749d6249ca0a9b150ba9797a358e1164b95e63cac8ccbc95c9d9f0902ed469a988a50b79595fa6cc6364c62e314979b43191624f418bcf49ca9253d1fa0a628d8abfc33e4e2969bb1e36146cf050b058e67cbe3222458a94609f458a84c50c3529ae2e2ed034e467ca494a7697c663efd)
(k 8 13 0x46d0318222f1b7ca8c7c94a14afd58b1c45a12cf090c258e0b724258b1e571d455fe31c7faec11a3f562ff63cac4d60652ce9638a110e3cb14b72648d5dd3e2e25cc506b14ae9316067f13581bfc3e6363a606b718a7e85691b212c4e984b1e6eab14d84a3681852dff1d6090349df229447ca18bbe57622c959174b40c9b93793c259eb50ab638fd4d460c75862d53567856e2e2de3ebb23e224978bb0c25e6a285fac7053d5afd94a3acf46897b1ccf40c6798652cc31872f7eca430c50b1e5e74c754b19))))
(br 116
(br 105
(k 8 13 0xc767cbc2949f355768dc9c528ab46e631725e93c142e62a30d314551952c0c163054a4939a31d4654a28494ac62a4745b98e8d17263a3655ac446c28a2cab5cb56630f011a408e6235866b63c265e21c7310e6793e9b23a11546a3a7928e7398aae1f5b23a2c57208b5b88b5c91755c754a4660627d1d09f4756e5aa948191e2ad3e0fb1b67b0e222c4d508d2ad8e61a24970aeb55115344fc761e52c9ec6e2ea52b613d58a2e760e6476e2b18db3e133720a14a5c98e7608d88a06c316a5c90361a9636234b123a81132469630311a2e4de40c146196233d322d51a4fc448c96a87a0a30e06a54d8529864fc44354b9102a5a6c15771f)
(br 135
(k 8 13 0x5c8f2bd2c44da342e49b8ec544d91511d7f91d5cd0c345193996a474f246cdd160cf31131a78739ba871d55a9423b294d8204a58e97a792d5162f45286f4894f4dd031d55b042f632466362c4d51313caf45e8f2c517b190be4b94f8aa35161414ec8d57c648c972274895792e2e4f222aaf46d0cf631446a4556c71061e48d8d847686ff13d277196aa52286832358eaf3d8588f246adc8ec64988a5274c73563a7fd0d164742c48d98a3b2946ca1bfd36cf)
(k 8 14 0x67c742c59f0914346dfe2dc50d2e60b0e2e1fc3ba66ff11a628ff27e22f714a5e91a62c0c2628d6187325e12c70ff81ade6eab093c251152890a3eff5dad410645d7ac311b618a5b0d8e31d0645cf755cc47ba4e46c55bdcaf61976a525c276c79392ecf88827d4ab702962eaba78978fb0e060ab8bb0c8a94ab723a47461cd51a15e61275aa156734c4ada5d7ac708d6394b4b8d54764e354bd8db3e131911b08b57986c79780cf45d0e671d26b1b7f8c746c7f99e618f65dd0e4e40cc12ac30e4e47582b711d2e48db0d82c724e4751626a46b0c46a2e36cf9b92740c1aa7fa6e6693a36cf24e26e668188d1be36c314a2768717252d34f2264a55086aac2a4c543fcda2054a6ad34de294d54baee3f05)))
(br 104
(br 143
(k 7 12 0xa50f25ab043c96a73182a314628c9743d36cf1035184293aa57b95b4ad2e4dc95a369ba349584294ab78d9bc4da56978288ea629b2631b8791b28a276baf71ee8dc150f73b0c25c30c8798a3632474b91728eb048e972475826f25e0abb0a2c15865c85da5641511476b6c34b814586ed10f445868d12b46d865cac6622429b23b0311a2356311039d1461c6c42a42b9a6c154ad3)
(br 149
(k 8 13 0x8ec0c5c8b9222b1528b912182a22a573b4c489721ee912f8912e4e729f1d6091d2c458a3b0545c4651d4860a88b9cf752adc58847583054884c5a6b15c8d3056ac51d69c24588d39791a464d349e3b0552b1c4664e4662e40dce16f278291714a34d630911d73a4f05af8fd15673c442f9275bc169e09784b1d05206e71054494a3f662d397b0c1e521558a55a8b5284ab4745363aa58292740c4b96781d0452982536062066725cbe5bc15864451d48452849956c111aa5b38ed0591ad4a8d07349bf6aa4752150c158eff109445035a8c31871173894c0c61c46322dc4ba068da4ea526c819164bbfc2fb0c5296761b1e0acf)
(k 8 14 0x10f639a6738d339d0f61a245d843d3a4aaad8622eab0915b986d376863aac97a2ed339c505fa8ec3d633116263839c256a46cb1445037389130c9b87b3c31d2643d5607b97d6d86236c318e1465f5b90f085879fa27ca5c3c5194b46cf34f8897d868d1ee18727236f71872f7ebb6620855c893975868ec141ce979ad726188796b433163a816088121c4756e205829126c26e7925dda2048dbb53a31d2740d0f21f1b46b0d9e12639c6c7390f11b1b4bee68b1ce30d2a49e0aab127829ee83095879317ba6c9da3620d294764e31d1b97863d2e2e6b0e78d8d3978f731e2e4ed1d15d476533187d6c43d5643d3630c8ea2c73986ab47830def11574ed4766223ac150cdc8790343c94bdd6e25ef743d8613b0f40d9e4eca125c234f70f12aab63d0d4b19)))
(k 7 11 0x61b2439cd361839def11468e75e8f764cc421f1d5b91d73b04445a646dce25e4c67aff64c5439c64cc5365789b2365d91b7bb9c2634d1033d4a828cc53ac961be46193544430e6a246535d0c77ba231d468b9186795e830cbe0f6c38fc0d0f1865ec45924d49892284a349892f40af484b262a18e5056e27a9aae5ce4f52f156f78ea058319))))
(br 129
(br 103
(k 7 11 0x25ee75ec2460a1e4d5118c9ce444e755a9434e368f91910d88b9cd395b0c47e0a2dcb18491f438559ff051571d2320ab939ff2b82add224148d1831921e82a3255add4a2a48dc14a5a3a2ad1b82c64476321fefd46e0b1f2222a5ce2a60a44488c16332b61b44304a33f59229697c75a63251d8c88c9176498669d2e3e232324d32f987291825bbfe56f5)
(br 105
(k 8 13 0x1253a424ac368899236f98081315299d5614b4141636c374c5c465fa314b92b46898a9923e4a4548ac365ee71113a52f9d8ed3e5564449b618d11870115627b598dba62e404e90a56888a94b3b2add311058c6d8652bb461897c6deaf95b888c348d846c44ed9884796e4cb0e2a52b449a9f230e223e511478f95bc05cf371f282a2261882932c3978ed3e4b113f68c144356282c3c2e49da9449b0da23e5eb2f5b9292c5051365c87111a8f2ac9961b145b936474b1415723b51d4449891e5bca45bc144762a996191d4448dc154ad10445868f2dd564cc05cf2b1da828bb8b89894aed1a25c8d152c156e23c749329b1057e96f2b22e16ed182aec50451a68a59485296ed182c6d871f)
(br 115
(k 8 13 0x88b0c94a3a4c57b3d26a888c14ae3af7143949511465bca5052a2ed2c67e3b6622e497a86ff08d4ab0c2ddfe26586c912e2de631d25e26c56492a5656c39f853d1ac326e631162c342968614a76ab572222ff62852a0b1960882a22732e4a53fc28e7e9b1fe1b5362447b2ac468da9b989824154b430ab9fa5e4d931305722ac9d8e7055284fe37050919482e9632998c344c8f24fe0b1d20a5890552c45ff2b5b92f4644dc9424a8f5585b2b2828ee3613282c6c94a2276c95373711e609110d68ac753211a76a5486ac65246c8cc44c10c1294e6b782cad86d111a5e8bd276c11199dadc55aed4a0a597aec8ca5e4d64abd8488c85dbf62ea5286929fa5b946bd5c88f4bc1f3254c982479354451751886aee5f4f22223e9e878bd97cad8701)
(k 8 14 0x4da374f88a2e0b73051b8f89b86b460a14b88c35190c135a36f56488ca03113049ba2ee9558f70f72f46cfd20a1fa2665e5b93751b258b0d1119b8b107b949fa4c6232b8791114d5ba367ec7c3f6d20f6b70e2fd9f9416096707b46ade9b2b82b449a9fa8d81334112b4d95bf4536572f8792f129868536a31f4688d62a8cc107d4c8a32c51ab714612f292665e58bf592f50670c6358c53f87aa34cf179b91b16e3585466a46c5d57371416094b26c52aee9b1f82ba5fec3))))
(br 105
(br 135
(br 141
(k 7 12 0x404f520b5b294739aa223013d587310e980b3c2632f7abe43d54a7c917988c3163311d2a51d2cf05bcbdeaf99b873cc63e4beb630cc933c242997abe49899f1f1f23e6122035f989eb2b1f2344e98e86aae4c533e123e5eb5bc09cc4bdaa828f9628ed14a61c15a223ab1084b3ca5589730574821daab9808294f3310b797be5ea85105809ea10a97bd5f2a9)
(k 8 13 0x11721cb733c7396f4f21a2dccf749eb5b1727a9d22e4c34785cc04f51aaa7ba4a620ad143482ba4f5adaac30c7e9d2ab33a6c80814d0e0a6875cc05aa1aab91f2c51055c98a8521a1aab93167a8294c809ea677e81aafdadc34679f2f59787eb4467c0490bd56e14a4555b5584f9628fa956f0522a9e9122de02d5039cbc67588a5474b1404f55bb3dd33b12958836ac5aa8298a21214aed88c14fd688739f2889e4619ce7c87cb0daa952222bc4eb0cb96ac16022ddeb2b))
(k 7 10 0x2571746d1d22eb11025b93b476362062ed5095ce51f6aa37051318d88ea04993263e7cb141868aa231f08f18652ade5614b3b4263f1b82b442995a7e8a5b0e222bc4fd0243ae5aa276af1aab919ec3519350b7848a32dd72d5187114163f01))
(br 115
(br 97
(k 8 14 0x58bf5051da2260b1b2668d82ec979fc461a10d3fc6c94a3aa0a22a8a1e9717b317e8889ec444f71903ba151b1b7b8ff2ec3f52b2b46df2c5046a8e3e7f91108d2762247e0a6b2228c84ed163e7b7b91d25e60c3c2873f57852d753187c4452d3f4ce2227f676096e2dc76b04949ff1187c165613a18dda18cfe4e48eaa476a3a7395bfc2a51516e879ce56212a2cf4a2bb63e5654586c144d53d5163e8685bd4c46c5e62f78db448f8264a52f5823dd0c98a2a47cff609ae9650cf7558454f940865225fe5cc7d76182889fa9712a294fd264d6445feaf12f4c8ab2e58220b458f9117faec3f54a5ea0a1054ec44992dc2f52ec1a9a1a304aea0b117fc3e5701)
(k 8 12 0x1ef311365c9fec5095ccc9350c30686738294324c5b8a1bb582737fb44425a2a31212631b6a88f8b98dbf4264ad1154c9f25e9ce364bc7913231a5488a1e664461aff628304e644abc6a92f8a92f88bfc7e9020a68d0daad3f5aa2f4a0a2a448ad3f54ad5848468a53057b6117a2db1125ed546a24ad7f828dfad55cc7c2ac1fa738fd144ee3ed5528d51827c94b45578569faa515e4163ed55c9050b782c84415ab0d1334fe0b117fcae02bb))
(br 123
(k 8 15 0x2e4ff20a85136529017f91d3f49ca96ff7aaac16ea5306963a474bf4749fa29582838e9370852dd4a2bcf74b10e8b8c1296968388943286c11a2b71a27a88cb1c7fb46867b16e609f2466227fa6e1e10ac11825294518e1edfe8d8f8b7444a2a361ad1286294889eca1b5441897c9d19358a51e47ba1b0696183190c1a59531f4dc060a1114761a8c9ec5188e8ff8f9edfa434ff45d82f5648434ff45d82f51aa46582a7c043d8fd4450ac511145e324ddfee955817da331294c53b450d4a7f94d889f24d5113b5316891f163317a8f96294309b809eb4d14f7f9438bcc51b0f085608a693d5146f6094b1f435a2136a54346089b7ccdc609417c854a6e9b1f14a1834b49cf34380c1462860c34c53a5361326a89b57d830d314e99b90d1f2c52227fba6b6ab08bc35199894d7c917262531fa8b9ff5b7ab2636c3)
(br 97
(br 141
(k 7 10 0x4e89d4aa7b012b6294c1a1ba42391e5b8fd57c42abe46ade3e53ca92575f1574313a16d1ab7808639bcab2347123a4fe7a295fa4fd1a5b74c14a58fe5192f28cb113158d7c94a634b7ab2450c1ce9654cae024c43e66a3e64298cadeb0f)
(br 149
(k 8 12 0x2427aa0341093d9da218e3cd2e03112222c63a8b847c5deafd10d889fa2ed6e4e52f22ea892f60962fd7ab249092a588989332f262fd7a90d1332f1da3066aa0a62fd2daaeaaa2c54b98c45a22d22369b2f222356825351a950c5304b7a695d07b23e974d889e6030f0b19c8d59082f583270bb31e969997c29aa55dadc6a99e6094312e39a968f4369b0f8089f94d93c449f8991bc4caae4ec13f431cbb25d3560a2252d334fdfa5f18223622292a0cfdfb0f0fe3988d5dadda305)
(k 7 13 0x79688609e60343079688951a29e9e6027a9ec5892a9b18231cbb1768d0bb46c35a2354c128c6a946529826b1eca696e235a2bb1769ba3e1830f31e2a9b8088d56c9fa6c4db1cbb1365798e4dc4dc7cde2ed0751176b774c143592a1ed4612a97aec3da8e3e47c87cbcc123e87bf5eac9136316227e8c11ccc7a19371e453515a1a9f0524217b4382b060226cfd7a82f43d8ce8dad91da1b1dd2ab)))
(k 6 11 0x4047eb24298a54982968343485058092152dea24c225275b28248d0dd2ab12782a3e2342dcbd82a8e0216c2352639a9e47505a1aadd2cf2027a9d2648518d199c7c142993560268cae0abb))))))))
(br 77
(br 116
(br 123
(k 8 13 0x42c94a8217b1f96896d0e1eff11196a3250e1ef30b548d0f8888ca2c9f4fc92c3e1643d237f8919295354187bfe5623a92c2c92957112232d2828184bc7e2323129388eb9291d1d7255cc3c6091111b29989d614a60d3d2b8ec65e6b71aa3fc7fc8d56c711d959e62ae364ad1b08d9a8f53ae525ea3b0b8c896bfc7fbcc92c2c94a172b87847556475432508d29582444ff42d6e25ca12352b58b4646cf080a963624b0b092c0e9f1b23681c7c4ce2212eff16f4f496168d8a0a52ff4463f4b5a91119eab47c548cf55c6e5a2169f216cf2525586094b0b378c740d1b10d4a52f0b2f91b1530b67d3c94a3a23479a0c9788c7e3217c7f1322d57a9f0d54b885bd51acf11a26a8d7e84fa3636ff22281a525c98e405aa14946c75017fc7e46c3)
(br 127
(br 99
(k 7 10 0x52433a5456e82849a32b15b5263a475a25be1343132264bd84c0467a0a53e461334312644686951325ec05571b04cc759e2dd2e266cf16e0eaa167cae0a20284af4d5202255a3050838e99e1f5014091d1b420e3acf4ca8646bb0c12f48e9825ecac5ec6d562ac6788d60c7c8fc6c25d723056f2b8285d95699094d249546b0455860a369250d0680af45e87582ae646c3)
(br 103
(k 8 11 0x80c6c3ce9241c746196eab18622cc395a5c758a7a2c60baeae157759468d4384fd474f1a223ad14263e177011dcbeae25da2e9f574b8a7942a33ac34509409622927d8eaec47da227e7d1d4712ae2f47d9fc069e975bc8c2568fabe661832b759578d82c5531b11b4cd771f4384263e0a757a7c8c3ccc39f9d72b4b85d9d72b09e256eb3890733266848bb68c8d6f0503893c68a5d6e046ac5164753224705445312931d689dc4c51d68a5c0e72d4753299905444a4a631d68ade870f)
(br 97
(k 8 12 0x5d9468f25a7f2068da5a25b1b5aa0a23505405439199c81896c6cfe42d332971b40d6a23f0323f5782a467718251949818a53043069e8fa46a308352aec8fc0e0a13c1c50199a9640646a312b4c4da528831f646bb40d6ab704fe87298584d54b82c0e3e2d45963a88cb438c14215213a90150cbe25abb47d6f4b08897d6a1c60b039582fadc1fb778583a9170baba7f4325aab95b10d3a97abb1297ec2e9621abb172a4c2e7e436074f2961c6ae25282a5482d24b981c7e4697)
(k 8 11 0x23f23091a1e3eb513e14ab51bd2343c1431a069711d6092b47d2e3049712f119684bcac176a5286c199c742ee6625e071f828a325c47e92adaec4163f039192d0e25cc7460d3e1eb7031d1c978790f31446956c13463a25e522e452e22b5284799dc3cd7a97958bd44529203411015a92f2d8f9052d41c5622d57a9716a4052d48d0e1e72d11d2c4d5afaaf234bc7d7643c2f90f38c74265568296b292821c44bae50184c8c5052e12e5dc264623b410b9afccc5cc260a21293878446b67120aa0a23015acad6eeb))))
(br 135
(k 7 16 0x3b925a7aac8e9253466229422e2ac1a7ca425cc11826f8f915a7ae4558ab4ae0a858b94a5e642c20238a2cb54957a9d24a404eeab434495e682ae4ada0b2b5bbacc71564f9723458e4fc759dc9f79b4c958f5a190e4252e11da1d94849257ac8c24b53a19cd6e475054244455ac769886a52970b18ea3694c7c236bd3b8d14bd0c86a5226525a1addd62dc98c6c68a4a1cc4c8e6b1aeca5e6cf)
(k 8 13 0x85bac8c9191624fb4e2225c5c9bc4a96a5cb4e0af318252a5a20e329192e25c52c648a9764bc8e2224af51417ac8c4c68294c66060bb9fa07290bb5298211ec34bd145066661ae60ab731c828772136724a80adc92838ac612525011ab255b86aa84d1a1d1e4648d01046af441a92b191c263e11d91a5c51d6230e3ed30b195a322366ad3e470929e8d869d9c84d1c9fa5c5155e75ade562664b9295bc744392ec38fc15e62367714f6190184a5c3d4e24250680adc94a3a91a021f4d130c4a52361a5c3463ab7a18bb0a51bc756188384a5c4252e5dade57050bb30cee28d235b92e25d2a16f1d3d52b41c645b97626b677586a87e9968ac328b094b8831d65da1cb7212978c8af344514875d814a3b479aa2c61b3f4bb0c4e8b16aa570982c7e16cf))))
(br 122
(br 123
(k 8 14 0xea4ca52284ab43e56b714d50e1e55bfc8d84c9831b87860c0c5cc8e3e2944ba8c3f91b4fa648e8fa86b044f8fd2de1e14617d6f3f9484fad48dc3d334385816e518e32d4bc2c94c6c2c5fa4c9358dc3c7e96e8d84b962b7162fd3a88d405332312e1323ec75833705ba36460c6b73044f96e995ac7dfec313743e3a4658623258bf4ad0b129899294b130e86c1232a32de464642dd072d125345295bc8c508fd5895a264b1608c10e6b1478b13048b142c751cdc9682dda32991925878c32b4c115b298cd0e16cf)
(br 127
(br 97
(k 8 13 0x10334c5bb248789bc751543de626280c3c4c94a778d8c705cc8d2e294b963bf43b823a46a54b887a94ab63b06967911dab96e47e361ac9b90f4b9e5e7211326389909791ca487d05fa1232432d4ba945aa6459e5a86b258215c7722a87a429779a544092a3c91286a7a4751b5a886b1c94c2c63c6d9211ab727e97918d30ab9c592b714b81a5c14b4b2531b698712529564b1e3e0e225d034d1a61c56a2dd9248d4b23b0b40d2f390974ce3af30991331d5a90b4351d64b066ea31e68d8b58f8b50cf0fa1a6e43d9e23a71256a1a3e868a58eb0487a1a157414a646fd4b81c53a584fd3aa5c878389fb29266468d1fa7988dd8495bf4eac92c27993212f2938ad56eb1)
(k 8 12 0x1ac8e91d68c84304992d63ea31325a88ead48e9fa9768ac44b84aa34a0ac64647491ac56a64aec162772dd32304b7688c91465bc8d76097609e4325829507725c4590f68ade8647499ca5fab125296a464ba3e4746090e5ba6460963339ba8e16133a1b244de4251890a932358c749089688b988d122e3b4358c3de6cf0fd2de564cd923248ea524a52a3263f4b12e64a8e1634636c705ab24cf5191d7e83ea431d798970de68ae4b531c5a98e8d9fac933ca093e3592a1dd4690bce3ed3))
(br 103
(br 121
(k 6 8 0x253091930b0790eb91ac6134722a466171f16f0f10f618ac91951c2c4851952c3d8242448612eb11a43c3c2728b23b3f85a8d6e1cc971256489729aeb3f64709032d749e4b89939c3d6337)
(k 8 15 0x3f4569822c56ea182c61ac11928e96292846d345091ab184ade6e146bb2c47cab486b063e24a7c83bd0d2591b0450d62163437c8a1ac646b787bac3052e4cd928c85bb464610d96a46b195831d2a2dd634387841adc31d82791f2529929512e304972791d25d193258ea321e28d0e48c57cb50f5b9094bac63e2b42651ec10c756850bac9720d6e87132568aca94c960a541cc9714dfa1fc7325d5a25d823ac999cc9747886a0c1fb094b9d7230997591547525879cd6eb11426091558925425923442c51a3e53927281509931516e850c161a5e7e1920fa99508a168adc3454a294fac11093f51ab1278528cac121c424d146992b7458971f28ea8492a12c963a8e6f0b))
(k 7 12 0x15d470b64bac4a8c9518c9589210b581a1c25b3f8588ec64a6cdc7cc8c8e91a4e8c13ed0606a31375044bcb6168a894cdc98c8c569834181ac56ef3137216871378e9f24de16b15b85592a43b2490be5a62c44a90ed310e254608f930502879b8ab2e42c5731f064dad0e14ac14a88eb0563374bb0c3066e3e48dab75948496a4b0b2827c94190c7d0e1731f1d6528ad3f52e60cdd62b779c3cc7))))
(br 104
(br 115
(br 121
(k 7 11 0xcf1631b19e69c4475c2c369122accf3dcb1a1c3c5893f53d43888a38ec0c5586d2b423e0687b4d723dd2325c359467ba956e46d0f6199f191ee05acfcd71d818c33accf19e9527ea791b988aea5acf75ac62208f69919446067ba949708ec0c975b9865ccfc58b3e0b2b1a661972a08f7484b194a3a474eb8585abac4e90f34c4ebdebac30b79fc762214ab512b5291d4badc25d1ec327e8eae60b1f)
(br 141
(k 8 11 0xf71ee82a7c51a0a2e5ee8f33c3b8c730ccf38843cee47bb5055cc343adda21ec727ccf7b88f2de07250cf8489528c1335986ac606132c311161b3dee21b3f454cf82cdc9f8f230d2a4c5627b93f22a6788f448cf86b0c388c327eb74c99f1d8287badc54895a185696e5f49aac8887685f46ce562224f20fe8982b0dff2b252768234993c8994a962d314a549623cb0dfe28c223313198ec37b80e642a95155b99ea30a55a8a55cb4c4898e5187d42a2a54b0e0b1f)
(k 8 13 0x10f3dc3fe5221aff40533230af82861214da1ff29266461eec728c9092182a154b0b2324fe528e8b128cf798c0c1ff2913323156a533e16232ab33dd6435191623dd6f2981ab47690b40d0e0cf8cc2d037b90d58812eb161bfc2948d7f9da58c2c4561b03094cad198190d85bdd6e03ea66820c74cc7e470110d47dda33c63a66030b40d4739091b0ceb4d60213267bac679d70b7b85196e4758e75c2dda2b421d5661886cfd3128d6f290672dcdab1085adcf251c74569865bbb6072510f8294b4fd0f7f90125247d3267bde463fc3fd01a5a0b1f20b2b69855a568fad5d642443cf75b89fcad5e12b4363bfc5abae162567b0b192a3cc516a58b4c98a4a19ca316252a3e6e1ec58a0a7f14a58a3e56c30ff94a4a9887911eb128e6e1fe791feb195ade0711)))
(br 123
(k 8 13 0x11112e2654242e32ed088841c463345233290af97d1a4961f1b9882b50b529db1907ecfd4f95a3f055c82347d90c149184f91ac12932325e0b1f7fadc1da82c7d6e28487a1aff85b1c82882cac94c6482a32c12c5e643cff859230f25093546a1b0f11a2948d94a231907fcde1ab175b3c44480a36464442e4f32543448e02ff1e688cc4609e7370ce24b295ba168d842cc5e74f15d8893f4c5e71f878f3216275e7351e64b8b718e86b051b291062052e13a835284a58ea514f7998eb746c446396e5c879a94cfa7bb632137528fac72e48d8ffa1c044cd37888b723497a188d8dc3437846adca56386f10a975c83eadc63a347e9826f206977fc7e0ac3)
(br 127
(br 130
(k 8 14 0x1f622206879fcbb4bb0c3cd2ecf1828d860a4e064b83cc0c529828b14d91982bb25d8625cbb67adc294852ed86484294b746c44fd08f1b498bb186b73f4fac704694a6099e064b891a7c4ca4660a1c60adc975d8bb678b7638772dc3eb1ca58f33f60697618a52c49196a9f16a3ce46770b17e8b179a5c52972c769c7c4984bb0e8624c25d874360825e7e818b731e66c334e230d05dc8d33618c72ec9585da3666c3608a0aba19cb731e66c334e2230ccf08d61adc3eb1e3701)
(br 88
(k 7 8 0x15ad323c91adc25d862b4b72630f67d0c4761625d11619a675cdc5d87e9e697618889e73710f889e6976790f25c40d6a4bbcccf5bcac678b709767bf447576f39191123a4756ef35a84f99c772221d5fa79a5da71f)
(k 8 15 0x88b3c9191187b1c5d96a3cda71f19e33cee21e8aa22cf1fa88b0d2e46c46c7b55c443f5a71f282256ab88c058e33c6199e7719e474fd44586970992920d2ab98b063a182ed86a02256ab88b1c4c5da24650e57491fa2d4752369b318e867c3cb588adcf231c88b4c91c043acbb678fd63c7d0f4b07eaaced16aa5265a6678d31a64ba543f502768ab4c9e5862ac264f2c304c9e63af35bcf448d8e7588d29499698a12ac91b3c2859e55bac8784ba3556c3608ab33ceb12b55b0c30e3ed3888265a71f33c2963ec78d90f08d1e69a8094d95c8c2949914d86a350191b3c4b895a64f221b2921a990692661a80d3485c3d1ac35b88ea668dadc69c7de721)))
(k 8 12 0x3ac44642589415d85ab045aa954611a58cc448d6248d471d8188e9b42063ac1206a514ab98284de7f11414233412c6624a452ae63b034bbcc4388929442b066e4dc44c7d2e47d3f24258cc48fa9440e3ec12424dcb98fa5d6e758ed1fac30892966ef369c3c76852c44fd82b1c2c5059ba1a4742eca3146c78ea3484c163e16e519768d26eab1431f6b30f4160211158c249b8435324dcab52b06462ac9788c05d60b112558c25433712b88812eeb95ac613232668d8a33acbb25e3e2dd1b3ac21288d5cebb3a8e6f1911b9b897958bb25c4bc763f050468712c4954bca63e2a44bb0439adc8eaaeb19bc3de6cf))))
(br 98
(br 123
(k 8 12 0xf32f43a97a759233ade63ad1b2221fc8f92c0c75bcd56e71195e9237387fc041f33385a47252029955b1c39ceb8e881b9e2212b75bcc48d72bd0ab2f616102c179c7485a461d4f3988f3a7c46322831b29b2314317b2375a06e7444286eb87a46f980840e3a88911369111fe5cc75824c5f2f38fadc3ce6a1470b3cd235e879adc225e7378e85e854a1cbda797c4bc3c9f8885ba371d1325185a9ce5f25d6e3fc99a189912ea39bc461a3fc2ac8d9892f110b58dbe43b93e9b9ff2380879b9c23622b50e754a1454886c444fbfd6a9911140d6a1fe5cc8d2ea309912e818e8e7132b5234978884ba747f93ab57cade3ec3)
(br 115
(k 8 14 0x2051b0b94097b031fe94a3a5cc343e47fa660321099869f2808b581886a0299568c33fcf98d8990b716e8194932649318ec0c80a06f9928d330cab1292651f5b90342c8f43cff55d2dfa21e8121e7cc7de6791110b969976fd91833aee16798992b4fd1a6ff42c699871b3ce6e0eb33a3679aec2ede6c38fa1c649f221ac309740d867b888813e430cf6757e830d0329324f9445e63f48891181c3491c047c90d7e8bb4050d88bfc86bad3295)
(k 8 13 0x51885a8d92eb0c95188ec0c7ca1c4c60630cb5889317c982a35bbcc9b9114386d30460a1d6e0f29e8f990addd6325113e427c879ebcda70f31c81a2a30546324b7192875d8af758bd22a990f24a8306929951c8d8e0b53c92a09e571dc9751b248d86f51af5a62066995c7716a3ba8c17d7626eb551adc28c95d2d03a681d663237e8a312b4b88a5d8642428d21918a4b05212555699094ad42f8a6a534b4866e995bbac2d622d30ee648c94b851a5e2212f2111a24592a35bb0e1a23ed30655ec8c10f116988f28c9761888aacbd17a12346cbe7955a658f4b132618f9608bd16e4cd8ef98dc8602ff)))
(br 128
(br 92
(k 8 12 0xf742c282b77585bbac5b9aa6090d8d8c18f94391b0def0504baec4b942c714d5196e1572d60b0d4a46c31d4ac12dc26e63ccd462956e09a6943582c3828a312e82adc4ba0ac71468f8c742636d30d325d46c35e85e8751e4f75a899cdcb73dc34a569782b0c48d2e1b51517a36c6d0e0c34bc84458816190f159b837a5c378a5a5d86778fb4daaff1237e8b530c9cadc0f33584ab4fd528a330c8f891c7d873921628e4647c47d472361bf4818d30ce4788fa7c0d0e48ceb7b91f0af9ba3eeb51c957a2de0a06f8fb4c47d763ba56485099fc2c92c0c40e1a243092d67608150547095ec8daae7)
(k 8 12 0x1764848750d6e11b91bdc5bc3c16ef7469094bbfcab5ebac91885a94992169743c264f2294d52f52e2947ba65432317a849213dd32ab7fb1c31c5d98ed526e236421bd46bd7fb4c88898c8dee43d251a647e4b110bd176999291b84c8dd648c31daad31568785da34d5918c769a6431cbd8d81e642d36ac25fe1471914b4847387890bfe46991424ddd7252329b9373988726b219189bb1d470985b3c7b899206d56999e0a54c99e919470b1aa4cb4d8e40c26492b3e870b2766793219ec73fc2347967932d5a7c8c33c7fa64f2294a1a1a994acac52843a648d2942767951b56971f5d88cc0d2320631e46872164c4928696a9f4354ff31cfb4391837c95410eba0dd63ea31d681bdd7ae7))
(k 8 13 0x16251c8daa42cb127dda8796eeb10b6a9053b56e3b58e16a8cbb48c8d55ac743565a29e9fb54c15a8c18cc2c24546245aa5b89ca52d550d830561bdc0ab76b04b77598e1297eac5a612eb5252d34144b5054badc4a8f7558ed5a834ce60ac10f72565a34c972ad62fd6181e69a968ed5087babd6a4e52182bac0eaa30eaf75a8c14860ac30ae3b91f4ed054b8b5aae16b6b9bc850ed36abfc0db3949421d2e4a88736bf5860f761adcea0f31b2dc1d586a311b61bde3a1a681cc481c8c40d2e919d70905b9b65ac3588a18898db0e0a27a8ca631b16e4c4eb51ce4989d7252622c64675ab5da2bcd32ec949bd032364a64626e48676d37f8a1c8d29758ff2c4948de070913985a4648d1f4add64e5318d894a56eb48e06ed1ee98a421d41d5fed350ad5aae7))))))
(br 143
(br 65
(br 98
(k 8 14 0x1fe9921c11a9156860c2d3e4cba42649f8891d3e656f7081b0616a35bbcc45d463fd0f7489ca8c45d15519eef364bac9194614674c8d6e325d63fc50c844ca55cebb12128e163f4a37f83ad46af07b519faff6488b91764abc1d28110288a755e7fa7de648479a55ced30fd15ee98584b976991ec1768f1ed6a950d34abf42164b976993cadc57976918b70eab50eb0b17a5dc8d2ee97f8a92dc90952bb7392b21e42da63e51157a5444519578af69ba5e622eaf16a4387ca555ef304ca5d6a23c23e3280a045abfd5ee9758b721a7f93aaf0e92e53e5788ca7c7ca656e474f915e5bc44ff3dd2c3fdd21feaf79badeec3)
(br 116
(br 97
(k 8 13 0x16223d4a970958290552aecaf0af33eae1eaa54789705cc16568c94d2569fd05eaa55bb4c3a96e0fe5796352d2f2b0af5294152d2f0b12742d2e5baed6a2dc772245d95e6392e15e5da94b1a5d6f2b8288596e970975bb1cbb91bfc2dc7b9184f96f23a5bdc232f713f5bb4eb616f050b0c164e7315e4b96e88b4e560e70524e9720aaf1371eb57a684ba959ead847a83053d51d9fb4e16f322e9190b3cc435eb2316affa68a52bc5895f0d16aff949174a47fd342369b230f3a2c662207717dfe9717a2f65a5aa7d722c4217092831152b4c2e9358b941888b12648d14153656757fad44456a12ef552c651eeb)
(k 8 14 0x45dea15b0991a3282b3c50a0a2c47ea643e95ab79185894a50c148488eadd234ce5a1433382bfd9ebb0a2c2d1e2048e91d85a3d4a7f8496170f283055c8f54748ea821760ab96089720a8ca16a3252399464badc8ca1e3fe0a92abd9ef310f7984b4c6ff1414a61ef36a8859e70f5e84252d4b897282875abfd7623a84ac4809ff2d21242d4228d1b231aa4b90b4255f0f1771967bac0f6af8582d49f75c5c1bd5f0b6a89da94eb16252abc204b157ae5e6216295e675ac429612bb67888a0b3b0b982c0c7a90544541515292e65614588ab4b99dbcc425225c95a103417a84795a2b4a1265ea5cd0448973179f9051ea9945c7a95b094b884ab41d48d354998ea859e03ed160a5751da0cad192124fab4948752da5126682f552c2d6ed3))
(br 92
(k 8 13 0x9f3de468ba1627c637f9e6d5212769e6b731c2c4d57f8569faa50eb588a1ac52e3ad462943e8dea380b55cebb07f8eb73a8d7a42ce71faff5881be1679abc45c775792e0f69780bfc8487b5d90b0fb3b3ad46e76a8b1216848b19db550322a45e9aff41442d4622e9727685a8daa25c85d360b0124214b0b3cd46f55bb4c42d3e4acbb16269c2d2e14a58a5d0a39cf61cea50ed75a7d82069c85054bbfc3fdd6f76a83f52e69bfc34eb695b9c6a962eb47858a0a9712b82b9c1630b4b94ad314aa5bdd6e34c75a4258a5de6c3)
(k 8 13 0x4a9094f85ec2606cf0a51ab0940d9e4b4ab9572ddab2331dfe354ff2946a94a7fd9dcebb05bc2412acf6a97aaf859ce5054d0c72de9a9917651af451c445d946908bd31cbba5b55fed3176146ff5e8bd4249907b27ca5a6622139a5bfdf2b567bac22e7f96f4b21225af911b4d11e7fc76970b67885828e9ab77fb3d762ec3e56a2d4bb9290d60b3dd616e51b3c4fd6f0b0a35b8b7265faff698d313a9b8b52c5fecf10b9b8a334d037fadde60f35bb4cc710945e962ed323fe6a2061c49185d2d2194875c84758771be162edfe5bd2df23ac859e675cb428cbb94c8c425d70f58b3d5af5))))
(br 71
(br 105
(br 116
(k 8 14 0x75a7c88a0a4165642484c1606b704c94b2b2ee0a2131d2031175b0c80b3c28e7b57888a34812569fa64358994a50595a9586414939418ea644cb0c476824c8f5948d11325a9a2af30cb982cfca78f5a094130c9bc2429a043d532a94b8b53443b9a256c242354256952f53dd34889322831d4441ce6f09a6848b0cb529ea09b481346522124d2c28117217d03413460aa55b84ca944cbd448a4e4b8e7090a12b612bb0f549c9fa569752b0d9f0b0a55a82d68e7b2045da6488a94204a5858eb4ad5b88b0d5e1271d69752b0d9e1865cc142d8619730535cac22281a2a9961aec0d12054b5d516521ea97a09050a561c4525a68a09412a4d73f8ec2d6ef3)
(br 104
(k 8 12 0x2e54aff075ad4bb4fbcc3ad8a135147114fbac82a956a3cc79c1572e70ff3ad721ce8151844696ff10544c2c7f9da88bad5e3fcf30e735d2c889e72b1cf1b1468298f0b14628e6e3fd722134d4a52aeb52b0c859fe474ed099236a57f9e66b9e8295870301ae9af552c2c4a43dd34ba2a4d6ff9783688a9cc5b15e6b3889780a644542e9edfea92e43fcb64761610b5347641095c75e647509859ae921f49e9754d5ca960ab7)
(k 8 13 0x578cf849d70b1418491175b9c4a88daf546ff04aa644c94ab57999e099a6c2cf35b90b3cc57cbc4a94c42cff57a6592534ff16ef312594b3d5af50b57f81ed5f0b3cc5aa12536a24153d3d877224829ee02ff12e529d6e76a88dbfd055e8d50d73d1aa14a63a574d3fdeb2f14d80c156e1ea75a3a5e8a6c060a9d1fe39e36858409aaff75a8c95a36475290a34d5061675a9586b90674dc61a5dfe1fac33fdce186ff39dd63fcf339c75873ad4bd4eb0cf23cce71e61d6c3949153ad32ff11b7fb252a46cf31866492f0b0777f90b212ff64bad46c5)))
(br 97
(br 116
(k 8 15 0x1ccbb52c2de9b633cc2c5feeb0a32bde60739ba94438a54d66eaf75881bcc222955784d28a7552bad2f191764dd462952e81893a9451cdc6f15e5dadc5292b57836c2cbb5ba5de628cb702964e8195f2b46c8e1625296e7328cafa59039ba34519766f0b795a5dff052828c894bd5414661614a4bade0a4dc97889032bc8192db1a5c1bd4b051959fe4e57a0652c5bc0d2e7b2ae1ce4f1b099a68995b85b92d38cad034baec9c9031de5252c39c9d039b8c1536830b7f8859019a9094054a4654b88abc2386fa0885d5d1720288c9e9626271535294452d5052e162529327314c2967a63101528ea9487314d32779bbfdd6b5)
(k 8 13 0xbb7f8eb879e42c4b742d057f9e61ab0d43dd69721e7588d9fc80bacbb12a82a5c4d5d685a8dfeb512e14ac71faa320b2b8089ac05d6e70a329606146a5798a526e8ba8dd640cf321a28d118cbad2e162f315e52962eb8785889752c0c2ed9e122a55b87b172bb4bbcc8d8fe2c45253746a9606578471bd17132b75d9272067b2ed2eff82880a0ac707182a8cadbcc4556e222ff4043f92e63911b1c154a14a1c52e67c14f358cac4e8954154a294c722a5299e735890951c6c26a81444ed23546146551728092a7f12a8d5288d3fc88c250d58badced1146579113e56a6491b87851c2c4b87ca64f2264a692f113e52a4c485a5cf951ad42dd2e578955d91b51b25fe04bcbc206527ca544ba8dfeb51353fc815a92e08d38922a364abdd62d44ad4b46df29d0fd878b51f2b7a5a5c3e5015abadcec5))
(br 93
(k 8 12 0x8492d23b19325ea20ad13d6061425a992f50e64cc589523f52b0382b441425496f3382ba5fecf1aa28c25ae95885490338a16e96aad5fe216a11a2346028d1ea475353fd1168ad474a3a6a8e99aa2319678c564bac509112dc7a9d2ff5a89ebd5922845cad45cb460a4647fad47fb2423aff508ad9d6ff5aba4758adc15fed10ff508ff1f2b75a992f50d182ae4b611564bfc7fb447fba4508f95a93d64bd48ca0a6aae4de264b5132588992d4e23252af51d6415fed12e52ef3)
(k 8 12 0x16a738f54bb3c3b47aa729f1a2e70ed5c90968c2d8e16af516a41562d13cc40e1220ae97fc6c14a9f84884c1460a13197493714b1d68858a8458a5cc9296b57ac2d9ea31aa3159285864a5dfe315e60ff9b9379c868ac45cb5696b51092d58ac95185894a9a87f8999aa22b580ab429673c44971cd6a1ce7358b44e90a5c456a304c90cab57a846cb509305d2234e7111455ceb1103409034054a26a8126a88ac4cab568a8d9eeb))))
(br 53
(br 104
(br 105
(k 8 11 0x14aeb1d63cd0552ae482a02798799deb62034b56dd6c3186296c373b1c4c87f8ff415e6b952879b9c0ceb97ea5e254a52e4f679bfd629709945d860f6b1044b1d46c385858bf4ad07761a65feaf0ff529da424f510982ae441572a551882bfc7a9fea1186a3094c761682890a727f7f9052524869a82bfe92a5468f50daaf2941fce248e02ff4c8b920a31c1f4774914a534d2b9a5bfc56ce656dfe5cbcd2eb7)
(br 97
(k 7 11 0x435ee9f0eb4f946cf31c295e6b70a36784e9fe9f7b894bdd6f23085b1cb7518f70b75dbfcc716e7b8b779ae53e0f35d90d51b3c5193e5bbdc3dc4c982bb4f94b177235bbfc4f9ee85b1d1a3cc57bfc2de96f737c14264f3588995b83b9513f898a156f5b2865bd2cb3ab656e6a33c77a188da8bad46e7)
(k 8 13 0x12325d4a09f4fe0a975c8b7638f523282929a5c5c91adc82b1c416528dbcc588975ac0d9e42c829e63b50518f1d85a02a5216639015bc244ee164149720a855bae5cea30a139d8209e73222f35a8e74b43ce22b54b891ac44654b48e2e4a50d203114bad485a0221329445352530b5a962e7518a1048d4b40a8d9eb557bac1d29713e4bc15fe10f234144065a4a5118c85891b0d91bac3f52e23a58a5d6e25c4ba8457a560aff6787ea2282b3cb72e45b91d3f4b75085cc748ebf52e0b925552872dc2e5122558291a7c4a9729782bfde6bb)))
(br 92
(k 8 12 0x3fd0b13f1fec785b9c4bbcc1fea1246976abac25dd61626ac8ca1415fe27c7fa5de615a51ac43f64650ca375b54828a32b4fd529230fd4fccdab0173aec1474b2edfe63860a7ca37b96e082b043fb54f34f946f75a848cf34ea1c4acfeb71fa4a5d64d5052f602a373b0c58942528c314a11298a2b4b61bfc216464494a4a44e57b0175b9d46282ff0eb4bdce35451c5dfeb10e72969cbfd46bd2952e42c51bfc51af44b8f614723758eb2543e8f6977fb555e2948bb54b11157f853667058091d7aa8c8094a42cff3d88dbfc4752950505428a59cc2cfe9d0809eb0b1f6820bd91880ab4f5a6c2e121a4f30fda7ada41545b092b2b69b0b8ba5d6ed3)
(br 116
(k 8 13 0xcf31c6396a212ff3cd2ebb073355524f88bb3c4fbdcc7518af40cf30bb4f95eff828eb14b88abc9494d1d70d88bdd6ac314a5d962639171862c59e52c2d5ed3084a330b679e611751901203514bb3dd60b791bfcf32d5760eb4b95ecf1325288d266127a8f579adda6ad02c4817a881579fe3d4ff798972471775a8d9e638cf05b92f23678cf63bfc13f2d09f3ec15fef35d84b97657b3c3995e528a0a3499295ea79adda6a1)
(k 8 12 0x476964b440d2e2e305399f87d638b581b3c9b99267bcc23a40a1aa367bac246b716e51b1dfe09cc8d414f96e5052eff79aec79825e99858a0a65feaf648648ff4cabd9e1334129a4759e4c84cd0452d365f0b23aa0bcd6ed307f846af6130b40d9e1ab2308d16ed591bfc283236a92328cc752843ccd2328dfee75d825dfe3fdcebb0e792846af61226f35297115ab3dd62643fd763fd8e57b543fdaa888d55787fb548d51b3c7f8e73acff51af4b76987fb1c5a8ff4b88d63a0628de62d50d75b3c678b7798b70e280a84977faec639e628ca515e996784cbfcf35bb4deaad))))
(br 93
(k 8 12 0x42484b4491ba44347391bd40fc9694d2e5a8255fa8d68b0c2856e212e912af567b4c5b886bd494a3a82b459f030e6508970d54b882abda695285d2142b70d34aabd8a13e2de0a6992ec31a6f568882abd72f30f36888cbccd55c85e8e96a9862e5e697284c957886846a5652d123247542e967bac266a5638a56a894b54589aafd1ab0512f21ca35054a27c698c69521ca36a8d582c05722e4444f954b0c79bad8ae7)
(br 97
(br 104
(k 8 12 0x97c8d051465bc0c2be0a162534b96eff1524b96e4150151b9c79a0631c81add1a1d54b1fef71eef320aa5c0d2e16eff15e5b9e75b6984baa4b7105a58f74050916f0523a4cc36b6a3739ec3cd6e0c17b87b96dfe9f04cb04a57988d7fade0a1464cadda641482a949921a82a12a373c6c3cc57b3e0a0e954a7caf0813b512a369c2c445ce1eef32647fa1ae94b899232e9529232a4799329734d3e2648cba474b4d5e464c522276bdc1da952655ed324a7691d79a12266022a49986b9d46eb)
(br 98
(k 7 14 0x3ac435d6f719220286badcea907b7f8fd4a87f9edee3fdd23ac52dfe7bc44129388a28d1d62fa643d9d5fee95aa5c7f8889fa74a5c4a9d2d38587fad4d38da7c2d45aba53eb70869edee3a446adc488e94b9edfe0f65abfdd6324d379abc448956492e3dc1f297a5bfcf634e361fec915ed307ebe5fe978587ca5caf132698992f48ea5a3a97ae94bbfc474f37fb25d6a3)
(k 8 15 0x1030537b8531527ea8dfe1ee7fa5cf74b10349c2a4b13a9edfe3cd5f2b04fbfe0a5a9a71b0948a52d69a977f82fb3f79b4d5e14a34d0558a5c829a6af67c2c4a5115782369a8ca952e698ff1ff291458684fd2eba3fd23a6c456aeb15234ca55b88d9e65b96c46dee75ad53e202e71fe48d01739ec799ee535fe5a898bfda673c6c6396a69c2c15d02699253b45ec05ceeb51929414a30fd739fe79cac1c65e58a5a69a0a6a8ff749e656d470b1fe529092530d6a9e621b2909b4d101a6a945352986b54bd52546eb0b17f9ed2eb9)))
(br 105
(k 8 13 0x3cc679e70b15a3157a212d55cbac5e9093d4eb12aff569621feb1355727b0e9628bd16ae9344c5848bd3444ab15fe2d4c97a8569a21ea994a9d2b52f5d69f04f8e96799e1619e5eab4d51aa9519ee9758b10d158868c44d5a5bfc7f9d2eb18a688d1588d1828b90975cb54cf74c2cf6222162b933e1675ba5e6af0f315e4fe828e891202869faaf3d69b0b748991e4b10a2abd09132f585ba55a048bb490a34b198c6c2455e15eb11417aba50591c2c2bd02415fe5091a489eda220a354a6c2dd258885ba4b13da443da7572b70d1084d6daab90f557bcc7a8fd628b1262a6b5572ff3d8e70c53d8c598bfe363d54d18a68a122ddea192f517ac57f94c3161229ee72dd721a24caddea314d13d4b71723258a3b5a27a9ed5f5b8590b222f30d55c98aff0bd569a29f1a23cc8124abd5cb9dd6a3)
(k 7 12 0x25c3fd4274abc5a8ff1015e9cd5a2b45ab44e9080af5d2734f862972970d54bc84888c5405fef71423fd6a87897a16bd33d2ee91f2648e94359e2d4c97fccc689724050e1dad1315ef2318a4650f5cbcd5eeb18a23b05688a58584c4c13e542ff12e2e45e932c591c2d8e3fc31e16b91314263685b45ce2173748c45cff42e6e2e4d1316473921662d2c216b96aa8422e892449d62b25d6a3)))))))
(br 71
(br 149
(br 116
(br 105
(k 8 12 0x24e0a888a535616f310b2adab0f04555ed530de6c715f888ad9275f829052222949961cbe064bc84c443694a35484a4dd70587888a824ca0b271524c8de41613151055c8997a98684888a3a99202a0c164e970d594909828f52bb098786f2228ea645647db0c164ea58589fc45152828e8832e60a2d622474972228ea951585c9de6b702960b270be93bd44769e4764f095b849e0aa561842d1d4269e29b0b415114764eb724e4bb0de64144169b1120a4450979addd6cf)
(br 97
(br 127
(k 8 12 0x88a8e44576af23a88ac45894b579370835295f1722e979a852c5c977e93d2bc3787f41a947e897a69627593846ac4991373f8af24e7f41a94975bc14818f51830b4b68e182a5a72af0cf039b852cfd45c6c60912af8b896d2d031fc3f8eaa8a34fd0eac52064fe830b4baac96a960b752abe6615ba6c164e0a258cf5d649e36406162248085da0a64b124e1c56f0526ebd8483898258ca4d50b15b9015864f05868bb3ac4066a6295b1d6a6a564e5bd2c52d3f5b87b3aca593a0c8baac5356e8587d424e2971092ad124b94d52cde22b5)
(k 7 10 0x11916220cab22c3aa4e9752c150312e234b58489acde0a25c889098bad4888972644c87158d7e4e1c4b94de2f055b8939274191a4bc14223274d60ab167bac5a91942d2e18b4b4555622a4bb564e23a939d69724e22d2f05093c152eb1679052c58e1d65aa64829115aa949ba4e445099f9167593f85a5d6ef3))
(k 8 15 0x49c5cd50c1354c63547b4190f2d526ff3cc57847612888b182a2a2d45867ea6c161683939197b8a0c243688d2d446aad4a1ad5b4bc444154a56cf74bc75fe4745056af321a8e903266730da4696a9382b04415fe21ef7109414ff5acccc63fc9394b7fccc87bdce61ff33818a11097fc1492a130f15f2fad526d575adc16b11127051aa82cbd6e16b050e2971115a8a982b542647d4260a535090a24c8eb115aaddfebb01625bc7612a107aa128d4756f191720f73f143155791525d6f0579b1c2a4939524451d5ba0abb7f8848bb7a9feab1ee5da0e16424889117fcb44252e24e973dd6e2dc7aa12ad63c643fc41c9d6231c93a5c8b5bc15e61762228b91179a5d6222e8ea856f2d0631ee84a4c8ea22f35b9771922e5d884a5d6222e84a4c46962f35bc15d6cf)))
(br 104
(br 123
(k 6 8 0x435ceeb1e6c7105738ff8190523282ae442e32a53fde6b70e74644a5ff05818a53fde643460c65d6cf)
(br 115
(k 8 12 0x23b0322f01236ff14a679e6404af759a62bc8ea7aa561875bfcf31870335cbc6783fd33033cd6e22ab761876ae481b0c52e3630e22ff559e4a0a522bcff15eeb08d5593752b0e22156c376a541114366267a2ac3818b731c5299ec3798ab22286b0dfe33c27487a362286b0dd6b108e8dac1578ff24c5154acf8185ca949394ab714acf798c11378d85d2d4c193a948d982ff182af05aa9636798a51d582b95585a8f346cadc9d0b5ba94af0f327b1b52ae5a612ac111a304eaab19eb107f23519609e64b50f88a946092e1754ab70639273fa96b646c55d6d824647f2de2a11649cfea5222b167cdc3055e589c58705)
(br 103
(k 7 10 0xc31629bbd4426228e91147633030795b893a232d58820d2758a956a2c586f323a588f312ec39bbfc2ecb1968c30f24aaee324749792a8d25f110d6a52c56aeb18625c52add0916e8892b2712e93b0e0631c4fd4f52adc4b9620ff4f5bc242d4b141c9c2358e4b962c3799271115898303162f308d6092725d4a49c9758b0c49e362a622bb08b25de61c494a2283526065daddff05)
(k 8 12 0x25e4be0a082abca561b1c1ea998a94a454a582ade1614ac325e454a582ade1ed304455e0ff1158c3d86eb12e07f34cda4b9e42d54a445094bac4618b94b94b05938ad2dc34e122171924e10b56d6612d34aa9429542b10975b96213361cdca790b61cfc9fa9b2752c158ef3222294978e9412825096b1d9e8b5588a4911589498ea9435a5e0a2edd612a9ea0327222971395792e305771723a608952c6233707ea22ab3c8ed4a455c452a1332f46caec445a52e98bf5630f26a43caf182bb8b855a2440556c12224469aa5939271fcbb4b89915e3f8288ba7f46a94975bc1586ff))))
(br 122
(k 8 14 0x878c70a1504990ba48973295bcbe16d30bb8b9860c93f92645cd72f10f7c83f9767324cc32e62eb15bbac8b864ac56e34cb7324699425c898b4ca14aa94097a8c5d0b45509508fd64ac58ef310110fa0a633d15e4c5015acbc5a8c1558812952e1fa9758ae586ff2068b9e67f90334c5bbae5e3cc42d32c13c8ff42cd32942ee16c91765abe52a42d0316eeb1fe63bcd623ad0334cf31e6759030c752c2ceb69cbc968993e56a8c90b69a543fceb216f3968ff40d56b156b3c10a93a0c475298cc0c86bad9ef7)
(br 98
(k 8 12 0x61bfc7fb9c45479bad6e3cd8e1a655ae4eb0ab3f602c373829b4b759e6b72ecc37f9e42e4ff7385eb1de6324bb0e729af980addd60af79b1c5c8f3579d6e76990f39c7f875c05ceb512e25dce75adc759117f9e639e02af61cbc6998e1e6af12d889413e42369a96c4602ff618435d67c8eb3cd1aaf1113e56a4a5113e55ec30c3889f2ab73a548b992798bd638f322e21ef9318ff3e51d399e6eb5b901040b04bd73ae479abd56f7)
(k 8 13 0x3054a7faacc714a7f8ff55b3c7faec5d96e1cf254247ca22b567bac85888badced30b1638ab73856482a4dce2a5fed50d57faec12d7ba5c8ba84e76a8b182addd621e3ad6ed520ae76988e9da9d1feab16e60c147fa5a2de0a4c49ca36eb73ac58630c75b9c3dd6e6385a92eff21e8bb9d86a51fe698d3087ab69d97b0dce7baf45a9ee2bcab73885b9da6d50af266ab7387f183272dc4b582e76187f9cec326625c9d61addd616f0b16f0f1aae769c1602b9)))))
(br 155
(br 117
(br 116
(br 91
(k 7 12 0x16aff1190a70b82ccc85c0c4b96af310942c94a3aff998d51297aa3256c2e0626430a348179aac8e884a3a8d798186828d0ee998591920a0de6d85a85821e69726705679cc1224591aa52660a4648ba656a22a869058ba335b0992c6c27aa330b4bb0c0feadc3de604cbd4ad8a850bd64b4d23256b548cd042d4997aca4504a13b9418c891285417ac7616d3)
(k 8 12 0x2acf76a818cab60c162e0629a25d55a0c3562ea334e1628c6a98c1fd338ba5211268b163aab7fabc4692e294ab25c8d14ab5858ab21697162184928d2d6122d48d1743b8b19ca2a4ba960a26aa688d4d60b1711a2365293c3418258c9e0a1a28d102235a2c555c74346522969cb463b0b7fb0c3fd3245d1d23b0b2028d34c8d87748c14689050e71d48c654a4f45451a774648c91782a8c8ea0a233058b91d7f85922c8185aad8243517046c262e45446ca468c76161529e83fa35a31d7faac45e1a8aa1211ad18ea848b8c345ec222ea94d5279ec1562cf))
(br 104
(k 7 11 0x4045665276c0c79a4aa58408c52e9db25acc2c60bfc2adfe20223b4b0ed92d66167faadced30419a70b769fe2b2589470b232f773abc7990b1564bc5d5e1354764b0926b011595594658919529db03739fec32528ea164a51d329fe08129616a36088ca946092a45c52c2d46ab6190b4549ca367fc3562cf)
(k 8 14 0x8bb9c4f4c6ff17126684d35fed32c458a0a768e710b92a128b9746f1622c5ce7bbb5aaab034dff3d6a9623b5034ce0ab71466a962254b1768b7828ed2c49cc14d57fb0c20622deeab739292131d057a4617352058613d79ca49e92f84c756e12f5bc24f7648c111d29a997fadce72528e9fec386b145b8a57f8a5738ab2dc7f9ce5bb0e0a25eb726a3bbfc6192f5bbe43ba32e7628698f94d556e72164bdf2b714a4c925236b57cb3d5b010f912f4959317182699621627baad930b5790f618c930cd321c1927f39986b10f330e2e6b0a639986698c334eb20c59485d4c9cd0313a0ba8b4c972c3116d39787330d630b5b858c5c6988ad354a2b26d23592455630b0439472585821da6b78a8a32de2ef91825896f1d1157c85abe41dd6e99212a52c6162c5158bab59ef5)))
(br 105
(br 116
(k 7 13 0x354157115bc0c1eb2703d4ad84d34a6a3a9993a5c1b4a947456ca5eb1510968a32475fa1a3154651d08d475a3297aa956e47445929475254cbd45292756c2452b0d9f0b1098894a2956a2e43555b094458e14b0f0c31f63a4b9191eb294754b0b5b91b2b4b7187111257a9118488b8e91161c2d9ef3)
(br 104
(k 7 11 0x236c33b4186ed5bc0c14ac30c38a94a88aae06e711616a9f30cb712a31d46a58d91121288b9c9e92b0f55bcc25eb714ac345894a2a8ecf45491180d2d56ff1561564c906875b8ff0997aa027ecd47f98711186ed4485bbd42528ece511a5a5eff0c397bb62a3b48ebcc7f825586f36385365296a5e875bbd54b0b)
(k 8 12 0xe70b74bd0b81b544e4fd558a3618ab2de3a14d849866b1028b087a4aa30b6abfc73a064248889acbd7a64cc5e639c7e843ad4c388bfe1ac505caadce1565eabd0930c5785d2dccf84ab449daa28d7ab9858bd22ad542c5c86b08b5cc55aa1326b16aad88d2dff0102d65f1b7c8b7819030cfa5c242553d55c3c5a96e266611f50930d8f1b798f31fa456064c51d79aac16e3e93261ce435cbe2a116619326b8ed2dfe30ccf3fc1e6a5639fe132ad67a5425af95b8b730d8e2528ece4fd7f8b514a4cab59f4b125438c92dc52b0d8e08792a859f5918e458d616aa50c752b0c4b50952ade9a16f09325290c32de9aaed062a2d44fb14b77c8ad67cbe16f5)))
(br 97
(br 116
(k 7 11 0x5188d12e459bd621fc8b1bc938fe51a3429ac23ba329752c148e91a4593f46cfe2345898288c752eab40c859168d8ab8187f22c1eb3f85a5d6e17a4bc45056391108b11b1b52927445630516220c8d52946294b14bc2d9ef3057ade6645e0616b3340d1623a8b9fc4b98b4b15e62ccc8686b2668d26226333a6b147f8bc0d562f50d2065e99c458ee4e52e1a33f4cccf1d24e2947d29af594ad616ff)
(k 8 11 0x52a3a5884bc2e82f30b540d16558b52ae1642e0216a8b2ac4a56a559292c52f0b7abfc1db318d8305570380b9c40e323d61e5b82be222bd0f40e5e2031151c2c0a3a5c0622ab7f87cabcff3cd1b0f955c0dcec5082addfe3fc4b91952c3de639e062bc11b0560bfc233111db2511ac173c0c40dce222978791d7fbcd56052c651a82956f311d445e60ee064360ae78d82ad124649152bcc4ca2260956ff08d52846d2780a960a1fc55deaa355b3e16d1))
(br 121
(k 8 14 0xb90b99894ad110b03ccc4a5818fe4baac8b6891746c55a367c8f9107031ce16870c945ac5ea21e3986b4bd2c49c45e1e731fd4a4bc2c8783fa960640ca0a1658e3b1725a8ba3aff4baac40c8c9198e87385c3d4a296ff42d2e8b74adc23451af6620a58d8a585a8c2dcb1848b72c57252a2da220ab90e64492e45a3709748358b7315f31743c848b7294b187a2c509924cd471b0c9294b1398b1294c951c2deac721646d0b5185ba44ff458b12d5092971912e4f9162c4b551c2dea1ee345094b98f4b13f0b1098da16a30972856212f0923aff5e91d2670b5ba2dd2cf)
(k 8 14 0x4bc64a0a7ca148e8e955b3c415a20fd5cb14d155b9c5c8af182f762845482b064e8310560ccda224e7fb440a945ccdfee90ff99a4e7bbd59e344f523a0c75ca945c9fec18091d425a2e70695e9fe20aa503ea9583193fc5697b09748e93f43a56263c25a2142ad050c74ea4092d4654a1d592c118e8b91742450c94a6285162ada2b1096438e67fad5eacf51c2c14ad184885c55fe17aa5424b9172c5162889da8a94a1dab949cff60b455703)))))
(br 122
(k 8 15 0x8ba584bc751545d56146ab12d9fa5cab96e4742946916a815cca52f4b12a58a5f0f858c912a58c3c4f4ce52e2eab8dbfc2dcc985bdc2c4f92dc8d16e7fc7494a3b198191d1a3291ef2523a92b24618977fa5e7bcb4528f72f8a556c6616cf0a5c5dfe156671571715642d355ca5e1e2c42ac952e6828c993175d91545c3262e25cc922abb938b987ac56e1feb51931512f0b0c94aa5f1967897c2c2952a234a597c642352a1fb1745562c90c23e9a2294b124cf615a7914a952c5162b4b91e452a54619154b51d494e6b185c3d8ef30b11f2324b51012e5869785cbd6e42c455034bcbc8aa1a5a9928cc9d9e3cc4bd2ec318a5c8b958ade1e116c912d4a52539adc4b51985b3deeeb)
(br 104
(k 8 14 0xc32329394b031038291b162456030f1722dc97388af22cab46e030561bfc2330342d9ef719e414ff5594b46c52b3c528a7a4e5b5c9feab818a311d2ad467ba0a4b602a51da28d058e9fec133e163fc8b9175291760c044360b1b61b9c1630f39d8e678b72ad220f6792c4b72d443d6eab156e75c8e72ad8631cc318e6196e55ae423a82ae56e61a5c82893c14f75b92743d861eeb92169563a9461b3e32f3025de685b0e1e093c061ec37f84be172d14b8589797903474ed1571193c659e3fc222b59683ac44a5222c18cb3dee18c992c44a92d8090fb1903222952c4b621f2525a948ed92a54a32c616ab07388a1a24f118090b40c88c05824450b58b3c2bf1b43e127f90f3fe1a21f3521f1180b0dceeb)
(k 8 14 0x139545318e8609dcad94a5a878c182bfcf708590f7688b82addee084b54ed8795682adc4b9565a92782b0dfeeb2163b505619293fc92c2c7f8b182b0dd6e712912b1121652e232d43c848af28e96c97f9ee0991eeb55b986ff758819feab30c0819e56f295a93261badce18681b9cf71ce4258e7b8bb2125c8b97badc4697ac717687b0e6243cb731e2af308192aab30dce4a449d0f9ea5f1d5b84ac3c7996ef764bae32c50ff678b952c52b3c528b55caac63a0a0fe4bae4ff2bd563fc84a2e92ae5470b7390f2ac82c6c4bc2c45d3ae71064b8a355a1e28c97a59cec5618b70ab43d3561bfc49c61c654ae70e75592743ce761897a2c4eb0d6f051f224eab7f9cec503190f4ccbcf75b8b712585a064a946ab7387ca0cab39c73a647c84b54b39e165d055a5a6622b567ab5d701)))))
(br 149
(br 65
(br 116
(br 103
(k 8 14 0x162af2dc938b72ac93aee1219cb734cbb1765bc9d4a2acbb7a8d31098ba4f050d35bcdd5e2544360ab11026aa9447457a36aeab61c2c2945babd56f70f715e8d1fc46b1c30add5631d271094b55a14b4d4151d50add762544b52ab104982a943ba2e3398eab61bfc354ff5e88b12252c5c69c24919fe52b4562354ff1373fd2eb16188cd5c82c9cff5d9292328ebdc46484b4eaf1708da8a6a25e86ff57bac3b92e4a56e3d50930c82abd8e20a9d2324662234458a860ac7939ee162c72122c64e759869710969909639094ba4eb79b884c8c296b78ea845e8c725d2758884a855e4cc52962d15bc15fef3)
(k 8 13 0x528be24e774dc5da168b10ba18932ecf61fde6751d69fa165f61bfcf71054490552897459ee414859ab0f187176985e8424f75c98daa61c5c2a4bb6a86750d7a41586ff7594522ab91aa4a4b9355d61d7292e4d569c5cf718a24f331fd86ff79abc2a449ce6a52e60a217271773f26f4b4b83795f0b22b1743da67b820a7f42e6e5c9ef3f1728b9197babc7b8f713250cfcbd2f88ea84da4245ac451d1271fda30552888a0a8eb4434a3abd4bbfde6b71aa5b9ee49d15414939fc30c5c986b78285bb0e222ac12d625b956619fe133f1828aa2e44499c167e7babde620a1fa7b91ac4569234c8b1505050eb1d50adc3dc970978eade462bd3549c0db1d5092eb782bcc2ecb79188d3f44b9c4af172b782b0c4e8ad4695b18b333dcbb3d8bb43d122dcb19fc3494d8bbdc2656ebb91aadfec7))
(br 104
(br 91
(k 8 13 0x8a94a3d50567c2c82a1e14b052c59f0305cac60617257a870b182529730382b9c29482a96cf13967b1d5647452a23050d25c94ab123a889625351182b3e0614d909632341488834d364682b3d761e41754a4454d4cc841fd2e529117390b4e4fd91ac4588bb4c85d9ed521773f4b96315ba0c4449cd74d52c1586ff088a0b273f9112169398e294feb105c986c163835a166390b3fb064f05a785f0a5284bed322282a5c9b9fc4ca121bc5cd54a182b1e7e24682ca4414b14bcdc82b1d9e2221424bd2e3a790c725e7e998c725e97212128e89733c88a956a4fd0391ac46792e99a06162cf9389314a508cecf1624c942c70b6819fc295622e4d6979fc15fef303d65286b3c86a0aff8191941439a52a520a14b05a7ae40fb2182bfde6f7)
(k 8 13 0x829057e9e6ff61a5c162ad304f35581fe0a12eb17fc445c95682b041fe0af361b9c699d645ceb1faff618ad14a7b8a150cc382b05ceaf1ee34c4ca0ac3738b1105589057eb0c5694b26291ac43dc15faab7f821297589fc589091830555d3c30cb9828b184cfc2228eac52148c49d2d56126b12ae0aff79b1c30d565d81fe9961aac4caecaf0ff4bad4286c342dfe29606434ff75ac6220c77faac7faec46976294bb58bad5a15611aab82b0c559ea294c314286abe0b0b04786bac24e6755c0c252af75bdd82082bfe4e7bad42529b9a4a50d2ff5a8eb4dc813fca558a5c4b882a5d62c31fe3fcc358b1de6cf))
(br 98
(k 7 10 0x3f5fec31d679abc4b8a5be4974c9e6b7090aadfe255e6c716e2e4af30cc97e857b04306527cbf46195f1111157bcd2a0af7cc04ff90b9c64875b25e66383cc46b055e7fb9d561fe2355eab11d57bcd6ef7)
(k 8 12 0x2f42f5d6af17a73b4c7f8eb1aaaf3fdcebb1a67badc2bdce132b716eab7fb1c6395684873aec5b9175daad4a2ec6ab4d5e2ac86a4288a46a5aedfe2230d1115abfdd6cf1a62c58e1dab1162fd738b13058634c24d173fdd67babc2a49712eb15d8bb5595124b211d66f1238bac55ee76a8e740c828a910558a5dfec30a6a530b58a062c60ad35b8216af6998ebd30c5e9fa1765594343d870560b9c699ee0e6ab0de7faec698a0a5576af73b5469852b0dfe354bd1aa5ec85ce7b899c2cc334e0ab780ae43fd76052bdd56c10b17fbcd9e3fc3fd563f562f3638a598eff18e18f1d7fbcc3fd9e3fc7eb1de6b10a555bdd6e094ac5fec318ef30f33fcd60fd4bb0cf3589eeb75c8d32dc2128b9feb179b1c3e686799291fef94a9291fef990929295ee3cc63adc3fe46bb0ff45e86ab58b3d5af5))))
(br 98
(k 8 12 0x4056a16a55a54f9889fa2d4ab3ac919015a9567574b0c5c976202691ee7f929475fa7991d60ae5562029904cb261a3ae02324f90f64bc452aa90fe12b117faad86e70d32edce2f493798f5060a4699809115052a13295404e6ff55b1c202ab1f2c37f8b9156ff30dce1e430556e9798f93cc80b9c4dcb5284c98485eb9e032f0f9818e73985cca5270f0a12d69a21242cbe0224c9ba028d2d5d2ff75adc5d8e93248b9fe244c6b775885af4ab698eb0957e96e2ac9774bfd863dc224c1558ab235a6e90d361a55e6af)
(br 116
(br 103
(k 7 10 0x75b0469ac469abc42dea246b17faacbb088aa4a582888c15e62bcbb0539fa5c5daac54962d38582c4a996a5c2c51a54aac588ab0e297a190144553057fb0c798eb4990b5d8f50993494aff5589b8d580c24f51aaeb69ab42ec2ddead3858a52bcf51625b95f0979827242a34a5c754aab11b829498e9054d45bc7612f37f89320a434ff8e9aab72edd6a1)
(k 8 12 0x3f8ab8590b22c5e886588fe49893d34bd85d4572c301bd17052ac558b52aea25361905216971feab798ff172f312e415fec37591716255c2cc30b15cbcda6af17648da64dcbb3cc8ea82ff28e3fd26d57584a537354da3cd172fb4c7f8ff3ce6e80bad5a29422d563060af31263554230c8b27487a4e0aeb0be244da0935493b0575b4d72b71ee16f011fa950971fb05589233f55620a975cb0dfe30c69abc6195e508d32dd730524e49d2f1873f4bc2455871508a115f052ad2a16f055cbfde6c7))
(br 92
(k 8 13 0x30dfe1fac30fd8baecb716e569faab73a9430dce1ada6bd05db9cab30d82186e734c43e826195e3fe66eb5bc142ac4b926bb738b70a14bb9caf69b542bc2c54269b1de63ccd35b83f52eff61bd43fcf663828497588819fa75ca50549b9d7610573ac457b55a610a5688b93176a54931da976ab9d5625ab120ac120ad51a6c71297eb9d8615661b9c2c5052f8d521694a2e81ac4dad31da24ca16a8a1274af82bad6f0d)
(k 8 12 0x33c212cf528cf24648d4a2dc90c2ce6c77faac678d573aec7399e21ed51aacf8495ed317a7f9ce1ce7faf56e1a72511b7cad50967bac649a65d83265e7f9acb11fe58bcc90b4d6e156ff14a216a53c885a952a3fd0b42562f3638af2ac5d9d681b0475a0669886bacd640d62b716e579096391d7fbcd9e34c1cd337f8b71378492f85a943fd56b179b1c434ff4990d31d7621729698b1163293e481a16a52065f21e7ba96998c12c606ff55b3d5af5)))))
(br 116
(br 117
(k 8 12 0x4647f858ab0fe7ba16977fb0c355ee21c6a986f7859331055890542d7a415ab6b06097a7f82a16a38b9174846334428309468d18eb143591d425173fa6685af4949174844bc758a4851d68b0dfeaf21645d1a295051a51d14a295a256c2c8b9a28d558d1129475a30b20a85c5d462162169791c257a22a8294c85a2ef51174267a48d1d45deaa110d45532147238481cd1a328d2a38bab44748ebfd0ba1885aac919fe97299097990908d84c5c426468ec2d46d15888a8c182a32a51052990b7aac4589195282963a46c2c578fe1fd1aff55b4586cf)
(br 105
(k 7 11 0xb71624ed6ecf13b4456f032965b9096389d94a9f13b52ade1e15b091625bc3d9ef30b52c4c34f8d530d5e1431d1424fc9c8e9721332756a5c475297ac547ea322328ea85ea49d175684f95e8111d454fe57911879cda2a55b9612b44654a58b0c7a8f51ab0956add9f0b)
(br 121
(k 8 15 0x42c22d2eff15652c8b13eab8888ca7e16f70732e52e3fa6642cc39f96f27c7f29a84c2e0627c14b094fa067f52c182730ad3454a7f25d3e12f6b52e7f0b938732849f0b945a169709d898a3b3345929476167308d42ce61ce3aab68a9442d0e93b061e40c3454a3452f4b1464b9ac4151d5e91156852ccda28b17a68903918d1088db6663fa3468c754aab7fadc27cab6184fc9e0a1566f16e1cd567f12355a7648eb69f8487bcec2e4f5a58f79da2c52e32848c52c48d7aaae1ec7034509588a54fc9c28d62ff09752962c30971ce4e23aa1345feb7a5849e1242458b461e9f0d18788cab4a184b1e76464c12f47a90f3f90f23b0946ac443ce643e767fadd163d52909d4fc9d1d1a2948a58ca3ac1212bd1464b91621e93a94ad39adc12f1952b0e16cf)
(k 7 11 0x14a7a8b17f87fa2c879ccf714a14ad17ab04af0fe3fca545848a948d2855eb71124ed1d42632162a17a9091eb175685b9fb1d22e5bc242356e23562f568a8e16cf0b129516294b14b9053d55e1628b2bda225c8b2ac22d6e22c5599cb757ccc33e664a55e112b593894cfd274bc2dfe0ab67c4455bfc19f1145862c451955c8c515278882369af5948cf27e4a112298ceab8e8a2a3a9f14acf8cc2deec3))))
(br 104
(br 117
(k 6 9 0x85b9c5195a1fde640d0160aac3dd8221ef73fde6c307bb0ce760abc097a1ac55a21a85abca590190aad822c5191829ca351727252d82589397bc2d4604587d27c2d46b521285ac458b0de6cf)
(br 121
(k 8 13 0x27e32f731c4f933194316521831d3ca0a9187929475feb716e5a9424250f7a88d4749f30e32cf02c61e9f6796727c3fc0d6e0b184b3cf709f2deb67b8b167c3d8f3b1fe3dd860c3608b198c3cff5b82dcf72c66230d830f63860a9458c242dcb187bd48c90f58b0c4761eff67a2c4f860c3cf7618519eac114647529588a341632a55b8938e6b52c41f4b184839b04b18e9eaa30fe3991651adc7b962c367c2c4c4c1879fe2942850e82c0c878ff819cc989fe8b1fc42cbe3fa8d6e13f330ff270b9426163fc0dce24456d33438a6cce4e224e7092663fb0c23ac187bd58eab)
(k 8 15 0x8b2bca331c5b905608c10ab528c182adc82abd461eab12b482b04b7157529fa7ba3a3f6124544e54250c7d286662849cc36af590b7a189d205434b16af77aa8d9f0b15a1fd460b2876088a94a7f3fd6f032029188b2ac4cd16b77f82a4aca8b2388a2dee0a526562b70b14c8a53d493c1582cf14a4c982f785b0c2233b5b876ade0640dce3f4588b145addfe18658a7caf28c508509e4a31095093986ac62a146f552ade16d3)))
(br 98
(k 7 11 0xf922e51af4c90c11eef35c8997f87bab480b04f375840582eb57b9c42d5e12a405470b4f840622a37f88595aaf7387aa7de6d30bd2aca591d7ba7c11d4d61f4b55bd5e6c710f39cff16a558ab42bde223dc7ba7cf579b0ca59468094b7aa06738c11833d05f27e6260a8c43cc7438f922ec151bd5e6b7)
(br 122
(k 8 15 0xc114b8ba162ad0b60adc27de664852cd6ff2b2475470b5bb4c13242881a69822d6723ca8e161fea31fe07d40a8e16b76985892585a2ea303c94b1d3e556c1758f92dc93ac45b8b758c3c204a55a8a35b925475630b0b18ebfde6cf05187cc5cd6b71faab27e99a122de1e45dfab179b1c7f885b4d6e216b761827e1e25dfec30a18e87f9ad4a58adc4753e43d62c779ae443c2de2e87be4142b78ba1eb16386396ef36988bac4f70b1399ee1629f51c2c85b4c529f258bac2349da7cf9142b18489096ef9276b13ae1e1dc9f85bcd9ead)
(k 8 13 0x5b9cc1f5095ea8d9f0b17a5bc0c6390b5e9ce42d9e45d0b5b8cf0d61f546bd242b77fb4c39d82146e71feaf5e850ca1a4b0b5abe442546bd67bac42d170c6ff6a88bbac769d6252ed81aadce63812e51ca5faff1ce1629712e45d6243a8dfed569894a0a76bdc7f84fd0deed561851ccd0b2b50321681b9c8590b8191d14b3591645616d522e61916b17fb4d6e08ca5aa5304414bd9cabe1627ea31176a93d28d7b0355b9c528e7608973ddaac30e73f47f9ce85adc42dfea35e8b716f0b216e7028cd69790845a8e2aff6ab4c2bd7a5598630420685c957aa373bae02b9))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [] [101, 107] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
