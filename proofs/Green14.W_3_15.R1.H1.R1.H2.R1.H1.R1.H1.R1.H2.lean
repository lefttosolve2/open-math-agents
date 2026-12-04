import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`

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

def rootR109 : Nat := 0x2000000000000000000000000803000000000000000000000000000
def rootB109 : Nat := 0x800000000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 123
(br 135
(br 91
(br 89
(k 7 12 0x19b4f424768fda091d9c850652a9c24eb1f276b3445d9a3c57b1d9ea148087ed052d8c8cd3f66221c448ca7320e7aa519a444f9988f97589745e3a25b4f047d5741a5896c451da9cf612c513f53cf126e3a2534b8493f25286d2dd64a42c652791620ca6152bc59b25)
(br 65
(k 7 11 0x23afd1da425fa86a147695b2515678a1ab51194f5317e83450a39953293c64aa511e2b4d1496524c53d535257885ad4e1acd1099e8cd424e196a3a0e70929496b85564761ac526254e7a43531a789ec049ec742d6c73152892d8c92ab59ad5)
(br 145
(k 6 9 0xcd474459424f55ad5097264d139916c515a789432519a24b1f56822d57315c875a2c4c4e155a1c689253c9fa736294c5359a524a6cc63a4c5fa3c64a9b)
(br 153
(k 7 12 0x434c508e9cd8b4d08ea2480ab4e6d50cd354c539cac3c4d5ad90958cbfd6ce68f142458cd2952e42d41263290f1adc744352e3f5251e250c751298b548488f285faa50d528932f939b2c98a1a2649d3c64a3c50d5a83e87344a7411ecd78ab4808c14c61ab96a88f21c475127c9cd8a53092a847ecc65229b1d495e229f29474428609e64a5ad361a9b)
(k 7 11 0x2929588f10988a3ac59e828682a592826dfaa549434956c50fa4491ed59884c9daad1dad1129504fa285dad511d4bb143543f656c5a089eb161221a9eb55da314a568a3c688ad6a8fd2131f4b51d6294ea673)))))
(br 101
(br 87
(k 7 12 0x24a892948ea7aa093268be45363a494334f6a19497226c8b25c7b8687d22c7b6a87ca64608d57ca346a9eca621aa0a034d0d580a944f5013459a284d17ea1a4053d6abe4e73314b8485abe43da959a1d4b52963ab318227b0952852caca69094654acd9aa222ac536669727a8ca963ae3)
(br 75
(k 6 10 0x88ad46a93d405317ea94a096aa78ad2d66631452ad434956ad9dc74296b37e98a0e360bf4c5528ab266e34356b090e6718869e280b547d9a2a521a995694d5a894a0566cd)
(br 71
(k 7 11 0x10a4e9aa62c74609660e74d4ed2a2cc4ed2a2cd0ab17e98b091f2535415ddfa08b3ecae8bbf6764f52513d4c6762c62efd84899a2f314953d4663aa518a112936aae456d4b5347b29468be56245c44a4d7245d66cd)
(k 7 10 0x294cd2b44c59ab514ab919a2957273062a62a539aac569825a860cd4f94761a19ab12e4afa9457c867185cd3666b598a6c62871912fd355225c8928739893b86d8ce34d8958fda7a77310cd435624356af94985ac6c4a61266d2c7ed3d667f))))
(br 89
(br 141
(k 7 11 0x4cb144f54a5a93d49442d3c8f27278abd7a23c9f62c746290d8ba4a2156aeb088a5287428c5a08c58b9114756a76ae44d5263d8a0879a6c94b53b53e1199aa829ed8c286534f27aad0613c8613b542fd438ed29298a7aa5c5d1ecd)
(br 71
(k 6 9 0x4748c98a4261a47ddac113d4757a2e5da27b0962c443ee62848a488529633538ebf4858eb2f475a12c5336972521a1fb093366a314a08ad58b364b17)
(k 7 10 0x7e9c64755a730c939abc1ce125c94b27b537e8b92bd827f09939926192fd0ea40b04fe2174f21a4c5fb5b272889fb53438c13f44c95a7e9cd3e5323a1d684a664a324b924a496128eaf454e12c58889faa70926a92bad8223a98c8c8ea13537e99c7e9251fa49623095e843529a5c25821e325043ca69691bf59a7b)))
(br 87
(br 71
(k 6 10 0x14d11a64be4c10d56498246d253559a63052c5c2354a7ca1d9a25c68a957a1f2752944ee7ad5649cc224a55e846a9456be59a1e2591c33564a4c8e89727aa0a9aa566982e3)
(br 61
(k 6 11 0x3f5253343ea1ac11c28da1a6a9e223e869f7353559212f2943582246f11f6e166ab4869097e9aa4cca489b92c8d9a3f4ed434d560a841e4973c57a1fb5348d9ad1)
(k 7 12 0x21acd4a8cd509a29912639ab4719d6d53045e9a21d6bd246cd92886a24c91a2cd7e83ca4675af486886a4c739a96ac92467cb355a49492bb50d1255e8b9768eb86ce5823047cb347c9d6ad1013ea1ab96a94c182952d45064a334f19eb56f20ad528d17c9cc70b8e3e29e3355af93acc138e1a30464923669cc66a4660b8d431b)))
(br 79
(br 96
(k 6 9 0x5c87b86a6c4dc8c8490d3566213d4950d6abae7221aeb1da4ee1b0942b4c7090d7589d43475b54f638486bad1e83)
(k 7 11 0x99344499c71b2323448f38e62fd21ad511e5087b4183c99c7f4dc94529fa434509d6ab6a8732331d3ac276f129932cd26a4ce3ae156b244c8d3346221d670ab456b34d18d8eb3348da85aab514a14a7314a83ab8569cc39b8cce38455c4470ab455bf4d52987338c7094e361c669a241ce6669be439a951ec518a316225691d3b44f646758e398c45aab9))
(br 85
(br 71
(k 6 10 0x14a75862ac7093848ca4aeb60a0c758890fea55e8a564a4c708d56490924ae162892b84869fb0960b8c2e536324c51aab91faa528276a12c19d8ad0a6d523a1ab3b29b15d6d3)
(k 7 11 0x3858a8318287091b15c22b4d55c86498afd262d552982759dc708ad304a7b557235456da686ab4b92a6c5758b93141f2c5709d6ad3f4315d6d51364955a9893952e1a5ac70a758ac14394c315c25c8eb21a62ae46495a5c95362a1ca71b))
(k 6 10 0x2b44c6529bc44285319493a86bf44ee2292a3c27622b521a4a50d4391e4367221aeb4250ac11822d622b9)))))))
(br 128
(br 142
(br 145
(k 7 12 0xd53f45b98b3f14a2ad8a316222acb76a8b72f4c57e850b549bb1637410bd5194d14d56b146aae53e3f456d42d557825d7a1e29b47e9aa50ad26d2e50b54c55bccc18abd4685067e855589b788378f15bcfdaa314d588a5e1ab4d7e8318cd2154b3d52636a70a93c45e8ab5bd767f25)
(br 105
(k 6 9 0xc51411cca947af453c4413b47ab4b3648b315640a5d8a314b35ebf456848a5d8a27e99a6d7a14e4d9b572d5)
(br 120
(k 7 13 0x2e45989dc5d255ba949993b11b4d08daae9e9da7467966b97a94d1d55acb0b3099d3552cb7a94a059aa69af512142a768b8df55a955ac91335b9336588526ea58d8a12b42dd02a592b342b4a7978b329636bd04bab59623ead6484b957535073b25e9dd4c29a9b3789b4bccd6e4fc99a5d7ad5)
(br 140
(k 6 11 0x1c75b0a719a25d7b0997d4c7e925569be535720cb39a944292e6f8e6ad08f4994f56ce6b1b368a14d39adccb1565ebf6a609765a9442af457b35c72b0af11eb7668ad6497225d7b33)
(br 100
(k 7 10 0x15a12ea565d3c11f2b7ec2432d2f330ab5298a2953b384ab56b7c1aa97538cd2951b09750b555e46d6610b1b5e865b146588f6fa9446cdf52b542968a2568f37e7e294eb2ce368555d04355562bcb33e8ad38d162be66073a69c2ad0a6af2adbf37)
(k 7 10 0x294c514a2e495a3ea56a92b62d141be63529725e98b3f14a295aa5e88562c6c22daa7e8bd928b9314b38d9be5748526646d5651b149295e70b34cf50cdc398c554852b2c37c6d9a444fd29f1b13a5694adf558e332c5ebf4df0cb2f4c5a68c52f5fb330b30a3a7b14ada9cbd2f2d))))))
(br 145
(br 122
(k 7 10 0x2727eade828d0235e2d15b89d1faab46d8a9908da5ab7688b73f51b62a942dd1b62b8450d5a2adfa2bc9ea9e36c915a2052a46939505422acaf6489727c39aac9da9d8a0a746d355d484a1cf57257541494a493d90c5d6ed5)
(br 102
(k 6 9 0x29cb313f6491b52a5a0f652b864aad11b528a596a4ab7057a349eb2636fd1724a95a136b7989fa0a59d96e57c5e7a12a50abc56ade4ad5)
(k 7 12 0x192fd2cabd0952b4a18d8ad2856ed508d96e53a3446c84a1cf5aab92864f52d4956e4b4508c51ad57254f636a51823054a4ad8a256c51464f92ec127aa6a42b715653492a74fd5ba6c559a613e4d9cd1a2ac484e68d9eae5ab31055a95821a2952944e9573508f9a557255e82acb9a0a8cb7157350772b5572562bac0f6978ab51cd452d4155c957a156ad14625d6f2d056be54155c958ae1)))
(br 139
(br 106
(k 7 11 0x3245bb34535f628da6b908f649e2324f1a28578a711a47abe6ac97a8b71cce31e33366a5c558f15b851bec55946d35ccc4a2843946d35cb042dec6519c612e41a9c319211433539abcb19c6ab64855b242b68a2069ab7788418e651d15f6a5)
(br 160
(k 7 11 0x3245151a12f4564abc32c59bf592f507e91e8d19647a5d5e25d6e32566cd192699564d52e3f53549566bd15623cab4b8a5a1cf559b147197252d567894d62855c957a0a72ce36719e34d1f62dde3256688325cc90e63ed034546c284b7959259daadfaa5)
(br 70
(k 6 10 0x3f45b90a7ea943057269992295fa272af2dd9b45069ae61ac51821faab5e94b3ec55b154a3f4cb304304a65191ebd57cd4a685cd35e22b4a72bd92f5)
(k 7 12 0x1c3254f4929e2172fb34e2218afb708609fa56cad934506598b457d871d0cfb0534e9562acaf304a515a7aacd1f4b648ad11e51af6322f5e335172718e1434b91c228d4a59d15f6294b92f5e224c7ab2c4b8e352a9c52d1e23cbd2f8cd3d49ea6abd39acd932f))))
(br 136
(k 7 10 0x28ab92f428dc2c515e70c9429e5eb852e12d11b4586ae42cd8a4d52d5eb85f61665eb85932f1f6698eb385255e828ab37db858a34cc98684dcc4649a608d4495ab97dd15ab1f09bc34fd31498b55561bf453ac62b85931b)
(br 151
(br 140
(k 6 9 0x4d4a08b36787a99a8d19a97a6a9410ab36688f1ccb37ab24166c97a8b724ab366b844959a23c599ccb9848b328c2a68f9aa5dc2bd)
(k 7 12 0xcf1beb3a2a3e3d535908a3928b9868b323e8dd04f90b728cb38db865aa10b32f64a4cc3053e731aa5ea8c6697ab38f9094d4d52f61afb04cbd4cd0d166a948f8a6a9642d55b890a95722951f4357af1066a1a935684ba95962a486a42ad4f93b19a531ea5285ec6d9a9319a86b8d4e1c27599b4129c75c7d2142566c9))
(k 7 12 0x3ec3ee4b1f0cf9684b55a7a98a9f648f52f4c555c6c86864bd4998a32164a84af63234c649d70d192f51be2b4df7a8428e6ad37dc2146d3282ab75b1428c9b9e27dced4a14ed314ec97a8c93055ed5266528ab759c2bd8fcd4698c54b41c275b168296aac9695e758d566b263e4352d137a289d2b64a868cb96aac57a5a355458689d8cf96ab4b366b2636f9))))))
(br 142
(br 140
(br 126
(k 7 10 0x99a455a2956654cab23d62cf07aa3562569274cc58cdd4a4a53749d1722e25e6ea550b2c45d5e5688bacd0a1674116647ac4a0a85ea1664795741156a111eb152b245889135a62244af2b499aa6b1478399c7235989986fa9ca4a2c5d42cd097568e3539360de9b29cd60a5b18e669caca2aa60654b9a745adccd1e1be92c8d66bd)
(br 136
(k 6 11 0x2e4b591e29e6a9288b246a74968aad091abc8516667a46a31234da5c93842ade46a716391b7e8a92af459a461f4eb8f92f9694d14656e46a9d154193849ab4b30b755bac339465b9a69b2e67eb5)
(k 7 12 0x13f27ef116acb0cd2f56e2a4b9334ed6589fa855a3b4ad2f51f3926e2d4cd2f68b2528aa6a7e4c478a5e9edf23e14152c9d962f46694a5ea3cb9979be2ace392c2493853a2ebd0bd99adc998b176a2ecb0a28b9d645cadccd1ead9c8cd2d4bd12e33e9f3314e5192715a73498f52d45ea145364ead3ed4e5e17a98ccdbf0d)))
(br 134
(br 120
(k 7 13 0xa694d65ac41273942ae4a687d65b24125589335ba6d9e6485ba2d25166df6588519ef55ca742cc3e4de4bdad960ab9cbd592ad0b333c6e09ed5e369db2cc6b503aa3e7222f394cd6e4ccb56595326f5916653d3e3633e4acd1332669b0851d479a2ab52e26d9e4d5394dd66bd)
(br 155
(k 7 12 0x9d2bc9724596ed1d725091569722cd7adf0ad5887d4957a28c8b628cf5cb4c2bd964cc49a6669a2d5a2acaf6a8af6fb244794619ead978f93accf2ce362669b19ead6582cd5ecb3342c53666b3e4a2244ee5e973adaaa11d64bcdf4d87c9d67725c9fb591b136d524e1f2759dd0a4ba8ccb266df318b327d1110669966ad354759f25793e5e99e3e49f33d0aa329a98b7cf2b5)
(k 5 8 0x15b2f0b5315466a95a4e4ad444d5a9c9c2d4bd2e5462e4a126daa4e55b33)))
(br 136
(br 98
(k 6 8 0x29c9f172b50895caad2d0e14b8c92d53e38557371098fa4e25e76d327a4f56a214b728c91a089f4c4b1a7f3d6fa4b23)
(k 7 11 0x3c4d34dc2d459aae3647c678b559c6de208576ab42cdbebd3549fad66e1f45cbb437d7a850b9558df5eb5426cb931a7eb591cf476829cdf55b24a095d2a6461f5a6b96a84d9f46f8d354ae56b3115a6797a1d6bda082dd373f918d52ac599373711214e8915d5ea6e7f235a891ad465ab5e22cc354715a867cecb1c8d7a9b2463554575ab5a725))
(br 132
(k 5 9 0x6f859a9596ab1faa114a5aae46f9fac517205ea5e92fd62cb4256c57e862a864ad3)
(br 133
(k 7 9 0x4c498cdd2345c6f85ad255a2b453e72a337d8a334c526eb592b8433c33d96b59b89bce430952b51962ddaa979693946c92b3cd591859c6c2828594b2c57b5592f50b59b867997371465b84b9ac7d6593959d3dea3d46fa9aa52362969ab509b5bb5662f1)
(k 6 10 0x2cc34d2e59c5d4248c5ed04d319a69a864a284cf0df968aba0b2cd30af2acb3a0b25ea244a115625cb31a6a512b52aae2f4162891a6ea1141658a962aae62fd))))))
(br 100
(br 134
(br 87
(k 7 12 0x135354f5135a29eaad111298fd37d1139888ab424e2278cd4b53d69a8910b3d86ac5d1e42d176f87365a5c9a97a0f645ce7455684bb2d6a4ed4f6ab041426fc6d273991b49856954569d465ad4508a156b5666f92129a8889f489a29351f642e2f45568fd22ead669291330b237177a8ad12ec132d6ab3)
(br 102
(k 6 9 0xb52c44cd433d897a8526ad11e6a96a55c33e4e7b56a7c6aa2e9786ac9d174bd2e2364a6967d8895ab56620638dd7df2a703da37354a4489632f07aa3d63177e8fb12f172d55ab3)
(br 122
(k 7 10 0x1ab3125c1cd327e89945d964c4974a42452e98c5daaab0a71e293a7cf667893b552eb1055b3c9765ad42c4f1a68b567878b2d2f29c94a5e1ce167b0cf56e5ed34bab465a3e2663607fa9c9e5246e1611f0929cb512e99978fd07325e5e99085a452ecb2b62eb3)
(k 7 10 0x9f1964a84a8d338d12536aaac4e92a628974c4f96aa9c4c88bb052a45c4fa5e71a658ab316a1cd662cc8bb15fa33c973e44aac449cfe4b89162acc54cf943838a1d2eb56592f0a14e97b3512e4f89ac9d2f45d66950cb4392eb560862a9c7ca3e8baadbf09))))
(br 122
(br 132
(k 6 8 0x9740897478e6b30fa478af282ab5098a14b50e532711e506871759bf47192745d5625c48a955e2532f0e6a1a971715652e532759849e9a7d0fa47bf562cb)
(k 7 11 0x9aacc509235393d14f4f59ca425daa11eaf28ab311eaba0848c42d2d67411235392350b542be8619e8312e3face9eb194c5c478a75091b598a714eb3978459413ea84b310255a9e4629ab116259d142cd96ab07325eb3a5a668f8bc6459839abcb38d822e8f39b845995ef123645ce147c64598a7acd5f295683ad2350ca5aa45d5d2625991f194a45696a22e73598b357cb5970b))
(br 126
(k 7 11 0x354234d5578b366a845299aad14ac5093cd55e6692928a9a8cf3e59b49568cd182ad9e8b32958b1b14513d9a891d868aad57c44141529671725a4be7b1162c2448a122cd09428a7284b32f450967090a19191748d5a166652b57aaf0af2cd4258b368a32cab2668f24e1ed1ba2c8c8d90947cbc2ce9e14efb2847d94eb393ca54b19)
(br 132
(k 6 9 0x938a54bb2c599113049237cc19d8b337e32bd0a72bdbecd098a75966f84e9574f38e2216159b2cdf0e359c465a0a53e5564bca5c5d66cb14edf0df2c6a5a3d4e21d1755845e968f1cce359c467ac5)
(k 7 11 0x3544a4cd1be6683ad14a570cb55a98c2c3366a9699ef90b34d57a11e85ab42855e53b7d9b190cb3e92a274ab56870cd47095f45059d155e0f697cd5c3191d613b352d4978f69570cf57a49d2d2474528aa1bac9183e87d5a8d38bab5d73d0fa75cc5aa167354b47d96a1ec8f5384f89723e7a514b5562f44bab42447fa58e623d2f3d16b2d59b858b11)))))
(br 149
(br 132
(br 105
(k 5 8 0x2f4c52522f51f25039a7cab62855c957a285dac104d98a47a957a0ce9727c8f2ad82fd)
(k 7 14 0xb732e8b174bc65cd525172304cb7185e9eadf22efd55d041739dc956e0c5559535aa645096a5cbb457866a0d6a18b614b8a9d2c7318b6149556a519a3356af96588325c7c94a5eaadbe294b731462af5fb2d1c225a92a3d7a156bd2d5da0a1659beed5c9414d68a3b49acbcfda99c7190ab608c5335be314226c2bd33cacb0453a7f2992860ca5fafb))
(br 133
(k 7 9 0x1825a97b2514556b349b8e128acd918e13365af9070cb57a25aad252cb6685155aaf6abc46096a4656e2d49f232b7668c1708b75cbb44966e2b4d5252b791870ab4cb2dc50b565a09767ab42525b418e6b70c2768b12d662cb8c8ad2463db542bcad94b2de2f5)
(br 139
(k 6 11 0x67ab4c124a294e12e55a608ab6abb456857b364a335aaf10ab6082ae4a62d0519528a4a328d1f68cac43ecab2854a4947db4446a868b41142d5578d5232cb315ea4a46abec39a526ac8d9afd)
(k 7 9 0xb796be5414a414160a84c5939ea1234198aac252c17096a3049ab7c4295e55c957a1624bdc2ad37d9a07333dc25cab5da1ea11eb16697b2f14a9888f2dcbd66bb4296627a8b109758cc41f562a166ca5fb19))))
(br 156
(br 134
(br 105
(k 7 10 0x28cad2cc5ea226ab148b9da12951b55f6c10d560a6c928c12b666304ad0a729b54a38bbac14ed562bd45e8ad3d6520ee34ab45691e8d11e751f62362e853162211e5191a8914e948a728e2eeb13655b05aab9)
(br 120
(k 6 10 0x16ef5056963274887ca54ad579eacb222b9023d9e59ac66a22c5b95a9915f8da9df2cd24e25466a3cad4b84bc5cad5984dae59ebd)
(br 125
(k 6 8 0x2ccc50ab252a36ab0460a6c2b52e598ad0918ba5582af0cf2ccea538b31da2151ac1314448a360b5522b9067cd56225e8ba9daacd)
(k 7 11 0x1453143a9be45b5432d5e3152575be4a9ca42e4c16a8d5858af245f24947c982305d6d53d652a119e132f5658eb629115c97a1ab174887a966354f55698a9937c2ce97174b8cf2ccf924a6f8973ae2ed50ad6799a2bcb73e4eb6aca5432d1d65797211775b0433dd638c8ba3d9ab19a8679176097295117a2ab6221eab976810b48b7e2225c918bd157b19))))
(br 136
(k 7 12 0x910b36fae447d171be53b8633350bd8c8954d85ec641d4955152ed157bf41373117ae111a2cc4fb3d56b94a93d0bd91ab42473d4c5567dae448d1a3a95e29cfb5cb468aed123568bd17a9517aad7582acdf3b536c10fb60a56620a78b97b3d23e2ce37e3f239e837e7a76c8c26d232d98aac98bec8fa6248d1724645dd6a79eb4d72d512d4b92d698ab22e53b4cfb5c9230539568d9ebec25dbe7dcb5c2c5)
(br 133
(k 7 10 0xc12f4579665155acd13116e57a85aa48ce16292366be4246ad4c5aa4c49ac64196af9ab459af11a24c52e34466c95f6384cd12a46ae632ed0b72ccc51439f8b768a36464a4132cd948b768c8c948b768cb5420995bb4468c6c5b96729788a0a34e119a5cbb632f5)
(k 7 10 0x37d665892f56b859a32ccd0a34aae5da057d14cd589453357b2319aed7ec6415acd355e22ccb92348ca4ab1172d57688cb3ca0962b31567d8d1918fb28668c8e8a6aabc4648d284d5918ad2ccd57db35fb17))))
(br 86
(br 177
(br 140
(k 6 10 0x3d42173f4be9ab11fa92a8abd12f4954d939eaed14545e4a19b4549616e10eb384b59e9271c33f92875c968b110d137d7a7a845df6bd7088f2cc45d830d758b13859b35)
(k 7 12 0x68cde36f92463c62e14951543233ee172524a28afb3c617211aa3066a26b276985ac6e6e495272860cb4899b358d849d435992cddf2166bd11b66be5e233c39becd31e30b1e22e49b69cbe430d062abb3b86893c369a50c769232e5a33726e97c368a196628e15acdcd31c2fb9a93b16a78c6c699e32f0fb4aa8a5a9aa62c8e7a14b49d6a32de2af166919234bda6eb073329562cc4faad6a78b864b11))
(br 184
(br 136
(br 112
(k 5 8 0xa29452d67a8cbb44b8f64fd6b2d16a48c91d1438c7346c8491d2e7a3ee5ac5)
(br 92
(k 6 10 0x3ec7dad4b293d5a8fb28723a2bb475a4e49d2a3c4fb14e7d916428ead3a2834d1a510d3469c427d9e750ee26c8724c9e5150a691a6795ac3434c5acb5d6d5)
(k 7 10 0x1db454b496b14698ee4b49928aed4b94f0d4649a92324d6a6a8954d44bb5459926b5938d11824b87959ad459bc44b9661d47b2767360bec3da7a0f6fb68c8e8aaf027686b59688fad5aa1ab174645163e93a3249e5ab516a0eeb5938d58bb4e1aeb)))
(br 134
(k 7 11 0x49c7ac842d4f19b9338ca423acbd96c2c4650b769495156234d2d6ac5c93a3616b1b9b86ac5c3cc9da619aa12465a0d3a5a36f53ae33350b53c596758eb1e2cd8d866923373c64e49ceb244cd96be49ba9e3e6761f6fd1f2df25a7dd0c669f2d59383dd0c969a6b3276a1b3deb29)
(k 6 9 0x48c7ec5c17ae11c2f922ef596866bc433d4253de2f5948709734390c2c4d5be38527a68e1236f585814259a964e7aca5fb19)))
(br 140
(k 7 12 0x7a9c32f135a98cf21b3da7c6c56e9a9ec9ca99270cb76962f5386923b45caf4e142d3512e5759eb4ca69f33042d2651b852776849b866a0a3535c2fb929fa42deb3f0df99a362c499aa6fb9489497afd91870a34b18b88da4cd30689ce3f531f692c8e2345)
(k 7 13 0x99a4e90c3475a4f110f52872585850ca5fa50c6a95670c945a82adab3f75cf45863e22e6522e68a34b518a8b12e3451ae39e95f0fa598d5a1d764b4588c8c948e142e4229a30687274861a0c59aa4ae105796cd325e919ccea48d162be4b4588bec92a164f525888bd25e93d345154393c4466be61af1))))
(br 79
(br 184
(br 136
(k 6 10 0x304b91729524e8c9a23052afd1a2235721f691ae4ea4650a2e52aed12d3ed72d509b868cf4a8988eb26e1b575c9a2b50a76992d848fb2d5724f447cb5c2c5)
(k 7 11 0x344ab0d133662a103456acd8d8cd2e4c50b57cb465a3164209968cb46893798c6deb0b0c5a18df1567dbf64e3b63f090ed26aa6b36366f89899a7ac8dfb1911f1e2355a727182304b58dcedf226e6987b28d6b6a9fa305bf27067966a114271966b5669831b9a87aa32789575a8cd9bc6e170d))
(br 140
(k 6 8 0x4bcfd24f111fa76b44759354461a50493a5450a95fac110e37e6a4d46fa36877686f9fb2349c5b9fa479672fa686fc2dc2cd)
(br 134
(k 6 12 0x1be8324a6f9da7c862a64ed37e2220daa1be26e4b35182ed182f9508ed13735136f94456b3721228e424d64efb1724945991e4c9f31b66bc40c19aa22a3939093d460a6e5ed3)
(k 7 11 0x62aaca48ed4d5239886299a8938c66b4682a10f598868bb6421ea8dad4fb92c2ca1a5e0c555d04d31fafb938ab0e162bec23e5ed392c24608c14a89d1f495988d36885acf44f56ab90fb5cb45da09b6096b311be7d8225573176829cdf91aac234811f646b59eae5aa2acd33545986ab4d36274cf4a89bcf46aa6cfa275a2b592893c24559f62ac549beb59eae49293d5a9257db858b11))))
(br 140
(k 7 12 0x37c7db842acb36fc2410ec1888a2a6a8bb04cb58888cf545213355ec3443596f51c237c58b2e6acd28237c5999acb9a9654f45ecd4e24bc33567351968d96f414293d4c622ed1317694588898b2cb712a3ec4a91f1752b0422ea53b566cd14a45d23a29454aaf682fd)
(br 134
(k 6 10 0xcb7c82ae62d514560be5431b1da6fc444bc88a8e4e3f4a328a2ce6ac10a398b562ed3059b7c59bf4d59a86acc62efb1113e59613559c6ccb6692726c8bacd7af1)
(k 7 11 0x167351ea50662ab1662ce63231230b791bd6630b060967497ec5c3f5a634c9abee4f09091bb68a51535628a2b5425556699f6fd05ba6c892e68a304b72e5aa2ad2aed988d528246af4c53c4a09e31b0bd2e5da0fab71f6bd15629cdf46ae5aa3ed4114e5196e8d62c8e7b11)))))))))))
(br 147
(br 132
(br 170
(br 96
(br 118
(k 7 9 0x12eb52ac28d3e1e6bb878a30ea9f7381d53e81244399e621ca650cf33ba3556b90f33296a1b54a4d4ea4a541a789727c1ce6a29682ab95a8425cfa14355ae50d468652d54213343c3c9f20c9d9cd3abf)
(br 126
(k 6 8 0x3eac450b2468c4468943351ce408e72fc9aa82a14c8a6afc9758a5425c4cafcab88b1488a6a26aab28da253455d045797f355083f92e39cbf39aec1cee339a8c7397e7dabd2a8d)
(br 134
(k 6 8 0xc91934d1922cc4b97e9570cec32d2e48859b85066486f19257166519ec5fac52b2921e648871669f2de71a0c59b256a4b52a0e69f11a58a544696234a757f35)
(br 98
(k 7 10 0x2ace387839a669f5fcd438c34a7643956bf9aa34948b78dad30e346afe6b5d13246855b86762ac34a64e109f9d89f798f355a366a1464ea644ba96533d0b8cedc238c274d24cd945c9c6559d42e52a38da28d8897111b7955e6a2deb8d0cb0897a1d4e532d)
(k 7 10 0x7fa52950974a92941934465fe7189f5ca3439d5e10ed339d464a4cb344a69e6e34b9f49a8b32ac4aac43a53a9fa682c69a7d1fe5c825cbf249c74d4aa362a38c255920feb3708739cc234e69771cec2048d68833a35731113a1d48d5c8a12548d71cd45587f25cc62844fa54e654ccf47ce351bfe5ab5)))))
(br 89
(br 136
(k 6 12 0x3f4928952e65a0ca38c94b9a797eb50a1d9475968708ea43932b532496aad29a78ab13e9d5f8bf1464ca5dc6c5)
(br 142
(k 7 11 0x4e9f458902b919638d1951a84284976685592ecb232f35a891629c44654a38d9a2fd422d5c32521e738916998a2fd3ae918a2fd3afd0e7a185ca04911a655ac67a5047e9966fcecf38c8971025891b3cd426f39dc613ab1142731a47ea457e85)
(br 148
(k 6 10 0x8564bd4c5334244750c9b0a561a25a876290f6684eaac428973eb25eacb09d314cd378fb2acaedf070a542867f3da859a193313844cd058a162c92adeaf3)
(k 7 12 0x3f48f9c6748c97e8bf38c6687f0ca9786b2cdf70cec38dc238d6216a41a04a11427b19ae112a3db2438dfa7a91b2e4e366ac69a0999eb14368faf516264bf471b3682f310d2adbe2764a7e8b97985321ae932cf3b78d31fa8689110aa18db25ea37c9d1bf0d2ca3f59258c6d7e0e26f8c5799faab162b9038a55c30d0874ca8248842b24d32fccd58c6e7a3f490a821ed4270bcdc735))))
(br 103
(k 7 11 0x236a121a7a8e250b2c3a466c6c205da528ff66bcd42bb0f34b91d5184ba9c41956cb648e969ac434e36475460e33b3d5257988ea8c8d9fef3688a313251c6c4d51d8d9fef3508ab135a9a3aa326a1a5e6346224363a9765ad4508cb5a95614ef323ae9445a6b911a5a93a4cece13e4cad439a669d9291b266cb509111a71b3a420c8e9cd3a24c835ab2e76bf)
(br 82
(br 101
(k 7 10 0x879cd6a2d54643d2528d56771f651853525a99cca355a1c51a7c2adea3ecab689d21fefb2ad2a3ccc943cfb3e87321d42af1292a6733cc3e8924cb8d5e2ac7494268d4c9aa82344a18e8aee35a98a97)
(k 7 13 0x505290d35c9a34d11d2c572335422d4e734da28512a628bb50a64314d1718d11ce999da3b250699f5763d5920534faece124ab14a81ed5ecd15e55b24429293fc4cd434bb8cf6bb5084290ed35c869932a113ee162834e9a9f29c4749266a4a71a8c19b351a64f94f4d5aa15a2f315e29d921c29d3ed8a3250f5d90f3ed72284c9344b955b7c0ff46d431d14228636ed5d89d43cd3628879cebb34d72e9))
(br 75
(br 101
(k 6 11 0x3f44fbb45092a3253a2768ea7464d4ce60652d857398c9219ea9d7984e9424aa049971abc1c53a3252a2658aab26a3cdda1a44199353888991daab1422c8fa81a08508d23ea4c812ae3ab5)
(k 7 11 0x3b4b53448e81cd3a96a64ce29cf6c50ab2ece2a7a1a2c453b2486aec7fafc4cb14f62fc58b44c517e49a7c7333bf44292a3fc852757e19d6a2658ae910271848bf4cd5d84a8fa1f5a3115a8fd15671c458aa30a1578f56487a9da162409959aa11fe768e33459a955d8c93347fa84a7069214a0a04b14a858b3542e30ff668591c66a8894d8eb456af3))
(br 138
(k 7 10 0x4352a12aab6584aaacff5fac44a52a468444eaab2fddab91ce79932579723ece758b3411a4ca7da61117fa7d7e2651d11d79a228d55b143a4f3538a73a4cb0fa53bcd26505113a4629415cbcd3e20470b8c8eb45462fd3229c9f196ab13e6597e9908896295578c52e495558c52e53e282d353bccdab5)
(br 61
(br 166
(k 7 10 0x13acb1ea6599aa10a15789f13aaf6588d9c6a70ee8c9ea71a859ab11922c438902cd4a84a90afd0eaed0e63ebd41e52a4650a46dea2548571b3542bb11a46d0d38d62215423b458c352abf0a1235ea1334aafdda284799970f3ed9ab9)
(k 7 10 0x1fc3253a9f658a71f6a327d9ab11dab903ea85ea252a1768f32659a6287fa64f319a76ca52abb10e18aff4c8ed94afc5c8b93146f99ac9538f51eaa10e750b34739e6b957838de637dc2a10993cd9ac91c6e75d87eb8d7f3f))
(k 7 12 0x284fb20c264fe43ad46599a3a56a5ca7c38d414c8c9264b113a9fa6a52bf0bf4c866ac5be315e6a70c5798bf4c816a93246caa089d21ea6730c9629da38c932656a7f658ed6faac438833249d99c5f992991925f972df5385cc6cf337d562228ed0d1338c6497e2fd322fdbe933cd5f3f))))))))
(br 135
(br 146
(k 6 9 0xf365a24a5acc6094b88a3ac50bb4494a23eab6093559d4c07526542b317ec10f62bd83339ac3432c5d9667b3cecaab8bf2ac1a4feb3b18c12cea6e3)
(br 98
(k 7 13 0x12ee32cc13e832ccab96855ca5358689727c4caccab9eb045f8a524d764f966df135a7852e5271cd66238e921f28526421d664f88755b067af30b32e63ae91f2294ab38e3a2ccf94f49ecc6524c42cd3252b8c98a7aaba0bf425e5a38e6a2832d29ea5cd66311)
(br 90
(k 6 11 0x38e932d4d471cf49ac344e9565c863166579a653869c74d2631113b535112e65a27aed56429d361ae91565c8b14761a71b2c9e956089a4a334d4f57252459cf499d35c6f3)
(br 82
(k 6 8 0xd13b471a3acb2622ae7adf2322e4e3a4871d3662274ab2e4e39ebcc4193a4f57254cb98eba494931558ab17683509292ad963a531157194f566142c1142bb2cc1f4a1578a14bb2dc6fd)
(br 154
(k 7 10 0xf93045e9962f4e31dab979855860a349971a85fb4908d689822adf630471b344abf5673d0ab4a8c10e6b30e64393ebf4e89527460aac799beb95e89d2e465b8d9b31087418952995317f6b3d85fa0cd32cce3ab8bf2244ab045f966255825312a2ed4254d662c4a127c875f9edfa25cc12c6a5acca6ccce3658f91265dcc444d533f976c1296a9acdbf0d)
(k 7 11 0xc13346887d8cbf4599be2bcb365c347e8ed1622ecbf5094950566fd8c9a238cab19a7eace7a0a1438a13ed341ed665fbf447566df27694b2e1a851e674a222bd8212979cf46f9974d6693d1765cba5da4c42c6533d26238e334d7e85995f2907b5f8531767b3ed34cb37e1a95))))))
(br 100
(br 98
(br 160
(k 6 9 0x3f43f499598fd7ccf4294912ba7ca85fa256a50f371ace5a32ca50da5eaee71accf99ed84489424b6221cd672849ab8d3331)
(k 7 12 0x1354940e72f4c8a579cf42647e99659ca44a533318684e97a5fcc42e3314cc366a2f44a9330d1f252aac538ab7c94a9d92886a37351a679967293e67b4b2ca86a6a1f30d0b33e677619283da9cab14e55a944ed29659e61ce5eb33e67afb13e558bb3d87e932bb2ad4a0e7612c23dc4427ca13d89f33bf42547155b2d2e5844bd322649165c341fd96ab38d672d))
(br 122
(k 7 13 0x1673d0b14a8b1599434d04394f4b8d849afc1f52e39ace5e991028687d4357e10655a949729a9aa527b508911ec50a644f891284e68559bf414a7f25d763e4975585365229b41719f54e23671aecaf1f2ab5082559a3ed954d2c32d10b4b2971b0b5264854bb8c3faad66f3067aac2459eb3398ab12252d2ab33f848acca557842acc5ac3438aac5ab8d2ecb)
(br 146
(k 7 12 0x18253a742d459af4a5499324c4c14e9942659a21a434e34cacd6a710b5709820995994ebd14e5fbe6362661a2c4c12bca72fd3a274a5719f42ecab7c8ab52867a3642aec3dabc869fd9a2ac39afcaf4ea841fd7a534bd26279b35762acbb1e6b57c94a2ac5e91966c6d0d1cee35983f8e6b30e61ce1a9f13b27ce65eaed8295)
(k 7 11 0x2cce248d84e130458522708b360af4598b340879ace822cdc2cd0c14a996111264c19aa557a46cf313553b7d9b3112a1422ec3ea4d66857e8f33351d0fa50bf54a1e665cb51d5ac645999625e59aec3f9664a52ecb1f2df12e4f89d98d295984f95576c14a8a112a7112acb142fd0cd255c217f4b98a642fca14e81557f4b4b52ac19a8b302b9c6731fc9759b043b953438932cce33f95e4bb2d6b0d))))
(br 121
(br 125
(k 7 10 0x5aa7da34d1f2a6cf49ea4a4b52597868a94b517b25a6d84509153f5962d5a22249ea54d15e8e15058aab1424c4c111268cd57a26aaf1414acf4d16684eec2a54d43854b3d6288914acb14d9e860d3632953162aff1615e99a14a46d840d6cf19a684f95e5394f49a345794ebd9aae429457ac44f52ac17e8969fb6104eb8566528a32aca77ccf58b29)
(br 140
(br 166
(k 7 14 0xb12f4b50a32bd7a608bb3056a294bd3043ea04b169a54d117ab31fa7a9daa10c112a1ad42bb52820d4657a544ed06a75e8e91a2b39f4a15abfc2966217a97598f529542ab0d15a8a12d5da34cb30b63a9f62a34cb3282a17aae42c4f52d2b52952e1bc68976ab16a52a5ec6e3)
(k 6 9 0x2cb2f4740fa59d957a25ab5166bd70898ae5db4b0b2966bd3b6760b93ed965e33cb1a94b38ed247e92a5a9ea0bd235736738e2b41))
(br 105
(k 7 13 0x29474ad42d5ea988b59e8b12f64a9513d5a97ad1276b911da791d2f69211ac114ea5156f99eb149294d7a94f4ae3a4c54976a843e9724942e5d23ecf56a2948d284b514d50ae47d7a9350f98aa535d11a949f33d628d1146b93157a1d2b5262951318da52a176d2c508b95e8e91d33d5a846ae5ea27d3b28423556f962d045a931495762f4b5688f5304b5509494f5290ee43aad8b2d)
(br 150
(br 85
(k 6 8 0x4b9315d8a6c957a9513a25d2a5297a3e44bd0d6ad103f8eea55d9963b4a560a84529822ed3e28d0e133152cc1a53a46b046891a8ea94fec5)
(k 7 10 0x20c6289f418692bd67611419ebfc5194150d6657b8c4f871d0d7650d5e38d663fd29a5851ad4949c6b3252235c6bb3784f8e651ad47aacd06a10bd3867a1eab312a509a2b512abdb087ad0c59cf65217b3d1825aa85fe1c2b312a2854abb095284d152b049e8b7a8692a1ad5c697))
(k 7 12 0xb09a27ad34748b911268c6e93352b22ce9a2f54d558b09a34d4d637250c555917b08a71c2c51f470ace3614f672863eb3470b15ff3d172284e311a76ae6922f4ed7488727c8d04cc54b0a5d9a2369ae37a8c5224c11724a9822bca3448895391b59d2c71a0c1629571a5e7a2d4952e4719f238d96f5131769eaa123a1424c887469fdc6234fd7cb155741)))))
(br 142
(br 140
(k 6 9 0x2f4cb37c58942fd0ab25d961647d1ce55acca17e8ff74a942ca346f34da98a0d3596b51795a953558b5295c725)
(k 7 10 0x4f49e8c5292a142c6c50c9492c44628b952ba4598b55f9115c92523749508fd4945eba5110fd3a69292a86d2e70a5659fa142fd28711628b909752b2cdf16a62c444e94262bf5a2315d32d115428852d4c529596156c57e82fcab59a14294c555893294975ab2c5c8a52e556df9e8bd1a6a514a5cb15d341))
(br 149
(br 160
(k 7 10 0x6fb34609d22d4a5659bf2d17a304f90ab6085dd0d32e36284bb2cdf66cf46f9d23a455b0572143658dbb409555cc4e92866a2ad191966f93255a86ca17e50bfce31c61fc97528e6ab62bf41f2ab6f9faf5)
(k 7 14 0xe9495114f42ae4abd1fa769113e62a928a19a888c55254f465818aab27cfe1428526576738dcd56a4953509f29ddb1b69d2c7ea4a9a9357fbec709db190a114a2ecab27d82c5708749fa6fa362e50ce17f8344bba18e392b0455895285765fbf4df7c8748e9509a2fd9a89515e5fa74578df55af44a9a27495365ad42d55e558b54fae44b8b94f8c1264cb55b16232d))
(br 93
(br 150
(br 177
(k 7 11 0x9721b5b17286acc17e6320d32608ed14a55b05723e52f8684b95652b05c743142495195983ba5476a84c555870cbc97cd43d5424abe61a2329ea0dfe3b5112957225425d2a5aa044b8c53ba94a69fa88a35c6a307ca861a2948d5c88d2f49529556df)
(k 7 14 0x6fd3d3b29a97a4a536624952fa485c8976294225d672f0b333d42419562cdce18a912952ea337ec3530a37e9be434b9978b9316235b2de2236fb082652f3b1da3d4a594a847ea22e3b486fae4559c6c54944bb44315c30db2d0c5292a0952ccc5a9a96a37e8a99c731888c5294c10bd4a96a62c468612a43532bf095a9895a1aadbf71))
(br 140
(k 7 12 0x11721a0b3166675e94b657e88dd246fd6e7a17ae192cec7e8609f57a4552522b0d7091b142429d30d2e5db2f0858d88aa15be609d27ed04a9a368b851b345eb04e909720ca152bf5fe14a531066714ae91fac118227d0b1b12659b7e7612e4f566add8e5f4d)
(br 160
(k 7 14 0x8d0c18a9da7ed242c25f9c68d2f438d32cd8a86fa5511305da7ecc4295fa2e5dae91112f4cd9888d2f4e33362a1c699262ab7eb1458d7238d2a5e8a5255fa12f46e76a5accdf6284aa643e47caad8afd37ce92d9151464c9fa699569511b4c9d255b147f9320c54ca244cace3674ad4833d17247ca1143435582958a50aadfaf5)
(br 115
(k 7 12 0x446cb310a598bf42cc5fd2e62a4c5411271da6a64a4771fa6697a892fe963041d542fd17ae9a4cd44b9122f6c22f4ee2845a92eb32fd322a6254bf54d33311c642cd636276254a1a1ca53116250cd5fa45458cd5d30d0bf2cd3258442933630895a99a718d8b11c659a95fa3f4ed2f58214b3b74cf44a90d1f56a2767d3f54a668a1acd7b25)
(br 165
(k 7 11 0x4bc2c5826f93246cdf7a87fac439a35fa23455932f90e68d9bee162860c34b976afc929434bd3250d2f7484c9fc214feb308526566738d87aa634d2933519a5ec947c95ba68b19ac3446e6b3d51ad4446623a61a454ed26b0d3d63616276886ac5ea851fa3e61a950df868993e5fac51fa6fa3688a357e3b5350b186ba44c69a9ac6d6b71)
(k 5 10 0x17a76cc47fcf4c54947689727e1a4369a4364ac121a435dae924b112764c549a993d4969f1b))))))
(br 79
(br 184
(k 7 12 0xff14b98c445251986cec434434ee68ad49893386afe9612a5ac35f68cd347a8c16885c9194ad35fe17ec132d1914a5f9ea68d0e761a2b552c5a9726898b4388cb44a98a4662a315fa7a8b51fa4659a951967ebd474855be5fac52dd0418a4570a5fd2e62314cb1fee91a2fd46e923ec4b982771ce893d43f4e9304e63a4c169afe1b35)
(br 81
(k 6 10 0x711f4d114a295a2266fd4352ac11c24b98254cab46da2b51f6968d11dc9ea1a970ea275c2c15a92d5055b55b143ecb53f8d367acc7da82294254811d5825994ab5a6956b9)
(k 7 13 0xcb0b56698a60862aad968316a2acfb65acc1d32d4e8465c2b3868c53d55697074ad4b94985fc6cb90e93f525535357d8f52fe5a9d5999c5c8b98c85c870cd61ab37d84eacc76b04d155b7c236d15a9721c288cb42694a7ed04fb6287d96a738b539c833d16a2ace75c90d3f5424b4fb629dca09c319232739f66fa36d1608708a176b045a8e1629da749fa671671b5f9cc435d221a7360862bfcced3)))
(br 150
(k 6 8 0xb31662cd8a9917259ba4558b31672f4bb04609725f89d2e47eb8d66670871fc97598971fd5616652a5e5ecb21a559722e52632ca12cd9e1f2a0b0462c45c6a3)
(k 7 11 0x1f29a9fc3e5be8325e730c1444e99a8e99e8c13a61ad321a38d498a8b317f0d9ab9c9d8e90b386bf66afb1827e9c225ea3304df3f57a196b976c642ac55b044aaf44c52abf7e8ab0cb305573d464b9768b93e4e38a931454fd4f58a0e35fbf455b2deb41))))))))))
(br 134
(br 87
(br 61
(br 83
(k 6 10 0x4457a6ac8cbf17e3ecf166ab454e32bb2229a9aa494d5908d5142b31aa1b5ea0cd252ad36aa46cfd37d1119a508ab452366fcd4f535646c9)
(br 76
(k 6 10 0x1968d2469995ac92466099aa12fc6489f2b4c9918ad2f4cd325f6879335fa1c324bb5f891a66d53d5422ec27a4d5a9724653d5b1ab231ab43b086ab247f2ee96e7)
(br 118
(k 6 11 0x8d25cbf17e39cf21d4873851ab91a673939879f239d3915b699ce2b67591d162253523908fb2fc972358225c8d70ab4928753d4d5a68fb39c3a9ea6ac8e862b4d5274759a8d33ece718256c8e8aa1)
(br 111
(k 5 7 0x911428d27c11ab9489233ecc94e8fb193235095c4e88d5c89abed235097e87)
(k 7 14 0x334bd0a121e91a34ae4bab45c89756831a5c8750b542c5fa6a9f28e92d516223e5114394548d115e8bf2c69a1fa751927ebd44892e50b565248c5ec74234a1326427cd342f52e3d41db54b150ca6667d17a44899a7c93568f139cd33253a19a871337c9f543250cd9c89195b9a8c92c27594a7596608a2b245899a4cd5b6497b35193297e87cccc7ca534b14270cd55afb)))))
(br 101
(k 7 12 0x950da993b8b5324fe4399418c8b9da4338cee43a444a87f4c8875692211a3cc8d3f15057409321d47db84994f856a84569aac915a64ad4fb43acc27d5a2656a204991429f2c52a38c45e66718fe4cce34394c9192343891324fe7198c9aa227089accd927315aa346b049d9353c8eda9a46474d51024fbecb50e62d4d53d4d6995988711a4090e660ad94a6a9926a8ead5c697)
(br 111
(k 7 11 0x2ac3268b110bb888e1464f18ed343c66a264912b65315081264e63ecbf4991d0f3354facc4c93545d1a2449a94b8ba34993b864922bf4393ec12ee2d4a11768d324ab1f6932b85a97ead126c9438c12d460ab499a84a5acd3ef908d569921cd3e4743ca7cd62aa3ca7c43846af4e6ad0a2a84e6c9ad8912854d0a16a86b5fd86660f9568f964a1d4f23)
(br 81
(k 6 10 0x2b49f13e5389f5c8ed23448b5478af55b152225a8e14759a890875094e0ad31ad59af91ce2849116aad4384d50eb54facc23420572b54f85aa7c43a355ac1)
(br 141
(br 96
(k 6 7 0x264f90913ec8c5597e1f593250bb5f859b5592326471715650bb418d1a6485c9cd2329691acd3eb5)
(k 7 11 0x4f922d52b464a64254916a9322d4a738d5a6d1d222e916a8a7176bf4c8913c55b15192748d321c45d1a439cc39e2ea6a4d5a26abf4dd4b39c64c8d328914e244a16a873aed321774f4941cc6378942b53b55af909321cbd354c95384f92643ab56a3544a93e385263850ead9289329c9f0915f992874c869ab478c7450b562eb3))
(br 41
(br 96
(k 6 7 0x6aa444485dafcc93ea64324bb5f8910e69f2ed7227d5a8d0f2264875f8b15a839ab49f1328baed1a95)
(k 7 11 0xcd166c921e43c9f668bf0f94a91259b9d76224b364a64176b18a89d2d49959ba43253209c574687ca642ed122edf28d3b8d34f89dacc3256743438a6b247d96a5d87d1c2309d57e50d92b31da9a8e794c545f96a444f164be526ad0919aa768a8917c93b598992549f0ab5c992914545a93e4a9214cace86d5))
(k 7 10 0x264e9122d5126ad13739cd62b45d9ce993982bc3d3749a2438cfe3249f39b0429d7a39d762cd921625eaedd22442252659b24469620952da4dcebb4c86b4548e92229d92970ea0b69964acdaa284b31c6ab0b559b244c9565887746aed82192991224fb54ad0bf748bf4c9aa16a78a4d5b1517617ae91ce5da64d63ec445fb3749a247f43)))))))
(br 105
(br 81
(br 92
(k 6 9 0x13348c2d51275ce4ee2235b439d40ead51299cccc589ab173b89cca4bd44427253998897db550e2c450b554e91111126d52b6bd08591ac42d6b6753b911112d512242ac54ead)
(k 7 10 0x17a60843ad5422d51d62844b04cf162608cf889f55aff15356e72166b54f8a98a79ead450b163a19f25049c44d53bad4a756bac10ea7628205d62859f1d272f95abd42f86a97d5a21d66444ed222285da7cd14285db351f295142d5609292f4d526649c5c305aafb1174451a6aa9d8a91))
(br 61
(k 6 10 0x12e5c8975fac41f47abb5761aa9721d7ea10c55d8d528467a55629f1aa929f6b304897277142cf5d8cf598775f83c944629d43c86ecf4f87d28aed078cbd113e9d52ead)
(br 141
(k 7 11 0x2e50b1d23ead2eceeab1222cd92871725896a5d8912d5aa17275244bb429153accf56a4c599764764a166eb1427c95af55a8a12b5da9f09f4e96a5d89d255221b44490e5b0893ad427ca45aa096eb1f4b91ea3e90e9f2aa272d53b5427ca4476a227caed0a3ac2d8c6499f446926b92455aa7)
(br 41
(k 7 10 0x21c56aec6aacc3b8b9438439728d245822e495172916a81a51247cbb1db5b4692a7756aac6a8e935446962ad758bb0589e26f46ab57243846962ad0b946962e90de75a767cb5522a70d513b3990ec17f955355ea3a45597e62b549db05229f)
(br 151
(k 6 12 0x749aabf17e222b967ab4589666497630458ca459af5220bd33cc6499a437a520766f5ea44499cc46926678931cd7a7d56a5c9f1aa226ad3e842b3cbb08549ab5721427cca47cced22a7)
(k 7 10 0x419764893ea733c3b94e4f85cb3ceb4983eb3c4f94eeb41ab45c820d62b57583eac4b967ba4122b1419765587720d3ec10ad2fc6a8aaa4d5aa70830ad889aa735aa7dd63a4498a741ab59e14248aac3990648a7d8357))))))
(br 96
(br 81
(k 7 12 0x2475519e718e34ab841dc896292a12ab5758951f6c5708e118aab10e40ad5729f08fc44348faf95a94d4a5f61f325272236227cad5d63b57209d43912ab13e4384938cde8d02fa358a38d2a9770ab4758fa315c25c83852e7d8caec559192ac7c9aa76a850e1f2fb1da6aa84ee05e9332f10cbe10ed550d6c253192f9f2355433322e45e32bb38d2e91)
(br 93
(k 7 10 0x43c468f6bf077879921223eac57e9503f9f4952cd7e991da6483b4c74b20d1a0fe7d4ca84768c54c8eb1dae11dab9172df468e30b18bafc20ea6df48aac428c91330f0e6bf4a870cb470c3d8a9f1da3d859cbc7b709132cc5e9ecfa97)
(br 75
(k 6 10 0x2cc1f5aa5ab246785aacd922cd232f1225882457f3338c879c6e10facf5697a7b22e7d932768b30ee234e63dab5c2cb)
(br 79
(k 7 11 0x2cc2fcf62fe4a43070a0cae99855acc7cab4508f23b4d555ae426aad558ad64a1ee121b7c244156d51aaed218b529ae646385060b56aae49121c314957db85667f1d62d58a1fe489dd1950862a444ab8566444ed1567db54299564d56b3d0e95a956771116ac65724ccfb1beeb1dab91f63fc7baab855a24acf4cc359c23fc9ab8666772668da1d7e73)
(br 85
(k 7 12 0x8723e67a0c9283b90e8d5aab413ae12e4de19210d5b23032b853a8343b7c658d50df75a74b208d6589d235bee1418e3385927f08d7082d4d27c93b3e5c29d2b68f8cb1c27cc6d9e8d56992730e6234f9246d510fa9c7c2529ca0c5f286f956876a147350966576f86537c445be768df1f6769968a2fccb1665097edf9aa74bd1da851be5c97e71b54fe91)
(k 6 10 0x1929d0736fa1e37c4e9cd92a11be196cf09d299be65ccc96925aab8ce6ad0eb4c8e333d5a384913ad62830e14195a5f8ad2442d55a649cd0e3242c62e6f8b17da44feb3))))))
(br 78
(br 81
(k 7 13 0x4a942cf2ccb90cd918bd758669bce7598bd2d4b1678bd1f2f51f23ee6a94b3672831725994228475ad4ee3accf0eb3b9d4a989eb3cfa66a0de23b4b51665c93da69d26f17a7719a3e8bd2ca9e4673c742e50e162b91d6bd3b8c553a4439d9a3e4ab1f2b13b94e2247b3ac2858af943848cfa43a84889f2b567ab459859bc4b56789926a8ec94e7668ab1f211a28be5c2fb2d58a9f)
(br 75
(k 7 13 0x2cc2fdd31d43cc90c617e6499e7d498c939ab4588708e153b24c50ea96b3d5a5e9ec3855613232b844cbd5661e2f5132cd0e63dab2265e2072289ec571333d8ae710a176932651a6aa0e2571da7b1a652e15696acb)
(br 111
(k 7 11 0x833c4c97096a3c5110f639b85729f10f448e128470ab5923d47090e48c8d96ab0fb1432362866a0d7a0c6891597099a3e9ecf91427c99b2364a9c64881244a110f326621d622519184398c7320d122350f2b448a224cde31d75856a1c378e610ea729926917cafc3c67a2f45e9c2cd418ea3355a24d7e2f4f91f2708cd5ea0ca79ea5f9d445c6e48cfb2ba44fe1f4cd2454e2ac2199a7526478b853eb3)
(br 117
(k 6 9 0x10f17e538bf4f89f4cc6c5e96a106a71224fa657f110a75e90f27c9288314d4f1d5fba4264e121d564f8f153888ad59e14c77162264b129a0c4398c999cd7ead)
(br 57
(k 7 9 0x4dc70b255acf112678c9314a6314ad8d8a9b3d96ab070b255a3f4992d47eab58a3a5729f19e13e41b3d0a21c97a372325e2d636f924688b3d5a32458c8e3b50ecf65afc16a7db2c5aaf4fe3c4b56797e3ecb539ccf2fd3eb3)
(k 7 12 0x98afc315563e57e5994c384cd56972599ec2acee48d3ecb0b52e53e09f2231d91b14bd091b8c91b14f6c95389117a46d8a850e162a655611267a147a8f948a657e236853f4e9598708c9279fe3dcc4589637d8bf7696b231725a9561926320d7ecf05c922b109fb0b85f65aacd967f))))))
(br 141
(br 93
(k 7 14 0x15a595432d1c29dc643e43e63eb35086313e73097cc4812c62a7ca8c5e9324facd6a142599fc254a63849959a7c3349159a9d934b07cd0e9644456a2f1533c3849156be65a33c48c4632ab2628888aac5311be4cbe5ea285312c46fc457245c4ccc515132f94888512f50b7c96a64498ee3dab5c2bf0cd2e5463353214938e2e76a462a2b499245f2e7)
(br 81
(k 7 12 0x6f4dcab39c5096a678ed2d458a2246942a7918bd0de53b349e8cfaaad5e273c741cf170d55cbb50e22e76ae4919d671af4ee246b10d550ae4c553a4432d622ad8a3b5720feb333c62973153a56a9f22a7c9c647c378f9559ce933b873873a4d6a752ace14f87cc9473c5c5e996ed222454eb3e526b5438b51f25ebc54e1115abaccd0ed1bd4255b859ead)
(br 63
(k 7 12 0xab0629728532c9355846c8cf153853c8ce72fd431d0c55396617cbd1dacb5582cd0b17142df08791956a7162995fa440934c8f6a15f84cbd49116acb558631ea48c8ce35386aa849514e8ba4566c90ab628c9588538aa8f275285be2228d1e4a176c8ce75c848daab95a8c51eaa11ea4abc47a9aac91727aad5669f)
(br 57
(k 7 10 0x71ab45f96a16a45dfabf56a4c16a87508ad325321328748acc31459af4a18e91f24c70b3d5a3242ab538f9264459ead5a86aae4b322a59b2c8bafd22ab0ab6297e3b572245663ac9eacc73e0c739313cc545cba56a9f)
(k 7 12 0x9f078a9e3a2acb324c314bd438bf48cf649a9d5a2cd3e8522e0b1265e2cd3142dafd4e911565993e2ac24d4f1d126ad0a7599269f2dad411a5f9e2a7156539191c27cbc526ad18a9f428b310eab27c359233196627c898c991a1cb6a727a8aa4d6a19231aac3255631a9c1f2ad2857e3e4bd324cb55a4c53acd22df)))))
(br 150
(br 81
(br 93
(k 6 11 0x3e5564b82f4de9173d6c1cf29b0a4a978eb3e6234b18a5c8e737e5239c2652270a5e5f4312f70a220c54b99e59d3cf54c9353e5115a855a7c4a5ea5c9bc385427c9ddbe3e51115a50b864b53)
(k 7 11 0xcd222b522210c7f599c6bd19a5a98a54d7a264a13147599e71ad43accd4aaf475ae4eb3911721d9a6283a92eb31f6c538d7a39cd55ca44668ab628d519f115a82adbe5ac44e15ca7c7097a4444692ee13a9293e63e19a62a1c97718b516a8bd6d150b544517adbacf9498bd494234d53e542789c2df218f944492b859ead))
(br 93
(k 7 12 0xb322e3ea845a97ae90774a92215ce73e5264692e4a41f5263e4ee4bc468607cafe229316a9797ab47393e15a6f1fc9f13eb32993b4a4254c5b095a1f57f11a18e719a2fd427f17e9f0a12b59a2cdc29797a6497a221eb294d52f4443865e88d75321c32f15b11929ec4c95a5087ca229517e992b4a17582647b50ca454d2950be5ea2229f2228d5c862a7c1ed8aa10b327d8a992b5c2df)
(br 75
(k 6 9 0x284b36abec558c51232f59a641932f4c8c96aad41f5662d52667ab4325325e899286fb1134cb3d5a7b12354c91a2b63b087fa58b3276ada96ad8b89493225ec5709aab312670ab5f626a88d556acb)
(br 79
(k 6 8 0x75ab45c95adf1d62e4c539a44628c92446a9eaa159870a22df5c9fc758533a414d72d53f8ad3a4d50a71113267cbce62469aa2355126598e68a9e5beb5)
(k 7 12 0x21e7f1cd96b519ead0f921c7b1323db2491509111269156afc37c659beb5106879927f4a81d4fed52b43fb2c49b7c1be75324fe7b508bf1f2f521d321ec65a1c749967f48acc5a86a95ab539862a64fe2d4245aa315327fa18438d54456a7308d355f6234d54c8d52356a7f658a1324b92f45cad5beab)))))
(br 60
(br 177
(br 81
(k 7 12 0x22a678b53edf24d4d25248cd34fa4663aff16a2b4831a47d588ad29a3bac5963e58a5dbd40eecb58976628c51c71518a4aa5c71acd7ae11624bd1126ae75d82fc54952cc8ab8d7a25e6ac8cfb62a442444897e4627c87464a69aaf5598753551229af529b191aa58ab62ab9)
(k 7 13 0x1069f17e33d562d46aae53e730b94f9233254e22ad5559fc6789797f15a58ad3a63222241cc51573aec4f843c545ab3c3550eb33987d8d53d5154c9daab19e122bf8aac4b51227aaccfe354ab078bd532b3111223354c9daad4bb2c919f22d6625346296b3115615a5ca7ce6498ad1ea56a7d6735ad89329c5c9769f9985f972788bb27dc34d053a457e56cd62adf))
(br 81
(k 7 11 0xb50e333ea6bd17a67ac475a445a8b7a3e99b55729f26625d9623490922d5142f9628a6a5c53c8cb33ad7a2d51948c99d559ead143568a75a899c8d72464b92467592e678f153ab4e35e89748d8b1d1d67c933514a9d363250cb33e5cebb)
(br 93
(k 7 10 0x569d24ca0d3314b888997494c2e4917494b889ec2cd4d4a473c56a625e260e18a9f2a725e672f0e98ea520b93dd34b3888ed3e52925311222b5a5894a22996485cacc26522f973d0c25287cd6a62ce964a686df)
(br 75
(k 5 7 0x915fac466a3a1a592a70615f9c6678649e2cd53ab4598cf38d5acb)
(br 79
(k 6 10 0x13304451da1ad5062b499afcb93dbac5c96a2e4f6658b532d06334d532d667f075ad50621966df0ad3d9be73)
(k 7 10 0xe348ab42670f2b4f6a10cf1fd2a1f2b51d6b14ca0c19a7b878875686f21e1ed927f4a8df3ac730e6874c8871fd22b30733aca61327fa18732a6a19fd9611fa1a1dbeab0e98e8993a522286fd0f69964888d0d1d1d2910a6a187ca3b43418cd3dab5d6246a1c7491099418c64d4f943ab47cb25bea7))))))
(br 81
(k 7 10 0x24ccf1667c99ea10cf8ea6a176892ccf9a5ad43b596678bd46853a0c67ab54217b4d3a5115ac8c5e8b92f4cb9194d4be2a156b91318887770aed122f44f90ed559c64468ad3153e4c4448be916a870b15f2fb1222641dd127cad59a13e892cd72454b30e348cc57ae7)
(br 111
(k 7 10 0x15a50afc498e61cd723e56a9f1722fcbd2e50a0ae8348826662bf28488a72b93faac1233d918838ca6226b154c4aca6323bc898c8c8988a9c13e735a8a6c650a29c9f4884fcc4aab8432aaa912629ca84feb304f522f910731a593153632bb)
(k 7 9 0xab2cc6aa444fb2c5f9564f8bf2cc9f978b30ff15c8767ad596730c9538952856632418daa915585aa7c648c92f506a717a428c54c8912e5aaab1f8b9132355f6122b976aacb32aa4692a508f54cad5967f142559d2284ab4295a52ce74c8978e641d2c214e92b50697c648a89998b9c7ebb))))))))))
(br 126
(br 87
(br 104
(br 88
(k 5 7 0x12a254f93baac498f94eafc27c7728e467ca843b89d2aa75254ce97)
(br 154
(k 6 11 0x2b44b97e9d1e25f92ebd0cb968950cb4ad0523558cd2f5e2122bd1238e9237ca757e6b1e25fba44e9321cc9328d7afb13e27c877c91d3e4ea33532a1)
(br 44
(k 6 10 0x2849724c4b99a8112e0eabf4ec444b9422caa0cdca0d150e49891a1c8c9d53eed12e5f92550be4455e2595417d89d2457e28a112738a99d2ebd)
(k 7 11 0x498cb4b9d44ea0425d5b11142f913e398ab21ca6498ab51bb4aa9ea3e64a445490fb418aa645d889287152ab236f9558d8fb51af4669f248d7a143669435e99c3a8e340b2d2e2748711248af57e224971224f8cb4b9ad561968123aa0a32ed3e542432728d9418b8f145d235062a48ca17c8bd2542f4ce56996971761d469aaafe2361))))
(br 80
(br 83
(k 5 8 0x4b91991c74bb0f55552e7da4621c9712ed51f64ba467b8cb244c90e3191d354f6bf)
(k 7 13 0x145254a514b29283251d2294d5a48f912b4192bb49487395a4a1ec5fa1e260d699a1e32df2368b9ea1eb415263a928571ace38c871d051345c8bc9438e8254cd5a49d31d4a44a4f66f94719218aa9eb414944f9463dc652958892d04475fe6ad24a7a9329282998d56090f25d7719799f4529ea9ca4a495624a438cd566ce5e617e871925da9489bd45262e89b366a99))
(br 116
(k 7 12 0x40bb49912a5694a4cb9c43d1914f614088926a52889a2ab44b94a5989753a0682588a521e8eacca70f2ad78af44dd298792e14c3c9293dbb42955a7d739174a5f6c126e22a7d37de24ce1e2531543d177d8a51f499bb52ecb0c1769154d53245439983354688dd04a2a6af15e88d27562bf)
(br 86
(br 125
(k 5 7 0x8aa32c14dc9d2c219260bcc52d86332923224b418ba52f1)
(br 89
(k 5 8 0x3e4a5126c90e75283ab9d4122c5c444ea5283aa5c9f1e293649f4df097325e61c7414466a99)
(br 62
(k 7 11 0x4ed1a91252649157cbc5110a2c75e25562229cbb24ce3a09234754144432cbf8edc487771da7c88792ecb2fcc9a09293e49291da2aaac9789450e727ebf48c97b8d5622294c925d825924627aa0b8e1e19664d05113052ef3)
(k 7 11 0x127170f6bd1e28890c5e992a085ea9e236112e64bcc92a82a48a72eccb468cb2f5e20899294cdf29d92141999c6a9a1d7e1cc2d8c63dbb41e4c63da9d2e4a45f9ce911dac114a495823d6468ad0448d4f1124a6f91a29c93648a75ebc68612e324bd91a9c32646df12e498bd488cb28a43afcbd8889160bb6aa59))))
(br 74
(br 140
(k 7 11 0xab29cdf14eb312e37d5637d662349711a6aafcfa430a56599a3b451440d3491d54cea708da29e26ab7d7a3ec6a9f582591564b8b33ed96234970aba0becb35e80e3a0c8d1a4b9f4fb60bcc4b8e71beab25cd63c4ab7d8c12fcfab1)
(k 7 11 0xcd19666a046597e911964a57eb113294b044b899739564543ec3d96668771f4915f89921e3557e4b9f4fb60d048a843a450f5f8a73ec9966bc4354b1948972acbfa09134551778bd42fdf2788bf2ac27cbb7397e55c6d1716660c3c55a1e4f8ab79c568325))
(br 122
(k 7 10 0x2c4f166879a5c3dc8d92a71e220445e86204d579a5c0f6913e93253c8d92b31562ac91a829728659b262e3c4ab6f89722e2449794a82c91418ebc4facb0a49e31d4e8b32ed32234a08990f6a9789f5921ac4e9264b89d6f9648a89d919f562bf)
(br 140
(k 7 11 0x97244a53583268a8d08144a95f6cb1223ed1a3b46faf512bf0d5326465f8652952e2fd2325eaa2fc97294d6089a2af4cd295f6a70a725daa122df12e44a9d7a3c49105732bec32a9d4ab31822c4bb0ca528976ab254e2956630446aa429ad549ac57e7d)
(k 6 9 0x45c7d8f14e99b351766598266c54648e72acc9a0a945f8cd27566264b11f2f11966497f413e8e717afb2268bb247395664873b34bd28d048797a64b048e9966687d64bc51325))))))))
(br 96
(br 82
(br 93
(k 6 10 0x22e83232971c70f2c6518a6465c641b9c418e91f52ead0975589720e1e43ca0c551773b141dd17466c645d0f4669aa10fa8ca4ac9)
(k 7 11 0x314a10c54399ead24a22e7dbcd8a7f0c5284fe18a56c543cdf65684a985431939a7c5098a19e8338cab0fb8aa3273568fb2847199ead7988d504959233ed37569c7152661f5c70f22e7dc6596970c51f63ed3e9522e8ca0ec64649ea32fb0ee7db15e626f2339cfb1cf1b19f171413e9297dc655aa3))
(br 72
(br 81
(k 7 11 0x284ab0775d931555c6e71293142851a73cd4d5a485f9ec5c689411d4f99189f7d895224ad2aa1f682e373c546284b9f4ed0973eb8e6311142718759496212a3a9c67d88837a54b33ec419c6b2b457b19)
(br 93
(k 6 8 0x951c63fce34bab4a2a6a64a844c8fe1f4994bacc508d12851a4a91162a7c1068d2f5a256868bb542ab)
(k 7 12 0x1c6b327c4f9173b4fb1daa10f9968b299682142f344e6a8ab45560a12ae8258c5c58bed667f10e5093e17e73c5c3fbed6615576a228c8b3143358b99450917465a2751a256c5446d42d5559cc324d55087da55621cce32767cb3c234e671b2d5a3ccad1da6895acb558c528b191f44096215d7afb2656697)))
(k 7 12 0x3facc5f906bb0b31ed3a3cdc6971665587b3cc79c8d2e87068bcd5638cf34b8a1142c52b5464d54122b3726a8ad248a8d188d54505a3190c52b6662862e2fc2851b1968d14998bd0ab88a35a239cab285333139850556c53a450556d11122ad8a2ed7e282ab68cc4d207356a5c325424baec508a4aaaad738e38ca8cfaff)))
(br 141
(br 93
(br 115
(k 6 7 0x2644c9db630a1769c417ce34899b1515a18b494c866a55da92be43b9192c5611121fcca55d048a28592a5)
(k 7 13 0xa71a25353b539bc98891345f2529662cd3e3b4d13b94e1f47ca44f529a58a5276c64dea1132166a13f8b34f8799667b538a10a1669eab337b243ccd62f94e4c5ea13e952b43b4d17ca847ca9d221427f18a3b5427722610cc9a1a9d4aab2ca33e2258c937f8e32cc689631526b317a8506524ccc44c4eacf0d13a9c71526268be522bf))
(br 81
(k 6 12 0x1ea6595a53ac453af43354e254a75e8265176794e910994959e9f59843b2c529f2cd0a571af55af109894ecd58853b35660f6a762a8438d5a2b57ae717a2b531285960f33ba4c659fd8aab)
(br 63
(k 7 11 0x123649ce324a158a7c788a5628f31eb2364a9c2449f78853d4244d252514b3d2e292a2e5254ef564acc4499265848af4cb688cb508929944893d64a243562e53bd566294505e6919671713a5094aa70893e4a59593d5254179a64d162aac4a5491325396650b25ea2ac53142731621ec68be5429314ee30a1a92a0c74b18bacd22bf)
(k 7 11 0x2b4cb064b2cd15885299e9356a7c5e87ab34bd91891b3491af5e244d430fa6f48d92a70cd2f55a33ca7488cf24a53b353e24c92b3c2259a48d22a764acc38d5a122346466b33d3e2267d2447ab8d4e13e7d14154a1c27d329159afc1419199e7d284246ad64942c54f917344ad14245d2556a1c929a267a7d7e2fc245a2cb0d15f9ac65a84929a2c55585fdbc5fb8c789928b8a592b3d6673))))
(br 78
(br 136
(k 6 10 0xb899e33d32538cb0735fb3ddb5519637ca75e843b7c2a6aa7d5fcc47392e21d7e5e59253d315e5328b84bb254e14ec912643afdbec5087afc7cb150e25caaafcfad1)
(br 135
(k 6 9 0x7cacc263355fa1c32d3e3243fb2d560d5918939acc46fbe57e27c1e33d6fa2e7f59a443a5316594909fa6cc58aa5)
(k 7 14 0x2f4c9314bf1e2a70979b9e2d103c8b396b14c9408f54f4678e759d24528bf67967710a52cdf6234d5918b3738cf2ce5b614886ab141cc972ce9247652bf1569192ec95094b14afb0c99ec8d623ed2d16323688e93446a94b491495fbd52578c5c789555f879aacb32fcb61e2bd246c92cc98afdbe17a5fa1c649f462a952f13)))
(br 150
(br 93
(k 7 10 0x9738c3163a1f4cf8bbfc4d626133412362e2b4d10de3e9a2a18ebd440956718ed4451751862c46624a4f35049912f17598952b4d17c876a548bab44094328d56d167a44769494650245ec2125878ab89a54ad22687b16824650f988971564bab4769ec4ba6487b7d42a5)
(br 81
(k 6 10 0x22e88a3a9723a88b3ca0a94409aa5299eb308ea94ff14aab0a13fb562e45c99344e32ae22c509cb1462b44ada4a4a3162215aa51a2166cf38d2a918c86fab4c53463abd)
(br 75
(k 7 13 0x7d67ab487a2255b142def3314d155868b3d5abd0418d13b4fb3999c78a824c9f676941719ed521da4c8fa7b508913fcf10ea8b9f67338d5abf1f61ea629f4fb45cce3d456af5e6b30d51f66899e8baa4ab11762acc24ccf329c6ad488549415691d15b40b5567177a876c6479c5d4acb)
(br 63
(k 7 10 0x2f488a7c469321cd0e45c3da1d42bf1ea658bd688bf32d420e21c5e665aa43ed96a10f32fa643cd32a562aac21d521f4f54a8f50df7ab5542324fb12a2058a5ec5d221e68e9ab1714962a6250c3d4ab3)
(k 7 11 0x27c4650271acc4f9565996c3eccf5693e10ea11f267ab57e2fccf3cc4399ecb558cf504993ec979964f52358d5b33c5d66730d538d662cccb49849a44499c6872d879996ab0a567acc1e70f4458a9f11a33d2f32ce71f6674890ebf3984a51d355665fbd45993ea51565fa1dbea9)))))
(br 159
(br 81
(k 6 10 0x5e843d058a2c56150455b4646282245aac5344409aacd7d9cf151a262c44678d533d662b434468a059e71a0c29502335aa71acc66a9d7b19)
(br 75
(k 7 11 0x6499ea716242b446889315a63538d559cbc19abd15a629ea8cb254e1e2719f4871aa71a457e7b15a324d1558356c27195a7ad04fb59bcc44d4e3ec4c97a651ea66b55662268c919668fab33b456962d10cf2f5e22fcbd2ce32444529ab1964a9c862a6899c6bf122264fab31927a8c5324fa4ece348a9cb667)
(k 7 11 0x35632cd1f67899c244a92b50ebf06f23257489192228caf4c943aac7a94a4387d17a6287cbc55a64a1d5211a50992d56685f9932917ed517ef1192ab48a9c354f11f6c50e9345e2bd28688b254e21c8ebd420c9344de26a8a771a457e131449a2bd32464b141a2872958af35585b3cca09f678c543ec45667f)))
(br 177
(br 51
(br 89
(k 6 11 0x119093a0a2a88ab626a2f683154452a494df8ccdc5f9cee3292089a0c3e7a989ea192cd14ea58cb5445e929e892a2e8e8cf8aa94cd1e917ad92519e5ec55174452a10ecb162cd14a48af632f1)
(k 7 12 0x21eb122aad33c648d1192cb588931927356a7c7d844a0cd5649e2a7246789f66791939c678679f596f1588cd0a5329c629632952327d93525448c55e2d10ff38c738a99e504f152ab57a62a8c3e8e33793129506315920fa4458aff132e373aec1623c533157a8f5099a09f4538734fc748a9a253c65fe38c7f9e271a0c26a7ca1d5a3e4cf4f9cd22bf))
(br 60
(k 7 10 0x27cab166f313ecb156122ad2857e2ade62b452a2a67aacb3659cc538bd3155629cb30895e941628c568aade6335110f53456315659fc19635ac53e21d7e538f13549b9aa17a9178c55662629129488a335b14a162915f898a24ad5e85ea45a31555b7c162f1678ad14156a1c3b90f194459615a33d2a2328759a448c8774a8871dd5aa55e86a88755c5455c758aa3)
(br 81
(k 6 10 0xe7504a48c5a09fe18b496ac5c355f609f569a23721d56224e30e3a0ab5cf1515673c44888ab20562598ff0dee32ad7620cb316687246529dc59a9d7b19)
(k 7 10 0x59b342ae622cde627d9691155536328889f1aaa72cc7aaae8220c29d06ab106b348b7c5f8c92fd3e17edf32d5621d66730ff3553e3254e284e35f85297e64942d538d661a21334162bfc3554268a4450899262f362a948a83162b418bbd5567f1ce8c9151bf1917d8a9158ca448ca95563cc4cafce71e719718a4a2218b15a08fc8a992f30a741a5e79c65febb))))
(br 81
(k 5 7 0x14949459859a4456a957b190b38c8cf2ceab110e95e98b1d)
(br 75
(k 6 10 0xad2c4a72cc162d1a9a864304a98aa55e95a2b4d158ccc568a5232919e2cd18a7ab254e21c915f9ec669a2648952b4d15e8bd33566f30a52829a9daad8a8ad8ca22cb)
(k 7 9 0x21c598bf1669f8aa443553ecd17e24d3e5999c27d66559375554f2528ad4c9486727e2b43498a1c54f12332953b7c8ea2214aab769439496b1564f967530d129de3438a8f927c3453eb11c6a70cba988abd48aa4686ab0b13e89f254a16688ba1f292871548accb61e6ab0f579acd111564f96618aab79c56967f))))))))))
(br 127
(br 138
(br 121
(br 125
(k 7 10 0x66abc6a91a669949aa5217ccda0b144a94162cf419b6352e6a18a5e98240d269a0675183faacbec50b95189eac28d2655ecda0a2453ac7191826995e39843a8c4f9cc97248a6c8460963293a8a0abd9aad)
(k 7 11 0x4c54327a446aa50686ad13d4c62e2e45dab43794e1327f2f8b19fdc6c5a0aac3052e57a7a2b65a20cab15f330ab578f54bd0c4b963968cd8d95f3da0ad42c67a304b1296bd9893d282f5282892d5723544188955d048887d27a7a9125fa0a7d8a555410a69f4ea506cf4947d5ad3172535764bd7a2422e4892547d608a7254b9242b89f502254a770d356a52c2d48d355c6358e33ed8e8319))
(br 86
(br 161
(k 6 9 0x20d56eb07ca1d6a2d5065586721ca77da8c3a8a310e631a2930c74b5a83dd05f61ed7eaf0693a941668a77c878a83634990616a674fd2d1f21f4b52fb054630460be4e3334f697)
(br 125
(k 5 8 0x1cca334ec2d50f65784b93ec113e65d8ce60534f9243d9d5a61e2d50f98fb05474d)
(br 143
(k 6 10 0xf1099578c14fad46087357ccc8338c0c137a1ce72ae8220d4e504af222a0c6caab056aa3041ad5460ea731ed5e16a295834d2971146d3ed3)
(br 98
(k 5 8 0x69c84264872aec68dd046587cb06ae2fd2d34e9a24ce72acd38dd24338e35199737)
(k 7 11 0x68b8c539a21cd6b530bb498ab1bd463449ead4e7632823556a68b4c3990646da617a491115a88da5e93689d6a64455371a66504b399a71a9c4991ab50631cd2e2ad2232d0e4bccb46d26d12cd544a457d04c1ab8e34ccf130465b469a1d4e31264bb46221535fb2c4bb043057e32de2305a74d17e739a71ba488dc752f0f978d3432ec68dd067a12e519ab4d1aa9497b2f09368887a0c6e327d)))))
(br 142
(k 6 9 0x5255550c29dea2d4ab34d721a71b62a8c2d4a7629a31117e295a22ac8d8ce930cea30ab44abd6acb09f29d7e3c4316c6a1d067ad5)
(br 93
(k 6 10 0x5a94f190e7719a698a642d4d1a99262d4a6d044fb45a60be37ad4ab39d462c6ab09362b9cbf2c23a9f2d34cc6c739c6345a60994b56a5ed4c4cb4ce398c445c8a52fa8d17f4d17e71cb58a3457ac1)
(br 79
(br 170
(k 6 10 0x1828d558c533533410bf4c9962fd194b582e1070b15463ecd1658e12e5192fcd160846cd39e97ec514962bd4d14cd3434d8a18a5c8fab55f9a311)
(k 7 9 0xc518a32da2a53d4658d38dcf42d52a28c5ad4d8b2d0d188869afcc56a9967d1aa6598acd09328d7246cd51f6cb9e87d19628daafb8c899132cb7a8cb3d44c9973d1967d335a24b4d532d110d1a68f5346834312d336829a88d982bf236d1a6d244c851d0636659416acf58b63))
(k 7 11 0x17eb514e2fd6ac50b15eb444c94a29496a656a588b52c546cb0a7214998d8ab2fcaf6587d2342bcab68af5828885594f1b12f5f8bd6898a9915e55b0462b545582ae82e357b2c336822931729cb23d53d17a60c64fa7d8fb62a8ec691))))))
(br 142
(br 116
(k 6 11 0xd19ba8425d7614ebb32c57b454a6a819cf34bb457b1917209757b4441a9d7af11766297a68b9c538679a4b1a29170e6cf9a8ea266689cd7a2244997a53a5daa224a094e0ea6768a5c53bad8abf)
(br 122
(k 7 12 0x14ef119e5d97262a8c509338fa5e8d84cd7ef150686ad068bc4c914649ad4578a6965435a9a2ab4485aabc1ad5eab5296350c5aa8d9ecb0e32869a1e34d99850d354e25e2ed50315565aa2682688bb34cd150869abe7e2d451cdca6c642856a68b4d4a0a1aaaed2e29c8cad59ef3)
(br 124
(k 4 5 0x14ea4ab4519215689bd3622c506750e6ed1)
(br 120
(k 7 12 0x32c5aa14658b56aa8449a3e28c3aa7e662ad6a2fcc92acbd286cd53ab43354e2e546658bf6a8d529a5eccc2f5d64b95e5184bb559aa713e4692631956b556cf417a66ab4d528d4e0bda9abd635ac6427dd64bd434b94347d4a2d45586749b3d96d1)
(k 7 12 0x67ad4126eb2863a9e6971264bb3d1f5a8e353ab4798932aca325628e86975a94ec51aa514a2af4d55382bd131f13e4b92617b53519e67d5ac64448b5678b54b8cf65875a0c67a4c19cf3aaa8656cbe71a5d5ad1)))))
(br 136
(br 106
(k 6 9 0x2b44b947170935f83aa4c9f5c86323e7328c3a543a2869aa8e99aa4d5ab5262464bf063a19c6c9a286497e8712f3b2f6aaa7)
(k 7 11 0xe10bb33cd2b7d5467a56126cfa1ae42b52625c9f24ca312e4abccfb1919624cbb27d721476152d2b312624bba44c53253841976953a56a0f398b4c79cdda225498c5c9897eb596af452d632b68230498aaa9d5f9ce45c2ad1a5e93a56b45a614cbf1a6832ecf32969b8a306d98a7da74d13e798931ce569d26e30545348c170ab56a19279cc52b097a18c125e5650662b545e5ac5))
(br 140
(br 122
(k 7 10 0xf33549fab42fdaa2ede67d1aa5254552c6491a6ad35e7170c94bd1b568cd33d4625c4fe828b8e3a6abc56a8daa33c57b2452a622948da6aede6a729a19ee15047094b4d51833ce2c912e67b855a106a54c596294cf2821a64bd05025089770d35e6b5)
(k 7 9 0x9794625c9579bec25ead17656942a33cdc2b51261768324d5a65852d342556a46cfa5092f15b4d7db8546cd1468b8732c6a317ed37d8518fb49d356a2d4af0734f89756afc2d55e12ef35385694f4d51af5d2d5))
(k 7 10 0xcd19a2955b2d17ea2839e3ead14e4c56ac51a627d3a5699ad19a82fd6b311aaad96be4aa8bb2fe6213179b24f1538f91964c8bf32ca3132d3a6cc56a14a4cd35291a6f968bd46a93515b2d14556a6296b55e227b2914a3ce9a98d046abc451895b8d9628daa0fa50a5d3179cb5eb17)))))
(br 124
(br 138
(br 98
(br 121
(k 6 10 0x11ae10f2f52362cca3718e13d55612b8d9567fa5ad4559495193e28d4f232929ec3c3350260bec3054a27b61505ead3)
(k 7 12 0x54c38d77410bf19ae734d772f0e32aec669a8d1102fd32e10e14c94e8d335761a22d5c34d1cecd4f8a726ed18ec6c55a1e4fb5425cb328c43cbb46aac4f51a9f7084fd74439573d52b042ec71a5ca74c943439560e333a643394687146abb19431ed2f2ec43a8cab9f899445413463615643a9582ad))
(br 104
(br 86
(k 6 10 0x9125a78a4c2ad828719a428ab4884f99cdf282ada96a9a8d0f1f0ab498f1418cd14a3c8ea594b8ab19ab543d0c535be28e86fb12e25c8724d5e3c53e27c7898d2921c5ab3d467d)
(k 7 11 0x37c28d9ab1057bb532bf1da157413b4236997acb52a66aec1f69a0a1c6e9a7d19abb1121119bb3d4d3ec75461264f9d4539463d4cd1f5261e29b9f53f4d21ca68f52965a8eaadbeb51223e85352e519f56a2e32d14396a0c519f54ac1))
(br 86
(k 7 11 0xa30e7b08b1a4ca51b12e7d9215ab542d66e96b3ca4a868d92d39dc60df414b43794f1f12ea0a5b4355aec92a868d92d46dd624c49b9c1f65aaceb287578eb126af1e24b8f13555f3d2868d96229de3493e8a1c844bac450ca3417a897a8741141a1a5f3d0b38d89929e874948afc4b83ea5cb50f21e4e78da7c399c68d578a31254387346abc38cfa7da5c9f1da6f92eab528a0cdce323e3ed2522c1)
(k 7 12 0xd566866bccdf26e71b052b3d17e305aa2bc499e64f9f56a0ab5da254a2fc1a696ad59e5f9832b15e2ad4abb1a6f34ac942bd9a069d35414f869d354179a54526463ce82a75a896a82950f3a0a9d761e6cd2ac102f36692d5dad451932d359871cbc4f9771b24624cbb5ab7d7ef5))))
(br 136
(k 7 13 0x1da29c3ead448afdab310fa989350fab58e898d15dad10f34ea5a19279a751d44840cb51d23a79a75a210e679e7373e83cec29517664a248e93ad18f89f0ab2253a3eb25aa078a14215565975d0c2d50e15f653489babe3ab30bf33e6e6a8c92fdc67d028e82ab3c5d62d44eb255f1f568af39cd315ebf76c9414e4e95b354950ec5)
(br 135
(br 106
(k 6 9 0x1e2af304294ab2bd92ad1f6bf1e2a09411327b568f10f14ec84fa50512b31293e94ac51be5096a2ad8a294a6a24969a61e27d4ecf56613e9121d7f31)
(k 7 10 0x33470b1455b445d9a32d16a76a7a21da2af055d5da22722ae7aad26a9cb45da2b49d156e12942ccfa52cf58ac1094acd9a176ad29427566cd9e85593f1d335a2df0ad3456a4f45d89d2bcbb9ea54949214eab4d1669291669d09d70aac58cd3a4c7414a9d5997655cf58af3))
(br 146
(k 6 9 0x15a599562b55ee73ec6a92f56bc46a842aedda2cc5f853a1556eb17e23e509dc6f55aec53d5343abd5b41)
(k 7 11 0x3ed2a629a2f30b32acd32fe62d51415d95aed079ca4aece646156ad15e69b5457bce82f50e3628d35d839e5278b344847db853ac5568ad0995997655b158218a57c8c5798afb79878992b314175aacbf0c53254e558c959b4c34cc959abdab3d0af0e73ed3a671c63ed3a7b5680d29756a765e2bcab1572b2b434d56c96a876b9c7694956d063638cd51aa56aac5994e57c8c57bede735)))))
(br 125
(br 138
(br 121
(br 92
(k 7 9 0x1aaab17a6aa8c28cce2aca33c9a68723256919338b0a82d53c80d74d39a34518e6ed60a7c518506321496a98d136333846925a6a725614e49d363211a1c4731ed12bd14149b36c224ced2f4b0a42a0a355aaf)
(k 7 9 0x27ca5b4c25c9f52b046597a2b49560abc3b58246489232955e94162a046098a05757b2c5792ec156ca4b1895578a5232af5e85ea24ad608a562aac5885053144b356634d4e16653982a50895194e916284bac425d9b4112e53a455ad5))
(br 148
(k 6 10 0x305a2a50ed7492d658a51f4ed2f582911d22e519a6c3c528df50cd225d6225c916a88705732d2e43a949229b19093578935c87b12e572c54b61065a5cae3c4c13d897589cf553a8aad361ead)
(br 139
(k 6 8 0xe6589e2e91d265c3c60849ae5d32b0a350d565c8a0d0de2ad2629e869a9e56286ab29ca34884394f615055ad5)
(br 145
(k 7 10 0x28ca72ac19d7a66855a94cd658b9315aaa18469da8717e5f1da7574a441474d5c8c50ead16f8a52e5d2294525dab960852851aad736123252d35aa9f155506c2a18518ce39a9451ae69a0871aa67518bd304e6a509f3988729d46b92489f8bd3568b611e215d4a27caf28d734d50cea3559aad)
(k 7 11 0x5c956cb17228ca1aac9f68b045fb540b1a8d73675569aa18d52ae4aad15a2b5aae72c6166af58ed62bc731615696368aac9e8a568bc45684fd8d2bb0a9ab96f89e966a5166cd244528bd48b142452b9892bb0ae4244871cccdb0ab5aa166912bc2b522529ccf109f2b54a314bf48b544fa5656ae5d335)))))
(br 140
(k 7 11 0x569466f9e697b844edbe1ec49b7ca3a69e61e2933ce5ebd17a2b4bd7093b5584fd4d56b84a578c9412e57b842bdc2cb25ea378b342b57e0f352abd960af5ebccb18912c6f357b2d56091aaa72a314657b2ca68a3b194d57bcd72ed126538d34394d0aa33d8d2d324c10ad4f92e53966d35285593e730ceaa855a6a5aa35c83399659a5c3392d56a8d9ad5)
(k 7 11 0x52845d4187a95ab250f3295561a2f3079a367aada28f329456982e717260b565215aa5304ab3564a3052515e6998290a4aad05b57bce263cce913a384a53cd56c11d27983d9e7556085cafdab290ab5e97e2ad832587bb43565a978968b369b56521ab350b3579aa5293a2cd9b25878ad4d4a2a9ad50bf2b5ab2d4962ef1)))
(br 135
(br 120
(br 87
(k 7 9 0x3456b1d15a8cc44688b348d6a2cd2366899099398feb58ab2c528b53462ae911d5a91f568b5254a69f67a45c2cd26b58c91d1673d27b1574b54718a147d4a1967d1aa4c94aad8a81f5aa5699a8726a9945d6725)
(br 78
(k 6 10 0xcb4d49495a748bf4d6621666fca67ad51724ed33568cb688d51a3557485ab2c5a8cb2fcb33eb546aba47596359b7e7b1d0a52d4ad4f8eb1a2a5558eb5f88bb356725)
(k 7 12 0x92d05595242b62a75888d4d675505e99a6a9bf534989f99d342b4d55f93e27c749aabf3987719a9f0ee7319a9765814ab52e4e69f2acb305995abd8a94a9323a2ac9f2cc5fa4e2a796f86896a972fc2e4528b98aab4e62e4ad49a7c4f51919a52ab52671acccf63)))
(br 138
(k 7 12 0x314b3232aa8af0b360a5e92ad11959825d7a52acd124653d4a9415254d4f58a2448756aac12613e59b3513419294d8c8a5a266234caf3144f87d2b52e2427d57b2c21ca5b1ace7ad5156438ab13d5246a95b412ba347b09199a3e87232a4a7a93579492b53d29b194fae44b95e25c43abe662d45696a970a49cd6a2b499aa93d3eabcaa8892e66262aac8e9aa494970d26aa1c3352e6fa0acec6e3)
(k 7 12 0xb54949296a2758a918b52b45ac652f1d0b998871d54b5968b52e46f95a5ac64d18e82cc9fa6cdd4f09f609675509f4ea5b316293738e4b1124a31414c57b2cfa68a963a25c2958a5a9729f2664b899a7acb52abc21c972bd264f4feb36aba4528d12d4928d550abd9a14a8faad7a284284af4b8ad2854b295d83caac8c95588a7c91abd72354a4aaa6aca42ae4294ab45d8a555b445dae582ed)))
(br 136
(br 118
(k 7 12 0x2ec8c956bd09d74ad4495563a56acb1374b8bd8c858af498a32bb55870c656a9508da1c735a9a63855634dd2928aac8d4d33e32ad10ed106b27ca7918a0a475d2322ee63650651d6634509544c541951a27c7721d2a15e8d146952f88d21c9f3ad555615e53835b053e8d2049319e47d5a873a427c9367c656ab9)
(br 98
(k 6 11 0x7f28ca7059946e13f923538b328c4ea9d0e13a5392b60a2ae129e95ae53eb5048dc67f5994ec909d24a574b48d14f1d1155aa4a2d52596a7dc212b4fad4a75caac1329f29d222d495a9d72d3)
(br 90
(k 6 10 0x4992f2d2364e8b32ae5a8711d4e8d38d91fb08b328b1d8c92d14569c55d25154b34cab92abc195662ce3225cbb3055ae12c2568932ee869592311a4f869b3d27550a79196667c663ab9)
(k 7 12 0x25eaa8c91934d4e235a21c6af29c9494371a5caa972ab172d38a857b24d30bb70aae4aad0554faad3468a2bc25d5f6f4a82becf191265192e6f923538a368d563a22495244579a6b91ec68c7453a2e8d9a86487955b84af92855a242bc9739956ad0a755b8c5587d69ae62abd))))
(br 121
(k 6 9 0xaf25c2cc9797a6a19ea12ac9794cb494a5f190b51427f5987f1dc6f5d95e344cd17729176e34b92d2bc12f438aaed57410a1274d53f94e5585593b431673f4b87b0f6cd08653b255f23)
(br 106
(k 6 9 0xf148cc92524a58a64b4c0f7354a5a62b44cce43db2646af15a2649d2b5a62bc5050ed364acc8b94e768d35058a1e52d14ed32bd92ab0558f72310eb35682656691abd92bf)
(br 86
(k 7 10 0x12d121a18e19cc8c34d4e3c467b24bf49870bc52f2f2361bf2d9c8699bf5590cd42659a698bf34d722bdc64b492b4d5741015d06b3166bf6f8df46c419572d5d8c948c598f6bf578b10fa4c9ec918f14b4f6a0ce43c53b2f4b8a08993dce44bcbda729)
(k 7 10 0x1762ed4e689db2926a4e44b556bb1c64b556c9a08c52cc7893a71afc34d67390f14b9a6c997896cd45fa720f72d5d8eb64ca636991064e64627323578cd599353844eca44c93a835f896cd4468a170d0425a995f92d50ca576df))))))))))))
(br 139
(br 117
(br 134
(br 142
(k 7 9 0x15b330a6ce5459d8569bf4599c649e8971768f2dd3d1ab5b9dc3c6995a9d856cec7acce9a2dcdf26669ab68af12b614256d366637e8a2f4d314647d8e722854519e6297a10a7769d344898a5bd423151e284f111eb156d663737)
(br 106
(k 7 12 0x4192d519a7490b3579820c159ad4448833ba866e1430b07723eaf1f0b748d8448cf65a4cca3296b191eb320e3229c085c09a696a31624cc578fc8fa8d422bc3fa8d72750af2994614ea3a587729eae9169ce44b4d325a315a77148866d2539508698794bd2519066c6517395893925b4b88ab43f8a694d4f65298aceb70f)
(br 88
(k 7 11 0xf54c48ccd4469425a86578897244b908d1d2f129a54b5698e930466a8cb719a8f8cce4304b78caec94a6a20c939c8b78c8b711959a3e7b0f1765188319a8b5396e116b74b91b4e4f129a458911f583190bb9ac3d1ead)
(br 133
(k 6 9 0x26aa30a1948a3468a13c43aad5322d4f15ece4609323c57a24b4912d4dee34570ab4788a6bc6660f15194c6f84693240cb5468317a4cace96bb)
(k 7 13 0x2232d24a88cd488d1487cf48895752d7b39010ea369ad469ae42c6a341b043066a69b149b9a624ca320c20d46d3b5a26bd9c8adaac47982af2de1e115515e228af1acaf4b086fc6499ce583350dfa2b845a8b99a843cf55b182479471fa2c455a15796c4d3b13551d2c1e2df9a9c2a6ccd768d)))))
(br 122
(k 7 11 0x12d3c65e3c4c96ad245b9be9791daba42176df3566741141648bb5b858aedbe504c92c55a3c4832ad234ac2855ec96ad14a4a822dcd58e8b50cd6ac642dd19475aaf10a1479e25cd055a4957628a23e972514b59b551b64c2c37cab8e6b79582968246450d051adf5d99309)
(br 132
(k 7 13 0xb721f3d464d11a6e90e969c54599727484f57695a54b911d55b465a12e57cad1d698304df9ea55924b4254b92ce633512a7485bdbd4b46d673d87af460887cc52a689d216e749a29712f5196ebb9692f2dc7496f2b8a8a32de3ab519255c42e3749878a7959418a92f282e911a2576170b7e5a2dcbb11a3a4df46e830f10a6fb267a14942c6c9eb7c8789ea7623eb6aba0ba63ac5)
(br 133
(br 120
(k 7 10 0xe93442cd464e4b714d8cab68acd0b35196e2e45d88351b457a1615ed141cc83a58838fa955b2d14d8c94d568ad26ea3688a515abd74c74525d25c9122ec20d7aa368868d045ed255b15039a84898e6ad5b91d14c831495eab54628aa6cdd572726492d56d2d66d5)
(k 6 8 0xcd0b315aa3a5c948d9be2aea1928a36288dd249bd155b1d2329a855d4b59c3e4a2369ca67378eba428d8a08fb0cdd5a16737878b32824de628924aad12651b456b15))
(k 7 11 0x48caf2dcbb0ad8ea2a92a4c9291547492b55124955a474d58cacc334ad46de217b3518b2d748ad2ec789a696af6222ec1a73d4a8d35c8d368ce49ca221a68fc451a34d6223f1146e82ad8a899ab44c53dabc6c528f15e84bcb58ae98e82d506a70915c9424bb4c0838fab420e3f39a5a8daaff)))))
(br 135
(br 87
(br 89
(k 7 11 0x1e66aa1ca0a3a50440cf5aa731d2658956a86a9d4659e6814b8f34390c4c92e2329ea4a692771d47aec339374251e4394b23b3710965d3ce70b26a23e7a19a5aa044f522bd1d2a5a094f858e92e474c34a0a9f250bd4894b3d8e9250752052a43d3c2052a4e90152cf5aa7f05319eae4ed1e4a5e65653b58d5f2929ed5c6686943d3e3693)
(br 145
(k 5 8 0x4f572f31c2cb11580915a492946cd59ea4a7d29215ba6a6ad58087f92a849ea92a796e4ed970d)
(br 138
(k 5 8 0x79ae50d1fa5c880a82ad6aa1b6307d23ce99bc749290147a1ae1)
(k 7 12 0x50486ad49290d2d43cd7623d2643667354687311e74a4e1621ab58ed344796e2dc8f6a92623cb723a23a70a361acb2768eb5666355e6971e66a95a658fa3f4f332df6169398733bc6cb72526abcc23a6accce6cb5081ce0278af48eb440a139c7666cb7490b0fd424e73313d99bcc7899215a7ea4a652359a9347a94869c246cadc36124a4b9355e6c1))))
(br 112
(k 7 10 0x4c515135494eea514a7993b14a73499c68f22a5491d4355a970e34c88d888b11164bab582435313063610d4592ead6582c66a9288d86d2c9894246d8b416fafc14a8694273ad88aa1ab147666b711b37e7656c7399829572569cc286525cd3de613244a2a529cc224c1294fe4bd3dc6bb)
(br 102
(br 89
(k 7 12 0x9d99c33a76718424d258d2c569fa8e9633b5da3c474b17e84ed3de62253d6f9314f54b09d9ecec299e74f6a9fca78d51ab0d9d8ed2dc479e6c9202bd232b1202d5b488ea166aa245b94d52dab19258cb3cc9894f96b55f61ab2d16280a74a5a77099ea5c7996e8d91b3cc58e4a425e64f63741348a6add1b859630ff4b043ad93d3fcec46ce6294a121d3daa87)
(k 7 13 0x16a730e69db7c58a3c1a32d0a69cdc7095a8529cc4ea4d5a970a53548f11e973189d1aa2949914a8aa351d35662868a513ad547ccc58e630b39adc56d1e23d1b4982b4e68f71884a2a52a62732363fd3de6bb))
(br 132
(br 82
(k 7 12 0x9d1be53d828d0df3ce626291e4c4f337d66bd053dc697609be235e60ee71cc519a6cb42e6928cbb44ee9a2373523611e65345d33ba4c741772b4d6020cb8da84448cab32368eb16922b647ced2b8cbf45d9961e649906bd988b97491d1568d8c132dc7416288da1c37e76a59fd6638c52d667321c1627f59ced1f3d)
(br 98
(k 6 10 0x74d74df28210eab2ee6a8691150455c76b68913a719222dd0e9711a9485d88f29e8755a366a1c6990e356d0eaba0b0421b3510f3da593d0e9adc76760d27f21c65a5e9eb3)
(br 90
(k 6 10 0x32cb727a8684cc36622e48717e5b996731e65baee9a89099c350ac11350ff3d428f35d899132e932d1139acc65a622ce7a2cd5632cf37188eb2e1a97)
(k 7 12 0x1670d060c357e4656652542ed0b95e8bb2e423d56bd448bb2c4bd4b850972ed156bd0ab10ea12e51a58c35824053d4344654237cc186972ed17239a74398abc34899d84b8e6438693fa2458c3696444c13ce9ebd59cd453d6625cc123642ce63ce9eb39a85f92e5db042c67ab37e85da5c2c67ab376859b9c9893148ac43f4df25cc1469ce58cd61a95))))
(br 92
(br 142
(k 6 9 0xc507f5591647b541cd1e458ad498f355a2423c9399c54558df0f33baac999e6b7458e9498931967347a9437c52ba4d53f85dced1eb3)
(br 152
(k 6 9 0x1ccdf88cd4b52024b53588b1473860cd51a58c3485874a73592af1146962a0c54152b73987323c4054a509fd6621cd312dad9cc8d91e7f558bf2dc14e46699e671aad16d5)
(k 7 10 0x3546a98b352365b9ab0d16e1fd563147496f0d1565bb5517230c543455b55163b41fc7755b1576c10531dc7f5583bb04f35d8735ba9446c8db54d3438c121a96ba486b54feb325a304e72c66a768918bb60cd459b9c9aac61a14d4f50d919a68b1565b9014351229b01529cc10d0e4793d3facdab3b)))
(br 82
(br 142
(k 6 11 0xe7490e7314f456e7a46e921e665a2c9734c85ab673a6cdc8cab64c69a9eccc2255ba485991f4d8c85b9a331465e33b0f3558f35d83e9428513d59b5459ba4fe4b85da0c5d885859cd6f4f)
(k 7 12 0x12d3b4559765988dcf519a0962fd0c52267a78a421673d167358094f25b5b1661ccb334edf4d8cb542434d6a8a7c2e4a1966fcd4a78bb71c94a08cb2dc55ce6b39e85996e73166df25e9a2ce6ad58092516ed57884a4d374cac5ba6669b4479b8d414f62b31))
(k 6 10 0xd5272c50e962858afc0e75b99adca7ab671aadab3118a2b73b53eea314d53c8d596a5c56d3d9d8ed27486af4ad9a9570e93fd3c7ed6d8ab327a5266f15)))))))
(br 141
(br 89
(br 128
(br 160
(k 7 13 0x3259b453f40ad5597f6355e765156928b639bc749895669870cdd315fc545e8e30bd39a24ad528bd035abc73449c6a5384448e6cd1a85eabce10a9649421fd56a512a64942cd308cd284d351c94ab8bd355a60d59ddbd4b558cd25466a14b7aaea595723956a5355933d)
(k 7 11 0xbd1bf1d0fed51c22bd7a6a9371ab4b2891d15ed53cafc4ed378e8af6ab4c529c228b378e9574e466a3b491a74514e2e5a74d6aa844c61a5664a1ea66b569a0693f8e74b1aaa734e8a0e669cde3a1ab231a7370a76ad2c23ce657d5e7ac91ea858cd4c498bd5aa564454d52956f9bd363af1))
(br 133
(k 7 9 0x4895b0d4748e8ad3d696abcb4578afa594115f378e887568a79bd76b5176bf0f55694353d760e657d3457d0d5709d294913fd3e3af10ce21a7a97cfe2e74f52c8e94b869ea8f398bf4dc3561a7ada55ec9)
(br 132
(k 6 10 0xe757039a85774f23b3b0bf27ab55d9e6252f543458cf5934b0d32ae3a10e39d2e6a98a525242fec7318a85a94a893a4ab891a7a14629a6214995aaec5abcc21c8562b267b41)
(k 7 11 0xbeb93856a64cf5311a66695e17e69cbc5f9a678ac5221e2e11aaaf568b52fcd3037a3c7f78ac57629c58a449c8619a96219b494c5ab6f0bb708ad3559a4d4b53555f3d648910919e89323edf371314dedef18ec3434c33b267a1933d24b453555e125949419eb24f1668a12fc2c652c926a6abc5ea283431e2a0c942865a1576945683491638a8e915749b7cde3afd))))
(br 103
(br 105
(k 6 10 0x56c04a50ab0f142c75012ec4694e49ab61ab916a2ac55926a55c842ced4e176ed50c2423b492233d3e9424b51547662ff)
(br 145
(k 4 4 0x14a3862b01056b35fab1)
(br 120
(k 7 9 0x17e8b2ec5c8bb52aac4756e5390d474ff5598c5d88eafc4757e5345ccc2ac8f042c75566bb19cc2e486b365e455011c30d1fefd4687ed647e85fc050d42d363a932024552d0919aa34b17f90d7085086f4ad3c2ee6a8966852b442d54253d3e3aa3)
(k 7 9 0x4550146bfc7328c7e9015288ec35015c99a21ab50ad498ad47b24236024357221a29603638eaace614b1d2d480a85473710d5591e172ab2fcd6998bb334e123afd0fd3851a284e94c63aff4985aa548e96aad0e186a85472d))))
(br 96
(br 93
(k 6 9 0x15e52bf50d11a18b0918afda0aac4a8e347b24a0ad2999091fdc60a17e96386a34e6bf17212ab11daa118a50a94fed3131768458e6af7e876cc4448771ccaf4acf612e7)
(br 87
(k 6 10 0x63091868d580c8c2b54a21aad11b014a94273142f30e73b6125160257c9edbdfa424b13561a21ab50e6bf39e2b33192285e6356023246ac052b398f34055725a73cad438a9fc738a12b501324e70b)
(k 7 10 0x38cc90649aaa12b4e637d150d550c043f542c922a858e171ab516bf0bf2d4869fa42dda3f50d405aaa1398bf45adc9888f84864a02d329e286c72b50cfeab0e3398e738e2a4550d384ff5684553d629427f38de61ab23087468989fdaad380876c2d011ab0d16ae12663fbfe72a3)))
(br 82
(br 128
(k 7 14 0x13d0f55bc545b8af91a8428325a5a465c97a4946ad7c71a2a8e93338e9b371ab235b892d040fb4192d2d76f11763c4bb52c33c8d4e4953d0c63992650cdc1534192a7b2357b244f59226f454f45d8ff25ac9454f462a2b4d469494f5450319fd4f4d6a93b50c49cde3a1432b142689ac628314ba5690b1d0d642c9515b1a4ca31758e85da24cb928bb9e8af1fccb8ad0c3594e2e4c53fc8e82ab)
(br 132
(k 6 13 0x2ec5dd2c74850d725093d7498b1d244bba0aac2ae623167a27b4b7ab2435946314a15d8d13a4a15791d4f52127ac9538c943b4c9aa3a4769212a4caecc9988d10b9b0a42bb3267ae7)
(br 126
(k 7 11 0x3a473d8474a4411ead649d2b10a315acd31458ccabb738c524462ab41dd8abb558952b4e914e5db15a622491ab42768b30b1593410a7a92c92edea2f47aaed2a2ec64d245666e1ce928f17a5dd0d5a475d2f12c23a525a09351ce69a6f1d4ce921498eb2491bd652a1)
(k 7 9 0x2dc5b9460eea31cd7664d2c478a7bc5461cd6e28c93578af64cdc8e8d1324e62b498a92566871d5188ea24429dcad5db9c2ed4b5a8f5648a115f339764778846bd49893146a8315115a4a6250cb1ba68253d4378c75561ab31455a6ff))))
(br 138
(br 87
(k 7 12 0x5cb54cd1a650556952824b53348e9234cbf2ae8d9e87f09546932731a6525ce9395856d14f529aa4c75019b9f44a889113415e8525272b4dde242456a12cd73a3ca4a12e917217e73a44f15695752d76162b52bf459c870a34d580c34808a0af4bb5585324d7e282ad1464a926d15a84696294bd45db84abc75e343)
(br 127
(k 6 9 0x5d9a622d7e7d2822c5e28f31421da6316962acbfabcf42acbfabcc429d6a0ad5c96aa72ade22b57f43)
(br 67
(k 6 11 0x5ab34e10c5156b90d55cafec6911a62e45a9a655b1696f31725e8cd17e55af6821a61fd725ea9c78adc5eaac98a6ebf468cd6ac04a0a228099a42c2560276a35eaad)
(br 57
(k 7 11 0x12a1e2739fd52568bd2348eab51ebb11624d5abf0f132cbf5495a2a4ad47adc384f51a256af4b717ab978868af5ce1726592a1c6b744cc456c356aa30e9ab8958489bc75ea3548eab2e908d504d5b1cc42dd1a6ac3572ab)
(br 47
(k 5 8 0x8ea0256848ac47aab526bf2dc24c7f5c8629fdeaab1e2202b93f82028d62bd45ab3455ae6c6a3)
(k 7 11 0xaba8c548f55195608ea32ad727f0e35d8b92f4e7518f528679ae5568f05e902b5848b57a8558f148d1a8b5c8b52028d66a9c4787f5a9ce5f96e3c47397e5a9fc7897e73aec2fc5c9eab540898b8d4346a2d4e17a5f96e9117650d163fae5562ae8f16a3d4e12e5e27399c708b57a8ab5c9fd4623c2b516bf2dc23c7f5caac38d6a488b57087f3c4b55ca8c6f63))))))
(br 145
(k 7 12 0x4c4a5a9f3d0b1354d62ac5395e8d0beb13543c51a6a88b589e466b9d5a22cab1aa354fe66a9cb78fe368792b2e744abd930d1415693d6481cd5a79aa68a0beb10a7a9d92f17a9410ad579462b4c953d659afd0c992853b267a0ad2f5c266c9414ec966bf682314384c99ebd51a1465bc429fd5653d349e87fa6bd453b340d7639d93d7a94d27afda7abdab01)
(br 152
(br 68
(k 7 12 0x10d4bc3d5768d156d517a7690d3b6be0e654d5d5f6ab4c66846aedea2ec999a8cd3d59219abb70a3a2dcbf6abc4a18ab0cd53956d52645ca8e1a2ee12e71da2dcab2dea3868bf0e6b710d6a8b78ea8e162e4bf2f4cd3d45b95651b56033711d4957a1ff1117709628ff1e26fc05aa1926ac0473c259b41)
(br 54
(k 7 12 0xc91a2b503d51aa1478b51daa1379a673aec689725a942b714d4e8535aa9d0fe99789524cc808b1b1a4dbe2c47aa6576bf0869eb5f648bb5f8f53544cc347a9aaff788e3425ce276911aab921da6a707a9ab01398b5202d56987aaaf3d18a7a9ab017983251d7a90e48a4c7aaee86ab)
(k 6 9 0xc92d46a8b57885896b636f88754afc508d523c7354adc434f54066e5a8b5789a6a31a63145ab7d2615278d3c62d0cfe1aa7ac06deab)))
(k 7 12 0xcb1eab70cb33546af1ea445015c91d5785d98afd1727e9255e9ab01a0aac445099ea164466e23a5253d5dc2682b505dbfdfa84a3a3550d80afc4050d28afd1fa496031d578254d553c059a1ab017f85595e52d4f017ab24868356030d5c8fd405fe4041f4a17ea1abb84b4c2d63a355fe4357242c929ab01669251930d1931d0bb2e4c98ec05eaf1))))))))
(br 111
(br 132
(br 100
(k 5 8 0x8698abf2ac578855f8cd508bd4352a62a5c2561ac111d809452ad2a282fd5098aa5)
(k 7 10 0x2025c9d31d0a565bf42351252996f512a2871d3cd72475d2bd176275062ed01598951422e52a46bd43a63abd31682bf276a5ac68e8a5cf5e628273454c5282a52e455942073b1aad4a284344e7634bd16572d135334fd11af5a0828d732f16612a7aaaec73ba68bd1da4d57aab166b91770da5858bd458bf4558af2ad823cc24e3b3b4ad2e3cd1d59af68b19))
(br 126
(br 87
(br 145
(k 6 9 0x1631926b13bb082868b390ada2b266e2ac66a34c99edbc6aa823d62a1a28c88d3261b63a2d6c8c9ea465425161b33)
(k 7 12 0x2233746d141428da2d0426695a368a235eb4d11d326267985055a5157f4349935504899e72d07379d16b6404b111939b54a29ea6ad04404953d66e96895a0d3666971921cd4228478a02509cc39b2d2e3a449a3c79a8556a51325e94a464f54085ea5cbf8e85ea5cbf6aacc1a343a091d0d6a1d057e17a5f88d5dd0de315))
(br 102
(k 5 7 0x9ed048d0ad2c52e2027959c64588ad2c596504589aa7959a84c9)
(k 7 10 0x25cab18ac99ed046a8972ae830126e8c8a1bc44e462d06c7378a9014b4315923a5574112550d5a74bc54b1d17e21abf4b8b7919454b4915986ad045dbc54b1310125aa10d63e942d15b894a82a162852d044652e55c74a0a348c956b165847d8d2d28259c6499a8611b41448b15988352bc576474276670111a4c963151325893a48a1a39acc0e74156c8d7ef5)))
(br 128
(br 120
(k 6 9 0x1152e45168229ab98aa942cc6497e59d155ed504b9674511b15568ad6a856aecb916ed152c745588d5b8a0a3aa51355354a8aa35762829909d99c757e16699afdaaf5)
(k 7 11 0x4c546d51aa3345bb552e60c645297628b0d3344de3aa507350b555ec911d4c61a262e1628af275317a830572870e6af6aafc708cd2bdaa172d555870b342cd7266b5633391ea2355952a3a11d9b956a53359228464d5c5853d5298298995ab21172355820bb344b9b18f557d0e82087568d557ccd7f15))
(br 134
(k 7 12 0x4d4f5176598b92b5162468d42ca1c755f452268ea6225c4895aa317ebbb18ad17ec94753a15a355928ea5ca29ab23578a2ab457b24bb60cccb1a462b4579c2bb78c5489a8a42c44d2e60a3563708235834552d7625cc13342855e48d5ae11aa25e8b1364cb4598c952ca1a668d2970b12278c755e58c5a9e34313a578a160ccc78a96b35c9191aa98ad4c91926a966a166859bc62739)
(k 7 10 0x4645e96a92a329525aa2c4c6291ae115621d6a27b238aae417e978c95b46450de7239088ec842ee428ed0c5d95b56a6741162469ab45788b711d5f95b5ba5c5b976a527aa28bbab91d2ee82b396bd49291d2625c9254c4b95fc5682095a864a98bb498c565a56c4b6c74d12570d2c4cd2e60d16324c4344b952852d36632d22698b545794d3a52e13ab5988b9106d152c74474b9386862d4a598c55e30b)))))
(br 105
(br 121
(br 132
(k 7 10 0x1428912a50b042ad82ed156305314a972bd182b5050bf4a2bb51a4a4b9979193b562344b9292a7a863aa5141266bb988bb10eab60b1496889998a0a26621ff3318a1f4e910ec5469634b9e85c9d65715)
(k 7 10 0x35632356023564a162fd4052a4b480a3424ce7413555aaf22a284c57ec748e8af6a84391ad59085149539926af262878aae4628c51126095e4bb5602183190faad12e60b444652e5d88d35582a114a4a582c57e8a09633d2e4ad3144b4fa21d7226a8962858a54b90fec59ed2e2aff))
(br 81
(k 7 11 0x1facf7fab4455721fc50b3d1f7fce42f66a314bda08b9212bd7384d57a62bfd094682262ab90b98a982ff6ac047e8b980c8c0d580ae48e8d55cabc809aa60939098a1e02d55c98a224a5304cf56bfca7330b34555e2c66acb48095b155c91122a608b15ace48fb55fefb)
(br 51
(br 126
(k 7 11 0x3fcd10bb8987d315fead055ce6ad4b93d464ad282c55da945d9261acfb2768aa9abb4a8b168abc48de26a9221e31318a6aced4a29491b255ea72461ab012029ed5c091529cc8ea04b1a28bd2c491264952928ca95e22bc22592a56adbe76b3)
(k 7 9 0x3c44ad73155052f1395994ed517a314bd5c862ba63a08d53ae42ce762ce8aaf6ac045a8976294d4555a09bc555a2ed8a976085693b4cd8a976abfc2e4c5888a50d15298a97076a5cb99dacd8212b8ea95d309))
(br 41
(br 171
(k 7 11 0x10d4242ce6a929da4258a991665893a7698a1731d52ba411aa7869fe1dd5e2bd665299ead0bb2acb98690d7f864aae12c10ab0ee7faed8215aff6789da45662cd5e18a599fc4ace6af0d6599d2628e978a9d4afd)
(br 151
(k 4 5 0x2fc2957614b4b599fca7)
(k 7 12 0x1393f6df4f0fd538f1354fe10ec13543f94e2cd0efd14e2cd0f39b7cec5f880b54fd5390f33256305590fd6ad3429c7f21dfa5a5198493128aa6c66736f9d86abc4295e2fd1d26ac843f95e35459bf6df39a78a70c1868a53fdfabb10d788a73fdfa31612c924a1d256abc609d2b99a8b922aaf6ac0407f59c34d510f155c91557ce69619ebf21c868fd8990ea71fa21daa74abe676b)))
(br 151
(k 7 12 0x1765392efd0b329dfad514e4b9770d3c43061a0fe4bb04cf7ea44788252a1315761933d599fc9711256949465aa949e2a77ea94356725685994e9147460aec9992633d1553ab61ab90b3284e6254972cc599cd8234495166c5294509ce5214258aecc93a42cd762cd92c18688aa9c95a3ae917659b057309)
(k 7 13 0xa517252aec35a2aaf07eb25014e50eb324a768ff8a848b047f9225cab61a5142ce8a9121b0919e8abfc2b5063f94ea52bdfab104293a48acc5095aa57e81fd22b3295d31d1d229daa1426a9d256abc2ec95a7b4d7ea9d4a4ec6a89184894a4b697ed3ca2a128986f10252962295aa7f9dcf448976bf2b56614a7f1dc2ed06bf17e2e4913facd824345a67a92bf427478a95d256c759f57))))))
(br 153
(br 87
(br 138
(k 7 12 0x1726a997012030d15a1f5e6194d5435962b4b73cc669e62f4c1344e686a3c3565679a3acb96a5c868ff68a563d451b463a1fe953d4e92e5e63fd0d242a0b555ab511d749aa5052b11aa0c76864ac46c744351a6ac0596bf109608a31ac7d7e9aa2b4d118301479d2e7)
(br 145
(k 6 8 0xb933465bd44f45ed36765053d535ead50809933d358a2c64a29ab3d3e88cceca0bd48cd1542fd1017e996589631619dc05ab0d)
(br 96
(k 7 12 0x958f34bc241e6951928f848e780af484bb479912505961dc64a3d760ad2fe932d4dd1912a528d10f346c668b41095a54a1a2b9ce6fd15a5e95f0c932dc54d46864af45d88f276cb648e928b398c8cb14d7e8d9a8e11c280829afd195da348cac52a2268d3256b0d050895d1632737e850ce48c97e7f8a12fe8a738090117e47b261ad5)
(br 82
(k 7 12 0xd50736aa843d5420c639bd55a658479cdaac91fe354cb7a8e9534d5808cd162c9285fb370bd325fa6a9d22c51d355e62b4398736aa856e18c1855a8e992232d55086ac647e9aac98091d689cd1e3cc8088cc05aa55d4d8ea167365a5c202bd749aa4f4749425d17666a25fae7)
(br 75
(br 166
(k 6 9 0x569a2808b732e1a75282425014351a58a5427af3848cb86ad4a0864a3dfa325e64754165bd47e85694565b24bf8087d4761a11e7343480b2dead5)
(k 7 12 0x344955e8ad648bb0d139af4c947bf423d7a4a96ae911d2c5fa5aadc8693580901a082d503098eb2c404a2bf458bd5923d4b5a088d4765a0fa47d143f68abd8cbcc809ea5163221a1cd9a8f1d8809cd7ad50cd3b5964050d56876b2cad17ae911d65c366a3cc79af4ed1970d4a91d196749e7094356a08f64bcc4c90d46b2dea42c479e665bd4568f532d928ec345e99632c8679c05ab69))
(k 6 10 0x14116a7a9014351b4b21a3d4b53a63a192469eb41475fb371d20e68d28b417eafc749357eb9c4349bc756a3a4a0bf48eb2d7e23aa0bf48ec34a0bd5934d))))))
(br 75
(br 127
(k 6 10 0x74ab474bc4609fabb1d23f462a62d5648fd262d53a5e2a707193a45b5592474b1678c15da3c318fd116f564896cf496cc576f307aa3ab51e50920256b0686304609434c56b411826acb5c6a3)
(br 137
(k 6 9 0xf17eb2451632cf0f53c55a609fabb17a3d5093f59230456cb59e21ac12b4464f138992fd1faf55da3c2ee127ea1a4344ea8a52c75e2b7)
(br 67
(k 6 10 0xe13360218ae384a1617e569cc31612e3468cd6aadc21aad7a8a51930915a2b5c701a08569ce1640456b342330156bd5aacb27238de6354c52f484b060221ae11016598a6abd55aa3)
(br 157
(k 7 10 0x4f4608b71828fb3c643f54e628735b91d324734791d6588eb2dc70917a2b5766098a38cbb4791d3348ea9491b1418ce342b556e15af5294d514a9d424c165c042c4bd30632969e2404ad47470a3a6b23a6ab8d6e07364ad47e8cd3cab5970d)
(br 177
(k 7 13 0x1d343334a4b84479aa255e3311e26abd43568b190b72f4c5282d50a35e98a5d96ea58e85698b1d455c20a36ab14bb2fdea28c1e31d3555a68add9b010bb7a8b13559a18a5dbd438cad60b84cd51c348a8bd2968a4b462c75c646462b8dc228e1a3048a8a5968bd2dcc1a2a3c51c349628cb514538d0d51b04bf0e3a08a123ad1a2adce709)
(k 6 8 0x6ac04a0ab2ab8ad52c7421ab5658d12b56ecd1196595a4560218256b2e1ae10a4a6e7d435965a97ef5))))))
(br 81
(br 127
(k 5 8 0xcf11a38daac11c6172674346aa82ad47686b50bd2ecb913752a2aad298b52f4b92b686f1)
(br 67
(k 7 11 0x79c25011824550d464d12b56a4e42f62a52ab5e30b18a5a8fd21ae13d6462f4c52b62a212b5212c54490118aad52886b850960a3414278c05636691943478c06622e5ead515a7ea12354bd0c16aae602e7)
(br 177
(k 7 11 0x4050d1fa6a9ea23e922f4b711ec1a2c647e9aa86941474d5989311aac18c85ba24cf3066e17c7791a842e4e326238d458c9ce1217a58a3a7786ad42f4a506f5eae4a294a6ab3602454cf294cd7e817c6f5eae45163a48e6acd15ae18685ca24a50b15c97ccf7abc415a8cb35fa1823ba942963a0e68f1bdaab9808b91766691d3351ea5304b09a271c5612e7)
(k 5 9 0x4ca3a91a624054a7711a5c9c6b72325a9e2cf21a989c2c1))))
(br 93
(k 7 14 0x50bd5fef31ce08d56b8d164991e2fcb71728f398f12fdff150ee26af14783c51e5eab4b73c8ff3d45e9ea7ec6453b244551d569faf139cce132b516e2dd32f11327eafc7eb24e7458b51fa8d39c5ba845f9ce9984a24569fa1174b5396e2b4fd73a943f57e3f456afd2615a7a9fb193247ebc51ecf077508fd649ce13246a845c9c258ab57e1092e51a76a847eb251ec1)
(br 95
(k 7 11 0x454f513260c343d50d58bf4399e28ab5442a2a56d4d788cf23552074bc59e9d0cb3a57267aa4ea3a48a99efd22ad548c74899fe70870a14a93c63a9191d2aea190ef510d29a86ff8a8e11727f9c28d1feb160ab42255a435962b4956084f1ccf53c5aa3fd230e6c110d7fb3dfac91822b62a4bccb22a60adc6e4ec6abfc4488d2b62a32582182a16a9ceaf01)
(k 7 10 0x2762950ecb15a464f1678ad3cd6a1ab193c479c8d721e723202e7628ff3d48691219b013c54aad19e48cf152bf4276f59191229666c04569eaf152b5592a70ad6a8ad7ea1a23b45294d58c886c74f32b56a21a80a9cb911d44943529136aab5e2b7))))))
(br 93
(br 165
(br 121
(k 7 10 0x1192b4b925a9291ae140450455cd52928223d1b2d7abf43e9661fa5eaac2d5561dc8f5ca366a5145aae65e2cc52942ab15b4b9668f968a7bd53d94c244547aa2ab194862942991fa3162a8c96a8d9a88ca3cc52865aff)
(br 89
(k 7 12 0x20c7e9827f15e384b960d5c398fd304fe530fd304ff430c13f92f2f0384f54c9630d2052e0f140b34b93792d424fe39c4256a3d5e27f39a8c56a7a869ea1fa811c24be12bd212b18c8f53f48ca7a7a8c570a1b09648b915ae10d258b344953258bd5e28f)
(br 81
(k 7 12 0x29473b0486a5acd1190ad4bc365a78b849292907f52c94f214afd96bd44a44366b01a78b94650d0c52857d558a55c8c186cd450956478a55c8e13051586cb6c61fc4b53546b4452ae49a8fd3b582a139c243c93d3f61223ca514d46b3c9796982ff)
(k 7 10 0x5c9fcada850d142b709917b1533de26495b33c7eb051546a3c8687ec2488a4ae13d51e256344c596c247ea4af55ba0c1fc9723c9633492a42f51e27ed3d1622ae1202869fa434b90b745bc62a63b191538582132bf16eb50fe47a2427ab55ba5c4a5fa5ba9414c96c18491514a3b50d60c24235ea2b54a1fc8f8abc4709ea38612454c18698d5f43))))
(br 177
(br 150
(k 6 10 0x1112dc304b337862b042b63aa555bcc86cbc2f69a92888c26624be1b3b216304d12e4ad4c44bb14ce454cf1fe70a0c7322260b8d1e384a51cc529074538d6f2b)
(br 120
(k 7 10 0x33486c449290142e5ea32564365e92ab4978a59290b98adc5a95a4bd25669437ac84b7a021730d146cd85ce4b791d1ea66cd6b60b17a99b43679254ed6650c9ab9c928679aa0d4afd1454c42f48d39a3e5622c8f19c709ea970ad5288f5c9c2370fd9a8b192abe8715)
(k 7 13 0x1011ea11ae398c2497a5692bf47a8529825e8f366cd4a688979c74a69e6f5849453fcbf0b723d2b14247cd6b6608b74d5254ad4aab7e8bf1723d556474b9424f52d4bf71d0e2b410295c7014362a4445ca1b2f8483068630657451093366b0d7eb9c18259cec60cae8a294cd3b4f59090d276b73cc95bf486cbe1319)))
(br 171
(br 150
(k 7 12 0x10d3cc7e89ebf50d59862c450d71ced2b2570b23a12a3248150bf4ad264569ea3d5928f5985baac7ea0d4a14252a0c86afc769fa86aad820a54a98afd166294b2ad14256a1a3b4fd4352a4f46f629ea8f08d86a16475eab73cd2f13)
(k 7 11 0xcd3d68689bf4889430992b55f5b7a94342e2a3cc474f59483455f1d15ef555d0d137ed0480a2a21ab30ab167294355f437eb9c95a767f87aacc7e87d7aa5c7ea962615af512556a943d4a5518cd2956e25cb323a92a42a5568733fd13c3d1423dc64ad0b399ff153c8126fd9a9454d45bbd52e15a7abf54a434f515abf0ea5ba5e2b432823d52e52c4c4ca224951d39dfa0e6990fa9356acd5ef1))
(k 6 9 0x4b484941909fa9c9e63ce5b4f182849457e93921b1115efd7883d56e88c24fda08b723cab11d2cc88b8d1e16a52c256e97968c115e33bf5cf3b))))
(br 87
(br 165
(br 121
(br 106
(k 4 7 0x1214549aa7a7a8c925e8a66a2b01)
(k 7 13 0x13d13d76d14222b59ec542d62b252324a864c455a74cb46492d4555a4b51125a204952247d9ec24598fa5cc556a4046496b091023ed33156691125a9ac243ed1e5c957155ed041f6ada299a7a87acac4b91260cd6120c18ca5415c8f88ab4a13a4f5968919f456bec7a92aab0b23e9f6ff1f61f69194ca7458fb39ae43a4ad3d65a8f8aa34769ea4ad29848a716a55a547da3c47ae62ab1))
(br 89
(k 7 11 0x1110e75e86ac3419a658aa1a8cc2ceb3910e23ca50d29ca1cae3563e17a8f090d0c47ce496871ce16ad0cd4090d454f54c8ad32d4a4d473c54f15e8a125c2fe8b1508723cad3d59af16ac0442e4a7a84baf5820ae87568b5434f56592524abd24acd24aa512585bd51e1ea8725c7a8f578a3daac9)
(br 81
(k 7 10 0x4d43466b151d288cb4608d52f48d8a876b045c90b2d48d39d13153ace42362a8f82fc542fb0423c96a585ab4668d517a6abc64611acd528bd355822acf124a2f5e22f557413546698265a345eb9e2b01)
(k 7 11 0x4b473c543565a9ca4b0b14d4953985adc738cd788ad6484d466c9602f14254a20264c25824049c88f80aae2a2023d593092729588f94eb53c55a80c54c743022a8d65ab435596c986886864bd5e223572ad3043c5ead51aa2ac86a34d58ab2e0323))))
(br 171
(br 115
(k 6 11 0x937ecd4b49131cd1e9725a9092180a1219a93256737ea94749aa4e49aa5a9cc3501b19464050b39acc848737eb04a299b15)
(k 7 12 0x1354945a94b3d13584a428d14a60ac495a42d51e62b4f37a8c94044f56b1d0c99ea02cd1e6f58482b54a6a9ea972ac2a686bf7e86aa5c344f58e9e6ab15a354ad8eafe2b41095344a122679b0495c55562cd155f90b24cb311621c4c74942f34bcb48a9413556616b1d3243463a64a9495c55561263facc1fc9595a8ea4e87155f82cab4d13a47aacc8aa264d566474d542ce68f10b398d135add2ef1))
(br 138
(k 7 10 0x26aa28668cd7996f01a0d6c28df6a48b32dc8fa0cdc24c739457d9ccce1cd6e2f4cd2162f5e21a345335ce2f4cd7d9cd1f2b17e5a82b66a8d2c47495b1d498f523ad11127a91d6895ab512256afe822163354ea37d8671a3351ad0b10d48a5692a9c3f4ad5f9410b55195b1d68a4de343)
(br 150
(k 6 11 0xb96a9ace90ad39becb30d15ea164ad253f54a4ad0b60926495194343295afb59a3c48dfa85adc15b5b2ce46a3060bec6aace9ef3)
(br 144
(k 5 9 0x2cc35a1691adc335f69b8535ab0191a8c0d1669aaf18587495b1d3d452b34d580d0c3ee86f3)
(k 7 11 0x5987f60c043ece79aa6e446475b2769b8569a34191dbc2f4fb2fd12598f32de46a91929b9ce7d8e714139bed4a465414dc40bed6691b34a1859d0daa494fd12a91966d53386a9cc2b59266a246a8737ea4aa50d59ba4a444d59aacd1e20285d0c3f54a59cdd2506aa454f235184bc04446b737495235bbc46a9237e839cc93edfab33043f63323b7847a5e1739))))))
(br 81
(br 165
(br 121
(k 6 10 0x355662fa5c7725aa091a6aa1c688bd4785ac25d22d4c1508a1141848d522b417aaac849feb5628cd3d4a113a6aad566314e124a809fa354b18ab35f67f0c57e9c2355155c9157f87fad612a7)
(br 128
(k 6 12 0x334c52f43794273ae4598a0aacd529a8abfce1628d53c46ac55727904690f15156a562843c54d522a78a95728b166529fa2e5e29d08aa6a8d242d57fb0439e5e464235825c90d5eb9e6b09)
(br 156
(k 6 11 0x305151830d22b0b119598b3789438a859bc4224ad346c7157d858acc6a963158688b7eb343b4c54b525454ad19e60c6616e112e224b92b62a2d4bd15a8d23256ac59e4344a97256c5582ff)
(k 7 11 0x3f53710d8acbc8686297266a24d18a8e74650d84829d1a2c5e2cf7ecd42acd53d4ff25e888cd6ac352e858d13d59f2d216355fe7a8cd355e2182ff8a8cf7e8295fed542c88a1646b3e5a22b3525c4bd258a89790897304a596c2c16335495563fe2a3fe423d45351aff96b3ec6ad))))
(k 7 11 0xff1fe7a90b3d4ff1fec15ac548e93d0ff9ec756b092028a9154745ec0612e715a52531454e3142378775592f5b7989ca3a7358e172d096c355a4bd358083ca2b0d17a1671d529ea668e75cc0467a2affa184d687630b97aa3a7926a8e8b39ca7433ca58fcb616f1))
(br 121
(k 6 9 0x68c85153f46a97a59c048ca7a17b1996a2ae11d22f54eff25a32e2a32c25acc53a2c9d19632cd559cb5faf5012d7a8f5585596e4f56a7365823cae4b0ab4a682875987ab2425af54f09)
(k 7 11 0x32612a70ff8a9eacf0a51d3095e9cc42592193095e98210b3f54ac12f43fdfab167a0c445015e98a8a880bf52d6684a5924ebf4569aa1fd0b64cb5ea2f5012327ab2612b30fd1faf5ad8fd4259e4b41672d7aab53985adc7ea023f50d1ab01669394350170859b24a0a5615654966d51564b5674164bf4559662b5164ec05ea0b529682830577a93d80ace12cb)))))))))))
(br 115
(br 141
(br 132
(br 138
(k 6 11 0x2fcbd0931a2304bf346ab33358d112ac12fc25532cd298cd71a7c2d4bd9ec749f871d8c0e3289f56a715397e24a98d7c5fa3286a7b2f13e3f8cf1f0cd38cfd2abb)
(br 102
(k 7 10 0x126af192a71a2595555c8bb4a88cabc57aed427b23a4f5255da24324b112a994f82897a1cd32895dcc4177214c512205314a832532af0e34caed420754fcd51d68a945d9318683f49914e715dcc52a475a2f9)
(br 93
(k 7 13 0x3f45cbb4bd16a5ea240e3495141336f57ce75524aa1a154207332a85da08526542735a82864a1ce62fd3b49d92f4ece657c352af909ecd5123e498aab355083e9fc9f0c6af11a5f9cd2a1dcaf5e87d0ef430ea4f51ab976b0427a92a557a524a0c653d1192329ed052a4511950b25fa0ef312ab1912a90cf5da29289121aaae41dce3a4a863aa5)
(k 7 12 0xc926ac13b429d12bd17a60a544c53d768c1325fa4f63aa51da868af28c5ab4d3e8789894aa72fd934b1fa768a35e8c95a8b928268a62488e93463abd142c9528b5324275fabf7c8286aaed0bfaabf4284957e93d76a7c5fb2582730a35e8bd23aaaad4da17b1d448c9053a05d247572bd3454a434c9345f22f450bb58285))))
(br 127
(br 138
(k 7 12 0x2f4cd4c51228cfabb0bd2d6624f49989fa9cc4fabf0cd2f4bfaa8265825fcc45f99b3d4f84697a5311a5ea24a9afd191415596316b114c97b3d5da5413d282893fa644cad431a9d762ac888cda0a653ec51419e941a48c12f51e4f460923496285d94645a9c1c6273321643d04b5aa84f94e710b551a1e3ead08f29d9a156bd4884f57a8f8e84ccf51d132cd4f869a7cab1552d55e9312689a2d5ad1)
(br 124
(k 7 11 0x2fcad0a15a8bb5255a68c741925fc744fab6aa324bb1e25dab6920e2952241cd2abf98bf429caaabca9a3ebb047e7271aaa92a3568a723a54eaaaf68b3410a2d4e64ea7c99aec5db345dab66a1651ce57290991c577317e842d552916a68aae3ac5)
(br 96
(k 5 8 0xbd4b40e69f2ed8a6ac441cc28cfb6f18a4a95334ca33eaee8209f98a567309f98aee66fd)
(k 7 11 0x111233351aa17653c458a66cf4156899ea92504a734455ad6ab1d19a29d926292b0c553b24ba32512fd2228e8d12d4a70be96a644f9762ae3ae962822576e95e86296a5ca7c9e97a8ea9c296f1458e6bf6a8a91cc53af44f9615387347552c51322658a29c4accce2bb7ecc45e935356421a2ab2f63a17256cb4988bdaac75e25052b26b492833d283194c5faa5))))
(br 124
(br 102
(k 7 10 0x21499b08b544c345195e0712651afd16a4cc357695099a09612656a27c4fa656e538750855aa7c42a9c7ea1a995db14458934f89dc343bc4d4e4354107118d4e49bc55e0c6a722c9915e935d9292928fc545ac3546ad0993993e578a72be2626489a9c31932b70ad3eaaa47abc3ea6e8fa8e2ad1)
(br 137
(k 6 10 0xad0852963a56b1462a3a8687d56b24568ad6089d474ad15a8762aac6283eb14d12b516b701ecfb578ea1a244a2a827d8aafca984d53356c5456bb49ac36be47478c3456a8aa0c56aeaf)
(k 7 14 0x26427d8a5dbf4768a4a4ac9314bb7ecec555491925dc95fa1922ed5b252d4ed8685f9825da5492a8476b445a9db0da2abc0a299475215daa15d9922757e21abb5688aab5a20855098a56aec5095a62851c55a2ab5282fd3a5ac345f9c6a10c92eeaaa4ab42aeb2a4851ad4adaab455f1d)))
(br 126
(br 102
(k 7 11 0x254d621cc9478875098b410c9538c9254ad2242e9c6a157843ab51d51cfc8ea32254ad31652091539f45da3a8917695132438faad14e1453e5db16831515a518a0b156e254a0ab4466aab0a855e08b64cfd4f231625184fac4a353851a9d6e2c48d2643385f4cd8c3b54211a44af499539c57731)
(br 142
(k 6 9 0x3a4506468ad548ad245d8d55f97a2a4a762cc48a8ed50646a49422f5d215af192abc292455d9922933b28253aad8a2632529d7aa5)
(k 7 9 0x14150d490732ed8a74cf429cbb64c941cd825d9931912a27d82254a75e90f2449f628e31c69f9b850a7cbd09fa0a1ec543cc415abd14ec991856af450b24bb528c90a61cdc6bb60850a9495992c114a2b4a129e46a91922549f1421f52a7360aec1f57e5383eb052a444769163eb043e9da9156c568aaf)))
(br 134
(k 7 13 0x733c66eaf0d50eb113c56a76ae4cd0c5488b728c62aed9a176b918a4edaa9121c355626497651b342e4c90da916a8b90da91628993559b795388710f27daab90a1225aa27c5eaed32cd5a85e9324ab364a04f9cd396aae4bb76cc458829d232f8985395ad514ebd08b56ac59b15)
(br 133
(k 7 11 0x5eba438cbf3e8955e85acfc5ecdd5b150bd56bb42d6222467576ae4629aa28d7a0eaa30ea9f2edda0c14fa1c3465a76a64254895daf54b3125a4d451a566249519091518994f977317688ca544a4b1aaab4d11292c7414cb140fad1255465d8a32653f318ab34a4839868c455f370be3455f3faa93f456ae55d3f94839adcbb24a555a274abc4955a22b5568a8d7b1d)
(k 5 7 0x98b5489c94989332d4d19a93192b341a331ab8bd2d449cfc99a96ab1d)))))))
(br 135
(br 91
(br 137
(k 6 9 0x1061ab4f4595c436ae253254b4d5a78e9116d50f16890d45ce6b643149505d29295b9cc7c94925789ab33)
(br 153
(k 6 8 0x10c5798c252cd1d26a9dab939cac62852a2c8f9d8c52a484a6449616a5398529cd721aab923d5e53)
(k 7 12 0x283153e59a9d8a53e6122565742ec6731638591f23f3f25a948a592c26a63547e99a628cd6acfc629fa6acc4c10ed475d2153317e9e22328b3b5aa3c4d590a9676830ed2193b276738f8a5a9e7385acc3159a356624ed5b8e8a0ae45c4ea5ea82295a31d7491d888431554f531a08989d69e577e87317a9b2bc4e9324db364b23)))
(br 71
(k 7 10 0x34c16e2684d4c4d8735c8b9698af34e26355253f59b2b0b92bce63050959d2c3f47315a60972874f8f944c9ac7425ccd7ea4b0957ccc4b8c97c861599012629ec25393b582465312cd011330d3b5aa18b3109d8ea94c12cdd234c1cd5e294af699fc57ccdfb3b)
(br 61
(k 7 13 0x3c59a9f1a69b304bd15556888ab4d13e9d21dac1335421d2bd1fa24e4acd788e952d23868bd05978b348e98244d9aa16aabc335422bccd56a1a3353378856c747eb34285fb0971aec3f4d5528bd8e85b23ed38990b1d3130ed494fd948fd4d61b4b84acc869da608428ea5e94b1d23a94bb5d214b59a46ed8893328276acc504fa21d2976abdaab9)
(br 51
(k 7 10 0xb52e4719aa8e8b5306122b4fd3559a274f115ad59d911304e9355729f1fa3f4c119ad54a87521d5a305721c6631aa732223c529325fa9b3e839af4c12e5d2af2a64e476cf4b18d569d05539185c9414957b1d24a9497271c267e3a4fd354608f1748f17e9aa4347e76b3)
(br 41
(br 171
(k 6 11 0xad2e4b31a69b2762e5367f1319588eba464966fd306769f1124a966252888e3929f50d2cd320c9869c68b5684a9c65c9fc8b60859cb5212a690a4b41444296771d0995e8c14aca5d2af)
(br 181
(k 6 9 0x11d74ae4a78ad0fea55e83fb35094ca76bb1c61d2b52e612698d52e5829f17214a608d598ae4ee18a8b34c699c6c143aac3c55a608956a92527624a952e682d53e91d2e4f1355d2af)
(k 7 10 0x4594a39884d4c569fb3b10a9cb050eab0e61be9e0fefd9daec2127343acc1c68b24c94a1a8756860933234ac4253260d4e4a4ad5388824d5af10ad8ea12e304ab35e2335c67d10eb3435fa22c932e460a5449acdaaaf)))
(k 7 11 0xaf44c7489a3b1514a1567888b71d05332527e8aa63110bd314bb41862aad0d698bd31457aedc6fd0af89898af4bb41852aad0d2e5a6e913a424d344d565c88b2bc57aedc6c10cd2e5760c541a94b90e930676bb16a7e93244cd374a6cfe060a0e7638cd34d9fc8a966734f91530471a2c71912529138a8e3609fc3554a8a9cd5f57))))))
(br 105
(br 127
(br 126
(k 5 8 0x4551d1325ecbc8489f9825dd045e993098ccec4f5766288f3155a3163b33)
(k 7 10 0x8aad48ca3a8688ead423da2bd8aab44744dc557a4750d0d15ec555a4b45e97656c55332f1094665a3142ad7ad112e47a5ead8ab0426e8fc555a4345dae4d111f8aab56a13d2b62a96a644fad427cad8ab458b1105c95ab58884dc7d132033b9088fab48ca3abd788ad2f42f63b019989893986ad4a09335eab45295a4fb162ad5))
(br 137
(k 6 11 0x19259ab4749ab210b56485998464bc4a7a5d5b2d03d92f1d4a69e2cd319da5f3925e48d2f56c544ad3923e4a888c53b455c5582f9050bb5825a860a4abd4359309)
(k 7 13 0x11d262344c58ec4495897a966217b311365d94f3b14a1dabd57c8e324c6223145698abd15a285766297b2b8ebf4579723143c52e8aab46498afd1fabd17226c8f25d7ad58e86aabc6289b4957b1d17a485aab991892af4888bd4dc74888e98e97a6aae63f0107e9aabd2431d06ad3cf651546af16a29dd297ae6470d0e64452517b152024bd1164d2d3611f2511d52ba476b067709)))
(br 93
(br 127
(br 153
(k 6 12 0x11523a8aab42e4a111f78a02ad8e880833a833d4058a990bd9e8a78fab62b2f098a544fb14a4aaa8fab62ac111f5e8c52944b912bd8eba4988358fa0cf4162cf44a91660cc62afd)
(k 7 10 0x74a0c7487d4c4e929a8c7ea422b4e9212b1bf6333b1195691d748b527a96b1622475117ecac25ae9a99c64b47ca2a60d2d471f2a62a69949853af44b84555a6f299292f54f4b518a322c445fa4f43e98a37cfd418aa64133159fa9dc72f))
(br 133
(k 7 12 0x8492d5cc44928a527e98ae5d24fe231d0e962856982ed5792d2630d13f5aa671d27e98982ed5c8ad668951da74982b984dc49699a335e2262cd86a6449612254c509584ba4494e94a9ce8a8688eab4e978af44555a314ad5c89584826566bd07b5991549ab55e2dc2562b252b59b29)
(k 7 11 0x11d15acd0f14a69e978af53e660f1b1c74b1b34a2a3aaf8abf45e9fa2be2a294ab14a748bd2955af117a295fa294a113f5e9f55ae31433a43ba955ab98ec045698a718ad579731114a668bd24a8e8b095b2530676a51338eae602485154b61a2235319a5e8cd2f67f430bd334a5928a55b98214b1d74ceca9a96999ce131f)))
(br 87
(br 153
(br 132
(k 5 8 0x464609fa92874c55235524ac91255e87faf62b011fa28a7faf5d31d)
(k 7 10 0x92bb448dab010ad76856993257cc4c929aa2f5d217ae97d8bd276a2b5602514a2ca439cec146a1a7a763eca10fab1a2c8dfb1903a57b6952a46495f22347e9d53b0891cc6aa5e02bd9ac74344ea2553e3e5293555a4acf91d30b17a3a5a24e56160bed01a292b216ad17a23d0b3ed5b39898a0ab4d11ab013a63a0710ead16697aad09caf5a28088f5543a91a5ece55ac12923367afd2822fcbd80b55ff15))
(br 159
(br 133
(k 7 11 0x5551d0a11f536d51f61726a9eeab110863dd0c768f63ec648f71150d5a12a56973436aa4c5e8f1475155685e9172d455826ab8c17ae91153a8f1438f6ad111455215a9dad5a2880b04e98485eab4e90675a9dad58eacc485da2b5014e65a4a4d12f63a6686ac64e923ad10cd329c66aab62aa3)
(k 7 10 0x14545490a3228e2a50e3aff202354fd1571d8886a87d7ec747f9438ec4526252fd1fb1d455c72b12524afb8a856d151d88815ca7a2ab4aaa7a5864b15282205f6768a29eca32525e992d55388b71c65fa4ec3c4e3569fa2b4fd4957a2dcae9d4538fabd6ac760323))
(br 165
(k 6 9 0xaf1119b153fc3362b2b02e622355119092578d3e1b2304064aa50ad9690192b051551890a5221d292f64b454256644486bc6470b)
(br 171
(k 7 11 0x4851d45490cec9ca4a38c3dab4d196899908d14242b582a3948569a24956622c7360cb4a28e93463b159bc2c436128a86aa230d969152224561b2d569094846a90d56cb478c95924b5252b616ac92f5670d24af9456724a5394b42b4e996da490a72f94563b1325a74889295e2444968e917ad578c760223b117c873445fa1a27cc4c1f68ae308eb44cd498c7630bd3364a3a56a3351d689ce2b2b)
(k 7 10 0x484346328ea4238e2a485157dcdc96c2c749aa354e98ea221a27dc6460c465a3341cd82d59087d0fa53c65117e85b91f378acac434a2c4423286d157a29d9afd115668bd9bce5464050b16a6ac4456866a6cfa50bf56f23)))))
(br 81
(br 127
(k 7 12 0x13326652cb490a3b3f0ad8a8a18e8a53e44fc28a2d5b1558972cd0e985a3242d338e91916a42e1223e671d5282d4a74ce727123a475aa7d2669f847cce7226ca5a7ea797c049527e7d9014e666ad8aaf4849112e4256028caf48fa3288ab65a0b596ae428643016a9fa0abaf60333202890994f871af60295029cde168f83ed249cc7c2f6735599ab62ac1)
(br 102
(k 7 10 0x12f47c5c9aa4e44d54156b562afb123b187d17a56bee7e53c91d8c2c5aa71cfe32fd23e53ca727c43ab6470d11d8fc24b18ee2531d68894bc55a1e28aa1a9121a449424cd731d23245652ad6a923295152671d22aad929234c468972ed2630d0896881a2bd988d57dcfd3656c56730b)
(br 92
(k 7 10 0xeb390b53565b110439315ac465a4e4489313acb5da4cd2908f99af63b0b11f09cc2e632d12f3a65a2948599c757a2467d12147d0e5e8752f63b336ac0425b0b47d661ab0b4be624b478af6470d097c057a2ab1f76a3b09)
(k 7 10 0x1221f4b59fc2cd111548ec61e286a03239690142e7ebd1fa1829abee2a354c12f61612ac123e8aaf602a52460b59fa6c50ca6162d5a226d0d04db56461ce67010e3569a22b5253a54a1d33f4dc2d7b1d08ac7d1d5a8a0a53330e976c2c282872d62a555db1f6088cc2c5063e49617010e985c757b09))))
(br 75
(br 153
(k 7 11 0x22acd3fc2b5924758afd07fc558ad52161ce12455fec11013548ea12fd64856bfc7fc742b5f274c4d8a0ff8ea323fe2aad1fed52768a8c58ea12fd6688aa3aff0f6a51facd23b095ea9c8a915808bd8587318a63294bd8e90b6688f122568cd316524a63af98988f38e12b7)
(k 7 12 0x2f496b5485adc4be2aa524625e2b56f2386886ade16cd3fc8590197c24848bd8e89497b1d22acd4242f4c6ff978669fec5246bd3d9562171d1d260a5f095988323ae30d5344bd1fae38e99b231c62d4bd4d89b14f6aca45aaf63a136bd849192b4c566c2d6f3f))
(br 69
(br 153
(k 7 11 0x344b51fe4651566ab48eb148aa1684856c55fec106aac43ee2a44df2ad6683e6268eab447602d50a58cbf5920ad7cc4d8aa70ad15a789574762ad5071ab62ac189876b04fd848d53f498c7455daa131555222c4fb577ea5f157fafc232cd2771d7e835676a58084c9cc8e8cd2531da794e160d12b62b57424345228e8c556be626b7)
(k 6 9 0x3c4d52656f0b24ce31015b87e9aa48afc4e98a528754d9019dade3a07132632fd1377e91985add9b23))
(k 0 0 0x0)))))))))
(br 91
(br 135
(br 153
(br 77
(br 134
(k 6 10 0x3f57a9da6270c8ca790924ae113a7697ac1a98534fabd182274975eafca1b2892a7563290b516a536691360be45a87325c4baf4fa4943a97a5ad357f1d)
(br 120
(k 6 10 0x53498a72284b916b3d16b31a6875295d31d142748bd262753e6aa52bf47e852c75d31519a7089d336521315aafe3b25)
(br 148
(k 6 10 0x8c9a2970589f27d668ed2f57e304589c2ad1da5eb452f5507d4754a4957a2654d4959a14a7d7ecc43aa2a3f4ed1a240c754a13a755f89d294f2e90a58e8732fcc17e8571eca50aec13e5daa1)
(k 7 12 0x3b4fd1317ea167ccb49e8bd98c741fa25d7a47d9a4314d02424fd101a69fa74cb51d23b254e88eb444069a9288f7e90974af4384f9808fa47876c954d8fb34e75319a1d4852963a182a57685ece480a3f4d3a48ea6246549183313cbce2ab91e6495154c6164b5153847ecc5f21f34d384345317eaf44494a7c89ea9a7d285312d7554bbce3b37))))
(br 41
(br 87
(k 6 9 0x4043ce2a912827ca6466a744dd5aa51221827c9651ed515a9b8ed45572404c18689db2cb9202ad6aa34569a2b5)
(br 67
(k 6 9 0x790e1629153e5aa910d1668d1315f2315822127344a643e47b9688a9aab945aa419af13855a224c138498be58a1ecc11da65315729d1373c56a42cf9354ad22a6aae4f222a96a62849cd1aa5)
(k 7 12 0x5494a35522212b94e9ec849374a4d53c54a314a53557270a2c338629aa91384629aab91726a9e2a54585b2751f3b0d54a5224e91647c4c354f96689da3ad54552233456b8476a2a629aab94f8e10f346cb5524b4e14c822d2da69e68d08b68ad4459e54a4042f602b92024a52578b34529f2225021651f78c746a98a668c552879c7573313853a314b5264a69f29d11a5aa961273)))
(br 101
(k 7 12 0x25c8b1ecaf0709dd3e0eaaf3852e10d35542af3d85297270d3c7097252cec86abd1643047c5572a78a7ca55e474fd4545c94b1945bcc46a7622af3a09090694b8f652d954123278a1a98b5652334928cda6c261645479cc49ed34284f1a68590b2753ce634f0f1436764dde75b8e94f09125d9a286125123a4c652f318a44a645298a4351d56b85f273)
(br 137
(k 6 9 0x1da5c9e26a8b5af4e18e8ad5054953e527b1da6a8eda08f1355f21d462b863a2b4c515a629aa7117e9d94a2c2fc77aa929a4ab64a48d9e26ad06be63)
(k 7 11 0x4dc868b1ec3850e2b49ba1a6aa8450a3d5e6329a1c2f94758a2626d0fda0a24a69e67ea94629c24b59af90c5285fa2d4a1a69e71d3b8a54c49bb343893aa68f39bc751e1fb1d101a6b857e730d52132957866a6284c2c669c298a132915a628ed508a1314ee47be4e72b)))))
(br 93
(br 137
(k 7 11 0x1a28dce43ccfdada9e3f47494247bb6a63f4f915a1dc7b5091eed8d9e3411124b8f1435164250d3b51e1fa86bb5073b25a9c91bab82f4e1789c67e07b50c6c50bc50da7855cf52d1d2478b55098a42ce6a60fa8b23c3e94a839dc74264971d2a55683ea5d8a1daa550850bb48a92ead1224c9424bb14e2106c508352ab43da85bf29)
(br 121
(k 6 9 0x2970915a62b84adc744589ea63572629ed3cee19a7698a71478732bc771b1a2264a56288b23d1529ef9156a527697568fd3b47c92e52c754329)
(k 7 11 0x1291cc9fa9a3858252cec334235531d449250a53ca4499096c7e3a8d56846892c251249484a34eeab6290d4b51d256ed109384ed959dc3b508eb125344ed8e9c2a11d63ad1d968f93ad0ba0a7679132314ed50c251e3350927ea698252cec8a91d2832552862942a59686293250be453542a5849cd0753)))
(br 133
(br 89
(k 6 11 0x1253b4cd42478a6c1947d3b59a214c584a5c22a92af4c53566224a769d492ca492af63a0f24c65a8dd04404f32524aed6695353d4b849cc47515a0a1252c5093647cde4aeb)
(br 145
(k 6 10 0x115a485317a9b52e4aeb115aaa0254c6ac064acd29e1ab5b9691113666d3e4b310cd2d44fb15026a939171a7cc4a7cfcea25c29edf5c941569a27b14a6a9e28324a4e97278a6d7b1d)
(k 7 12 0x4b52b136a7a573112949682454688bd888629f4b5a6c74295156689d75c966e3b462b34eb2523a88f5ec767240480b345ea3a4059aad212769aa8a94ab928475a12c522a4954ad196d4c6a81ce6e2b5e2529d44d94b2926e0e6a50e69ba9ac6bd8e85e9a262cb45e98b29848a694d96cdca6a02194811ce4a3e47d568f91f5a24258b5325a95a4a98d8d9a83)))
(br 143
(br 57
(k 7 13 0x4e60278c8c56879a6cad6f8ad5a852cb5a2f91a2ed0b5869da29adf3b5ab3b2227c86aa4a9d1f32d918c53351579cc41e6a9c568229aa0941a9cb5be48c96d4e4a141adbcddae11375a87c94b2d68939506460b33c93a57d767615a449a3410f19eaba9d0d19ea824dd41aeabd2da9c74224a08a09c280af69aa518af9a994b13e8ecec52a4a3c99a2828962d4d6709)
(br 87
(k 6 8 0x4c90d5a91d445a226c44936e14764b230d11aaa1318479e476a346aa84f60ed4696a434dc4c5a8c23b52554a2a2e59af3)
(k 7 13 0x1ec831669b08311256906875287b2e4e121d4211256a1d3a2b69dc4c8493a3858296d4d3643166355063b48d0ed66a753644cd5344ed1669f1061da839d88343a948990e9d0f1898f19185c93a4959a791be66a2a8d3c4335e2b5a9a6c861ec1e50eb38d99c2ad09166cda990d182ed08f27ced59b343698213a48c7566c510623d66d59d8336a6830509324eb14ad708d12b59b231c266bcd0e5b)))
(br 173
(br 33
(br 145
(k 6 10 0x28414ae97ea1a57541628aea44a52e5aa8b2a66a8e978a1ab51163a452b167a2e4a11aa899883557266cf450cc61adf1d23c672474b9888ab3c5fad1)
(k 7 10 0x88c85310fd9b91d788b9284ad225ab3b1378e89d9483aa9a316233796d4c2052e23ad5508629ab1d448275731109b408eb4ed0b296f8b93349d92242c75dab32767c85a9a2bd3845993645cee3a1d25298a1ec8b6ad3e531312145439c7572484314d12e4ce2d4d139c74315c25354a5359b2d9b89d1a29115a68a5c8e9fa76a8652f3))
(k 6 9 0x66a62b33cc3356679a5caf019e6e9b7986a9bc6a99d66354af31d8c0dedf50566eb22a7e85ccc5aa23ab5172d5868e92e52943456b56268b))
(br 43
(br 183
(br 145
(k 7 10 0x16a7322e1a4365aa0d3c8e85326dd616b0d3a45069aaeb1676354c5344868736a98ab92028688362b34356026288b1cdd2a5a7cf4588a52d5362d441b7e9622c2c862a2c4696a9d1e4a6730cd294b258a0c608b5274e621ab545a6e9f31)
(k 7 12 0x1964f5414c69632c9b137319d894a5a5314a94a5a9ba99cc4c484ca69622c6acc4628ed4669a35662970fd968629d31d4b519a6a62a50b5316123b54a435c2c19da0c2433d4a6960d1315f2cd0c176b844b8c57cc766e19ab53148ca5c4d9d25088b62b0676f3))
(br 121
(k 5 8 0x22a9118ae1022e83318aae49f8739ec6caba7e24439a8445a769f29039c95c20c539be59b37)
(k 7 11 0xef1127a2ae82a6be42628925e224dd3d157317cb2c98a223850994839b84d54a65638494a9676832429d8a08c515af13e50d9ed5d4f94c4ca09639d93d16b31a58e93453d0fda09a3551d670c967e12926275384867b19a708f13552e830df1aaa93c4355724355a62d74a621a7d1e27ea94e141a2c3554a21ad55c8629725325a83669ce9f23)))
(k 0 0 0x0)))))))
(br 145
(br 111
(br 134
(br 142
(k 6 11 0x14e4f5562ac79b4d3c708bd27c70a466e27c9d246636f26e157551e69f210ab234b53ae222d455a364278885224ad275c248d1415a752f4e1aa8af14e9a2bea62169f33)
(k 7 11 0x50bd4e13343062a14f3d8da6630460973113845caf68a910eb888eb3d5aa1ea5cb569a172d53a8cd4ca7c14d7592f1d6b2a2bc57a0c63acf289c85aa1e4633d448b35f23348a8af90a5af514f908a196c4e523e5135fc998bd96d55c2ad))
(br 126
(k 7 10 0xd10c53a4d19bc745698a0fb4568b342c57e2058a264b168bd462c44a2aaa53a662a4a12c454942d57a8256816aa855e167374a459b559b1906b4e856bc4d5142a2a729d0d620d4f3f218d13145fa74f114e62b551713)
(br 133
(k 7 10 0x2b6522e4f15ea9ad5046b5572628d17c8b93448fab5e32d1f213abd74c942b59a5c932314b92b57a15ab915a95a32cd1d2b08b9aac4e7f151aa28c9f2750218b1108d5cba4f10f12e67f191a23a55a1d3452e58b713a85157256bc407b5cc46aa20c9d28c97749558ccfc78c7d7b1d)
(k 7 12 0x27e8ea727b20c9ca3a6b15e1528d284979683dcb5394e86b1ec789aa839f90c3195f35baca78f32b46aa0c5c9ac20eaaa79fa2c528a5928b32fdea47420c895a8b5264faf50fa21d6acd68868aacf5286eb1a250ec226f69aa8b3a9a7acd56be44c4d15a855badaa2d45c96f47ca78e88aae51abd09d7091313ab946b15e711))))
(br 117
(br 128
(br 146
(k 6 8 0x9d21aa122a9caacf11e32f04eafcce57cdc4e88b54881275420bdae984a90ad2f54e85558a5335e33f)
(k 7 11 0x1154e44f53750e2a274ad3149931939446aa23abd1e2cd23af514d8eb167f5d0ab3c51b4b57a214a566817b6f42c6d2d6292d1025c9e33f7a96f172629ac5286295a853ca9e2b4110a2e59a29c5492e4351d42afd7a2e4a15284bd844bafd8a17ebd3342bd7b1512d78a942776146b14a608525d7a66d54a54553733))
(br 134
(k 6 10 0x15d0d529ccc1cd7e7a99a454a2ba4a75a915574a74cc96a6767aaa7c908b54968a29b6f59e671d10b45844ebe9da2c79538a13c4a2a5b115a93792857d5545474494afb394e66ad)
(br 133
(k 7 11 0x669255e9d226d72628f5509d45c98a1f4e917ec58a850be4d5273417aa447a8a0ae59a9f1aa314a1408b12d4cd2845aafcc53a84bad49d13a529ea74a4a9b146a1678bf24a74a6d7b1d0889e2bd3d8a526c9945874a4a9b2d459ce94da868b218488f24e9ec5c9aa50ce978a2ca626696d9c46e3a92cdce6ad)
(k 6 9 0x33ca750c6ad7ca094196a73671aa496cb3f139474d623a9288d3c4ab9ecfd4e13d2ad4ed516a2ae4a08b9eaadaaad888a72fca18d53eab44c92e45b162af9))))
(br 141
(br 87
(k 6 10 0x8b15a990d6d11720d7012f5a2ab26607385d3d3356899a2d9613253cfa7371a343591d65889111454fa9f6891511639c2c398c70d56ad47a830b5602264d17e8afc9478d3e1aa1)
(br 57
(br 167
(k 7 10 0x29499474f307e751f2354cd808a5335fb410b52b61a80af4355422cd8a0e350bf41ad8a38d4301528629ab1118a2949d5e9ab0117b0d5c8b52e45ab14b3668dc7a95a1fa889d478af4ab8e856bf5e64f)
(k 7 11 0x8e95ab521a292989aca2a62e368a662527cbf50d276a6c064b5f0bd4698a3857e5088ebf5c621a525558e994bd17e6295b155a9590f12863a569e64f0e15f99e4a19af923b0b115554a55e96f6288d66c0466bf6824451d264a52aca12163b08d52b8da337))
(br 51
(k 6 11 0xa5384b913227ca3244d119a9978842d9a7ab451a5a97c29c8b808f17ecec5c966132b3568296027aae4ad4689d1c2ad3d57e2b56a87)
(k 7 13 0x2e41e680a1ab9428a721ab9788cb202b929d9a14b012b43d4a58092256aa47094a8092256bc46888d628914054e56b34474f13f7e831dbc3058a2e4a52a48cb36ab3f80a1b3b0b93d50d21a5fb15221f35f5bc5f8cd5c8ab2358b3f808435685a9ade6870a71666f0a11a2f18ea027ba787aa843e90b4c96ac5266b9344be1425987cbd54e911f2f30a76694119a7aa9ede384f59fc050ea3))))
(br 87
(br 153
(k 7 10 0x16ad10f38eab43e519aa9430b13d234fa224ad34426ce33551a7d1a2a18cbf45e94a38e2a2b49b6a84dbf45cb347ea942b4fd23f4d8ec548f91f3f4fad54688ebf5250c2d550c042c4f93553e1ab3b514e1568d517a25dab3b809014963b0d)
(br 159
(k 7 12 0x24a494b51adea4947aad6aa0f544ad48a8d588a03258f85738c80b5471a5c3562a35622b53ea6c6a846c059a3eae41f4f611b1f23e859c67d4d83e9016a95c6aa870b45ab40fa9b24a7b6aa8429af18e84dad62a25a8ead4cd1e271ab5f244c5a91d78c2dea38cab17a52bc6023c47d2dea11ac4db8dfad1)
(k 7 11 0x2a5427d17ad125a356430124a494d13c57a344969f56a6a8ad1aa7d345fb1108b568631964d95cfa19a5e96a9b2e42acf1b3b44d71542c3ea3e224b9344ad0b52b9f51f88a1653c4556a44521456aa9f16a2434faaab61b4b)))
(br 153
(br 75
(br 134
(k 6 9 0x6593e2f602276a2916fd3555acd17a5682f4ad3dd343ccbe02e113606f80b847d1d29b4e8e90d54dd34f31d)
(k 7 11 0x3443ea3aad314245aa197314659a32c9b8ec2c629a22f4d515aa515a3e9aacd8c833cbda7a764dd37198ebf47ea622b3150818ab1465936d56685e98b1570870b2cd53142969a319c25e8f1354e39da142aaa6a966e71bcc6695a194e94e9372757a32cd113a3a502bd5293b0fabd6aa6e3b01))
(br 81
(k 7 9 0xc50a18ebf42e5e2314d550c044fa021ce3b0d1fa868cd2e53e2e4f93f67253e3a14e62b351d172f18094c19a9129a929d31d8586a99b190e9789431d7e8a68fa6ac761a1d2a523ed52622f63a8d11d6aa86029b)
(br 134
(k 6 8 0xd55c8f93559a9f13b589aa3c59a70ab411b3111b3b6a9c30110a669e259e7617e9d2b4e64bd2511a5a9e21aa79234b5b7d35371d)
(k 7 11 0x5547d31419a52a3b374a42b49b8e99a52bc43eb5632fd115355722e4c52b46b6683a69e399d4cf8e8d51ab3122a929293563298b346a878ba4ea3a59f1d4dc2c2e63a70860a6c8e95ab96a862c7426d9a14b4d8ecdc2963a4762ab92622e4a726d9a9db551a334a519a2b54a4c4e94db55e301))))
(br 159
(br 81
(k 7 9 0x8e8817ac7c47e3b110d58c881252409ab197a82753668b3c4e9aaa78ebf44747aa04ab67866a74b913626d7ad55384dc742e6824d8b9354bef58fc04465016691953c5cb445aa3e9b8e941102d1354b91a226d025cc55eb0b)
(br 69
(br 133
(k 6 10 0xad53c8a9ab132aa314ad3462a788d58c8d580b3450cd5488b0a832d286f15692d8095531672f51361a31313a5c9aa749e34f222aa9d29b3a874d3c9ca2274a6d9f1d)
(br 128
(k 7 14 0xa50d6b914a62b8415242aacd5529ea2adc25c89d2e4d54659a15af51431654e56b34b978d3c7089d14146ae4f17aa1c475565c892c74e97884195c8ca9dab3b19a4e915335721fa85232cd2c866cdc234aed53e85c9e31d355d29b)
(k 7 11 0xad3cc4e9e25c9ac8e8f135672a727a1f420c915fbd44187d48b443eab4294cd4195ac58abe46a8ab8e868ad48e972ad22ac579c44568a522a8cb34f54195511a7d3a53611978b348eafc4e94ac5344d623b192325fbd48eba4d1678cd1e28cbd44e8ab356aa234ab9cc4c3a5e28ac754efd)))
(k 7 11 0x4446a9c63d4b701222808b6fd19a7ea2a1c678c55ea4469e991fa3d4ad3162a26c669ace3808f533616384cd1c6f54c8f3404305e61eafd9495d0b22280b547a9fa79b8cfb4109d3c4e37a8409e271bd62a3862220c9b85ad43f62620220dfa9122a4456a9b0ad80a963a0f3809377e95c789ad9a3c43f4863599f1511d78c4dead1)))
(k 7 11 0x25a7aa1a4c5fb6f21a8892d445e222297d8e2a2622ae8319263557ea4422a7ea1ac51e2d1669729f1a288a16334f57ece48aa22f31ea889551772d54faacb61a43485d04d121ae116aa09a221aad45bd62a354a50d18ca1a1ab1943516cd2526aa2a86bd5fa97)))))))
(br 133
(br 120
(br 122
(k 7 11 0x2c4ad1438e93f27f1d6a86ac653113f3a99f1da7887a084eafca1ab6528b0a58d8818e90e0839fc759eb511f9c856a832f8a91b9894d11f56d065a334834e4bb17654ab6529912f8a91b9884fd32a6a34a6a965a294cd949292365367e9c9d451b3e3ad1)
(br 142
(br 94
(k 4 5 0x12e9b10d4dad42457225d5adf14652936d1)
(br 103
(k 5 7 0x4fd4319a52d3c3a99a21474a6d4b3311651906d1099a2d7e448a5509a2b5)
(br 148
(k 6 9 0xdf4cdab1909d09b36a448b6a94ae902ca329799826ca599ba452d0d1645497295bead08b569371be9fa0d4ad1)
(k 7 11 0x8a96a42ac4112af3ad6a81089334eb3790146502d50979c8489d28b20c459be20ccd689ec37e025563226dd2979f856b7cb511235542112d57489b1cc2c9365356ccdd64de2a50c404e9346868ccfc22aad5a88b2bda33714a116bf759374d89ba6d461374f1373739822d7252d3c56bac4c54f3797e9b29cce9a75))))
(br 102
(k 6 11 0x1012528cab47ca3280845c84bd5c83ac852956d14998bd0cb418097250d410eb25daa50d4a58df333075aaa655a15a41a95a32d2722d4997c97b0d)
(br 106
(k 6 9 0x28d6a27516275be244a6c054b3113f096dc5559fab5162244e65aa122aad6fc4c749124b542285220a743136308a6a2ca73322a1ce32b52868cb7d5aeb)
(k 7 10 0x2b4b90a556a6425c41a955adf344449d25c86fa2683688d10eba6ba446cc56a2e41769998b457a37caf266116532ce862868b2f66eeb097aba5a4b67e23ce99985d92e45ca4bd97c4d5b152224293126e99bacea28a4cdd64ce268b37cac93989a655a3ad310915c9453ac9756b7d7a12e45977132bc5366698bad6b0d)))))
(br 95
(br 117
(k 6 10 0x2a63a56a2c4f8bd4e9ac5a9253a501434b55ea6c8aa5a4b61a2763a2424de2a96a2d5a1524ec75010b145ab6665315a9fc4c488995689d122bd4d92f4f86297a794b48aa5a994252eb3)
(k 7 11 0x166913d47aa1c3d55a8e8813550689a360cf8ea448729e29a8aab50eb90d548a0233e3a9b44e668b12d7a894a0e121ea8484cbd5097196e7e14d8ea6d1399a5c4a5222b50e10eb9048b566213b295363a9b9991d4250655499d3c356aa17355464bd8ecfe26df))
(br 90
(br 155
(k 7 11 0x1151395188ace67e4e6669b27229a9b399467191156abc928b13e61a136b18c887455a2237550a38da7f3998b3413643a0cad9f8d12b55e1da52a849ccc413e959ce9ad19689f2b636f50813993645489578579373f27e89136569a31523688a2b4d3a851a669b5e852a2c20da2a31a27367c7451839c3542435363145c4ea5ea6e3a14ca09cd5aeb)
(br 165
(k 6 8 0x9b13345976530eb3b83ae1ac529936a313134536314d126d3e10d4c9a2535d87cb3488baca0bd55a73073a2a1a26c56b35aa83)
(br 150
(k 7 10 0x439cc56a2c28c50a7d02314d12b51a344ad4590e5b07d399d623a7d518ad4589d38c56b54759d4994d93f2669fab50e6f266102f5628519f48725673508446aa73568bd1ea98a7450b550d4d89f9d5c6971436f8bb1455dcac849eb431764bc4eae284d11423355ad538e7e83)
(k 7 11 0xda449d628c975ec7525092a3e4ce5651398832b50e20d7b450c534546314a123a8934466a3a75ab4e71b2127a856c54f54c97ae311b284e632c39ab43550ea12d82259a37d364fdd6750a16a8d556a1ccf378df1c629a8b37dab3f4192b1ab2f28a4761a28a98a3aaa9d4bd6accc20daa71cfd2f19))))
(br 140
(br 75
(k 7 11 0x2262c5d71513367c747495a534fa534cf8ea943e91653612f50244eb1d0ada6a94e619f33868b32b456a2c7d37e52cd27e1ce66266754793386bb486a9a26c7328c8095a870a18e95b299993f13f8e9ea669d49fa1dda1d6a10e641ab5bed525a99931769be1d259a0497a3e12bd)
(br 65
(k 6 11 0x20452a3d29136d512d5e94a3b5aa4b59a4b5ea8487aa045eb8c76b567ea32962525f44e7ebb29e4c69613650b567edf)
(br 80
(k 6 8 0x13f7595f1d1293acbb8ea944fd46294a327f135dbd43d6e24385d9cca3a6bb43b5727a9337587ac041be7f1d518a59f49fa5aed5787328dbed5)
(k 7 12 0x11535484bd495a5ea5d8c6aa8c5195ee309bb56ca1d62e4e39fc74988a39f8a98abb422d5a224eb4c552d5b890937cd115ee328e9a750889a2b95494632cb9489413d499b56023ac7a9d67344d5a870bb28e9a3ad338eb3c5d9be23a7344d5a1cd0937d5e4d946bd))))
(br 80
(br 150
(k 7 11 0xdf0bb37e1a0fb257ca3aad04d9c7094a44bb3e3aa51d68ea1a504991d68eca612c5131434de10ef9929310759c95b0d6fb54948de272d52ee4a3e5414a45dd3480cbe1225e972ed3214aaf1068ea8c46932bb68bd44b9316f8f5488753d53e172df9589892ed58e87a9cd76ed)
(k 6 10 0x1291013e55f2509b5189d398754a55f1d05155ed5809da2be1a1a2a37a8f50e67533e3b1b21a3d65219e528c14cc064a354754a451b3e3aeb))
(k 7 11 0xbd88a6ce3052a6d9a26d7b01080cccdf4d9c70d1be202ebb0913109ab9ce56425c6c514a6293253448ca6124c49176846b1494a9494a6682f51d67aa2644cf5b09133791345844cf54c9134757a8f226185eb2927ee3a094108f89d84ac9d6f92270d23b0199866a430d0ea5291d62c05bead))))))
(br 137
(br 120
(br 93
(k 7 10 0x9125d7a2b49770cbc4b9d7112624b9d71d22a528a56fbf42d512335a25090d1071d5691d08b70c9515334e219a892848ea2a384a592ab642f90979f88a92ead948a0a7b5712f4f12e34557431c33f1125293f4bcee3af5)
(br 142
(k 7 12 0xde689ec94a9c3e69e9987117e9d17ef59fa2c5a9160eaf56887094a6695b2119a710ad6694a2b56a9d99a5c06babb452e55abc418bd4b89fa0c9fafd4e8f8bf1a2569369799b7cab92ead82f4ab8dd5c5ecfd4e17a972fe66eb)
(k 7 11 0x4fc4bd4f1b37c7c97f33222949f34f384889f217adf97c345a8f5459296fa0c22c6ab7ceb17a97978eb94875c3622132869a2cd13a50b55f339035536df3ac3790d5fa2c7a9be2744b5c30d99a5e5e1171b1666ab7e524fd1b25a92bae2215e484aac95173f2422fe4aeb24a556529c9559789fa2d571b1d645886a2cde4bccdf2ad)))
(br 140
(k 7 10 0x11d25b292127aae497a9e45b54889394b45dc265eeb07e9eb6ba485399c2f62abba99491da454bb7ed0545af88b11a3d5563b542bba7c6c3b4975da829791b354719ab2f1c66ac75fb3325e3a4a0aab1b4bdda273112cc106a7285aadf7e897b84759165dd046aa36ed1c66ac75eb3f)
(br 150
(br 75
(k 7 12 0x6890c6895a8b1fa0de992d61a1e7410d194c75eabb15a6896a344195d2509a2ed7e8959a26b33ce31c6bb848a0d14e37acfc79a228e902306ad902f5949392b61a2b456d14345ea6295b2915b0d45b7c84a3a2d6223d65eeb28297a3a5052f4a6124bc1d55a5eca61b33)
(k 7 11 0xf554966bf09d354bf2ae7e2fe668b079a94c15095b4fc8ac6d56af2724e6222825ac75ea4ad1584bac3ccad4390d4d9064acad28294bcc835089d15b5b4cd7edf1325694a2950623a949ec6291d3b5ea8f23a94a0d421c2a0a3a4511646c843861a849d6711d63aca5abbd556bb))
(br 160
(k 7 12 0x24a8e8ad90cfc7e86295aa5909152bdea1d2a59faec13f8aa9d163143b5f27e91452c85771b1ea48442c955a8e9093d576eb1562ae36455331771b11b2adda3462a451d6998ad8da1c5691b38d8b217c866cacf3242bb8489722ceb1215d9d6ab0469063ecfd76e37aad43f552598a917315242ad47415b5f8ac6d334592e15af915a8ebd5d64a521252ad474769ea62c245093348bf5bebf)
(k 7 11 0x7e9eaa92cc5492f8a84750a474f95491d8aa9e7e214a92528ec56668b1094e9c64366697115434f51f22f62a869eb579490d8891b22aa74cc7acfe3a252f597bac949214a4fdad88e9ec7ecc41728b94c548ebad4e43666df)))))
(br 141
(br 95
(br 57
(k 7 10 0x18ae10e14f8ebaac34fd252245f2f512f4ac7cd55221c6b7be4274c571c4462b853f0917a628cf428d188862b84f57c8759c3330d5386668b37d0997c0437ea6b19639b87eaa47a8cf1fa86ccd22f1266dfa78b30ad4890d4253acf0f67e8f186a1333ab891274aa9a480aac37cb59ba8285426df1d)
(k 6 8 0x38529212869c21e28b4882f60255e1a6b75c741ec87b790967acc3e4709672fb19010b342c26763e50ee3))
(br 120
(br 128
(k 7 11 0x2648a8cd3f68229c8f344a1a6a94274e6518a76694a75af4224a7668a752b54225a233cb233d0a1a2e329c3454f4891a53d0acf2d85ecccdf22c4494a2959ed19b8a91c69d28cb32763a8eb5ecbc678a338cb35e9a4de33ca30ad59cfd571d)
(k 7 12 0x59a3aad4442854a224a12ee621f2891f2d12527c966ad668e34a5ea27ea0957250d2224d155cc43d4de458e333da3378ebf413e9922ee21be53946bd334f53865e384488a7ce50a2b56acd7c8a737c75ad6222d49796c4ceae1c759a79bcb78b567a6737143a7aae3b0d))
(br 90
(k 7 13 0xf52826089f2ad371f5c2c50cd4751628c334f5a6a7cfad10cda08cd475a28919a68ab42b5d618ae179c445d8bb177314491d2ed421824291a449322ed573d4758a142ed1772f19e5354a4494d504fa50542f38c92b0c6284e6bb18a505424ed3d53a56f3a5c24758759ccc529d3e3e475c455a1f2f50997cb35760e6b5cce3b0d)
(br 85
(br 121
(k 7 11 0x852f52944453e5a9bb847e8c5889a4529fa345ea84876ae50988a342b4d196be41aede3446f9a33718a296034f96c746890a2e4345095cb051510950a15da568579155ca349107398a2457a3cb35e839c2484a02b92122648580b858b41)
(br 89
(k 5 8 0x29c35b7c889ea282851bea0a263a4dc47d0b4180867a155a233091536fc7c424f976b3d2273)
(br 81
(k 4 7 0x4e50133c424e13d5421dd8abb1012ecef43)
(k 7 10 0x16535467c7475be419e8f1f2ad45cb42b62a3b424572bd1768eb16122bc792448b14a7c9d68580d04314a15d99e44456941628a0be51d50aee56262cf6584251a6ac4468a6ef911a3b4df9bc74475fa2848eb161235468af44cb148493268a960341358cf0a146912314a13b90125af90ef098fcac46886a35da4244068299628848a580d0542224849ea8d689ac4491d404d63e448c25018f89167b2ea673))))
(br 80
(k 7 12 0x1c3251ea7d0e1629ea991767a9bc294e1628bb7ab7c3865e494d53d45db7df30d0f52d87cabcf5548f5a58af0e6358eea5252f55dbf40e651a64df629ea0f5a6a8cdf6a8a319e1bd46852a4738e8405f28ec9497a6475a3b333b4df869413e4ed3d476abc1f5c6999a238e7679c75fb370e17a8b93d5aa0bb908da5350aed84856b847ab54aa8bb9dbb61a276ed2ec428bb529db091aaf50b69babdfb19)
(k 6 12 0xcb0fd548cf528a53acf5569cc1aacd3d54ea314a7ab8c868ad2a4a5144cf14b3b26284d04e634546ed076c35727594629cd171c445062a768a57e9eaf3))))))
(br 143
(br 111
(k 7 10 0x1a256cdc1a32d7aa3aab1c2f109bad519799e3110a9abe2266896ca42865af97a8a1464569772d1f2f17088ccccf18ec346a8f53865a3044e95ed50d59fd043e69a234a5a0a3b2d5591d11af523a70b3499b5632294d528626e9b9993f50d569dc75e3010735da564a468c742567352895ae442a2a895ed055652e3309)
(br 87
(k 7 11 0x4cc79bb4a6c244de3a7a9aa4953313b47666ed868f50e68ebb612a121a23b019687a9a2f9444809eb410a568c762a182753d43992ba58a15da94ab9195067e4acbba5c5612ab11d689373cd1238c73568f38889da7c7cab51d868889cc68a2a668509a273a5a7d1d84ad427f4380a228a8e1125a9c75f2f1)
(br 93
(k 7 10 0x609ea294e19fc5488a1ab51829fc647094a4059a7a8cd404f59fbc43c55a3342adf2f50732deaba0a66e11e255a663c448aada31d808f53861b2d09fd0d5620ce3083409c6b5052c767eab9d82956a504e95095355dbce709)
(k 7 9 0xd1559e31d0e32067e55bd48ec44768f14a4f96692d7a9338ec343d65a28268c75e2474a11e7411f2a08d18ecb5199f8f91a2285371d99c041cd561851533543968b546443aae7e99855a5288d569709))))
(br 149
(br 132
(k 7 11 0x49439cbc76a7b11094b7d061d72999894ccce6315c6bf0732e50a38d8a0c5b1aecdf10a5298b3f5588109fa252e5daac9ea3ae35ad046fa7e0e6af2c6df09739bacd61ea40a0ca2bcceb678515428123c234a562942ab5d925344a1504a9c76664543e5422854abb23a88a5dc72d1d69f899a7eeda08df4cc71cfe3a0a15d9ce5f19)
(br 136
(k 6 11 0x14b1ab1d15670aec3850626ce12e4e618ae1156b979b7c26e71c7471bf5153552e2748aaf4d55596aaf1aa8c97e3556aeb)
(br 138
(k 7 9 0x4fcb1d36332f1be2a69712ed12a6df96c742be3a2666fc757e1c72f0df7a8df4fe63298cbf43acf2608399f55e384eb5f96338d3326620c3e9cec6df3ac38912688890c67d5aabe6e1c6f52b42b5bf011537a8ab8eb465af9)
(k 7 9 0x13f15e6f9d625c3cd2ea199cdc5d8e34b871cfe8238c71abcbb688bb2fc3197a515e6979983cd2f332edbf2d12d5e99a25a9fa946fb85ea6a86f9c73f19a5e94a6acce3a52c53e3b3325a60aec344d54d8d57a87320d9adf0973e93f27e97688f36fabdfb19))))
(k 0 0 0x0))))))))
(br 83
(br 141
(br 171
(br 105
(br 124
(k 7 9 0x4c5352525266b691fb411664d56a3d488a027d62a146a9da2d43eb163a474325e65f54d4cc05eaa923a266263f486bb4389324350af548886bd446902955783f93133bf54abb0a7c746a9254c54a3ec4c94abdfa274952161af1)
(br 157
(k 6 9 0x10d4047ea0331135b4880c74fda09093f50d406966127e498a627c9e9eb1d40566850569671d10af580aa4808b93d662434fd262f5448fd5287ea025318d66bb)
(k 7 11 0x44c59bd41ea86d351232566af23a94913525fa1a28584a948e952435e2eb2528e8ed23a611357a9da8ea16121334c5ea6ac76024c49aa2431acc64976a57e867cbc7a95f3586a849494a4a42154b1d898bb2524cacc475fa80cfc84d355e474a93c5d725)))
(br 120
(k 7 12 0x27b2925255c744f59a19ca37a849b34632f428c96759bc5e926bf8ec045e9762963a2edea668225571d8995efd17a648b9a68cd2bc5999a48bae6a534cf17aeb2fcab8ec34759c711068bf4aaab50d0bb55a963a2fc8ea4ac915a52aee2647449afd5e2d456b4456afdd60bb3ae1a19cbb899bd9af9)
(br 100
(k 7 10 0x3e4f51f245aac7e8a52ce127a8f3458f32cd5f4b1fa488f32cc59bf47c917137a87b2cc7abe55ea91f2808af868af295fa4347ca3b01166fd7aaec84a024250d08d31be6bea587cc4c2996689aecdecd)
(br 95
(k 7 12 0x22a8b21a54a2aeb109434cf9d87b579d63f68221ab92bceb122f9a194c5da3a22a8b22a2b437a65f2bb1d615af93d5524762a252889f2995d9eeab130b942a2a4555e931313e44091a4fc55162047a8a28d0fe7aa65762ed092e45dbd4f6e3)
(k 6 10 0xb923a569e6425155ca2ceb1f2295fa3f4f948626bb1668a8454ab75ab4bb11556b35f210a79c5427c5999d0acd848222b9335770d1669581f4fe2947d45a151579c2696b5)))))
(br 187
(br 105
(br 124
(k 6 9 0x4e4a9cc4a08f59ccac294f58acbc14162d56262ab137a8a6bd51d809413b6633f23a2624caec858485dcc5fa08742ce61a0a94e4856291d5dbd6034f)
(k 7 11 0x18c6b159556272f29e1eac935c8c5c95e5562621b394f5d7111d6578af7e8c92edea84cd453545af898a6b0943501a9931a5864bf67e4247ac0498a730d0a57999f1da7df48ea6a4d44ad0a5dbb51d84897c644ae134129f1d4d45dcc5fa4e43b6bf3519f2f8694114f91b541b4cfa7c7602a1))
(br 100
(br 87
(k 6 9 0x19b0940480be44d5fa809fe21df25b1253d94a79886cd4a2c452621a7acd49a9f32559d7c84a2280a1a434c6295e6445674b0ad3d51919a78c953d7e85ecf61a4fd3d08766d060323)
(br 111
(k 5 7 0x11d2967c9654f64680b342f4b6274bd295570919a5ea1b13)
(k 7 13 0x334434ad3346e52c464f54953179d3c9e42513286ff1fa7a95a8733c569fe849faab9fd944266a48c6295aab8e9394d5317a94352c43c8e1b6f2120fa66d34cf2d8f3918ff48cf3a585694a610fd3d5fef155cf43d88b1ec5e94d7a87fa659b5f238bd1357a8e366a64de244a555aec202a58e8b0a7ac514abb16679d2e12132e329af32463566a7ca1dea1f25598ca5bcdfe7f)))
(br 120
(br 93
(k 6 8 0x444ff0634687b5287b5e87f18c7f9ed324711a3d47cb35323fc4cb357a6f0912963a3e51d3183891e2355a52c7452be626ab)
(k 7 10 0x11d52856bfc2b63af95ab4421af9759fe274a51161bd46b58eb3c91a2657c80cfd2621d66474d52e46a90a47ac4a69aa529f2ad458b1474ad12256bfd01518a6c745290d7cab42969a9194d8ec055ecd23a4355a22aff4760240453c4b3f95f1d7191d1235791d48d2f51c059abd))
(br 90
(k 7 12 0x14d3ce222868b15acd8abfc798e928d762ed9a142c511222ca152966bb13e5db350b0913e2bde62957621c7f9a47d568c534442aec4990ead66be437d3e1fed53b5115688b2bcab79c642ce1a27c3b54a5e8b342946bb8484455a6315aa37f91524a5067b092569ec45e74b09ebce22214558c6df15643a7c31ab61b23)
(br 85
(k 7 10 0x8592c05d6bd0fd4054a7a90d405d6c5262a794228602b917a4886aae517190d55c8404ff255e8ad4047594a7e942215f27f11d849fa8b6283b542214fd2b5f2911dab91f2458fd3e4c627f2189a957741)
(k 7 14 0x116f31c70106345c342b51d86a0223b01455f2c52022e4af71af47e853d7aa3282af80b343cc56823ce52f48de63566286a2ce35c884a8c3da46af38d7a27c679729115e246a35ec059b19079842d3602d55c86abfc5794a10a9f5889f6acd4849faed4059a3144393e8eb346289966c342e4eb474f5628d566c0646a1))))))
(br 203
(br 167
(br 145
(k 7 11 0xb91be3c4df5c99a3d4b93343c5ea22d72669e55a1163f9e2f508733d16cd6488537c8eb146fb24769626aae443932cd48c340853590ed33c41fcc278b254a12256afc8e8f394b143f9165488b78b25ea244ad3259afd1ea474d55c87898aa53d48e8856aae4324c529b35162e42357acd518f518aa518a5293b38d7a184856aae4ff01)
(br 105
(k 7 11 0x167294742358a29a8d7a8850991bd66bb768bb2163b091ea6a86f33e3b011769f8c9448284d678b24bb528c910237c75661848523af167bf45d864cc54d33e5e10ab333e3b0d282548f3264ab1bd7610e4cbf4d5788771fc404fa489bc80a1d0af9)
(k 7 11 0xb119a4057a3b59e8d23a33d5ab50996699e2b5015ebc48987eaa4cd212df499c659b245a9e2224b33e484a027c8f57fcfd7652c71966c91fe89bc4fe6f10a294f95d93f3e5e2252a53e4404d56fcc5e6192df49891192325aa7f59aac37cf18e894cc54d1fe7b2987ab2456a147aa127cb7d2610d78be626554435123dd3426577311e20de995dbe5c6bf)))
(br 159
(br 90
(k 6 10 0x11d29223a85508429f4cd14956a1d8aaa843c4662f9192558ad324509d228cfabb37bfc2f5d25051d11a5297a55aed0b09)
(br 145
(k 5 8 0xc98c822e333b66843b25ea8ebf42c3251523d51d4299b559d85e9f32529217a85aac75d701)
(br 68
(k 6 10 0x44cb315a80976509012ed57191354451d5c976f11014993171afc2edf280b4c3d4cd21c69966af8087ab4cb37e9311e2fd16650bd62610dfec9)
(k 7 13 0xc52ec8995571afc7fa023a55af11223d57656a02d312524b019da623f6267f9ea24abd3f4cd84b2449a2659859c06322ed1d0df499c7015f8632c23e4cd3f4f5496be4c53da9c4cafb8c66a3a7eacd9214b64bf48ec04404c914abb92901b094198be5a65d))))
(br 151
(k 6 10 0xce6f093668f54c47abe4dec905dc24f937a96b519e7cafc3b51d849fa7ca1ad316ba48b2bf45f8cd5a993351fa86d2464d16be21a3c5f369a9c4c6697a225e25a9923c4c93797eff)
(br 175
(br 145
(k 6 10 0x86a33355249a8569933543bd49aa92eb0fd8c8df8685e9da889630d5687eb35934503361aad116c92788095266d554933cec37e1a555fa3f4df7990d64a0331)
(br 134
(k 5 7 0x28a91324a6ccd110b17897e2fd1956859abd93351d67c8eb3e55a3e60213caf335933b)
(br 90
(k 5 9 0x19cbb3266a5354179c248ca562ecc998bfc98a569dc442b682336924cd3b92a62214ab1be56f9)
(br 68
(k 7 10 0x5349dd2480a67451fe4657a3d592768ed45622245013cc66b25aa34cbf325f33107b17a5f9a46688f285768d15ad58c8912ede219af9444a4bf593351093fe9a2fc495fac9335f24962a1015cb545dbf4ed176bd2025d992cd9885e9da7e8c966cc56741)
(k 7 12 0x129226a5cd4b1ad23268b310cd849fa808d39287eaa63242575989d62fc495fa66b24d37ccec5095633d925054b69cac5d94a8a9660ed5c92b4059a8d1beab8c85dc4c9338d7e2832b276296824ed41515f3250f9808f9235773169931282a4bf45299e505f3251317ad342ce32a4a4a354cd1f2df98d15925d)))))
(k 4 6 0x913c4b5324ab13b54e262bd26bf)))))
(br 127
(br 102
(k 6 9 0xd52ec67ac4534ce5daf46a96229576a114d15b151a256be6822b4a335632b508b126afac6671357caec8e0c623d266727e7caec47501679d62b5f2a337bc41ec8b1f25b898f9298cf15af94fcc6c9)
(br 124
(k 5 7 0x6295ab5155458915d926bf0fd476262eca62ed3931b2431a92177154755a2b4fd475a2f1)
(br 80
(k 6 9 0x2260228ceb0b74d8cb549a8a39f81ed763fbcca3a6bd43d91252bf4958a5a789f94abbaa89328caa98de31d)
(k 7 11 0x155115aa9298cd15353f4556262988ad54c649cf41ede64acc619d2624ca74d1465d8a5558749a3415a85dc4c935f879aa4314f59f94abb6485a99c7f0952362a3e94abb28de37d1155c976226bb5588e9eab908eba54abb788bb0ad8ebc452bd48ea267995b152267d3a56a4543c5d22ec67bc515aa94c932bf135f8ad27ea6b548cbf4a69139fbd5928b))))
(br 117
(k 6 10 0x3e54311d1e28899ead7c91d84892b14bd4446299af918a2a4cd5ec76033f15a948a1848599a6314bf3352222c7b56cd61a2cc525ea86a445f91569cac3d946ad7c9492874d444315a659be6035f)
(br 137
(br 124
(k 7 10 0x2b4872448e9fa56aa448aec6297615acd21d6a1aa912ec3e90ead5fd04978a9336be15a66b3c5489aab4f566d7cce19b5f5db2415a7d22a6aa1a915f91d10f2525f0d6499a2b4a533576f11554ca522ec9298a68d0549af8a110ec51223e90e7ad567e4a43fcbe9ed3)
(k 7 10 0x870fd9ad7d2f129a783359335af8bb3265eb30b53c4d31e35397815b457aca535046bf57621d5a79d06bf1517e424fd335922c2a490d50cbd4f69b3c88a823b52237cb35d9251199ab35925954144497a6a88a449aa22ad0cf698bd78c74495e24451d5495566b25fa27299232699393359335475eb3f))
(br 67
(k 7 11 0x48c912b62213f2350c34889116ac04649e232646325fa15ab53c448e1ac97c83e50a56862a34f951c8e02cd13e569e60a12cdab2927f35648b326a569932386864c8e0221a80b149aafc869394fe02d313986b25f2f51a63e52280941798929e4799fc5993c494f2294f93f984cd27e4d53d4954a7cb7d9309)
(br 167
(br 102
(k 5 7 0x4fc808b5326134d1fa253190def151b3c404cf649e2f90c945a1a1aa9f33c6b1be0323)
(br 92
(k 6 9 0x768699771d25e94a82ed509c70908531421646215e2a58e879840d350b1d7a837cfc284ab45a95ab0119e2cccf888a334cb333e5e4ce470d)
(k 7 11 0xcf1fa5690af910a789be5d8f12ec314d6d37ea94146cf2ce961667cb4d0a6f87b2cd762cccf10a76a1af94894d0855dad43d9be3fb243faac205764294d3fb4d4b0917664a7e2ecc959880b14488f645b2646314c934cbb5287b1dc6f7c93f07f6498a69a94435924058b230c5918bb648771767f69be496f5)))
(k 6 10 0x14a38e2a678bf325f3091f2f50b58a99e3c4c97ca46cd05da945dbe45f8855ac5612371ea66a463d48b38c5ab362a2034d4552352866d55f219b3d4359e29419e8d294bd80a1ab91427cc246f2f)))))))))
(br 137
(br 105
(br 71
(k 7 12 0x4e43e94a1fa9cd05ea2ae9fcf4f52526acad064250d3f47ea1ad544522294525eb414455ac509cbd50d475aa11b0d1aaf556ae4769f2349723f5020fafd1faf5468fd24a7ebd532bb1aa1532519f390a99f9f2d57a89cb561a25f0d25ef511d7a8438fb3d7cb55e2445258493b15f7cccc8ed5c4ba72475e33f1223e9aa5293267cbdfac9)
(br 151
(k 5 6 0xe914aad0fa86bf47ea72d51d22c4a2b25fa56b3c326d64e6ce2046aa96af29)
(k 7 11 0x869fab153c326664e69e5313b0f96a8cf7eccc6a9ea568cf7ece6ce3c42b68b113a4fd133aaa564cd213f592d5af99c908d5a08ac97e33bf49db55f24e4869ab211da869fa6acc44c97664c9478862bf5ab2b889093e5113a4ad1664ad3975939869f2d5948ab21aad3a499a4253de22ce7286b549c8629ea98b5676564d555bf63b57)))
(br 117
(k 7 10 0x3e47caaf251ea868bd94a3adf21b110ab929be6a91113f55ab4d57c85eb7e1341125252df355eb190bb6f9aa9c84e57b0d8e939889214748ece42ecbf56c9492a1b11355f2f1092c542b6bf454fc9fce4f618ad51aa4e862a1e7ead12156c368628b5f0ad439333f242a2c35bf23)
(br 111
(br 132
(k 7 11 0x12917ab926227476ae67e8ad542f68a234cd12f4d51a5fbb4bd5cc64629220cac579bec4d5255e9fa6692f0bd88c95354e93513ac53693d0da9d2f45eb3497c36623350d2524890d70b152e09d9eb14fd2524ec954ac9)
(br 159
(br 122
(k 6 11 0x1211da8e8875c86ab14a15fd04a0856ae442942d558642384812e450b5673230bb4788e867a0a5e9c87bb0a34bf5c8832e4bf6ac6470a4607d5fb863af1)
(k 7 9 0x8caf4629aa66a448a93d6299b390bd356322d5390b635517238aab4356221173d0b53e93a56c95e2c917a464c5648bd15a5ebec88a3ac9478c52f4fb08722e22bf222c94e841c6448a72fb28495a3abf14210e48c458a0b1aa9b632c96a888a3abf15a92b2491a3a4391d52af5e2fd))
(br 138
(k 7 10 0x1f462976a52e43c54b250d52e5f61774178d9c8c9417db340b7233ec8ebc6864a45e976f110a2495a66ae6827915f5d87dcd4789f729b392317a5295b293ce4a4642b6bf233ed9aaf0f37d9553ce4623519176f12fe5e8b)
(br 126
(k 5 8 0x5044ecc44b94ac91114768a2cdab1914597a66fb1325ea222f63af10a78f3afe1c2ddbe8b23)
(k 7 12 0x1aa94bd46a92f7a84bd5ac986a2c948ad21ac991abc5a92362888a3af18686ac6459bc5237a866a1b2f19a92a1b677dce4504d5af8f5056d05eab91eaf1434f2324a54c48e90d5693d515921626aab4314ad3561ac93cebf23458bb56ca18c99e8ad3269f2357c845297e4752e129afb248ebc61a21a9114aad1e286b25f733)))))
(br 93
(br 120
(k 6 9 0x4a52112916b1da1ce4294cd7c9fa294335f3451327488d56c54f21414e532f94a55f57092a64ad7c96145ccc2665e74a22334334a590ab5f2475eb3f)
(k 7 11 0xed4bc70a2a90ab43e53f90c44ab8a14c5114cbf45f82ae2a31455ab642f924a79bd455bf6ae484f59fd047c8952f61210d97c25323141f58a1f57b09889e623a3e64b570ffa09f3337eb24849fa3a4f51924694a5ebf6662427aab4769fee94467f19))
(br 153
(br 75
(k 7 12 0x1391ea86b24193357c8f98aa1a385413c63a1925e95ccf3fe7247515192f91fe628c947bd47d84eb85930d1ea1eb1d0f30d6493af197ab462878ac4c5162bf318c51febf4c8bf678ad5e84797e5e99f1909d5ebc63a11e3193223d9ef52828c9e2a523a3fe82c564bf4315224849d56a3ae9)
(k 7 10 0x23cd51aab906abe55a8ead45cbc4435aa334c59c91516270b34529f270a5ec556bec3f478b55151c225e94ac62b55568e122a4bde2d53f63abf0fa528a56687a91d78cfc3c5f6a52be7dbe55a3d494a3af11f618c87afbe5aa19a78cfca52bef97eb246a86ad7e3210ef91fa295aa494494f6d57cd7d922b4d53f42874156a3b155f846a827c8bd334f6ad24a7eb25f6af))
(br 159
(br 69
(br 100
(k 6 10 0xcd4442adf67f91d065164f63887d9ec95e2ad0c52b47d335f224697cf4f54951d78b543559a788671ab2f1623354a8f9d87b43852a3d56fd)
(k 7 13 0xf56aac4bf11a529aa55b14314cd7e8cd3c5aa9107eac4e1668b92ad8a4ec872adab39046962528ed3dbf64618b113a4515357d9e343908ab314cd1c292bc4234a52c647151aa4694a48d621f26ab34a23550e2e556495c321aa86aae47087d9c562cd1566ab1672ad1ea7f8c52fcab7e8ab385e31d))
(br 87
(k 7 10 0x13b2648882d9f5aa2ccac5fa763c4fd5ec743f48eb557e910bf4987d31897173233ecbf1f29299af13d83dafcbd2dab42b6222222b6468ebc64a0f6f91ea1f44c9ec8792bc5aa48d1d2863392548cf69e90c9a8f18e8d522278ab4f51e325b29353e5259e96dfac9)
(k 7 11 0x23c8e9ea7b1ea8e83dab62b2f3a40ff33ce5322757afd17a628f63fc318f525f1d7097af1569d218a5f99263192cf192274f6bd7e90c4445eba4ad192fd1faf5348e12227ea5e9933c4acad4cb14bd25e4251d888f17eb24fa3c5431e27199c62a3d225b)))
(k 5 9 0xf31254e52b7c8bd94a3af12be3f50d3d52ec90fdb4925354fd7c9290ad355f32b4762abf)))))))
(br 145
(br 134
(br 111
(k 7 13 0x19b5f2ac19a5cd5529908c5335fa3f41c2c93d89f324d7334e864bc4709732107b1aed22b4913249fbacccf34f1224f8f533490b855a3f521116e164a1ca287ca1c4b8866b18e6617a64b35fa3d448b34e18ad8c116d55c9221e55a27b15515061e63eeb17219a9919a872f55a23499af63a4cc6ac8421c7b205fa1f4ad31d1592af)
(br 117
(k 5 8 0xad444d501e666bd74899d9e4a7b0b52aad5aea4a101929e55b432024962a9083cab68aa3)
(br 105
(k 6 9 0x11127657a428ab54648c957bf4192d52b5ea5c83c5218e9934d33d372f1722c55a1aab9809334863aa3)
(k 7 12 0xe10fd7a9c23f59a7b192325ea708e12f49966cbc1626ab3522354e11e2b9162cd568b917acd80a8c7e9aa10a788fd66d3cf613e5e192708d53f59a2b4c917a9d4d9ed2e2e4c51aa21e8a2c48d27479a78b9334e1b1ab418a5e9e69e2d44eaf5371d0d55c87892566a757b0151ccc7885ec0499b2480a2a78ab64a5141ed9321888a3101a7a3a7b07b5699321455aa2f480b34112cd19a7b99b25faaf))))
(br 136
(k 7 12 0x1e6e116a708813c572a3192628671e26aa2ca34d8a35c82357b0170cfc35592628bd315c245422e2af35cb7c202f94ec9b8e879c5572d31aa3b4d590856c94d57887995b45172688bd356031d8a895192d522a6ac74b08c99e85ebecb38c8bd2b5a3457eabc2b41beab8eb456a2f42e4ab5ec5602eb)
(br 128
(br 138
(k 7 11 0x1727925c7a9c28b1594589722d36354f312f11af35ca2ca3b1ccc26cf53840fabd6ab352e354c515f2adaab9458d52e5473f0f35c879b14235e6b97ab4c3cece26446ab67e286bd788f311aad5c8569025297b1d6aabc5e8b9518792e419d7af15682b556c52e5d2eb)
(br 142
(k 7 11 0x12f0a1aad215689d2ac51952b974864942cd2adaa17a852ac6697ae317a2f59a2f6bad57e855b24bd17ae91925eab45597ad578cfc719e22f5fa2f5d22e4c92f5aa15efd11657b54a625c9b1d2eb2bcf62e4bd5184ba6d63384669677892ebd978d52f4ae88b34d0a54ae5e733)
(k 7 11 0x283251d2788ab3c64b3f0d115b3f7a8559a6c533478af5d7391ea698f12e5d63d5253555f330a32bd7a6691f172a33cdea29471b3452992f57e89714669ae49f84fdfac94b9463f5a6f50f6338b945946cd09cd35ea3f6760ce51a347b66abdab19)))
(br 138
(k 7 11 0xdf27e8b2bc2c6a6ac4bd6f93f122519bf636ab342057a102bd6880e32057ad157d0e3a1f4b31322ad62bf315ea244b115ee305897b638cb559afd01f502f5799aa474ad68897bd4fd0e3579d6ad354709d657b7d7e08b10ed379bd479946e115a6abad8a3559af9)
(br 126
(k 7 13 0x334949aac92fc7a8f11ea8eb8c41b559a5f8ab19a54b55933f11d3ccf22f53b338f319a5e9e679a58669ea7b23a7a9559d99e7e970b1679aa4757a3c45eb559aa31e26a8d57a8284975888d20d7ad566b7c214d58e86ab25ea102b11aac952b4c235922cd7a29e9fbd5459485894acd0b3a2af5e219cf3718bd474f3116468c940d8daaaf)
(k 5 8 0xe1334d50cd569aa8b1c25e99a3cccd22dab331c25c8d566a8c33546515e6af0ad7097a6a99adf))))))
(br 143
(br 105
(k 7 12 0x213531e6a121a2b4d56490d4256a23a86ba4a311a52ab4808ab5362ad52020cf678abcd729b20286a520b54090146c5622494d57a8a54563a16b11848f529492c55e6af21a1772f1257aa1a76a3e133b0c51d22773962a3462c7602266d52c49dc7529868f110d5cab4d510a52e2a276852773986ad622eb)
(br 132
(k 7 10 0x2cc996485a93ac9889d2af1d220ce95aa32eb1661f25992f4cb264a18ac92d6222d51974aec8e8eb1fe8d2827faf5764be32335017da8c5e91d4bd3b8c82ad4a7cd0c4957a4c58a4754a8364859946c50c97cb35f6df)
(br 87
(k 7 12 0xf31e6bb1453fe2abd3346f9e6404cd6aa847f8f93fcce1f251a1d5a79ad42f51d434ffa1823b0d26b015ebac5a97b153e54623b0d4051159bc44fcb33cc274ff5169a7c8f96acce0252e2252cafccc536668915f99be4a5ace1ac90bd80a226f824a8aaf4f733799150f980b3546fb)
(br 159
(k 6 8 0x3c4335156f8b922a7cb3546fb23a3c441ad5d62cca37dc443c53b5d89b4ec21883628cd64a1dbe3d51d17266bed462cc66c648ebc5d701)
(k 7 12 0x3acff1be3fdd7190445675b2027fd0dd6f113b6fbec3d4ff2e433cf97fccd1517af15188a8f953666ff5d8769ea86c842a74150d3343c55be444a1c548684cd5a6fd062ab521a74a23191fe4760226735868bd88bc5d679099bec7aa3a4cdfef1518c90cd9c8c588bec4cd923e50ef16f84050da1911a591d99bc5d69d)))))
(br 149
(br 132
(br 111
(k 5 8 0xc90af2e57e7d9296498c989f29faae12564d4d29afa0c648c917aab2be96f3)
(br 121
(k 6 9 0x1fe17affa5a5c4e85a9ea971ea92d2d92af18a22a42ad4c512f2e92ec9a28c929ec5948f545572d3)
(k 7 14 0x2ecd30c5949c67d8af2ed9218aab698cd2f4fb0a53e55ec914a294eb62b4d1f2517a5a8ff24c9162935494b54555e3143fd8abf18ac92d5762f45cad5d6172b51155cb15a71104c97a949fe8324ce30ff41d2c8ea524d9ff334b83d55749a6671a5c3fd927db355e3fd331fe19df22ac6752d8d764ec9dd14abaac3e58a142c952ca5a6fd)))
(br 138
(k 7 12 0x3c63aa51c6b90f95d9bee106895af13d4cd4b86698c836f8f52e5a64b06ab352e25eafafccd6f92f494f969a6c88856abe2b4f2f17c88f69bac2aae344447be6ee1f2bf1f271bc6ae38ccd1e269be6beaf)
(br 136
(k 6 9 0x1722bdaa8ea4af12aa5a8e1929da6a8a5a7eff62c849f898b4d3634d1d5784bd2c64cfdfefd0f19297a3fd6a2f5aa355a6eb)
(br 140
(k 7 11 0x9fc74f53349fabceb0a55d9be69878d344bb54335aaa5579d7790f337dea37d9a0f6af6aa8427ed5668cd6f899c94f3578ed69bec0cd5eb567e5d8f32969fb555e355d6ff14f9993338e7e3d4cd6f83fd1252d8d7658d330ff469f73f57850a76971928912e5da95a6fd)
(k 7 11 0xd53f415671bf469b54df9fd04569aa6fa5e1d66999f574f8b8a823f4df356ba11a4094aafa6cfc37cbb2be9a67d5d122ecd32f45d9a65ea86ad1a6d537e9ef10d53ce664cdfa0cd9fbf68250c99bf46697a18cbd9995e75b55e2ff)))))
(br 151
(br 127
(br 159
(k 6 8 0x3245a8bb7899311045ab5012ede3150bb336665e9434a4bd78c74718668a51f57a934b97633481355291152c59ae10978aaf54719)
(k 7 10 0x1211c24cc543ccbf8ad04f10b5a692e5281f4de4baf4e112ef38ac644543f6328abcd2e33480a24406129716a8cc55474b1923ecc94b8534c94bc36421925aa5c338514a4bd4bbc63a102949c238d321f4914b8813552938516bf080a5cf216a5e9767cd54ce2ab874a4e145bc62b33))
(k 7 12 0x25e661aaf59086aa5cd37ec645c9293552e5a93116a9b18af52e5a71517224a9d2e6961766fc95922ec52af45d9beb98c82958a455034516262ca44098a7a88ca52f527aa6c548cc754ab969c245184bcee6626dbe15ab9698d327e698b36fae49f8b36fb862226c3cca34db843567e19a7ea1a295ab33459be1faa569cee32136d337c998c5698c56fbcc8694625ca39fa662e50d6fc0612fb))
(br 153
(br 127
(k 7 11 0xbb0f6ad3ec2b562c90e90975f89764b561b211e60a1a3682fd15e50456a035f45b557e0c65791651ab4339465054d45b5451916f37d822d5a80b545dbf5e3151fa6a8fd3a44bb557e2b4d53cc15a97a6b245a8d518d12bfa0897262fd112e90d53a67a1aa749eca3a7e1de31d)
(k 7 13 0x64967799013cd0a66c941eccf9a8e12bdf29086a9bec92b6530d101af86fa3443ab4bdb395e848869aaad669392b65210d569aacd7c85ec2445929506ceb979c541c2ad11e51b3478c945eba48a8cd3867edf13b34ca337d723259ad59a8438a59d9c2ad070af5be6a9fac9948295fac914a5068abd1be504bd8aae4528339a645d153b5cb55e719))
(k 4 7 0x10d1e606752aedfa355d719119299e721))))))))
(br 155
(br 75
(br 135
(br 121
(k 6 9 0x121464304bd295fa305ab310b5968c176b84598ed908569a2f996b341da3b67ab3668295a24e916ad222b56587d166b537c4dab6d14cd7b1d)
(br 101
(k 7 10 0x1269ea5a24dfaa5156324999c68d4456a3e5151c6fd52cc4889065992d2952615e7d07539ad6160d2ad29ab5252464d13aabcab718af10aa52d69c9d457d36671d1f28e849be45ac76ae23aad2528ec353a3e5392634d96825339534ae732cc3aa524cb8d5ecd06f9f65742d060fb969cc6fa23634993923a8ad366615556c7515315c6e1)
(k 7 14 0x96c2c98982f91c3111ab1d18a8e8af22dfa2bceb6a885badd35d1062b5261d66f5993171d0475aa6335c6d10e93992633566ed03192671d54719f4fb568fd09b56c74eb106719f6321fb1d688fd354c19889f62dac1d6b3858ae8f0e1334b3218730ea669c217aeb17ae15fa0cae9986499aad1d6079275d66f19c9697d9ab31c233413bad66c505696b2d70afd26df)))
(br 133
(br 153
(k 7 11 0xd530493093a19d226cbf6a8ff0d54aabc9b1cd82671828f15e0aa9d5daaf02ca34949f4ae67a6c864e4ad498869eb290ad7ac543d62a95d346491556d8421d5e385833915a2d4ada693a57c74e6cb14d5161a8e88aab5011371d9f91d15a8eb543855a26e3acb968569371521a3862b3940582a3)
(br 117
(k 6 8 0x50c2f48b8a8c52f5d34111d46566748789c26756ad4434c5968b33a53925ead8aa642728ead65aa3)
(k 7 12 0x2f40e6b58eabc7f9ea8e8aac456a76cb45a98216a7523a3fcf54c9da32d6a7322d5f1512f59856a0c7dacd1e02b49b3aaf470b1622fb15588ad5462cc2b50659a3c4c4e15a9f61f73960a8e2b4b0b38a9ea64a028e81f6ad49abc4d8de4c4e11aacd43accce2cd1e0ff46622b53ec4748ed756a2f4cd306827dc55473f)))
(br 138
(br 127
(br 81
(k 6 10 0x2825a9f6c508e9f288982ad5ab3c2728ea029b5e98a31458a02bd25acd568890bd80a6c4a4ea7cab583332861aa88d8d3362833d5c628fb6315a80ccd82e3)
(k 7 11 0x15efd2645fb541d491319c6c109f2b5a72f18a6089b2b43ed5acd1364cd5a2d47d2b5c6c104db06662b5260ea60ad5c6d1578a1d8ceb1313147d6a8611c23ea3582a1ccd7e18a99126d115a6098b333eda66702f55afb0fb5e9ada618c3557a6083a98d5ad399868ac4418e61ccf269ab418c7356b059e8f))
(br 125
(k 6 10 0x15adf91b04cb0d16f95abd0cb264e9252c1688d54e45a9825e99f114dcc44799612268b2cdf13341535f20576f8ad6ad8e6a17a9cb7c659461d4bd6fd1646cd)
(br 145
(k 7 12 0x8e9eb5d34467bac769a27a9d72f0d3a08f53ada2182d16789b99a8c9ca225149cd8d1d99b2c448fa8c9a2868bd4355a232869a256abc5696686d8d9a2950d708ad0fad1435d6314d12bc2e255d555a5c4ab68be63a162ad1621f56ad109f11a5295d5ecb16a5888d56afc5693e52b15eadf)
(k 7 11 0x23cdf1a26fcd49f888b455e0faad3145eb45a62f45691ed137e0216ad117e164999f5964cd9ead315f31d23a979be2b4d537df2eb0d1658b12b5be2b4d507d68b7c68b2ccf5a8df809facd1fa34e5e4784a55e58b35be2666fbe4b523a94abd9615a65be58af5))))
(br 136
(br 127
(k 7 12 0x62879d5d3f7ed04568f37e9aa8b1fa25abf5e8bd1d55a3f4ad2f66a19ca327ea5bf52d62a642b4d56093f0ea3cca34d9631d55a33d2a6acb57a34ca31a651cb58afb11d6287999f4b1e73f2728e9e6d37eb44aba7e19ca31a2f39085188e8faad79b3e5ab5)
(k 7 11 0x9ca0279bf467cb47e86ac36422d4df0bdb1966499a6fb9685eacc9334c5a87556c8443596464d10634897b0d6fc8e8aaf25a53e7e7687918b3f6f83e857568bd688bf33ddad337d363545eb4439b7cb5196345bf2357c7421adf9188694b0eb2d56b2c568ad7692d86b0411e51c04a58573aab65abd2420655997adf96b15f6e1))
(br 134
(k 6 10 0x1c32f15e4853370ca42f4fb699294ce862bcd333c588b1568b10bd398c6ad8eccd1e18b2d34c5ab3c5897a5a856ca5833351bfc28da67e9d62f4eb3f5be37d2f90826da660d34cb37e6723)
(br 140
(k 7 10 0x354335aaa34bc7a9aa2bd9adf1338e9337abcc3d69623d4b1a276b4c79b7c8ecce563d5451a33f2028e9964754579ccc7a8bd2cd9a1927d1626aa84b357b7e46fd1c61aa6095a3457ad397867b44a09a2d3478609f44e59e71ad5463446896acf192608fa68b4de6ff)
(k 7 12 0x3a499a3c99bcc2ad922b57e27d8adf1fa4fe864cde7230bd18aad689bf2f071aad8a2fc51b143c546bd3e85f99f433cd161e34328b390cf75ba42f5a6fd3cda250c28526d5286679c6a33cd6a2142f4d1315fa2fcbd315aa7499c318ad678ad2f5a68f19e62898a029b5e89b5aa8c669a24057a5abce66ff)))))))
(br 67
(br 135
(br 121
(k 6 8 0x908c18cb546098a68be43e58b3116a2d67a6a91176ae4172ed6087caad8ae1068ad5f2504b1bb48d96a7dbe566cd)
(br 141
(k 6 11 0x17f0b3e4a733098b5572224eb3249eb34b957870bc4855fa4c3b54a9897275b4c355725f8a53055ee30e392a82768937c878bac5ab34ed9e972888cd44476ae616b3)
(br 71
(k 6 8 0x6288ac4572732acb1892b34e61aa9cd04306172575acc6a9d24a5197e8fd1822a57a9b989153a48a98b113557275b4c4d478b55262ce3e35459b04d175876c4525305c21259aa4c92acd9aaf)
(k 7 10 0x5f9d660a0c7485abad5a5f95e9317257b8c8a9da7e8b93b5d20ee30a6cb960a22d317e5c9d61d6c92fc6aae5161c68b3ad8218252cc4eb1d26aae5a62227e9d2891aa74a94749aaeb3055e531fa5a93160972172e334d3e08d4a95a630ad2e4b293578fd3547ea4a7d314929aa7ecc57e67))))
(br 141
(br 128
(br 160
(k 6 9 0x54b25150b35793945572d50559dcbfa691556b148a93f92af45146957bf435572514b94f5663c46aa854615a479676116651c7d5ecd)
(k 7 12 0x88a350b14a66be4316227c9aa911aae91a631452af54648cf9579f43d50d85a221ccd318aa31925e982afa7a6469873215151eaa928cb0abc4554a64a7e4617e2fd7b4d5661628c6499aaf7cccc9d8cd2a4a51527086695f655e9a464a7e461c25eafe16304ab1eac92fc28d825f9945fc54578bf7ab4df325))
(br 133
(br 156
(k 6 8 0x15a5ca7c91abc56a8c5995a3d5725ebc4314f57c860a8cb36a9c22b532a114628caf19d6615f4f3d488a82adaa88a9da3391556ace7eb5)
(k 7 10 0x4aae4af454ed1665cb34f50cd598bf2ccf2b50ed3d6321da5ad162253478d64428e666d161a968b5334a6a82eb3d62aad1153c5722d4f1668f52fcce2cd5e2e45c97af107176a84458f54cafd221153e57e9122b410af86892badf276a8459845afc8a916b55cc445e8eb8aa5a88bc55b55))
(br 136
(k 6 8 0xed2d4d512a769aa47d6ab30fd2b6825a8b33a486a24ad76d1424ccf458ad27d6a1cc46ce5da2ac7d27ab50732a56aed79ae44c8c55a9dae1)
(br 126
(k 7 12 0x50d0466be4ed1d24a942628ce6695f6311a5099a30478942cd578cd19a45582afaaa7c9a9da3b4cd7c82a5425f9e2af33682ad23292a7a22c992a4f157867ab4b3669237ab24608c5988c97a8c92859af3)
(k 7 12 0x4a8fa609d64e5c32513ec52aa16a9fa6bd43c45fd05d6245eaad0c133d5a2cca318278a62334c156992b526325122609c227e62ed9a8ed0ed384d228c4f182af46ab466839ab4d2266af46b247699a18345555592755e9f918c9182789c2ad1922d4ee2ce9e5f8cd3855a37166648cd3855a4f053d2ac134d3e3b522384a7bc453d1ac15686a96a612668d64abdf30d)))))
(br 117
(br 133
(k 7 10 0xb522ae917e4b5472521a3c65a8c86722d2d2be2a17ef992ab4968bd6090d748a1266bf92c04598f517a284e14fc40b456b2d518509195aacc5e98a0cb0d465aa4950d5aa8d821aac12f4568ce2ccd151ad55f39)
(k 7 10 0x23c9ca8cd528691ab428c68a366aa094328df211556982af28290a723e64a2f4c58aa8e47010a1b055659943578d529a928c19cbe5463a4c115ead0c1ae945a6a4aa391c34579464e4cd16ad58c8bd3542b6674d267430ad6095e5ace61a16a5e880a345fbe541a1ab45a98a56b562aff))
(br 105
(k 7 10 0x444456aafd1eb391eb01222f31aa2bcb9478f9518b511259abc96ae6224d5113e4b906ac456a147015e9395ccc62afb1aa9c8c97e8f317a64bf45c8faa096ad58c828e670117e62862a8c4d946b980b544fbf42f5822e5aa2f468b051e304bd0fb4cdaa5eae547398a8fd242d51014d93f151327d8fd68a3c67a8c62bce22ff)
(br 87
(br 153
(k 7 10 0x92996f928b1518219aad0d19c8f93555ab52fe2aff22a808b18f9a2c55972312386a328a92514556c56aa2328d2d4919f260a86721ab192d72580c2c4347ac04cb918334d580d34c116b157f90d354f5565f31f)
(br 165
(k 6 9 0x196b31f232d67111354468b153fc4a511a190113e6ac4464996f959911056a0315a6bfc7a8b57fbe5471f1154942b497431e28f598d1294c10b58cacc28ab35a9f7151f28a8cd59bc5470b)
(k 7 10 0xb312659a3c4462a3d6721eb1542d5a2f4c18083548d56bfc7fc448095b0b45d0c3462a0ff5a9f7155688abed1f0b58ac2e721847dc5450b3602a31f21cc78a72b38889aacc7ca6acd8a886c842d5123f54a1aae360c6434622506c23f51150e6b157f9154948ac44fd2224861a3c486b35fa3ed0d14a669c25714a7099a6b8ab2e4763)))
(br 81
(br 159
(k 7 10 0x4c4a09f2cd1f25cbd49aa826a9fa16acf7fc645c9c216ac533dff11222535f21f2cd202e1172f59183155ab57f8bd18aff0ad2f4d2404ad6aae43f5392b6822b5356a8c52b5f2cd7dc548085499aad183010ad5a9f7110f568898c64f55a9f73996868c442d5fe7aab44686697b315056a7dce62b0b)
(br 153
(k 7 11 0x21b2314a67c2cb19c27abe414a7cb34e17d8891ea70c8c13ae13d55af950b148aa463fc9cc2cad6794abd1aa4a52d858f5356325352948cd5868bd14d2b54a5e9aafb8aae4629721157fb54e11ea7fbe55a0cf859fe7ca2c86a74859157c99e7279ad443486b86463f494c34f910d5c9fed5508456730b434314ad8abfd6ac1)
(k 7 11 0x94c545cc44143194556aff04693f4d0c1a6b55fe4c4ff8882034d96b342b56af514d5a982ff7cc7c0d19cad5822e4bd22c94a75e23447d96a68ab4345f2948f115af96a8c515ab5346224c42f53656b864b550fb888bd92c04508c57d93115ae13d56a68ce65b0b)))
(k 6 10 0x17e53067982bf29c2c2b4b94f9153d4ff5fd0c5c8ff5f99cf30ad1397ac8e2a48e1acb0bf24e162e4247015c9feab04a4f1455eaad85afe862e5e73f)))))))
(br 59
(br 87
(br 127
(k 7 12 0x32d112328ebf48e9fa4347a96a3ac76674d23a324cd354cb9691d3a4d578a422671d7ea944b6161fb1d272254ad78c46c64342b5ab11a58f523ab5146cd3f666f91192d65a6a9197e86a96b5d3ec326533386b045e82d69b5d16b398683c69a5eab4e98e8b521b5d16a4cce45abc5aaeb)
(br 79
(k 7 11 0x3ee43351971d26a38cd3a2c4447dea868f53f596494fd3d59223afd66d348d878a2465c2c399471da68ea2b487b2dc2a5070c34fd9a83a9be39d14568df86b8622c10c13463632456b34c137c21b2e6619af12ac3352a68ad5467184cad5a6f90d1304998d925223210f2c08d32d4a168c6cc2216ed3f4689fb1d1faf59c8cb0b5344ea4cc6de23f47ea1a75265bf23)
(br 43
(br 145
(k 6 8 0xbf6a95a2033960c6c4ceba11b0b3f4fb9c8952b4a08876378b2c3b4d58885686348a34a2b261a4a5fadf)
(k 7 12 0x1453d4b5254515a637ce61fb11474a68d1c6699d4699c68d8f5475faab03c6371d7e8334bd5691f1d808d50735e89566ab48f32e1e354ad23c399c2cb85a9421a80cd41cec64e5c711a2864a1f0d70b046f94a558cb37dc2a9860996a518265a34a10756598256ad4475453d69a534eac9998c110b46eaa8eb2dc623da6f910d21b43319430bd86ccca635456c6c64a3da6eb))
(k 7 10 0xe30929330142dd7431117da3e85a3c319c6a58e387b2c18e862f6461ada614146d3448af47aa65c71b19a28b238c87a99a33636f912529ed58dc8e0246c94b04929338f93334e36f9099ab546658bd24418e8ac96f9018dc8e1a3c53925a3b4b53486f9397696a7338d1ae10bda08d338d1a46cfb38d821c71b7c8f11a339122df91d16235f))))
(br 117
(br 81
(k 6 9 0x48c30652919f28ec7c8c8b58e89c8f14e63ab58fbfc708ab628ad0d29d2944bcf98fa1a996091b1271d2828ec7d7b01172504d15e8ad0ea7097b1d0d196ce56b0b)
(k 7 12 0x2e486ad486ab44b52f0856493b255690d60823a8f809fec91aab90c1496024961abd0d586ad5a69b1be42d3243ccf0f196c2d5a1d42b4ea67a34568f15a899a370b7a82455a5386a6516bf28669a468d8d3273231f28e885a0c6e021323e56b0d11642a7274c75fe10d9aa3a16ad57cb4e1eab))
(br 81
(br 96
(k 6 8 0x4347e8b586a648086388a1abd11b7ea02a50d5808d586ae429a92cce1ae1096d2e3e29a94c3666ff)
(br 124
(k 6 9 0xfb2acff1c2529367f88e91b86bc59ab10ff508fd46cff55b144353618a69c35ea07586c6d9a708cd26d118e866cb54b34c8eccdfeb5)
(k 7 11 0x236a1236c50d32ad8a668d337daab912f27d1d869337fad444448c750b968913fda6bd0c57089122c735c8b52f480a1a7eb4d360997a91b70b1447479999a6bd0f1858bd8093337e1ab92fc8c3f4e15596a2ac629aad35c870aac5aa045aa64e631478ae49ca3ab57fa241571b7e82f4b599c75fe056af65af105ab448daf5e31d858ab2e47e8f19987fc7c98c2d1d968ab8daf602a5)))
(br 105
(k 7 12 0x469da6ab04869fa6aac44b5398888f86a4a272c187af48690f88ad45e8855895a08f67ab47e9aa79ac43f64667af4b54dc7417ad12d62226abd15a4299f1d116d58091d1f48b1aa888d58ead61ab917e33d5a23af3355723246499ead236bf7e87691d3e56b1b86bd41fb333387e9aa22d830d0f933dfa6ac74a08cf3e52d5a9a311ab8bd2e488a1a3f4d58cb051e4cd190c52f66667c747e94b62c45e6ff)
(br 111
(k 7 10 0x1c377878fb43d6a9326c1730d3d5213f6463d44355ae1418405f2f50798db8526bf14a315ea274c5325c210187a94f96687cbc47a9e48eb241429387b356247439c6d112470d0e61cde70f5c90f1eb231d270a946690f68be56a1e69b2021aa5186ae43ce2226c7386b85829f)
(br 135
(br 102
(k 5 7 0x16a930992c4b57c94a9b12638cf34d8f93ccb63e4992e4385f2ad3cce69f)
(k 7 11 0x3e596b52f4999c679b043f49e3f4c2788ab23ce6a515a4f858cc4f95f899ad42b5965abe5361cc798e6ab0f3185161f4e9428ab23ce6cb52c7462a1a27cab8e8cb3cc78c754a3cd8224c14a6289b5ac75973308b6ab8c5ea3a6abce62b905a9829b4f8bf15a5f97262a7c799c6ab17e38d561daf34fb04b618b1b18af314a1e6f92958a9f15a8dafc5c8f95692552b2ce6e1))
(k 7 10 0x1e6b12d4b91234761acb094c342c5d21d55b1d7fafc0cd58972f12fcb54f8cb0750be997a94d182919d42163acf5cafc7a8935caad160f1568a5132f95a8ad2d59e931013858219af11daa15c874c2d0d5aa7c67901142911faad498f51eb4d33c6096ae14fafc3051d80876c35015c892c05c2474f3202f90d7237aaace71b)))))))
(br 51
(br 87
(br 79
(br 112
(k 6 8 0x608df669e4529f22e62a1be8922a95669828d1f25685ca344a9195ca0582b506fb3499a36f5448b533566c9)
(br 76
(k 5 8 0xb512330602d53f43062aff192f50a348df2325121128d0814aad62acd)
(br 58
(k 6 11 0x37cd1166344df788ed3f4344b92b68b157d9e44447dd347ea23230f156be43e8f1568f144573156599a37ced60a34d30fa334c1569113fd720fb3e55a931f5a2b5)
(k 7 12 0x1fac935480cd41aa9b2b62af91724d9a2569131121e8591542dea1923456a811115a9927d22a85a2246511919e68a1667d0a52d5665c8a568a0464a263a26c59888ad572810a2b055a3ed7222260ad4df3ed368d115569ea3454a37d9a8928d345299a24659bc5aa34cc97e809356c6d922b5a70123232636fd928b7a1efd7d88dc048cbf5be11b399be78c443999a15af978c3d6b3b))))
(br 127
(k 7 10 0x52946f52729686ace52d80c7d210b5969aa264d17ec447e89b28c935a8fd68c64648b12f4399a6a93c4fa29474a4c5eafc569fad36885195a8d1113c69a3ea6c39946891aa1d54d50d5a935ac745f88d2fcd34ccfa2fd323f4cb0e6bf2227eb4da23048891180af4b1b342548d2f5463983ab4d26ad7d89ca549915a4e52a44a8c3a9118e8899ca6c889aa1f67556a4d6b15)
(br 43
(br 73
(k 6 9 0x34488ad447602889f2325671b1e2495921d2bd3856b0b24a7696a748613b51f0f21e224f91beb388a2afb)
(br 77
(k 7 11 0x24a7ed4c48e8b113ec649a61d5222d4653e8d33047dbf512bd10f266649a691bf43264669c44fab118222a7cb2cd50f9659826a8d388c7d6a1f31f42d23768d51016a91560d3491bf47eade788bd5162b113e9f68d)
(k 7 9 0xb30e916a64b7ccb52a24919665e8e12f56a304bd294f295029cedd244485a674d3e83f466c552adf91a3464899a3499b24c617a893e4a5172eb698a52f45eb4c6a9fa42e4ac92161e2bd889638abed668f)))
(br 175
(k 7 12 0x50525344ed2471909cc8e8a7a846a7233525a0d15f63445a9a65fbd4236b53ed463d5a76d05a91acd39d8c2d48d9cd15f3151aa8da5a12a7324dfa485c23444a91268be42f6822b48946889345f2fba2c4419ac949893468a2c545694b250fd9daf4cda091148daa33437c9b66a34bf34c568df31b25f301)
(k 7 11 0x5853510226b1d52a245290bb08a59aa54a0a169aa647e878c8e0217ad10fa44ad61617a7099b0b7da8c448693e87590f609f56224680a1e356162ce227d3ecea1947d9e485a248aa22859f5329b068bf48ec0636554495925aacc5cba61e7d87d8d178af47db344a95a68912b516656b261693)))))
(br 79
(br 105
(k 7 9 0x152d51aab50fd43e9a798355f30f13187a32fd9da945998a0c579c3c3c55afd528b10f153592ad0f979ad5371d1238087cc048e9f3156291b3f456933155f96af51822fcc1344b58c83ab54fd316222d4c51d462bce3a0a556b04b51a27da66c50fb345820faad5a9d4a0a9a4c4758fa662aff)
(br 135
(k 7 11 0x3cc79ae4534995a8f37ea6c535667c885acce39884ccd4f9b1898bf44d8b568be5e6cd17217c6898a5c9cc88a6ee2334b92164b6a6192ad2d4b999a6e9a14a354f2b91f2b579c742b4c57c8c5528c52e44dad5e60f2df23a8ca22b52bb1f598a50ad52b24c51aab912a628ad315becd19a44572b549cec799c617d26535252e45ccb4888df4452521d8cc14d8b518b1517e2b58af918a56a94e6e1)
(br 111
(k 6 8 0x24d5ac98dc0460966324b37ec64628c930498ad5362d5c21aafb3c49a8b39691b79ad57311166314c11e27dae47d8d17cad4e6172f12d498bed3715)
(br 141
(k 7 11 0xf53342d58ae117270c443254a265ea2659afd0a518ae10d178b36163846497e68c74a2a4a68b360229446b35fa3351114a2fcc97a8c966bf6c65f18a1a2f15c8598ad7cb348887d7cb456a2b44f59a70acd922e47cbd4e15f9cc0911e4853c5aa5159b410cd2a5925fc96020b366bc424e4a314ada0b25fb3b)
(k 6 10 0x1eb0b222908ad2e4c58abfc334d185bc43ce4648d1d3862a3ccc916ac52fc79ae46897270b04e64550b29a79c75361f26a856d05327086aae46aad4bf0ad51b069b150b9458ea79c75ff33)))))
(br 95
(k 7 11 0x15c305624cb847a9fed317a7a90f70b7c2b49985bac2355a48c3e553014550b7a822aad469ab0143d7215b0143c132f54556256c2dd623a8abac23499354b18a8a9162ad8eccdfe8b0ff99915305d63048ab546a97b110ff47562fd699336f87ed6c8eccd0b1962c5827e95e1e9b)
(br 111
(k 7 12 0x15a1625a8f95694b0f9da4c5a8b17ea2258d3387a6c7d91b9d9d63ecae21ebd13a629325eb847da1e8c902cd07dc04aea53ad0643cfb132b54d91b14a4d83e56b3b668b9d3478d4dd70f2764dbed26b3)
(br 89
(k 6 9 0x1db1b1523b5256693617266bc47089ec959ac98d86a98a66c3dd6930c98d85ca3b01698b926e1e14a929330175c7c8d887b044cb25d70b)
(k 7 11 0x202eb0ae52b047f982101929ab314555243c7fc551d52af43451a183155281d62afb6a911454d15eae42a4b18d8830dea91c26694ab1126224a579ae61ecb0bd335331d666b451a1f266ac47fae43fe6642da2bd788a53acc12e48eaf40fd3c54a7cc745c8ad4e5825ec5666ff698bd3fd0b0c15ec44294bd2c6d55c99a0d26aae456b04356021455abd7fc55f6a3))))))
(br 43
(br 87
(br 71
(br 89
(k 5 7 0xad40452c945eb7c76b4c6a9fa1e4859864ac917a4961607556c961a204c92f49c9d6225162afb)
(k 7 10 0x9ca3a2f4d180aac8fb245e8f21b51a304f93ad93330ed4684ab46227f8a53c4a11ea56a3488b263e182a12523aca58e90f4351d7cb26666319a3457a0facd2e61e355150ab234da21f153caf4b211a789f55a224a50f528956f93ad9293075569ea8a87d6a8d506ac0541a69f43e8ad294c3251fafb64868bfc3f511a2a6a92a24929faa5222345fe272d18ec557ad3))
(br 111
(br 73
(k 5 10 0x344ad059ab4891663a1c2ad9ac342b57e282ad64c0468967111f2346222f62afb)
(k 7 12 0x12a44c8c5096a3f47991acc5990d404fb17f114e89aa82514e17cc54535537ca470d1393a93f111f2708f9408c152c052a1d51d4048093a3f50150a0450b24869fabd22a80a95122224d62a1f4a17ccacfb47c8aa1a3f59a1faa16490d142fd5fc8d1a730c9406867d866a42a2c342368a11aaa9f6c7150ad3d45699afb8a846992754a54d86dbe468b))
(br 101
(br 69
(k 6 10 0xf9454a50a556cec06a8d8a9d543086a2a87be51da68fb94ccc47478c4478942f98d91d87b8c88911908cd2a5fa9c8549e2fd436363f4a6c36662b4751335bceb454745c49cd25553ad8e2b23)
(k 7 14 0x810cd455da890f27d0ed2043c6227ea2a7db1a6c10f3ca952a2ac474fd5090f68a423edc2a5448274a55ac747c94b0f0fd44533223253e9a27696a7d9d45ab25024851d4447e9ea8ad043a69eb53b4fb4cd1a73))
(br 141
(br 69
(k 6 9 0x1e250b543a99a0eb45141a69113a94d92ad22a254a114a1d47d46ab4c612a612990112a56d14e6235c6c1)
(k 7 11 0x3543eb348ab043b4a52d5422b4a10a69c2c92f55aa5448d12f4e917aad16ac14a8e913e6493380b04a091f999da3e4c12556aad469cc334fa22b11688d12fc5990f405d6bd7484556a790595aafc1e4c276a542c69a17ef1336762cd7a7d6a8c92d4449cc929a27129a4557a4ec68d34788d545622bd2c9f55a93))
(br 161
(k 6 8 0x45572d5112c1048afc8ab45d24cc5abfdaa1c4789292f62a7d56a4c1d4a50f23a91129b255a0a6ad22a21aeb91ae5aa0ad888ad869849aa9a9488d534aba2c55828b)
(br 171
(k 7 11 0xd117224d7e24d7a59ba42cce6325161c442d11a29da7d49ab41d68a9f5363b4b512a5c9e459a2a759f52638d16d50fa358e34590b39b04929a22348a92a29512469cc8b0e233475bc495c54fa93568d12fc43dd639af5d20b586a2aff43d8253)
(k 7 13 0x224b31a31514d3ac5ac5526e90e34581fa7ac6515948fd5163a768f1456227d49ab442e4a769fa3fe2ac1038a3460a247e9156088accdaa7d4d8e93ec334fa7d8711e266a2a7d568759f5aa17aeb74c3d261aa608d5304fa74c3d1653)))))))
(br 111
(br 79
(k 7 14 0x2cc4450f455c2830cb7a972106432cdc24b0854b421f2d669e44351143dc26694a9d10d2aa3b4f252c3dc2c14187d1e52645d3c91901599232cede16a62c3d273b15a22a385f256942cd0f58a88ab35f24554ad15a8ad2958a21a88c8c23b2da69c31529572236cd598868fb88ae48690d7db858273)
(br 95
(k 6 10 0x892149111a304eb21a7ec8d0a3f4a0c5487a74c10ad8ea2a868f97ac6d2273182384f55488aa1e60b852a15af91830f4890f3d487bad3a831f22b4b12761e404f97a8790f95a8a13cc3dc293)
(k 7 12 0x3e55acd3845897245449c3d4a8f049b2dea2b47da0286b24bd09156b05c217a64a55d658d23202f35c8bd3d46497ae12c68d916a51e6b9172434ad70b044059260bad1eab0b922a86a02e13352a4044490656c353a3ac7db35263ac1aaeb60aac5ebc47094a2f52278c6c88a1a8abed1eb3)))
(br 105
(br 71
(k 7 10 0xa522c529ea7f90175ab43fd525288b1d652b4556c50d5434ad759fe1fa42c3c7fc554ac114a7f8912a41a23ecc61e4f4daf42964a768a57dacc3e8ff43d164051114b1d3d41567556c55a210a6ac4456c34528ff56c55f6b9)
(k 7 12 0x3b48b106b310a1da8310d4450a535685360892c04fd15a3fd830d446ae214c12b65e2f45cbd4ed0fb3992558bf5e69b0eb22268bfd3a345221e22f52242bf42161ec13547e90f609ab574bd364bd1b49afc1373114a4dc761e97826e1f311667c94a67c7456a1af52627c91d4469a23e7360bfeae3441faad2cce6a50689da852b4e6f58d87fb047aad47fb15e69f))
(br 117
(k 6 9 0x19260c948b21ed111b80a16435010a964c2e4ab300e70192b255a17b01435821823455b0116b0d55b3c12529a74ab7485a89d92a0d5a21e495f2b53145a93655c3582bf)
(br 69
(k 7 12 0x20c87bcc3ed4a7a972ab23a918ad4342985a94dff1d4543fe2ac1a687ec65e61fa808ea183019da94456aef511acd8d85696a48c744769a1facb314c19da94749aa6091e38ca6c5596305e6b987a7c658b1192c14d87ea02a5336362947dae43f51e798fd60a6e7ecf)
(br 135
(k 6 9 0x1c2836586098ae116256b34b979a7c314cb70858b2d9a112f35c8e160a3c52a2a0f956cb4a62b42b59a2854ab5316361a23458af97991d1d2b93848e9f296899cc53acb141494b570c6d7e73)
(k 7 12 0xb32b4d10c92b5fa80a946595ae13343e9a22adea24dc2bf056b356a62895608e15f8e159860ad4648d15a97e530c13a56a285dab3b7867ab4c50cd8a866ab5f2678f96894ab51c2c11153e5ea7099ebf1c23850248aceae9f)))))))
(br 87
(br 79
(k 7 13 0x668b32e5aa751f4710faa507d1d56ad11aa519e451a4628e161ea285aa5486ac059a17256ad62b4d1ea66a642359632c8ab54c15c9d6660e2c92e41d47d5ab45264545ab44cb335c68b0c1998d52728ab06ae334599155cb548ab063638cf51163ed5464a947a9c679658f511591d548a935599e5be6b)
(br 127
(k 7 11 0x3a4d52b47495a455827311d5096a6482b62a88a3ab5324a68b0ad8a83065b111aa808d52355b151aa294c92355b1d45d0c1d52a4b5154c91d4e4c92b51a4754338d16cb075b4e3e19b413ec1d2f14e63a2b62ad14990d202304d356c551d0c1868d58eb26668f)
(br 175
(k 7 10 0x11e0d16f91ef93a8a091b450b566be55b150d12c6fb3a85aa648f9c68d24d5a35439926ad64c447c93347cbd23e8d1115a9e27da4d5a26499a3499a2c8f1669364c3422e8630446a3e99266335c68b11535622938d8284c9999cdbe4451b3ec324c73315999c7d1f01)
(br 31
(k 7 11 0x48c224d2a0a6a8e9cc3ecea4450d6486acd6026b1019190f9488f8e886ca51d58ccc14a8b878285aa8b80b8c4050f28b15a08f14563a1d659c350114a75a6b0f6a847c3d62930b34784c902a3132e3458792d45e99a68bc459b2526304bd1ea994d480878a2a99568bd334f564d84e70b)
(k 6 9 0x2b4930a54491a4c90b0a556932e3458d12f43c972d52641c69a4c97aad49c6c4c856c550f1c74d26516cb222445157d9111253463b0119a64be63622a631ccd38fa168f)))))
(br 79
(br 111
(k 5 7 0x4ec866f139456468b0cd2468aae6aa1e68aae4f26b0de2d8d733)
(k 7 12 0x23ccb3cc79bfc668e307578ae4568d545572cd1bc6c0a66a9e71d4548ab05fe22aa51528aae4cd8dd5c418e21c2853c4f23c5150b53c6371d1565a9e28aae485a66506368ab8485a2a99856972f1115378fab58db346e45486a223c6174faba8c3151e3e9577a83563a79bfc535ff1552b4c62982196b1126ad2cc769f22b4f2f3668933cd723cda6474751273b1c6f329a32d26718ed79ae5170f))
(br 71
(k 7 14 0x949e68ea8c172529ce1e6f85490ad3559011e6294bd23244b560211268c063ab917a79b342958a29572f5202eb51c7c21eb939843e4ab37588569819b41344fb5c91b5ec0439ab4404f98dbcceb51a4c2e4e643c304c992bad66474b9252f524a7db84609a2eb51c2c475e2335924cc7099b1b518ff3d5a60f960c94d17587591d7fb4c3d5a292a8e7ecf)
(k 7 10 0xfb709015c9d60eb4a917152470dad8eb25a4e8f9609ce3eab0d12b4fb8a9554745e9c2ad86835502b980a8c1f22351d4042d4ad70be4e71b5584f068a14ad8dbac4296ad34987d2d4d13cc598d11f57b0106896a8d39ab46887d27a0c2b5c2404ad66841bac9e1ea8e95b0b17a2f59b019f9bd46cf)))))))))
(br 75
(br 171
(br 135
(br 149
(k 6 10 0x3f894c2616731e24265258cc54050985976830f64a43c56acd42596930fd7c9153b653131fa94a261fb351a3296681429966cd42be6ac14448887394bf612e3)
(br 137
(k 6 11 0xed0f93c4c59ea1b3b0f13f50d9dcc47190927a9898a68bf50d9dcb434956524ad17f313148a98ad17e8bd7493b6f9e71d1be628adaa8df988df1dac13167a868c137e9f29)
(br 157
(k 7 14 0x1f22cd56a98f36a8569a2f30696686f4aacc7ca12c59482750a3c5115aacc8f354889e2ad0f3389961f55a47b4484b163a3547688566866bc56a3347d6aacc4a4ab84b16433d25a8e9212131d0349f28ec267ab365c348685aa0c892fdaa0711f67a448b55fb2d264743e58a66a3a16295315fb291be255faf10992d5970d03ecf59ad5598d1355e731)
(k 6 9 0x54c85a52e325247471c267a136e398bcc42443612b31316abce4238486bac3cc37acd2a629532ce1b0904db7d3a60a1279cc6534b))))
(br 137
(br 150
(br 121
(k 5 9 0x5e85ab249e95abd5990c15cc90aec157a2c44541156ed222b54a8f5508e31eb412d55a3d5a2bb)
(br 111
(k 6 8 0x86b245e8c13a992304c92f55a57093af91d978f5384648eaaf2845e9c2ad2bafc384bd3ae722f55a3d63ab3)
(br 151
(k 7 9 0x7d17e59a6459bb4948f1435c22d622ad0ad5e8b50de9959ce4258f62b92612a62af499ab5a61fa8123d0d59b24748e17a8bd68c745098a444386aaf1568912943e94af17e8b513270a8438ab5fe252889f4cd16656b861abb)
(br 61
(k 6 11 0x3fd411c286ca51d10d94a3aa7a8268964858bb7fce47f8752f63afd109948ad3150d859414a4e17fb042f61a68860a2c4369e755692a29e7d3858b11)
(k 7 11 0x62c451d176991768eba49c8a164976c12522b6822d62223a889d43b5833b1832913356b84ae42ce93f4de3a462b04294c938682174e199ab4991c2609313162274ad5fe670ff44437c2d321d32942d1d9991d12a3f58ac91495698b0b06f26672f5a08f576888cac88b26128f)))))
(br 120
(k 7 12 0x4550d141908f59487d2d4d18e94509994bd50d0672ad6a2d5eb1d9c87ac741c5771505e9f5a70d97ab40eb555681c6aaad5a897a64b586c44948a534447af63a4be1ae91762ec5d944753e85dcbc69852b4d77314c9392ec1c576f909d9caf48a9eb1d6892f474bb1f22fcbd8eb4e66fd098c748ebd48ea1a15b1d7a9e4948758ea757e0751d26895abd8e8f59495d5edf)
(br 105
(k 6 11 0x5295709090b054af94741832b84bb44e52156bd48485eb045a6528eab6670d0488fa52aed69555419885e9fcbb2aa9cbfc324fb0d9785d4e63afd)
(br 160
(k 7 10 0x2ed1d3cc569e68e87a8ad9099d76ff1e6e322a37dea7e8f52f4fd418ed3d44cbf5761ea7fc842c5eb29568fd3fe3abf1214267a3fe3a4747fb15fa1d729475eac918262992262fd1a26295b215d9d6ab)
(k 7 10 0x1292128683dc34ed94b04fd1fa3150d90c44436224363a2125794b7c4a5ea3fc70be62a7e91522a60cce1b2f1099e9ea25f3d4cdfa26333869093342b66684bd49cbf4304df9485fcce5f0d24215ab5889fa6fc76aac9)))))
(br 133
(br 150
(br 149
(k 5 9 0x15a202ad314ea1e2cb355431d0c55a9326a89956862a02736fb344c99e5ec24659aaf5)
(br 161
(k 7 10 0x86ad475b149318a498eb5999437d7a62860a2c7fa64669c2df18a5ec24cb6119a304b57f929848c1314b570b8c5dc9612d9a1dc590b24b709450ea5ec744596ae157941404599165ac443d966597587b0e1a09f441a6460a2c446aab57fab432c33dfe78ab4b8b563a28d4142652f5)
(k 6 9 0x484f108f5196671cfc315be32e67550d54d8d57a95a7184da8c849eab39786a8e160a6c849eacb99d242b4f526d462d56632cad3d43557a3858256a6e670d)))
(br 120
(k 7 9 0xdf4e457c843a4f5a09bf291aa749ea354cd908ad1bf013d63b3f12615a5e9e5472f1aa568bb7a8cd908bb2245ea6cf52b62a32c8921a9b10d4d9a63b3306f96a736a8ad3a57a22275196a115a6a9bf0119e5eba63a265012528eab59a1cc4ce527d23ab50e68aa65eb2b)
(k 6 10 0x25f150d5a18cd86c845262a15ae3908f53fe3b412560e13fe670d067ab4569ce6684bd6523343fccdaab54598cb16a993547f99a70ab6ab0d90837cad90a13434fc56ccc5e88f70d063ac9)))
(br 149
(br 136
(k 6 10 0x3f4f31aad325a4b4d36a9e31d1557e96a1f5aa3c63aaf12d6896aeb1924f5155e96a15673628bd31419cf39689933cf34ee7ab5b08d131652345c709)
(k 7 10 0x354998a52b5be1e67e8f333d5ad137e8b2d1a61aabd998bd32c52ab5a22fdbef10a52d4c538e5a19f45978f514ac5948629d268ae23446fb1653551966f85ec04d1156c57e8c52f5d32d8ec2428af38490138c1c755579d6f95f837e3a47613533549ab8c808af3ac73689aa15ec13d5c6f9968af2f426c738e95efd3d494b8c569a23455e344ad75be5e315))
(br 127
(br 153
(br 142
(k 7 11 0x3445f8d33117a79cf4989d2314bf2f5ab4f2825052d988bf2f4ad17a73434b5aa86a95a7b17a5aa8e9e9b116355422ecc52f4ad15ac91a25a8752d57abfaa867ad2becfc5f83eafdaa7487556a742f5aa56b4de2101508d12b59b4d4a4f3a0d6c788569a65a3ce8343)
(k 7 11 0x17ac1698c15fa4433ca7da4f9968b12b66969ab4245a696aec1ed5a5a65e58b24142f3668c16283bb045696b4d1aa608cf5355a7b29aa386c842ecbd1c6c14a8a52f5361aae36294118a609c55a254891326aa1aa1ab46a9823d4cd2827d3055a3b1e69b5a8bd2ecad7882f6aafd0737a9222f4faad1222b4fad518a86870a36aa9894144b057f15))
(k 7 11 0x69a5a84a3c7e98a868954344a89b3eaf4d521ab51354c8fa5aab44252215b410bb33a7cfac596c449e888cf58a9893179c844058a0935d9472d15a324fa84b4e1a54d5b4a43c546345a6bd1a65abce3a1a26297e9317a6289b5aa8c5e98a354c598a1ad38885fa4c3e95a479367896aa33ce2b2f))
(k 3 5 0xa2a3a94c2515))))))
(br 179
(br 135
(br 145
(k 7 11 0x66a3ab33049ea631123a89a62fd1d6808bf98b547e9aa344bd8e9d689ba4569824355e44486ba4fd3557e7b272a08e3a48fd3e4ed3445e8b568c767a4a4334c17eb8c5991271b5662f316a354fd52871a924ce1a751c6f30af2956a10c5b68aae3a354a52645796a8d1293ccfa434f15a8f36885b4ccf59a47515156c5435c2cb)
(br 153
(k 7 12 0x1151318aa5b0b0fd849c27884f531669c315719316ad048aa324546f9e7197086591e71a1afd8487eb8d0d89cd47e8e9898e11c2849ec70b7d7e354fd3a45689b868fb7e9aa454a5749ec84a3c8cbcd5e21ae14247ed3c52cc5972910d578bf136bd314948bf719ec8f7e8bb3141bd3626cf647af5d2314bf0a158abdaa6f8a79d4e1658d5464344ad718cb6acf5e71d)
(k 7 9 0x9abf4b7a533937c3351e304df868cd6a94d4446aaccf3988b31e7312a632d6679c26534b113788b36a9c6354e33d88ea16e31d23c4e37ec4d1e1371538cd505ab34d17193d6ac748e9099e89b98ca5e73f)))
(br 137
(br 153
(br 93
(k 6 9 0x15a42dd238dfa6721a719ec2251911a4cb8cf57e9d24b50b1fa9cbd55a8f19a23e8a3151934485ab652162fd1264b4b6ad788c508f265e26522496ab61b2f)
(k 7 11 0x7e99ab13147e9bebd076ca69e709c686b04948fd3d68237c6299e76274c110d5890d5eb4e5f3919f1d084af45ac35826f90d284c57eb2494a827c8e3438c12f494b24ae10d3f5928f10d9aa527b1fa1f61a6297a1e2f5435932f6992d4743050e3e89d3047acb5c23ecf59cca40c1aab24d31c32d3dc342b8f50c2c93d84a51d30b24c6183190fb2d2da3d9ead))
(br 159
(k 7 13 0x1e669c548cc742f4c52d6228ecb442592475118c9093d65a12f8aa17190c92ee127aa172db0a3c84a724e646988769a3238e8314fa4dc442f5fa7ace47096f3a56142e22ad07b37dfa26e12c91be748c92f4d17ea2267c765a9d1417e9da4c4d12467dc55e6ab0c1315fa3f515475e6e3176688a0b24d11d2bb3390b44466c747e9d27ad051e216bb979bef1)
(k 7 10 0x1193c5094e43d91e34509a187ad0d9f2d2464b62211f3b48dfa14147cee7225a8aab4a2aecc90fd435222b5eb3997b4c9c93128b1d15f391ea688689655b2da192d2128f27456d145dbc65eeb064c25390f156c56522b51d15ac996894beca2c64628c54c87ace51d4091d2b57b2d3c566df)))
(br 145
(br 138
(k 7 12 0xfb27a62949568af80ccc518cb8687dab51943457c05ab631391c6f39ea3230448b2e1a31471d053380b848693951858ccc5897e1568162d04d17e9411c7394bd43568264d180a5286d2c8695a434e3aaa029cccd9619667ca457857ccd9ae379bd4659e61fa79b8c5e9a2f127a40692d59f8af1e26a93657cf6671d1aa354f63565e35456a2c56a648ead478b4686264b534546eb)
(br 134
(k 7 11 0xcd3d41d6ad3d87b28e9e0f6519974b3ad327d851af4e95acb42b5ea70a3a474e13ac4dac4bd0fd7a9d61e63aad1faaf3d8bd30470a3ac51ea8eab43f57a6095a8ea6d463851d15e7b15a6095e913a59733)
(br 136
(k 6 8 0xd51aa5542bb5696fd0cb968957e94332daaaf0fb3b4b529e1edf6c596b8426cab136d523274bc67f1d068af4b5969aaeb)
(k 7 12 0x569d2eb07b28e9e3c451b56821c655bf5a33f03aafc68abcbd7ea5e1aacb2f5e7330f31dae1336662b4c13cc3d51d334bd99b56023b47d29a9fa949994af30bd405aa9db34354bf2f6661ab3360858a54d5295a7311e2719aa38c5f97ad599c749f8a3a794b1c73fa0867ac46ab24719aabf99bd5fb190e92332f1314a5ea8eb2e663c4a1ab4c11d6988c97aa3ad5131b0b2e5b0b))))
(br 133
(br 153
(k 7 12 0x14950cfb1be65a86978a1d655af116198897a65ea56d04759495161a2fe6256dc42fdbe2fd963b5d228b0d3c55b552122b59a4252f17e32d5a8717a37cd56483865acf56a6eab2917a435c23d65215a649825eb84868e6cd6f8ad434ed2f5d26ac644050d466ea4a4bd6a8cb74856cb467bc6871d)
(k 7 11 0xf106fd15e31d0c58490f291224754a19657708f52ecdf2f8df438bb2fca32cca0a02888b2ad75cb46a9ea848518df446aa5dc56621c741464a19bef18e83c5eaad1eac90e937de28cc765225287051a1e86c119a7aa3ad512651b7c489c231519404ad439371196cfc424e6518a32cc9b9f8e142484c643c5325e92d15a7abc51926d462b4e715b188ccb42b526aac55d72f))
(k 7 11 0x305c284a4470ab4425d27e9aa1ab351c3293d9463346697ae16f8a0af47eca4d579c644397a2b652304bd798d50ad39b2cdf15b410d556cd42b5aaf366894b2ce93ce131513356a722b53f27e99b3417aa321ac10e6ad99b863228cb318a5ea029cb7e22848137093d5a71508aaf6123f5159488e9eb336ac65e72f)))))
(br 187
(br 151
(br 105
(k 7 12 0x8eaf47997ad57e8ad304c93cc68896ab5f6bd7fc647a9fe2647eaf5e31305ebc6267582b5f668af5ff1119e534cf2f4fa768ad7dc349692ba28fd3148ca3abd7f8a12ccb10c159af61b090bd3e8ff8c8bd2fe621325ebfda2264d562a1a43479bfe42475133ac688c54cbfc58c24e22b42b69a4cb15eb15)
(br 117
(k 6 10 0x48d130d590a8a2fcbd24e2a7902b5aab5202a1b7e1650dfe3c6272d1a25ea021332185a2617a4f56b2d2874588a742cd1ea289328dff09)
(br 111
(k 7 10 0x445090e1889238a8ad19b0114639b845f95abd85d143cd361665ec644dc559a7a880bce3ad51152d59611d2b5c3135f8d12b489afd7af1192808995a91324d4d2269924296b855a44c84d344fb84398d649a65661c2ad10948acd7b0d)
(br 159
(k 7 13 0x1111eb131eb092268cc5488a123d50989a744d83ed0170c44768c128cf35aa831516709409114551f4522a3ed26264bd85b547da462fcad498fd17a70ab49927a8aaee26f10fb49a1615a9e96aa323a8abcc475157893d0e2ad96c4d76ff)
(k 7 12 0x10927a486869591f454345290d669c2f11e6ff1e680a22424a199e0aa9ccf6ad70c86162132b0f55ad0e2a2027eb347ebd5111e6404ad66c5456a023357b0b6a88c9cc18ae123256af6160ca56cb576a30ad8abcdfe2b6730ad70c8c2f59a7a87dcb5c284ace1b4b)))))
(br 135
(br 121
(k 6 8 0x3f5c66acc48e9da71d246688ed6d562d47d345c62cd1d4c5ab3d2724267a356634b25a8e87dcc62a4267a4c5aa2129e9a31d2aa98c55c73f)
(br 101
(k 6 8 0x10d35459cc42d59a0735ab35aa0b59ab3488c25c72b16a3f54a26296d3c1a243adaae3a4e434672751e286a659a44438eab39435c323)
(k 7 14 0x70901344955ec44fd13242d7ae90ad6497a60a742b62217e688d15ec75d244d237ebc452e6a262fd91c3488884aec8ea12bf7e90d262fd60b8c2b5926095e5fb546aa6223ab31771326a3f4d58eb8e7e20c731fa66bc4d50fd3459a0bb88bf612e395a3c4b63a9a8335aa59cd459c869614f9ac342234fb7a161566abf4a7c36b7310c1418d523a9d5f956244cd59cf646df)))
(br 145
(br 159
(k 7 11 0x71abcb307eb8c7ab557e2027d9c2571ac5095b0b579ec3fa16558f56aa8c9e9a21f6958a8749a3114053a3f51d1f64a95b15558569d3156a86096b1571bcc3c42cdfb19166579c31117f152b82be7b11232ab3588aab456d54e91e26ac6616df)
(br 167
(k 7 11 0x21ae914535946fd05e95e435c32d888bd3542f5ab11435fb4b15e43456a3a4e8324d6871d48695abd57d15fa2fcab1ea2ae3a869e45690d6690d649a2af1aa86b064217b0d1c311035af61ac94765adf)
(k 7 11 0x2227e996799ace314644596455e6b503f479d16229d359c6d1098bf5960d398bf51179bb43f5110f645c34964450d3991143486515131aa9c83f55e70cf531a2c44578d1559ab1522a19a9f244c99e89127c319fac9a2c34d6df)))
(br 149
(br 159
(k 7 12 0x7fa3a88ad50923a889aa930d58eb8c3fe12274f13545dbfd061fa6ac75111a256abcff4985dbfc74a22f18988eaedc67b0fb3b50915aff078ba63a3fe22bb418cf222bb8988eb450923b41718f91fb1d0ad4893657c45a68f282506120d15ecb484ad4d38e82f8ea2ab1d5abfe220fb69d14d538e2af3)
(k 6 10 0x3fc96a2a25aff424e35da3ccb21279b4c8c8d58a8d588810684b3d1e3445733de71919e1d4f62f4fd4251e0be56ad4fd79c45ff4b03a5438ea22ff424f6222992328aa22d14251eeb))
(br 137
(br 159
(br 121
(k 5 7 0xed4541eae3a0c845d895455562b45aa76222d5417fcb4719562ac5abfe5b1d)
(k 7 13 0x314b72d3fc4b63a64a748e9665dbc442d21475e21c6f523af19c871c54ed609353b51d7489ccd467c75fa13ad11da9525a7f81f4ea4acb51d78ab47fb16227b109454ed272fd988ab504ed8e85e9dae93f41d57b111db1d18a7aa8339212c91f667a16ad0e93295a505eabb96a3c2da3a47911324849ea85939326232d4753a070ab65b0b0f5465313a8c9708989f4b35ec75e2df))
(k 6 8 0x4e4569d21d4a17ea232d0fd968b7cd45ec7672d32429c886cd4c94e51d96b7c3c64211f3516b1115678c765a1e32115a64a3a4d51d59cb5be4b5d743))
(k 7 12 0x13978c74788f16f866b550da5c843d4ad518ad7da132d286aa8837d9e20b5a19bef18e86a8e3424f6519bf551d23d9bef1066d0d5afb9085691159a3c9c90938531888ad3d5aaa30bf808a398b7c7a841946ad7d860afcf58488eafc4063a70ab5bf4396856a4ce31668f0e13558223cd55ea8c51b7e333f))))))
(br 151
(br 153
(br 137
(k 7 10 0x3a54f38458c34698d33069f390d15e8c52f5d31d19e3145fbd50d4c8fd12a5ac3582c903e90cf65a515498c618af5435a60cd1f4769d12d3347d1dc340c2c93d4f6318a1304b12da3d9ead2c2a187cca4ff25b0d2d2f1a79291928f3c6bebb)
(br 127
(k 6 8 0xa49655a69e2ec7dab4b4afeab0d292aa84d9c35517e3855a5ad361b211a6968264d76354e7a18a6897e6b26eab150bd788b2bc4f92525eda69e2c4bd17e5a9015ea6eab1d)
(k 7 11 0xf32f46a9fa385f719062cf5f27a866b54f180c544859a759ea22aad15a39b84eb3d6aa8c880a32cd252f5a7c2c18a5ac8515b0a8a53e5309091a64cf0bf4d7a831a64bd668a332dc20f6432127ab4c7d8bb2b476a3a78bf2f47aa128ead432ccf669ea70ab4e61c2c123a3aaf45197e475aab1192b51925888d1d4b1324cf7a87d2ab2d405c28eab5370d)))
(br 93
(br 127
(k 6 11 0x1555694262aa623a8aab4bd22a99b1a4c2b4f18e83295b2d8685e8ea3b254949c2a12128f8ca8c296fd8ca3a8687d8ab4c8a94b8cbcc4f4aac567f13)
(k 7 12 0x4545ebc4f320278a943f63215af18584c95a5f2cc8f8aa1acd1e21da5aace2ae115323d0db1c248a82b65b438588123e12eb1093f48cc543f5672d25b290fd648c13a4fd3cd6745408fd0fd3b4cd5091959c251e8684aac44ca16ad15aa52d4858b538c55e313))
(br 103
(k 6 9 0xf327279909648c94787b18c3e96d3b1322a4551966839c55ea3ce134b21226ca121aad15a8f89b4c3d456c55322f5a242d1115b155aa12eb)
(br 133
(k 6 11 0xb3286aaa8c314ad399093ec6097a9b5182f8de9b1cd674b0e64650d24c809196aa5286a8ca796a5e9cd9a1e286a8c737092d4351589b7c52e321674baa8628bd0eed556a8c2face86eb)
(br 73
(k 6 12 0x64bf4993cd660993eafd3a78c4cff0738489d213293c53f0aa9e6b3409e31589b7c799ea4a473848ad07d3ed5abd1f6c57fb4c22a84ad42f612d395a2632566eb)
(k 7 13 0x4764679a26df226a9bac4351117b1da296b9096b0c9a2d4e121625ecacf38ab4c7ea7280a424e4c9948f90b386a02e1888f98492b3ce2a22a84a6c8ea02ff1e259c4e7e44491c34a9c543cd3654ce709167136f888a029d1672d425d644c4554b092fc509a22457eb12cc88a2a8490986af5a67f))))))
(br 159
(br 127
(k 7 14 0x324f146489913609aa44e23553ec88b1447626e90d528592344a13a562256fd608e95d8fd1fa42d139ca23550fd89a3a2eccf42e32a1176e911334d8266bed5a3a51134d8a7b1115d9197191d998f5454e90c9a0bf462a7b1189a3c889012b6425563a17a8326e32a32aa474554eb119592d19a505eb211d22d6ab1d2827dc5626f3)
(br 137
(br 121
(k 5 9 0x166f53a4d107ab3c474b0d05eabb96a3c4b51d67a742f4bb748968a576a3ae968aac476aae3)
(k 7 13 0x8e9929d1d288a3af12222cdfa2eccf7491119efd1665dba6a63e467ce47cb048ebf48eba44999e2aaad3a4c543c453a1f28ed0d11266fd3a5e27199c446be4459e25acf34c62b2434c7dc852d67ab53a4e4326468ebf41f4fb56c4442d7ae9789c67b1ea7c8f54e484ba49c99267bf66a19efd8e8629dabb33e228f09a88788a3a9d1925ebc4d61a262c4535475264e46f2745ebc616df))
(k 7 13 0x115424f3078a52f58a92984a2226e3b2b2228c8a1ab4df3cd012929e8d580d64515fb196691918b1122b0170859bf4a19661ecdf62c55ea314cf8ec8c4d99e484f51c27ac649692d7ad0c70a9e3863253c5ad0deb3915a3c62a1aac519aad908a30f66fbc4668a37ab56335516646543339be51c050f0b)))
(br 167
(br 111
(k 6 10 0x445092221ce127f1fa474e1888908c9969fa6b1928e9fe1b231262b4c94e50f130a59aa521da5ed15354a6120ad314e678a1a9f2aa8095a87908cd3852944e730b)
(br 101
(k 5 8 0x445c6a5caca5c8c4861642c7e8756ac8e3238c80b54f11e27c8acc06467529ae113a78b3e3b33)
(br 81
(k 6 9 0x1f63c6162d43fd6a15aff96b06428c82f536ff8eccc21b01969fa183011830d3ee664348ebf5a723)
(k 7 13 0x4450b52cbb2267c8d594a163563b331294e47fcb62642d23a587ea7313698f11e30b2428e96994c343d6523d6268ea3244c69ca61b390d184909629da4a42b4c9948ad316434d1297fa273986b0478a163ee32304af86b54858bb0f189ab61a1febb8483fd5a62944752f442cff56b3e3ae907fcd6261f72948e1a8c87c9d4508ff689e34d2f4689e2cf8ebf6667b))))
(br 175
(br 137
(k 6 8 0x7b37cf308aaeda66fcac1c329498c933dd642494a2246a832d5dd0c869f24a494c34f956886cd49abe47cd05fa4d529505d333)
(k 7 11 0x4789b7989cbf4d59ec542f6024885f9a75556992244c92b4f62b5470d0fd7a92d4e54b3adfe1aaf90bb7cbac34e52f58a8e32ed4b0bd25a3ead57649bae22253332ec66da488bac88a531506898b115dbe43ce2a88b8e132b1ea6a8b32bc6fbd5fa4648cb3462a86f91aa3ae8679c042cde64f5be3e686f58a93d50ceb3862233d3305868aad326667b0b0d1666cb28a1926b9eb7c6fd0e1b23))
(k 7 14 0x9083c5fa6acf4628c56a82969afb6095b4903bbf94d2f5827ed562a29ad53a474d563a3a5490c6499827e845ab4b574d562603b56c551d09ca9aad8a8e98ecf40e34fb1462ab62b491d2a485093556ce6ab1317e1fabf2c4c125a698b1a2982ad1dc34f61363ed5b0d16a62983211e269aab1d5191547426cad8ad25e733))))))))
(br 67
(br 179
(br 135
(br 153
(k 7 12 0x2d442a2a9cb0479ae4504e67098a1e250470cd4e6df3cc50b556a35486c2486b8582115a0829b066adf060d062af3355729f25237d724a49aa52fd3a6122a67899c730b58a90d60b7dc2bf22a335f23b50d60870d4c709a21858329929d21c666cd44a4f966c25fa22a185833515af96a8cd142d522a4559ae3129769aa2b4e18aae5e6af)
(br 145
(k 7 12 0x15ef91a30115b250ed40672c11254e5c298c444e462d062634662fd11a4f8b259876ce5822035316a5984fc7d5af192880a4ae116b318889eacc6096713167317e9133acb97499c4c47eb35663857e27caf4e91119afd71870afc92abe1a3b5391dae922a76c45727b0d11c2c55bd561a26498aab2cc5095aaf9482568288bb43856a768ada0c557245498bf5c6f3)
(br 143
(k 7 11 0x1090e14258a60a0ce30b998bcc399c61726096e261cde6ab10996892d05354e626719253b51522ae122a7c9c2cd79abc84876b06724c4eb15e5a8b9a09da7dce5aa10994d2d53928494b56abac5e93d629db09889311aa76ae4cd2bde6b3)
(k 7 12 0x4b43e6ba9c9bf3525a0b986b04f99cca42e5e637c59b561637cb33ce6219a708bd849ab0b928b3167310929fa7359c26534b07ecd4f9444a6344ed478e122b317990b1d279868c5623312172d5c91314192bcd5b1a6599fc9a9f28891579a4c4b53159c2daa049b563335126598e188c950b78819a8499e16b334c34c5590eb615ecd314b949bce533f))))
(br 153
(br 145
(k 7 12 0xc13f45f93e7b15a26cbf202949e2ad929d24c42757ef57e99c8a915698b94fbcc789c615a52c057286b2c5ea1680a1a2f4b56690b4550124b0d70844bc4c527279ad5ea40486a02e9202f3069af603395ca8c929ea3d5723cc71c043ce5271bf6323f4a34a4798cb2fdeae3272384f5565e6b98a8f5202cd28c3d94665c947a8a166bf61aaf)
(br 133
(k 6 9 0xc12b456ad451c64232ad3e4c1519bc5c492c05464648ca8dbf4b05ca7dbe3e484c5546fb115569156a9d23a45694dd62b492c05bebf)
(br 137
(k 5 8 0x9cb0592d31392e5422b56a0f6a0ab49cb45f61f339698fd3d469b547c8f97dab592af)
(br 143
(k 7 13 0xf13d54622a758afa34d538583193255f3528264c243543049ab56328d1e6334df6a9454349aa82d530b255e51c04609e21aa848f586abd92196519bf0d15a9c9e7155abe43e45162a7c9cc7c8a0ae62af3579011aa80a2a456834542546fb)
(k 7 12 0x1e7293e424aaf7cc346f8e93ccfd5787ed04d59f8d31d2af0d59a8b994a8c0ce69ae5aaf35285a9725699d9f191014e49f9be45ab66a2b53994929505e63e43f4e9448fd3a52a3a572172891447b1a27356cd42b572f3578a30ad7c8ad9a9e6af6682d5f294b2ce919a5a9415cbce1315)))))
(br 145
(br 117
(k 7 11 0x29afcb51a25ace42d45ab44bf338a6285472d12585896b452580839cb6229d056ce45ac4456c55f2454315472518a608c551b4602ab22a808b52f6227486499c29abd5a22a9cad4568d180af546f117a0ad92a8d43968b53a4a1c962b0d)
(br 105
(k 6 8 0x2031107a985470d0ce3d546f1139299e63cd39296623250d7a855ce626fd1fa3f4314b951ce45cbcdeb15)
(br 87
(k 7 11 0x1111970105747d5b3f19a44deb390f5809434961a3b4468f692af41f665aaa4aad18265a54868b9344e6b588cb40d14f4c6f16599a0f355aa4cd3c67efd1562b5e228cc11eaad16a46bcd722e50d1466595a79bd69628c86b2cf317286b36c715)
(k 7 11 0x3cc5cafc3f43a4ad5c9c3012983858a11a7694cad5cc55e6ab0b5454f185876a82a7b344365a8ab8431602869e2304cf7ecc4809e29c9fa8abd6de19a435729f0bd5c9412f59a314bd455c2314b97ac04fe2849d13a55b844ebd447e023d62a15b1585ae67ea3))))
(br 143
(br 111
(k 6 10 0x56a0c22af354cb6a58f31cdf6af2024065a10196a2b53418c11831579aac5e9114258a4fd1517262c25224fc3ae16335f32d1f31556a72314888fb9aae6020cd7dc55e6a3)
(br 117
(k 6 9 0x18255a3c6715e55c4c559e2608f96a9099e8c9192b51e2bd16ad588acc2aeb610185898a72b57cd346aa7280d04434d56097a0b34195b5521b395ac4696a3)
(k 7 13 0xf11aa0f956bfcf5a6cb509131275e24a54d96929172584d14c56a60d345ac46135505e9f27fd365a24b2d42683010f9988f97a85cbec305aa7cad5ff390d58590b8082e479b559afb8a90184cfc4d478c46265185cbede61e23e5118aab43b596b322a9695a12d7fa134d4a4a2a1311aa941808ff9ca8e96af)))
(br 137
(k 7 10 0xc19c8f14555a5322af3078d95159287dab42acfb9ace488b265aaf13996864bd4f942c968c992c467eeb0c94988e1adf6df0f194a9e25a919f8a93c52d1113f4f73f6482bdfe7b2828f2534f15eb792d3f4ce47cee72d3)
(k 7 12 0x1c6cb7c90160abc67b4ceb96c4424ce33cd5e304f31825ebf496b55a622296ad4cd355d71917e17eeb928df948f5122d1404344b5b7ab4346e216651bc55a80bac689415c529568ad80b7e5a2cc6097a479722b5016aa8c28c51a0e333105ab7d064996617a6898b1111988a443556a356321fe5cbee22ad0c588c05472d11922afb51ca67f0b))))))
(br 135
(br 145
(br 111
(k 6 9 0x24aaaa7a47ca6eb1254355ae12b6434a6b910d5c88694d9a20c5ca1b5b98a7c4366aa08b99e8b943662bf)
(k 7 12 0x454ed4348a9da86b0457932608c11c35da9866bc67f251da92a7a98c4455886abd9a21b5b98bf478a2a76830602e32630d19a0fa70ab592f1928ad22a92af4ed888bf2f476ae5d215ecd17f317e9eca78a794ce34f87e99b5526b0d19a6094256c953d141a7b8d5e27acd29f3159c6c27aaf2ce3618ae1558fd454505fb4f718709da234eda0c5572f3))
(br 159
(k 7 12 0x12579abca98b33d84f62276ace361671b355e67f0fd445e220288c96a622b536a8d54945b172d313535632324cd92abd1e24a98b55e649511172ed4043342cd6af19a86496ab388cf6369302b4d53b4b68f1f276c6e263b54d7995e0bd336363adaaf13cc566366abb475c45671f08f46d2621276a3ca7a1276c6d670b)
(br 165
(k 6 8 0x11b1671119af31667983b59ab38dce4505113fa17250b9c6c8f3987b23c2750b92b7d060bd84a3c1fe131b59cd42367f5986aa2ab9141629aaab2cde731)
(k 7 12 0xa6cc43ce5b411663b4cd274b9355e7390f99e86fbe4a0c6e5a15e5324ab31253e566cd24ae144e7244d2516a59c64495670b109504f1559663f85abaca5282889e2b349cf46a9be2ce363e626565191bf6f1bf2d70c7e6b531251bf2da087ea949cb04599ec5ca1a52b7e6a24ce31a6899272d1e688cf4628d338d13609f339172699c7310b944e723e50b2e4969fb119882a5db4116b119eace374f))))
(br 143
(br 159
(k 7 10 0x1e6404304a0b14a6f97586a9825cc05096faac649e24050b445d6b30c93c4aba186095a531ec648d12b4a6df91966282919f701445e6af1e617b014255626a7cc0480a722b56b0b969014450b8c84e53a8abe51117a668b97ac06464c445511569e635602b9202cd425f6a3)
(br 111
(k 7 12 0x869726895a509ce8a0b588d1547232723ce9a9a87cc550142682ab1015582ad933d5061212256cf53519a305063e55a2ae03418a90d42441c44ad32455c068a4d4f92b2294e1b8a82282e17cab47cb243e5463e5570196d4c2d4c93c44b456d161b23578969e28325a8ac8d462d4c118275a46384eb7cc3413af11472d9a93914a7acb683014255743)
(br 117
(k 7 10 0x1a33928c5591e22280a1341101a6a732d51d6c0a16498d5e3c44455ab551844592af2d896ad48093988a12c90bd51bc506080a1a53568f168abc4e8bd78a8e4643468c04146d180cd4aa8c1326125a93968be55743)
(k 7 10 0x283611e2648a35ad54649e3591095190957d7c3c4569e6b55185ab04609f35f5796c6f10919256ad5f22d66a1aa7698a56be682ab212509e25a9924247cd06be27c16aad39abc509e25aa8cb60feb31f2a33790d40509212404ada0be55753))))
(br 145
(br 159
(k 7 12 0x455e6759a619221afdbe0f956c5468c0414eaa494d1a1967110fd444a61fa76c4501a190159dbd5e570f3699be1197ea44c91258dc055e6b07ea44f38985fa443a56a6098af38a8913245998af3888a31024e9e29919b4113a8d95678c96027f0b9889d2759be599012b4df0f68dacd5e334b515aed17a8115a809ea9d1c25e8ad76ae5470b)
(br 167
(k 7 10 0x40478c44fd1e6496023043cab61a4345aa1b2d3c622af2027990d7eb4c3261a2be8a4345f93a4351957d15fa30486a7c85a1aad0af86b264213a5c8d1315e71115a4f89fb78bf0d6af64c365adf1da2b6162bcb3172668f29f17a3cab43f8b3b78b371b261a3cc64bd451b347893d66abdfa1727f1253faac152c52f4fea307d968a59e8fd0facda0abe031b)
(k 6 11 0xb588a8c768869ddbe431a6494ed8d876a4b1b236cb1a27da4a7b57827cc996c351515e2e53e455573d0af4881ed5f0d15efd64911134d1192fd4fd147c850abcab7ece5be6b15ee3)))
(br 141
(br 159
(k 7 12 0xc133d5a42d42a320276acc7c9094454179885926af2428c9152a622495f2a3222b356ad47c85308e9357885ab50159bc424d5e1fa84cd51159b241da62d05e617b2531437d2a62cf592182ed2b4f3212c97e892d060211356b24326123f4c940489ab682c57caac88a02a78f95a8f93f501a08f33d5dad3)
(br 167
(k 7 9 0x3246496cab262d30913cdda3cdfa334c580d0498a722acd38092d2722ce62d3a6876c4c495924c5a6fd18a66c0682f912d17a6ace5e23a5392b43165af35a89f2ccaf64c44988a32cc518b559c64868b37abc6730b)
(k 7 11 0x9f98bf464c250d40464833d5a7ad0e5a3146fb24b5989159c83b9126b38e82f906495ab5a190d4667221276b4c6fb2464ad6631121289889464ad8a8cfa582b526ab0df48bc4455134355ab511624d5e6fb268735)))
(br 137
(k 7 10 0x16f4e66ad3060c8464cb69edf11e356424e4f1968f90f95599278d964a3245c9aa42de2ad0fd9c8f9568ada08ed455e6ab4582d65a9ac2c9105724e6a2332d1ab2185ab4c96f88f1aa1d2b9354f64e51f350f647c45a73f)
(k 7 12 0x7dc945195e5557e7d8df2bde3214b45f8a37d9e22727da8c28e62df1ea08f41a8da25f8fb56d0c37ca37d87da8e622fc41b44173555a9f6ada1c465a0ed51a74b91068094356b546a8d51aadfaaafc2b501519012b68650dbf2d0b956bec6a9be0e15fd0cb356bc64208f59abcdf18266888cb48499b355e8f52d4ed2f5021da6f284fb5c9011115a942ad20c5c99afb6aa8e333f)))))))
(br 59
(br 135
(br 152
(k 6 11 0xe67887899a938dd8c4a4d59582d53e2d4eb2e55673172bb8db4c426562fc2d4e69f14abb8db8c4345fb56522ec6aaae3b130c53f4cd949c6334314e6ab12aa792168aee360e69f2adaaf3)
(br 117
(k 6 10 0x1295da172515521725a0849bc43351e62d2449c366a27c89aac939ec6c3543467a9cc7415ac955d06264749ea73114d5a71f27a1e325356224965216abb2aa62a4e6b2b)
(br 124
(k 7 13 0xad0ab4a4f3a4a7aa510d5882567ab1314b53e8cb2ad4a1fa7999649b1432d56bf0c54c90d65ad4e709062a1ab5498f30499455a734f8ad3cd76cd23a0e6ad2ed9a096a791f4ace7356293586b844f486cd45acac8688d264b5296922b466a54a53567b533985dc6cd56986acf5e6af28223ed1436721aaaf2fc5692a52aee7b13)
(br 96
(k 6 13 0x129252f304a96a4ad21aaa3e62cf62247d2da089ea4a52e1a9b2be5215e8d95c4d8f34f8d3bb9fc42b8e6b0918a212c5968f376a4a0e38dcd61ae11fa495da3b4a99626ac365313)
(br 82
(k 7 11 0x76ca4426163f63b2d29e8987ed265a58c15f1f8e8af70d4ce344e4b411e60d155c265224c628ab74d4c2ada2f38ecf47e8f18e9491432518b3d84850bc5012aa4954309a683564af1142fd093928719268f3167b091be32ce638d5e5dc06ef35)
(k 6 10 0xb9334e11c2669734f13a69a6c1aaa17991f4e4bb69abca093d8e86297a5db845db343150d55ae4424e14757e1431d5d90d256e126b09559cc4a90d4756a14481264d338e4a24aa14351f9aabe9a89))))))
(br 105
(br 137
(k 6 10 0xd52f455936b5308bd2ade216250bf577311ea5e90d6a8bd2d45a95a55bd63a88bac3b4b1272d5948429773d4e622215392ee82c10f14e55e272c13255625494a847aaad76f9)
(br 141
(br 124
(k 6 11 0x2fd2280bfc4ad6aaf17e3fceb6096223aff3ad6a23ab5579841d684a8479a3ac55595e1fe6a8c54ca7d6a7316a518849ea8eb14eb55a143557ef11422555e2d476a6680a85eabb)
(k 7 13 0x3fc51976b90ea92942264a1309e2234a15dabc176737a97221a809255dd14f51e709578f517262942f3405fe8909f398bb244b91cc308e678bfd433104fa143cd564d4ed4f9ce122631113139bf44c97a6ac05fec105aa8612435095c880ab48ead5fecf28250480a124764a42683813993d285251018e90d4266a9493588d542861280d050a132ad2e43aaf5e2eb))
(br 143
(k 7 10 0x5789b9885ecd5d6264ad354a6a82f37a8eb15a68cb5338ec04768d57a9338e8b54cdd70d18a7a94d1aa62bac569eaa1a090d13975c456a0bd75c44f53c5a221a8eab46288eae5eaf321ac199bfc64a3a74892af43989b42ad498b16224946297b2918a5a92986bfc50bb58309)
(k 6 9 0x18232460ab45e9622458256ce6530d141429e27e90d4c6731d0cf7887e97b350e63ad0b1d142798f97e8952e4c528583298484d9f33124a5abac2167a2f4b52e44f956c5a5c26232b))))
(br 120
(br 141
(br 85
(k 6 9 0x3fd0d0ea7f8d12d63a3f4f52d57731056aedfa2b5fea51fecf0b53463aeb132474ad14a56aee4a1c2ad5a91d3f5a2f9)
(k 7 12 0x1fe67a4c39a7c869fe19af956a8c9a901a0a9a7cabc17b011265e94aad518668cd1d5a2b914a68ad53e2d53521633602a53ac66be43fd0152866c7c435355ab8df35f5786696a894c485a946695a5abe5764713e0d17fa02a519af9578f92957619a496027fa9480cc466be5474b1135d82b5fef93ad466f0e6498af3d89d26439a7e6221ab9384ff679133fc5ab84af7c839a7dd6bf))
(br 137
(k 5 8 0x27662df0f24e97eeb1d6af0cd3d4759f2ad294f23aca59684aafc29aad5ebb)
(k 7 12 0x4cd110cd2f4a1294ad5d95e1774d1d5be1f2af3ae232b1d6578732bccf19a3355ef91394ce3a37d339abae1a3ac4c4eb5ea8c294e64bdd6bb14a75a3aaf80855bac0ab8e9aaeba1abc5ea8dff1f08ea5aa53acf95783a54a7324d7627caf15e96aec33642334f5948bb2f65aa3a58758cd435f2a3378a5384eb11f5a8a53ad7aa30df508f93ad5a96aed070b)))
(br 100
(br 153
(k 6 8 0xaf4250d17713116285766f0ff579010ad94bd61627c305368b1427a860ca64aaf848bb0c17fabe1b4b2123d460c36261fa4755a8b1fa60abdfebf)
(k 7 11 0x88a160a179d2c285827c9ce132b084a94c1a19e71f27266c4c6090d2571142c52983139684954150c4dfabb07095f111365f95f09958a59e6af8f83152584a9457be61621a7eafc7e8a186aee26df027cbb41c7e021ab2b1071f889292731d286a08af9c89d2be97250bb8f85a97683a1cb616156f914155bd6262fc42857c2e972512a5ec4424a9b5eb045eb7e12eb))
(br 95
(br 137
(k 6 8 0x15b3316a569eaeb0c13ad5a611824a511505d6850fd10648c266260826682f523b0d75b7c75929609294465a262752adfa7a8569eb1b15b213f5f2bb)
(k 7 12 0x15e56ca61a3a4569cc45a163b331be4b4df1c6af3ae221c6af172948734ebacdf84cac80a96212c133c4cd16ff0ab29bad0a1f2930e1609f29f0959c3334fbac24e3a558c1214fd2d53e3e52556b3ce61c23858b011115353319eb55c95e70c346795efd11d2c6627cbd5771b))
(br 90
(br 150
(k 7 13 0x22289ab44cdfe3561689c752b2163e5115691195d2c869fe146eb85a273907fa7e361f30d42c609f2ff51886b04659a2f95792b1ab1d2234b222868b985a27397598427d1d15665cae1247c4fcbe1a2971b23a2ad5a418832ad3f1f7f94b0a375a0e16730cb8489ac35d62b59e262991ea86b2c24c99909c2ad345f2cd0f986888a1aeb1a2f985b7c4445195af986886bacf91d6a30cd385f267ab616bb)
(br 165
(k 7 10 0x15af905698af93b64213a6abacf93d64b0b17215b1b7f82b53d8fa56d5495d7111d6908a32ee5e1fec1183390c19cbae3e2bc3055e4cab43fd8275a7c75aee662e4cd15ead2627caee370d0d18d866a8c85a0eaa2ac9b1cceb26a88abe5709)
(k 6 9 0xa5304eb17648556f90bb898bb8dc443363646e424e6228ebfc20e428dab63b48dc951d5288319a9924ae17c85e9c31d28a8dc95d70b076b0462a153e214cb8e857e369f4759b09)))
(br 85
(k 7 11 0x4754675c2475856bd47c94a60c84529eafd5dc4c3b5f218a737e85c97a629cc2e54a75a163a242a5304fd1fe70be4eb56831517311da4258a7e9aac118af979876be4609f298892c75134c54afd5dc6c8ea225d892c346091d7591d51c263e3f4ff1fead1a31d14a3fd823fccb7c99e79d2c2bca57e87aa849529470ab5f2bb8d84e516c115a8e8f59cbac52aee272d)
(k 7 13 0x28c759be1aa86bacdf2121ff4b8d9cd3e4344cbfc8fc2546c11d6459be236730e6eb37d3e4e4859ff1d404435aaeb30546b90eb294f9a5884a1a809e74b0f3848f337cad80a959a3cc89ce4df1337f880c7d2b84a275f2121ab2986d2d82af08dc050b8e88f8b9384cd3d6370142c70c348ea1686bac75c4cde47c569bf0b44d06bb))))))))
(br 135
(br 79
(k 7 12 0x29a758b33ae6b250cd96a6b490afa69d73d1a271cc43d9354953d42456c756612a56ad4c52e44cacce61e6b93c4e34d88d9e26aacdd71f1a62d511498989d7391d698cd4ea42cb5314d338d3216a76d8d31126eba685a97262a4c8ab8dc32b05aa4e5634c9b19a7e98a6aa24355a6bf988294c53565a8e8a590d04304b37e84eaccb96299b09085336123acb378ad67b3b)
(br 87
(br 43
(k 7 11 0x113226a9c943452216ab9498bf0e6791725067ab54a88aad45cbb51b5511a31889234f629452a54e64a4e34d9f46885e972933c81c71b66c249ebb51a495921f3392a5a68f17e4a8a634d1e2f48d4d8a539875af4b549ba465863478cb1093b51ab92b4893d856a343a4cb52a24529538a9f2953985eb4c78962b5060d4e4ac92123acc15a9da54c79ad4ed8aa35371f)
(k 7 10 0x2b5261ec588f69b1da5aa4cb21ec4494a7325244de271a6cfa0789f5624ca6c937485aba5015244ca12769214756b3d495663f0c919299424ed4785abad1574966226b311546a6c928b98a8b92b5aa7b1c2849ce3f5f))
(k 7 14 0x2c4a5b18a5212939da3c4ec933cd621094c57ab117ab9698e30a5608575e972d347a6c9e86356a4a849da44d0918a6abad32859c6424ed4986abad1b2620956698b4119b093b67b3b1d61ab3d2b6271f0c575c2cde2373d38c6694b3b0fd3045ab5478ca4f39ec4c698f16487890d6a1a7291d2b93c4de9b3facc4eeb6719254c4ad12570aa484a263c5d69d2261fa929f4e9a98cb3a4c19da6caebf)))
(br 105
(br 137
(k 7 12 0xbb60cb46abc4629db090bb608a0a62bb528a09aa92a633b2771d1772f1333959bf42e4b52bc3f682bb5292f0999dda5662651d1664e55f2975bd43f4c55285da644caa57e1fa424fd4be7a951fa47a945da7299598b33444ca249523d5ef9)
(br 141
(br 124
(k 6 9 0x25b317aaecb50ff7a895579312ed6ad11ea6a8995aafc5a8688d29f098a3532f51faa55d8ff54b142bd09928733ae627a84cbd602b3)
(k 7 11 0x1253d53b3fc3990b09212202f54264a1769ebf50940676b31ea2ce122949eace761ea68bf5010b339c255e0d15293544d253d18a5694a448d13d4eb1f7fd3424afd4067613e5556673848b9132ad2d5fecf2122948f24c29a7c295fa1ce12b39dcc4808b3848b317e59a7d0a23a6abfc5ec05e2eb))
(br 143
(k 7 10 0x1331ea5c95a68bc4345d7111aa3ae8225b4d304eb6889b9291d2bc2269a98982ff139578ad4fbae670124a28cb913eb32bc7fb065a314f5a085a9ea9f13e4755e50567534ace62cc59902222a0ad4e67fa7d0b09)
(k 7 10 0x9398cb415b3d62a632107d23c4fb15550f333d167ccf4294b53f4d545cc63b330f19ea621e673216123e4eb3146297a7ecc6232f056baccf78874982b917a5f93e3e55e730b92d5364fa16120d52d6629b1f2af2e45e9aa5abac5895e5a8b55cc26232b))))
(br 95
(br 137
(k 7 10 0x3fc6c41936eb0f122ad51828ad54b34d86a9f43ea343aa4499099569da893dabc3d682234b13e8f9628ad2a454cb63a1c6851f2a9648ad18271a143fcb9588992c55b1512f3f4f646ce37caa6aa8b1ea7c9fa2b456bd44c4fafd468f93d498a22751eb294a8c50fb1522a629daf90f13fce33ebf4a09f27f8b30f67d94bd532bb)
(br 141
(k 7 13 0xeb0d6ff19e7593e1fe8b0ad7c9fe9fa194c16a3fdfacf5495e0a22e498bfcf53a8c570c54202ad99bacf915a7eb3d3e731324bd16424849fb312127a9c3152122d4c52b5c2f94f88910246933153e55ee31310eb38682264ad92c55f23d44cabdfa13a4ac947595e998083858a9f1c69927a9555612b3)
(k 7 10 0x3c4d126a8e894a3aaf7e8eb0b571abdf31513638d5e3c5d7110b9275d638d5f090bb96a4225a7ea3a27a70a7c998aaee5e0749aa9b249313a8fd3547599e44ba5171d2aa1d536264e11d53e4f54915b43183314b47e95b5545c5666ff)))
(br 120
(br 65
(k 6 9 0x1ff1f1325e99a68c2ccf07faf45e9555ab3e3ea3075be62a88901444eb8f87ca567312d4a6868fbae161f2a9c7dfe0b14a95a52ca456b847f9623347d37a6626bb)
(br 55
(k 7 13 0xe13ac32c9f2ec2559ab38dbf45c9762eca31725ecd63e2e4a32ee3609f8d946b92f45e95abb3accf8ec0426dd616a2d4ad65a4c126b92d4a69f8d8992e449a3c456660a7337aab5764551f22a4dccc17a952e4ad298b565c6d46ff15a26c935a8e92b576334b11a2b51f2ad518f559c2c66992758a9166991157a89959ab57713)
(br 35
(k 6 11 0x111406363ae169f13e1cc2373568a4d5e15b1117a5aba576ff1460cd4c97b41234f922ab15d82cdd7014453e0d149c6d132263449a9d5258a9137cc7d5f5f)
(k 7 12 0x15a5ca7c598952b57644d1f57c941671f33cbb479013e5114f8a317647d668f328bb22a88a8caf469f45d8bd0ca899137aaed2a2ed5a0f95d9951f1ea4497132c4d669907c8d6bb6697a2ecaf7e91f808568ad759727aaec3e63eaf8aa26d113e59a262bcb38aa22b5))))
(br 100
(k 7 10 0x17657bfc8f89916675b86369f15a899137a92515f1f8089f2be222be135f026e671d7f8bb13659bae3e3ac29aec304d51c24cc95d6b3858cd2a4629ea7eaee2619ead15a33c7abe552cb1093d50a132f55d880b8447bd5522b456a4c224a270a7c506021273d84a559ab38d9bc22284c7c709330b33dd64f53147c888eb929eb0b1ea7ec4d7683)
(br 150
(br 65
(k 4 6 0x14385a8c7faec8fa16222953d48fab5fecf)
(k 7 12 0xb32bc49bfc4ad1f579d6888eb859fe9f0ff518952b55e444454cd5c9a3094f91b44cf55985e8959e71540a54959ea6895a47d468d22c1731584a4c7a95a68a2284a7c8f5f09b8fa5628c9f0fe49ace362e4b38984a966812748eae451b3612254c512a2656665bd43e59a7a9c2ad03ea8d9ed126e161156284fc552a2eca327d73612125062b3d13e254b932d46f50c13851a499164fab475a6dfe6f))
(k 7 11 0xb32bc0ad90abd26ff23e3ac3862ab38da7c1f27ac7e7224d5a23f111fe3d4d12b5f31519b092391b237114253f5f10b23eff518890e928dfeb92b57642d131f31b5984cc799831f8abfc3ce5e2e6662cccd8fc241823d5d71fa29ff0b172688f95693d2b5671b4f9bc898454eb8faedfe83)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [119] [131] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
