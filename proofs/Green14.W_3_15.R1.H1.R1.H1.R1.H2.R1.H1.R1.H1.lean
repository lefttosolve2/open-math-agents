import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1`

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

def rootR116 : Nat := 0x2000000000000000000000000101080000000000000000000000000
def rootB116 : Nat := 0xfe000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 130
(br 94
(br 117
(br 95
(k 8 13 0x1094693443d234ae1245ae445a0c43d0112b5cc252e6b88b5ba6c4cd0f4251b24a28691a6e1f3f4291d26e9fc043c67e9b925476870f45a9c46871235161871b3c49aa4e7342a7c43c3ea7ea213780a1ea714e9b1869f8d93324a4cd2353a6c2e53ec39f887a7f0127e97a7d16a92162869bc2cb718d2e5484ad2f87a3b434cde224631c3cd74d9254cca889f47687490b13c6861c6a229d2593d4ce619c91d449291d53d0c9fa6f0b49d069d28642492c6e8e48d0b9f9534fc80b0d259391d27e45c066ea3)
(k 9 16 0x10f4cc14d62c30ef2506551c5c4f90f5792e0c3a2abc3ca966a0c33b92f431fe8ba6f351624f93b2741cac2bc9d4188325c7712f2b998a886551a0e2f1309f2c66a106af2369f46bec4e87745d5e2128bd852e27c9715e25d3f35097618aec0516a913a54adc30c619dc97a1846abc9f116979a89793a0e562dc9722e2a4ee9304e9dd175792e838984b90146d843389aa34a94bcadf6b9034d46369491b26eb99a9235b89f09f4753a3cd0c89a5248d1d4a686424898839bae66a8d14309749c4e8e2e48150e1e1028d9f86f2729aa36e6a90f24a445ce51ab73b80e6c11ecf3674fd1709f42849946418834fd6e4e21e8b27427d3b3f13e79a19c4498f64f93f3788b0b29d4baa4378f2b72468d9433491d43c87a731726e24e1f1b236a8a872329a367a28a889e42167e2764e9aa0c404dea908340a028d0e63c91ab744a9c2350b50cb78789d10b5293a4fa0e4a106af1069f25e4f84f93b514688d5ba4e2e2e49b90b4d5729727c4490b41a76122468da344e8795b91b48d1b3d0f64593a2dce68953b5c4b61e20c45a5e6651c86c3e4a28e2767e51d3f41c94979e64bd254d68e87c26262cf3320250d83252af09143879e69987b4d61297037abc8b9c884a528d309764cd094bade5646c9fc8c94a4a496870f101a9939237298790f4048ea34839fc4d4e21c5da0297236ff2022157627cbb404833b891a0d4f3f0e64e892a0d0a405525450930576544a8c252f477d89292584c8c84a4a37925408a7496524961b0f14737c6dae9b))
(br 125
(k 9 14 0x1013fc234a961936202b945880b0c79c4c80ae6969711a23d5227c54c0536c72b27fa26405724ac44e024fde69741c89b1d3640552af091bfc21e7e63c4d363548f54aec51d3f4b95e30c47c4d8e25c47d25b1abc5c92d4d52361b1d3e2971f25e918c12be3f4511e63c4d76fd136458c707b88a5d7257911216af44c45891ac6a2ff41951465112e491a22ff7991f10632c1c3449b949aa4798f1315231d074dbfd773313745d8614f357993d4b517526022a440552ff1514953e444f3538a754b0cce14e4fb0c8093e9b63838895a891a9f1365451a26d530118ef35784f9e680ae44f52d808a779bfd1644c478c74d8f3632cc2555e4d94a588ff1373f51cde294f2875dc6c4da3213725638af31c8c8c320e16979592317297172af1377e93626e9346c6c3e91a4db1d3e1cc9fa6e4bd3753a2c53abca889b2e4ff11b379aa164bd338ca5c51e324d51ac779858a5c39a7c4386aa1e7e27d19a3acc4fa3c6aa8e23d2e638d51028d9ab4731e4a41a6d7709)
(br 121
(br 149
(k 8 13 0x1251662fa4a2956e2cc9b35c30ca559937258d9fc494d7499664d88db5cb31e29b2d849d0761a54d71e2b30d59c95278a6cde49d251fe5cadd06af186071184dec320d5e162c34784fc9c9aa34495264f88d1bd1ea911ab75cb1c232ff4194535c5cbfcde12aaf1ae9f0ff99a7e8da6cc20774dccc339af1b11ac7429521018ea173f4dd0731de28b13615e6b9095c9ecc327e2e6669b2485297285a0c99a6d6e2168f0b984cbcd70d7a5a7e2553aff2122a53352dfe2a48f20d866bcdd1697)
(k 9 15 0x1664dc3c9b8f64da5c23b373fe1e29420d4ac326e668b13e598974daec4ce321cc8cb0c45ae66e1254664e12ac31f65b4b2ee2649c47e6693d1447d1d99bfc8fbc423c834f8a35989f28e164cc849ff0f45cdda35d045bfe4615e30d771f48c4b95e5d98f1308f5496268c765a13625e172f29685cde121371f13741d164dc8e6610b9bc2422da253bfc5988d2a4f64f50745a16b92127892d7fa6e1e26c4794f44d3659d1c4bd1ec715122d1a43c6f4d966a7113518a73989f52972598b3545861cca52e4c345cdc2bc6f4d88d1bd16d78dd242bd7625d8630cb935868a8c9710b4b97677898528975ca172716e518b745bfc42d16c31871f24a5b90985c4d0620c30e4e6b46d0b23685a2c5190b4b9771f18e42d2e52ca8a4b1b42d4642d7713478859dc27d1d30cfe85cdca893d496126183fa95a32714ab7598b711f2712e6b1094953a25d1e7b2a246c6c236368b6b8af13948e8648e9e8b1e2bb2271b1e28588ebfc4588b8ebc51ab7236d711d48e868f896c2626974dcfc5d8bb93893a12798d88dcfc5c9af1f15e6b973273d845ae4609a30946844e8aaf35c45927689e2a508b78ae46089b68c265e4648ccbc4de9625e7e63c4c999771f0418d73711e63c4e9623d77270b33c91a35cb624f132aed747cde2b2a50633c91a9f2a66f1b6193f55c599072724e8db5c59868c9d094f9162950951cdc3c5864593784a5e1735))
(br 133
(k 9 14 0x4692346e028b4cc16e2be0f3341d14236ae4fd334ba0e1829752820d5e4b9ec688689832999a356f1d267130d1579391a3298788b4945fb4636d710e4ad0f5b9356b899cad0f2e443d574fe568344d2f09083ccd06073609e2a58e820e955794a839389b09b95a0e1249c2bc9b102a54192f332a66a91f09136d189858a0c43d0940a6c84a5c8d92540a95aebb2362c29d35ca52be2e514117348f2f152c7487b5d1627441a06122149b13f2530f0fe57c9d06a568acc418b334420da2a593841e2f3913f3e8691f5a2bb4062620e9b09b46adc23d8226de21a5a2a58e8b32fd2527f132268fa0c8ecde12a312e54834973550b94b85ca5d364fc8b519494e53f1d09728cd223e83a7ebb438f14fd142370d1098dd245dcfd0e25c9fa6ca3348b9425450f12e67e694fdf427ea3468848d7273078d945789453e27e9b2124fe8a9f27ea334d9646172950974a9742544adc45cca45d9aeb11385fa14a90b941a547212aaf27ca92ea1c6b84fcde123c4419aeb15ca366a23d1b035d2b949e52a4d87313934a5d1ec12664dd2993b445c8f212b3ccd4ba2892b2572934bc54ac3)
(k 9 13 0x9d26c428b154e4f2b14aa1881345fa344ed2966f4dc6c9489b868b34a50d9589b8daec23d4a296364fc2dd2d2e0e258a74959a230cd193895276367f143a5a36274f6af598811662048f41a54425629715340a36a55dc4c76a1e2964ce730f266835794b0fa2cce4836392713668c748b9a22a7394b517808b741c4d4626c8b25a938ed3461f130ed87a4f2b1a235ced1aed124a1e47442b5d171b599271ec9b256af096a73234cd364e4a949e56c70fd26ca9a493d4e62e26f5951428d0a7890154d242bca32a4df3924c6c4e58e1394db1e46136214f152a0e664ad390ef372023393f2323a2a6026b9bc27d0a7890154afe368b61810e9b91b0c5794a255da618b0cb44aa2745688d114ab7a49e495840c4c57cada22c49b1e2a5618434d54aabca510e63a6e66835dc1c4b91b8093f12e5458f334192d10db588d5ba37290778d82dc6d4f398790116e83080cb453ce6969fa669b14e8e93d27e475174f05b5391e5fc5e031b518d720ca318e4048335e966b2969f846c8d8e31d1d99a6c50d3741d061075894a83406468b0715385fa2e3a11654cf422d1a37ce49ea731711a26cbf54d260229c9b14a8b6bc6c136c72bece31c4b98e33ac47892ea5106af2a5172b6189b1a32310631c42a1d373304db0cd19184a937231165ba0e670714a2dd368db5c44906478832c48c986a54a85b8de451ae6396e5b4dcac478971bd362324d9a5da31cd725d862549716e9b68c4d76ff)))))
(br 104
(br 82
(br 135
(k 7 12 0x42c1cd6e53a0e8b085a2d6e2272946cff60a6c8e9132268d5b8949371061fd3743ac8a19dc8326e931d85aac2bcca2dcaf398b742e528d8a4c755611b292931d1522dd1620d5f3d7fb2c32e4a95a5e949534bd298591325ed77684da1491b5c95997271cc6bc6cab9e857a0c50ca4ab2424afaecde168d9fca190b2dca99ba2c14b576b2a4cde16730a1add163f95954aae3ab3)
(k 9 16 0xf3129476174b1860839bc7616af1f61378ec2d4644c9b93e95ac6fb1163ea266b84dd17298ec2d5f1512b61865c65f64bc95bfc8ca3b377981f4abc766f0b5188cbec9581deaf1d9bc2d5f090519948eaae163fc9bbcc44d6eaf0f39ba8e9623cff4292b30c20e32fb2467da5689bcd2e1372568384a26524a4ca63b0b11622d6220d5e59847a5d86fb8a891a3ac323a4756661bcc618b74de3a256831378eacd5f0b78cfc4dd8683846d548396f2b476164dd07256b17d8831fe8d08d39b043b88d2a66e20e0ec311d3fd06474ff46adde626f5522620e6e8bc7442d070711e4d906f35188eaac8ea564db0c24737458839587fb05360399d4691968a94c749bb0d96f311a1fe8b42562fb4b82a586ff12241952fb0aecad55418ab26e838ec2d5f33095c1d6644c7fd2c7fcad864fc4a4f13facc1628323ab39b8b18996c3fe1220d820c32dd07093052f2b79839b0420e79b04b746841cde3aa3041a7ce62bc8394883788954943f9473747b0c949291ccaf9b8afa681fca38495f378eace164ad370af9ba0c47a6f4d0af9bc74418732dc46b052ef323a4188ea568357bfd97270d726d8630df635d56156673ed961e7271357dc5c519620fe4dcfc4291b3561b5cb608b24e5e4f87727c3bbccd746893d663ac119623d46b1054d263a2bc4f9fdf66b8479fc6ba8c6ba2de6c39b8d720e6ba341ae4dd0c11ec328e2f3726ecbac937a4c76165246d2bc0fe6d93bcc8c9e64ae0e0de856bbb42a527798525526f8384fe6f5908f22c7f1ce6f4985c75671b))
(br 74
(k 9 15 0x8d9ede6ff11b131ea3b4fd129999068d7faac1b5e61ae8d51b0441dae3fc9f236d718232e4e8dbcd4e31d1b08dbed8e525197fa4425c7322e6e7f8aca232d6387729e36f354885a7c31cba911da3fd23330ff63a0c518fd4b636d755b0c3fd96558f332d0f0ab7f9af1b39841b2d0f1371b3f8f32ac79b0d8e2267d8d7619e73f19c13745246f579cb52e3cc87bd48da1eff45ac48f92b8590b0f29f8391f257270978fbcc1a65a8da8a97a7efb25a18f4d9392d3f68b07618839615458e204ab768ab7e91455c2c63a1e261ec93b0c44dfaab07b5087b55aa420cfa7eac5fe43c7fc8c48d4225a9abf5571b0b13f8ab7ec4c17481509570b6b9272526d1f493bb4618f64f89f2acba26cd241c89cd52358cb5eabb040926bb1faab8984fc6c27e3649e56c3256a592987929163334ad06bb838cb093a5683659334ad76690419f4fd5d92743cfd65ac4348ba4ad0644c41c1d76c37f89992d95a0c10e5d61a44a28c726e5a31c7358dfa24c34b0e369f23e1a52e4bd1f3fd0e514ff83aedf62048aaac2e86b9ccde6d094bc5061ae73378bb28c6f25283409f4a482669b976b2ab1be4a15620d02919abf616af)
(br 70
(k 9 14 0x1ae8b1aea313385a1e4fc24517331fe30ca36bc6d0f308619fe6bc6d0f428a332e4ebf15632c65a4ef33f88ec2c9bbcd46b71e63ce3608395bcd6e52cf13ed56c71e61562ad6f0b3ce3a14655b1e2606b48aac29d8ef323a3eb2dfe42c9b94f1b0ef63135ac8acc6df649c96c6e0e9f12e1ac7d6389e99c2fb1e3641d172b25a76889b1d1b3c66a4d5fef310b919fe31d1b1464dd161be370bacc7586a9196099bfde689a6d6e5644dadc3993320df70922e9b9f6c344c15d48ca66646499a37298ebfd5627c9196f1d2268ec1c52e364fc40d2d1b89b5c93a669f89f916839ba3644d8ef351b044b6264cd6d7f93d1fc96a36a36b82dd5225af351c4c4594954bfc4b491c6d46d73e92351d2b3cc6b93d7999727045b2cf39ec3c48dae2928148c1373f5192e4598eb779cb5ea27e4b46bc6e932319628c8b8588b11e39ca44fcd695916c779adc43d3309b79cfc8b46e5222d1ba4bfe3a3ed130a39b8a3558973ec7da56f37f8fb6391c89946136813fc93b1de74f1469ba361028b1864da5dfe28c97558f33ed8f230ab91a364de1635d3779891bcc837d9ce12b1)
(k 9 15 0x216bf2dc9396e85aec5f96e51987370ff3ec63c1d0b5d9233cd0b5ba0c475064888ed2ca35b9294b5455dc4c5790b4582dd8e835d8fb2168148d3e22c7d9fe6babc89a1e7f91ebb25a99a1e734d85dc1c94a3b0b085cdc35e4689cfd2741bcd46b11560ab5b9370f0b32ae26798b38da2a939fc971fe3fd0749d866b9275142863dcd62771565224cd277aaed42157131353dbfc5268a5c52218ef341eb2c35484fb0c7f9f665afc659e6b71962de2626d028692728b13226d78d846e5699dd493d15febb0f39387b7f83790ebb8986f18efb256ff25af361aa4faed0fa21eb32ecc39e8b330c9990b41a26bb86826e1e2b2d78dacc7f89f9391b3f89f4daec8d91b9391b4db0dda24eed27a869271fcc326ddaa11960739ec9c32d1b76cd5e64cd0f3b536a7608f31670b0ed4357663c4c31cf6ff0839fe91d14a20a232c6cc7ac873292ff1e6959598db1ddac35490f1ff2708f3fe7a7d04d6172719733a89170d18612efb848bb7fbf56285))))
(br 99
(br 125
(k 9 15 0x27cc3232b1142588b92c5fa85069a9d0a3fc5391b34d36c35489b2a44f8c3549f572ed0479f6326989b5082451e509134dcb552d51869991b1aa588d313162a6bfcf5369012843d837cfd86a90bb8c8de4193944da6b13e8489ec1226f8db0c488a988ae5da30cb10ff44cf558d4460a6c899860973a90ec35087b0bac38087b10ec3888ff0a71358aa461a262e60260829ae51358b4e5a2e41069f5cb0420e26b17ea54488899594aabd8244c4b5e6ff3d43e9223fd2379a9c7a87384a3d62272849397a98c48937131197fbcc9689b8989ccb5ea456128326e0de91c567e19d1b4266a26b152a2a9968339f4f546e72c35084dccc1a749a7a132b04ad658225c40caec32d07320d5e539234594224537291091531bb891b0ed48c56c33510634e9e7f88dd3d133fd3622f4f3fe0e7ace5728d22234ca947c54c8c69953111527e89ca449cb04b169d3d724dc8d9fb4703eac5fa2c6324656620c8ca4556123476986ad1d373923241bce261165590741d4455aa44ae5a08d83c8ca8c4e729b0ab26e73197f858c648cbb44ba72305a72d7a92b4dc7e9338ca5e129d)
(br 121
(k 9 16 0x4247a97261d2c8b1355c8b954c6c8496e1874b22d6224f4b22d72830c33fe3226a7fccd0f7a869cbc1a6609ea9a9ae972748c6991b1ba794b49c8b11a9ac6e6ea724e1ea61a8461aa5aa2e4f514b93a36c34a9da27f4f173373d51921252d1b92c9d3ab30a94267e1466b0464fa8358c94a70a12a65a4d51a13550a34b6c3a5847692a125a952744d5264d5868d8d83e8daa1186955dc4c3d9234591d34c8ea354e4dd2f619da1732317261c56670708b1f4c35887d5487d0fa8334c8b30c1ed2261aa41bd86699162c48d30d2522d06af4a8469f42356e1f49d3544d6128d57a0c465fe0f13b93541a355e8b2329a89727d520d641974ff1073546b0d422a4d347454858d35a67d1068e95d474fa22a78c75164d5862931d4d6128d27211a839388d22d6e5488eccc58c948b69a741067b1069f9393924e9aa7d1a5b97144552ed5c854b544589f8a193d3454cb5869511949e4a49e129d3b5672b)
(k 9 14 0xb31662733f539571313312b3989bd4424f5ad91b8f84a93a6915275234a4846a9c7d9ca06269b0ab898ab7a8499dc469624ea0d72162951ea9d11676a45662045c93960bd5094dcac406464063653c51c8c4888cce69f1b5389b26a1e5094daec4755642461a129b5dc8c61935559771b8f89d2348c9529509d848c176a6c28506354b74daec5485307acb5624fd527b46d2a0ab33a367711a835085c83acfd527b0e2238ed23447a59571b4db0e561ac831431b1174e85465a9cc5d1a11aa31525451b334aaacbb0ab14ca31571b4a833a36a9151558a99686728e72156778da3542c314616c4291ac38d89d0ce8da3556a711a15199a84a93e895274d52354e4e4530973a91aa327e2e4a12569ca3a8da5895235571b61a6e26ff04da7446a84a2a555e40450850a451b397f846a9c3051aa18e849d393ed4c9cc5c11b39a9c6c918832728d53a669b8991d48c284b924636a7123a5a568dc5c5cbb5662a495152b9162a10835cbb57625b012364be2739096ae6468b24e43e5e2549d24646e9e8d9ca9c4e62625652d172d117395cc5c899ea0b124e5695578c12a53615e4d88b58a543c6923c69a9ca34608b722d6288a7573336993934c9b2ec9c9fa4b5394d849d2b45153495dc8c41858b4c5894283458d30753b9a691172834d89b142835dccc5d92721450aa47ea550da287d4cc12280a548d54cb6920a94a9bcd329286838d7cde565a691a36721bd190952149137aa45653e566725663a8d9bc6c9c9392c51a2e4b11728d106378ea95057d352d4a91aa19388d2bcb16989b10aa13b424da62bc58cb4de951e24a9428d54cad8707)))
(br 134
(br 117
(br 78
(k 8 15 0x8335e17374ac5ba5a948b92c4b795c3c4d97e1dc49d627d12e8b41878982771969b8b14b96e8b8e878911549dc2e5262a4b14451f2717258a5c2c8de22d62b795ccc34c9f5c8d35f90e0ba34ab240d0c8787911304f109f5fd468e0d35142e6e17e6942dae2870f091cfde31d42d6e2e4b713ebf93c945888cac5062e4b708d5c93d53562831725b9628f9591d898b92bca92dc4793e49d06b1658c11e240adc5189f2dc8f3993f27f2741ac5af170b94685b8d2f111634b063a284a4a528107b20e4ec111da18cb91bc61e27e93a05ae2872728665c8d3ea7)
(k 9 15 0x14ebf2dcbb0d75793e14f232dd16b114e45c9b29c91a2e8b788bf2ec45c476b29ca533f85b0d4227c14f3f45e6a45e168b58853c9c6184fc9d4f3960a1428d86458c345c9f5792d2bc7d17e6594e26cea4dccb29d068b5884188335d5e559174f9a41ae6591f398b87761c758220c6b9071712e404d742a9c998a78787f106855088b9868360a0230c95c5de2771864d62e9f2869596e5384bcadfe16f2b252a7878f11d44d55653a0e6e13941cdccb16f2b8b878c5dae8b5c9194e461a329ca7c4fd449c82cce4fab10498a70f5392743d9632c8f95bc434ca323a535388dcdc2a9a72761c05528d0879bd964d855889394ad27137330971dc9ba392b26e7e2a44f9f4859ec457227c136a93a8a19dc29d1746a2d0645d3eb90651555228c971512aaa4eab722e938a93a88522e8b4192345d274fb0d424dd2b1364b89b10a8f54841cdd17330a141854a2c9f658a927c4b90a3ea2d1f171162a49eb4d0a107192369b36a9d62d51064f95212b93a8450ccd762570126e539196593745c96a5d2795a85864953315e538a740d1430d17578d35384fc5ca740bd582216a127e9b89bb0e8683081928cb8babc4de4a8bbc44793e4d4d38b8459a65794d2e6b84693f351e2a915ed33bcac28666619355262ef51434fd479294759e664ba6d720fb27197172ec65087c6d235391359e669b0468de419a7393e8832ee8b190979992725d864d42999647d362f2b1235398628e93aed2b9992d25a1cea3358bbd56295))
(br 133
(k 9 14 0x28c272775cb4c1a7394fd720af1de7f2b7a89b8699675948e9e5bcfe3a8b0a7b4c5994f69cfd727ac5c5d9a61064f9763aa84b12568ea367ec3078a022ccd39cd3d720b3a7cdd07047ae6b3178e89ac5cac81beb28d8e88d28aaca56022b28d4fcdc4f8698df599cc1d861cc8b116c326a1666f2ae72950b39b8ab2b2564deb39ca75af1b12b405524a93e2a49527d46166a1106162d3256831bd5e95059d666e28cb334c830a12c5666f9ca764a0af9ca0c5c97ed317e4e626a30e65f9a64fd061ea6bcd46bce4deb38b8bf15ecb2469aa7c54b542cccb57860b2c9f98269a3d061421435937ce41d5a6418df4583a5587271ea5c98625c618ab5ca3da6162f5458c312e47b4c5ca2c0dec31a7135896e13a47b4c3b8ab479368b5cce4ea12e5bcac6195f3718657c1c8bc4c4e8972bc3ec1d2b2708b5c9421173960841d175558bd50613a11af111eb1548b926d16b78e8c120ea1116b108b58b54959ea8984bcae4e1a68128b2383a557733)
(k 9 14 0x2549d2ec2566a46c6c29d2a5c832a55620b72bd0258b2c58acd3b270855396e60859aec5ccae4e204b91da53b05ea2cc2e5564d9dc59936872dc449564bd36a78988d24e5b8b3a8891a36b325691b2de29d0a765976c12368989b29d1791859a756eb16bc3c8e8bf6b88b4ac5784a93a76a7c769d572254ed6bc6d6613e51a572708b418a92be5733162235821d49f54876aa450a55462c4a11621aef14e5728d23a2c4f13a93ea94586f57c6d8649c28a9593ae426d62f504fa86461632741b0c549111f441a55721eb331871b25e6193e30d0b2750bb57643c4d92abb0bb9e8a745c548b15652ac39cc6c214af12ab112aa961cac2ed5e2c45daa58608f10a4eca5265bce410258d152abb5c845976b92725db05eb3369c1c4ba2622eaf65825e5604da552eb16bcfd86256c35d84b95f2b020c974ab0e56bb15e9b97e28caf0c357a550630c41a8cbb91854b0cbb09541abe56cb938a73b43b656bb0a1ce5294d92976c4c2c4b7a19230b145d0e2e4a53750d2353b2e1e15e304b120c5b98258964754ba6c87a3a28c5c8692e4b23aa5c41abe26ab055962445532b4582ad42af1375088ba356283a2d061564d92ea109526d2e2fc8f11ea19dd0745ac4eac309b5c83ea6d6249c83a6cb750847936d55492b26c55458a6d07074aaee66ff)))
(br 139
(br 74
(br 88
(k 8 15 0x89b4c2bcd737d444f8de4cd0651da654465cd42be6ad746db4598ff6187fc3d9632c899ae525ea814d4938d74cd0f9b8b3a99e2a5859f60839cc4c653d42366b2b07d1b47fa6e839cc65d608395c9c51d3595bac2e4d52ae731369d74578b96990f7a855c3dae1a659c2c57906cb9382e48f9a85c9aa8369cac3692b4dd071975d34599a625d869383ed2e32cab57841ae4ab69ce626197391062455665cd5fefd11b6b845bfd8622622d1e44cfd29bfd5622c41abc57b5d963fcc322c619ea9708d3f506af7d9371af130972357220e4f2b0de5846bbc66a93bd5d61170730d27256eb15695c4da72d)
(k 9 14 0x1ae4f9c49a84943e7227c9cb5c83b0a04879ae979aa4fc444651a9592b8788b2a6859bdae4f92b46506a1040a44808d395a961628c408fb42d3a6aabc6ab4e2643cf17a91324ecb24f2b1fa1432d83c6c4590f49d3a24a9d8dc2daeb30f1405394687ec6dae4d52b1394b6370759887abc96a722bdaea115293c459614f45cfc46883a45faaf096d3d5e83c6df622613e8395c9c2052e1f6f54ad3e1599bbc51b35759612574949420d5e285013c51a27cd77ecd425683a44378832aa8501a693a15e813c5fb3985895aac839060ce5f95a1eaf256b327297883976162adaa91014c5dae93aeb95a0ef1107a6c05a6b90d75194e578659a681294509a6939787abec95a32698b941bad3e172831227a9727510620d5e3d49151a0411e6da68d320d0f35dfaa5858d729a0d775cdc96c6eb2af0d79a8a9c2cff0a36b9d737ae8cb35c20cd79bbac75996ffa6a94a78759a75996865abc75a0e6a0eb34cbe4ae1e819cae51ac105c48dd65565d2e25c6467f869ae4969faabac9d46902ebfcab1564ba3e9a19445a36ff2ac419564ba3dfaa5489190eb4f9276bd4441a4e4add66bd749a90b3ac45a36d7a49072372bacc5420e5d1b495a6f59a688b2bcac86d52baebb390af46d27b08974e4d7a89272a4549d45193e419ae8daccb5420ea9126696bd44693eb92727e875cd4468db39b8a9407f41a7d7225ab93a8a69b435cca4b906fd5284dd064dd1b6ba941cc8b41ae51b59608d34ad0b46c8d9a683c56020839389f35e7e99d7425d1e12e49d06a57f88325d724cd574d24e54cb622c3))
(br 84
(k 9 14 0x2ce7e8d829a355efb1014e4e659c2c78a02d302e5a72b0da2cd5f2585c9c0af295671b25629636d38393926e9fa720d35c9f69ab715e2acb3235222345f9f5e359037acc37b2d621675978a02a585c7413ebf8d8b32fcb1559e21225ccd483c8c284918d8a15590b41ca15c90778d651a445aa2ac3ee3655b2c41de246e02b952b0c2ac5cb2c55972c34b8fd47496c1d461aab3202cb2ad5e35496ae5a71305b588a711abf8d831c6c46a4df6122bf142809e2b911e5fa271d2c5564b51d49c9aa5a9ca56808b14063b1b1162ace6475270f116448b121f514051aaf6593912ed511665a9450891a892b78895a3acb5892746e028d61bfc235f62929cb562644c236579114e91b69cf4ef2b5c8914ac9f16248a2695adc95ae51e14c8e93a9ba268923a359f6298399865d2a28d276b73d0b18ec654e11eb10da27c752c63ad513e2329f50919589194f537a8a344087550a2258a7596eb)
(br 64
(br 88
(k 8 12 0x1165308d8d9cc858fd8dacc958ea3f522d304fa573585c24197394d441c9617271254d6167dbd426669d752d9589715665abc1f4a683a8c96abad39cc4c4188394f1b5189ebf450a744647312214d7339a387317339b592b20c9c913a389ca3a569c9166a8d5591b49c93cac399165794628d07390e627afd41c3d96ff1f65090b46446ae5060859e88346889a8cfb3927d1e3d4234a69f6731924e356325b93948d1a69cf54e29a968a313a839ec9c4593e4190a4e51b3513e2948d9cc6596eb01fd278dacc4295ecb28d4a32c3ad06a33e8758738d87357aac8d98220c7357b2c65855508eb5ba8d1a49c8594642d5614c7d65ce4859466590b55c94599566588375cf53ad7)
(k 9 16 0x4fa1ef510b45946d70759aea3468cb146eb6aadc216856bacc166465065d1967d6a86ba2641aaccb46abc25c73878736b93e3b4859f50613d6b93d53baccb34c1aecb759a72f04b8e6eb65b546b8971cd970b5b885bd4a1a3293bfc8d91b85b5d7e272d3217274247d837ce52585abc85bd478a3220c6f27d2f7ea4e49c4186937ce616d759a749ca4e7e88335ea69793e21e99a4f3d1ae80cd451ce51a2c33921e99a726f858d3272eb075dc67a196eba6c8c3acd39e8eb9ca9aab4bc659a634efa5247e91335ebb39b589bc941beba928fb39ac8d7266cba6c2d6e49c44e72d31ae879f644da72f1fa69a7c879a64ae4e273613c6ba35c379a692ce5fa1135590637ce53b0b59a94658d74e6867e9a628caf29a9ca9c3ae4e35dfa699a6a63ac57b2c53b4e5e3ec8cbac849d6d34f8ab28c4193eeb1febf08375b5c43dfe2bc8ca7dd62729eabdaecb46835dfa1066bbf51ea50a3479966b90628cbf32c45a0cd79a8cb23c52a0e728d1964e5121af392732541a7616c110a49c55996fd34d4a4fd1b19675c9c2728b25d4afd34ea624c52bac4b95ecb1423f5f6b314ad3978a4c55394d5271f4a50fb52bf53e1f45590f116d711669ce54afd858b332c29dd7270a125dd6b70afa6c2c3e94e3ed2ed36a84188dcd52d093a7ce516fb13935e364ce262bd1b7d94d29b390e689a6641cd616ab10a21eab3990f4cd164b8831ea7318c8590d5ecb12644d2b9989cc2d3541bac898537d9065fa0e43d0115e83bc841abcab95b4d1ab9))
(br 89
(k 8 13 0x5c9aea10d77691d2469abf56249c58bf57285051a3c39a2c9ea15620ba8b2bc8ea1542d50a326a8b8a8af43ce608b419f73f13f41c9d1e21e7f10b87a2cd35c90b09185c3c2571d48b4d561ae6d4d5271624fb4c69bb49290f5c67a9a8d7a4962fd050d6539368fd42c48b4e931d8d92b41c4ad378ea9208b34eb31d4e4da3f47a9b66b0b78a94237431af510b18ec2cfe2447142d5e1232d69858b4c46da62c4a11be171d15e0d23a87758a45a7130d248942236859fd62d79c8d750cfd0d79cc2c2c572d34284253985d2c42e3ad31a685a120deb18e8912c5af1b0b734d0b489093d56288c3ce646c8da56d734c37a3b0b78895a3665b5c0de69cac1be9f259cc2e4e9d)
(br 79
(k 8 12 0x234d529488a746a848bac8b0f19aabc934685388d50c6c2350b50a3c7589ba6a8f85bc54ac312e35430c934d6368d4587d9e2f535c236735594649da6914eafc1b5354694a14aa73988523449ceb4191aa5478879da851da9aa355634d2721669a4ea5424106a585bd4d7196464d353bad3ac113a3d49d388a7699097e89ebac848cb75a76223ec4794e23d06eb11e3ad2718d3acb34d4ab109ca34fd6199646c0a6af46cd452449abe9efd7d85d2721969722e92a505d46cd6161862344ba752641cac23422a75073d42c1e32b46cd5d6b9)
(k 9 15 0x244850d75f906579568d0ba76830cbaab6a883236d70d78d9357f956c112246daebf23678956498cb41e461564fd1b6bd25fe256809aeff9ab0d1aa10ea3f50a1a47524cfa3f5152566ba02b8cf42569ebac42d6f1d16f4fb8ce45c6469c883ce54e590a735de21a6a71fe1656eab4888ab2d3942d434905395f714892b1ff3935d4235d8229c579572b35de23c6033546ae46588d6b9561a6695390b34d0921ef513d5263687bfc3c68651a16d75f8d3424f5196ff14e65bac1ce16d75b8ff3eceb29ed3125525395bc2d729d1f6759a60d77e9a6c10f17e8a6cad3969ae4d21e248adc35d9641b046b8b21e32b404d79aae51a2023f582cb053b04f15bbac5cb4e3a3c4d70ab5088ece51ec129a9c89cbc6923f66ab98590b26a85ae426a8d5ca6e2e426aa142bfe86830fd2929cb4d73071d612f2b3ae6a25e327e84754d99a7e9aa72832569785a3c8d919235d6cb09a96d378db5d86a51f68391e48c9abfcb75f8859f63eda6b926e8c8fb106cb9ebac3ae6e236a7a1841b0e0e20df648c6f1d49ea328365bfe7221423dd65b9a6a50ff32d4a6d1192dd0b0b7aeb4d4a7d0eb7893d2fccb7f9564b47fcf47fd74aba722bcd3a7997355ca342accb7f89775a765634c7f9ea699d6831a64f5d6a71febf1437fb2e1e1e25c94947c2c8394ed31a617e47d361632dd6b727a46ceb32e72a4bfe3ab1))))))
(br 89
(br 159
(k 9 15 0xb92ac24a7b8ca7416eb12053b090a53fb0c4e95626a2ee5b614ac579465dc6542ed02dca758c4e4a7685ba2c4a84294c8da2d4a2c551246f14ec94204b74ec245287b07b38d453a1fcb750bb5af0f137878b735e564dc4d9531b16f23a791d1274e92727c93c754a5b15e35d27476365da847889ba94b78e9ea0a52dc6dae8b0b749e3a13a9b23aa915e7a973276a9be4a24e1173724f1b368b92de3aa53543ba6e6b96e44c3fcdc3da848e9bc6ba0e4e9d848379ae950f15486f1525d50b549b91b6b89b9fc8f4ad1b93a958608b5c93a831ae25e95c557230e529b8d71af352a636a176bcc7a82bd4b37136b78e8f52e42c478a966e0ea37ac46a85d1bd4af15bc769e2fc0a5789b4b3c74fd4595e770af2e9fa87142285aa5754a67618fd3549b91e4de9a7e8a10cab18ea944588122c472be6e2971d5b87f1bd2b93a76130b08c912ed2ee2621430d52d50d348a127a854cbd5e9d1767ea36a53b913152c322c4eabe6e0a176aa4769fc5ca3646d4aaf14a849ea6a8fd3b5728b08d9ab135488f46d4a4b572d305c91f2d4a8674bd1b528b125489aa5aa2e5dabb438a5152c322c5284be27394eabc7a92f89b4d4efb)
(k 9 15 0x539db0712f799f641e264de16af11d44c85c24d797891a2650bb60ebb09cc4e5e272b785847696a73ee0ed31f67e9a6212fba38c313a8ec2452a1654bcc4e858cb53d549fafb9b84de169d08ed3d2f4da164dd2f7ea95ae4e4509631d0ded717289854a863aa714a3f572fb042a84a96a8809632d4a84d9531d3f54ac383c6c4b6864766e3d65e13aa12c42c54ab744c22c9d589e2f512a10aa11eaf12047aac53a26c2ae16f52373d52b5e4a44c3f455b4d4a4ec744593a69bd54e3f42065e42e6ea52464de169d8483da528121279896c1e26a176c3c5d95e84a5a254a57e8952445d9374be36a17684ac9c21276c6e6e21253a964e9f2365c89395eb921276c6d432f0d70a93fcde36236a593b0de634c2e5db1b0a52c4b9698bb1db47152a78dcbc2789f152c32c4fe13e80a955f377d8d324b272366b91b9b8f51ea0de69d3d6111ef552d764e6d1629b895295ae14b094964efd85cd4a39ae12d5cbb60e0d52129d35de67da0f4b578fb22a7ac1da61bd093b484bec30c61becfe57cdc147ba8daa176b5c6989eaa5861526f2266b8852a586a176c1e3605c94a6f8d85b169789bd3a0de9d102d557bcc699394ec2c4dd3d11e5cc754a3cd0b4ec2446c8da94fe0a18d9e2a53555ec39383c53a42d4ad71ea9385791696a54428933790b45a94949275892778a75af2525a9e8aec2c96a7b274ec24294b9a49ea6985cd0cb76bbb61f2b))
(br 84
(br 149
(k 9 19 0xcb26d5ef311e2dde6d32162bc2de7e9bc75e64dc3e893294ee3556f0f758b724c9fbcdfe0a6b92bcd33fc5c96ef3a7a2c1d616589aa2bc5fa451a0b7699d68f32c83a6c43d079e85d1d63ab90f18e89b32d62a50f1498489e2b9698eb162af65a345f84ba0e9b58875a4c6993649bc5729d09d0eb32d434d4b57232c4db4ceb58a54de3fceb294859fe465d69d1d6254bf7fa345c8f39b9ff1d4585f96eeb08eae5e68b26c4688f25c8b5c8a2ae56ed30ea409e28891d798972be16cb1a652aec3d87fafd1641d3616eeb17e8b2ed1eb13eccc17623da7278589fa362dda6b90ee5babc34d1e2bd97277984e91e4f9765fc9c2e94a4746d6a85c97f114e9dc4e9aab775c9403ec552f5d20e23602356232d5c89ec451b2922556223602356232d7f85f9dc579a64ea5dd6fb0ff2e8d312e69974ab13f2bca12ac97444baffa681760f591166992e41c972ec0455c44559feb19689bc6c23693c04b13788b26d2eff23aab0ce4592e1f622b923a3e936f15289b12a6d17425d072bc7fa4e839134fe3b712ea84564ba25c69c1d362175965bc41b495968ff5667b116a937077b3916b91074591b35437cdcff578d53fc93a0f1b33a8455893b2dfeb125a558eb49d723ac57c9dfe41cb5cb422e0e9bcf6370126e85a0e48d1b42c69c1d7226eeb24eff42d96f146b0c44cfa3fd7e21f395c87faec4b956c310746c559d48dac90721e83ce6e2b94891316e52576ff09f5d89719df627de612efb3cc83aed0fa4ae43cc45c1d7222c677f8bb20e678db0d4234d1330c83ae622ed)
(k 9 16 0x3ec29c48b0ee278c6c8b18630cda3c5fa1d67fa2621df6bb12f42d53a78eeb91763eca748889a447da26bba88bb3ce222e602c32e848bec3acff489b448bf562951e2379167d8fb4f8f1859013c4b9202cb618d30cb589bc32d5e34d1b58bec4b8ee25d964db0cda30c7fac485bc5faa50ff3ad2213e809e6cb57848a02eb5f8b126e899375f94e9115649dff011e63cd96f16192727b1b13775a1679bc4699d67891f42cfb44d5f015ca34899fe48d1346d722e45c91b4ddf614e5d1d5fe91618fb236ff44ea2ed1365f94e14f1b2ec4b91b2371d53b0dfe2869b9434de3b3315e0d35ba3c458fabf1014ba6e3a2fc45a6c475014594c80b4d734f07d1e2fd2868d8a54bc75365244766e5ca357ec3858c32e41a74f5c8469db1b619dc2dcbb8e9729b845adc69ae69e8f12e99a4a2e69e1aa8725d869b799254cc3ba6c87858c76662349b9188d5192546c92c3da63548d27c7f86f6ac7586a720246e7a4063a8c891a9c8eccc8793e3c63b254eafdd63fcab24a3fd8676a8430cd3a7ae47692e13ab77584e91a4bae446adda6294af24a76ae5562546ac94ed5d8f3222b92365da8586771a63b5255583ea4aa32ad6224aeb20248b4d6e0de871f5253b5768f16e46d1d618b16988ea328d275d6a711d1228ea1eb110ebb998d5172879286aa1c97618d52754e9b898972bc6ab4c26de6ff0d344d364794eeb13abf06abad133b83b6271b23cff11e4ab550ebb12d0c6299e7494e5424e6e22352d8084fa74ed13e3d8eaaccb622b90955d9fe6a925222b914237a22d5438ff35488ae52e1723b9fc29a5caf9b91b19c46ae4368a12451ad553b0df73f))
(br 79
(k 9 16 0x11b236f33ac61c1c425d62bde2d721e8d8fb758eb5f884bacf33ed5e13d84bac458b8c753d8491b76bcc41e2afb5c93f2bc4bbac9b88b83c6d868d1722ed864fc6a8af25d734b799070ab579075cc55f623a7697ec30c383bee368785fa5cd72366a9724197f2512e4b51ba3bec0fe7725d72c375d0c30e7e8d8af46de62051b3549d4fdd7191760bb30526a12fc837585c95f25083609624f5730901c506975cbb5e62fcbb2bc789aa5c93752bcc20d1e5fbad872705c93f57a0c5cbcc5593f78972c32e861a1e8d186f11154751ab921e9d9189511620d5e5d9f4609728d24e2128357a750212784b2c9b22c2e4a6bb1275c88e9b55d78b0d4b0b0479e2c35288127424a75c9d4a8f2ad821f4eb0fa9b1f69558b4c17278d658642447a2c5c9e22e4f1acb0d4a1275d96246d86951168488f46cacbc586a536909041ae586950d745a12136c13c586a57e8d72e44dd825cc245091b49d721723f0af5091b3c54a5c976b2c3468af2127aaec4257624e69a3c9b91b1b11b509371168db5cba46bc586a51da49e6e3b49bc25021db1f4dc84b5ca78db04186539e4952e915142419d5da4244252e4255f1513745a131b076b2d2e57c9d1ab9799272c420c2eae5869508f1825cb5d1623c93b2d861a71b49d4ea50f161865b0c95c25821239f8bf93b0d095ca35d6236c31eabb23646d1aaf043c6d764dc69a3c9bc6d86a5047a36a57593f4b5eab11618d8eb46caf2564b5ea974a8eb3f54a097455173f23eaf3ac206c31b46ae5f735)
(br 118
(k 6 8 0x4592e5092734d22a512f4088d9fe7f4652750aec459764b52e46841cf6bb30cfe46d0f0fe5dc1c96a5d360fe4b976a11064bc464eb9)
(br 150
(k 8 14 0x811a4939fe7b35493b0c6b8bb619a6ab12734d02348c1469aa3fd271068d2367f91ac161abc3f875a764e4d89b20278b4cd234daa18278ccc6b8ff80923788eb3fd828b202fb4689392e83c04c108d459762ee4e4ba851161ae44183f9ecde1ed2e0b97fa2c9193925dfec34683ba0e8b107419560fa7da043b8ceff46abc18d967d8834d9867f0f530e0e6baec3fd163fdf63fd8697a1899986ff186eb3ee6a32cbb1763f95e4bb0e4e0c383d14eb20f1349da6b1)
(k 9 15 0xbb3f85a2d4248a94206161fec31e30b52aec30c7f8eb9ba3449cdb0b52b043f9a627e971e4809e2d31a67d9d619e66c10cb87a2d1ab90bb3e87f2ec61a5c1f576679f8972ec8cbad82234859fe3fe1e770b946a5d1619cb91d6789aa6d0ee7d69ac442d4a1a56230cb19b893b0cb17f90b49cd36a885bc426c8334e168135469ae419d0619ccb3786769ac4fa1a4658ff589f47f9e23eceb21e93bfec620cd79b86ba2e16a50eb32cfa459f6b946abc858eb196459a70b478fb4cdfe22c404c185a5c93982d326e93bac9388b3052eff6187d89761bfc6b9d63d4d73acc34793323211c5593b0dfea15d8d31871117630d2f0110f20c4b9173346b042ee1624e85aec972e87f21e41cd78aa2d1aa10c14592e9b5c8878c399a5c7f9728b1fe30cd785aecd3558c335c839763ed0b4bccd0f1861067d5dc9c4d8c33f8835d88f6091622d2eeb097a79869389775b4d621d679883859f4b3a0efb1973703ea0cd3859d63adf7530f332e4e2c5a685834a0c6f34c41c2cba21f391d69c8f33ee9e1bd971546ae49b86b8cf15858d335e1eab1d687a4ed521e7d91199899c4450c9d86ff57d342169726c4d9d47d9364964e69a4d7234c0c6af19d066989b20ed33acdf331964d95669c94579d63d4ff3ad2efb097a79ea75907136977fa2d629d)))))))))))
(br 106
(br 125
(br 99
(br 127
(k 7 9 0x8c87a9fe5ab11865daa45151912e244cb2d54a6c54a8421335222ef2129fc650612f1911b3f90646d0f355d850c644d523092661e66a3bc43c4cb28e68396c448dc0536ad056cc535809333c48d9e335889358493b21e20c7356cc484a373509b22cc38dce632a7)
(k 9 14 0x56c544ea6b1904acb60f2322a12aad83bb45d93e3a89fa564cebaab4e93f12d3294e1a5073b1d55a0833bd132d5ec44569a634c509532d27e2a5358dab566264ad2a57613b192b4d32ecfa26a35a9c4451556a0c5495abb12a4693a4d55aab4885d86d1e55b350a19c9ef47177230bb968aed1d3a13a835e83ca1c7556c4537131762b5222b50739935455074d8bd1a6b111a8c9a60e6418839fa6e919aab5e64b425d369d08320536bd0a74d820ca79dd75a62266993b41a4443936399e66aad88c243c54e22ef142478c569a42515468ab2ce5a2327d0918aa347892e46d232d5088c9372323284cd44ac441034588a328d9354648d84a9d7a14f154648a92d8ccd44957a41e5b2322a2ce5b1722a8cbb41ee9b5e892a333f4adda194b317648a24175229596c4552c315620256a333f5391927e29d1715a18ab101a7a2c9fa8e27f2580a6e364652d83841d1953b0c3f94e495350ce87c652a4647f56aac54a32204ad9aace2e0ef4e88abbc8acd542b31de285099aab423c50ace2aa9798ab43c4896154c54988714e953197689a94e9112b43c8309b96a6a7959878a324acbb9a9c44fce23aa6d569508ca555626c41a1f1959a744655da283f879165369596841956910f64dd0e799aab4495362cd1e30d2e0ea9b12d3aa5556a988b341c440a74ad8c8b124b0f44c569669ac65e61472c5e22c49aab667190b126aad7b8a12c65b13948b31673f1434d5062555620d5af714398c3c19d4211639a3d6226a835684d55a7f59cb62ef5))
(br 94
(k 9 16 0x13f353bc203535253597880cf5357fa9c84a4a80909a48ff424cd9ad1c2e4cd59c5c15246a9d8621cc3152b917253b35261354a93acd5999c11159b353a24d5220c2229d66acc2a57266a4cce335093fc59c5ce70f226848cd3be221529f6184296c84a02734dbdc222a92b52642454c453e11177a0c879293bbc48d5391310b090752b4ca27507114dbac88a3283820cef3f152670b184bde5646d0707988ae425e9b88bac2349b9189b88c253e1ff1911953a369fc25e6222eb0a78cbfc1ce330987846a129f0a23fde248d1aa727e7ba6e028b0419872d8ba1e43e0215aeb30c99ae4cd17261c2c7599a6186d5caa44b42b4eb4575bbc1d6661de75969017ba6e220ea45ccc4187522c45a0e7e1072d87bfc3c67ec33363228a96a6ca2c2c85a5e95a1e998a712d535fe91a0e7f1915a2e537958b127f01918b18ccd612971d63ae1e26e120ad3cc4444c7920e7f0b09b18e7e4c5099a856c44f32f11f3385995a4fd36849947997d9d0e13f110935687919a674a8254f2c34fc64a927e9686f8da129ba39114243fd5a4ac641070956c2c8ca2280a129b4b92d4242a65a84d260ebb)
(br 119
(k 8 13 0x1a6445ee14ed3116971167b9194ea6e623dc9ca2a244ad53b4e264cd1b7f84889125d5a1068dd5469906f19ec444e93f06da6ce5164e52f1906e3f93d2b63645c78a326d0a7419f51628e9b29cad69c55d6b108b3dc8da75624cc8094f1b7f91540449602a12b59abf14a4643cd43156688aa9426219d42eda3a5b136984c93a76a951315a7991780b3636b32268d855ce51b8093f46c5f83cbddda12a7956d144a89f1ee9b1a6a925cdb2d888459ccf3123318368f29b798532cca7c8c14c9b4bbcd173f04dbb52256967798469db3912e53bcd173314f45a6e2fcad5394f2c7498bc6c51cca25d474d897958b14455aeb27225e56809115693153c3a9434779b4e2ab9)
(br 139
(k 9 14 0x116969cca19727aa0c508a996b0c5c99a2e5060639ca849522a8c92d7aa7c668a733aa5863fcbf17e4e50129906b92765c8f12859a80acd173f029d9abf2da92a6a96ae51611639b35564d41fe5ab91169ab35662c64fcd49293d4faa49e91a2449f9a92d1224f91b3d549cc5c97e599fd871b0b9458bf1eaab32cc60ff58afcb913ba98f510a58cc686ab1fe4c5eacb3989d9fe22deab113e569eab9419192b6aea9b312e43384ac64e63fb34a890b988671e28b25e96a62738cbd5670f08344c9487f22c9d92839ab66a4d65af55888b1314a52d4d562569cc80956cd5f8a90e69710b4a895c9552ab13b92a5a4a52d7aa2c96a5627d5a544256a3294b5ea835c89726aa50979aaac3f91a9a850cd5ea9f1254b68e9c92e4faa586f707aa0c0c695488734f865a2d061fd5b3527aa908f20d3a25b5345c656227c8d1564e52b458734f89f14e4f9b48d2b5073508b8aa4aa95c847a32a529c2466a8ca541ea8d22278a947aae66a8ca7c8aa4a29ccb9eaa586eb08b538ad29e7624af10a633c548da2a78cc566898ad1194a95a9f29dd629a2849596acc5691aa7116a7856c55d6975c89712aa50a6a911b488819ca02a7142244a754850c5525232465034d52a7d86d3)
(br 89
(k 8 12 0xea79a6c8490b5c8f366cdc549398ca9c44602455e687084a269b21644456c265e879f84dcb49fc651527f132a28c82054acd9ac268e213231372b83aec8389e0cd25ab954d1cce4244e99a4a60e9b10791a5ea9a48c319a538bb43c645c91322d9a14e676192f142ed4450ea91115d889ab49d0ee37b368e9b9f8ad2a2bb29c3355a3348b19a635d89f53cfc8ca2684843aec28552224958c99d9b471e62949f2b4ff379ac6c15a285db3589884cd636089a633543c6c19d2b3695b099792d4241b91520c8aab4fea529e95ae66e0a55dca419d4a4b5724dcae0e176ed11189a6c8a916929159d8ad89a9485a26f529a0da54c465ab99fb4c5385499c54a267711669a9d4a5c8224958c8895499c9b9fd9a254a12630b0955d917192264bdead30ad4662666aa50e4dc69c1e570f)
(k 9 15 0x83b4c97107458ce6989b21ed319b0b7b90f19a80c2d114bae47b956275a64dd0725af74587bbd50f444a6c64136ff8c8b926e232d4bac43ae32858f53ae1e44499a1f0b21e187298589b30c91bae33674b8334e31127e8d88325a534b8ff15649b3469a94cf19a38d31e32944469cb60ebb176619d641cf7222975c8459094b8ed8aae48d9d6c346846e0ebb10991bdd3614a51d2abb1d6618c34aa5e324242069b1910958bcc5d91561bb45893756c45a60c39bc549ba5f090ab212835c915173096182e8dab12221e68d8aae5173f12d88a322941e4dab98aa12bb036bc632888a513752942c38a93716256cbe12d30ad1631917256c465e0f3112b65dc64d38fbac2b6462c44d9a6ad88bdc569ee2b54a263155c8a72e4a14651161846a9c53ac4b92b5d62b6131b9aa7c3ad133cd1e34d4e1313ce4a9d2227f8f789cb53626c14e1609b9ca2e4622c98a5de612ef369c542b4c61955526636cb4a64b4ad69c457211eb913689911759dc4786312da3bccde13647c4cb969a1d7624676c9425d424d94f151365390229dda3fd0bb8c64539254b4da29de3116183ddd68f1a68392e7ba6c3acffa389b3fe0ebb0ee41d7622277698d33388c8958889b8acfc8aa22d34bb0c2ac3392eed8a88386d4bcb622b99584d8eb32ca71367a2269196ac43ac4b8653cd173f1e656b4c5691b318a8cd0ca69ab425c87998d336cb622b9032c54f11725399e7e155d605c94347439195393c3b93d9b9fc1e244d1aa1a38894f446c654e678d8538f319d43150f140c6436c45a6c323289822af35de7e6f2228c8779fb4d0e0ad8d9bc44d12d323678a5a8ca26771fe6194a4b57267a3aec898c327cad88bde6aa9))))))
(br 120
(br 139
(k 8 15 0x3357aef0cd3fddebf12a1eaaf2f50677854c74bd47845a02cd11640a457f0b17e778af08b5f95e52c744d57e4abd44d57e4ab3616ab044c6d9a2bd1b8389d93b8792b93d348d90f46ce65cc8953cfe5191b29f3f1530f45c742657a4e94a12b41a963aaf13a449214088b2254a13ab710a44a963a294a1225394ae6acd1274fe3a29b3187bd616b312d5f8b729c85afe3a29cb713720e3a83acd4a1dc9523ab341d5ed306b11e5fa2d1b2364197e116a547cadfe15257cac638a999a2cd30b396c6e0e2734d106478a10baab5f845a8439a65673514341a0e20d0211b3512f4d29a8ea2d1e4042666aa6c7566a585b0c6195e26abd518af30c13b1934d625ea0e560811ea9541ac49aa16bd8f89513551af4b77793723b194acf51deb704d5173752b0d1e23220c919a88913f4e6a6a5c663aff43d4eeb)
(br 97
(k 8 12 0x24231cd3958b314e598b3658d395c764e13659cae36f324e918bd8d91d50c27d7abf32e22f713652865a6f3526d195089b246a7638bf2029b075936998e8f3206322348511acd8da9d7a474798718e81de7ec795a6c465e619caf46c3dcfe3aa71357989ec863a0e23babe56cb54bfc3b8a54d866a857e4fc27ef78ea6c485e60ef218e8af95b2d524d466a3aaf29a2bc9599c418cea566841d9c579525754a4ccde3b3f0a5284998e99b275984ba7e7ba6cbf12320c8ea3657cdd274cacd7b0b24646d7a1772321627e36b30bb948a996af69211a9f08d57a9c20d0a9b0af46cd353845c8d0b59a6453aa426c8322e9a15e8366a941e65d9e9233d65a3d51a216af13e7993341a2d9aa19085788b59a644a58e5ec9697493a7d5ea115e459a61172115f4566a944f95ebd115a69119e8ff48d1196aa65707)
(br 83
(k 7 11 0x11d55c8c4fcb32f63b1b43c91891405a7071014757a05b5ec045fa45351555fc75de2472165bfc11f41c4441c644853f5493348d63266b77789e99c335de835ec75fe02869d2ca2d6f2111da186928e91aa6a194e7abd87bac23642588a511d87abd662bc8c8549ec8b8ebfd8e12157c1c75c3c8d8777591b4d93729a9aa348ea328345bfd7af3)
(br 146
(k 6 9 0x4fcc791850c75a647636484c718e3352aaf2363364eb379c042fc95b1c5094aef8e8475365fb4c909decb88bdc75a56176eb4197e49c2ddd67ac859614b1d335670f)
(br 153
(k 7 11 0x19aa55da6ccb19a7b8f53360e2edfebf0ff968cd2167fcad075da545d875adc83aec5dcad1e3cd2b47483aed3642c8ebdc9b3ad96a905b9530725683bcd0b4783de3b0b5f85252e5bc2c5d92e5bbfc959e64ae3af70f3458835dc1d36bd21e26dfe2a44db4c589524daee0ec720e1625bbadfe136eb1221169b9cadc7f8a366afc335464daf44b9365e87ba6c7ba8d7e1d66f17e8b0da4c5169b5bc7616ef)
(k 9 15 0x32cf334cbb10b518cb34c85a8d62ef1072bde641d76c710b5d877c6c475df0b5188f20e7ba6de6bd11d79857a85117b84b98f2b1e63bc79a6ca995c75fe23b6711d9fa5ebf05fc767e2fe5e7bd0c455224867280859cfd438ebbcb38979f8f320def2b2568a82fcf52e8fab109d3495e48adc1948959a963b3785895a0cbf2628e9ea26f1d79acc2756ea19ea234a995b2e1e48c6397af30a33ccd38ea22f707bac4b76591b197235d826d7a54c7463c65e6ff1233ce7e7b9a67791d1a72b2f51e2dc799bc23a80cfd6f230bd2c4ea809235da5d360cd7797aa334d7e0955d9e68704d86752cfe3ab705bcfcaf1663a335e73759c2c28a9692d4d89590c8d7642c2969323598a5c8de63d5a707a7a2c3dc8e8bd8fbce0207bcad962a4ef758cb27e9b79c75fe2863fe56cb23a9ebce1e0b3958b352ca429657152564fd375993f7782266eb35284daf5ff1d087acd4a4edff210bf2ce7e809210cb4bc7686958af2ecd315e699769fe1e3e22c3ca8cb3166d316665abe6e4ac294af9bc75ef3585849d1b1765ec7de701129698514cd94c85e70719679a530f26246e5a3acbb32c65936f390bfc3bc3d4dab32f6522ce2a0cd958bf2ce634d17b45908eb3d48d12ba2a62bd17a5d97ecd9ac2ed60d38e85ec75de31cbd79c04919235985997723699e7071de1df1d2fd962f4c779863c7d1d1531b20e658c74dc8d76ff0ff3357e2bcbb4a84d85792f2b1dd971d54851afdde28cf3136bb5e8f32ec3b8f593a6f1d59c2e9e99))))))
(br 105
(br 119
(k 8 13 0x86846d331d80a6c41c53c4522444ed10a4993241d113d8a13ac7536a9222404a721a88bb480a6536244485329b89ab43b5420a18eb1d362944dab41bd371d83a02b30568539463dc9c4c94f1b8ec05074890120e9d1074c8f741d431d4dafc26c2b5464dc7426e4b117b93349d1108b529371514e45516455371d83843c4c9c9338ea6c998ad0faa18b92328434d543e87d8ec654eeb86ac4445ee23a95a4c5392c999ec8a94e9b099a9f157992b48e3a8b839171622148b9d5431d12e5396288ab61a11108545497a7c7656456468b23e27f4f9193b938438ce398db3b28636a712e4ec83d2d1655c5e02b9)
(br 131
(k 9 14 0x11d056ca62a14a57a863a99236a715a136b18e84b4ad39a643695a9b91c248a8889e426e232d13252c76124a52d4a885a23331424d92d88896a6ca18eb0d532b084a2c80a6e4643c7a936ad94853cbd374c63a4252914b8abcd2313211699808ad2a4b7488a722d6209b3a9274f126c350c769245488ccc23a9323a9b54b0c1371556c2656c7096abd86145568af96a6496b0d762b48ea944a93aa71762eed61cd2b979472963a296a58589b91a65662cc57855619ea29c49b0e3aa114e9d0e623499579114dab58e21c96ae49b0872956648d1d4da648d936a727a2e49b2565a4acf346850a4e3ac3549091113cc6552850a94bb3d12a4c94230cb954cb43cd728a9528d0e6548737aa74919521b459994791754a4e89b30c2ea95431d45c845684b6468b5d88ec6d4e12d5da6c8e9231372f5daa495842c9d1b8ea85861372313656896a6d632f84857bd484ac44a48b87ae4a913623c9b3c95e54ab45a52d4d884a2d625695225ab93d52abb99c34848b72963a4244269631caf8aa0e5610715858a527a264a5989cc86a7a2863aa727a96a12264918eabe3622a96a9eb930c8093252c242852185854922b7242a5a5c751717)
(k 9 15 0x4844dd2b59a948889bd754d90ab429d7229aad84a222cc4888b5cafc20c8b2ad725355f2b8bc0491a4a285da15a899664bd4f3b63825e91a154e9988ed752747c59a15daa18688494e22cb314ec776cec8994f239085ba0c63acc3b96f231672f95bd495a2623a91b0cad246b9868b90b195a7c5c91f4dd630d13e12e831374ad2e775c88d2b51908b9ba32a544d4f1784bac2b4a11720faaf14d8bae425e1ac350a04508a15ca2c21a95c945353557c5d7249d869512a44d09475322e4af508af56ace024dd0f49c27ec311640ccd430d092cae1e285091429993acdeb0b26e47e0243d52087a2d7337061c050f4a93f1f908af15e25c8b52952c313f0911b49d2a12e955cc065640420d5b0914256816d1e4ecaf41ab6132b24e2b49bc76364ec4d66f1b8493787a9d8ef3056a3b33868ad21275ac424c9786ae48891d404ad868a963a3e6e1064251e405094dab4a910b42454c351eb7086bad094190d4dac44b88510645cee9786892c2d1712f0d4a84badc499567721a8f21286a6d16474a8a430d54ae65608d215564dae4b11175ba04214ee47936588ab28d86950475862357277558875b88ea84ad518ed4742ae3ab9478ed0773d91f1d4daa4106a3568ad2d88eaa4a5ab4d62849515a910a1619dd56132ad0758eaa536c7898b91369d20287a844f60230cb945c5c9595a26d624ac87a028122d430d21a52e228793b8b8ada2c9b918912129b95a7d7ef7)))
(br 135
(k 9 15 0x91aa4839583b55277898f513eb92dd7e1732b2fc495724ad9a495177aa54a985aac958578c709163addff2b4183b56e838983896f2b484908952661a8383890a7d7ebb12a7b87f96e2e454add165d90949cac16ea19292f84c4cee2225e8f558d0c869765ea643de868ca1725232216b9908b98690b5ec24466571741854c749b845a34a92de7b212870d0e64990719131469178cc2448e1a2de2ef553bac899165d89bc252541841c4d0715a7aa9d8e1ecbb0b92b52625577130b984c1c5e825d32bd31d5a4248b5ca0c499433d88cd0d161d6bd2e42057b1941845ae54217a2f526eb15e2a5723d58e7b26ea1a2d1aa790bcc3fc8ca5a92bd52a548b92dd631ee7ad0ca1a7a7abcc7a91327af3578a1bd57e9913d2fdfe29b194f5e62329d1e68d7aa9c8585ca85e72511d5354a4c8bf4ec26422c509045a85722869928494a355e1fd622856e1431d54bdc54a120e6af2a5322bc8b53bfe1a14b3fd5f19276b708ca06770b0a9988444e6a99e9517accc4f5fe938418a945bfea3230834c5ee12e2756e559cc528735ba2c90abdea11aaf08d579cc8c94229b014651a445193ca2c4e47757a0dff438bb2c9da268d91d247215092346c5461b3b08b5baa32b8488dc34334b988aa250cadda335312424cc2452932335432523a0a5a6c5e322864a11639c5e62f5859254c49295a7ac9ca923a7a91d3d51654466a3aa992854a85da42e133f0af1fc8ba1a162549d13a45a96321ea8b13793a16274a58cc24f214a7aa3aa714a669477ac94669eaed50c85e6b3)
(br 95
(k 9 14 0x19b17186971462e4aeb35173f132bb1564c95a4b89ac5c66cfd465dc24619463356622ca38bc6c51861a8d7a28c61a849959c9c4cd162c48149e1a2eca4a3a265772759bd4436aa61861ace4e21a8b11d1cd3e27c85a2e42e3aa145b0c49d1926e1226445a8586b38d92312d4095a2129b589330d1238492b76a7c76836909484e280a6d32b35dc1c658cb46d462564da1697202a317258aee1a32c30e2e95c2429666c8d0b51c845c94226f2b474aac861733033a860e53880a362f1b12e439234b51958aed1629c4dc044cd2e0d24cc7445c05470b12e25d1b5391d2168dc0546c35ebfc51845b35664cc27d73270b9a589993c049684ca8e4eff6584559aa311d335462e4cd455173f066a1b0723a48add162dc5b9231d0918e95a556c6cd242ff51cce160e68aa4e56ae456b344d99b1d22f071463355a16610a66d3d1651cde3b0b07324c8ea8d2229d3611d4f64649a2d722cc29e3a103498ba8d9b011176592723a4f6031704ccf6028e880a42cdaaa9d46ff8dbbc4051d779367f89b21a77ae486b3495a024249b0cd84cd53e77c8d5623a495de27f1d5ec8c3351677aac778bd9ba8e161431d404274c6274e64ecff418b916e9196c5c5587f22d62508a15c8b91dd2b96c3444494c75224444292f1d40572ef658a109ea3647011025588b50c5c55a025c90150c342362e9a8b92844d6028d27a9aa6e469f2024742049aa3647015189b937110f226b0146937234faf586f7)
(br 140
(k 9 16 0xa98ada5c5c61a4e14f3f9185ba844bac458ab62f0d14d4088badd3a1855a12e45d068b1069f58c242668e95b1727e2844bac6670d12b4e95a5dacdeb0b11b6684e62eb711d45ac5d6162475668b19a41a3aa315b1b08e99ab719a56a3a974d8bd16e5ec4ccd1631d2b547330a18e95a09d22d2e41ccd62eb85bbc90899a128363899abc8ea2e1631c89abc8ba4285884ced8e83598a91cc52a368b13341abc4f8a18eb1d864cc99c244a8c319b0952a17215dc1c09b29d7a29c57986cb54944519d661854b0caf65a067209d75916b7186a9196af958a911351b1c7587694e5151c855a11323aef5b91d61a8c3bd0b11b53d179cc4d461da8babd96273177588b24e8da7e95aa42347d8da56c76199c75889b1d46ad509090eac31861631f12b2b3bcce45d0956bac4793630d2abb4b857b2c48616c322e779095e84a97ac34b86187965c5cbd0ed658a73b626254cb61c855f4b1462f452a2c435424aabd873f09da593952e2e29ca161b1c52895768c7256bd84aec77822d630d848476969cac62e13d33642a522e25ccd90a1aa161bad06ff1ea12ebd848f52f4a5b091b14a5691b0998847552c32cc7fabcc7508eb2ae3fd4b2a66e8b212ab909454a9a381f5024aa864eaf212186a120dfec72662a5273aced7f84dac49b94b41af612979585191657b0c3b50963ab45e95e9b12757b2c2f5464586f52d5e296af30cf563a9c758848a77faf5460ef1347c9d916ff2670757822d02a7107579fe9d099abd0930ab58e830bd61841936c318e45a9dfe26cada9ccb84a5c3fe7a25c9392e8aabd4a52cc70c363c4deaa19088b31c4cd46458abc752f0b162236a715aed63bfddef3)
(br 145
(br 80
(k 8 14 0xb33ac1aceb5183366ac723aa909151bbd560b792b1c2764aa94dbdc4851d257257b8cd15b152428da671d0eb5b9ef2577c2c1174909b30e92c7186a98e84db1c53ae48b94eb710265a26958ea25c65a2cc741b0e42ff0b3095a2d8659a56520539863face3630dee30c61a6d8e186f746d17498e85ca2c9b18e474cd45acc5484da7dee1529b6389ea14a933454c7516c390c1c2cc4db1c46d868b83863863c6d218ea6c7692e45ae459b35de18e4ba6ca324299a0cad7f84193eb914e4b9163be2eb129292a6656adc50deac375c341367f3dc65a5c9f87794f1d41e367ba2d7209b51a047bbbd6e26c22aef26e3a66aad8e11d8da4ea527a3f916b911b92b356631c8390d85c6c5192f2727a9a9214dbdd8701)
(k 9 14 0x4ac8ea1a9091f4ae129b0b78f88688b90d3c96c7d094daecf71362428b53a2a8092b29c5cb2c5ea6e12f30bd26f217f899a42790ad5ccb43c8b196bd61a32c8697a9b17213e40ae5962c4bd17aad9bcd45c996b784bac1524ad72c33b84dd2b5ec244ab0d061575d8bd0dab980c8445ccc7aa027bb0c47d2b26a9fc057b094d9970b0ad26e6626c58a2d017982ddfe26c90ab61686ccc7ba1b17758eb202434ed3ca5a40516b965bbc335164a9667a84b56290c345b8a74593f097590b4d42dd064dcac3394628cb7638cd3b51d0ef2d54c4dee1168dc743ad3b252361171b5c8b92c5d70d17263845516b99f856a948bae637011135692d5c85ba6e4a0a988ae5daf777aac1064fc34859e715063a0d6e538799d69f5cc24968b92b62a45c44d36c784a46c208327d730d13e79906568ad2e6561d6b986c26a241c3dd278bbd430d3e6385ca7c56b1e6a28c51a0c9aa9c9a9457b09988ab1d629f1351af442e5689a0ec32121064fa958620cf320e84a7d7a10741ccc388cd89907095ba6c7f819d1654bfd86cb0eb32cada26c37f883b1ceb419071eaeb4f88386926e12bd79a9c61a122132b212f3458ef0f795a2d563ac45bcd4e4f83dd368b14e6589729d8667083a6ca745a0c75a7c41d3622d4e53612f340ae44c89728d4e768226779a5fe7aa8cab1094194e5bbacc2ad9091b0ef938ab8d8ef24e26e7e8daf546036a6e1683ae45cc6c27eb977c55174f17a56877a26f75584592eb965c5c86825e6a86a6cab5c85193f4dd3425cf74dcd57b0909b1370951a4e8d84ba4f354361649e0e41c9b4f5357bb0e028d))
(br 150
(k 9 15 0x16f2b4351165bdc88a1a26e3e0ad41adca99492e49599a6e56242a1a3e9b1064d89b54cad86ff11750cef888bb1df11222106f558c5e1a21a8ecdc26d7a334b98688b8898623cb78bcac30e1a2362f1f1175b8ad5cbbdfe196446573507faf63e9b06326cb99591765ade12eb11e4193677a2a2b44d55a4dcaccb84bcc16f178689b166cd2e42de2eeb778b3186c77985cb2c28c838bbac9ca2e4f906c322e197179ca562dc61b1ca98e876986a979c4dee2a4c718e3b65645ced8dacc768af24476c7463966cda49de0af99b3642f307b243515788b4d88ecae4e4bc90bcd1747552c38391713963c4c1e661b1c76bbe9254c744e54665866ccc41c5dd608d57a0d870d0c72a48e95aa3898b7758a5a0d9620e89996af798a597266a349b095798eaa961c85fea10ee899138b87747d13848eb7789b32c1de54ced971721a4348eaa596445df1b4ac3366a19a48cd52a2969c99ab72969c99b3563863a6c63a4448ae5de1898ba6b2b0ea4e88926921444cb1d54c4deeab)
(k 9 14 0x2a4c73dc15a58c75df1b19a80895abc8b15f15257271da45ced8ec6e0eb323623b1b57841ccd1b4592b28c95abc20e8390a2dfe44c4760f1b7bb0c2570d7b8549ef1d485fecb12e518a97b92145854c747bc86264744758e4751721838a319ac723a8b1864756727186f70b39e8b33be3b1b80bcc25d1b17254bdc41abd964049522d172a47f99aef518af15e1ee97106af86a044352e5192b2570157a544762e4049f9ee8386a2c8683ba5c83a2c4b9d63aa96184195aaf1463fc9c799254750d8095b1b59c2c8b929475ee0ad51bbe161de90831adc932429fb0d531d7f8c32dcef0935c9175b986750f745c95bfd0b5c83ea2d624ac4ae72ff13385a2ef557a0c8bab61aeb11386a2e1063bc5e120474ee8b22f015cc6c46e2eeb7785c8235072b578b93363620dd661c3465876bbe371121a0835792266a54509064895a2b59ac79a93507765912479431d54c4dee30c30d42eb46c17261c351e3d4894e44cdeb0d41a2c959d62b441a272b7ba0295256112958eecb17275a3ca18eaa48d9465297228c7ba0dd6ef09d2b48b8dace16ab)))))))))
(br 118
(br 125
(br 97
(k 9 15 0xa12a48c9fa3462a284a5909e4c12422a62228468bf42e57e284a6a98a8a52545e88f4a95c52a0e333f090c4427e6b159b9358f92d47c4a6332f2722a5664553f37a5897d54f34e45095225652871fa54a5c4e5027fa9c2a6221525d14e2b379fabc8c87ea228ca5e5e46454a1c9aa32979f854c45191522a4a168c568e152d14ae0ebb0f53a94a284a3cad378aa2248425e424ac95cde2aa14a9371474de2a88a0552d31fe1534b8f84b830a0c91669769512aa99f854af4958a99f8a99ba54428794ac862227323057a56726697654cb60e26c671569695e2acaf68a549a8951d48d9f853a34ceb925a2366a9192d8884d9468a25711acaa4428b946b062ac712997854a446894591a5e9f888469fa54b444fb1d1118f19838a919633ace26f71364653e26d762ec3699c57c1c285665793ef7688b92543fd2b191724acb45c92b3112b294958e232b323c8992a929dc4a942455251031944552870549fcd388cdc4f91546525548890f2531527715657952d11225d953194ab1c22a8ca4aa94886734c4690a5496d194fa9e7e14b1114e296333918ebb25ef39082848caa4e22a566670ff3725233c1c8c846ae5364f866a555610a4aaac6f23552c79582458e5daac48abc4b5660e648976ab2bd2acd15e4287966976bd0fe5d87fa6d8eb924a2c268bf6aa2269b34495968cd19a9120632254a72e51aa90a7548917b859a14539ee514b9a3aa45393f2334759b34ce3cd5e5da866b1b)
(br 79
(k 8 13 0x11b13a3ea7e34d4b11137568fb150790fa41d1b3aa862a2864b5533f1ee8da5aef888234799ac5d1b0ef3c89b0ef5d9d65b1103395e19d228d13f5da3657a86c21e4ad1de75272a4a358215246cbb77cb62315a7ae423da62adee3dd078d91148d1b1a63ca5b1f41d8e3053f2ec88a2ed322e46566f722e0d2c146890b04bd2ecf31b5291b2364acef96c4446c41b1cef8b895a6cef15f779e6221168da366b155ccc4468bb968c715e63cd45793550d8f2105cd44fe4b51a9abde2e13a4be42d315ac711e2ccaf4e98f3f13a27e9d5f830ab58ef78c84ae0ebb1724688f8ccfc2ae868c91ac70c7a3b4e2a15150c9431e8e284c111a4eb46a231da72d0c7a19531cc469a69d97c840f39c8e6b34e89cd4d43558ad63c661ef5)
(br 70
(k 9 14 0x1362269b688779a29126d563f46590640c548da6213645cc62aef1137b9398d89b87b4487868ced06568cb345264d89b1dead4bc854ac113305590c3dfe1564555277cad0f668d17aafc879e607fbcd96a512f79bd4083a9a561e255e6cd908204834ace50f2b62eaf1424d4244154453393579a06c3155489cbf52d08b96bd452539585022734345849d85531508b9f963578af8dcd62e3dc7bc4c568a74e47394c6c799633cc919e68b9f8609226691679a5e6645ca78dc55deb91431071546d5641c90a9c30a555a465352545698315578952bca708db46aa9aab49a854b452b1908795a79d94b19e7352a8b2ab4d3217f879abc39a6a919233890f50d0622a915386748c40a0d2aab66826e373515a8790741bf429e91b0845a6e622469b60c55723344e50614e6310fb8a0d9a25b0f68aac4b62e878b0a462ab90838ba1e184918c8958a8b890e5190ab5eac7)
(br 151
(k 8 14 0x83a42bb34cf71ee53c6c484ef345821171b5e8730fe46d0a4854939b4d664851b5d829c9b87b04bd12143da6b39da945555a9c8194a1599369516639a961e485e62ed0715a4857711a2abc98a6a839354962e878b322e5ed0c9b2aa45e5aa925aef88ae44994e4acf343d362228b21e88a4c88a6d724ad0f5f88ca424dc3cf35784ec64af25646542f71fa5563250c6c88a4250c3d6623d45222b946d76cd0ad3cd662b454a8e23294a6a9b56a5e66111465673f19b358d856bbca385756acda60974daf494a32b31294d966d1878952cc779668f14a244a5598f22373549452ca54277136205a24b5de9713f5e93f34d6668a1d77130af2b426d825fc3e422b417351465270f8b8af6891920e8ba428cabc4d62e0bea18cbdc2429d2e5361029d8cc3c0957b9b4af8c89d87b4d66f5)
(br 61
(br 169
(k 8 13 0x3dd4715a53bfc9fa3e5393b15aaf19aef47d8e1664b89b63ae44d9a6f51664b848952b30658da6d8ecda3c544b8bd2b58e5782549163d3cf723699d1d9a2bcf70ab488af4e93350d3b56b1dea2bc20d1b56b1dff19147242ada589f95b4b5784d567478d931050a4567291fa77952ad7bc4c26e5246dfa2e48b31c31cd17e952af8a8f722aaf2664ed5a25672c78cc1c31c8c952a78a88ac1c96a2ac75c9254852d0b67bca62650ca93f42cc9550c6521668578a8cb58e9b1662b58ed3091274ad63c65ea18e54c845f8ad2a4a763c65ff0f)
(k 9 15 0x87cb463ccd2b25a3367e95dac53d7243cf78991f4adeb290f58c8f58fa364fc698ab7bab62735266958d11debd254ca2a65a1eb0f17256c5519a68c729e77ae477c4cf59493f1731f9abcc8aa0e222c7998c720eb38d91ba7887a228a9114657a779114551963ccc4666b1b668b91294652ebd1297b92969a36b38987ba1eb334426cd38a8ad8cb1deb47077c4c214f363c6d0f94863a6cef53456cd6422fcaf2b632ff1de63a32838c7878699ef132323ce274f1728da273f9a831e66ad18f0f0a9668c7266a5c1d732b15e2a59a3bd72f38888acfca731cf71564b5191528c9a72163c3c3447eb1e2a8cc1e764451918f150d326b1b598f725d7b131664658ef517a12a27506ab29d8e226f743c9ac6d66cd2664cd116393315b35156598c74dcae36b9a3843ece4fd4e63c84274a92de4861e8dab58f197fd941de2b58f1543d1913f43e32ffa691321e8dcb487a372513f68a56778fd3bc4cd828da6ca915ad363c5434d7e44ccd5e8d346d663fc41966cd15af563c668e1e68b156c717a1dda29590f5987f8f31b43d8e9b115639fe89856b1deb1918e46d0f59bf421ead6391343d66d32365c83cd8f1b7f8d33de26ef948b315ac718e5493f69abc0fa975e89fb4d671304ac656612b334acbf54b3431d364b55231d3f46ddeb988831d5af513363b34ff19a5792b5c85cab52b63c543fcb9a5a7e252ad7b92969c4c10ead28e7ba46262b55e7f8c71cd721674766c6e6b77))
(br 52
(k 9 14 0xa710f44c43e5296d9da224b1b43d1517311958a2a9ea1ca43fcf34d90a6c639a224e2efd0f78b89725abb8983cd4a569729731c49a26bb8a9552c21cc2cd2a8bac865a2c439ceaa6515fa28bb4a6aa798dbbc3bd1546c4a91659a966228eef2ec90a5ab389863c55217ab4c2627aa74a50c746e8ecd598898e69b25687acc639fe830c743e9af35e8c745459c4c90bfc5998ef556c648c856c545cc447eaf414b1169ace7e18e59c545299a26d73111ea528bb7fc665615e31d37110955794a4c55b151ff1968898c4c5298268a631514a46cbb8992b46d2d5cc444e95a4cd1b52c65de43c568bb27ef38999b110a5778a7a96324dc8c5690f539ee3bcd39b88c99c8cbcd8f3b11b4d8ad7789527441926ad12e5da9632ff90d949c8ad236bb9887fa3650d8e9b14ad39091524a8aaccaf18e90ab4bb09db4d4390c3cca0bb60aa32912a6897b3114a578c74dc84f223634e1f2949444e62fd1662ecb92b440b05de254ad638a52bda315aa8182c74dae44c466a45de69acc31e1e2f495345fa69abe5a121578911bc8359a5412295579132bccd2569ca1ef559a740ea9b276aa928b3166832ed2abd08343e426884ba6c4fd2e43d5e835e91b4fc7bd1d2b2367b95e19da73911b909a30f59833d1d76a50bd25662255222cc5792e5da54c79083fd3b41926af18ebb1217fa269768ab63353)
(br 169
(k 9 17 0x284778eea5066972bf5494a8b09d25433a859a27437a2d721426709d899dc3ba0522226831166f0bb899134c5fa7752acc28683638ad1a295398f70e65d9dc22e627e9522a6766752833a442a4ce951ee3f62e8b5c8f7095399dc2fd520e6a7c6d6614f37dc4399fa814a99c19d223f441923194ab1d9a0ad428b94a922670953baee26ab0d343e2e46cd32ec7fa270f3b87f9731b43e0e0f5569cc83a1f3b0b7137b8f5166910953995220c7942a9443c9ac6d66cd236227297b892aa61eb933a4c3d4cd1062ad231563860a95a63fcb19fe89a4439873559a6ad8d913242a91397f866966498cd294e6679d86789c647ab4e1ea728650e1e49494a6b138d86095b1b43d4e46d0f83890d1456cc42459a334ad28aac569d429829b35564cd071fa058e9b18e4a60e0ceab24a2ecad909bd5224c24e8ad106f106675590745d26911761dd07419826589d2549333a05fa43d1722e6746da6af0c7559761666399a57c5446d5a5dc4e6a2ec2ecf748acc598b357a042ec4a9227b93a737a95e2846391b59a44244399c6e21ca559aab12a3e8ad2ed5e2749514e4e9c59abd0cb5784ba0d7a27283c6c9cbdd665da96320bb59a4431d2a102950f755a4566cd15a40856a5556b91822ed7a4c444c738d9ee912ed66a50bb409225147317713688810ee9159abdfa2ac39acc59956f7156c71226694a11eb955996971fe89aedde15ac72cc8b9764ed66a508159abda60ad8da9c7f9338fa5c8fa321d4cd47cff8db1c14ac129c9590889a5da229c975e89ca422e65aff4ed8f0f236878fd4a5154648ca2a6563c1d3657)
(k 8 12 0x11518f0f4648caf43ce4250d2b8cbfc579721e6a126e95a559a3d4ff8c8bd15ef312e579a67bab4514b99f9febb898bb26c2b68aaf15a5ebfc2ed321e52a2ed42cd8dcd42b4f3898a741d37132c78a8d30814e97a56b1e3225a909195ea2c4a95a538fd4654355b1e1f3b1562ccb0ae5162e48ca5e6619ab38d8254a59cacc465de59ab5ee2b50715aff3342062ab96386694a5cd3c871a3130ad63bfc68c1d772313210ead10e77aee26274ad1e695578812644da559a102c71032b102ef5c9210d3958659faccd11725dbbd4b11))))))))
(br 105
(k 9 14 0x52acd1d293130ad638915990d31c2ed42b33a850853a1c9b525830d08750acd0a2569ba7c97a7a95a6eb352c244ec4d94e5fd4c5b97f379087729c5396e9d1219da56ab5984ed7f2117e8105f9a45994642ad10e14f3b5f9765ba841dd422849d5f9364bc45ced4ec186853923510b729cb39dc84488339a4469365190ab453b058ef501525f8ea133363863a3e6e45c4e94256c34a5a7c61aa57e425170a514a9b8e9ea5253784c8d6618ef50b32b4464be5ba8450b05eb0d13e4d96e26d66136ab13ea16089f122b3136c7568831069bacd4b09958ab136812dc1371d54b0ca5a562048f1369d16532a32ad348a5cd52943c28696b48ad274a98cd1cf628452cf647a6c1ee962aca142952910fe4291ea58eace26f71378489bc455243d1f2122a56e61cde42424b711e9ba2254b0e5614927648cd48384ab4137479591f422a45070956cac276ad8487acde1ea763bcc569275d88eacc8eaa4ad296a51193d9350f72956847aaca2a6e3a122ab242ad60c4dee1771b1225d9822ee62a514a45c3990b1b2ed231d15a1ec6121522464a55d89b29c4d957472b452aed83137e84ee3646d23908973dd431d0515829b568979f577138688da1c9123a85256bf12e42922434fabb12f25e8ecee2e8989f4763628495a5e9749d76a526e12e79a28934d94a5353d454449213cd1493a5755888515356391d4d51959ced220eebb0fe4293648acd42ad08a89b9aa34755189b558b4a154e51432cd4a4a1a7d0f64f8f746a6c9ba1a8da1d421cc31e76509ec9f0e67509b8a91b4ec91039328c29b9aa34a2aaa695693d1473293795a3c3993e25ca4a3cb2ad28e47d1b3de7611e39944439965e9b28a2ac558d737a4a42a152b0612ef)
(br 135
(br 121
(k 8 13 0x12924a9488b8eae542b31165d8ff418b74a5372364766ea159cfc5c95a2b495839373d445c64849ea3d6a260d254e122b723b1959b1c2351659a4e4b525176214a559ca6260a192a449b0735b89d59a963a227290ea26d4b1d7f8458294738ea2d6f3708b5b976ff14e59b1dead10579ec12b293baee2631c18e4fbd49dd966e5b0ff31d5a31d5e7b1ea52a2d0611dada271b0f550d8e7b14a7aa868b5389d91737274c713a9dc6494a6e2bca533636a1598a3c4c235174323e4ed4789ca489c6c4b94789bfd3721)
(k 9 14 0x121172a908d1d5422a6a25b84bc8d40d244bd45830d1eaa4929495ee15e5252eff5bb44242969fcaf242857f9294b52f4baf4172ff9588ed0d4e4d8951164a91a54ae5ae24a7aafc5f8679590da193d2fc1374963d0e3aff0d14d952434a91ead146b5e4618297214a191a8110d5ca542856e1dc9b5caa48e88ea52ff5bb4626ab2121573d5263a7a88eaac426a694a1a9b6b83f6127a90d5263a8b2924a50d14ab950a6e0e22cb91424a5197bb342e5364349b4282e542a55ba330909b4ea1a16ea15c95663bd44095a194854c952484d14e837a2c2e4ee4d89d2e48145cbc4e972949ed4216e8b16e8c9ed56d79585b0892455e16d4b4e9ec4d92b16c9b9789b8e8af25e9daa69d1ea84ae492a3b0d115a4aaa52def293da842d82167e5bc74334919fa8e4a6967b7baae2627a9bc75131fa849114ec94a76993d8fd1124450aa98eb5c8c92f253133349ea4254c75ee4351d83a8636b318e1c56e0f65725c464f6c70992b4a17a92152add0621c971a220cd14dade2607b93cad7e1568db442e49ec6d665ec24255a2f517a425199581c4a9256a72b48c569524ac4e421eb214644aca44fd424cc75a2ff04c92aad2a6423d4549c6a22a49968c35ae49d2344cc7042b4491ace524748e9ea7963d2416e4dcb47963a3625e9b2de532b15227d825c84a9327b475060f54db04d113f513c842c7442c24b9246f550c360ebb))
(br 95
(k 9 12 0x1773305553ab965c9c3351d91bf42ee6627499ae45caee57090d74d85265a9da5854a2c4d91699a8d860a96b8a17ab444be2a336525cbbc35d098c84fc9c215024fc26470d109a291594a1a26ca927d234b5732b5dc1c11d54b5d460d75497aa323a8b0d11ae8b508d747553331424dd520eaa12c6a94bcad8645cef08151c9d962421df278686ba2c5694296bbe3b3316384883bbca9968d741e6648434526a12a64f2b1191825ca6d278681f4c64da85a254c41d171d54c8d76ff0669eb194251a29290a22a98e8429357ac2426cea42c453e4b51926e96a32d72128cb34569ea23a9d28442a7d9a132549acab6b89f13b1d4dc8d6621a8e9aea1136444ab26dae0f655d6c86a6e3aa90a94f8b91731d4586ba8a81152ff2e5362e4485118eaa557236183ac343d51b171212e4a145850ccddf1d212274a17f90d5ccad96f7)
(br 140
(br 121
(k 8 13 0x12114645b454a46c53bfd52c30a3778f73fda2b7053996ff90abc3d53a277073fd5241cef05395f4b2f8ef41e767b56b1c6196e2f477a0e7fd2d463bca39387fc855e0c390a94ad1225293ab309d295665b9862dcad7fb45ee1ea20f4b4ed5e9d107619fe84af4849273fd2a9a9ea8aab58e83166458ef24268b0c839358dacd4630cb713a4a4c2b324a3fe6aa97b91b3fc49ca97fc855e1a249ddf291df1b24225b65475deff5da847ba6632d2b3bca5c4c99a4f114e852861a95eed13be5235cc32971329684cd45bbd66e25495c258e1377bb4426f650ea5292ac33194b3b9172131caba4e15a6917a5d95a5724e3a9ee96ef061d35555464e7b8bd106b7152c3a5cadfe97)
(br 123
(k 8 14 0x1073bcd71a25e83fda2b72564d55abd4dc4c6689b91852952b789aac458d7a588f274408814893b4b8989129489b36564247aa132b46c9a89ad1cd71072ba992523735091a5ca4f64a49d8ec4d4235c612a4cd14a668a795daf1b2126b8ae4f9352a63b23071a58716682dc4e95a4a9ec9f4b0f5b892a08a7b1d66acd4892b0ce9135c1ee971d54c4d56b3068a945090695838bd1530d2ac55b1c63c8c4893f1b4d8a528454aac50c6d66344bd122b32a454aac2ad531d898b3113468ab0a5c4ee3353aaa4bd0a95589b51a95aec3106055a456675255422870d11a40c5cd11deb71ae35c7355906b34e8468ff9ca3b173449588eccdde3fda2b713968b0c2455641acd4acb)
(k 9 14 0x11b51976755095a4eacc4baf4274ab5997a28e2e15e5d595a2fd13346dae05dccd4acb19723052cec9db5d571b0a5a0cab5189d2ad2e4b4ab46d77137e84b89d2f5471314b4193526aa18dacc4e84bcccb352b2c5e89156841a054a1446b8fa52a0542bb84bbc2b58e5e852d7aa38989d2bcc72848693b77c6d661525e92ac715e6391628636d10a9998a18dc358623611e52ef09591c3430d8e51d4b2533377861a133386a0d7707091242ad6397a2bc5b8a5a0d7aa389866a0c4ec745492e9f95f13066a549a92a912b58f1b5584e9215292a106a568abd9607d50cac2568e2369fa566b1325628ea5c8452d2b2d898812945694a4a9a6461479593577a86376524612b2189857a544862695ab495927778cb35e42a54192d19b350ca244ea4a845c8449906ef528fc24f2b4abd5435308332e4689c75760af68c9c26d2e2a4bd122954fd4632d4b4fd1629c9563907106d75dc8c1e45ecb52e579471aea30f62a556972ee7f131425295214a54cfd2e334a9638a52a435e7e93a85772b045b454a35d521a2a52544d9aea9558d112b48976951ae549762559b3550c6d86ff)))
(br 145
(br 70
(k 8 12 0x23a9a972f70ef46c8993ef74d87ba6c83a2a84a2d7222a4ae128394e8b63bcc538539df1b20e77a6d5a1a3071a31311b938ad7f94b89bbc3dda26393144dde9b60a8c2e48998e46d72fd7783b94e8b1df1b0d7ab93f33a5c26d2e2b4595a31d3bb04426aa95909b28ef20c48a9c8da863aa6e3ac77f82a2837fcac9b09b98bbcd70ce51c4deeab24e869e623aa37f8869ff1b49c2728ec9dfa86a5d72cb0cb2429524f0d11d4b91b5387ea5d56d108b46cee46d4e46daea9046e72b94d9432871b53b1dfe3fd091362a557137b8a31528b23b1b24e8dc352b236458b94db1e0ec3)
(k 9 14 0x9b34a3a20c7fab57aa309b7b88b0d7ab8c751a6dfec307ec4ca7aae9b12d42536d77faec1274fa3a86ae5decb196445de2a532242689095ea6cef34849d3529295a6a9b5e98f09978989ae93c446b997094f85ca7c7fb44c7172ef2a63af31164f8ef5182151577ab4a527d3627c9a907549de8b0f34b9ee9b5c851a3aff13e4bae59621cef20e41c84b5ea64363aa32121366bca5094760f1b0d79489b8e94b54c4dc76264d612f759884bcc848b910309959a246d274261b0712119b354088324ecb26c84b5ea6136d12a63aff5d8938b31770d4d82ee370d54c1c5995244d36f71764a9352566f4590d1eed14d84597685254810f74d9d552ff61a845d853a2c14a3f4ea97608d75db44a90992748510650e92754d94353b1c2861a3354326cfd4a89b3f5a22558e0851a2509d63a7712e63a6c90842c763696b5d52c37f83b98efd1ae46dfa5711b5ca7c35e3626c9163c75de44c6bc2477c442cd9a9884ddfab3849ae89d4c63850cd49abf56644d11779212851154c74958cd4d4fd598b977877c6d366ba7c598b335d139a9134d9137e8ff13d495af111471354b0deeab))
(br 150
(k 9 14 0x2e6132b1ae475de95bfc26d2b7fb0c30432ae6122dcb97bb2c549de8a85bcdccb17a60bbe124dc186c7548cd49c9b5bcae22f313625e2de969b778275365cbbe3a1ee9b186a90ff4dade5632dae1de4daf4af0ea4aaa45e846bd5a277adde609b7faf44fde626dfe95172194752da42ef5dc4c5da562eda25989bbcc28d6e266cb5c8a9c4d661f43b90258572751354be26655dbbe12172ef3ccc32cc4d96e598c30659aacdae2a494acde60eab32a63b137b85dc4c8989507f32903135d91d30cf30fabba4b441528b6191b59945106b946d772b45c3dca3899292dde613e8ec6d661948f12ab90f62b8cd47875255724710247a0d76ef8387795228c972a537130ef6096ef31174594b49dde4ab2c7a92a1d49554b0c1eb214a9524ad0746c3364313121328eb1d77aedfea10a912ad17e88e89a9d53b4c4d16bc6c35d4652d2e25577130bb958a32ee27097791d1968e9af3313a5c99b2b098bbdae3be231b0a948972668a91225cbbe3a26a9513a5cbbc254ee14ca33aaa5af137b84852a77c6c548972eddf132963bc77ae6364ac54b5e268d18e2429d285de44d531d1ae6385522675549212566b977134ab0dfeab)
(k 8 12 0x23b272272112f0946c8e93e5cbdc8491d4252e7ba0c849095ca2c2e43ce6a51535475df0921a8a8a93be3b078d9092129a9532b12b9a8a98ec4c869139aa3b1b7bacc0935c96e59c25de485357988e95f277f877a1ab91a286abc4d6128eacdeecb045c25e610665abc9094310aa98ea2dfe2368b8391346d4323665c9c237352268da868522d667113e20c9f57921475168d26a3592510b1d45aa5eec32123455e04d4e6fd6b839a7e123f44557263915215662e452891aaacce7098ec6dde060ccd3f4b92157c4c183334fd2e579971d21a68a861af2154b0dfe15265ccc152b98693584cac5c8a96b86baa5862a4ef8891d11d49967357ec6c46a6a12e8d4a8fd1864d63a7f5991d0a1236373554c4deeab))))))))
(br 94
(br 125
(br 154
(br 93
(k 7 11 0x1092bc8c84da06174518652ca48590b4abc48d841c443c9013288378c2e7e1e65e4a4f1109859fe6728a255e32fb3a1c15f454a829d4d362bcc3102a5948cd30d1e29433632888a533616957891330cb142c5898614e17777fa5c4450247833acc878d9e246cf14f92d3c513465090e243c6d863c5311ff0958d1c438994d93e3fd09588464f258a542aa128da6d86c7)
(br 75
(k 8 13 0x4042e62693085569e69b1097994b4b602c311342572578b92027375846ab44292146ae5264244bc8d90ab4254af5c8892161301266484f14267ef34d8485114aa7c7883bd2d3f9094b4fe12f31724ac0586490eb5689b136ad898af2c5064c456c260220279a12144ce8d1e57214ec31113c9012c612b9429450f3310672484dc0475936f12c8f2b94ad444a9722949b22eb115e5c955529370b418b94f846c8d1129621323136839fc2c5790b2357242d4b178089b2bcb3a22b927e9bc2446bfde68b0ad4188315a589cdfe22e516227375913111465133dd5b45117314d8a58f19fcc454d158613647ac4418c74d93748488cbc97c8c58c64e6ad84861a6cad21278b4420cae8593f61a3d4a751864648ca430b51d063c49b9724ac46560b985c845cc244de1661c45e6cd)
(k 9 15 0xf3212ad2129f3343cd72619fe51e121e6b914ec33fd523cd9a4f2122cd727f986126b93fc4954ec354852a4ca70a525519a3acd9a6721229dfe1fe9bbcc5290e2e66e8ba7e3642cff0f1528531e32320d729f14a7f8850a691aa5722e52311a4f94b1778c049bbce7e8b1365395280909111aac6ca9568b92228bbc48baaa51de31b4f820d4e2b5471e3014d88dbc53e8514e2b478c053646d3ea90f14fa028b9f89f12f888a74de3755027e227946d094282ac444fa4b1b54d1c9e45c53a2ef1093569474054e222f14fa14cd33bac7594a2953e424a53c6021d64dab44253e2cd5a7904dab62680a128d186f14282fe36eb30c47a95522cc599e32b66bdc45d3315af71ee9b3283ce234511ab94a90b3f54a3fd371072b1117b8d19b9728da7c6893745e421cc7b2163da0e22ad286979727fc044bd4ef3a58ad186f307356a34569940ca29c051ab9549373fc469072b3cd9a4dc1e4834aa7c46e6e12a932cc838b9ef2b23e294652542352a538bc048f92f53bcde2af19a5782352af32c4a71729f4581e45553bfd0913e27c8d56ae44693e2352aaf11953b3506404ad28683266399067b0af465094186156a349f4d84199aaf2a4aa9128c88dd1c8da133779a02a708541a02195529b0af4250645d194251a2144c632953ca7d86c7)))
(br 146
(k 9 14 0x931deb30a72ccc33385396628f534d98701136bb8dc8c878bb8cca431e9aa38a3a6c8dbbd19b288cd1d86f313f88a2e8793f31d29113177e85393e4ebac84b1dde2ec9ba2eaf09d66a125cc3e16204731239f8cd87a748715e4a5119fa1ea71724e90f39d1c4fe462865315e4ea5a7b88b1d362528babc94929a3aec4ea530f095a28fa8499ac78ca0c3348bae67e159524e7474a461c5e3628e9d08b45ce649ae5091364453a39b361e27448d3e548752048f2153649ae480b344fb0dee13b110429cd3eef10191873276229b09d88aa5d6bf1322ed4a54821347a9aed1b3dcc74d887952c718eef7983054a57bf4ef16261aa62e1518dd1d372322328fa3b1c459763dc5dc6d662ec3acef1b11b80bdcc74dc8c2761e9b9ef0bb292b1265995e1ccf74dc3c9f913b3a8ebb9493f126599164d91739c3c1164ecbd362748b54bac2cc9b87a02f712b8c945334b9389524dabc579622a5861ccc34db1e2265)
(k 9 16 0x46490891a5ea780a228511111e8dc05360658dc05de1072121e41c4632a5041b1c4daee0e7f8a926de625c4190779abc41d5e20e9533aee160f17bcacbb8c8598f641cfc4a96625f214fd36bb24226d8627f2185bce23450cd498c33368e11b5ca6c15b0f52d0719232ef7f9134050791ab22e65230cef0c38c9df31043d2e639ed5212e7b77ae62226caf1069d0994daec578a8a0cef5dab489ab288aa45993a568569234bd77132e441e52595fe91a22834d923226f31e71154894c64f125f11779968a2e4ef1ff19564568f74d841a6ca99f92f12e56d47759769f77c44879de3fe32ac8bb3fc56bac6388b54ae4778830e64b9ee8a4fe5e9b88d544265626e4244dde02c506ad5dc646392e20e8344d769b2a42ee32ef7f89f25c406869b20289aa4ef91d94ea3fc4592f234a487a2e404b17f88b25e9791d443c60e4b8bb44d0f94843c044085334c8487a434d21e5694530d77297f8732ec970c78dd46461ec3babcaaa2c7315e458e61cc5563a0c5ca62618ad978592da493da5e229b12e25e2213641a5e2611741a5d86106970c7399164bac5fe21e79c4ca59e33b236ff1fe8892179d155e4459a22729186226594b89f98ec33cc443495357847a1d62ff5dc6412e9b609a245de21ff1b808eb31cbb13e9788bbd2b2d0a5988ac97225d872d8b88327c4bab4bb04acfe9a18f13336aa4fe8b190f15da3611fb8d158e31d1b77cc484863b0d132e6aa5545d9941cc68a1c754b936ada2863b0cb918e4b9535dd652b2d91843d5e1370f162ad5c8bb61a542bd763055b451762ed0212f0f12e39ab48caed8243c4d92abb78a9652fd)))
(br 120
(br 121
(k 9 14 0x30c2cc26d0b07b292b18707a2c8424e9f2428fc2cc3a2c444d96580861acc91a561d46590a6cd18393713226d86838884859a57c1c83a32ff12b93a3220e8325d37114acb44e9168f830c8b54a167724e296168395842cca9998610b45cde9f3f22222dfe27d8646c97187273dd4b2b4788790f4dca1a569ba6616a5132296174f1114c84de167952b0d66132831bd0f0a58593f7f93387d9c9592b2173f6184e88b4294ab999a5c101a7a2c41a667eb729e132a595bdd361274290f21f434dc854e14e22d6622d064da9416c3bcdc9888b4fcd28352c2ca29364e94e13f4b8a74dd166952bfda31d2361a31946831c71958f79bc6586116b90f72d8e222e6e8f2422bcf738a6c3aece53d3745a9e3a2642951e4dd3c9392d95b0c75a9645a9c5d95e479363ad4f1f8088b29ea727c18f4f3dd37458a52cc7b9069b4c88b53c7493a562d8b929d2e4ad062043ca9453a6453aa66ec38884fd2e25dee1734f9ba2c478f749d663dd369911e27e973dd3620d662028f116b39bb0c519d64d85b4dc93a0c8152b461735)
(br 117
(k 9 15 0x11748511051c7e7230d3941a561de5397e671d6362ec8317ec388cd44e97e4d91f11751bbd2b26d2b2d14a0e35725cb74d820e669bd943453a4d92e4dd16735f8518e6498d28526a2167a8f88d2148ba199ca1891d0d163bc9fd0d9a8353c747793f3bd1f4d97e2ec28d065d94c579764f9dcb91de4dd06d11064fd76779233463e9b0d130d3ebf9a923133351de4dd06a50839f8b7778d18fa6c3bd37b293ebf8ec2c20c2968668a6cbf28626d4aa78ec3c9682fd322fd870b9a826586bf10a52a9e3b0110647d3628c49e16835f92b17695a54274973a89d41afc5b85bc75de48d1d8fa6e6612f2b26e939270a39acde16bf6189f26a14787a4f7927a1657e1c51124d373342c744d5433bd0ab08a19de8527e2acd4953b93f4dc8d4e20ca74e493127328eb594d43b9064d842d153553c8c5fa3e28e6f0b6880f32b5c88e94c2ab454f350ee4d4a695a562f0d)
(br 133
(k 9 13 0x1073bcbf09f9d5164c8834ae669b2cc27d7e4fcf74db0c3bcca5984707983c8c41d3299a0c974aaec4598668a2e0d24ca96622cc47d3683a0c59c3c328835292abb94bf4222955791148caacccb35c8752aa856184ace425c4da0cbf9096f55668a32ec5c93e5da2c4a9065da644182468b83a7e834d977330972fc9fa4e83b589f2ee222ee46c3a2c3426413e859bb0eaa2654f1373324e9bb0e8a1a25995725cf74dd942656625c95bdd37459184ba3c548bf4cb0c264459de755fa8c7b8f72fa6dfe1664d8ce9d15e2868b4da6426c4195e20d36654cd1422d462862e501a7a2cd14d9d56e0a341b444662e6888561a3c26e5cd2d164c8a2a6445a2e10da26941883116519334b3c90ab308b46d324fd334788082bcfd068b5b8a1a2cc34b9ee9b52c7425cf74d8cd23cbf12b20d2a4f94ab38b89ba0c8f0ea5d90e50d3317680d3d2e139a19d49f7ba6c5d8bb3c852c5d06b307521cf74d99a266875cafd163bc83106bb1fe8f2fc475012ec7bcad4a57acc808655d88b2bcee27dee9b4c898a3a7ba6c4aabc519664ac9da4e8141a95a222e938970d19fa2caf9ba0c418a54b9174066e8f11620d7653d0e22d3f4b9ee9b13e1331d3288ca94af0ce47c9d06b303aac52e474834053225c194ce3aa2d52204755187b92e854fafd8735)
(k 9 13 0x294cd4a466c5c4d8bf8ebdc52a3a13653c8c436729ac5c8b88553c759aef1de4794e23c9aa6cbf3bcea10aef4b60210aa7098bbceabf8ebfc8b89ac5c2666a52c75ee0cd33c1d0f44468c74778fd4a91d52a6b178d8a5936a31fa8e89f8bc6c336363f8a5335460cecd515652c5170709aa7d9a68bde46b32561be3629452a566888e87994116a599a0c99c444c94a254b31373366c8e0e4ac3bd6227aef8eccc11d3ec8e9e29f1b23b234c843c6c8dcd43490758cb4126995b98f1d99a6c9692b41d164ad234c8ef12e9b1fb0799a542de3ad17faec20d165d8bb8da562962e24f2b888a727c8d936a312d4db1c13675b294a26cc7a2a2c4c822e8a654daee4627cb909f9a9355289923a9aa9646b311d23a4fcd636bf1234f90d8e92380a6dee0ea295068b22231cf78ea6cbb20e1466b53863c1c83aed0113f31e9e4fe871d4dc8c22d72478f741d364d5010859ec754e3348b4044753551936755fc6c4465a2bca926c22c975c91e4da963a2c699d0c58d2e5da3c2fce31b9acadfec3))))
(br 95
(br 117
(k 9 15 0x216808c3345ff1d1217fa469692342c51bfd8668c3429e0242c9b93758c2448e37012371114798890a34539e4ef9e85110653a6f2110931c0494ac6caff8e94326684c8c406167f88d43e5243cd14cd0991d961a8512729c42cce1a23686a648d91b88a46a7216153378d90d2e4519964ec380853c0425d365ba0288cb49996e49d46214cd13255b89214b45895a26ceb33298751474ce428534c344e93630d2e5191630c4592ed13a8a722c58ccc53b0d0b1d7fd5499a8647499bbe1a4351d8584d946136b128d06264a756c342a5864ce2220c3aa2d6222c9768c75fe16f234b44de16345de5bc7613452864dc48d4e99bbe1a0ae408ca992ab33344c3858d1146c308b5894e51a0d2b1324451b53ab44593212eb10e2a36188dd549ba62889e54e25da31d7f91d42c518a3b5a648fa4e91a9c474b9146555ad1a15527aa84c902a396b0e022648d1e44dd474b091a56b12b52e42d2346c4bcdd466517228dfe2168330c8da8e6e4c5494052b14e569473791a16133524614641a76162470f24227da30b1524e8a1c3cd74d946274b94fc45ee0855ca6c48cef42a9c30c7348d0a9f23aa3111968ef42cca9d848237551df2342a9c42a7c42a6446eaa1ae7ba6c8ea2ccaa9045995321952d409530ef91c6d3742a8e0325)
(k 9 14 0x4460241c549def78ea6c8b883c7492a2e2163b0177b348b890d4cef5688d4b60245c8088d554e2cd22e7b8ce80a2e3aff20e23ad722ecd7b92724eef13a459254dc3c27d9a28a2763b254dbde4621c495ee9b117495ee2129f10b0177b344d9fa1d485838993444d647257bb5e36b3152948a98e8a92aa2a68a80a2e94838a1437aa63b1b4592d49d330813391694a2e0a94599485202514e2758ec6d461334d8a5a6e56971626b8ea0ce3aac48eaa44752d4d552d799a2c2223ad2e3a26c8b80a8c19d4e5483f552674041fb3554b5d16242538989d4e31d27a96c05471b7f82a49728eb71d11147516d710d2e63a9b09f518b94740aa8d1966b014592923a80bfc9290ab94dc8c5193626ca926b111164dac63a22c8e8719aaa49aa4a9b6b88bc960226e852468ec941c4e7354fc6deec32461019fadc99b5c1075599c1d1616e8b1ae5bbf46b89d5bc961e27e87a2c19647092925c909475df334b8334b992c3c4961e17e333323aa28659a8d12ce4392c8dee21e851074592b11642c75ee9b236a584dc6c9aa6ef7428810854093743cf71ef4b32a651624f5523a850817bc953ad71ee205164f92522d3acd5987f22c7b86bc6cf71af4b45acc41cd74583aa2c8510ad77ba6c246929254dc8f42a6b1b4588b2469ba15ee9f13e3f83fdaf331078e937808fd4d5af1b4589ba6a8b13745b5c92a6a9f7baa4555723dc80a049588ba18b133bfc8f3a87ea3a80aa48eac4ca976189ab0c9ab34ad21a4de4a11ac39ac047f86524e79918f78c894add353fc7bc64b28ef4fec61a4cd26ea62749abfecf2321c748e8b7809de83841a645b8ce8b7f88b234919fe7527c9ba4f016189b9fe5711d494e29d24a2028b5b834a2dfe6524292a028166d55470b))
(br 135
(k 9 16 0x83aec25d76d713144e3a465fa3fca8c4e1a9b09d598fd12f010f34bc4c31d0d5ba0d37090eb26d3a1ae972329b7f8b33acbb8689713ab323a3fe329b7eb44888790bb2ccca7f1fe4a4ca9b1fe4a5d68d868858834d994859e424d5a5c856bad4e57453a2721212c14da363a2529b0c74dde69983cbcd4e26d07848d71d6a70a746a6dff1d0ca46966136ff5d909213233fd2975c341ff239ca3a2ce52fdb2a1435c9b8e8f33f4759e71d328b326c7e8b335c50dfe9b8e8d71fe9b3f47fc36d6654c8839fe3f456bfdaebb20ef31e62266bbfe3a0b789bfe1a11d899aeff2630b7ea6e6623aff20e7eacc2357225d36f3137286ff8ea1aeb5384293ad723a41aec9193185bf41ce3a09941b5d76ff1fef30a79b88326ca7475feeb68d547ba467f9175989998e31cf30716225d36899aeff5d8d744c9b10650d36ff133017589fc444cc844db45e608525e66ff2cc1623ccce0e4cdfebb0a77f8d74ae2eeb869531a32322eb312ebb1333466294c2dfa951094d9665384ba6c4193653bcc5c90b7fd75170b979850d368b45d093290945ca73cc84848b9286ffaec4456906539094db042bc8b328e626d0b2869bbadfe12775a164dde7551e7194e845936f30fe4dbad2ed18e898bfd1d2128bacc44dfe30501a9aec6b9014253659894b05011333141c2dfaa5226233295d8d71724e902448cab313ad1252102d7a9a6c9b92b26d7301859232469b09f91c045ca6f0b758a70e61cc2dce709459d73713a4fa165b8af22d3f4dae49396e8cb1de725)
(br 140
(k 9 16 0x42cf33fc4d8a961c6c4988b1cd362a49b61bdc778a5bfd1e1c4ef4da8c44dde48ccd44c91b0e0e09b5195e53b0dfe1368b1fec3858ff18e49dff1d79d54839137988da8cf315ec37fa1a44c48d3ec37e99a950c315e2bd3651c4dee236a315223c9b4e54634451916b18e95ec37f8af1ee6ba2c57b0c3fd4b9ca6211ef78ea1226d9aa3858d10d78da6f0b13646d4e46d4b29ca914eaf619a2ff0afa5851cdc4f946ef39c25e73505951d45d0989a8c8e9fa84aedde2caa2c248b19a09d8e93e964a511938aa8d1a299488a3a9d5793b2129b63c4c578cd45b0c28b3386a3a2ca5561b339485192b0d31e46bb838af14b8ba8c2549c99aa54595ec31652c42054658c8e1224c3aa6c95688b129586bb7f8a526cb719b33145999fe84abc2262de3a66bbe660e71d33612a30c3345fe3053f14586c1e6628a8123c9abfe12bb8591d41c52877a6f338ea264dc779ce124254b7fa8c8fa0e399094e8a1a2c95d2dfeaf1a207368d163a2bc9d92c9c2127fd94ca30c8b4a9458e839c24c39aa4ac779a0c424d1418d14a835da283256463450921333778419ae3aa429b1aebb24222e6f2b3dd861368b8752963afd14e3e85b618832b4754d87eb4490b0d76ff0750d19aab51d4d8d761bde261026091d1118ea8dee7d22c5163a14aef0a547a8c3a8b7bbcca9b9ac249f8d77bb0e161871122642656779d47f87d30e22951fe0fa4eb468a26e3468b2b084d15a2ef3a893a671113ac112b4de12d152c746b9378e93761847e8a9bb0e16186f7898a73442565a26deec37f860a348920442d02a50ef0e68360945689027584cd5e697)
(br 145
(br 70
(k 9 16 0x11341c61c0444d370912b41cd145909345d62a49f619335192b18c12eb17f84b9474f80cfc3dd8713345371d080c7536fd1134b899a129b51851bfd861af09345d70d0b94053635d070ef8ea167e87ea74c7838759861a9b99827536ff3f475c35a21470d1ccc71524d9feb96183099a4ba6c3bdd6518779af1d3f475c34475de6bc2c4859b074dccc435d651b4428e3a28e0e1371b1372d8084ba6dfac332d5426e0e1d6a780907187134a441d862369b20ec398d55fa14eff42441cff90a3699a129b0c7839aec31335c8832e5599e88394bae1a0b161ae451ab4236cd5191b618f3459013fc7f9dcad75a9c9990714eef8d9074f43fca244dd7650517fd564220e8b236a74260260a6e3a850f73ce261469b30cb916551b360e28c28e0e89b0e0221646e0ecd131858a389a6c4a61626296a72a322e0ec37e899a5c27e9b898ad405fea318e8d9163990b4b90b46e4ec31066b8559089796bae1a950a77fa0229e12212ad212b90d14261a5ca7c1e73745a9dd6254b920c0ef094bb5c808f7405aea91ee9f2362871d4250175a9d8606b89b0ccd0eb42506d1086bada244e12ad08d94c957f91d23b0d40456c25d6a75191b42c22cee4b8c746ddefd0b94b94675c047ea3610e53a2cc725d72272b4cfd1b14e63a2cc18ebfc31e26668ff31e3af70eb3dcc79593f808eb3dcc789c253735)
(k 8 13 0xad2dd2c13afd538ff68a127ba6c1068b106296024252d6b8a33aa6dfe22680a6deec311f0fd2de3e8323e53d4640434c756e9b1362c44db0e6ad77faec0bb3bc8f9de9b9983993a751166568c75fe808b10d726e664dd4568c76221ae9ba571d09b89a572d2569b8bb1729b978d74fcd612f304ec7477a26f78887794e26cef68c75fe474c3808ad474c313645a5ab140427e5aef8684ea1a96aa29b1134dadc4be56899ae2e513172569633735cc62265ccbd373584bac032c05368b90880a6dfa2e53735c569ae4c63aef9988fa6e0a2a5a4937a2c744c5014dbf4328e65c9ae144ab8b99799537358489a8a52990ab9080cd6ae7e8eb4fc1e4659a9fb575ca0c7f972869551ee849966ad710d288691733f22eaa4242066a9fbf4f732a6d870b))
(k 8 12 0x21a88cac4a9ae4763e475de16f1d1364191d445de7525656ff0b96b8484ea9b26e3a8bb176534acadfec323a8088e9f55a35d8642461bfc4455a80a3af74d8ef186ff5d8779fead1febb1ee475112228eccdfe9b090a6dfec33a8cd1ee15b337fa6c26dfe6bb0c7faed2b1311123b137b8ef11195a263466f358489b15ab920c88bbdfe2125ccd60221a3bdfe8b889cd4ef84ab45151184877ccdfe9b3a86ba27112228bc35011179b88ba2253958c38f9deff4abac98a421871d8089bcd466bbe124ad01186aaa569acdcef8889bb0c618b768a13451a28485b4dd8735898833bc9bc4423e021ee9b89b0c15b359b8ff51426d5b35959114d6262b489d2c56aec56cac89a569b77c24ea44c689164ac9b98c9b61c452af3)))))))
(br 82
(br 142
(br 104
(br 120
(k 8 11 0x29d164dbcc1fe361fc9ba2c8c877549369d79acc4589b083a1a6e8b7988b1524da6a8d97c4589ba189722caf95a0c8d92e57a9c4fdd6106eb5783b9aef323d173761bfc4d88b4fcaf11657cdd0620d3328dde117a1a0c0ae79a2cababd0646c3fa2d1f376194f21e4fd6e0e74b1126f8b94b1be4f5b2964e53b50e1e0ba3693b5ba2caf9fa4e8310f49d3a0f3a783b9746d61a2e7e566361061cc7720e868d974a357cdd670b)
(k 9 14 0xc6469df0911e425120b73bd17150ebaec24ca45509aa87f1167708384a367346c2c9f885a26772868596e835788d11aaaade660a67729c3f92e45a3c47b05d6ff12742d1e2ac8f48885acc41d671b1fe20d1355bacfe41d0b1fe2ce164f107166d785c55164246196641c2c32c1c658cb2dd0642e7232e4eff578195e675c2475bfd2ea102dd12a33ac77a2e163ac5b94e8b7f88315659877aadd691107a58ef8aa2d421d7090c139851ac53a0eeeb55a370b1468dc1c398ab29dd614c55b0c83996c109b29cef99add16ff46827622f313575c2413a9b14e77a2de62344dadd562349b618c375bfd2f232161e685a0cab2bce613783a8cafa58c33bc19737a5bcd2e08351c2c42c85cdd1626f094bbce66212f31e70712b61857a0d96ff9389d2730b1561967713aa70474188365cde9647c52d4d5155d55d073739945274ab2ba1cccb48e8b374bc244d8a74588b275061dc8f12e4ac32cdd228329d86142a76084792257916a118652d3957a0d96ff75c642dcb627eb785839adc4ea530716ea74587f853bce6e24e9d60a0dd63fc970977f93ac11137fadd360af8591af501948d5ba2ce64ebcc4e8b739ca51b11613a39a6c54a2d1a14345adc4e686af41bfd9615e8313785a367f137aea2a54a2c7324e32c67858cb19e329d5980ceb332e1626e57662196929cc2d6e46bd41fe262868314f2327f135b88ba0c579dc9ea6ea19cca965bfd570f))
(br 119
(k 9 15 0x2a616f7202eb109212a7a2d7222a1bd528b112a795a7f091329691e512569cd671b1662ce362cccb7b8b7758cb4b87bb2cf319679ae435e36b345a84758a114255a2e361662dd1555a2ca3197270216028b5c8a358866a2d4229d571ba78eb156f720250c6e4a3f4458974d9d6ff09726e630b99c8c2ee7e99945116f70a74bc9e2208b28e7e32dee22d0b1064bb2e664fd0975adc7b8cb938f755acc2ae12bb488b32aceb22c9724e99a12bb508eb106a31fe4ea2c759472714645aa441aec8b94e42c759b61248cf34cd169758c6453dfa838539370742483a2e4229c26d3b4dcf246d2baac26222564dc2445c1d42122fd172488f34bd2746d4249d1b90c244591b84c1d7644c9291746522fd0a18dc1c4890a938a113b39a46370959884a5c45a6e59ca41fc8559c6c3f87f4d8852127f4b8fd136f712b8ac1d16b908b598974da7562d30a711e53a2c42e669b7587d2168f2669b5184b9ee9b699234cc7b93529ca7a2e36ab09b53dfad35c851848e7e99a6d170b10b8c86f3b9122473f4cd36eb5b92b46c35e36fd23622ca11f437a2495a0c9b99bfc9f91625c7328e9e55c5ba0c4da5e670b5d8a78405173f92c8c8b8652250192837bf69f1b044a6e8b9f9377b80deb745cfd1b3de9e29f1b8bc2d66f1)
(br 89
(k 9 16 0x20efd20e58c240e6918b92b4d458c2495d744e61717458489947361bdc4ddee08b1fe930720e7ba17378d8f720f2308b2be0e2168b0fe937bcdcca4247ba14849fc26e0e7ba168b11642def375ca840a4c066f1b8591346cfd0c38da26a911154c2c2a428a03359292b24a80cd613231220e691848916190b13591a566723c91a56b74584594439a451154c65eeab0f79b8e642d3a13a33c2c19e26f75594e13b55a863de6f0b1192a66e4e8b75cbcd162a42dcfd4597650ae4ae952651eeab1fa4896250d264a465375242e64e85c861250d1b1194e972484912c4ca4c4f250c3d519338be914855650c2e2f0f24a2c62e16e8b156a744d257aa1243d274dc8b0b745d3c9ba4f25425178592b26e95d742c4a1486174f26e23e264c5112864a4c52144e9e9927aa78b14866e23c50962b995c243fa321fe9652e262e657177b91b14b4551b9896250a434f09b9734b46e4219448a3c50ae65709236245210ca5ca86971783b4c2262e24b3f4ac9bc6d2712b92c045486526d19aec3de648d354ad5d53c9292587a0299121406468db0c95c5dee0b745a0c45c3c9f84fd068b95bdc2a44b3ccca5089f92ca63688915f2b4ccdc1bcb95b86717cb97b84fc9679d753509132aa66e0df374cd3cb38368ca1dcbb5d46c2865daea6aaf9ba4e225191734f032d766b377bb0ca1a6e09d3f8e70f22cf734e9a466724e54d909595355250c37a975b06d8ca562c54ba1a0c2995332cdeba13720cd32e8deb126e1b507199ac5e16f1)
(br 84
(k 8 14 0x9bbdc910f76589fa2ea332d1eb11075c9961fecb1ee41d16b961c8c5c9970f07b8f76bb0d722e49d6593330d3632c9b87822d628f12288b2e329710f27f0b98811e654c847a2c2e66f3f0c36ba2f1b28cc435c8f459871109b32ca246c85fe23c9b1ae3b93647a4288ae49588bdc63245e628890f90b2dee2367bae48f095bde4a46cf761c8e02ab1ee22e0e444b94785cbdc90c1d36d31766982adfe2ec8b859ee77958b91a73f1d71710b3cc7bb4d732b47846c8d9ef2b5caac80bac22d6e14b3ba9e3de568b5cbcc22cfa2675b40512bb12e45a0207d99a2c4b89bd0cf345cfc98c6dfe22c44aad1b7bb0dae1aebb2167f9013fdae4fdeec312e7bae536f1)
(k 9 14 0x3ac2dd066b91f0b20e9a85320c9ab0e16a114e305ae266fd1ff4365c3c609620e6c114eb1759070c1a5b5c559064ba3d8643ca9bdc50eba9c85ba0cb1304a1a5bfd971915623e1612b4651e53ac46b94eb77590b03bd2c9a8db0ba1a0c9a9d61b53585a3c1b55da591b9ab5d86f10f13de562e60e3ad4f41d4ed31ee758eb2361ee83a0d1ac308d61972f35090b2dc32a6c3fd4eab196539861069b60834c05728d2122e5e67b8a732c2ed97350ee9b7f8bb839434acf741e16a19190b286cb26e29cb94dcbb83c24658f39ba875d8793726c79a9c5d94e508469426745d72304a12ec1da61eeb942c4dcff3de56830bb448bb30cfe3cd6ed71a634ceb3cd6ea7202a1887b5d76217673dcd761885a1f4310185d3d6e9b78c84579ee658b941c4864e2e66b0979884916f30af25e92237599ab0e1603e8f30b5cb0c42d7265c24a1a169a84dc25073dc90c2d72a104dc258229c1073579c25720e71b0a2839eeb961a36460f722d4222c36b05068f08ba0d820eb8ba0d629d8c865a0e9bc24274b965c5e1e1433726c46dd64dc73485e6a71d64de163dc1b4759ba570b60a3da63cc11f0b9b87ba6f0b9585cb5d0ba7a2c80888bcceb9ac94485e675a9c859d669c5c26f2b26e9a92795c05e635dee1573cc459a68f9acdc5797255c9fa4ef34193634d1f2b85b0de29f)))))
(br 126
(br 139
(k 9 16 0x10b30c9724a6192541bec24ac340aac216b30975cb2e1e0af53166c314392a6f0b55843d8214b61a0603251722e459a1661a060258ce5f63bc4e51640ae49cacda6511863ee2a48c6b96665c3c43d8230e02fb0b348b4e4a6516240865c3d2309ba9d02d327e8dbee7a1970f1de83b4c9cbee2a8d0a630cb332a0e7a8254b3859f6530c3859f6771f669c1e72f11010d33ec919a67dd85023ec879f749609233ee03153c835ec3151a630df73914e65a4443d2a2e67ac10fb8a883b4cfb9ca1eb10c37d8b932c84aac83b0e4701469070619a67da79338390b3ecb37ac55e213e20d62b314e3fd2ac30d22355327cc3408816089da0d62cb2969ca1efb212162811e2b318258a5676d38cd340a746b0df654d0b1f669b0d063eccb878cb13365c650f6b84ce32879f6cb1a665a16b712334cfb338fb3b8d33ecae3ee5e3ed0f85acc2cc9591a327db0d2229c8c9f68f1f669a547da9693a0c559a67d8d385ab50f21ed760883b0ccb34c618af22deafb43c34d5a87c656210b519a6b11222454e50cfb41d06c30c37d8fb41e7287acc1174b61b5de3291ae808d7406162cccb11ab110159865ce5fec3918a72cc59903131724bc9f6091b58bbda646c949728db0c4f84f9068d195876112946d860cac3b0a44569061ee57a0cad46ac429e8b9f822d2eb9a5c05f63ec27c57a0df669ac485829f0127c7aa0d173f46df620da6b90fb4f94340616b30f55396646dae4fc771946995f630d35cd3cf57db0de335)
(k 9 15 0x61bfc4e50191a1e78c2c27d726185894c9cb0e16fb055c25ee2028b46df615998a72d321211b989964b0f21e8da4ef1109919a6878378ce32cc5f624f3978cfe1634c78c2c8d976fb11b92a1624485cc49dbc5f70f0a7bc6162630b237258793946d152630f46487bc5f73f94acc08b59b5d018595720337272426029721240449d729f61a345dbfc44d3642d0142480b0d66f791841acd13084cdcbb4e5670b698d730c30e024f939405670b788672033f46cf71764595e4067e7bc2c22a80ae4f19f9ee3c4f715a78cde360bb28cc44fcf7419a6b14041867acfe4634e3ef185a7c2524591569a36809e2871e2a79f9634066e2730b2731346d017bacdf7350970d799b2c6b9571b8c96553c2ce36bb7893b276ad20ebb6982c5a7192328dab4bb7d826abb8dbc48da27197f833cd483932539f7591f61f6f734d36465963dd57471155c8fa34d4e1e2d39291b7da7c34e3625c9ab0536558f746df6ad0fb9e8ab92915a693f52d279ac0646ef))
(br 102
(br 154
(k 8 12 0x1ee85acc425fe425eec3075b0dfe30c85acdeeab0a17b9fe28450ace132308d9ae24433a8576ef85810619d570b45a12b3122156675088388b0dee42c45aec478a111e914a952c37fc6445d4220cad11af390846e56952b6221fe8d919286429510b40a367fbbd762848ca62236794662246c8cabe4295136a9618811639babc298ce4790b55cfc2ac8f8c8a2c647988bdc2ba12aa909297113c8670a73398d42446331b59bec26d861361e566c3798b31766187bb0d6711046d22b361c5df6106fb3cc4a91b77aec26e8f29e2ec37f8a33ccfb20c0cefb4a85188126ca69777aec7d90627d36c312b9b8677b8f31ee67a7867232f749c79cdd864fcf77d9434652b8bace16f1)
(k 9 16 0x59bec59b0e462cd3743cfb8bcf47da1e8bc246187baccef918c38b86191b3dd67378590b5582ae172b10b558f742d67178784dcf785cac5dbbc3bd0b5998642d43177dc94858ef808b32ae1e166c3152599df2320e9f9df0b21642d662bd1b61c5df71522e45c80cae16217151e7095082ed430749450c5445d251eec3409fe3acf755c0459c26460ab92cac8593a559ff2145c42ea642e6e2132342d56b387879c5480c2c5591a2ac7990b5d9868150c84618c385c5c919154950104590f33a05432185acc8aa421e5ee42cff5dbbdf608b55861a9dff212162c2677d9fe3fc3dd66fb959071f7718ba4422efb42d567fa863246422c79abe0e0af22cd2b385c841e6b387859c3c4656646586fb8bc95e34d10b788ff41c1a45319de30b5d8ff41d862bc7f92383b0c4ae16187233c60e8b908ab1e253bac4a95b0b10791a3278b0e2e26e8ca1f0712b8c885aac92a862e1071961bdc29c95b0e0e1764fccf4f30e16f1598858f759c8c2ecb3488f72ed431916605d19d170b5dbc5df291fe7b87baa5864ae16212bb136c31d67b8f7618b34ad2185aae4624b2b45c2ae4ab387861a54909669b1214a81ee679fd15670b10b5989b61aa5f63dc46d66fb4ac4b9567dc5e3242cfb1074590726d86538af2edf72121e1866526de67d8f33ec7da1e9b908eb232fb8b92f1e69f24e7d9d6c395c95e311))
(br 122
(br 139
(k 9 16 0x10f05b8ab2ce175d87859c2cb778cc43acfb25e58adcae8b3081bea0d3b0b87c942bc7f7d8eb5b92b1570f059a2caf95bc61715172217154b90b7d90b5590945487c9c3ed8243e630b3c82dc1726d419670b87a4f2524e5b8419873785c554243c3edee87a4f3108b508af22d6248d0f0ce57bed031546887acc2a32b599d67dc945988b2bdf69396e10659c3c22caf4198659cae1715788879cc97102f116e599426081ee5941a3d6230c7d986834088b2cc519868178d747d9d6204c1658f1599b6334d0cb3acfb589861eeab32ceb1eefb4687d9193ed96b11f685acc659d620e16b748812268a369a9ed2d330b3a6bc43ecf185c56560af8ac2d234641fd8675bc5ae0af7dacd5b2921275850ac4959aec31571aea332d6235d868d918659666d1ee7f8832add64acd785d763221411b71a5bdc5c95b217d861a7c85acc27dd642d663ec959f67f42d866d08313f7da7cd761a35e335)
(k 9 14 0x9926a4a62afb0bb1433949e16235258790f1fe973dc509826d8c842d2e33bec85d4c30617371195889741c5d95f0b34d43298ad341863dd17197f8fb43cd31627da32ff182588d3accdc56576f185d7408d30e6ef3848f38985d9967d95c8d0f346b0dfe3ecc32b44fd7248cf13ec3396e61976d383a2e53211a69b93a425721a74d78a424dd217981eefb1070f34ea614269c966e455e3590fb34d021627d30e6e143255c87d0b12bd0669becc378d36163c41865ccdde64dcb97dc24938f7619099193926f098c9371868f6983991ef77d8fb30de30b9aa7c4fcf77da0e284f14261e1a70f9e8f7568f1213594e91926a8cbec42525485730f7991312b7892b69c1c4e5ee12f69c860e4fe3215a8ccfcd38abee5216250c5495887c647bcaebaf126a4d5e20677d9194a5a6911279488b2ecd35ca8434e56244bb1f68394833bee32f1a69b498839b4e522ae124fc52e52f77dab4494f1ac89f92b4c833cfdf6f194a7616b309722de62c50b75845a34579170b61892a528484eca67235e2b0b559153fcab02e8db0b4590b75a853d13685a741865bbdc7b8b793a7329858a330e0e0ab4de6ac32de128d91889a2a7f1167584ec4d2e44dee9b212252f761a342ce2a9992926e41e5315579314e49cca5ef0b7d8ff13646a744e89d2ae46157310835b96607352d66654ec96175987929123599870743cff04dd273dea69fa0e5229af708b2bd3f3dd0729057cae9b1561915083368a5a453b2959c2de2d1))
(br 138
(br 86
(k 8 13 0x264a745c9489734d726090f17275d9d4741c499d7379585898257a350b18258b4e2efb095c25d609795a0f0921ea779853bcda64d48f22e9ac6c42cfe4b8792350b8b911908799aae5f69f10f798d385a2e284ab34e122ac7306794aec4de6b1b2324de16af20e4a66e20e2ed37dacc558a38590b7591b236f30a3338fa4d6130b8c8939d7010a399c2e4629a589215ca2e29c9994a23070eb8ba6a53446cd5825348bcd5424bceb26a7588c25a60af210bb2ba549f12e5d8b1485a74f14d85a22445019ac241a65dca50b33890cd450ca52f130ce8d8b14862e46e22eb7dbbc24697285d6464a12ae160af85c6446d66a18390b13634a17292528d91942d5eb31661671b3f9094bac5f6d1)
(br 70
(k 9 14 0x10f42c2dd3653996f31825350b0ce87ca4f35cbed07065a2ca7798f342e0e20eb910794b05f6232f315e699170761894972f341c4b9862bcd39d93775bec34cf1798859e697182677dd7656951d62e4eb46df621eb9172f17987d9076187db047dae49b88b78b0e574d85878a12f3212237194dcf161c2c51d376188d94c299fd72fb9aa7c809078588f20e809e23c66ab979879ac48f32c858339949b879a2e7e539aae5f6a92563accb8784186195e8395bc61643caf34c33a360cf5d5c8eb478619a69f19d2b2b08360894a6ab9254ce30d1e43ceb6599434d8213e8b43d1b34d72254cb57850abc3393f1b11b2553ed36185919c4595e69a0dd6537d88591b1068b61bc449986073b1b0d5efb13925449ae4a73387330d06d383c5c4ad1769a1220df611e834ac8db5e1646c45a46699f729798eb32c6bc2cf113e6b8ab116cb3ae03231238091b4f88b08b9fa5de613f53d477994d2b33bec24cce29a9aa5f0941de6d35c90b21679c642ac8b8ba172310646de63ce0ed307334c8b9b8ce34e2e1376713e339e68b4bbed821e69b32c48d36a30d7859e691a2c22dae2461280bad6eef)
(br 62
(k 8 14 0x3ccfb09b35de6859117dbc491a223c4fb1e2f31377d8974dde30bae8509a7071a68cbcc1e45792ea1858b13cda68c88f2e53efb0af798c315e838589bbeda61870b3ac4592ef309b83b4d52f1a6cac85a46878c30a6cad870b788b130c58986a90e62bd06256af61c2df63c429d625c89f298f12e4ce8dbec172a1256f1a6c1da717022d86a18394d12ba6c2de226f0b0fe0fe83579371430745ac43f9294d88b26e16c10fe3383fc5d5e445174bb0df6d12160cb5cc0460c2c3ae16a191820d62f30bb1762ecf335d835d948d1146b12ec6bb069b0b8c87f22c12e9320279a2e9e22e8b0eb45a5e56b90a7459174a4f31e70b4bb0479a521d7292569891394c2d2ebb7d85cc5c608695c8b958bcc5cc45a612ba6bacd70576568b7d845d35d669ae483a221063aca64da5d0785aede2ef)
(br 158
(k 7 11 0xa769c5c8b829d872375c04445a61572380bbc0c395c45a707065a36b17589bbac9ac6d861a75318234d669f0b38d9a650ac42866a54820d3927d02a169b0e2e27cc3236b313632d522cca7698bb2c5df5588bec61869a3c4d5431b21eb94f91924b0f236fb59919182588b15cb4c46d3e58beddef3)
(br 166
(k 9 14 0x11941c599d6fb1a23bcf23bca72cc3ed8295106d18c9cc4590b212eb8c88b232eb2ccc37d8a169a3c3ac75c8d0977875bbc778fed11d687c65f62843c88b50cac4895e3ad0719117579d66bb4616ab20e41c4d5f692a7c5dbbd4227c45d6e41d868b2a51e0af7d8b1a0e16c368890c2c9aa42fb41c7da16d11a325107418f36186722c459a43467e57a46164d59bc47d8d33acfb5390f34cfb598eb42d3634c7d8ef75c8c839df0b508eb11753b4c1d65341d42c3057c2d42879f641da6b30d141d194190711657b45f62cc95699ce6e1665db5c69a1e3be32f32328784ab0da707053588af34c7913669a8586fb94885b0c79a1675c6427e9761bec2ccc388895b0d42d34790b1d7014243ca0295a0f0f0fe5552e1de6713645d1642cc34b94cf2fb033bed079087d9de95d562258b4c75901778b127cd343de653c9b4ae164ac9b0954b8759fcd38b94df63ec7da1e8b2ec8bb4e0ea15c90b3ec9b13377aec14dde4dbac2cc9b87847cacd126dd62e47da564db0d2e42cfb14241c1cef5dd8c21679ae485a0ec3998ef14241c1d76232b326cd78791926d2b3445c96eef0ef95c5dd68b1de1674f26c61cade61868f2329598668a0c5c9869b27693ace1612e5316259cecc37dcfc6197211e45d2759cae1630c59cec77bac2ccb9958b32e4a7177d8c32572783b4de26d)
(k 7 11 0x88b4c26f1769a32eb075ca632879a70b252232b313f22d36b987877ca48f9de95ae5a6f313f4da562ecf30b726d16eb878b7136bb10f459a6b308b77bac959359bb0e16f124a9592b789254ae164945ccae2e2e4b0ac4508a78a6d378b0c479e29bc2c859613c586f39a8b90d3599d60a69f5c986f1888b90af34d6651cef5dd4c59c2c6984bb4caf298ef79ac457a7e2851769b0e52fb))))))
(k 0 0 0x0))))))
(br 102
(br 136
(br 120
(k 8 13 0x4945f8bf6194f350bf29d871714ec714542895bccfb09b919f68bbde4a2167da1479a163dd1b7d9766ab321a5992114f0db2829dd679adc7dafc4ac93c85e67dace4a9d10642d075d8eb6ba2e18620e162fcb775c34ee2dc5d96e8f1214d4e22ec419770d8590b5bafc2dcea9b4590b1073dc61afd0a2ecea9b4f879adca720e1ecc37da6d8e991566391726a85bed660fb254f84f8fb13eeb3cd3b251562ae16638ab29d66853484355648535435368b22e9f3aae45c8959f6f35792113f2b5d88cc5c8cbed661372d20e75a17658695115e5995141914434c7a18fb26537659287dabc7db1c859477dacc8593626cfb578fb59bcc7f9e6839217d84b9674f242fb1f71f10699a430785aee8a26c7daec85aac5d96642d5625679abc95acdf6810f357885cac9b5da666a95)
(br 125
(k 9 13 0x96ae4579562e516264af61c5c4b8ad559072ac974d89b102af328af2acc38b87faec4dae420d0246cff4cabc4da1646d86ab95a542565a90a7e2b4957b96d0f79f9d536236958c8f722b3f858bb0795c956255033f25a26c1cd2a633c85692b478cc6c0ea73204ab58d2211e23ce67556bde6ab327e1026515a4c944409332d4d83c92b96a544c8f2ad9a84ccb4a2a5b43464d24ac3fca65c95a53d0c90a7e27f334868a1024aaac6592895242b9172b6a045595a9996a6c929454ac64539220eaab4a92d136795c8319444ccb51926629e367956cd4f626a4daaca714e122a72ed369912d8c857cd49b408bb20d329561b1c92a5a4b4f327b0f90863892b1cca96d96560973a8cb450cb150bb250a22fe5a2bd3332d967e4acf344c8c8c7969198dd1c569e73f0c7236bfa395af79a89fcb4499025fc9422c3aa6cb39fd14398bf2ce8e95cd65e26e12e659fc542bc79a5e7f450f34b9ef358589117e3dd368124a9aa7e236bf2565679a6586a9)
(k 9 14 0x132bb27c53c5c4db1c8bacc1ff2b5d93e424a7598bb2865bbcd8e27429e6aad063aecb316657b0cd2958ca0c7b909798852551587895bcc31d5a3ad722056e618f330d52651e623c45a6d6e26c63ab576751365d9d61528b799869596875176618ea958ca5c24a4b61aeb2369fa1f0b8082e5172d21431d5a53d145c95a8c89918e758ea16264a761cd44b5193d933266161532d46586957f8c321261a461d485254c342616b31664b4c347626c71191224292ac359c5c548d72b6161ae4dc6c6bc4cc3968958cc348598635d3723a6bc4e5a2448b9d633357baac42dee0d23aa749975892a7441a566b90b5da6461c5d0225aff1324ec1c61c5c1d7233c8759688cc753a3fceb0ab3cc7485b5cbb4cc35161870724661bdc4d5eeeb1259192741d37465461e49161c2d3e42d0722e30c559030b9abdc7ba12ad11b21292c2dee9d5991711d7f9eeab20e26b1b7bacc1ef259189b9984d5ee4067e8b5990151c2c4c891bde4a5a43ac6666eb1fe3de4a8a8fa2048ea64aa27e91256516028132b0d52bf)))
(br 142
(br 76
(k 8 12 0xab13e77afc4da1e3bd7e6d0eaa90558f763a6cad9189b879073dcff20e9f126518f761c5c46dfe4ebbd7f7110b3f4236ab85cd53e10b4eafdde2ac4fc51bf48f8d848e4af755afd52156f741c2dd074dc3d8f310c753875976ad4b52e29c63a0c63a6e1e0c75395aff558519865dc1c8da4642d3a86bbc9a87597651bbc4e90b2dd568baabfd7f2110a3fc83aec42dfebf1357faad1612355986f71870721a9a8ab91c2c48d358dbcd3e12651afdde0ab2ed0a9abfc4d9235dc1c939219abcc4d976ef63a842dd7e35c8596ebf7f8d7216bf8b8107355fc2d3e3fceb42c85adc85aedde1764dc3c959de53bfd8e3dc5f936266775bbac5d9362dd375fc2c858a3758eb5b91b5dbbe1af1)
(k 9 17 0x2ac4b9572110b2cd564f8ab46d4ef112742c91bbc53a1355428852fd234b602ad25a22cb329eaa559451d63adde27e99a2e17555f81deb785a2c27d7e59a145756686c95e29d0bf8b8973c4bb08b29dd65d8eb46c99a7f0b51afdde1de8bab455a9d8e3c4838ab1e2b785a2ca70855f95678c5d6691059bdcff5591b3dc8dbfc2a4ab2748dbbcb998a02556430b5f851bbc8590b5fa747f89f13f5ba6e16b97884ebc44356e0e285a1a9d5f855bfc78c35728b03c5369d5b8a321a22e161230b51a757e05bc2de29b5c89756bbc8795678b1c3dc9b558910aabbe167b9fe8b5faa66608b2a49abbcaca6b0b5fa8c3dc4ec2caca6b1b5facc2ce168a8bf2e4ad1665fa44f19aaae2e26c256ef56a5c4d55aab15701848ab13ebf09abdd56b3026a02f72449b559071167fc84aa9377b93746e0e0cb717fa4496aab015faa586750b72e5e61235c8f15ba6cbf85895ae4a7123afa6a4d499d5616bf7f8bf838a70b785ae49a8a385afe2e15715045aaca3859d6bf084cd6164d50979ae53e09b998595184dccca775d5515123798f123699c8d36b91224f8912c8b725cf711b4fd22a38590b3fc4d943331fea775afdde12379ae41ff1b0659faab0ba7afc5083fd1737146ef5f84dd5585a2d733310b3ae2b171d6a75488393713089bfd4253aac77a5645857a8612f363832956a10ab5f94e4544de1683a15429f14e0959ad5653bfd0750b1c89a2a2ab013294e3dd071568dc04ff5faa5868d))
(br 148
(k 9 16 0x9b2ec99a16b930c79976255872d15e4ad254d885c5d670f10f7e845deab722efd348f73fd0f3d8fd1fe7b9fa956187b93ab32668bae426f2b9993761a2e9585aac42d5642d4641c7bc2d6624ab3099d5616a3778f742c7ba0e0a73385a6d72216f54eafc85885bbd175185fc5d561870743c328f58b9870b598b7216bf20e85acd3a216af20e4d616bb12b42e2eb34abc44351392a2e3fc8991759bdcf39a8f31773316675c5e4e3dc91a670724b0f4d8f31e626e4a8baccbf12d3c4fa20ef121a20e0f2d99a4abb778a324678aec599766b93779937aea2c5592e4dd165797e10791c34ef5dccc35d56518d743d67171ee147333acaf3de6e3de4687c961617eff226f71075d91579c9c79a6c3c5e63c57648c41bc4cf0b61a8456a5a1769507eab5761e536c787913081254c789bdc5b986ff24687bf49093656895c8c35e43554ac2d563ac21e6bbacf7559465d8ab30ca38ba042ddfe2ee0e106ab556168b0a38590b435d64b576ef5f8bb21ac320e79b1c20e7a98ebb898bf758bb20ec7799fc0835dc1c87bde1a48c87bdd8e9b0bb21f1740955177234dd162bc24295c1e46bb4ac2c12b0d22a90c1d7620e85aed7eef50895c2c5f8b72ed0707156758bf85892afca74ad871720ec72165b90742d76ef10b21e85bcd5e42c41a5677c1d769578a6430c5cbce0e0ff42d0745a843cc4caae56af1fe838af959e6c34a861a8451956bf022bd556b920e29cbf488bf2e6563d5ae8b08f21e672855628c3d5aeab57986958b92d0f34dc8c9984da04859e68b8aadc7587bcae16bf7783d5371326a7a9132472b4a8f5539137baac4652b106f5508f5539137b883246a783b0c87a2a839137abcd8e8d)
(br 154
(br 70
(k 8 14 0x3ccfb2262549b286830915386750c5df63ec48c4c7da128325641a5441922a77faac3dd8e478a322cf712b244837fb1d4212efb22ef708b3ba2e4b9ef0b08390bfd2a4acf31fe3dcc77da855211720c9163bec46522ff53b0c0f195b0ca70c389a0dfe106d71424d9066bc644d906f185845cc761a849512b2b089b1c957fa0df64247f861a0d8f130832558efb3c5e6af1177b853c6c0e71b8baadf628c619064dd468111b8b9ee0ee4fa64839baae161ae54d4441c85febf12e84917426361feab89846e42ff7591335c78829cfe4650cd74ae668b0f155c5c45d5627c835fc261622c91c25e62124cca697136639d43d6723ad1b9599c1371b7ea2a31dea910a7458f526d8e831364b88ad9d5e63bcdf6b9)
(k 9 14 0x45c5ca2d0930c8590926684c2c4ab0e46ab21642e12bf2123d8952368aaa426cfd4a9e58645d1542616fb09b2cc55ccc4d966c39197e3dc89bcc5f95625586ff9688aacc2ce2ab90c33ce2b2d7dd842edf61feab2fc42d520ceab4abeeaa12e418a95fbfc2557679bee5b211097789298684c8dee0c39bc25e6022aee1a2ecd744e433345d090bb86a124dc799771390b0dfe49533424c31af4b0f761a6692a13234de1646c8ba366395e45d0b59921494f561ce47b98e618af425fe85a0c4de1625caf23684a2ac761bcc31e2a8490b10a4aa5c2b86761b1e42bb7da8415695284bf2bcfb30dfe86859a7c3ed665f8fb50b0e2e2cc5997e4358611576a1136419f64e52b3ed6606790bed769585bc456863a42ad9683fde6af1ee7f9e6c3090bbcc37f88586b20d86ff91aed423ac4acd744e46f712312b2d212a1113419772161bfc4b9ee6b92b0f74fa84d72b66f0b5583dd2aab07ba5556a90955691b186ff79abc4a89777aec56a367988329c8da6c90bfea62b4ff3d8849e52d15184d543feab212424da8586c77d8ef454106ab4fc243addf0d08daac8dbed8717246aaa6e0c34f8ef5da861a2eca31761ee9f61946a14091709af722f3f22e46e6e79092bdd3e6b976a10eb46e6f5555c2c1debb86a4243477c6cf62aaa8c35094861620495a2ca961bfd7e0bb4a9de61bfc5dc344f8a70f74893ebf61c5c4d8f357843a54ef5d841aac45a8cbb137619069f5fc2de299))
(k 7 13 0x7785326ca72ecad63bec5d95663c3c7e8c3083638a14aaee43070fb63c243bc619f7451f687a5642ff1fe7e831e867eaac7ba1e2b4fd57a4df63d5d611e4aaac8aa449f24a8acad8717087aad173bcf19892b3bd55156a19284aaac4d8ef5f8bf254f2585173bd42818a848d7635d562edfea113a559ff553c6430b)))))
(br 122
(br 88
(br 154
(k 9 15 0x46449d42106f78cc2c3ec95976c37f8cb0b330cfe4b83f92e8f9580f51e7fb1bee2e25c7d9febb89cb4918f73ae323dcd749c2adfebb1763dd86898c30a647c5dd6979684589594c8f8bbac1ee7f22caf959335dc2de30d2468b87ba2e89aacfb96820d8e20d5efb12eb19770b78bf43ee2e13e59c2c63bfc27c7bace16f18e893c2c216bf186a17b8bf425d73726675a132311627e8ba2dd62570b45deef1868aab0c8b2ec22dfe7baac459237b96955616bf0f731ec64fc9fc8d17b493f42513aabec1544f9666713741a2e1645df6f17ea141377eaae4625463aedfe1769512d55b1c59859a844aa5d3626d56f7898247094f90959d547b93e59a8439a12256671985853a2e9712d8baac4b62e10b2384a7dd622eeb212972ec4d9564f8899fd6645d1939bdc246324b4f7898b320c20dee738bb1df6ad0aa9684ad2e9395e3f516ff11622de22bc8b7ec2c45a1261a3251cd74ae5a30de2f7041a2d0a25c95a048b96bae1a25caf0759ccc34b8cb1d665a568335d5e9517e538cb0cb57a0e8e25caf959096ba045f9f61fb0b3accb8e865d2c5c906f195a2e2e1ccab1f6ff24e24f0b5191642493c2d173988b3dc7342a0c45cf7a5a4e4b52f2b1fa96c747ba162470975b5da23fc2964bcb519518f755c4c1072d8c842a0e2630c23dee838bbed8e8d)
(br 104
(k 9 16 0x799969f11d869fe9b15e4a52d5d9234b53e44c7ba0d36fb10b43d3623b2d4592942c4dc8cff5dafc49e5249e5a35c3fd76571165187a811f6c74185ba0c759e67f2168b1aea39b89b12947506af0c78ea8c8ea524a65abb89a8448cfb8a894a84fa7e879c1c7ec5c4d83ed065592f177ed648b8bb898fb2ee0f2996a549ea1a436160fb398bb43e1b237e85fa46117235dc3652850eb9ba1e3acfd9684dc3de6109434ea9b21efd9189195587cc46b8f75f8f75097d2861f258590f3fc869367ec8eca14b3edee969fc89a6ca5c2c6b9e72794885c3c2fc85c8e6641e5a3accb1967126cbf14938aacfd137ac86596665a4c2e1e73075196aa1fe32e1f554b55620f0b216eb5f889a0e41e175950d2c799d61c5367ea5c106eb17f0ba4c9e3a9d0eb1d70f8690b45c7f9e70f09728ce67f88b25d5620efd1564d9970f5953b2398813b4b2f8e68343cd710735e9635d0f398d74bc8c7985198ef38384bcacd78bd365a52c85a6e7da47332467da5642daef7196759ae48de7270fb8ba0e898eb41dae44de72d9494b48c859fe91ccc8590b32e6e22c9791bf465a932708ba592e20c9b32ce62748b25c26d37859d6659ceb2276930f0f33accb878b730e0e31ca3297591369789cb63a8d)
(br 134
(k 9 13 0x1865d97f0729e1aecb998d761bdc4b666959ae24e6b9772d4652a45bac49cf1465ee49c8b75822dd689d753387c742a27f78a32878ab89878a332b6182751d4ae32f710a5789d399162a27322d1b0f65846cb4f11e3271e287916b70812de9b1975c5c23b0f4b6662fc4adee93c652d43d963dd2b08d9ba5b336189715a5dcb50f89bfc4767e4cd3a4fd334584bb0c46a2c575ee99aac7baa21ee93955999558aa0cad94a866e2ba5dcfc28c979f95e2dd17150979491d9fa8af72a2aa9028ecce320834f9767d083aed3f0faf795d64acc75e30b1864d8990fe955d85da552e5184bb0c30d0aeb13ea312a61aec8628c9716ebb1464b861a5577299687d13e8522e6192e956086b966a31d68e9072b49392ed794ccc659d63aeb3174e865977490fe518bf28577070a3468509d4d75ba324653eeb8483c69f3f23b3327e998b75dbfc42e662fc42a85770716e565fb0f23a958a751a86465965bbad1723)
(br 99
(k 8 12 0x948a38e9571322e8e98696a1e1772978c1c25e5a4b55644d335d846cb495c6446c7586ff21244d2b2275d226979684192e51d1daec4c93bfe3209d2564a4ee122773745a0c84916b323246a9e1ef324a0fe950a394d2afd9683185d2351f2d0a192a6343058ca69596bf428683a3c669a21287c942b4972869a0ba4ad2d40d351b15095a5a99d768f19799197f8a12263c52d8ba2a7f0f74b62e4cd2d89a2a8d07ba349da39fe2a220e9b4725aff4a84890679a349d40c644e847c5dee1ee39a555a5dbf652fb)
(k 9 15 0x475e3591164ea05070b26e8c9f63ed1940bcc929f64d8ad23a9d85a321764ec65e3232468790f048d774d50c2e4a2b4509373cd2346d362a10712e9ba470ba6a843ed2e15efb8aa34f1948879237b90f7fd947fd743de163ddf74d8c9372b3233fe5a951ee3c60e89891bddf61092764e48deebf3ecf18584aae447616ab3c48586f22e3a9d8790720efb49c85a129689d22e3242d197d90b475e2f729a2750991c3e5648c8989d214f11494ec2646f721ef32528e84ea0e32878ad21e7ba4e9d5f9292bb1d78c2c21ca745856a1d7648c2b49d8cca5eefb9facc4b53a22cfa1e30b25a78adc8da48fb43c8596d469fb1549443cfb44d5e4b8eb30d133f84bbed0f7ecb52a22a3ecd71f6759970f46cf43dc85c3d43251967587dd1d0f7ecb5021fafb1fb230bf2359632c8f29c7ea55563dcfb5989d15e4693a810f7658b6bddf61fc8d75a55074727b2b0af469272cd3a1d72d4ab5c10639bdd56464899f72d59ab65213e7308b7d8838ca3c7d97e1867588f7da0e323ecc322a8b28d428109f759862469f518a10b642cfd41a0453c8d16f10737d92d465d62ae460f755a4566ad24622ab99585f9cd23172cb878fb1967d9d7470f755897619972b17f0f0fe518cb5790b3ae12d740a34578eb15a3dd06fb1172324e87cc4578af7d8ab32e1e91c551a24f291163ed5f15508971f6599867f49c2bc977dbf65a1063ad56911d61f6837ba1e7322c1cdf675986970e63accb30d024ad0f51d56af8ca569a2cc5b89f859e222e329d1e23accb4f9f4598eb9ba5a3accb2ce1f491d6598cb2cd6e7f9663b17)))))
(br 142
(br 70
(k 8 12 0x264a730c3ad863acd31ee69b0d0aa110b3acd35b98613f61c2d72f10e24d891538911ff215f9354850d0ce41cab419aec35081873986a844cdee878c38bbc4658f741d8643ca5c1da641d0f79c85728b1a6435d61730ba79353ac5cb2e2e34cf722c2172b78956af2e5869f14e2ac910ff9990f53bcc43d1399887a2683c849153b4d5a484256ff61bc5724b49ba333b26a90d2c87a6c53aac87a0e1f4a789b4c9994ef30d383919256ab7f92b26c79d2c33aae26c350b1c1d622dfeab11641d0b44d46a161825dfec332c13ad741d1641d4628e4f0b246939235661e2752785bad7e1fc25a87a0de6c714b89a16a309b32cab1ce1e3ccfe4b90b073a5a4e5551878c2c96a1ef345a656ed1)
(k 9 15 0x638879a6a74f8a745c8b31d568514e29c8b4d95631d822acc7216b378ae42fe2e31d4e0a38595d25d6f1731c8595d45e1eb3988c74343ccab2bad363a2f2d6085b9d7171a6217595f8eb34c17e53b4e7e42e728b5bc348782e56f3f1ee9fd74aeab31785acde249cb718e599bc41d0f48e86296bf17e65a5c7594f65bc56e3ad0f1670769a2c5fa4e5b9a63fde2a790a748b887acc2dde64cca769b1e6227c565a6c7608c716e69a9d1790ab422cc7558b308f78a2c2b2f7186c778a6d72156f73acd31ee4e5a64bb0c618d399aec928eb8b84fe16d321aeb216f761a7c565ee6989aa72f734d56b31075d89b10d5b9f626485e626d86267591f48394789b0da6c750869b1c226bb508ab1fe9b18290b4d8f3315618ea1599d717568b331c5c8f32acd3639666f13e142d3639f498865c3c85afcaba4885a8475bc6b3170bf388b91725f9c64222f71489196091722eb71a685ae5e28b4e831c78aeeb2a104c61e9cdc4758eb43d4359558278e693a72acc3d669d689d4878eb26c579d6b79087bb0caf2dde21aebf2ec32e4235ccb78885c34918eb32d6e69c857e9d4586993b3148430e1a2428555a8430dee26b0d75861cfd234d616f14f8879a69d085adda7291eeab21e5d883d3da64ecc45f8f7558ab2269d69c8486842bdcd355a8485865c3c8babb0b4ebc56621678a8c9192996a1e3fd0b78aec8790b78abc32e1e509133ce5ab712e42de221693c3cf1598cb24eeb0a3a5a4e2665f3fde30b5fa75a299))
(br 148
(k 9 15 0xc3434f317e0f385a8d6e033c2d1961a0cd73cd5e3ec41a56c33cd8e7d0f250ae43ecf15792d558fb2ac3ed5e86acc25cf396a1ac35087baac86986d33ec7d92e86a848b9217d9872d5ca547d8659f6d11f625c79bed965718e44d07689ed5e0eb6bc347dc5d7e494788cb97c5d6e494d13cd1712768c4c4ade268c1c45dfa69a32fb5988badc8bafcb312725641bc566106f15fb46169d0bb8690b34cc320e85a5a20e61c8e1abb4a9171235dc34fa2bc44d0796aec246bb86a1450d2742d7610b5dbec8ba16f157879976a120e899e72d5b9f5a220485b4435e2e20cd785afc1af2d8b91778adc52e1693891698fb41d0b78acd3a25442cbb5f9422272128483aeca58e650bddf62aa50c2c1ce430725a5087b90c4da6b356a6422aa15c95a0ab0c2fb41abc6192b3cdf6b92b45c85c99c7d98683172f383a2e420d399986b903ad423ad4e45ae6661ee83a2c699164d5151855ea161a0c40b5c284eead8689d1373c5d665abc5f853aacf70e68b5ca442855e1ef4b14257c55732b1d6205963acc350b5cad8b8ff41c83cac9585ca2c9b2b52b83b4c2855a4d8579ee33a85862b4a730d5629c51c6750b0da71313718695b4e0e29c4b542c389bcc53833830975070ff9c99d06083a5c4d07455e6af2724d5222c64ad8699bc5152273933aad4214e28ed330d4267135388af29d0220f3945542830f789a2e8aa4489a2af35c8612e29109b89921143a5a733541a855afb6384b9d72320ef1042dae8b2a80cf3989bed8eab24e7b9fe8390749e161ef0b4887bb0ceb1ee93c2daebf1963de2649cf7858a348d2d79adda28d)
(k 9 15 0xab3c42062a989e30b3fc698ab56931284f185acc2ec61bacff26e4544aaee470b509e30d1d65988d61a4e16715858b35b857acd5b1709b3f5f6868a322c86aee0e3c45fc9c2bdf6fd2dc558fd6196e8d8b90d7f852d2746cc43ed234dd431516e1f662f185b446984fc35562acbf3ec86b4c909e5721e71342c1eec33ee2f3d21634cf76193f0d5087bc64799f616657bee2e30d2b0c761bce272d0ab3ecf18b8d71f6793c616fd1865c861a5cd360c352a4dcff22f3d10b5f8fb3c5665dbf4246eb3dd7e13ebf2ed422cceb18659bdde30d02bdfa96aac96a1aa16190b4356644c21de30b5da544852a4f855bdcaf1f628616bb12785b4d66ad4c8f12961170b999d644d8eab1d628e2e52d2785afc2ae260cf1315f177d913798d31ae8b1f628683226677f9e6c72266b9e6a31173ce962568fbfd0b156868f363c4e721070b78abd8645c51916ff3ec99842a7cd77ba4f0b5fa8421c734f8ff26cab34c898d34b612f3226146424651379a2efb63ab47f8b8bac918fb90bce121fcaf25ca14344b4f37db1e260c3a8861cade30d1fa25e123ecc378a4e9f85895b0ccb42c09f40922979696191bac0a3514852e1fb5148696fb13330e161064fc352b758af22c41986c71d631caf19ec69fa7df6f18bae51b35))))
(br 126
(br 142
(br 70
(k 9 14 0x10b5f8d383c54539964dcf134d724057f350bf41cad8a88dafd3710913625d7e8b12e5f9e2c35c86993639b055b0b9aa7c538ab26e361829b3dc91c1d860a7569370f16260c1da63dcc30ad699562ad0746586b1186c189b1c32c93afd22788b723669c055a1091e28b8daac22a78c6d168b8f124678a6e66cb0a726cb21168b92f3509b29e76854888b92f3526a854560210a771949b78b4d72247151555c996555366d0f169996558cb13b5395645b4d721464b9ef231e28db4d373558bbc1f4123b8c6d7e9135d462fd13172244b95fccc448914057e404cb175587fa2c7fa9c48c919233ec6e9e173230658abc4bf46666ef17e5c4ca8c9351f56280c5d960ff3c5173bb2c7fa3678a9c8392398a0242de2b921641c559730b3fd223fd6246e02bf61aa45f9230c791bfd561fe48d46bf858b73fd960bf85aa47faad8650d373bcc314987b2c919e287839aac8b9bc2c4fd2e2ae1e26cab63c4c7f8ef91893bfd962fccb24699aac8dc1d8626d0f152bf1377f90f4fc458e7375baae17553a82c63665bbc12e5494f23618a9659132931b1139cc8d56ff0e61cc8b28e461fc6b8d79ba2c9ba8d7e78c2e6ad1)
(k 9 17 0x55c044d98e598ab77bc444936245011ee9b4c89f94341e367b8195331baadc41af1b92a666188b2467baac208a2558c335c5f3bccb1b236ff4ccc485a47015f89f8ab1aea326cc38d8c345afc29d861ff1b1170b5f92342d1b59a65e2a90c34b955186a9559550a79cd665ccd5a63bd552d22ac9f3fcefaacd42173f0df1baa9fe20f1b3dcaaa2d86a95f865bbcff26f0b11e6596622ccb7f8d332cb377d3c18735859fe77afde2b10ef42c2a5df33aa8a90b30996baad52659291924a84a2e5552521243cf74254f45e96654cacc16639c6c93b2d7e08ba6ebf8d9cd562e4bf69bbd2231d825553345c69c94929b45589fa6d7ea9588b345c4c8499ff55428d332cea46e4aef78885afc2a846daebf32aac44dae21e653c52385acc658ff55877aad1992ac4858b12fd960735fa44ff12e63a6c8db5d5641c52d275fa470b2b29c8acb5d19928399bd23aac3d667568a742ecab202d363884aec5dadc4eda70177841cff43d235da0c5da5c3796e7f897919651cc77c8d22ab6885d9a6ef1a64264634f02b313e43cd31a74f598d363cc42cd7e1764518e65558ef26a8a8e6b316ec769c048789895485a26918ff35cef3999556d14c8a931cb34cc21677c2556136c71de42e6b0926b1769c048b8d363b044b8bb0c7419493ca6e1e1de9b1769ca464dcef39bfc5db5d56d13a91715642517575a6c717e26cab91955698758cbbc85859a44851367555842522b35f87526c89a6eb331c48aaaef69cd4464ea13a9b4b83fe327555b4562ad))
(br 148
(k 9 13 0x2ac48976d31225dbed0f3c4619ae519192170f3ed5e3050f1f635d567785dbed0f599947da8e6b9173ee1e795ca543c566464d343cfb22ef157846d4eab42c8bb2dfe15719016e4b1b59bc5ae9d122879ae11522e7da173559a444d4ca3c8ff63cc55a9924a16677c547da5b3556845bfc86b0c779175990b41d863bdfef1428971431868bc7d377faac83b4c83a2e9d90761bec77a4e3ecd3578839a6832ed8648cc37fc6445d5e232ab32cbb7fbc52ab111b56a1e2b58e868879f683ae4618a3156b96ba2c858cb87c3430e0e26cb92b5f6c70cb9387da44ad5c9aeef8a8830c16597e2ac5f91b4dac5de9135c2369da45de3ed8ead09cc8e2e6590d46d236186bb2c45d3b56b4dde45e1622c56bbc2c55ac77dae66a0cb87865c3daeaf0fb2327da0ec34c506196ff26e1eb116245c57bed82ad0af419ae8784dc3cd71a67dab58220ed32167d8d33ee0e831a6ad2667da2f0f58ae52a8d)
(br 88
(br 154
(k 9 13 0x5fbfc2fcfb39c245fa4434cbf8585da8f097d9232fdff691225c884c6df62accb23cd110e61956bf2e6162ac8590991a36bf7fd548591719649d1741c2d86106fb42d721231b187177fbc42629b9184dcc5f626c8da44b927e8dbec46d56ff0ff4dd561dd3725df62e47769c2eaa44c58556ff07b9a663ce4bb89bee5a2e426d72fb29e2e4ee25d370b22eff78a544c5a246d137d859afd13055bfda28ba132334c8997284beed244cb9236fb10991899aae268dbfc3fcb926f09919378d8bf93c2eaa26f0944c8b89189a12fb176254c755bfe5aad12a779a215669c4d72424ea42c89bfc7fa16116ab32c69c2cfb8bae40a3688fb63c8eab094184d9ff310ef4d885cdcfb39c243bd563bcc77d8c712e42bbda6b9568a71febf0a732cee22d7e56c5c8987888b5cb4ccb15aab8b8b91dc65956bf12e7ba6c8d956ad91bbd228d)
(k 9 14 0x87acd130c345c1c41d2a89a122730715a535cbec495ee22a4ad645662ab912e63c4d097dcfc595762748528cbb84863a368d61845a36c328a92a6dee1ee2558e8db0c7b98e5dc4c2ec97216ab097db4489a122e43a8835db0c4690b0983c3465825e329d46d364552512a494fb3ad5426cfbaaa2a8d055b468a929253ec1f5464d956d19cd962607dc4e72852667da54aca667dc5572ef1233c47dd5672554879f669a566226cbf0bf619f678ace2a454510951d66215753929272569b5504dce68da4f23aaa1e556728d68846c8c11b2324e61afc2fc4bd2b0761b4eb3550b949c49ceac3acbc61b0b0579868d09120d872d4a8af4f4f107da9ccb579721f73961a362a03eceed34acb64a196af10741996c327287ae421ecb106fb34d5e1078aa352d5c90708d9cbec46c8d2d4658695a6c5c1a2758ca3618e778c34261a11b39689d486a7a3bcd19ca1646ff))
(k 9 15 0x346163bc30cbb1770baab46468ba1a7512361c544c556216ab1156395e216ab5dbeda295061c8d5630df6698ff78885aac5da02fb216b8a02d31a67d9e5721f630c5dc2d56d121691853c4da61772310b5dbc457bec5d87dc5d861871735e16ab68a446191730c8bc2d561862cc838bc2da60ca4dc05f6b94a89b202fb1fe0cb0b236ff98893c2e02bf061afc9b859fef10c32cde231c8aa2e8da26b3236bb7d878c2c9b1f685b0c4de16d714e8da165dbfd7ed11a2788d7156bb2a8ff1aeb31f63fde269aec2edfe7b9f669b0e62951f6698fb17687077c6d660e6b355a44638c77ba6e461a2bb7f82bc9169acca8846ce646d7669ace6268d5616ad4c8608c14dc4c7da16af10b4053260b0c2fe16d70fb0ad8dbdd360ad7ba6c5fb5e1651cd7216ad7f8d712355c4d0b2461072355b0423755406167d9019186bc6d0b78aa5873114e2ad0b065618a36ba4e7fc6d7e44ca711345c3a91657c6ceecb0ab8b92735e361871b1aeab8587b9170b2631b7fafd52116ef077195965fc5c89a1624f238d8ff44d56d16088592389b448d9feef56a4434c4dc8c85a36bf2bc22d7e778d189aad8227cef12342d3e46cd377b0485a2626e46d1246305a67db1d5b09133091122f1405a6a70d73c63622cab24e97658809e2a72ada717778971094b90945cfd1b10656b1c4191b4f845cfcd3808b1a446987332d5f01328911a7015f820d5e255a70156c5df62661068b918ad35e36ab0af8bb2c5f854a45399191778b0dfe2fc8b30c7d9a620c9135d5612e608eed356c5c30e363c4fb578bf35d16a90bf3c62e8480da5345cfcaf7d89717f1b49d869f85ae51b35))))
(br 86
(br 142
(br 104
(k 8 13 0x1071fe28c87aee0e5f2161464bb5de675cdc3ade616f2b21675cddfe3cd0b2ee0e8307325de65191b55885c6576246b175bbc41c4dbfc995085dbbc9ba32ff5584bbcc50c1c759195d9190d2b755bfc558b74b8bb25d62ef32d145881065591bfd320a73bc46ce73784bac1073726e7363bcc4dd830b2ba18e9b0e631e969caacaaff46cd44996675846cfe4b8ff60bad5610979a5c7f8830f34cc73a2bbe12bb27e9c9e612f358488f26c9320c4ea5dfeeb8c85157663a6c31d568d055bfcf3639075d8c12edd6831de35cab3ac9093a9b7f945119a28d726e42ff2569bc25e6979186393af309d418486273f27536ff0bb2ac976b85f4d9073fc9b3ad0755879d49b8559d73714691c2dde1473743e0f15)
(br 139
(k 7 11 0x42d0f0eba3846a44de49b4c638bf8d8ef3dc2152d77c6d5623624556f7599374661613e41963192324f89f60aadd60ab89bdc8d91b48893236ab5cbbc898ab77bada7350b30a15990155bbe3614246e02ef18e24e562cc938dc1da62ac55a1e50accd385823c1ce12b79bbbdd715)
(br 132
(k 9 13 0x43d1b2ec7b9374ae0ed31375088d6084d66ed380bac868d73ad825c91934e8a0f26906960a3469ac50a3cc79b4d0b8a84d94669c2c39972f311b48dae23e56eb9aa7c9b847e4695bfd562662de568310f48d3243c90c8cea9b12b08b3b41c1d7613595bdc95a8a8ac1da61159dc1c4ece623620e76d3a284792296ced1b9acdc4d48aadc8d465061ac1a4b68f2764d66e8369cade6c710b34c88a43454566e48434d0b2dd1922a45062ac4db4c9bc444da84ea12250d243cd6e859a7372166983cadcd342ce6834c842d7e8789169d24478a1216bf34d0a2ac7bafd233726a41d0b39a0d622dd2317f0718ef312791a6f0b1237b8b7264479367583b4e02b325685859a44469ce364ed1b4ac86ccc73758399471b1470b10651bac799465989320dd6a10f728e1628cb12ddd61268507588a8a4466a730739ac5636ab9b84452195aec6397618f5b07b63cad2ef312e8a897266734557e0d2ff5dbae5a28425c99aee8a2eceb9aac6320e62c50b1b28a4051a26a8d5892458873888349ccbba283c9852711a4c9ccbb9a9552344fac50b3b24e4b92d5d8c723447cb4798091f4ac95945328f33711b9b8b995d56220bb25d37554649aa35627504db1cbb26a8dac9154d5321f4a3a6a9b58a85a6ef)
(k 9 14 0xbb0c18392b7bb4c34de69f0d314669cfc50aecea28c4062ad346aa448c3fd2346c4d463fd76235e60b789bdc12d809ed1e89c1da6c711346463a37234d88da46c713f91ac5462232d5d863a84868a389976b10c79f9770169bbc3dd563cc89bdd8e31cbf7f90f42ceb17e26f0169aa487889cd5eeb31ee44dfe256d343de6c70eb9b9114065a405a6ef3289f2ccc71a685bbc21eb39490f34d8ef38a831e469b0c750bcc46cff25cbf7789b25d2363aec25dde4f8f72260e72191bfd8eab15e21689bdd56216f75facc9089f2ce16163454540eb493d936c722aef16e4dc860e25a8f1765156e6527cef10757a2625b474d5234db1e02d3a7a6441da62464dda70175880bac4d5e6d34f8bf132d31e617f0175890c1c2367775c05a68d5489b23648d56ff08d26c214a23c91b1b83b4c22a7b8791b4ed0f69bcd8e1feeb11b4d863c6d561067fd547fa368d16e7975c8c75c6442858c34a2c0676d377a9c559d64d8eb26da612eab26eeb7f90f12b4dda71126e5c8b989bdc2ed7e35d1a1af2150bfd52464d314f0f0d34ad362ac4ea429b89bdc518234991d61f134d889a3e830ea4ca6d7622653a3447d061de26b7226184734c94e9b55bfd8e3fc91a330b16e26d8e26f0b2469bce485a1b193a8971a6bb31d32a10bf34c758991bcb74dc8e1a1464bc8e163acbb4dc75937230f64d9d61a4349ae755dcb5ff210a39ba464341b5764bc2e320eb26e6b0d69ac5df33))))
(br 138
(br 136
(k 8 11 0x3ac77c2c42646f30b33460e9b9175c8f363c3c28e16548d7425662e509212eb77afc3ac95c25de1a284bbe16ab1724ad8e27dd64ac9f31de6264a2972a91324db1e0e3ac1ee9629a7955495cb4eb0977b4c1958e31cd309b96ac5724dc77ae44cb1e1222e4b5deab1de4d52d58ae5d613f34d8e9b0a927d72eb878639745c84da0d8e13657b1da69f26f0b1d63f98e31da6b19d93f46c41b1c5984ba0da226a4da0d8e4d52d77c243be8a51e36eb11e498794a893145521a68f26d8e4b4794fae4eafb)
(k 9 12 0x1a675c046b9d65cc2c53bcc3cd822162e5e6c14f896bcd8f0909527ca924427e62515c86128446e4679a458efb109698d37d8fb758345564261aeb918fb43d370b350d6477adc75a132385884bbc5d9d68d88d4258e3ae2efb1f634e8a8d884c8cd308d8995efb63bcc45df6426463ac6995eb39bc2e6a991662ec9b6397e26e1e0a14daccc769887acc879a6c77989babc0fea190b1c950c789863c4d5ed17d818ea17d8913465a69c4dde2568b9e626caf7db044a8f39389134cb7306266bbbc48cab8984db4e0e43de6182b91359dabc438af34e6e34caf90c4df6c746ca44352b91a6a107231193acd5a244cd345c558d78d8d375c8c5995628c83758ab29a9abada709212758a33ae6e266d73ac9ac263228c25d3651cccd191c2dde1a2a30ef4c9a2bb1a2b3050c6d67172330b12b3bcb34da168bb4e0e25c9f212b3212918b969bbc5ca2620d2334c8ca474d84b1de62cc2e69aef2b234d09a6b1c12eef41eb30b09769825ca7b5b4dd71716668869b1c8d9a6955c91b34c8db448d98269b1e27290bb226c73ae862e477b1de63ae372311b12e9b18e8da4626154d31478bc6dd622e7f4fd2d22e63c6c4698e4ab4d724dc4de372384cd5f6b1))
(k 9 13 0x14575cdc45dd70f15649d6675875d15095dc8c45c48dd68bc057246c91c4cd309f2158268bae122468dc2c8dbbcf73ac758c721701345ff4512380c2533351fe09796ccc609a30f0c728e5aef25a4d91755bde26254d1858af11760ae5a61feab15e44d0b93acc579ae4a9fe0fa90cb5debb4cca4599462e57612ab96992328cbb1772723226ca391c6c4d9332672345d72d37784a51769ae4d71566992a4b66a4d6168bc4dee10a399764bcccd10ef999a30b26b1775826e7375cd420d660c29b6984650675215761a3455344690b3575c8e12156851565da5443e520bb5b9df3391961968bb3ae336512d999a25c8bb3ae13357fac4939fe2edd607596a6c7f9debb1338cc2c4ce8a2764622e9522e7596bad2e3dcb90998d9eed712d3492d58a16ff1de45c4fa64d13be5a1546894f458cbad562ec2cd0b7bb5c4cd76ff0773bd0691877d0d23538a999bad7e1f41de8b0745c13e58cedde162ef75a9da711)))
(br 134
(br 74
(k 9 15 0x2167f9d6a11863bc61bfd8e2a5d620ea15dc8c6b9d67fc3c61982789ae2bcc3ac88594e32e2eaf0bb7f9eec328ac140880aac3dd8630c61a46bb7fa8475bc5323048b92b0eeeb34d870126685875a16538bbc48b9234b5fe48c75cb4d380a05733516621632e1eaf30c25cfa1a70761aed4243cd311943d2e7d608779ee96aac41976d313669c3c5792e879075da857230d0f1de30e0ebb4c819683b0c7d41abc48dae41cd743d5ec10cb57a1e43c9b608f71ef2b41c95a0f0f50ae51b290af2ecc30759a481136c396ae52e42c4f9a43de263bd236b9d63acf6266164b491a5a9961aa445986116ef9187794c61a6e5ab9558af25ed7176eb1074195645c8b3a907156ef42c9b34ae5e3111d615645ae499a369b35c329334dbae461f491a6cb9136eb6989993e45e725dbae32284136eb44c4db5e5235e232d1133b9364fa56d30d3276899d69b94c3c618889f54575c65ee2cc43d235c88c86b9f6473341aec4588b9b9768583de1693a0c41aee322368b31c22d42bb91b0c42d1757891aec91ccd175c893c2c85ce4514acb1d1657cac21c7791aed86d3838c31d683256ab22e93a66a2c8c26d2e558a125c54aacea2e4659fc9c8c34ba6d06186976b8972ad772d08b3acc33a88b30c8b89761bad0624e83b0d77192321ed360fa8ba0d1348d961f519b2c3dfe196698830fabb85abc2edde088a470b5dd3cee246599a6999358bc2e563dc99c2d364cd1783ae48da668b91b2accb0fabb91b5c939339a9451373391841a64a71766ba324da57338891908f959114d506538bbade2b1)
(br 142
(k 9 15 0x2fcb3444a13c46b9d6266bf7f887adde28b424d1075996bf68a34659665fa2215eff688d717e4cd6eeb78a6487a4e1d70fae8759fe779be661d665bfda232d23196ff3bceb84ac42fcd3464d22fd32162f741c2fd3218f332330920ed158a0ccb451267f8ab2648d918b92ce1e0ef919266b9fe995f8d32fe2234c458d28d6089b1724da0d423bcd311643ce634d726ba3448d666988b7588b3ea847fa9e998ef1deeb84d5562272779ee6bd3d1710ba78eb3be6765266588eb4cd55e285022d2e87add3643c45b4d7234c87c25664cd7e1de7bafc3c891a6d192fe8b3388909109b2a3443c4dbae1355109a2aab195882ddd626e69ce4fb33196599d70945d423bc4dc2c7b9363eb4c6b88b5c8eb5f9363ac9308b26e16b7aaccd177882334513665d55fe464a949c4da5dd6b10a2cdc78a0dd624eff65afcb3689d42fe2204c8d2bf75962efaa824f5575afc26da6f7344216b35f89b6989b2fcd377ac4ca1a64d8599a6b911387a6dee49d592ddd6755087bccd1b3ad232a697a7e918cb3ac9b99adc75a46266eb5ba644cdee16f3f49dd7111262c44d9a59669ce5e325)
(k 8 13 0xea6bc2c7f8d7858ff75afd0f1457f8cb8490934468afdd7231236b891c95d6f10f15542e5066ba350a9294f34475a5aa2c252529e68a4b0b24b173a849eab0b26684a8b231275092378c969a4950744c7793f78b5c779ae68bac2cd0a25c42b5dd70910f8495196909256eb8c8d110665c2646ffb2ac416645b5cd23fceb2e428555588b946a0c5c89b34e261a68b45cd17585c97eeb16246b2dff0f42843d42f792ca42e50a928eb11934cf1579665c9ec409330b0f1428f192925aaac5062e46992d5f895afde22aa495e2bf42bad3e0d377c4c4b8d15590b5fbfc78841bc497478f14d9a232c9b5b9332aad10ca968992a50b49eaa78c957eeb0a949ceb96aaa6993332cd312792a2eeb78ae4eb11)))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103] [] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
