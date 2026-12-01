import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4`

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

def rootR120 : Nat := 0x2000000000000000000000001000000000000000000000000000000
def rootB120 : Nat := 0xfffa00000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([107, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 101
(br 123
(br 124
(br 146
(k 9 15 0x5b85b21d36bb16eaf07d558bf5187fa344d493979e6678519b49da35fe9b5d896a548d04da6a91b191b44cc7a393595840a6d35799f55e9918616f133fd8e05548cf43a92b67840cede69b05d48adc4186328e8b48935958a3c4de68d57a840fe5b9368936884cacf3142799fc6192f3fe5679a6cfa2da3fe5619e81abcffb18afc4de6911474ac57e8aa5bce2623681aed2b7fa2451cf38991b2569b7fb451ab50ff44e7a3fd314265a2ec8329a3ccdb0917679a6c79b0c20c6f11eaba68c327a6f2ea45121873d032a0ecf4898f470cf578cf7fcac618af46bcd42a91563fd425183ce8a3ccf41fe599594579883226a2bcd028d1067994720c22747a2cacf346a855e14689043a8ca77f8a3d143ce8a8157a357617420dfe29af34d89b912f3619b552c50f383862a1c2e902f3579031f4285525ba86914c58630cf314b798ab3cebe8d0ab9d943798ab3cebe9b0a3d7d86798a3b0c4c69af337aa42bd8652de655b1455a522bd3128698a469a51c45d7d0eb7898c33cc15f4d79a765754d9786f07779a044395711afa6c4983f95e379dde640d3352d4361aa428cf244b14206d22868788ade12106c7226a19ec14e7b30d52226819ed1a2c7435356e2bc1e51ac728d8a511094c49b23689a068daf96353537628a6ad4a6a8c1ee9ac7a19d46394d50c771233d4d8774f55215e44d8e57226819ed1a9918e22681d7c63947434d863d0c8da2681d7d1a40c63d0d6e28ca1a76c762a1dfead)
(br 137
(k 9 17 0x50ca42f437a341775f43d1ab794b442d51228ea3216b53e94754c2ed123a932ff064a256a5dd7d1a42ca7216afaac55add9b3125626c53956c728e62c503fd1c932de521e60fe9156943a38bf498bb24448ab56f29688992d47fa3451976649525a90f3cc913255610eb52ac9a14ebb28c505feb52a51a1fc9b29cb766a2430d9a6494618e913255642d4711b0f3256a7d0b7878a343cbf55899d7c4c9230f28e234715bca4a386f234ab5b9fe893fab66214e156ad6387fa254626cc354cc58b4d17a4a5e69592b25250d0b9ba57495684da173702b4ff47a183fab6162b56f290af85cada2146569f48b1925254d56cdc478ad1168d57cad8b150875689110ead2ad1a1fead4d8bf1226495a7785881af46498c1fd868b62895a9c48479d148b5385b2626f568c551a1c90a3e52d5f9898a2a91f314f29b11f5685fd0c1dd1a5bcc44396f1f68a45760fa8fa448fa544a50b3a84e5a30b2dd22a107f8588b508ff3ccb78fab4324ad908a795b155e2ac7f95e29f0b5582ad23315ba54618915ba24a18b72063e244408ee7f2668b98ab59a3252b4c45d90b3fc6f56a6c5098a56abc4c55a64863121a1a628b87b0c1bd1229cc3508932dca7142c32641fd7a4c5326f56a45533d)
(k 9 14 0x1155ea6d6a1bd0f56c245688d26d450fa46cd56aff04550f50b3e6a4f5152068f15a4ee7a96a8616af1a225430e5224242d22c3252cd9eab48db44d614d94ab44d55ed10ad6692b4a52157cf4fa4b442e9f3d28a9a94996821691a7c850f9eb0d4250495a43450ad90b0d0962868ad4c75153314db1a56999e642c67bcd872106f2fccfb18ab2dd9a1f4a6ab4a98c6c961c6ca693308ba6c6d862dd9b0f98c1c4bec64b5e658c97cac5697654bce0a1f4b6b14d10878aab4408811226498c2450f31bccfa68cf55e1f468af49daa65b652ad2562f5a208795cbc24ca1a1e933b56c5410ead6895610354d2ad1286818b6a1ea6ad5bcb61215735126112935a935255565bcc42dd120b1cd502f329c4d52287aac99a06b74acf426e623cd539686f24c4ec81bccfe819e8c740d6ead668a72845dcc4c534415251b258a2f5a25255b152125085dd4e620894c50f532655b2d2869587d1225d89156a64d181cf5ff1f)))
(br 104
(br 103
(k 8 13 0x9b129619fe9d12218e1e80a8c30d3a41c8aa0f273fd224250b43c50e1e50e5e50e3622a9a9f64f0151af47a821f2b85848cad0f9ac2426a2d9472985bd423e4a4265643d1b2a70b98bfd3abb1435d942b720285907405e640652495fe0771ad22bd12b9a94d939f4a322a9293121c26263959f66a9d84ad442d3612287aecb7848912ed1b12287d0cf340c479264dcadfe03788f4d4b60e8a9255347dcf6c69106f26e4af304e913314f5170f61aa41dca92d4a28699590f7aa568620c751063acad42085ca52254d0c2530348a1e2448395a84ba41d6725642deb4320e95a865a4ed2b0c63fd069290b43deb4326a204ff40e4a204751fe7b95a853a24f154d44897687ca41230b94bd44a56b0108aa1f433190b8193526b150de7f9030b41cacfaaf)
(br 138
(k 9 14 0x3f9f57f1323e0fb091473fa449b5f894a1264ad4bb23e324fead05191c832e94349d92275079aabd0f3b15e8490f1539dc1c48bec57856a45f65fa1f1394adca58c92de9e0bf1fd3ac93191b21e64a8f134589107f2a68e6496f1317efba991b24e54d4e0ac3084cd65628c95a022bd76631469ac2445b268613a56cac3f94e4bc9c1fea620353a1856a6ca995c25260af426bb43048ab61257d4d6e21e4d60228c97a9d0d872f16e0a389a457e20c244b651c4d5e43c53e26bb15e4f5222bcc34eb249e15aa3c4d8e113424dea71762b44e95b0997a1c938a92d4bd84a3c2c2a6ae293488b51bcb8a4d36bf05b1bd0f398870eb0941abe570b05fa44bb26ead498b741a36535471330f099b3a92ada18bf4d417e4898ec69350c318244e649aa57652d375684e98d93538f86316f530af24e9d318b52b47f13abf2dea73b15e29cb5a9887922ad27484992b545856a658f43808ad1a4879fc809769b0bb3267698c2c4c4a144992b7122244fe2e33d34aa626ff)
(br 131
(k 8 13 0x23e5fa5e930bf49c2c2b54e126ad2f52ef324a15b31a6a5ab703fd7cbf4982b6624b542915b87d49c1be9a1be5aa9798bf17f214b617130afab4fe5f90e0872455b4529f2d0712455b4d5b92724e9a9f496a9ab713a49c81add5a879785ac9c5390f2fd3b35093a4c7f1be9a1bd0f39aa5e709098c2d4e25e9354818e48ca431e9b31468bb32494a465aa95bbd45096e4bc9721ea726a85afd3a12ec9096a465279879c95294b521a79bc93a4a4a49d90cbc82853a766b0f54b0c9a93549e5e4bc22c915693b29123274d5861424a5232d276978972549128652ad5b83e9ea9aa9b2929b2113b4892b50cb616af)
(k 9 15 0x1371ff43256819ff211fe7d9eb0b2165ba5242cfa2fcf33fc5b86f90a5b5340e862d5f713082addea6189d23e16b1b9ec145a8992a4da2d4c746861c6c79c3d3b257f8ff0859e6bf4e96a8113ac38485bbd450e027db0c246863ebfc30df625a94aa5eb0b04ebee4e1b4205e67fa764b090b77d8859e64dad4a9378b742cf33f8913ccfb1f57e495ff13a6a2411f5bc9c5bbd451df6c3949e60c3a6cbcf316e29b29618b717a5bcbdeb1b47e0249c61c6d2b47c5d8bb5e9522a56e30ca1ade36f5828f51ea7db0e1e4ac2f66a968b73ee9b2747e129712b17f474981bcad3f97f47325862ec47d0ead122c95b8549fd1f2fde62b456b0c25d5ab72722757664892a9a6d56a572f22626a9d5386f1fd5a4d4c92266f54bce12252b703693aa7318b74588d2a4b74d652c309d5d95a245520c6a714e2766aa961bce1e09b9599247d762564ae769b56a1c3d6422a6c98f89b25ea995a4c5484acdea92424863ebb4dbcc2b4e621ea97a8bb4dadc798a987b0e0a2dc8991a44d3644d6ead0da46cf344d1a226955b91310e9b2dd5abb21e2b61228689a9d92b514d539363f864986a72fe3630d5d14e8d1333587879c949587b30e1f3584a7479a423cd2b84818cc353b2636494798754f4d34d898318ad39d0d1315192a6aaebcc4f4a1a968da354e2245f45b0e1ea97f85b976ff1461f56a4e94d4a522bf0f35f8a721eb714e47b25524ed4f59d762c74d5a93c56830d920da931bd22bf2b5460fb20cfec3549134850f5d83fe9b135a9dc7a8bf4b626c721e29c7f936c75685b1fe47a0c6f1070f5d83d89b37a9c8f1fe97a1d6a126b510649a740b236d353d5a93a9b5fcae1731))))
(br 129
(br 103
(k 8 14 0x31523114242dd2228497a368914f8d9c4c354c749e95e14262a44f361a13072222532b0b73152295cbc48a5679c9d5e4bd3908b50952f3618b529aa916e4d4b7479f69d26a2929d939f45492f4d53ac58485dd3c9cac6b997f2750c9acadfe0b23692b27095589421fd322d4479f69d44cd42751250adc359f63693a1566b05ba46968f3ed1253d4b5449d50aa63b2527a4d57a2848d8831dc59284c590a347d5782f64f291422428d6293d5a97b2f6192f49e122f4a3c9c2c6120fe2ece34f4ad33352de3b0113548a029582a9f4579769912b2de5e9488f3ed079aa764a27295c244cd2a2dd7b29859271ac0b25da2d3a2746525422d3a83588b12bcbb4cd0c4888b3cb16422f4bb2dd2916e891161bca7a2d1e1134f3e9f6b1176478b12edf659d4f23e4e4ac5d91f4f85a663af5)
(k 9 14 0x1114245596e30e7b1d2428482858679c9ca7a6cb78ec049081bcfba3cf442686b730e524cc5791e7dd1c3f8fb23d534f30cb78e891132bf04ca3c4a97a7d1526f8ed3e16f511d53dea1330b9587fcde4a898813fc89c044dd4f85836aa5fef5478244b52b5ff251e7012527fa16f5a18f52b42b4fe4796f1d7d890a4b136290947418b2161a1226cb78ec0423d6e2dc5696f2f0ea80992c38d83fb2435986a92de3a20436ab484af42ecad3697a40a643146b97847c769ea985bd52e30ccd4240de819ec74668b78ec045b89911f0906f30d5329858c308b649774f252fb8d87f8b12a51f2b21654d3e3af513597826ca98ea05356184e936425528113a54cd5e641447c744051d47cbd6e2dc8daec2ecfa1fcb72c91eb50bf9396e1ee8662ab49baa5ff2515251cc911ea9558fb2fc8f11e5f96447aa56e156a917e47ade3a15a54bd4c50a97aa7b1d17695c95ff1344d34808f56492724f011eac9af9132267f12a54abe8e4cd4716a92a8449deafb0ad9e8ad4f6a71f5b8970bd5095a9120256942b515aa924e142a9a387d0dea19babc6693a569355eafd8657cbf32457d1c99925938afa3adc2b4c55797ec3888974d4808ad889514d64acd0bb92a025455b091515795af50bd2860264c9c5364aa08c53ee4e2d52515afb6690125ac509d5352256c96127aadc2845355ec54881de6e37abc35a1d5a2dc37abc9780862abc0eb2d5358a9764b0e5e204579014a52f2706f96a529ab342b4a16185e96a569429730ca6a7aaf93c84a898a28255abe4e2d4bf24eaf6194d29a8123e15f2750cd59b2518a1526b24e7d3153592c25e707))
(br 99
(br 131
(k 7 12 0x4ae122c4a97a895cbd1f136bf43c54bd6769312926b0115f2ba988fcad0f9daac2ed639d90912f47d5acd99894d3e264ce42485294c501073978cd3d4999cd1394ab6a6b712619a7aafe662ec285315fcae270b0de8598a3e845692928931be62a90a72acfa98cd42ae6ac58482366a7d2765265a9aa843d8de9ab155e0af92a350b07d2264a9892550cd59af3)
(br 138
(k 8 11 0x8ed4c8496e16f0962a632f2626284262287212b756cec28d4356bfc98885a76ad84bec425214ae5e25e5faec4450e3ed6ead1272b9d85da0c21d8a5fa8c2661f437f8992a5090a12258a2455226490aa51aff79c944d92b8e91d25709979093149acbde6131aea924266b437fc044d95a2847d17e87a25265585da1e8921ead5b85095a26d12b78e8a12b456a92909fc5255a8d0fe3795ea911298a5a1be56c57992b26e2bcbfa4ab44255ec515d478498acd75327d5fcc616136588bb6288756d749285da24bf2b48ea6e629918a92a62a90fa15a8b96846bce62224a992d25ff13)
(k 9 15 0x7f82cb34ff878a1ab6132523a4a61621254c9454cae1ef5047ade3a9594387c047fa1e85892bcd0b1e73523e1073b26af392bfe121565b9fe1ff3579c942ae6a4d9335bc048596e559f6f58e82de872f0ada1bfc54bcc4bdeb0b0b73cc7996ecd0c5958ad11aa72a4498c6a3a1bfe4a4bccd3fe021437fc95eb0f05bc3cff928ff7a89b2de031d1560ab92b15e65bcbf8587d9574f43d6e4745698b2d21f257fc4e9a8914e5a8bb56880ad41f487b3652ab079c25764ad4994ab5223ccff2d49aaac79a16217537fab53211a26e3a953141d63a42c53c3d1af51fe0e679bfd76122b794ab5523145fa6443deaa916a5b8959e70926c8786f8ebd5528f09b4c9521262650e5bc14ff8fa16093669fe991257aaa61ebb16e2568f0ea51d32bf858ad2a5e61a437aa4bc89b80a65ff13368628bf5091356bcc8797e26494a84a97dc2c5a816652915689b508f554adc5a88991340ce55a16f391a54242d2b43d135493b47c95c0480c4d32ff2f92f3fc4d855ccd6e3cdff1d1354ee5e7f866cd5e63fe3f0925e7f89da4c7a99ab72869dbfeba286933fd3b2ac5a4da4699af39ac3c8e8534de55c746695b297ac2c33526334ad43d6e2de3a12b476ba8f28ebf859e60a9a0cb51d1325696a54d34a08998ea762d4ad2a69b5d7fc4d1331)))
(br 94
(br 122
(k 8 16 0x2447f07da456f534ae2616f4f2fe17291531d10b998859f487bec90a1f434990f618ab14d9d9054450f4252fa192f7da4c88a5228c3ea8643d2f7da4e6b0b11d85a5ec33b8b716e97a1e9330d1642c1ce168f4bc426170f95a5c99a1642e5e0fa45c9ece244bb7d848a032709188cbc458ad404fe2acbf1f6b748ca6a62025da1e9320222e1f3330e6a156912ec4d6665d9f430d52c59092f95c1c286b15d88b11e9911f0909194a3afb30d3a21e6322280a3a87a2d46cf)
(k 9 16 0x7da134933c44e5217679c242de1279a269125279b36930710f475f69591d2b2913cc43d862a4c38ebec07f54d4d2279c4c89cac44c2dd0ba797efb4891f7985fc4e57498a90f0c624d871d678c31d46199af30f344421d8735ac9135482de9f1323685a6aa9b0e52910c344c33e2217ec394d8d2244e5625c3fc4c33d16c3335e74983a84a19f626cb7037c4cfea90930fe9154d4c3fec22fcf326effa49f68b1532b8a91d257091524be12fb4b895a4cf344cc312999a264bcf3849874983ab4839f629ca97f91509154c443c91121f351232154c1d8607f54c1c3fd5223c478fe37bcc5d9e6ffa4c562643d1f25f2b226122bb2b63e25e6f25e79a3e5715122cf2569ac1e12c50c3878558fe2b56f29898b78e83ccd228652cd26a4d5432664226d3594b0c4cde65b8b72a695a465230d331d12b8e92b9ac252e2261fd365bca448527798cd1431323693b0e533d099c845fc9d8666c1418b333ce1249c25cbf43d173361cd60e4d5274ac7d897a6e3a8992f6182847d45bfe92690879d89397823e4e9aa449b799272a72f1161fcbf31cd58617f5317f357fa643fc7fd4e4e25e5e09b2689b41cfa991163189b22d1e919a8f34bc5f8f347cd657098a879c545acd449ca7c6d465a92746d2b4cbfc26a992869aca56a43c458c650e531b51b0c7d8914ae5225f3549d2b4cc744764e0fa5b98b53978992c4a39a91d12f353149b95c259f01))
(br 84
(br 149
(k 8 14 0x11f3324b0f02626d62bccde0de55c2cf347a3e1bc8a9e71d0ad5ac265e9b0ad8486f8591f23a899bde623a56ca52e1570b16210944cde6d62bcd1e910979792f0c54ba630b8790944c559222646f36c2c5341be9b3185a5f0f47bd47a98a14b79d6d1218a910c5a6c3cb5988633cc7a98b4d21e18d764754d89cc54eff10f7a95a6280e70b7ac3d2e14e92a84245e6ad1e655b162a1ea8f94262aac9295a5089162bce0eaf1264d95e26ac5848931763fe864791d5098a910ff8e8c584a6c79abe4acf)
(k 9 15 0x4750f1e64dcc42d6764c4c579c542d4c65da3a4c5e6ff26262825c898ecf4c50a19e9133113d8eb3d2243c973144f63a4c61e892361133d8ea1ecf61bec7993618af3578c5848fb21f312627993d87a840ab36a5d92455e618c8da2e1ec561c1c1e7091e6314ef0f9889b1561227779c245361e8da7643cbb3190f79bfc8e909798a787b0d120a787b0c3169a2bd3af38391118707213631fe84aeca694b4cd3a84bcc2468609d44b0e622661ccc3a5a26130f16250855d9c6191422d8737448891dca14ec759f252163ec94b0c8b888319b48d48883c448392e3691a41e5b0b6487dc2d7625c8f1564bbed318e94d26661c1c558c63151e5d86361cc61ef504ee7a913ccc52764ecf348ab62a1e69b17679bfe6227a9105dc2cf34dcc496853e5267a450f9e85393b2f2173d25f315681dd2e56d6464cc4678c69162b0e0e3142467a26e9e9bc4a4f35a9327f1fe879374f4de8b568ff2ad8b150f3569426282ad22a121655b167b0704ea7a7f1870f8e8c3798c329c1fd86ad26c777fcc62641c79b3c6790f3cd426918a9d90727656c548abce4e15b1533d1b22af37f8ab0ad8abfca6bce269113643d86898a3c4dfe274cf254538eead79cc64a22cc318aa1c150f1fe2870f31977311534990f55894c4d6e25297ab50f61c1deb21))
(k 9 19 0x13653c7cc50ab7aa168789b15685bd4c584a5c8287fa9d7e25289afccd0949c4c564a5d5626d0b44d5a2268724c4797e87c2c2b50e5f90b3146344d4eff5dcc462891335098fa1e335271269b09d4dbcc2449b336670b5f8a0c14a0ca49798a559273154579c94315e70957c1c558939ea631169b58887cd50b2c44c8ff92a6d7653c99107a290748a1f2557b3c64ad22acb77a8ff0c57f8c94ec4c1a64a204b7538a7648859fe87a9cbf4caee620bf558635b9e7270b79ea4a2fd771310f5597644d6ef50ab2dea620e1642e2649de6af8385d8f5244b2136286635ba74d32510f474f35793121ef55da659e49cb750c21f437994356c54187293cc8998679d255a14979c9d1321e5695979b0d43070a19a491678990f222af322aff4cd1435888c5686915687f9e7152266195f79c1cfa1332f3fc93bcc43d47619e70712b50e8a3fc79c9cd22bcbf48b3d43250c3838911331d678b516a44d5e990bf7fa7444caf30cf3838b567a441e56e264f393ab4d60f3152261fde66195f070f357a5cfa1e72726c21cc32bcff25cbf292f393c54899137985fc9d3561c1c5a95e46d863cd1a26e3acf508c321eaf0b73cd5e61a5c93856abde611a3255aaf0c95655ac397c540b220d428d57986cfa1c042b5324bcc32de0e2c45fa746b0832ed3a828b1061d64b29d87d0d9ef5202798c33fc80ad425f27498de799fead4c87d2b5920ff4eafc2c992b709932602b5318b70ad4c9922fd535bbfcf3899131eb43071254f54ccd433cad409329b13656844dfe5948992b75dcc48293d67861c55072b230d227ab3cb2455071eacf0ad618cf7ac14f230d1364b151721)))))))
(br 127
(br 99
(br 138
(k 9 15 0x7da333b0c52854e3e9f668cd4284d28c8a734451bed53310c5345522bb2f448aed0c58a0ab34c532224b1146993e85e89f68a84495128cac41f6bb438d10f34f9b4bb5f86d46562991314654e1e72f929f6475a2a92a88fcd41a5423cd1254cc458c8c7d8fb6287d96a5fa24a9988b58cceccf51043ab54249d621625ea84d224c7e93ea124e5bab45764aa4ac51214ba1c051312756976fb28ca18bb4dafc9292756ac53224697ab4fb495f22c49b0d6132712868e870874c8bf2f54258954598a72c46b508a32c5f6690bb2857b31121a2a62ad8ca2c56854a4507628ad1f2a110eb12a428cbf21e92549f291928b115a58a2450be4509631945843ab444ac44d632a485f955f2a12a4314a1a4952494ad7ca45f60ad2ed0e5889b5f923254c424c21cbfa9aecb12ac65332d0899fca724ac5488939f562344d2097a84916889156c4c48c95f22b42355aa711a23453ab5232509f42925418ad48b45520ff1307f89b44568b13ec94a1a4e1f66b014c843a8468a1438ab453a3456a6632af1222255256849aa438a1691358f3106ad438808bd62a4426e022f46d8ca6444aa437ab546828a9a92aea2454d4343ab43ce4a50e021662dc7e936b25e9daed6242c465e61f57642d5b3b0892449956d0d7f09)
(br 128
(k 9 16 0x24291242b12842465fa2d4e28ca72bd221f53558883a474f3ed42690bd102ad17a56a86620bd409429b146589f440942cd19a9aa9a91122589f669918b12b456a8567390fb5885ac748e8732bc9b21e8aad116bd40853a2d0715a21d9ab350c6419ab350891a0e7d232cd5889192ba6c84a292ba6c6421d6641448d364739569e448e724acfb8c91346489ce48e87ad3cfb8cd2c56923a6c3c4951d5691d66c9d1608c98d9ab516eb129a515358e84098d9aa123aa48a6c2e7252632adb191d3345f99ab5a8a2448d462cc93106bf119a6a1c989661e6499b57f512a889cc42aacca312b44d19a6a0e44e62bf0a29563241cfeb14583b87d51c8d072cd5e2ed4d2cc5889b5da0e48539599f42ce4a47d2b49d2141e8a217394669aad3ca642471d569355e835af4224d654cf2ada68ad22421d5a1b532b315a2457a1f4baaf46d1375d4cc8d4649cf31455365f0b23e98cad7e51449d0d351fd0b0c595c1c7981bd5a6d4cacc0ff43aea3a264bd9ac8d6209f40ab492ac42de46a19272bb438e92fa6a259b09)
(br 98
(k 8 16 0x41c98c4c8fa2629b2148cf24491f44df27d087a2836a24a9a882cd1a568ad4d889be50f453c8368f348cf237d1531968b12a496a844dab4aa142552323c95251df3455781e65f630f28d0a321ec657ab48fcb5222bc2c6a28915ef9049acd23a48ad7c9e4fb2523e928a8cc5113483dcad3148490a4b6303dcadfaaf17b515489899c4a9635111aaf8c8a344df2a70a6c9e322971914b8c9e66a19c7914d44a0f5144e4a2274d48c48c1e5afb0989671f48eba2471f9697a2a491a24bd42c7ca6291c7d461f3254b43e50ead106489073caf65e3cc930a33cc8c21d061f52d7995ab32c659c1d6252426cdaa91667908359895a549b91c7e0b09)
(br 133
(k 8 13 0x8ca8c4092650afc7aa32cd23a44cf59c867989d433926bd11d4b6268391d12389a0f2d5685faec439464a8a35fcb6621663dabe329911f7ca0e133214e55a3e424d7f5198824d9a43d4446844b35264d90e672bc3988d264f622536113512266699d2626259aec44ab50f878cad40f723568bf988931232cd76950b25695154d76991322ec9510ead59ac43392f2fd765692d5553517656d359a898cc2429a261622653966a9c87398b1212969642c4e625b4749d0ead14743aed662f4990678c9ea56a3498a5a4c686919bc4495a8751bec4d8d649939898af12279908912843da6c48a4d7e26c599368d0e6b71ec5fa4e7625667244bb2b50e2434d12a2bd7f1d4c9130bfa8a13311315fc74ead1)
(br 143
(k 9 15 0x419095f9b4a58d19584ac2525142bfb1c1c0cd8cd8d062d4a15fbe44242644cc650e2a49927d8d06b305197f514c82cea299928a92d448d463e50e0f2bd4b4cd38a663225a994241fc5b2653e3dc8c548831ee47070fe43acd2a26c3a8c29923448505469ec4a93618522b70757ca1d5a2a482d447d09f26e4659c74464694a952fd1323e5234d8f93ed0ead1f22ccf224c9f21ec626440df2872cd05a8a35a2bb1267da260fd5fa4cfb8389596cfb2ed663edf24241a25b4a99a51ce47e9518e8a8cc60b4b063669476391a9c1f7195d90921319418952655a3eca12c658ca658ccb252b4418f7199187ea6a8ca0c931fb210e62a496add064952763099419762549956ace0eb128aa5925466461faa12a4ad7c89abec9ab443e91a4ed234bd5a66c9419a5ac65259d88d10e66adc7c8d191bf67219b2319af99a99c27719a29193466a2fc7cc0d2792956c64948d10392d74539a22c4bf5abf41d49927c2657e634c44cc8cb659c748e88713e99928f98cb36a20f93a90efb20e2fc1fd5acd7c88728d1315343afe6299968b348d2d2471d106ad13648d52a30ad4b60e1528ca0cfbada46b112d474ad418a1a329991cbc2665a8e87118c8756afc2cd2d56a322645193f3b92b361289)
(k 8 12 0x11d2c71924a525f6164f32b6323d4fb44cfe1331d1eb2d54acc3f6261138ea5a8912b4b51a4b552b37a8449f24ad1343d668d29a7c966a99282a61f254b5f644c87a6a7ea2d2d98896be44487c9128b4b4e3551f2fb0874c8bf21d5a4a8993ee5b3106921cad9091d588892c59a2c65ab38c9231f647656d104c936474d29591859b461f31059a54b11a2a995bd415b44bce5e11a7d2ce561324a966cd1624bd05335327d91c9435840af4b50959350e9910e51a34266a695989f60dab112acd59c66a2bb))))))
(br 129
(br 103
(k 9 16 0x23e7b2723a2a643471322756a524f915e51a652a2648e9392a67ab55090962817f278ea7249c48adc5499e7a8f1214253a8713a7e8958e8909fa95264919eabda31f0c5518bf4e8a323d522cc4ead44689162abca1a56abaa4ee2ec7f0893463e8d438242995796a5891d53552652728ea1e4a96282a245989d57b44518692655e345395a8a6a451d1630f54cf44c848a1d3a51afe4e4e41a64693cf42fe8a346722a491152b59ec7c8e9062a61e11668cf4bf48d0d6f2508f4e9521124e51ac3518a91669d3b868986a92d42658668abc2a44aabda22a4af1422348962a8d8667a38b52745f93d5496a8f27a4797e8b16a494b53498684a8c1a29523abe4e23a84a7422d524e89d2856a6914222d2aaf5b84f4aa8d93d2c68e990d15088d4cabc2ee9a08ba39567a50ad43185ad1d1aa30895a8bb4c9a222c2ed12b5346da2245984a750f191491171958868a555e21d275191d247490fa2ecb74598621c59c85a33911661c653a4d448c47579232721e2be4e1629d0eeaf8cd1c93c2d32f5)
(k 9 14 0x1194ac23c872dd133d15e438a916afd10ead346262267b7a8af047aaa1c1129966a3e33472422ecb71767b928b726eaf26ea910528f1354828a7d468961b142d521334548875a8b7669375fa2632132cd1525ba25eb0b07d2866eb387d285274f83d9fca94643a97a829274cbd51e2be8c9ea754156e11eb3c94b3a3257c7ad9e7ab75d85495e186a92bcee21e9d2ed6f250a92bc57cdc5dade4a152af27cb761cf58a0a92f5860549467aaf688579628f4cbd40bd58d5d1e4f5375bc66162c468af492a324655a9f0b12d67211aa92d5e624456b353e1fb050c9ae8fd9c9455f370ca5691254c2455a61849254645e9533d5a93d22447936bb68ade3f230cd4f90e15a8b5b891bd44f83c8aa87569e7253f854bd421d3319a3890b44909523fbd46693e57c64959130474c88b5a9a319a3a1d7629a7996226e7782c9420cad27cf32ee4a2928ca74a961cf490890a329d61d1d8a10f9b8bd266ae26466cdd5e1a3434dd6e0b256b34b10cda3aed0f191462dd7a4390f2bc874cbd61619a9f0f3548991a53a5199a17acd4f8f32655e5710966adc234689857614709588b546c51c2512878facc519525a8cd06498d46bf338ad1924255aa31198da12b54384250eb55b83456e15d322132d4f4ea12299424b527aad27ad143c7c2659a15f3d15ecd3ac6616344569a23349f1a2af8cd1c3f490ada7ecf6264ac9b4d64a15a4c96a68d1e322549b26a96a64ad232611122255aa3232929a28d048ab4de12a4495acd2453268cf63e8727a34468ce43190f411a33d8fadd761762b40eb37a2cf55f2513751e7a51ca123d5e49457cdd46c34258af9))
(br 93
(br 131
(k 9 16 0xf348d3113e7d14b51646a719e4bde64187f33e470912d3688727d22fb28e3ee3e57cfb8d92515f3f9fb1b9d95f0a727cafa2d8d5791acc91915978b72a48d92889a475723e8ad2e6248c8297e2fe3627d1fa5cec48eae8d915a5cc43cd13a2a972fa4b449da96296fb33c2968db3d3abf0d1a594b7da7d262fcfb13e5488727c5790e8b8cd2de629c3f9363455f670a94697a9e92a6695e1e446932952c59e8b08dab93d1a28da5a7e4642c2d4d18ca4b3b14e5789f2bccdabc8c9e88727d9b1b59cd458e3e1667dcb6162cc2ce7a5fc942b47eacd0e3455e5fd8e7655462cbc27da222d6a27c877dc651fa592d17e9325a9aace362635746c9ed2e2628b3d27acd08d1333d31abc96898a2e7a5eadc5468a969fa5e8b3668fd2444cd2e7a9f91be44189920d6626a2c71997afde60bf8ca2d4f55e26098a822648d5066a8759d7c49afe3624cb38d118b414f9312623ea4d17132ce66868a9298aa498c6516f3a594107b1fd670b2629ac04344b526662cf2be3d47da082a4d68b2cc4c516b711659a9c5e9329fa7cf647211524a82368a7ea427b5794e51436d449ebf4c54f90b3f4cf1527eabd062649534468a4cfd5f824d9e1fb5119d0f5f0fd49afe363145695e5f98c318b5424d14399e424d157a0c549fa62c4c6896a424d12d5121f509122d14f888cd45a9a2fd5f854b44b567a4c334c62547d19a82c7cce47cc51ed5e13c7b2126888d3e9fa6709598a0a634f8afa2c9b67c8e972b)
(br 91
(k 9 13 0xa742497bec3ee2b1314e7d89b0ca7a9a49145c8c97a262f89cbd466c644889d29c9b4097c989193d6722b65a244b59e946464043cb14488f2ad8a87d96b3d2559f532e6b19312a5068da262971309b4091a13634cf52a488814ec8d4e15aa95a8cf48d55056c04f591d9d3145c849d8989173b4192f2428aa628fcec8f9f71b4991527b250cf35a63212aa4f5219893d7dc6c8aa627dcbc454cfa589ea4446e7a937dc7ea652cfb11fa59f71514b297154591f8dcc6262029ea3c89cc4fb0da3ed23494844891a5e8af2452a2448d2f69290a7c29d1a2bd164f91347d3625e20e7a5d1f679488cf122fb0d242523311093f4c71f4ad4c23cad2427ea555e0da81224569e4954d85e96a9b116a92427ea54d24248b12a8315e3ca126348d9e46d113118b2547e3607f4a9231f14f2f091b1a5e87a0c47e962f48797a4df64f498a5a43e7a6325a98a7a4c53d7d8798caf646098d2d2145cf497a634d11fa98adab93da5a1c8a9160ad9ea2cd13caf626f9)
(br 83
(k 9 15 0x4ea7c8b90c4c62885d54c5b188c98b4743e272b08fbcd3e47c19d0f31905549cc87953139591f24a8fd4c8fbcd1368a2446521958871ee3e47c4867a8faa32b3184896a9098e36236a92a68daf5460f68788cd2d3e9d04f94ea71b296a9a025154b43c7ec868e8b899194844053d45c4c68a430f79cc411997bcc64933214f846a8c44e9687c85520fec52b407da5a6e02568878ca657a03598e375313a459194c51ba9c4da3151ea2652a1ea99518911ea99254cd4f86293d27b4b54c14545194cb341b457a6505a2863415fa16c8b15f9e9ec9e98d5187a56561024c9f44eb144a895578814e89ac0517679089b1ea629a426cde4146b2fa044acde1f47f4f881151369f47f31a657a1ec2a3311533d7e91b0507e9d47e9a4ce3d8af0d30f478338b7450d2fd8fa544c8992548d22cd222d5e4d49ebf5226b68c8c18e3e27b1f316567d8fb4ac1c4473150f1b0bf958fb484cd8d98ea64bd0b54d1b51848a34ad2f5214f492a8a5697a233454850f9e89e98cbd7ea543188f98cbda9a8c4d47dcf632cd918af2428c83ed1b452628cc867a2561e8b116a9c6e26f913d7d863254cd958950d73d3344a99a90abe462a7390cd5793b214c4a99e63353d7dc7c9c9390fd35cf49ec15a23353d7c8a33366a4f64323b788757c4f4cda9bec08953d464a9fcc62049919a9aa34d723152414cd4482a4d651d3434af40ec6364a1c9ca7aa4a4b053351a0f54650f2113d7aa8d326f8d89a89937cf55b06320a6fb389a9ec829bebf2b1460fe634a8631bd9b4f0fe3ccf62bd1b37d1e1eb3)
(br 67
(k 9 16 0x67cec62cac80c850b26a928bd34462c965f150992d5092a2d13f56fa99e63ccbd1fa3f6c6d18a83f6a6406c6bd09a98ec679b459e4ac85a0d5f3ed6654c96a7a42e5e3f676254c53466b637cc7c2f4d198966485397c8449a280cc44597a3f5a3153e6971315a7a8ad4c6322744593295b3d2a18b211128c88962a8d3e1a456a645f15a2c4b526456a2e33151ea22e32cf5e91315a2748e46c644655a297194ecc42569d8cb3c85849c7df689c55a212aaf119316a6ad15e95a0c2623ecb52ac64c556a4c458c515f193f69616b193f4c58dc4c3ec9f4495a494fb62a8df21e67dc7c85a324c5392bf2189dbc2b5253d4485325196b19379192a67f7dc6d6747132679151333122a3cd33354f8b51132fa64404ad0bf194cc5446e027a8328e2b58cb3d7a2648ccec2d54f8ca3f0b2a6495314b6bf131192364a5a89aa648e232631928d24c909193d66a9937c6d662fc62ab45ac2c5988da24ad5ac64314bf8dc942ccad3790b4653222459ab56b137c84962a3e6333b47c8c8f98f91f59c2c5793a232569e448abc8ca762a1ac7ec7df22329d9895f132af59c4da357)
(k 8 11 0x153151f689be4465e63e62622a254ad7cc4d5e8b17e3e55f2b03eb44fb5e94618a3ec546292a66be6269f113ab8cd1f67d4f8a93d479d0479c944eb4446d0b4667a1bc5b898a90f24790a655eb31052f4cfa992517f1919e49c6d1345867a74ad15ea91a25a99e931271b95844b343ecfaa30bf18a3ed36423347d34696454f98dc4d3e33c496ce1218cb3d6aa919e4656abd226254ad2a64a08d5199a892b56af91ea628bf4ec8cc4d23928519e6404f591cd4fa9f0f344c4799f23b389d25424d5247d3acf2fea646c8a9f298c4c4497a4853a4689c9f2fd5452b234fb46ae67)))))
(br 87
(br 124
(k 8 13 0x4b53db6ab4d1237250fd5094743da221e9da6f6d56c4c569a2344ad898d18391923e9ba0e4250f5318687cac8c9dc4e5fa186919eb44eb0b0fd888fd8f87ecf5159191947d2b859131668994d95c661e24b1507526a9915a87a98c9598c71f8da9c90a364f49ea549eb463e20c4f5424ac3e3211a8358d1b928a1344235432112546a5a95090a850620cc348a9687cf656cf12143e561062615b57484a32427ec1c8fa8f133e890cac97a6a484fd95c6c27a6389c3d4e1239ec6410a9f9ec4c47945485432b618508f2a34841073d508318f33d4a867a0441d1c7946d14469073e9062b64632446c64a3c1cad89d5ca3a431b92892ab612c5)
(br 89
(k 9 17 0x344ad2853b21c1e725508a92ae4de4f495688f2849f21da315093d2492cd5422427d28a27b1949e42ad4c9212d442502102a3649213cab456a0ea13fc0418c573c901165494648ca8447cc63f859469e4a9928690634851340c656a28d011469f13e40502cd416123cc8c9212be79b350580c9c8ccdc398f63591941c1d861193d5023f5194f9e44ed060f33b4fc8416cf64dd0f3fc4da22d485c3c9d83ce4e5b4de4a87c8480a3242deaa34ca744ecf53c95228d216489d2b51924220cf308751546ada49e42053e14689d241847944e8b2146b24a99288f121648f28d23220d5218d053ccf29d6190584b1426b3d5094521ca34c84a91c68a0a77878992570511d4cc844390745a55e63f50f23e40491bd6cea313a21d322349d34a3a5249928f2b7ac84b223230cf268a743ca54232d14396383a8506cf16a4ad35509a24c8f52871923295334102631bd2a66cacd1878c5274a92848727ab1a1e957992b123929435260223b358ca8c95a1f13119404d23cc8cc3e8a7e93a264fa4063b2114910f2b80b34b23447d2a43ea64899463144ae8b0190a3592a7)
(br 103
(k 8 12 0x47602265ea5926a93a02838838ca843d479d25195391b232f3928f34c8319ea486928ca9c8da4e43e728cc94485e69995a54839098c82ea44952c64a4651d23e928c561a448c9274ee4af3908a5bcc0de9592a1223a46a554e632320ae8b2967b5089d2458ac395aa443c6b242592569b06b9ea4552534348918f83aaa4b49a6561065d8ccf49ca331d509210c34889396c793acf5320f641cad1f4541de1f1923e8ccf48ca962971941a1c43933214e86f43c4893d4e63624a8ca3a7e9d4e7530c64951943c8cbf4238a91a4c71d3a89cc75234306359e72339452569cc3c8ca72fd3a9491033948c8c90895c3d1d9c90f484fd8ca0d2ad1)
(k 9 15 0x42cc5404226a96294f2b10f89a1612b53a2e024eca394f2b44d8b212264852b44e024acbf4851385b4462a3e23a87cf4b11052c54f2b548a1142a742d013164211341521abc0489a3e9ba7443c9989a4243e0aa76891914ef547c79b1459e028f98a9f18a3166e0c70f29618e1e9553cac3e9134654e85893b0c19a3e9fc6bb396753a2e0229d8b2111e4a893936ad2ae998084fc9d0b09fabc7d3a2d445ab435a749553b44a32324a0fa2655b2780a320f2ad23f273f49da4a1232564b146189d4cc642650980a33354f8c5132ad0a75698b1310f899e725212116a790c65522648f0ea5b94e4ca2c89a6e44e3e9f1921092ea3a7f29d5213e7529d5a26a93c8443cfa7f29d3203cc3cc6992a644cc68712344ece3f63e9f4e9449b94353891c7d3e51c7f0a189a9d1613a3fcdc92a26a71234eac6466971fa99eda31509d186c579835c0492932849233ccc3489fa9d246b11861acc327612c54f94740452431aa542a712b0b1227e829e8aad548fd4252b1f1fa8492a30c6f3f431a4552c5958c522679c941ad3a0d6c962b0c44d231ae025893a9913a588f3538c529e3242cb14ca543cd4e44d052649ea32f35894915a66c642b4d69980a2c3d4c34e8995891f0c6489e6a1538a710a18d22c362aa6421324fa02486167d24622c89aa6939fe2a23f19247278092185ab448906648758592b3254efd0ea4c8a5a466b242834f86b17e1fe967320d0e13b8ca6b4b3d8a6a829da6b010bfa9a471f31a75a307))))
(br 81
(br 124
(k 8 14 0x2b4c95f93e8913d4657a56831afc9f4499c4657a568cd2346498cfd09f46a32ad2cd128710f2fc9f4495a1f65a97e892842fd1319232ad338b51fc5aa241f684d0cfe8cab50f152328784661e775f8b52127dab50f0b1928782155244ca6c6d232133744b0d3e10689236c92f48d88aa4a7d3c87984ab50ec50d22d4c543822662b53390946e4a16a6288b33d1d0f8cb3c22e26135166868b8c92f115459674306f18e3e45627530c57d8693363218b1392d1e36a7)
(br 144
(k 8 11 0x11b07d4fa744ec2c85a4f010a754992c50c518b0f89a162a445a9e365f05eb0d8a464c549e020c5878bd7a8ad8ccf4204993188c98d170153c8c1329d1e44cafc33a9d7a19461ab4469224eb144c9273c9f53e24f0144c98c6517150b1668c50f3273e8b11921f5253cb150e28e93c0444ca7c6cc70f13d4c636c953acc21699419220c548c6e4a0d2bd2542ceae830d30f8c86946431c6c1a63293a2c42d279ea32b38083ca2c990ce1026753c8deacf)
(k 9 14 0x112588fe62a1c3198a1651a1b443a3592a718a679013168242c8aa36873e862a7ccf18a8784d5c8085b9289f10ead8486319a9ea1c29cc643b24534633e90e9f7dc9c2fe16629091365390b49cee998091f217272f8c524f0147c465095691f46d278e8409326380a9e46212ad212c54c421ca749e13010ce24e5f439012b54f198a909264405093f98a8712780a9d664f4c54c50923af51318d92746e721373184c042729ec6c22cd239c9d4e52c834050e0d284c6c5fd5d2733c659e42c55e3693c0429d365f909568bf1f10b9c861a135749e0240448b1454a329398ab14f8f519cad0a28da4f0153c8c4e8849ea7f589091e58a46d278092753acc349223e89f629234c4849197d97f278085fb0ca71230908b4250e7956c543386753a120509a672a70cec34263214f2349dea2131f14f2326227a6f2fe8e5546353c6c84c9e02cfa4af4224f558909628fd0c64cc746288b8c932314c70f539254649ea330f14e4251b92a459e24e1de1f0b13a8dc7c4661ec513284c045898a1dd278089ec750f081264c70153c8c3ed4262a3248cfb2651924f0980c545396a4c8a5d3c33a1ec34263243c4cc7487c65ea4e4994644667691a4f0980b3d7a13942449e46995ec043ed12132bd808c38cc5480a321f43ea647aaf646b1084af47da12875887da44c354b153e47d0b29c49562cf131494f511b31c6422a638c9654f0f19e212c543a0c48d0f3b831d0d4e48d3b14e6333e4e4252743c040f2fb1fa8098a773e89dac59a1e50922a84bed1b43a7d6735)))
(br 135
(k 9 15 0x7c9a2670f95b88c88e5ba4d7e8b2425fc2c5f97a689670117ab10b3344f91a27c99c828ba5897e8b5089ec64b10e23bafd32cf0c644d6658844922d13e4ce112d10a18c889688fb4adf2bf2c4e60893267a224c980cac4c50934b441d54d2f4cf8ca12286cf7cafc3251990ac516a71ea45632233155f9093d430d17196786322c955383caf4448fb80844bed198aafc3d646b14f87719e53a548c9ea4042cc64eeb159885acc85afc49e029f0bd4991620a589dd66cf0c94669a9e8c51124c9933d11a9398b01828618c73133d7e3243dc2c64b148cb3d2aa795818727808619666953931284809ea34acd6e07959bd59f3924a08b98afe0227ca72cc53966cf7aa6492a026289f186899e6a7226b798b245a94e4c845adc5f92aa7348b727c408e63da9ccf618a396e53acccf7ac66422d4b31155e8899fd669f09f8aafc286465868b5f9190f28c9332159b3c6492a0c7150ce458e61133d31cc4458ea22d024cb3d7ea768a748c9a225459cf6161265ec258a49459c6459bd485cad621139889315a689fdf6c31eab106321293488a39054999c90a267f61b153e24a24e321128b3ed197c9a31513d7ca430b5b87b0c67f2424c54da5aba5b0b39ec6c7a845a373d688499cc16d3a45cf657050b32d91618d22193313e4b339a544662a494f59187ac74fd1933d59ac54e2228dcf446e4220a5892a8b95c94958274ee53cd4e6619359e96231531116f32ccc390c643996e4dc3ca84a76188d93d459314ec8450d4746a570559b459ea914e26a892c493a43014f8f5273015e89f2dc7f51d0b1274f8fe5bc044289d4654211b9ecd49a96512a7598fb0a78cc2df2cd)
(br 141
(br 69
(k 8 12 0x1f62863254c1c24d7e8917a64891548bd4a9212f59b232cc498a7918449f45693ea13ec5aa42465fa3f9534783966b1053cf4bf0c34fc1c61c666a2844fc64ad5e85fc95197c893a0ea9048a4d6abf13623a691129154adc488935fa9da3150b71627f599192644d2857a122a70da48afda22fca7132649fc349eb1913183966b79089f29c5ea44538b35b85994d5c60ea18cc859a4650926459cac6496e8cc845fb456b0108cc854230c58accd12d8d1233213f57e4ac485a31d548a1344345521866750974508a126602870fa50ac424e83b0cb7aa9fa50c3aa74a116e9368afd6a12661a8430eab310bf989359ebec5f861a864325243010a71f6b79e8b52a50729c98ade4229cb75fb4522cf)
(k 9 14 0x910eeb51529b0bd3453a3e47ca32d15a936bf1f22f53a1330133c56942f95aa1c2b480ad57a043a256aad23e6791f49512917c88297e932a5a2b70ad326426685f99a5ed54d15a866be4d14885e99b550935ab465641ccf17e66be45aaf424c9d0d23aa457ed11b87e9195aaf45f853526bf5ab443184a91ea6254b195aa64ea70953254e242a74e853c1456a1d6a2028708980a9d9ab30cf538bf2dc5b99ea79089318b0919ec3142a75e8618c6a7688932565e9f2a76690142424d6233d4319063508894d8a149848afc8cb354ef917e226b72fd362bea6c4d0549b456a4742d5a32b11f569314f63ab70c622691162b513d68a26254c721a989ec4c62a54b195a9d522b4a71fa8cc4c588a74887eac4fb231229317a539150e240923311f4895fb0c808a72c60e16335449f2cd1626292629c68a4d3631462ac52222682c5482b1586a94f99c1e491b244064683a7e422849930d095e830d3ebd1f6ad688f5344a12126887dc4d3d416924e4619a47990c04ad1123c95148cfa9f59821d3284c04226874488718d4244c4490231a1d5af90f9898bad1063899012b4c98287cb24225f2ad43acd6a4952d484b342c89c5418d233d03462b13489869f0c62a6d15b8c34f966c90d13f4e6619073ed2630d3e59d1c49458bd66a9090b2a67dc54b31f6cf68c75527f))
(br 69
(k 9 14 0x286893cc68c8cb30b395c143ecb3a486b54c1c7996610e34bce431908e99a59324ad3d42dc64fb5984ad427d92179c1ca09f723192b39eac427a58aa6923cc3cc54a467a98bee6a15a5f9e725131569e7199087315a5fa4cb3296474913257f4348c9e90e5fbeda3151660e2695e8bf2cda2174874144fac43192661afcda2cc84af430cd643b44fe13284af45fb45220b39ca925914e6197e6917e99262c99089307d64a9c849925d17ab10a19f6d18aa0e464fb59a1c54d4e243194252661afd6a41ca4a0ebd2472103ca345908f53cacf3af8a7919f6b366c04167193d4b61661a643250593ccc390c65420b2b368868a44494d1424c661cad7e17f014645fcd49e90982962425195fcac285014c879acc5906933869798b2a18cc844260a14279c65094381665693233435fb456a2632b3cc485e6414b125657251e695898bce43191224f65620b4d3f5e64ad198eb4552cf)
(k 9 13 0x80ad4c311d80c248395a618ad3cc7d93e9d2129195a7990980b35674916a16301848f50c649a44c312261bcd522c418df684aa4cd0c518b255499ac34f83cc9f4e9533d10948d3e79b3567352466196a3c89296a9348c4953ef3069538fa5aacc2469f2ce02c34ec84a1926798415e669598fb618f31935120a43c256a13ef316a56a4c929f6c30f23ce42b34eb4421c9333d7e091484fd988bf83cad4e2332b264c31152fe030912236bed7a2f4ad1124aca198d4ebf6887f4842d9f6592b56614f0548426433cb39ac26022fcb14ac4ec8632bd0895088297e8953842d12a123c44a4ca7339052fcad8486494d84a1c33c8724e12256818cafd3ad15a862c24c32d4d12cc7d92579859bee92688c52c6568f16a6188ec7ccf42da2b70ee5986495ad11a2f318a9ecae0a33c92a327ac74bd3f56219331193072cccf4aa9d5273)))))))))
(br 131
(br 87
(br 104
(k 8 13 0x9da5e9487f0950c69991aec48e969792acf9a848b3e4e4547c9154a52150915485334d859f4898b385890adc9f2642dc872ea444393e1ad1f5ba5576264aca8aa1090c8d2ba29ea9525e4a83e586a116e85a0cba9167cb421e769796e10f1f276979fc9d8b5484919195146527979ae0244c4663f2330d4e2451921c1e68a9086b47d2a40d2e10394d551f48add761fc3fa429925490a5a4a5498aa4616ad0a1324a2aa62a80891a449da46955d87525a44e2a21cab90a443aa5616116a92443aa559efd0fe4acc94d489cec46ea681a2747558bf3253517e43d1d8626b216793510131c9d1910f41a269f10f81884cd51941b3c4d52287b0e5e48490c64a6a5b270cfa596a19e8fa561e24f0133e43351528ca262accf90bf64620cc91dcb3253530b38a83dd665b2b106599873512b5587b2568750c86169d)
(br 124
(k 9 14 0x21c99090d554550ad47e8a1a284a5239ea33451e72d4c9195a8771454b5432b619d414256b0c1bc4ad151a51d5af312a3e9fa5699b23948a6a8a515faa1464ad858cd3f425cc3858859faa1919e74512e898c959848c4c3f5432b618a2a5cbf79d5c0fa59a54a191986255e70f9ea9c3353212959d144ca132d16e247454ccf4fd035cf53284b352a21cb729c0d73d4891910291cf59a992a2545295bc255abb08d4c8fa2648ccec1f454ace8b2514e48d3d2a1293ed343cc91a794592895a1745245872d2968791942e8a243354650b43d873d50b3c43c95564c30bb43e52798952564fa864a19ea161d167a4f4fa28e8dc9492947a687d55cb488151eaf0f4867b1314e4f9163cccf3c8bb4b8cf24a29e32f340d151a534b6d0452e8f2507da588d1f48b87cf42a8fb3b05543d16c34255a485291f41ec6f91a9c27cab8d95751e2625647412524ad239e848e8b3d50b0dfac5)
(br 129
(k 9 16 0x1370ef2f246979aca98872de5e7f0f54c96a2b4a11ac87acd87471417992524a4fa659a48d2f84c7c798798879329f3ce7a7d21e949e6a13f87ec8c97a7c91993293587ea542a445bf4d6f5094bd5fa7d0cd8c9135156a464fda7a868e1369aa4e7d0819e9273ce4aa113d3f46a958fac4116b70d6c3a39470ada294766c7de647ca7a967f27aa3b347ea6a5094b3fa3e282fda3ac48ca4e9a861cf535505fa6b918a4ca54d21247c6b2124c9fd03511223b9412b4aa942813f9231328135c9c4ca9a5887d359090d6c34ecd65f0125e27a90947202a39bcf34d91956465e628b2948c5499294cbc9787f47e8af39284dd6f290f251653232532f25e4bcfef38492f1212e88b1ecf34713e50856a849d909237e8564c9a6cbc7ec8c4dcde97a8f29489ad86c528e1623ebd525090b147da68628fb4d4fd3d0914f4fa6646202991099aa1c5164a84adc84b165e5150951c2368a4661f4f79aec9aa7a2647d26a96a021323ec8e7a91a78879232f92848d2448cf56a4f50111b192464d5113d895284889f4c548d3c9494228632b52522c49591862cae5f25a28236022349d50895a6b595144ea458b21156243478783b8de27c7514262a4516790a9314fd489ae473d1274d4fa09e35c8c174c70f50835a458b2f61858c8c618fd244c3919e5290b34690f3892393a65ea4d42466b4d09f2458b2d1e626af5315225aa7612cf)
(br 144
(k 9 17 0x6798b451fa29d8af510567c9c4a49498af5a99671b037933455699225ec64180fe53a1ccfaba8467c9c49d6aa7b35670b080976568ad51d5362a2cb55b947888a79326f5ecbb85c4c3f5ea1f482a344cab68a1628099e8b2029493267acd6a2b49499e5dbd50112a4f89129c3f522cf1ea4aaecad405166b1297a8912ec8b26a7e9769f9e935809f41fb475894e858549169127d9e80a848585493a569ec9927d762ed9eb31293799e254911928d318a6a8b29324fa2a505122cf1764b55a2c67b2deb19bd22244ada2ca516c5a79274f4162fd2de52f50a93255624448d1424516f594b1683230a3c95350be2659b0b24612a56ace8e8fc668a01bd1aa7a2a7aa0d5c48e334b04eace334789867a2c2b68a25e7b6b23e29e921f67b4121e5591529c40b3e972593bcc2661622e4651c919ac568f5358799a4aaa2a85a8f5950aa4858f313279c668eb34e84e91aa10fd1f4cd5093a28f0128ef315751e02c946acd4e2d4992349d0b346c0459932f512342e8a9688c89154cf4ba101ac9347998c9eca51a2a53aa1678590d69113e21c4eb3d031913a19e91459e410c6b4fb240f237ab51633d0219d0f3249f42848c35d4cdead48aa58ac3)
(br 99
(k 7 11 0x8fa7c54e52b723e0feb789cbc5685ba544953e5ba842dec71f588ab26a89a7cb762cec508b32854e125b1ac63e4d453a3f2b628fd5253580c8c12b356291512f62cd4fe1bc5692946d249497f3553bcc25f45378ad06f56a032b4d5324049ac645091348d256b0b)
(br 149
(k 8 12 0x142b11324f52550b3cbb24e0c33cb3cbb9ac3c24a7d588cf9390930cbb0633ea7491ac66a9103ec4e4a618b125a4ea4612c53f427e3e859252b49d26a85a657642cfd24e7ec147e96a1f424a35322d485d14fd50a1c4a4f61650ecd538938c3ac9054a479a2a841be8a404f5424f29913249e0ab567887a347928a8162acca4837d150f94894d150f4c9292529aa4e912530f252fd07ea1e6f3cb1682252a3ac4919e6a710e23566bb1ea25f514a68a93b3c51652c5928a72ec91c7c7993a96b1612950f323eab14e589bc1bcb392b3d2a30c9d0f6bb06f8fa9d5a2ec5da165909553976b37a861a74a281165d2467b590794a67a82d1586cf28a4a8469fa6f89a9d421ec9f14747e8a879bc2c4f6678ad246fd37a9c8788b48c81166679be8a2b5232513a4bd5b091fa0dea3c4d2f428794b8cf458a748b0d8aa9)
(k 9 13 0xa72ec9e952cf276859012a59e25446aa57617679a354f451295092311ac911af3538a16793ab5236948cf9d8bb32616fd0a9c6e0a24a84a7e76678a708750ad44b48095b29509be160cd94d5d4b15a668cf40515a5c9de627a426a34b2ff1b19f27919fc1ea62b26a61254258ac914213a6322d8b0f9182861ecf12387922c56189793b190f2a10c397b146293a9579852e4a316128dd4cc30fd3ea1e8f98a4259e13a6b07f3e835d2d3a790c364bf60218a8b1f4995dc8c1fc87c7d3a13b096292310991c9c3e9322764a2747d316134b12a465093cc3d9e23e91a64389253e98b4b09d4a99b0f5dbcd3e13e61a845daa4c916a99092c6cfe30ccf7e93b8786f1764ea7c27e1e2849d3fbcc203454c89d84b3e967909924e1feb2a1858678fe62977579d9598d8a117653892a84fef3a5a1c4f8c52ee46858990bbaba8a7ed3c7ac959e2eca7314a0a5292a127f24a84c3de69509f24af330d3a5384f902955db356735)))))))
(br 102
(br 99
(k 8 14 0xa4a5e9d9f294adc54d29213335593397831c7c244de9594f4961f2991a9c2cc50a9e4622c509fde6264429253fa855622d6e2ac8b0f29f15a142795553f190ab568569eb7f5553e49493d2521799fc554166529156ade66256a11234c922ad2dc8ca4218c8c96e83b1a7e3eb10fe8796640d134ec13351988458fc8d3e24b510955993f35798425258f9f61494492b631c6632322681cbc5456a84cec2634d4492f4ed294a83da549725a9156ccd6ebb13e4cd6e42424666b7949e6094d4e4aa6ccc99a4e286522934d4494d84cc64625c6f12340d514d87f18e4e536329f12e534ca5e9331e522b797c045087f1ec73568de19d4e514a6a8b6310215b317c9319ad456a23f4549c276ad7ccb5f62ab2d02d5025bd552e25ca737cbca6aa24a5193c86f96afe670b)
(br 79
(k 9 13 0xad2dc7ca6a26a7992a12b320690a6a2243f9e64a43e12242ad4c913235192a288a422557a7f06b4a912b799a74245f248e6a224918d8909f289c3c4ea13333f8449433345a9c358509e4fd9987ec8d358f93d3f5194d491c6c7e89ac7e4a84c0cce3cd1f1239ac3c5089d908890f2aabd4968f2a19accc9aa7a22496a2279998f3928f54953224a7d47e13033f88907f3f4f27d1033f9faa10a181d1c448b749c7acd4fd464b20ba918bd8894b48e6a793e890a6a7f3f5433345ac4284b124eb3a491b1fa97266939fa8b9587f26693a2c116a191c66424cc928799ec8c42432adcad2f4ff2f81c043e43fc252a4251958880a34bf3e5224cc32a2c329334ac248190511b232a299c469214b46cc679c95099a9f4f248c426472b25e91c0c4592353a12f9045c0cf327a538fb23a788b14c7d9988d2fe4a4ce13354483e43ec86468d2469b1f291c6447e062a33147e462548979cd532bb)
(k 9 13 0x11985a25f2b524212a3bc2df2ad16a3f86b0d71b204a180843d86a14eaf480842d0e79a263e16a84bccfe1e661a2461a761eb313b4ad0e206164bc7c8fb1f57b0b9987b9183e96a84a1687598459332107722d5af911a4ed0243acde6bb2462ac9923f2b246bb4a88790b48d769912e54cfe40516a15e83f825e42a4c6cdf010879aaec46e52a388dcd547619210df3591c3d664248b122568ab8f844ab498a6a9137c6c1667b91aec55831a45870f7ca9c29e662669d618ab0bb99c2c5dbcc222bb439094cc88a9d567993385cad2a1fc4888b50c043f845ccc1e52e4cd16c350a741ed2e3f9164ca9d7a3cd0b0c38da9c43913859e6bb7c82b6027f2a29aaec88a02ab13622e661372f80b0c5645da05362744daee6af381afc47c4264e7f56a021229d08b8da670124622e66bb106275220d73380d4d7a1772d1771b24a539869d0bf4e96223699c16022c4bb25f0134a320bb4cc8da67552ca46528b9084c636a711b48933568a787a2422c5aa6c46a9d1224699a9d2a4cc989133ee5e99d3499cb418df61fd173d56aedf2122ad13622d23011f64dac47d92f4588fca4874a936bb17a90899afd1f489011292ca2cfb3f94d555333ecc387a7606b7)))
(br 97
(br 75
(k 9 13 0x3e4315932112162c0c418d120abd80ccc91890d1d8a1eb210ea64c1482c063621662a4420aa78d8c599a16c917a81c069e6f0fd3e8f314224da3058a81f5567924e99bcc90a4e3cc8d2de670580899be41f592919f3210868da670562a7c62a5624c4ceda7a8a12cd33aca74c59a84a68ac57c85e87d9ea9c3e9ea4a50a40e6a4c5e69d0bda38f94a6568da4651d1b4ad233cb164222a48e0262c841fb3199a7a62be45098a42850a8afd12653aa4c537cae0b0f090b24f3549a25e8bd34468b2453bcc9e4f89f0f54e8799749d50864c858aa90fa27542d10f245854a7c4f9224f5089127d8abd9984c89d29de63149d5ecd479c8428484b155253cae1e17c3e90f50ccc3e85d274bd50c043245d5485f1bd7ac581cbc6893240cd14e880a041f53a44a028b5a83e93e931a29d07d4c92b40a9d7a42c3cd3580c0c969194e9fad113121745217279590181af42529da3a2c2f4fd80a7d42bf)
(k 9 14 0x2cc48d2b59a744e9564ad26a913abf04a491cf6c72141552a710522a62c86c624e6613d888a982cac9593d919e72124699cd53a9f03cacd9e5f83cc843e91264c153e1f228566cf5a8209bd0f21e16650cf4df2121e112b337c14315f2284c582a7c7e86889d5098b5913a629234d67b3190846d649382b3d531b19e598a721ecf059c859e43c31c9cf35fb453a20a6f27a4ae0b0f13387adc3ce4e29c8dace1ecf549cc51c89ccc489ad8a13c8709f0f28e07d5599e6611399925909224f5fa6735a7c26c879489b1355593667142559ce66bf4e867048a864239aac3c97e31a7c50a1c2849d43ad43384e99e7a11a67244234ce48cf556089284f23f4d73d4faa59f031521a33318b03978a92429d8793110549a8444c3c489271be4220b1399913485050bb3d8793326635c8d057eb143584f43d069d4f849c93a1efd508f956a4c4cc6b81835a64a15ec0456e5626aa89fb2b87819e8f298d9292526b8184d523032327a94d2664f21344bd0b25ec44345214994988871264871a66a0e3215bca43f4b79097b0599a757e2424891987a84b31212329ac3c93a6a9150afc389124f48d27a3ce420bd90c053d4c66a714c88dcc443e8a98c645ea9a9e84893c349026738c9d42b51e6246460a13152321416362d49113a9489162c843a93e1ad233d818f34dc3c92148a8f2399895a6a5f0e24f42768e48e7a5d50c8468942628a2ab2a19e9e4a6a7a4f4d1ac871226622868b0587aa59e8b))
(br 122
(br 99
(k 7 11 0x6909f5d84fab6024858a79092a7d3b99aa42769f18aab99c445f8af8ad9d9fc99a266f2669dafd563ec44cff374ec89d3d6f290bd5485e95b335389f151aa9fca92a29396f295884d96ead12745848c9e12bd8083cd641bd625395a5eca45454ea915a1e4a2a6a915ec258b2f12d9982b6a2a709154b465e1221f526b12b57f0b)
(br 93
(k 8 14 0x81a1c90adc40e462cd3534616226d10a7a2e47211f691c0d6e7f1214d54e4d5264856f0f11668a7685afc486369d90f958d121f47999214ad338880d735b3ac495a0646e6b3d17a4d5332128a90aaf1310f98a8a90a7a4858a4f499a8b4f1624ce7b3b9a93526ac97e9f42a6923f6562a499909212673d9a899486065f1353f4fa4f662116a92258a9b91a7c3c83ca7c9b5e83ecd4fd11648cbd3ea6c4588b598fa2472d7da556248c7eacc87a6609f3ea56473510f99a132b09ad3e470324a48d3599c849aa162fc9ac8652d14e8485372305f2629b91cd45987f91c2d32cf)
(k 9 16 0x2929aa424860a9f13ebf17e599a27313e0fd58a0d9e46d332a68d8fd99af4d123627c930b2cf99c857e8b0790f32746d6227d350f256853d2603275990926484c6c4c88345ccd7a12933d165914e2fd16691e48dabe27d2393a66424cd0b4a446e52075488be43cce164a51ba389aaae02bf2cda27f2464cc58a2c48d56a7089264799eb3e561e448e4e9990891ac4b30995897b3329cbf1232a2aacce4e2c4bf22cb39d8b12fd232b3332f8e6cf9ac3c18c1f4f27f2b484af53e27c93a6acf5f8fb4256e3f42f9273f4fa792dc1fa7d588c55596e59b3e461335587f5bafc55522958b7a3b3e5303048a2e5e1927b3f82ce4685c6cde484849172f16662c8e1e1cc598a3ca6a6909fc2b4c93fc9c1fd630343d6e0d67d8419f6bd2ad3b3311b40cd640df63ed0f40e8e3ec9d0b2bd1212cbf666b121245935486364861e20b2b4d445c86664853d4be06c54faa43456e41884af4d125efb4ad0b1010f284b16570f256688d190c6d262032b16e808a953c844a54e8586b1a509093c84d69980af41acab2de02d126a1567929ea990b1646156498dea913a1e49d42526bd17a42c2b5272f5493c4990f54897c855a8b4ac568995e9521354caf6024858a9f99885b2480a7c14e9ab24fe4fc6c95a763143f8d30191c3d6648c9796f290de5b8648dead2de5e0f2ab2b4569ac93ace47010879e499c86461525ea7cb797b160697)))
(br 132
(br 67
(k 8 12 0x20262af4689cc48880cd4d199a2c7997a44c97a6b333cda27f23e3cc799cc8b5f99e1a2c925ead404f33f8cf2aa80ccc7f5bc0c398688fb99cbc49d26404d199afc6896e38b3d161124cd5af922679897b2445bccad99b44fe46479a5e9d1a32913597c04516522de5f1f0d14eb3e06b52662de3e13ad10d1948b32f62a3e63ead1a25997a79c045ea6a7cb16b20ad39926346673b3cd7e15ad11ccf309396e8cab5a23149ac057b3323e80c0e5e971a2819f22672913b111039588cd3d5559e67356792b34499cd45e87f56be6764ec4f935678b3cd5f627d2e3457f3379880add1904bab56e27632d109762cac29699ab56ea898af91e659cc599cd42549d25cad5b825e8a25c653fab6a29ac0e5ebb)
(br 77
(k 8 11 0xc527c5698a80af456be4798c54f8f95b8792c4bf67a2c4c69a2fccf9589f33e6a33df31b18a8f862be48098abd9784ad7af35fa5c4c5337989f33e46978cf131316463247199a7e6a25a5ea7c4eb3e5613147d2b2d2f44b8fe1e56ead7caec2fe664956212e5fbcd762fc7d8092f0bd97adc325769f6285bca425a974a963230c596a4b2f8fc0c2dd118f8c513ebb91855a469f898b1af462adca697a1fc831e55a9f9793b4bcb512680af57ec7)
(br 57
(k 7 10 0x43c4eb3c18f1f43d5613b0f21f29315e6950a691156aacf3639035b82ee6ab31e70367ac45893a568d140c4a95ac7558f95b868a759e1f2ad27481c645396a21e31a56d140d3b3579afc16e67aec62bccc9548538fab518eb1262a9a6899867cd61ea91015bc0d3a4acf91bc2fc6f53a044bb24932a67c91f81add5b2f)
(k 9 14 0x31c56a924ac0c97b44a6be45992525606689f34f149639a27ccec0fe87a7c40d62cf2fd3a24c809fcb1639234bd762745a94e17a4ea7d772f0ab4e89f5da5431c99a7ccf9283fc8e02b1a787f0b34e8955d9629f13a58b3c3cd3abf9dcd440c8b1339ac3d3e678454f29f1355253eb11154f99eb32264d56644e0668aacfe4acd140d7e33c49afd6a2fc3469a3462b2f4b91522abd0b52b49f358f25f9551154fd25634d63c9c4aa062ae6a1929f5d8ab3245ecbd2e09f2ae268910f55a5428b234f92a3cd269aac58ec514e2c53e9797e46c68cccaac0d9e12eb52ac919e6a71e63cd234faec48cab6383ec9491c053eb10589fd76cfa78559627f1e649afc588d14953a3462a276029f045a757e5884e9c576cf9d92509333e5ad1126ad14e5da54a692ab122210f49a9e5254e2b135483fac45a962930b1a6aac15256a4e5e97097a4cab56889a5ec73469aa7063cbd2631d0355afc899e668a3e2c4d14569a2928092ab12fd3a29a8a9f4955ea7c5f95229abf81824d3abf6897acf9383e48fc0e5a223494ea244e97b0113b5d97a4ea522072d2069d8fa542527f24cbb33e5a17e832557ad10bf3d861156a69c45f8f255964fe37818c979669b2529b311137ca0755948bd8092f8a841b1c3f8f637c0c638b1274fe638fab56e12a9733c8996244d769f1e62c65a2dd5ac715a2b68a33c91a5e9f296b796c0c588cf27cb1968a74ecd49daa61bc9f33c4a8d6a5c0e5a40e8a27c9d9aaf58a91))))
(br 137
(k 9 17 0xf7335ba745589d2567ca461e29d3318a910ab488999fa79206c93ea753e2069d5f99c1f2931227cade3622a99a7c16f2134503968b73e636915482de531b1422d4698089f59d244a56e858951de8e2a55a48d298093e799233cc4f9f61f210f3938559272917f0b21ef3488933eb449687d888b794c0d3a7f080ade66284348d1989191a542bf0ea264f956849d432924e99809e6b54383f53e49afc49927798a3a1c7ea4d7eb53e9333f41ad8abd18ab11264f92327a7cc3de6a710e4f868cbcfd49afc99a024cc1fc8da66879f281d555b2913b012c89994743da32921e99be66262add228b1e69795752c22cff21918f387881cbc52d227f08b91a064c5f30f5b947314889e74b1f2316222391119d7c9e87908b265f33ba595791a6c988f3243238092d2349d9289d4b44b51a7e9ac46cc5a2242a9206c962a448d840d2180d7d3613c6740c81a42c9628c91a290c8dfa7d4f8f940d0b3f42652a2653e4589d40a6c499fa85a448587e95af91fad143895484a5be537312067e8d1859f57ebb16a3c8c51762fe169996897a47014ccb7459153150b06f568d1a6a4a7909f22af393853a3437ab48aa52bd628bd0633fab56e8b0f38a8b71bc5bd54559265bb465222c91a5e799bd8a26449956d185cb52248d154a50b1264ce1680893949e49498a1627f2770f2fd2618b0512779a5e1e64701113154fa2cfac7)
(br 77
(k 8 13 0xb393e0c95fa76a6216919e6a91529d908cf2d5f215a7993c5f93b530a9858fd918a979c84568859bd92224c529c9ef91e617af35fcad2e27c7cadc5b8c54fc8cf30f390a5648c6f54b3d17330975e9f219335122f94ad2a47cc533c4f54e6289167a03230679cc5a9fc97a9c2e4213a7e895ccd7b293e57f1b26a7ca428da5642c53e172112e4f99e2557f2b0cf418b55fbe6c60bd2a60acf24233e570b16e4f99ef99985e916971f2bf7983e68a8b2d4568fa33e562dc9f7cc1433c9f9a8b71fc649329f7ca5695296a2a7a5a9454f53216a45adc9f132cfa78cf27e672191aec91a1627d0b13e85a0422e66b70b1d4c8d8f963978a94fa4c27d8a5da562849980c8e0a495292a6b1c7c8f93e5ba533309fb1c8d0b4a9630fe53927534cc0dab5b189399c2d7ec7)
(k 9 16 0x12f42c68adc2fcb768b3c45a3e46cfe47d6e53880a2d8e678872acb70ab8fc2c2fcb768b3ce7530b14f92f0a762ac416a9785c85522b43ed043e89eaa52950ad43166afb5e894d8c404c545af492cb58e455011538dca49797f0b68a4c548a6a7a935e9a225f4d6390b17ecf27cce344bd0bd97a7cc73c8870f29f18a94adc3461e31622cf03ca7cb76395268a7a17c6b5e8b724d5b2f458444b294adc2fd42cf0bf4396e6795695a545b845a8526bd0735f92f49895afd561cc5fa4c39aad9ed10fe88a7d3b3320227c45b3c35c069229ccf1626283ca76029f9a8a703e9329f4e9fc8098a970c54f9313156e3150167a2e4225298d8d2d4058e14eb72029f0b545b3da32312d5489727c5ab3e560fab10a133d16b51292a5164bab6420fab527c858a18aa02975e82f4ad27cd64a9628b25280a4a792172d639212f42757b354942764267a161ac8794d348f99f2d68bcc22d6e4a501359233cca08aaa756a2acaaaddf668ca44f6361562ad7f3513e5bcf53b013f8b116e8b0bd2acb59e66b4f93d49494d3494d556e9d9984d53b554f4a2a7a46c9d5a9a2b712d4bbce3e1239eaa422e521428b2d66a88afc5a9a213b4931516b712d68a4688aad9f03))))))))
(br 129
(br 103
(br 122
(k 9 14 0xbfab90eb117aa311a4c9229193542d2143abc4243ca7d7a4849157a5c1a284a455e4747da12914eadc246c34f41e48961cd53a20a4ae169793d91a6a9d132af3b897ddc7313d4acfa44b0c4ad2f50cc53c932af4b88ed0d2308b4e95f2f5bc3c485193c844b15565b89f25499132a790eb15d94f13268986164c52cd162ac38aecb32f96f210c32c4fe2c5fa5bc744e67a1cc5f1a321a1c3c588b1458874c8b17d92161c653a1221dd628b0f221e794eb0c3f9fa59c94d0d2ad112fa1a1e8e90f8ca655f470f24c9565b899344292b13e8bd6899c53cfa4e50f405194c85ec8da27921e5f94f91a2c58a5a2734f5ec25462fcb14942ccb62dd2e4a57e8b08159a92949f423d7a5f94f2052351d66992524e6469785ece60a292915fc245e890d1c9ec8d66d14e89c9f41f563251224ec249ea424f4813e90f48d661952b4aa64949293e9664a4794a88ed1c1ae7b234cb455f27)
(br 132
(k 7 12 0x62bec4e89d112879a8af55d526285f9a262a456f2515e1b5355896e0a7a652f352de3a4d57b0123a4451d1120fa44a76670505b4488f6885aa3ccb2f09d448206669d3eafe4a4763229eaac76032718a3153a245521b4bd0a38eaa496a462fe3b191525e87d245462260ac54b8bea04d14650e41468c764e1a223a7344a5c2ed129d1523693a5f8972247168a456f1f)
(br 97
(k 8 13 0x2bc3144595f1d929f6a913592840c2d3580a1c44454c75f6216286435948d1d23b3580a5c92a325453d2329d959011429a9a262cacabc652f0f24254897b1494a3ad1122286364be1e2a63b3d7d8d14f49ec6c629fa28ac5958fd4d448b14a1a7c844cc76022d4a3484909215496a51848ce33d4852b57d1423c8951c745e8485e679509462648ea7a3ce5aa157887256af1428b5a85096624297268ea790eaa31ad522848f14667142874ed6633471523cd024f54f2fe6a13a898891d11f591e73d067918a32fe3a79d3e322f45e96a599433d16a5e942bf1fa8e84595e4bbce7b6707d5787d5198a14648cf51d5087ea0448a2d6a284a326a975ed3e0221688a1c8e88eb44c538911475432109d99850b44a99ec141f53a22d6a19c6350afe5727)
(k 9 13 0x479570b0fa4c91b2756a25c9e95996c2c1549d46e7a2fc43ade5b2968c7c5e962459320819ec6c5fa2d6a16a519573d68c042fcb797a232513a152972dc6716e9d9e84a92e2266a19d1b5484ad8d6f3d7d854a5c4792e55c9c48c6f4b87f3f4a9a390f23645cbd6efb14628cab338a90b538953634b8bf19c5fcb56f1f6885a962549dc9ea2327097a4ea94a433c7ec68d84a97e894eade4a0bd5a96e9719c5b8bf2de4e8b28e4bd6e1a35993c6e031d020a84c5a78879dc25f4f46c8440c7c11a62c86cea3cae022222a4c5979dc3bade4a4ad1f53c12b2b4c8a15ad1e322332b2565ba46a38fa7ec3c95cbc5b895968fa255237ec7da216a5b9945acf4588774cc045488fa556f2508b5089ad1d3222d5253d2b1903592a4f52338c7d2e264255fa245531f1532b1464ac668e11941a848fa556ed18e93d27b01253191fa1953219432a6491a6a409f60223a9748c91a3a998cd3c9e92b23a65808a12cc5353d79a0632b5152476324f65616a549354c91ca68999ec3ccb251467ea3a4044a9331d3291d085a533d474fb0125a9e8438972acd73d94a3b1f4883c9530595b464eaf))))
(br 143
(k 9 15 0x4f96f13056c144ba1d6f091e626aab6388ca741fd3aad0959486f82a256ecd20a4c86f28e25cdf050ad378ae9916a4c9422ec7f569a287858953352721c4ea5de6af12e1536342d8e17d6e4149528c5a9a2b74d858a4a82b149289f62a16910955597a5684fa5462c16a651a6c689491122d5624be03534dade120b115a7f26d56524892644cc648c913094fb1c13b1922448ab4be28289282bb2d4368369bcb544c2536b7668549622652b3d13725064a6e4ac527a5ac64465294152e639252d56ead12e5bb449c8974c952928a3808c9264a0932a95684e502b58c89912a2652e4156ebb0fd3893d859d43d92e9d68c74a0856ca64a525294656a46532cd18a68a7219d5a19b012028cac451a0a96b14ad638c525519344ad5b8d12b44a952c50c54aa44b54bc255f23043aed7e27cab638bb1769b0ad3f512915b8255a2b724ac55782deaaad15b41136548c76289789f91b1d5a18a2fd12ad5bc942dd2a16e43d5421d8e7510e5baed5a18e51ab4439569110b4383890e91122955baeda231c25e5f92c115224ba1ca99cd5ab744cb6122bcb74642665a9eab44c82fd028727ab74a84f5324892d4f502a3a1c3ed2a48add5abb1e62b50e2ecb32b53e21c9f63856ad5095ba259af9)
(br 135
(k 9 16 0x9daaa7ab794bec99c9416f3d91c045d8b74e84ecccbb92c7431d56314bb274f94f844adc0c68ea52895ba744a56ef948c4c4f4b3588b33160a4cc26a59ac4c563862c152f47558bb4156e404c512eb7978325567d2644b8de0f2973e83ca5d334d13268ace161272a4fd5884e9f6021dd764858b4f07985868c9d639e8bb2cc3c8ad808795d93a7d242c5a7a5cb791bd4449665b9254f48cd1d1e4fa022fcb7858f52525bc951916e91c050b338b12ec85acc48d62ab2fc92a324657680a7c8c9232ce02225232ce4a3e5f6b73c88091248d328ca7c9188f44966225f6b74eb347a95a5548f4493511259c9c598a37ccdc8991951d1d8a28e93879a7c8e024050b3e57e19b01314389195095a3ec1fd2948c4c40b344cd7f1d448f5496465350b4144653d34ca5669d5b85fa67193d44793d508bf448a12cd3a17a549d454a24415669d7ac2c94a5e1f25185f90d16324652115264c15eac525e4bd7e14f85c845ecbcde46428f3d599e43ca8cbf9ac052ec328e3b93d0a18c9eb4758889d1e023d519286b75d84cbd46696b19858a3a5f011193d68e51d86c50c5409524a861a9e5fa060232454b0c8297e997ac2c80a322dd0b7aaed2e09ad3e1614785a64a90b13c8bb4c9f454b167af514d52cb17a99a1a28f284a8861a04d17ea4f679e83c9333d4d69f0116e628fe2dd7725918a3b0c51d233fc044f9e64dc89d1d86c524679aec8ca863d44cc668e0d11be0a4cbd44cc669f0b5985366f191a222666d1e32bb05bca52f11927a56ca5874789b15f2af)
(br 99
(k 8 12 0x252b7212f31e6b31252b4fe13e47c64929fd9a4655f232227c8af4256e2662bcff09919e6c505799b198482b69b09345eb0b0f52b56e494f5999191ea27e32fba383cd1f4759857c66464cc79c94fb16691c258a475090cd2bde6b311d488fd5794f3f59b238085f95f010b35361268bd617270f540547202b78e837ade2640492a033515aa190b18d1eb78482de3a536130118a85bd52e02659a26cfb515d895976569e70962c9410b519634d8499a15f670fe319374f8ec06460875698b0921262c4df32f)
(k 9 16 0x119142b124a44d86c52130b147424c36284896a689ae022650940616972024c82a60ac525301619e625d3785acc58909628c9264a4a9f09346162c44f52161a12c58c9475247ea3a28c793f66b4f16761a8223e9e68cf6032320a808fb1477dac42264a267253d56230cf562c142d6327a9f651c559f67f449214bca69a4a42c466a3b0147d1c1870562861becf594861a74cd19b1d809fd6616266d24669633d058a3d9a57c64849f61294f4fefb5898af50af5899a0feb315ea11628f9ec064623caf15e5351e68bd6162ec56a665dc24488cd8e89d10ebb84bec8494966c04858b154bd44cd161f69d0514886f61a2c19a4ea44ad94a02633f86f13a4fbed77131868e8d131612242c30879e97b2729b09476022130b7aa5c9399a6191d2c421305479f6bb0ad84b164a1f73d31423e1268c2dea494afcf4849623ec8f66d34bd80c8c0ad9498b258499a1bc21d5afb31626f997adc324406133543925094ab4ff13084a74ff0142d6e227330ad3456e84ca50b9b8345920fe593456f2926a23a92a759224a9d5bccd0b9382de3afb15af503697b0b619ea2374d84840993514d43a97ab78ec048490930c56992f585cdc27c8e8fec32de02284bd16ef585c9d2e0fba8a1c19b199bc2df2bf)))))
(br 121
(br 99
(k 9 14 0x17e58854c94d1948a72cd050a49fc9f91ac4876288f2fc2fe328785c247ea324b65222c59cb456c258a26259cb44797f0985c4c54880c54f9578112b585c059a2ba2b5f2a88bb9a8770ee732bd522bca9246b12b58b25286858ad628992d4bd9ac048e94da4901454893166b1984824e170920323272968cd4b48c95224e174d84a245791642c37b16bb15119232939498a0ad408992b4de2a52709858c52328b232af8abe6272f09aafe16688ad315351a31d84898c2d9a2a44bcb111273548589127d2b58b09056aa54e1674f2b58aaf0bb46b364a3143e54eaf8c87e9228b2c4232af7cb1457a321f422d5b5d62ca42c5164641f48daeb155f1589c3c9190124d664a501163154588aa2d2d438a6a5b290b13164b0f1f696c547d9a298c2c1f71515a58c8d163cc05221f692ac50b1f62b66291967016691d53499a0285a2a4553f2b0b10d147a5f0ba6858c8d598ad243152a315019799b35848c518b1913580c8c2348ca058a2849980acc0feada48fd2b6021764a2c4a78cc555f27)
(br 135
(k 9 16 0x44cc4af12a16694a555f3d19e57afc4f4895988917e9998b341131d9e84ea54bf98a1227a7913ebf6189d15558d12b366bec548c30c527566af3c8a733d090a75999eaf4a97e2ec50912b366c944b99e09f4ea5c4b8972cca9679e44e8890cf38a753ebf61897454424f24ab3c679094e837a9d2ab357c646684f92759abccd9e85697ecd988b313e0b14551659d1c2cd3a58c9d5e0b3349929d19248a2c59abd4f3d0a94e97e12a8b0bf34932649529d53cc62608ba1a9c469534709d5399ec33340ee8d2a68e2cd155154eaf23e8a89122c0fac956a754e2cc3e95b155799f279288d2b4b1274a6a7a5aa4e2568acf13d40915898ada2a9c858971661ec8198a754e26e8b274a167b0e33210bf2b4558b34b93e57cf59a2b42fe52c30899ab35f647c56ca45dcc45d94e458bb242255faa757cf4247414e446ca494ab4a384a98c8b53cf55ec589822d52cf29c9097e971864ed2e2d6a78ba4aa2e8e095a3cf5354bd4eaf8cbe44e89f5d89d29c94a5c548bf4eb3c2fd3a19f354ba267d8491f2ec13f314eafc5da5c47d2a5f8bb22c4e846a757645cc4f989a9c47d3e5a976565095fb3d220631fd7e2fd2e9d212598bf4b889acc4f47f13e261fc635fcc53aa714e17f1950820e32599748c9e45389bcd53ebf4e90503fcdd3e4dd165d2327954b3d86d1)
(k 9 15 0x12a82a5c82a744ad2e4ec741cd3a27515488954bc9cb193d2349199295338d14853a3463a2cc90a7626bb1354853e4045160a255fb2b918ad23453cac50499ab8994ba7e2a044d05469be8aa71192b68a9713a6284695a8cc86027ed8c3352e2d42052a8ca7aa77e92110f13336035759897062a342cc4a92263539573d22a9eab6af1310b56b35f20798ac0444e8e8592e24a488a77eaa62b2b2164052e46453c064628525142286ad284fe3254e8b1428fa7e2b212928fa4a2d44163e5b4d425e3e8ca4b214e8a4a7b13040c4e7a9520b254654e3f5350b72b6289751cc91fa4958a21d4e81056a0453b250e0c34255a7f3c856a059b4913a4f4fd43cd4494c30ee4ba653a1928d2748753c8602b393abc19b1f2328491d3363f2b2329f4b91f14e29e3ef95791522a4bc2498c84928a78ea2654509276624252ed110992a2626caf8cbe427662335354f87e9193f53e3f53b31689132bc4a95acd7cc7d76bf1374f91d20ac30fb538872c66f094588faf45e90568c742fd2f68c2451d2f8cb0d2e25d5747c809f64b868a5e3f1d0f91254653ad1439194bc25760973461614e22da2b52f6029112e90a16828bd12e5989745ad602c304bc657a2a5019a8a920ab525e5605d4d586a913abd0fa8294d43ad5a3099390518b090a9908409f613271fa4265e4864f1925e29ca193843cd4509353ec9d3e16a508874cc9d67010b38098a42c95c152a2a4954d63a405052033524a80c84f9b190516c9793c7d5ecf)))
(br 125
(br 99
(k 9 13 0x12358b34266b70cd9295b235889f0bd4893e56c8d8b092661ea56ade521f2b748c9f62c4c58856ac6120569fd22b727e27150a31127ac4d1f0b1134255616b3fc4d6e20240468c553f358e868a7c455014fc4c316128a93580a4458a02cd919132cc808a34890114691a4a3c43947898489ad46bf85c9c28e162c6ab1532316358adc98a470b8e8859f47ca1c2b50e091aece6467c9e44a56e10f5385a472d89846499988b159aac44a22b714625a9aa6443a26622ac44a328759c2c298ca4e6020b73cce499568b1a92b7449494d6332311996be59a44419b538e9f2224ad08756b1622ab0894fa624462a315f33b0b31f851d6d3b2b9313e50f0b12a0f29756889c5456912f9488f966adc85844d3e896282dd5ab128d1312a58a16628532c56f634884aaac2252ab766c8e131f162226892c4f93e89aa4e62a8d134891d15244d09948f588d747a93347d22534b33d562628b12fccd53cd462a2666be5560bb3152a3d562226269111f44b342262666be56e146671e42cd622fc9da8cce464f2f509ba76b1599271f4915184b966a1d9c4093244889558dea313b599192269ab139c249ca3a16e40a26622c4266628ca266a113197cb36170f)
(br 135
(k 9 16 0xc31227a84f61a5c2acc34e828c8ba3cc461c55264c428e62f5085a6662cd0bf98a2ac3538334af0b0c53c922ab0bf8098a4045f8f2a131522232a16688cd1d2f25f274edea932027a90b4dd42106f50f234a853a1ea80d9d4e4bc97a327962b0d2ebd14f8590b7a8464ab4e9130b6690b2f6b9ac68dd1c4653a44b358619b4742c9e912c353acc80844b14971669d2ec62962539765f7a884a5ca697a2f64e9da4c5da2a3152e25d12a34888912f01146c51125f8f31561a7c588b14488d89518ec6a99e97e24ab124abf0ee2c5125fa444b8bf4bd4e73848b1266bb0934c8f25d9194eaf44ea7613ab11e68eb37a824552971522a49f4b9e45392e51c4668e974fafd86cf0891929a877a3a75566191527614691a39869d22659aec44cbd3e4ec4a946ab10651cbc2768e454fec34b85d92e253138a847d2a5fc7494c4d12910fe4bb0d6e16e95156bf25e5fc244a9324ebd40f3354f8fea382ccff37548bf4bb0d9ed108b5398a116a71129e85395a8b94a2ab7488a6a245397e7d25217e89ca56e85ab4d114e4b897a5cfac58484f59e4a56e2c7294b9e451d3113f354bafc4dd2e18d4e3153ea361842d5a25c61a9d0b063a6add133111f3389723eb73ccf4186894b93d29a895b86753c659af9)
(k 9 15 0x13f1d3348991912ead8493d2a64ba471966af428cbb274a9c6e2624685a248ec661223a5dcf4a4a6b192259ab303f8a33e922ad8d99a22454e4aad84be425da259856c6cbb1762b52f097c86292a56aec972364b84bc244fc4d76d11a25683fc6cbb89be52225cb312e21c4a922632f576f96686d19a33513369312faec426668da5c44d0945a3646d2e23aa692f0944c875db444582b652918d85ea548934424aa6aec9794ab425296a4abb25d5a878488da9c29d124aaec4ccfe23289d348da1d76ad66be65e09191a2c970c34e9014b99ab325222ac32d48a85597512913f844a45162032f22a4bc9584d9d2ed193adc5d8849eb334ba3e1269713aa322ac39391b13e858488d31d4256e24c80b0cb78da5c4554613e7e96f334bc7c3d8c32dd2e212970e301978a3a8e161226189151c2c30d431504ea8c519169348a121b5151429761c066b275e88dc4c5da1cb709f2de3a9711651891212875d82328ea7e13331871b4bcbc94a6a192a3858c313e4391d61a748ead42de5227cb78e83ba8e16914493b16e4fd1c51c2e2a1469f2dc4260209184d9e3a9322a4d602c34bc9da246c10ead8491b44d1942d9abb0bb8485bc6c18d0ebb66c7df2bf0bd3443157a315f216e4bcbda30912e68819e8f191194fa5d7af5998b713d4968e9bcd42fe8e9b8935bb447c862ac4873466e40468c765f090913392e2f4a9ac89aaf4f943919284f93449aa7d7e1fe6e17e3fa7c538aa8f29f4baf42a52ed197b0e3609f4bcd45bb443456e1a25ea5cb71a22dd7a8797c245ea2291bd576cf)))
(k 9 16 0x4ec24c32ec18659cdeae09d255073729e1e93abc5d89915e4da12a913684af431612f92783e55e2554f28e4e84a445195e49d7b1d0a92f6624aaeea62130f212bb15220d2aaf95851887a8d8b090bb43d3224f2b0ce4186787cf54229d0962abd662ac16eab48c6c39c3c49d094887d8e91d59a8c43aec4a8915184a9471da9a561029d23a9921d66af68c7c3396a47509256c34b8a9967394754609d2356668ce42ce8a61897a76132b1524a9a31d578b71a28ed5d762cc4a9a223ad1a194610940a74992548d59abc20c5497a9795966c387c648e839ad4a39389aa8449d324d52eb528d864ac29d024ccd4bf176b128e1224e9112739a9cbb28c1dd32af68855e12a32ec4acd1ababc618a757c3c33899399464acd157c9d670115e5d84cabc80a8c3b94e938bb95c3d6649c30d664d54f0f0618e68153a5c9b92926487c26ce5990914e4ca1327a9a8cbb5e84766ea323a95a5eaf2ec598b3578bf0bd476ce4f2cd4727095578b351935272266b31d0b35197f314ec3da2f5)))))))
(br 103
(br 125
(br 102
(br 89
(k 9 14 0x2d48322e4ae1609344ad6327e99c8c91991a16514514b58c9fa5ea3e2f0124a85bcc8c91d8085391246a328b14229d1222632675a88bc04a4bcdfb1b11a13a4ad1e3204ad168f1933895c1c4264616f3d8886d113452d63347418a146426a898bc945b9472dcfd8ca563a0671fcb7a3c7411e33cee331780c0c8f819e8a4d5fa5ac7c79919368fe5acfd0e2547f2368d11e294ce8dc668e2327e88fc941fc9b499aa2447a74478ff3fa54a993fb58b12051e8da6e2e01744d9ad2512a52743f8a526aa3a3687448fd2067f40a560ebb040c04408fd466924aca79a92512540a6b1f40c56d4747e6b495da254a11222602a51164288344a9d62272674b44e5492692b809e41e48b0f65290e672887a99d022172d4742ec8b19e731934a252a47442e729fc0442e036b41c8ba228e9494e4899a89cd2c80cfe161849fc0452a26326724a8ea16f350b1c8087c99c39c6d2a0957ccc4594b784c94928b79cbd53a27227a4ee9a9a9c4838ca742373d406b21848da4e324ac49c64f59ca54f21ea8ca756226a791ea2751a07267859173fce44e4f24e93910e49ad4cf19508f322eb72128e9651034d98c2c9c93f98bf47f93a538da45cff4753b20e8dd1d2b1914225525338f54e892bd6723d6120ce83a369523633a9e3335042a5493988952751b8cbe5130f)
(br 80
(k 9 14 0x24c3dcc6bf202558809625ac8c8e9494656a488b5526026345887a029761c5c8c9354656a23a809fcc15588723af7135338feab23244535488f78ea028b5f82d49192891a4cd48ea0233c65870325a8e9353c90f2672d1ee8796a25c8b859371d4c8319371b45d011ee3dce24dc4692202b523b331068083ca0e669746c19e3a4188ba2c6780c0c2d49d4392e0ba974189a9069719d270f8caf4889234451da18992f43c8feb19a8550aa9717a798c87f203190d2a727224ab1232bd8e9174750b1259fa73238094c50e3a45d198098c8e8b18889da468f2462f6773f41c96907a59439fbfe328324a858ff8ebcd16475014d899273250f29cbd45462e2567188d24a1a16475234dc044d92a419012f72d4e5332033f45c655621e8ba2488a4a9a9c48ba3488a3a0f31780a6c256a599cf74fe624e6030b11e4b53f4b89fa3cce2a2bd3cc6586c7)
(k 9 16 0x2ec2c52249409f535ba55771726e83a7e212832452e7b88fc445b9ee4260f23133175daf48892222e892456ec72022ed014d9012d58616a6316a734585d8619173538c9445824e6a71465769d0ce489762dc3f8ce5d92335448898c836c752f80a941c54a4e8f526b254c8f540522ab81816f5b988b72d692890bb43d322b61c66aa6c3d3a46c49a656b197c89b08b4cad57a08724e3238c3c9113618c730f2448793dd272b10e3f8899ac0d76a526648899a2cf74d9033e526b7117399ee3d87b98e5624c7ec0d321a4f926a7e96f0348aad2abf0fd8d87348e7e466221233f7a84991b39afc4988b1fa738bb052a16b1f4446096b19232466228b0498e6c18cccc126b52466211f49ad6331b2228f83896e93988264e71f8cc3df2099425ea132838ca0245d2307d58c65173f0f51624cc65064451d0e21067d58c6517330499872b8c9192d4fd80c6c7aa320e299498832147a89705b38a7632996181f4951c6329939c3d7a26c3d51644922631358b883aae3e8897a245ea7311f2f64646491888f50bd4cc65fe8312244b0d8ea7)))
(br 122
(br 99
(k 8 14 0x22c47a0d7aa113659a945997a2ec19d123cacd4a106b724ab323224452e2281a0e52bd50a1c4d87922d560f29b5d8bb1114a4e2ab2228ea6c5583cc1d37599983caec5da9460a9c47d174752968aace60f2ab2524652918245a6e96b741894adcbb11f51e522dc68ca6b2ab81833a24298ce7911d3fa8566950fe0971d27c0b3438e98d160fb3508f50cff8e9fcb74188ca6a8b1fa8327e2968b4fd099a90b4666673539114a53513f2d22e4ae328889194a2c8485f3fe323f62245c5e92253d1c48a5e5283628176559292b949f4948bb9abf49d8b7a3c742563a25506255772d59ac429495aad8a13f2d4744cc9194af49daac4b5298ba2229e9dade3a83044cd53e55906c35085d9870b44423ec695852aee87172569b8a52f66661c7536f7)
(br 93
(k 8 14 0x9ac1c47656f720e59c8f9fe8890b48ece970a6f724688a66446967bc1e5695149244fd27d624ac9fa972552408d23437b9514fc5bd2c5bd4c07e73a583b9b4917bd0d2b1704ce324cb04914a883d2c48cfc2552e20e0f335889fc2d1d253171272b212a2c8deebd26626a7ea541fe9529d4c2453a5884b2949b1366307eca5355894a734ad0e2e4fd1f266a1c743de862a335a7c5e06bf10f4e8839fd0f5283fd1ca3c1d2a0ce4d54983a943f4ce83a55120f23eafc1b50f3f62e137454b4a7a96fd83a548391942cda7ea1e874c83fc5d6b28e3f9fa8f29696a1e4d5fb0758acc48dee4c5091372913e915e843e7a7921c8b9438ea52bf3dd3243c19eb74b2068704ccd62e8e93320e9194afc419079192d8b93587bdd3a4752952c1ce16565397e96f1f21e4ccfd2450f5589143cfd4ecd42dd438ba6d2ad1)
(br 75
(k 8 14 0x4ab04c3142097ca522a14194e2452abd1174653e2229348afc4f8bd2552245d231fc91246fd41ac45291d46511588426228cafd3e2fda211e1cd4e7527c53839bf52b1d13e5f94e9312a474ea48a6c1e6224467a475114244ec64fd589554765e835eccc958c55e8b7688b123abd858c313e48a3abd889232ac8e9229b1625e9227309aa7d1d38b0c628a1a6d622c7295ba0e2ef7119628955f8c5162959582fc968b1cc4751958a0c7b97ec38b84a97e5398c539cc5094e9304093f4ccd52f53b0c1e5195083c9631962a0d7a17f1d2ac731354257a45d6e8323ac368c3c46448c5d8a5f8b709194b14878c38e92948afce2294b71d45b92cab4a8c511950af43f87362ac44a4f7a3a5e254f71024aac67643add0703)
(k 9 13 0x29d0e2452abd2cc4d8b327cfe489fab1232858918bafc29d075f8bf68883ca497c244d6131147421ca7a3c657b3316e398b7278b12fe6648ca8a9292a531728e5462e5bc74fe3148ea2ebf2125255594a72b748848a8f29273234642554996a6a94c5c598a8c5d7e2556f1d7ec0c5e96e2f468b0c4f4ce83accf214253af4b74384e4fd464ce83acc8ba06b74a88396eb35888e9359293598a641673592c245b89aa1cb316e932d8c32ccce10253102673985957b2f0733b90f4326243add17195fc3c8b89f21ed16189f2071d2622d2994266b0f0d14991d81a457e0879233550d16bf1498ba6d6211e8b1229b23a4a5094e54948c0d6e26c1e693114744da3a24ca5a929b48ca57af71478ca162f62217b193f54e17e9f8b858a6c5ea570708caf5624ad2aa70a15e92a5f99c7f9985f85fbfc53a2e5f31a2c2c62e4a8a75e85bc75a28312a5ea4c1e57a538ab68b0e1e26c5366213e9b92a3b1721e8b85b8b74dc8e12d12222669b8eaf5ee1175fc6491a2ec523a2fc953682c5064ac752587adc256468b9238c8958ebf606c1))))
(br 97
(br 123
(k 8 14 0x1010b59aa7c13eb527e9192a03032f44052e17e5acd53e17e8093a4889f13e8098d6b358189f13a4bc744ec3c94ad438a441c5234916a4892f015e898a7c49c744f51d38813d29a5c764a9127a4764a26b3109f24e6b3d2fc3d5218c5494c8b9ac87a2285a1c378d6404eeab20e831229ca028ea6d8ea11092753e202978197a25a84a7c9ea5a92a450f54b1496a6a48e124b4404719aaf448a1e9d5d887922bd5090313e488b6a749141cb54a21f3d143150c75dcb552d1)
(br 95
(k 8 12 0x45c6d0bd38a4445da2fd04fd1cb6315222ccbd292d17e99c5b5664762e7f033acca392584a7c9aa7af988871102a75ec3c8bc0c4993e2f4a3acc8c9fa83a7cce202b345cfe13ab327c931664fa841cce20874c9226780af61e4ad3f3f48ba0f3581ad442c4ac917ca9e2a2f438a7e221d438a7e3225e9f25e918b8a3cd41c5424fd4ef925a50b445089a3f54e4bd4780af4988a6405362929f9ac5e361f24fc44465014f89d2329886327e7a717c9a2a1232628338fa3dcd54225f3580af61e4bd171299fa564d4fd4251d979c44d50997c060697)
(k 9 14 0x11e33a0f0305b9688ba129f5ea2231419d52a18188487ec6d032130f4baa4878a90be838ee9323e060bdacc4519102548835ec3c0e29f9a93d4b49ec75524d57b1b0e280c0d2ea1142529034e90f40c4b636879038e9fd522f44d8eea906741a7576d12ecbc20d37879033f50f9e90f0893f60687c65524ac8314b0163826cb487a069d2368788ed1e06ab12d4f93224d3abb1194548aa373d3f69225f1d818bb31c9bd445d97e5aa9084cd61e4790f59841a5cbb26a12f354184bcd66f0f4faf5a20ceb32f5032065ec3c8189ba4e1ea9152152529de065ea5d8a20e474ce48c0c134835e8718188598abd48a5c2d85493b1915283cf4ce27b371195ea0d2f0f2228ea325990609f434d841c651ec7509e48591142d29388c741881942b531e4a538c723280c0c5994f1ba3828622c79b8a909d41b44a1032a64892856a3448954acc2228946552a78791942c50c44bb22283c0c16a48c469f1b1f220e93948c522494a862214ebd14e83a86630f9e90120640532b52a4a702d9373f9227ec6d52c510b29296a0687ca552d108cd1d6a26a7c97b1909ac657a46e7aa987894aa6063e5032a487a36bd4b93f0d194c3d1129a2f43cd361e4a67f191194ae1e5267f1523285cb58ea1ac85aa8421e976291b05b9ec3d42a91761fa48b145a92280a86362329ea8a14f3f4d662a13161ebd1195d85093abd87b445a95268c0e5e87)))
(br 127
(br 95
(k 8 13 0xc526d7a4551d68829cb78eaf48eb45173309b2dd1645c1cc679ad1c1a275458ce6d0bd34517334e8499d426d7a68bcd2e1015ea228b2aa1f57a6896e930f38cacd6a26cf30e2809557c90725cb768a4d231b03993d1333551e4a9d598848978caf427662274919abe5261ccb324c6342c297358d9351355ec6ea64d567190e2233674392e18e2e1cc7c98d4f430d13e4d248add170f04e98d2a7c84cc9a9d6888759814b4559a243193645d0b0db1934a565a888465a2f346c46da2972567ca3252c2553a4f9ac1d26bb)
(k 9 18 0x1114642a4c12f52659c3c41e5a3f9221e683ace8a2f61ebb13f1165d8833ceda1cd7b458c9454fd392736d2235d9282ce334523f398e88b3140e70741976b396b1c2327323280a2d7a43cb521e43d0145af441b1d421362330f49aa44db1d8a21e8090647d7715083638a92744eaf577196888eaa47cadc49916bd1362cb1923296a3ab741b1c8e98e5e89b24c835b93310e5b93583a4c23d3abd5db440ee41a744d51987aa5261fc80b1d36c53c89aa5aa912214f1987af43f8d145adc5386721e8e91d465e680a2d4a4d89b29ce6c114e2328b7982865a8eadd06c723a475262329d5eaed2b4b1f22664ae364454346e1e9354820d4222e230f23a878938d91624d52d15b88da44255173310e22d6e53c3c28516314a787aa420cf3a2841a852229c918d8a126c22a88a3a799e5428329c95998255e649906a129e1e975e887a4c4652646506bd0a945a9c43e32d15a8b53cc2a4fe5ac6c8d9e646cf32dd3a2dc5bc4443a231b54c3d6612b071529fa1e13254d1e368723621c9711b4dadd7a13a9126648a563ed15dcf43989eaa44da552e4f45a907114587d2231d63825d370107d25517195e84a89fa669b5ea5c43e163f8f34da2c2991979896add06c75084daa448884af5069707942506c76291942c8340454bcc4d96e3f91d3cd531b24a9e85b943250a13b96f3d16f194ec3c41c9fa1cda4fc4acb4fe87aec4fe2a9a88914e7d256ba4e63a0bb9290689314a4a84528d29596b1d66b1))
(br 132
(br 104
(k 8 13 0x10f59843ce648d1d075da74879374daa43cc79a1eb32dd521668b17b0f40d6a26a1365aa91069d20e5baf57612b2458ea52daa6ad49a8859e6c51365aa9252bdaca1c295822066b5a89f5e96e1acbd0fa4bad4b7418a92d4b717a4656a5498a5bced2627c9d07720c6ba7a45762dca6ad44f92625d06bd16a4b44d5488ca0d3abb43937304bd12eb709da48bd4392e122bd5baed372f16a44897528c548873216914e93526c26abd3989aa164daee929d0f349a92a52684a62a9a9f497a668da074d2071d0f39d90a1231d8fa06244970ff0749a74e253481c744b89726d22bd80afc14a838a849cdd011035d9035a92d5ba0e522d4a92dc730ee4788f39aec4ed6a2dd4a831525d9495b8bb4dd015ea6e46f7)
(k 9 15 0xc12f5371b07c9cc92a028ca2d6a4057a8713647e324755211f85c0439c658e26a7316a1cd8e16ca6a6ab5459f497839cd61621c9f9ce324dc057ab128a2769d2f61e808491fd0f21e99202bd08d44aa42951a4648cc0e9a5ead45da1e4ed2d798bd14ac70bd40ad60359438c72a46d18e41cfe4d9f42a606459762f61e23a4965a6523e81a767d63c641b48fa067d63c0562b313a5e8bd5387c92b59a747c9f4e226a9310f9abcc23ab523687a74e2b30933cd4e4baf5038c8f3136932221c56a1e6770e2934ecd416ea3a4e36049a44e29d5dbe48d87d1ce1e27e87cd56a4ad3f4d40734e9c47d9ad1d76b30b73de3a4644e9c53e0f744cd47d26a97a1d7641c5b4e2f70e2b748c0e4a3ccb3135276b78ec0c40a1e1cd6a48af602bf081a92c7588639ef2325e3dcc7928c734cec43d522a4f94b8b163c7c4492221f4b4bd5293083528b148c0c4b89781840cf679ac58e7dae9031f240eba40deec10929073b40deec74689b2dcb307726ca754a1c21c95a4c9b29e6b2f1269a8f324df226aa3c6c4464b0f5989f1269181afc0ef250ee4dcd5521072581bdd3a12eb13dcb31621dd0e2c48726e9b9989125f334b8ab26deea90b141895a0d4a4945ba0d230314a489523cc9f0f340cd63ccee911e64392283588b12ac9b162837bb1e5a07d4f8419cc9b4bac424c9a53846d26639aca743863917371337b98f2b13f45bcd36a9093525013b845926a908731a7cd63dd014d89b41a457ac5))
(br 142
(k 9 15 0x45ac4c71353de0624c17d26f75487baad8e4d50b103126f79eaa57a20cbd0f741b1c7b8f78087baa4959ec0d6ea11e649a564d62e3cc3de02935e84ba2e711ee566033509397bf42253a5592540526b781afc54841a4c1264bc0e366b5a8951e71f2023892a255fa54c0d7626a9f4a47ed657a20ca1142790bd47cc62b2ab1528b81906955b89f2ac4d52ef30972aeb30312e93126b75fb445a962182932acb72328b8188cac53e256c14a8f71199aac4950777baad8e11145ac44ad829531d4e20244cd4878895dc64225174ad76952322447ba4c50e2ebb9286d4d6021199aa86bb4ac0d7e0835bc65011122dc6781a365d8a922488a2c791132d63a5422495549761e4466768b4b58eb109ac95318788940d1b5a9475dafd6620c81a4c3590140d264a487c6506c113b40d06b712e40d164cd0343c4bcad8216e8b63a548785aaccce43d193988bc6c9dc3d033f90346d2ebf68a94538d15b911162a91424aaf497a6ed14b92b202bd3444f4a9599a22a4975ecdc3f8d116695968735ec5e36344bd0d14b96f1f12a58e3e2557b175d8b74dd0123e0f6c10d2b79b898cb47959a558e4ad172f4549015e93323cb763a85ee9b)
(k 9 17 0x17e1295fab291af60e22a29e328baf4455e6b322ebf9fa2c598913cd7a2cd2f3e51722f554acf35f8f3142bd5482f6468ba7c3f57b0125e53bcd831b12a3e4d15b899a0c1fb1b97bcc979fb0125e4aa457a244f30fd2457b015fa5c97a2a8d92f46c9d8f8bf4bd2e5b8952567c9353e526bf8384ea5abf8baec5e9525b91927f0b17a2f4b750875135531fac88d2463063efd0e6bd22e91cb52ac72568d8c73462a16e5db4448d42c7858a6d8d3b4b4638c75ba862ef713e548c15085a96f1b43da22a4c711545a1e43d6e63b444d4d187a365d895c3c4cc55196384d5491523e87c2c7eca696b34394529ca2db40c750c2c8fc3e535d0b38d8c78fbf48ca462cc79912c72ee168bcb52a4b4468b531eba96a85ee2ed2d05da266a9f0bb3189fa37494b4e7170fa9687b97d0f4eb440fe7d3f61e3cc1c45b1ce3f0f4e94910f4e9fb1f12a44cb576b35f82c68e314b34388a922b18b8a29fa952d44ac914aa5ec507ea0d8ab108aa32d149afd2f3f17e19c43bcc4e91707548b71170725e83897a5d0679c645fc55a333041c653e304b14592a1621e4b18ca0c8ca7c95a5494a32a96288c92a935f87313a830b74392a8b688d14643f8e68cafc4c5197eaa48c9294c42dcb639c657e58a75670f1825b92d465a208ca4a938396f4b6288721e9559887ca448c945b61f194057e3142568ca5d8a832cd6303256304b58ba0613f254057e1072b12b246731716d88a0292c0c9292b96aa58a21616e8387ca441a2ea6a6b010e64986096f2941c55a2f71a26292a4d8673de0627c672444b52a7bb44e625b0b454468b1a6a5b19232d112b2848a96d62c57988723244a2d071151952b43845cad2a6725285a1e21c7716c5892a8b8c8a4ac62af359b1e76a5)))))))
(br 104
(br 121
(br 97
(k 8 12 0x4843f65f19177071530b14a549671b14e4592e63854c144bc26ae14b3308b9b94f2743c535522cd3b2183a14548bf18b37848a18975fcbd270c785cde321662cc6b54a2c970a959b1e560d64156699a2c216771ad52f711e3595259b1cbb83cb449c9bb1e1624e8b24e971371be1654b1e0a1461365997553051662757f0f928a311d4b66ec724e2fe3625e4263bfc538a90f29d5989d5fc3e320f6f71217ba6687a2c48479a686b26e48a568b96b1e0ea10a92ee0e2569d12f80a8d7e1e4a528483a4a9d20e22c8795846c148792aa5670313a45853c14bf4b92729cbb17e970a72fe5e9391b4851d9ba8e022429d13a8b2ee0e0f235a2c41cf29f29cbb0f2204a15fa5c566421fa8f21eb33c841c3d03102975fa7451d7e2ce815388b9ba8e32bd)
(br 127
(k 8 14 0x41c35a9c6381fb19a5836c960a931257ba6d52c523e12f1f35883d2cf720e8b52905236f74d91943c7ea3a9523b0553b0420d2e20a973dd363043591f4ad334da5c1a52a8b53af46391624b03414f7478f74e49ac2431d0343c65064248753ad48ca3a5094e42446d27195a87b87bcad194196d3a23e8d91b95cd48dbf40e6774ae364ed2b81c652e23e8da5c8dbdd36bf0b68d91d59487a07055482d93721206bf4e89d1528ca6e83d95010875acf454c15160f35b23283d95011430563acc24c8cc0d7e12117f199da1e875992523290a4c8c8b390af60e2429d19c2d89d5fa1c26cc681a5e3ebb)
(br 132
(k 9 14 0x9d9ad270720e24e568f126a7096b1e560d645cb60e49492bdc28cf796cdd3624c829468d2754ec510e10e7bced4a21cf79588b116a58392b10e82947370a995bdd362334d4749d53b0409121e5a0e74d21d1aa908d48a1e9d83aec24cfa24cd631c970faf7206870fa438a6a3a7d9dcdc49c1d064ac9d8f63de0e21cf795a4c4e8529ae9a1f4a521e57034788d107a6a6e43a4d4eb513a40d0126c49496c668e2cf254064e2152d9ba954626e0a24aa910331d4a4656a4ad25549b45a9f485a5a42a0640d4a8d43acc29c856091d0938c9f56a18b252369289746d038cd34232979da071d2326284bc66763de4b2d52896a072b0b3aba5a157b3a573b49a071909b9688d9fcc526c71136f749897a76c581c953abf041a76324654e20e2fe026b26e27ca380a3c834888cafc3de029f1374189a62893ace02a33e828d4f2f17e26a4cecf1951cdc95bdd36bd)
(k 9 13 0x1ae5a7eb1446cfd41cd647ad4458d628d1ebd07ec6c8b5a88b20e8da4d8aa70932068f11b49a9d1f5a8548714bc7d7612f2b06b4b8975d90b1ad471f5e82eca3a793e994a45da1e81a022068fc05fa1473729e17595fc7448e3e51a662425197f3717ea726e26a898fa5e3648c21d762ecbd3052f1f829330a39bc6d3f3de164cc4bc7c5e8bb17a978fc1417aa39bc2c599825d851a657b018ea6c59a3e4ac63a1e7ba423de5a8b83863a8451c7c6393346e934d26e839ee63cb61649425692ace0608ca528b35ad422e42b383d3447a163044a8d6c78390342c92a16a359cb64e17f2525621d665fc641665fdb49d8cc3c106bf7b98e8f8a31527729a96a1c4b566c78cc2c28cbf3deda232bf232c1a6c042d5ee40cf75f87f4644e9eeb50e63fb0506103359fcc7598b525a4a8d6c721eb345c1e762cd3b47c4dd8e95859a8e3f0b1665f8bf8c859c9c5fa5cc79590b8fc0c47d4628c45947192256a1ac59d2f3b40c4a9471f6084bced1f12f035fc063aa5))))
(br 129
(br 89
(k 9 15 0x4749cc8c2763b4f1234eece4744eaee9f1910f4398e23aa94668f2b1762fcabcf63a4747fcf63e17729838a2c85050cf1d4f42fca8a1c9d8ca529e86731e0a8edb65671085d3d094e9092963e7a857a84a50791c6429d2b291a5230d0982aa6561fe579ea9d13d23e877f82ea4c9d57aa5774913a4fd1722f430a3b3cec4e94b4f578a314f51abe3a2164ee2e276a3a3d9c8ea474f84853e772115e4ecf5fe19c5a8a12955e8715e7fb1e5607f3f65a94a42af25a94c260e4fc45e5251d172dcc78e91790d0c9190b132fd8e8ff90d3c96a4248653070c762a172b7aa0c509234a54a4e93b276ff4187a9fe3d46793cf443a0f299592948cff87811aa943bfcf51524eabd762dc2a696a51765a893c2438ca5194eafc50836d4553050499c48954849c9d6a55d274ecf63b250b54752624ef507d21e122055eb524e8e8817a91f84af54612b3cb0c21e1621dfa42cfd1172751bd44387d2154648c7b4acf2af4c8a35b452d434ec9dd1d474d0d24c8895f9434ed4751c754b01)
(br 95
(k 9 14 0x233093d4ff41c49492c1e7641c13affa1c96369116a52c044649749cb79da371d09d25dfe4892724af71ee9d25d4a4151d10e4bc656b2b1191647fc3d1d055378ba91509254051d2024951d4ad3b09216424a19290f4ac838cbfd6a8b12b52887c650714b46d43250714b848d247ca532550cad3ac308ea65ea0ce8f0e68352847d2593a2e14993ca60e911867ac3c8390b93cac49d260e633d5d27ac92b12544d0d1f52c753aab0be216958f88d9a52942493a12b7929192669dc242de424b5298bbd50647d2513d90a4af58793d25f59287291071914385c7c4264e8c8a12129111f84a256f258e818648c9e173d1325e8be16e8b23b1b18b094894a49ca6a7b0b3f448b15872f29a42cb7315ea204b7126c5488f74754b3b80a8cac92610e9d8488f894aacba49a548ea528591d45dfa991598ea527e92d2872985a75ea13d7e92b8ca75febb)
(br 131
(k 8 13 0x4a448a033b09194c6c4852d2922bce32916a62c95222d4af809ac1bd4a0c735c2552294a95a95f2b2522961252d2b57851d2957c66768314a849825e9270d7095a84051e41a956e257230f24ac3c97a7691a1e7710149448be6964ac7ec044b58a7ea46466b25a4657a485fa8357a2c27612244579ea839689125a94a56af3d52a1ac94abc2449d94bd642ab0d61fa952447ea7506122bd1fa46494a0d7a951f68a2ac7b95e43aa45a9229d848485fa2556f230af4a841d0d324eca5eabb06f94895a84949dc94901919ae424a41765f45c8c6b7b85298a1ad532b06b54aee5ec3)
(k 9 14 0xbb1395b85bd2cc7529ff1d051c754a20dff1910b5283caaca312a51a963b01156106f75d8ab2ec5dca62e146bd2dc28d82ab091218de63aee3af512e21cf723284a3a97528c725d6a464286f74883fe16f54250e425193ea75761eac75584ea0b211ef294743fd0e4868e63c6453def0b09143c4a65e48e8e7fa9f214b89114b217b89563b155e1094982da4cf752b047a922bd0a54b94749d82ab03c8da675594a4e9054bb0c1c58647519a38791ea7fa5485a328706f7aa12f74e87bbfd52bb1054ba4e212bb43892c25eeb5049c251d5491d30d4ac747cac2722d67aff8d82bd2b1d0892360b090b792a024e52915eb74a8c725c4aabe86f55589d16a4e92243c241e52a4853af50fd4853a0b78e9952a13a711ecb748abd7605b9525a9ce3a7fd2c315522a58e5acac3d51d92a0285a8c5a94a2027912a9728dea25cb548aac559467ea16549635b9011c45b9529108d5493a878490511aa3132957a854c141547919d5221c974ecf5febb478a523a3fd1d63aa448491939fa1534b6392eaf1058da3a8495eb51ea5e8a1578af488f549491c2e3a0fd7ab044e5eabd09585abe02a314a1c4fd7a8a5212915a812d2af521242e3a2565a912160ce958ea958e24c992569512742cfa7ea455eab15225ce22aca32a61211a48dfa9528dea4f5fe1fa990e2912423895225dfa9557aecd71f))))
(br 133
(br 97
(k 9 15 0xa527642af097a7b574855e5198f3918e53d36bb09d5994e1374eafc9ba0c5b53a19ca39ea9d4213ab32fc0cf314e88151a9d7b0f041c3c4193647d5cc73c97e55ca70f23ecdd471d14229d7a17f3f43d3749d1645c45d0620d0ebd5d8a52a4a755c5991226cb44dd1617c2fcdd36478b19ad4ea163887a2c35a9c43ac69089bd661e2429d10e24282926c6a110e33a46ae8357cac9085293b21579490d6a714357a0c8d8bd4cd1b45882ca52d15641c855e4b58f554893717e90d244b5565fccc458828d63c9174d50845912ab96b1c968559074990abe560eea90eeaf11e3baac4e95e835dc1c638a31fa1acfa910ee21d4e59a655e043a0d2252c874cabc3e91a0fa84cd5021032711f3745a8d7b011ee25a9916c9cbf55e518f741d761034d0af419772d15e9587ea12a38089d234519ee995dcd62e17f333dc4c8b63fabc80a8c95851c054ac70f74c8f71ef074eaee5228c23cde3ab1c1466f9489bd64f29d252a5176639468913526f593c97e26b1751a663a2729ed5c8714a4253957cdc3390e63acc4490e51a9c475314eafe1ef5)
(br 89
(k 9 13 0x53d2d4a5577aa8c94a0e14fa5a8d218cabc18e51c263e27b271471f7a89e96a90946af3d507390875a92127a5ead64e1bc8327a82ad4919072157846a5b210f59fc14849ea6763cac9088b1fd522f4a12956a4dc35d5c3394e29d37aba4f1f22e5385f29c83ab8a793bd54626ea90a32d66ea11373da7451a9447ca71163ccdd4699578a52849914a509325f1164c912a70af51a0b3763c745295255d374e8a32a4d2116ff508a728c9d5e8851fea12f65613a5190f090e6339468ea963e1023da74aca3a17c6751a648720a55e7b2b1462657a484a34e89bbfe7a2649d28e3b19578a1cd4b48af26455cf29daccf450d473115e6387f31d0e14e2fd6d1f51ce5eb0f0875394a10e9923aa53d58e22f4d46d2723e5ec745350a8f89ba34810614690f49d03355ec242134b9a9572734b8f8918798fcd61e2651d2f53d93bd546102a303ea0546b51468ea948ea560ae339f4f29957c04a4a3a11aa927410f1f53d46bd8488709097f3b4c95269087a650ebd7f843aa441cf24650143a648ca429d5785f91751a740db3f43d2d34a65eabb)
(br 81
(k 9 14 0x9ba0c9ca1ea525a22ebb4dcc49b94e17a96c5d0f21f3741c2445d365e943578a723c9bab88326cbd08326e6f2d9885f9f457a0cd71d16e4785bcdc8ec5d3623a9123aa55f92729b094284d4d6bf1331d08ba6c8fa78915f95747440abb359bc257a0bd9b98e10637d3d378ba6c3166ea1a9d5f0118257887296abadea62dcf745840af4b72be2e0f741a031720226a40c5d7b37478948de11cf741c5c5e9ee918b74ce2e22ebd15e9692984add2231d2329717809392f4b70f6c78ecdd3645c8e8b7315232716745e630f11620c9ad2e2f4f0a11faaecc4c58788f31602274af4252222d092dcc12ae87b14af41cdd4e26680a3b3743c2ee52f70de3583590952503672793d4d51d13d34c040bb3535a4517272529aa0a294991fc529327d0fe43d2d25af74190a6914d7b9be6253c9147494a6b0107980c9cf73584ea450f40503175fbd40d7274aa6e1eb0f17e914754e26a2629b1ae7214f4b55eaa910f54257a7ec0455d36bb06bab8b74145296e6ba5c762e26af5262848404fb397ad7423c5f1ad225dcb44b4894e5eafd0953d89b4c8955b88f0fa489126b52c758f1f)
(k 9 16 0x8eb04bf09127e8bc04e71b10e304bf2f4fd0c12f6471b17e5ecce6e3148ea62bd0c59fbd54e4749f9fb015ba2c2f4c11231bd8aa995bdc45e3e4651f8e83ccfc4ac5e0212f7ebd452c953dd2f58dea910912556f1d13755c4aadcee2dc3ccdd170112f55def2b9190512f3bd2c90a9c1d4819787ad2d63a1c5c2069e0d220475978f6c53b94f571431ee56f7232244fd2a7579b91d23b210ba91a1add06af080bd51d9b88e9eb379988ebd44aa3a48c7c2be8652e3f013982563f3915257cac84c049692bab90516e958fc7646c723e23e7348e4e23f1b12255c828b70e7234ac7e3ac74d88fc14bf84887a028d14253a2c9120c1232d25619e3f1d63a543f90620d3a48afd4a43c93a1ebf053a568b14e73938bf87b0429d07999051358fa0e9539b1dea3d50113255d2b1f41c2563e264952452b83c8c5b8b78b9179594b83a0d5eab1494e855bd4af4a8952bc4a9324e8918e69555bd60e47c8fa03090953de46ff0f72553a41499a5556f5478ab1337aa757e1bcbf4cc16e470f77a9be8610137c5cb731e3e7313116e255eef5a1884a627abde5611a3c92217d2ab712ac78fc8d362dc5bc6531090cc5364655e12ab726a94a0b170914d9324ebddeb4320245cf77aafc7b8d22749b5e95745cf77a90f10f5745c2547b3ebdd5f2b090a629d5e898a5296aac96a523f6629d7a84ee863ea44486869d57c1d06bb))))
(br 123
(k 8 13 0x29f171825e98b01127143174893e80afc10646c5ec851780abc5356d11a4a57b054dbd6865f84b55211a7320d3a06b9aa7c11e734687320e6a9d7a82549da1952771324a9226b1354ea0d5f238385ea7c3ea744ebfc17e464250743c83d0d3af5071a18950fa43e869d41abc4995ea90814b8de3d4c63d4a1abd064241f68a59d2f8493b4be631506f98c6d2615e7ad0d2f0d25e909405ea8f91a6e56bb0a1a2d4a294a909f8da84bb12384a2ef517a17b37316362f687014d90f1094ec942754280c6d7e2a4af1527b17e4184b58aaf0ee244d6bd25a87aa6468b13e3d441cd53a0ee9f468969dd52bb0a9284549dcbf4592d1dcbf14d3e1f4c514c94a4a96a6a7757c6e0ec3)
(br 127
(k 9 13 0x202af16f0f202358c72bd064d8b741d1721101459014dc145390e27a7a9664e2a443a2e1e43c41c148e907215794d474629530563cac95a0a24a45a757e2dca79e85fad602264a92027911d5495e13d3234c850508b4eafcb31b1064ad5220d5e464405671b0b387cac4ad5e6b9e86b22c63a6c40517071365388b83ccc8094ea78914060f1b0a2aa5191429ea0269a48c57acae422124498e48982a7292a1142237071499ecad22af09b8e8a787a0e09719eb69ed2656a9828a18ce83a2c4993645c6c8ea3629449c33c6e92a108f318ce8daf656975fb0c3890e9082ae4aade468dc657a2648d23c8bc6d6624c265eb335f8578b3166bf49cd53b12a2429d7a847cd57a2cc4a9354ea0d5f231152fd214e88f54cce0e09b5b86b2fd2f532cc2dd3612a8f16e9ba58b79e93d82c8c478525fa9d5f89720a9092ab731d37338f848abcb52545f92a9d12e4e4f94a9172ccbf41d3a6308323d3a21d668d06390f0159841a555e23c95484bf4ec6417a8fc6d2e52e2e63a6c9e843a3c46d21afa97074986b0f643acd5e12a8d4d5054753d8faa656bb)
(k 9 15 0x17e9324e24676a5095a4d7f0909d9aa5a35a428292b2452aaf0c725b215284eb161220ac17a86b13a831072112b4586b20d230506b20d222752d95a555f2301e4e6ab1ea8b8798e40483101a59ac878bd80a2d5e2747aa4e8b0c57a94ac71254d4c52123147d22abda29e69628b2390927314a982abe5613abf0214ce9d5fa948089d404fe87a4227e0aaf8dacc26a914e87d2a43ea765e07349a757e1269d2a4464bd41ccd0e2747d23e9aa54549324eacc09d84d2c10e4aaf49d419670f9a8b354cac2cd521f5321dc3ea0d22242834e92d26afd0e290a3f454ac8d5e234a5cd45f9212fc4b652954155620cb6afa2fc8f9a9cc908715fca53b3325a274af9a83f506990f259898cd5069d90a0a27c9d13a710e68d132acbf4b7021e63ac9e4999a96e7eabd2b237aaec0c53f523215792d0bd62c8490bf426abd80c9c488af80b1ca8c3d1643d055592d06b48abc4ea6abd11a54c141ea9aa7507215d8a931c2f61e4151e2844ea42a54197e8b05fa2c41b1d4222cc77aaac274ab3e91e2322f65e3d6429d41aee66284f509d9aaf48297e4164e083509554d53abd87a2c3160a316424dc28a6b1bd8b23b184be6a9d0799aaf61e93abc4b6465365e2528d10a4692d49aa60ac707925e834e894a6abd2429d388bd2ac485ea9d46952bb95898a5b230a1a4ca5352a22be9a96a92203434dd2910b4914259cb6b3050e62f52945afe36c3))))))
(br 122
(br 129
(br 89
(k 9 19 0x10b9cc7d231025890ea398e146c52c47ea76924ac643398e4ac748e8b77f90121cb787890a3b433148eade8e4e42ecfd83c8c1fcfd4a8fda4c8443a4ea3c641fe8e93c769e8b12d23a28e5b4b414b4a55014493513b3b13a11da7a3f4b5189d5fa424ec47b1cbb27562832469aa1e4d5518e85d91cb7a3a549fa6a28a8b9d8cd28cbb0e6bda1c063226b513149d12152a6b0118a4e89d4f8908bf9aa949580a048092a27cbb405468299a8913a4f87d33602246969a47d5dac69228e95143908732be96830cd9f8cd0f2a3ab8a15ec04bb94c5c4d62e9384e91abb9190b95842c4baba743f98aa50a3528aba8d3a8111f51a0a66a2448e0e4b4a3c8e9e2de3e31e56b141855e9aa52f447d465e99ab180c244668e48e9e142cd27419d42c795819d074ecac9fa4894a0f4713d66c8c85883a84839e55e1e4a563cae02c30c7123a5a76a35284661f4b4ec8ccad3a31c96a8ccd04d5272db36ae8785b51a7512254a514a3ea8c528fabb0bb5187d4fb3494a924850f8ca75621195793b3f2943f98e47d464ad9a187574eca5432521e41d177e90f21ebf22f219292108d21e1e474bd2364221c3d9e5fb0117a8591a42dfa95578bd27449d1780a348b91780bf48795729f174195726aa1a771749e030b518a7a871712b471015897e5509da0e2e1b45543c2c28cfa45dfe2555e24aff43a340ab1f439238393b254838bbf57699)
(br 95
(k 9 15 0x84adc8e9426b13ac3129628831068e89ac26026b8b8835ba8c2650980a3a496868389920309125308918487f4c884c05023b18a8323b43132102a5202993f9174258a6b51cec48a92117266871d4a91f2dd173dc8b879244998ed3d063045564e49e9e9912f49d02264815ec260210150a5c9d202a361c2c4a87d509173dd3229e0e695a1c74475291064fcd6ae7d30c27e4a27d06994e90f22e952024fa844fa659a23c84a1423c99a6a83369bc928839a89ac663a7d1193f63a859019aa65820b26f42438a64a48733de527d038a65099aa7ca492545e529548aac4752a123294bc4a964a1808b143c4a94301252910849632f80a1f650c5589cc76146910a3938a12c65f013589ac5c9488f9a92547448ca56f3f2167e897525099a8871cd6f2f10980a4a42e9327b991724e8ba7c3f6428b91749e12910fd9089ac9e161bc51a0417c9151cd62f010973deb23f4a38c87ea4e859bc258be48cd4ff4cc769e2f484a4427ea24d603171731ad23298389d2643f4ee4b96f1d125b288ca74e70f0f74c9653de921cc438595b974f794a46868b13e27d8222f494243feae8b92f19242948879a9433791d4a41caaf353fcfa794e835c65092327d23e3591d4a4fa795283fe421fa85a6a9d8bd247b9464d53a24b1f3dd4b2911741e6b0948891125a1a9492a7c4782ea44b28b1354664a419f43f892ca5193083f90e593fd161a529464fa95589214a42326b9dc0453d1f9a8f7a1c949fa0e3fd17a790b50dee8b1011c66a9f27e9d91f9a8f7a18f74994a7fa5532bb)
(k 9 14 0xc19293b8b91785a8cab08e85d80c5cf7519228b17a2c487922af1228f4588b18f4f49460a3d563349721612b478ca1ec10ce459194baf4af11a8cb1d0619a6755c8cc8497b1c4650b63a3d872b06b2657a5b84696e1829916e409295ec5e168320245c991068ea72795e84cc2d8245cc7579ad4631ca316e912bc94c7494b344e82de42835784eadd2a6f0ee4a89ca523366a671352fa8d8e7d18228c7757a65571f22e4a88b0d69513283908cd1873d0c3accd60219b351820feab22d9a999285eb1c20d5e8b19a4955e19b014ad8eab13a4d59a31ce24d602c394c1c459018c87bc0428e024a5228b202ab8b855c245890f53d564850f2455e8b14a4bd5ec315661929424e222c589570930e028f097a8e7ba2d4a11633d1c4e916f731d563dc48a4263d3c5892263c255e8395897a0b09202a322e406121b49728d1eab09c8a38cd3cfa2530b0c72bca394aae2e15e4e546591055585ba95466d162bd84a0e3e4a41169194895cd6127126a0f2489633584863aacc30d68b94c060ec5)))
(br 133
(br 89
(k 9 15 0x20c952fc8e9067f0b12fe3afd09c99dfa3fc9c9ca564a5234ae02254a74ac84917425170193b3493866a9c5092a4c99eae0a125507579589522e9386f9fa849913d2bacd508871e5322352b57809010418b329a7a2ea11279c9178e93f49d17809e4fe0a71be3e29e4693ce419e728e895809e448e02997eabc55e3e14f3995f3523f2d14e174b75eca44266a94a5b578b91f49e7255c9ac9c9389ac6435ca697178e82243c974b39ce6b170aecd63e10611e79a5cd62f5706f2fe6a2053156e2e336132780a8ca5a3e127458ceab95828d4ea114eb10b122479ae8ab23ea1d2e2e958e83ca548491230c61d2cf2a508f3c94b49d1614e6f9fa12b112b45d3f574fa1874b8e92923f390df3f66a8602c7272132af22e5631c2558f4348c2949563cac254a19c8cd27512a709897ca74e87921c7ea3a9557a66ba135b3d2c33cfd431172b619351333112a5288b9594d989430e6578736696751d5e6b198b92756c14757b3c64a28a3336731f0a52669b3115e4e89d66cae130f055d1741a935d529174a94925452e9220eba45d2aa544863cfd0f106a492b4f0a54398f0909b21e739a89d26aa4a6cde2554952c5d621e4950da1bca58f9577f8abcae1e8728a95c1c3c97e1bca5418bf0aea54ac5d32bb)
(br 99
(k 8 12 0x16e55b34f78ba6c538a52ac9b956534dccc47483ccc5d8b72960317203094d89122e939358fa0eab539cc8ea72072409f6022ba8bd0c2b31daea2e2450162cdd1e12e7d1014bc5c2af014ba96406131f11247666404912262e24466c0613374d9314d52f49c5748198c3c988812450fa290f9a881122449035d9cc7c31437902af8783e90a4a9bc1955e8180860ce4893a894abd0948cdd4ea313780842aad820fd97a970125611e8644aed4a13751af44090ac119a895390f1d48b91747c042f6021163caf51f372ba9fa3a1ac40982a315e9fb366ea741c0d6812355d2529caf65e4e60a22caf10745aac46912a766cad42c3)
(br 94
(k 9 15 0x1cc26ea19762e538915ba0c5b94f2327258e2e48d4e204b1246129712926a949ce2e1d52320d4e2568fa0480ac44fe469184853a0f234cabc398991570a647d26570991bdc8e84197e95c5c41a933709194c1d164752b7b9674dd2e1026294d2f41c95a5d4f3306991a5659c9494991c1e662529126ab18b8f747e1241cf71eeff48d32bb23e42536123095f821c40abd073723b67538994251f23e9ba6cbf1399196e5550f40a9ea616ec50f79ba3c7b90915524693333de6e9b21e107394051d2728eccd272730f9b92752c80c8c3495e83a7a9c5396e29d491024cc044d69e84d6e4e475eebf458aac64122831f4d3311765b6021f47924441a86ab2911e176809f5361226b468831ee9b29c7bafc5389d21e795f9ee4b4ccd44891921e5dcc4d224652b717e12f4d69699c66aa2128cafca78785ad7e0db4b47c2423e1211f3517e47d3436d56965f6a31980a062ea310611987a0d3a5181f66a99202815f8b3a6e2649ba062ea34d895a460facd19aaf28c9893d3ec3e6a991334b95e2969ba1f1751a054e14e4dd0629c95a6e8399a5c8ebdc1353ca5c25cf28b9b89722d7e2749753c3c21f37458818ba8d42c3)
(k 9 15 0x266973dc489164cd2eb1122af08b2655eab10691a6620d234caec2fd465791a4a450cb496d74aea5b495885d97e26d627ba0c730c54797e3dd36a3378a713653a745386d3f4a34da24106891d5361d54eb126252d3f3dcb2538a35f8b1478a362a456e1467bcc44d94f1d1ee53848ca58a6d1223c89ba0c80a6d464b42d92e37d35634952880946c12bc7baec28d824bccd3dd0f28d86a129c2ad066190f978ab7b88f1ee9b29d46c5094a8494a45562ed4f286f74cafc7b94929e66244a739899294399127b9bc48942629365d4183e94a48a3c9b29d46b19a84054ac11167b8534bac4589ee1bc9939abc579eeb70f75f848afcaf9a94a5baac1625d262a52dd060a7434b8b1133350a641a957ebb04d94e996087b91c9747d7603c91d4f252f79aa644ca52a55f84da3e8909b44c64539421bd23295ba8d2a4ac7b94c2be02731622fe7e2136317f334b88ca125d578424f252cadee8307d8c96e5784723236adc5b90958a448496e57c05362dcaf4050f21291538a4841a7612911318485d8cc3c528ba66c057ea30973dc7b92f8cabd8a087cbd5e51c654225c87a02a52744be02a35f8fd2fc4d6969ba1ea353b0d0317))))
(br 123
(k 7 11 0x48441d5e23c954d88391f0920e47a2d8b2b1325e83688f48a2c519f45ea662e424bd4860e48c83a644792382a0f2505ec1e47090a6a8a252bdaba3e4618d5152c8348e87179597ebb242638bd2872111620e67358385ec1d8a27c2857b1d0bb8b8bb4f91d28650c049f2ed7b234d850a2cad942629369f14356d424daf57ec3)
(k 9 14 0x18b0f2544861e8b242628c54f89129692cad2aaf10912519c909cd569d1fa8b879010798784cd2e028b2029b578a742492a745461e8b0cd849215082f68b093c84ac8d32af21208d66ca5423156211b093c89b33512c795acc5fa422acbf17f174853e958c513e41a857a16690aac2fd239aa428b1425998a0f2832ccc545cae1e13ec52ac43d8a8b242284b3ab845a849aace1e0f32143d8b2b57820d295e956a10891e53e9b11250848652a1468c1182851068b2426094a794dcad8ec30c318eaba0c18e2f4b9584598f1145c4c6422632b263174a85d5e98e8399858d346d19a58cd45b667491624c5434cc845362e2c692334b1163579a8a2a66429f12535a6229294c5cfa4ac1b6c2b494594a63174ca54999333e9862673515f294c457c85322c612bd9189a93e4d5172109e39898a6c529cd2a0f24ca6d3f175f8af11243d328d09992a969b08b4a8ab894a568a90c5d093c84a9fcfd2129b58945484579fa4da55332359aec26c5ba4e8b8e88b1173ca8c9f9173c89b20e8b40932af8083b8a3538b15ba2e1e1dc870b18ca9d2711729d3a1dca745c3c1652143e728c8a724319509173c893a33214cabc40542588f2202a111a952c88d31506c7958808fa4ca3f1717a638952f4c71332183ccc117334b9338b9338398f2b1074ea2e45c994aafc83a7e2343ca94b1638c745e1e4648914647ac45189547a643c945485330791acd762841769b2fd1717041d06a145976177211331d4daf441d36c709b80890a851610745a84a712e405465da6d7a116af43d672312150966484828c590ccd2e19aa5a84c523262c855e41cbd5d84baf4c517aa72ce1e20a66a9c6092152a6c26e7206745b3632a163cad86ff))))
(br 98
(br 131
(k 9 14 0x63ccc31c4594f214ae462a4c739a4445d8f0115263887aa480a56c7528c717e7ba761226a909f32545d0942c9090987884cd60249438c26572357aac22e5617f0987884c3d524244da170113622c6752a132b63880c6427d1af90952ca1ea921e11b09809e55eb30bf2a5162772524a4ed8e49552b321e30602ab24a809251ef352c6768b52880aac4f81bcd67125a888fd90a552280a2c252914051655c5c4ac95922a121e3ba35161ed2b558a959c955e05fa7c91b6cd45988d358c12a49d2be562c46b2fd23250b39a8b34697b0184c0c22d521428b53845be449552f74d845aa44cd172b1274ad262cc8b9d895a2e5ac709dc956640519495170352853966c77f87b1f29b12d3793591a2c53e6a43df2a7095cb49d5494b515f3255782466aaf043cd55e8d1ee92a067c88795e873dc7907381afe6a9d0b163845d2c45936f7549379a8bf1ae072d0b34de8a26e919aaf612f31f215627d7e678d86f1e648a84ab0899993e48afd1627cf913ebd7b8f92f453cac7caac5e96628438af57e8b8784869a4256d9a8ab21eb39e9c47b92b5fc960604d5e9bc5f216558bd3f4b345c9c9684885f90cb516484ab33c6c4f5051ce36558bd2cd170f09b2ae6a28e87cf542888914865a43c9f26c7987148a1e8b5ebdc4ad164d5ee3f49143e7a43c919ac9aa5af7b6843cbb3d156f792c0d5213f35414204a92f65e4ae7a2f4f97bd149193748e5611aab4f8792f603212464fa02fd0ba3c97b43a36235560caa90de792423c97d170f12b378bd1214d6021e4e28b9192b42c424f234c6e6e5392122f0b0fb2b26e1e646bd2470335a455ec3)
(br 128
(k 9 16 0x11f0917e1f45ea2c1a663174dc6c2be422fe2e27291a6d7ac308ba129b29cbf5e8849367946c4da361e656af0b11e656c7598af2cc5191b42522bd61bfc20d5e28d7a1a45ecdc59a56879459babc4ad4a93824a44fd4ad5e24ea3106af5ed3d162bca312157a2c0fd8fcc4ff4d8ff2ba7eabd46c71462355eb315e7faf54e11b4b8bd5198e9b0972768b419662551f51a9412a40d167228b192769b136574fd4a97b4f518a2a0566af8b93b2bc57a8c4d91f51b1c0fac7588a346acc42845d374d97ea348af6122843592b45966af0a3508af28d22bd61c2c041a44fb5d5791f4641368d60c2452a1230d091227d57cad3e2c42575d3f52a18684a34fd3cabd663fc26cbf48b0c26cbf9ac2405b58cae9230e6a244a32c6728c8b184abd7a42c46656af29e29d7b272469592b8cbfc9582be56b1ae8915ec258ef32563f57e0b39dc647eafc5197e95a4f2511947885a3d4623d2b5587d3f5063f57f4f5283eaac830d6244c74187ba9e774587ba0e4b2b093cad2a3cacd5e216a32f4559627720c5594a1167920c5e9ad5e1167717a8f0fa5ea0d632b162b317abf848535213c9dc25f45484f2af0f2b3095a94a14b894a6aa3252fd26abd48afd8703)
(br 143
(k 8 14 0x2f4f91524aa444b58e41acc25d5626d5e518a3106af59846d2e1f283578752458e9b18e254a957acc939662bd8ea35389b31c52a8c4d9663f45552b9494b58e722f4a38cd1506af8b847aa4c7256418bd48844952752458e9b15229c9b1228345d7a26c46922a763a8c5788955c3788941ce5464ad8e15251d161eb384c2c8ca4a0eeab8b87ca0ab34cd259389124a932cc308fa2327d3da1695a0dfe4aca30a33eaac2a65620b251c556770514e292a4d22bf18e27489146112a358ce4ce4facc31c85a8cda42d7a2aca52bc859fe42cca44a8c4ae9242e32b122e7fa1697afe5a2c4bf928a3216559cc7d18eaf2aa9182a0e13032061ec9b57893acc85c0d4620c7fafc9b14a7f936a3998b3136a90a4c6d667c91b81a8c5991b3b936af9282fce71b43c46dfea31053f5355e9051faa9598ff4165628cfd7cabd4ef3)
(k 9 15 0x212bf29c8303ecd53d53c3d2b12515251a9e1e2bc2c906c795acc2fcb38d8b32fe1e21e90a5c90abe56c31fe8498622f3130e6645ca74245eccc28642286665eb0d2e22ea53fd095193f2cc90a2f4327e90d3d5e4842052e51af4c7090a5ca341a9410620e6f17a28bd29c90a0c5ea8ca29453cace9eaf041a9429d5e818b890a8aaf598a2abc9d12e51a842be8a795eb0c9b94e28d66638b30f2b15ec267229509242c325a8493761ccc4185ec26664b4bd222968675eccd86971065998622e84a0c90acc9788329e42c3ababc42536424a759b1e5622f3b1662cca7a2abc51bfc2bd6626ea308351d157b091165985ea741e66eaf418a315e19d3a810a343aa54ec387c2c58a4e20dfe25452a2c579ff2508b58c2490b0c7f895529868f09d25d4a7f92131d5e839590953d2b27c163175183cd3d5e7f851d3a5e9e463ac6128315e7f831d06ff0f295abe9e951fe9c8a34fa1e18eb14a657255991727d0f24f2b11741c241f5092249d2123ea5d06ff019e4a9d95b0d7f0321299861cc4ff4261e22e5617e5eb0df212ab304196dfebf81887c252b3e45fc0d82084bfe068f0ff9289d84acc2673745a6c4d92d3f50f43b0c7e9092c57aa7548ff26f0911b7f8a3cb41f4f2bd84acc61a1e2cdfe24c9b952bd84cd42749baf586f929e7f9478497f035184268e8b10ec3109aba0caba6c548a796784d2484a9e833c8ff24e7ed3d2ab30ff43e6a49df251656a75792b2cc7ea9c598549464aace9e43cfd42d4eaf24a4ad4eff14e106b1162b327622d4b379687911eb15ec258ef3))))
(br 128
(br 89
(br 129
(k 9 17 0x125838b12fe2e079b3c64bf51844a3483bf56a07daca92abbf64e16a8f8bf93c94255122c4a32563211b5acfc46d6a5dd5d7f178ea943ca324ed2583a5645d7a21c8ca8d6a1ad0b4748d1ec154fa468b53dc643dc1c4a46b20e959282aa7a875acad4247c938b58eaf4858d63d9dc1ad6a7ea4ea2c1c91a1e16b3d4964e1f4ae90e4aa368a31cb58ecad32af12351e0e11a8711a7995823b2b3ca64a3a4e8388e9e656a163849e7a49e565153d839ac8390b4a6568729622d1b9392795afd6ac31465f84497ea3ab91d958519f421d1d51a256a1dd2b41c8590bb3a0e95a1c46a32a32fd322aea5089639b4638aa41cfe7d588a32c4a6a6abf5ec244a67e4f64e51d3f28a5667b2711e112a323cae3b90b07d58c64fd3388b5bcec9f9fa9e89ea33472125acfe5225291cfc8ccee4b6d0ce93a7a9f91727eb517e28e33099dd5c9e833a8632bdb391d2528c8a3ca51d44ad44491d8cc9423c4591ebd8c8734ed2722cbb12d1317a191d0b58c8a15f963236b542513292524a513258f9272772545ca6957928c39ec8c2254a4a8bd0fe7b50ca60e49484c74a293f92925918a10da892563b192b2a6a4655d47213278e9c484a462245790745a86528d0a155d5d5a98684c2e56cd)
(br 121
(k 8 13 0xa517e8711d49cff509fc5298630ca59382964ea12e8992850e8b05acae4e7e85322507293093f87ecdc21ece3fc9597a9b9bcfc4492a4997a2928924b2b24b0750c9d16cd1fe05ecd613570cd426931b9b90b26c7f99a4dc6e3e109a4c6452a12426928993a8c294ee4393b7f82d6ae6699c3357e878f92519ab52470983aec7f99a264b510e5296a66a4eae29a7ea9484b36920a5cad867fa4e7d03cb0e571d08b83a564fd2b85b3542c70464fab5438a49fa5e89ac7d673ec649b5193d16b491362d6573924b0966885a56a74a8669494d4fa0fb2b61a94f230c3492a51a3434a32574f231d2a26d467d1464ac7430c7fc94ee4d8a1c860e2ae93b0c9ca52b549656cd5088e9dd07135b5abb3d11a26c8442d1b4acde4ac2d66a90c1e96870fa4da8c2f51d2388b9188dc65074ac9b37a5532af)
(br 133
(k 9 15 0xc308b43a9c44a942f64e5f88b2144d1febd43a6446d86294873f8a50ce19e1e41e4ec345a845292a16b3f50830e1e908875aa84958d890c7c5292b572f447d4e464895292b0f3988ba133b22ea114284af4fe112a52548ba4e9f8fe0b3274fd6aa113f1fcb550af516cd0cd29a8ea962e204a523693d26121125fc5c295098b9fe93d243c93d8d89b84d5d0a2646699cab89513532791317e99b1b09b3e91a87aae55e3b098f88fa2eaba6c3ca36ff04d9bc818bb354222e9b11949d168dbfc5096a4a6ba2062ecd26e5fa3a26cbf9ac257aa321223aa58b855cdf1719a2252b55d4a671fe5aa12878f90914955c334bf408f217e8144cee2e4ae12a53b88126c9521220e877fa657abb16a30c91c254a3fc8e99a19b173c96b57429092ba7e9238ea644c8994daac2254a4cad63e1369388b29679619fe7d0954feaf1d2529c93741cff49d161e49c99ea24649b4ae7ecd50b1c26d9a8486b21c1f632a35a8a33354a334a74a83e92aa53c89b4650729a30e6a4aebb5912ba2a4f052ba5752a4654641e0a8d25616b9fa5345538409f56a10e5519c7961cf43d94b1d1361dd4314f1f27aa1c1e4226d199f83bce62e49d3f2baa6c3c0fef75795b354224eb50bf212ba173574c3ab9dc3ec1e6a4acc35767a20e3b93642790236bb458fa3695a424847d2f6324ad2183a1c5e91a4d4fa28a39c5d36a3256296767fab21fe11e575d3f68a2bb238ea5532af)
(k 9 15 0x1099499a43d1603cd5d0f9da94296528bb34a2a529ac257624ea520ac32129b0a194a0acd6384722e9f066d1652b557cac7ea429e921579492427ea2c1bd42af0957e99d9a4f5215257630ca4822d435990b360a276a527684986b52bc2356a909facd8bc6c2f5868481634d494fd9da94525625ec257630ca6c258e4950912a69082d248dca62e84a149389b638fe45a843f9175d869143194588b2ee12bd668bd2d4a126493c147e89e8c39a9f5424d5214c9e4952529091b425054f6924950995b355f2304cabc668952645b578abc646b1fc84add473b2922e8b1266c2286a1264b13b828cfe5b9651227b274fe3226a9ec9e0e8b1575793f63a6c8f93655e3263a0ebb918234da908875a92524236cdc3d91e5b142bf19a5ead64e10f3b87a2c49d9a24e4719a5b27e83a291949e42414cd5a94316a669ee1eaf19a145669c49b8f8b109538b3692c710f8b8af8384dc7d8ebb95899414508bf4cad44da325fa8c9e93d4ae7224c8d84858cf54d8cb3430d424c834a351d9091717b5d47cbf518bf2868ca8d6a1494655e14e83c64b545a848c919579169511a27abf5b94d8ca8d9a5922e4ed3d83aee36ff))))
(br 95
(k 9 17 0x2324da0c7ba0e9309b3f49889524676ab8b97a19a7fc84bd4984dbfc05945addff2115519b31429315e8ff3345ea6d431751c6c3f662465420814da862e1428b9584b9324889a99c8b50c3c22cff989174ad494a44ba6c4adff1950c6d7ac308baed2a3fc4d99b3b4597a27629d428b27650848ced1f4a89133503171162371713250a2c4cc25366690922d22bd51804d5ac8516a108ba8d021021ad16a314b43c978e35106b3289a8b9aad53221c9128c8da5c1a5fe4085aa666a8b50af5870b27a8e9fa668f725e5619af72ec95c64fd0a5c642ed36998e9861ee519b49dc7613354f8a31fe66ad41a52e3dd1b40850c6d22c31fe4d8f746d86990a34c9151473540923095ebcc05945ad445894ad67abd146558b523c5a9ad16fd04fd2742e9e9912745ad6b2236b53f52655445d666a2d48b5bc752223317264478d6fd0da0d6bb8b86d255322ec9f1326d5ac754a21645e6a28cc12c4858d6a5a69b422d622256a42cb74d522194aacd45191f388a3329b54b1d26a5a94628d22bd84895a948591d959e612fa7c2d2b9aa843f4ca3f46d35897a4e6b5287f26a812457a1030b18c9ea6abd50a8c938fd97897a2c50c6c97a4f0b9e90b20e41d1e49d2f41d428b9a88f24e83a2e56b56188b1223c912fd12a44c649e92a27a8596e5910b3788b5ba5522ab089116912062e20521091204d70b939274bc2065e9dd9d1f5ba8c475299fa92a28ab22e84a333b4ad1e2172b0f75aa2e27c6d206133b35a949292545c2d6b31d11661ca64e2ac40a8c90a7a959674ae528b8584acf2c328c8ba0e8b8ca859b03)
(k 9 14 0x93ac495142cd1624a838a859ac71624a8589432145d9a47c50863a1c5c8fa8650d6e48c16eab534d850a7298d3caed0cc6bd51c6c2f59a1178d88d26656bd5790514a156a191b358e256c7035abcc7958a1a8e36bd7fb0c6190911a7eabd462d4c10fab1146a11622aa50d3d4351abd16136971827322c45866c84e6af0cd8b98245d5ea34a90912aa5142cd1828291d4a99a9b0cd5091926d5e23a475368cabe860fa7e99b6123a66c641f5829b8fa8c2455e2af1d12244b3542c36389fa2c2556240a5ca18ab96d0605b9fd5d2127efd91abc4d48150ce625646c71328488ea4ea1a2e7a1024699a84c5c424ca8ba784598eff13535c7447c263211b9ba2c4d6af1713240b1d36a309728d4221c1b4faa34c8aa9fa63a8d02c35ec2c6085aa2c9728a8e922af958fd28cc30a145ad47eabe421cc2544ac9ce6c112b7fa121630993a2c95861cdc4d9872b8da5c23b213f52a13622d2b2112131cad62af04266f4b29f1b3191914b8ca13374591b26b232c71f117374da8d7a0fd212bd93a2c5248cc854f9792117b4f939191831d9b857af60f4b0535627d474bd8c84a9f457af4e32b0c34265e93860b0d099bc2d8ef3)))
(br 95
(br 140
(br 129
(k 9 17 0x28c9f19a2669d61964529ac2ed3a1b4b52569d8489d6189f13a7eaed4a18659cac4e94abb66d24274b522e5ac754a22e85cb54d4d495aae39c761218c529079a954b766884a9452a1245a744e8b32aa644d6120aa7725cb745ad5fe830ff29576475821b43fcdb1d5a8ab2ecc31868f0732ee3a7fd0c7f94a61acd3a4a441976ff16e1febb4c93e6d0832ee8659cd59b250673ce66a795719e5622ca5256cd1e6134b50cecd12133a7656c3a48a50b34e94645bfc46d6a3cd2b4753ac321e4acce4fb364aa121247dfe30cff798499569391c3696a4e98e5614b3b4ccb3aaf2b186939fe95d24be45d3b49c10f575d887a2dff4313a5dacc9490f21f5121c6693a67b388ed4430d3a5d98eae13b1d13b5193cae4a45d1d23a9a92f093fc5a9026307fa053a27d3255419f45a822e3a799cd3a4ec9f43c9dbcc2746d9daec4e8bb36c754a12e45ad479a3a3cd0f475669d61849c3c24e76bb6684ed061171d3cce69d09f2d5662745a9cc2d6ae4ba2e3049d83ced0616641ced76a51122650628516cd1164bb0c9e10f27d162cd3ac31424eb357a25c9da7425d16b52171d09ad0d170f09d96d3a4bbcc25d6a16a8bc7e6a08759a949d9daedfe13a2429d2ecb55299a6188b14a6743d9c4754a2d49d8489d61852a1c6766d5c849fe24cbb528459f51d294b50c645a7586970a8a764b27959c425d2d3f42ed2f1d528a323653d2e8b24a25e9e18e2ebb7f90b15628e1653d171d20e8b9febb092d5d7695c6d9a95)
(k 9 13 0x8496a27d9ab30b513ea10b53889f50af5162f45e824e630f4e96af98db0c3e4935989348441840a745593ecd0cd4c52aa5398529c42632d40a75371799aec8790f1251661eb38d85ac9c5ec3c22d7a2d65687c6d8625451926f90b553d0e24e0eb312659cad76ff1862f59a132c35a85a97ac322e5eccd2e2dc84c5c8bccd4619ab317a284bd222b545b0c0cebd619093345eb0d1733958b516ac317a8b987331434a97a61888a5461af666971355e85e9acc312a5ecce2ea38e84ab345e8f92f6a61f51619a52cee2ea30bd848ff334a5142875aacc4e96625cb31652d4e28b508a3146a70979b94ea113a459c57ac38783fccd4c8cd5abe4668835288f8a396a053717052a25062229d294e22129d11245cfaa5a4acc3fe5a25e9e998cd2962e955dc2c4f966484f9398f96089f2cd6a0b69f212b30835eb0c7f8a161c84f913e1cd7a30cff909f2b51f2c18793314a1f612285869f2ce9583ec6dfe4cd094d90f1fe87a8586bd186f94b8136ff4ac8426cb3b0d4222b09085d9e13353eaf44dd86f928e2128da6e6eb351846e4aff4248787d84892c1d0f3fc83a1f0959cd42747ea554a10e92a55ff213e576f3))
(k 9 14 0x2ec4d532425269f13a5a932b316a2d526f90fe5aaf461887b0d662529ab34c3818cd30df24d430d168d8815dc5c34a2e46c939a8bba4acc18cb33ccc34e926f998a242ec5ab0d164cc44b0c388712766a44a4d3e3cc4252627536bb7c85293f1b06944b3495a1e19c9f8da74444a5aaf3b14a939a8abcac3fa8aabced36bb598b10bb8499a7f09f2461227c91a489d7cc9c6684e89d18eaa59c266a30c8b2acb393883116915ba245a8830bab3304912ed4a2cc3e523272227cb0c2cd3e79976127354895195c253a1123ccbb84a944acbba4a129d0bb22e6a99669c607252363ce668192524c99a4aab2ce4e22dfe3cd036092d25b251174e8fd528fd07ca764a9b49cc426e5a7e858a2c2cd372505b53b334d844ccdfb17a486924df2ff5d82ede681a6488ad240cf3222bba48bd98ccc2ac9f81863069999cc7f5d91b2ee63171111a5762531b59935798ab2dc44ace072566a5413345a6e621562ac92a2e0691938599228b7f90b16681cf47b91b49d0b33af45e89aaf49ed249e9355eca4e249c5353d38a46168b0b38d9ee0f992c9e0648498a4eb524a525293e4e2911253184c66b293e4e30f45a75861228b1164faac8d88dc961eb309f8d89f7b85ac9c93a7c8592138a4516c321e4adeef3063958d61fd6619c7f5585acac444e29145c0d9aa1))
(br 93
(k 8 13 0x2d4cd4244696a52c5ec8cf226d627d11b0d226c8d9a294cd45891b362e3356a52c9ab36128919a2d52116a8717acd9882bd099aa7a792125a94f2d5099aa06870fa52e2e5aa134908952b3632711323fccd19aa54487f95e66a7484889458cd5a8b13ea94849237fa6632831314244cabe6a235f2264a91525abfe7a2568dbfd3109d38a9642224a9828969fe84995622744aea243c832d66b0909b32ac491a562960652d2311b5f24719a4823906771062949d46c0e6a8966c940478cd155e5153d7f89691c839887fc6c85a6a88d2c8319a579fe5ec8c24323a28fd528694f5fe4b4bd98a6446d239ea060ff3caf491abe6a7da7896c6420c8cc8e8aaf11991bfc8c9294b5352deaba8f1991b343497a41cc62e4b49d11a48d3b96a943f89593d91a368aaf151959579193d48636ff09da6b0344b364a95)
(br 135
(k 7 14 0x11295b347caaa2369da1e3252846e32a112b338678da259ab509d909435160a4d52966923246ab103444e222d0653cac4d6b31b19a899e9232ac338bd45cac66c6e620cd9a8cd7cc6e32c309aa259a4ee330903cd23a2abd09a5a364a527426563ccab26b1b13594cad9b25)
(br 121
(k 8 13 0x3e495524508cda4ad50949430ca5909492841a4ff2d548a52f54949495125a4a42a16681f5272514a66d24348fa5294966a856a8b0b516a8b8c92b4ee4a4ec5aa2c58c96120e292cad86048d167fa4a8495050cd527459274ecff2566c0c3e8992d67a264a9292792d69616a71296a7909214f427b294656a830cd3f842c9a41c85864f4cd5ad2452e7a8294b90a9d421fc4cc8494a321f48b29e7a48d293fd3d2a24f2b16349e7a49d9b3b0cd5a92a277193e542484954c915275534b92abc45a569d92524a4b4f282a844a65a95578909634d1125094f4aa4b2d52896a8423543056184554305252951fe84ac4fa1132524298890a2e922252992a8492a559ac7)
(k 9 15 0x9d24236b344f58666ad4938ff4c461c9c24693d252950b364224e81b0c4a542cd5aa2c66a7a929254a8a6a7ac333495496422856aaf25a4a59a848ff30d0925a94b36920cd8bcb52a14254c1495252cd989093352992b1c28aa945c7129c93c95423352a15e669c44e94a5799b2519a9523828552c33345298622d9ac70a7495424952aaf91852986a921292a3681b345298666b1d1224f0b08d9367aa9127909272be0a52d0e2259a715a99c7e96a2c4b5848a14648c9f42328b50ad5092764d65725668a5a073514a242a5274f22d4a52169da76ab19256859fa0a53fc5cf2951199184a56a7b819211195ad2e16253454f5254849493d85ad656a15784ed9b0319a3fcc32bca8892a8652cd46cad8e83073242a520a90b0c82a1252ad42d64e8c8957e919254e6cd8d8929630924ac327ab50b58c88cc5d2a4647f92b360627ab50fd3e9e43ca649e96aaa9c433466d556a529332509d4662e334a5928fd48d32951254691524a6196925264c32d67a49c3f9e43096b1966a855e9f))))))))))
(br 99
(br 125
(br 123
(br 97
(k 8 13 0x9f05eaa57645d3f3f2baa699a3e86688d4751311928bd80887d2c2bea6a263a32653371358b8c92f6533f7aa9c147378e85bc741eb13949398b8a926cb78e97e9e1564e54f0b046a9e725f9f92d08d92a5a294899a9310be44cb56f171364b56e83c8c4d925449ea26c8aaa66f1d4f8ae99a8ecc483913250a72264a4e4a54c44194e898ebd61ea126e8e84e64b03918b722729a79172469bc0c4a5177a91d81929456234f3f87a97b3744496a631710750a065ec8d3e4449ba4a47453c5e62f5878bd2528b87f85cb4a2a5a1fe4b111318b87f94bd67ead0a6bd5358b8a34fc9f919033d426d4a7d0a5b694da4a06192a57aa34ad9488915283112912b40bea99faec26c892454a569fca685f8ba7e5ad1)
(br 122
(k 9 14 0x1314fc51d1f84a262a71f83aac107078f8689424897656a9626b70839f841cfd0710741d4c568ad9dc953e49492b0420e7619256d4e6707559392772520f295bc44448fe225361073b548892267f2a444a065bc81d7e769b55841aa70f23f0327655a526094754d3b44c4d6f1d1462849b28d6e1d49b25aa3548c9192a7252ad10e47936495354b506a90ad9485694ea8d3456d0d924954354cc4da12d62aa42c66a98b2423cbf29e9a18e7e96ca54a29b311532513154c75822a69f09e4faac4f9164d9063199c4d55627d376b15d898c68f2922f9254a4a7ab72d8989b818adc7c3fd3cbda06b197d06b708797c8f47e7623c54891324c64752d5b97e9ea31762850623d4623d3608b47c94a6ca44594641cc55b4344c5c15a874595615a5721cb70a92b67f334d85755a529828f23a94a5abf0ad13956a2c52aee5b3f898888a129d3112a53ab6533f2568e8bb2aca798c3ce6304870a51ee5296a6623b6745e76bf13b2871798c3d470b)
(br 142
(k 7 11 0x11309b4fa2e55a9c4d54626e3e7d2542c68926e2e919238889da24559fc27cb69b5fc945e881a957e17eab40cfe5b923246bd22f034dc045291727cab44841c5c9f2acfe54a1614641a24a55b89da469f2dd3716f0b4da84668e657cab13248cf29f4d898a463da449b5488f0894cd3b89afc576265188f2fe5a2bb13156a550cc6161ec891562f5163d906910448f2509ae2681a9447a9e8f94d81a6d6ead)
(br 102
(k 7 9 0x91cb43264648e5b11088c8d4e48d1150d248485697f2d8589916e898bcc45366226e470115a4ed6e10e38cfd561fcb726c2ae22a710755a864629c294fe1e56ead0ab22d32bf14a2b491a66a280a6c10f1f40d76244bb21cb74da262f25)
(k 9 15 0xab2dc80c8ca19012528097c80a26c628c2450131d0d022851f4b6464b496a84ad5bc5c244bb9aabaa695a2ecad28e2a204b748e5b0b12d88844953151392f97e2a53f2d6291710fb6ca4318e632547156883162f3917e17eab50a442062da24a96293950a7c4d91145ce60f69b27c8f2fe0626c5fb1546ad9290b18c55a3445d0b39ab445e4a28e2b3b0ab39946918479cc56a8e2f1f22e2ac3fb44bf132ad2ec2555a8985cb662a51a2455315695626c96a9ad122a4554d4893647c9b23d4aad5b82a67f2d13f9d8196baa5a3c9622183294c415b032f6534d1438897e2258a26c44a3542169535228927250e52a556c9462a623146296e9b18a5ba451228451b44ad2f29cb154b2d8b85ea8444b142ee5ad127e2f69aad0a3629f45698a5b9765588fb442fb1546a50ab27cb79c93f14d9fc56029b918a6ca498c54629a2139369122fd5651a444795651a944fcfe9b568a9a86bf0a54590e4d91f3f5dcb61713052d764a6891f404536072520e8197aad558419370325a81a3ed15b8c141d25055cfe5a1373b13f9da1ca38839dadc9da8e9faae4aad2a64ee2a10e4dd7d3b51c9fab64a4550713e1c5573f96b162211b110fa5252546c7cbd14a0dea327c2563e81aacfa2ac831dca74684fcec4a8a538aae5a0e69527c3ba457ac511e5291f5193ed127620d25536065e89d9ec3d9dc1bd56184f6bd4889d91388a2c81aaca352847cfc544c555c7c2ae22819015ea7ce6ad15a5596f478fe0755b96c5698abd4fa6e4614d0a39d9f52d5fcc45ea222f62a27f150f6750e29b88789a265a2baa9844d769b2d98ab413652cb57ec507321ea39d93f16e569768f14abf96b461709)))))
(br 98
(br 137
(k 9 14 0x1154e4a58b33e63e2aca3a3e8787ca49988bc7cf948e72247451425ed765243cff28e7fa471f9283590f272468fce47a94514b4b49d7e3d63e147a6a8c8329a8787ca6ea790b73ccfe4943f97f2914f2fe5345222a78a53e53f398b8bf27c4f9f47e8f9568fd14fa4d35e6a122a7caf494bd64e2dcf317a9dbe61e8b1f28183463f45454f54685ba161a5f291c7eba42d2314792be51140c5754a49d2959bd55a3e4459521bc9f2fd23155ec247f9e65590f09f4ddb4ff1e715137254684da850307d5189f4053641c7cf5ae85b9024f9fe9b3d445a9427d3643cf32329f52a3480a167983fd3ca3afca3c3d5628dfe7da684fcdd230fe45c9dfac115623e88c9488a3f398b899a6c9ca2e1629288ccc3d4aca72246aaad3f6231f04da950e5584d9224e54aad8b887295173fd42122ad88c94ce4050b136ff0bd80c8c48d4248d7a88aae860ab2cca57ece4526471508356c95e73f0aed553947d6e8893f47e4603c95d162ecb3167392ab1117656a72a54382b6e28b2acdf3f858bf06f518a5358fe2dd774f019d4b399fc2c2aaa59ca471f10228d6e4f85ba252222cad1193588d225469f2324596ebb52d6e2e1332d6a69128c94d3e0f31956a6c15aaaa266683112aa95aa322252519a6aedfe53c52cdc48d22035a869f2913e4a4ff5b52c5cac881858bb4888a9fcab22c1e4892f916bb52cfcaebfde72d)
(br 127
(k 8 13 0x33cd4a48673ce334511f84db41de4b5d2f439a464190748d7620c8759cb43ce92143198087cc449fc65150558ac7c2462b2d4185ec451927e6091983cb52a0d3190a541e5abb1179689520e3280a6cf34b0f512e790b79d9e625d7a4fd1543c250624a79d744bab45683fa95e72d59ac415b3b8ca2a968959ccf3223330f35292e2253f2d5d9354952b1772d50c8aa4a96a13334d83ca1c8092b5da6c972ba950f24492ead15a12e8121d7679cb566bf24a17aa910b47ec6899a9159994d3e4a2a6a2033549e9b1921e50a3f253c8a6c6446c54468fb25608809e72349c93a468aa4b3b24b1111a5681de4b3baec7c24692a2848c55239aaf61229f1722a17635c5e9e107618fa4aa92464aa4b09052d362f192328ba161192250f47122bb24e99bce2a45d154cc2257648c2e9a2ecf391d265aa3)
(br 122
(k 8 12 0x13f15b8f8bf83aac8ca0e206a38fadc998832ac9fa1e5641d3f948ab14ebf28c54c41cee7e878fc44378730bba4acd0e23e879cc87acd622729ad6cae9199ac3d464a443929b6927a4ccc5d95ab323e5264ea35fc2c2b4a5459664d889294b34390f129529826f0ad29e4e53d1f96a53755182b65263206ab0f226b5b17d121bc569e45693f2d52982a30b256acc8ca6a1743f8be8b4fe5228c488beb796a0d620a551cb42f6b653c6422c8756837a8c8b48ca57f17)
(k 9 15 0x9110b2cc879fbcc8b922445170a192ac47956915799fc255560799ca55663e4892bac151879488b124a7928d5b1f0875988b588671164709594a32772325f51c3c79860a6d2a0892d9428b588ad2250312a4b5125b51a7c43e5245e4a073559470f27c94a4a8ca2af33e83389f36c669a2527123e41cf22acb39fc955a4650b3cc7993f071471796afc439565193b45923207170794391622c9729808a10652265aa34f92512342ce6a1087599471f40c1e4da22f394650268cb55a1467ed1d0b08b21ca32f8fe4fcec5349ca92fd45a843590b2f93e454ff2d798a697a45d0b96a8c8588d349424551742e5a42d0145491ca57a8b48c9c968f32ce4e3cc2ce5b0b1fc107154b6229f9f911276a514a4ed52b3107153e63e23f5d0914baf42ce169193f8890b4eed65b8a793b68cfde648c37bce0f2d2164f96e439e64ed0316f1fae837c2c871238fadc91a7e5a5ed9d2a17a56c9c5e85ec9de64b4bd40e474f0d6122bd93a7c8897b0f16e0bd4f90f477c8bd3e6224544fbe67628e52d6d2d858ba9ecab08326d1a56922571229d844aecad244e657c92a93634d8fc2f4fa20ce69f91c7d4613f0347c43e768187d8fd7479888c7e2a47d03aeab48793e244458f34f9f62abd083c8c419fe9e15643ab4f32166f9f85596f2342e3e41c5ec8cf34fcb56217b291078197b354444b44aaf45ec45574712d2f52a568ab21e48a9492ab456acd0e4cc448fa48a8d034fcec5e90fa189b12a56912875991f49d470b094a4a952b6760a59da4b3f968915ebcd7f09))))
(br 88
(br 122
(k 9 15 0x11f0c18fcec40d137e92b4ec558c9534714326a552a6663264e325350551e66a9dacc64b063e22c609ccae8975e8b39a9547f12aa9a3aac2ce8e2cc4ab063eb703f5671f4ce7e4ecad26e9fa76fd1520f33f8caf53e2774715d9dc7d6e4cca0a6a4cd831f09acee670755c445691e4a85fa1d2e2551211e4a9cc95a6a0aa6f96a1d661cc93c4c5ba325faec53c5f2fca6ab16e2dd2e60a0c478fe1bc47cb5524952d5bace8e4445065ab725afd24a8e96e545fa5453f9ab248e8b796aa4546769fa6a1465bd6e5b198fc5c29a0e59844d5a41d0c2a2cd9294996c1cfe4b56e1671d1772d5483d883a1d1c96c7e32ff07e95ab39f8a53f48988ba1a0e7f2a4324ad599542ccfe54856992b32aa1c598458aa7d08964bf54e14b2d1655a638b8a715a969fa14f35a6a241fd5a9723e2b64eb313b7ea6696a4f0755841992b308b2b683cb52aad5bca4448ab1075597489998892ac9f91e7f9822aaaea3d3f3fd128b898ab13f41d2aad1331573527f293da9ce62243d982a72b643e9aad5194908b21f4d0be4ad463b3b24f291925d92752cf249c3f6568cc3d1684cd44a896166562555a2966f21d772d13526a96a574d4a4de2b43fa5456d35293d90f2ecad43cfd670b)
(br 86
(k 8 13 0x11d10380d3c84a1c81cec79a2e4b5119fc4c475258888aa1e5aff07324a878491d10f2566d444dca78e91f284bd8aaaa143586068fc76024b459a72a140d1f92c9c969167f88ac44ff84847d0e7912a4b90ebb25a2267988a2d4a12941929888838f91f3fe5a7711f41c0d2222220c4bace3e1230181c741fe22545098f8912128f81c944451f3fd17bcac223eb3244b240d132d66adc8a83dafc4aa3c7f2467faf41ce1e7fc445187f1ec7359a471f8e8cd11e3796e21cff3714a4e5fe3fc39d6c889e73f84a5433566528ff44c4c244a53366e10e9927f3989d865b0b0aa42c23e167fcb51f2470313fa6af6124ed1f24a51e9b0309da7f2327f13a6af4fa4fc96a7e550aaff1ff0943844cb422d1310b899e65a810391e52e0ee794392d445166d11696a554a25b1742c51e5aff21688a3e819b59b19)
(k 9 16 0x1e648a26122ac305131f8e893c7cfa44455c7d9b25085c4d273fcfa6687d1831d33460bf63e42cff33418e6a53617095ec048e94913ea5304459073f8991f14d3292a4d49fd34fabd8491d2aa9f93f9aaf5fe11e7fa2c7fa0d9b191131e70916e839e6ff9683686d1233fe5a734ac247fc748ea6a6492d4aa9423e559391f40cfe7d27681a3e16e3fd1c3196f1f44b364a42447d2d7fc74a52125290b424a517679bfe5a1398fa5aff096d1d1ea58e9943cd4a3cdfe25aff2963a0f396a95fa950f389a127f87f89f92d1f0b9d89cc74fd8f91f51e067d1474785b9e52e28cfa29ca3a0c439febb44b363227f134243ebfccd1397faba22f137e94b1e4a5b05098e8479e5091198bcfd9b1f11751e32474cd7e9093f8cd5bc0e02b305d966899e70b968849226d24f2d11f40e4e14ab39ac74425e6950f33fe269d864ace3e2cc2aa1260aae067d9283cdff1d2947f81b5e72d52879d1dfa9510b3fe1e276b38e91329a83a26bd40d3e11f1f40d761ff491673b799f6325342947359a071d09552bf4848ff25516bd80afc1fab31fa5ec542cc8909f3ce9315458fd10ba6c648ca9315247251498aa4af39f9f62642c8edad070873c8feb710e3fbcc22e85c661e29a8ec5d0b80831c6445e325341d3e4741f4ff2524e4552d85d245353b4b5024a94d4b6931979a2d4a055a48559aaf4297199aa72464b3a8c742dd49348f32a88328e3fbcd660fef352cb5fe1e72d1e643cf3318831fef33fc94878b313f85a8e8b2c86341c6423f1748d2b7e811f3f91d363224f598e91992c059aa1)))
(br 83
(br 102
(k 9 14 0x30d1ebb0bb3188d2256626489619b422576809661d4bb61a5c91956598f561a1455986379173fc4c59237c2e0e3d5113d8c3479cc4ad01a49434cd01107518c8a51ea8d64965041977518caf48e9199a9075464b1f4c8a08c99ac7c59c2c5989ac1d06ff1ea7b2927ab0d125524645d1f9c91726aff139859ff1fa58619672b1873140426b5355c7e1e1177e92b143238cc044643d51335233397f88c913350bd399873187c2c9ca164d44d4c7397f87ccd545132488c6469373955c7ec624707061d2ebe2cc8897a4dc8c44b0edf170234994d98e2e1f291d8d571f09923e899a8f99ca562ee46ffa891923288d444d4c94487358d571f1397a855c7cbd186f59887aa26330b119529923f5254664647cbd859ff019f99c23207164c951988cfd07558295425ec062e3d5112fe164645ec2c92a328d11d444a341e662f602632227a9edfe8b04aaae4a2ae3e42dea47cf54491947d3309)
(k 9 17 0xff1febb09f3fe0e3da6c4451d3f646424f5476162b4889eb1d7f8324f637c2e522167fc7d3222445a9447deb0723a7ab062e25c7b09f4db057a19c4fe3e7ea4e14b1f8e9ea50d0784d6556731fa8e9163f51d33883aae127f9273fc39c5cab7aacc7f87ec9cff47542117194257af301935f8ec8c326168ba3ac14d823d7b2723285c3c4d94728a5785c7e1209a95d7b0f2729a8c94e5352bc7c2269647d83177a8284f5609093066e1195eb064e8f0ad4657a889ea232bd3d6123d48960c3d862330b50c60c7ca8a8647e732311f29abd848bd60c9c42e624d539a1856a363e28b1f50e4647c4aaf42f4d28b0fac193dd49aa323d51947e6226cad26b192262a23331454894588c98c8eaa4809929b60d2dfea30f54654b94a724c5397f94b42cfd8fa1e0a54051f171425ebcc79a7c79c3c5e91979943202f34a85ec2c79a468d17a6351bfd1630cf327c5ec9c7c9eb0f15628e171f84861d1d173cc224f561a3c3f66e3d64e9f1e61e7195e9eb0f08ad248aaf6625350b9c89b0c6a399bfc4d95626d471f60844c2c7d0ab85ab47fa164062e28511559015ed0c91a168b8bd61a3c85846bfd164d9175990b48d1119d56959fc4c85a860ff4319d564d9434588fc744c9133501f51da9c7d322851647d1144aac83a87171430cf334d856ccc5ed0d16ff3187b080c663b5320e8f90793852c7c8fbd51da99193f4849ea7b50e8eab0324ad9fca5ea284bd49d1da1c5c378f5a69438b8ea15b0714256d0cc6324ad1123d55a63136751eb4d3d88ad0d7aff3984c5371f091304df271423d5831714d988999a94b1924c97b334d8ad284990fa56a24c6ff51913424ff2267fa3aa108184af5e6bf))
(br 93
(br 95
(k 8 14 0x23b1f40c295123f52b113d419b119f858d4a4a9227321e3e3d51f2268fa233fa992d47cf51eb1d09114689a2438a554b11a3aac3e95a2cc31d8e3a1e53f0c643d8d9a899190f32525313889354052913566d4606474a50718c91222455a5451a66a2cd44e5a0f24a436d45929509b94a444fe52a57ac5c294be4d91115626d4af5998a52649fa6c23e96a233f84a62294957aa1d661ea5f26d462972d47c98843922ad264a51568996cfe270b05290b1335166c5c52a529a87ca94cd85cfe5af31324c5254d4c65ad0e08766a548c90ead888a8cc452cd464ccdea12a2063219b1944a944388710e818cab44a95a54e4a3ccad254519e6898ca665aff)
(br 104
(k 7 10 0x23b1f4b454bd427f2d61899c55fe25a94aa5ea43c599f31faca1c53e5a4c5294b5ea3d61e2345b89180c74f5123a4a03098fa8c47e168b898a471f8e8b3cb50f23a85a471f1e707849237f85bc749fc2c2dd124bc5c2de3aff073859ff077aa54a692981884adcfd8f81565bce5131d4a5ea2164c51548d6f1f1152261679cfe5b13)
(k 9 17 0x10b12961896c4e173f2269896e21e171f0899f8529fc38a268f9484aa24a9a8889cfe3f1711f41e9614b2d14d96d2d334fe26ff04b5464ac7421ca3528a321d5223d2af523e0ca4b4792d3d4df130894388fa2438d451a1c48fa248fc054a0c98f99c8f4ab362e12a66cfc4fe5a6f044cb5119f896c2480b34b6a5632cc63e871134686f528892a50ef585854cfc9f82fd3c4a52a44cfd4a2259b2d7989921cf307921e3e4648913254d3e5aa31e71310123e895287ac5cf321d2acd7facc5986f09b94a950b7a8f51f28f23285a233f1ea3d51f0f6187120e5ba3283405fe47c98a5a2db4f88b0c8a8b741a02ff094c5d113fd064451792bd44a63285a223e48cc4485bd61e2cc83217018fd650e3d4445867aa3c619257a8f984c3c52891558a5c5d0b43c7c4c57a8f9194965aff518294cf1f1e647e168bcb42256e16f1f529371d12d9fa1e0ce32acc296b2ab246b78fc24224b342d0e41c39c3d5620d035bbd441e224657a464b7166877abfd2a08947c5d3f3fc4d881269fe4c501494f9464ff1670b4384c92a43c650b55898d4d1705b4dc8c41be56f1f0f93c9458c8599e64b1122223f2d7c8a3a3ea7cb62e26cb7466470311712b0b3fcf22dd0b0878cbfd12f5669394b49ca5296d3c19a43c6529889ea4a60653d5b96a3c8c88323d863d5290915ebe56e79c3c9997a4cdea54d154ce5aff0a93fd0e559450f9a5ce52d8583cce448c91529f28ac24226628aa472d5bc7c42cfe42cde48cff18643aa43d5ff192228fc2cce14a919ea889fc7a91748d7a6fa183f8de3bcb5e612d2330cf32227a86d3e57b0b47cfe26ad)))
(br 128
(br 94
(k 6 9 0x30410f1517f1d509a433a7e4b982568915fca50923222a818487fa6c85a4e9490b84a457e2fc8cc546690b3ccff45a5d4222661ca44dc748cbfd826b)
(br 129
(k 7 11 0x3043c9831342444d5ab72269385787b0c2fd4a2fd8251c7f59947112b71565bb063f1d1468997e6692e0d69b1363f8ab14244b0cd6671862055a1fd365f9e54a1bc8fd043368ea5aa27f5992729b13475831723a7e87ed3ca8a131f518449bc26d6f1f23e3aa3ca7a4a23c9b849fd9b23)
(k 9 14 0x899fc2fdfe30452cfe274d042e7eb589844afd4afd0bf799fe166ff8c8b38bb345347f91879afcff1ae3248c5986b28e7f52bccff898295673f14a59bfc5a94abf859dc24e91a055a26b27247137e844e7298a7ead7f92710b3fca69e6559fe73234959a44c61c3c898fd4d64ef31133367f231134f8cd2f9355fc5ca2a4a4953119b19a6a6aff1666183cd13314d57e4d5ff0b11314d8999a5f262bf8b92717e66c95314d5fe6b0fd938294b6a054f9cc5d9a49c4e5e73f899fe7fb989386b28d8645d0b2661e67f4d456261fc51d35fe7d21611f4b6191742c35bccc393893d1d0b45e26fd27e938a6c65fe9185f95c4b9122e2fd5354a6b1565994d989fe2ecda4a84305365594621d662fc4492ab316a9b14655889a256644d427dae889a6cab09126d6e60a8c5a96e5582254ab72165bb0546d1136508f252d2a14a5b936952164d96e7fa8c3396f1344acc112912961607b7f94a89598448fea5559511d49a8692855398dad254dafe3a227172122cca344e730b0799c8a384bfc7fc54849ff25044ac6a52444aa6cce244a50a52dd12b348cf248cb32fcaea8e131d5685995642d0f1316e28e16918b328ca9afc304b38593f4b8e93f304a9a471589a6c899561568b9cd1328d7e3247913144cce8959a95fa28c5187f59bfc2b50218d4a192635187ed247f9fc338633fcfe8159c5c5192b5056628e167fa1c418ad2828959adc9ca629f939858b34c63a91aad9b1f)))
(br 133
(br 68
(k 9 17 0x1525b9869b186325ea3254ab308f618911ea7b2ccc39bab401354b2d33cc4ad59856cb4f5618a12949114af3a4a1c4b43a992fd8f8f58788743d1f3d55a0ad7ac5c688ad7a811e2ef5adc3c8e909294f5474ce3a89b6495b1f3fc9a4dc2463e7fa847a88ea5a918f92751d0f0ce48c7eead12fa8c30d4208fcc54a5099c3fa3e7ab25661f32d4648f9ea968a2bfc9b5b1421fe5a28cc37aa3f3756b342b5662767facc5299a4b4d12fa8eb632464a8c84bce92bf1562dcab298c1193510c960d2c64a3aff5184dadc7aa3aab1224c5ea2463ea36891d23a87bd48ebfc98a1247e3a26ca521dea671ea296f58eb256621ca50de88a448c8a38f87796851d5622ff06f1ece6438ab28d221ccb328dfef55688e851bfe5a8f9eaad25a2b4c919c878f84399c4c51937ab4c97aacd9a10eab14a325364659ab30f63392d47d9a4c549489fe3fc524f698c7d36a35fa5414ab3338d112da4a85e62ad2229452accab568c90c33ce92a13d4456baad1925095b27276568c1508a6ca5ea27279a84912b65b1747894d2d2d11655947275f8670c916e91a5a6cab28e6485f19c5721cca16f1d16f2d1f296b3522a38f8b31167532496bcc5092d2cb31799921f28ca62a156c5456837ab5164d94d4b4ad55a467e139ae939a689196896d2d338ea6c284969ea6f568c9244752b56e8b0ad2dd165343d4ce3ad758210ead29b4996a8dff13)
(k 9 16 0x559665aafc3ccc923a335e664cc5669509b9887e8fb611949b898b3669fe22cab488b322e9b254cd2fe3a2b3274c51d0ab2cec313166cd2264fe6255afde6a114a1831350929087a5c7d6617ea52a44a626a116e5489496566958e85fca52212aa52acbf09a2957e6691f47517263294aacd92f508fa1d6661896c5c599573f47cff899090e689987290fb15488bf22e7f916116a5488a54a5154cc4c22d4a5ba563a2a4b3166bf0e695648599428725494a3a2ce5a16652cb67f132268eafde6d119a438bf0c34cb34222b33e5864451f438a11e643a043d9869966cdc9a2ccc33cd114a44466e444f5bf8b38fa1c8883cc9a136aaf996b3449caaa1d664ede6bf388919671f117152873cc48d36992687b246532d12921d67110f639884a3a96a731f0f283ca53159bd52a29b0927e988b329499139528e4ff96d94989ea25b1747eda18645a9523291a24a494be5431589ab45e96a518a34a8c92ac42522bd2a44a864ca513488c151afdea09b9f9831305fcb546ff12daca2622b139f889cb5fec3061cb6b24a8c126d4628d7e4e4559373f14623d86c189cc45197e1ccc38383ca8cadb0d2e28c44d1ec360bd5424546192d47d9b5b08e94d3626d464b5864fd1f66cdc2f49cbfe467c854cb62b132528e91328e3e41cf927f2b136669ec7cbfe5a21c9b44c4dbfe224a51d5ed5430ca325a8fb366e25a8fb34bf3883fd471f09b549ff2d2f52a1fe5e9b4f989cc46194630e6e3887b28c9f8c99887b3fe0e734aa26f55684fcf59489b30d4923e3ccc39b8bf5998a2a87039cc6ba0e6f57e8731ea8b48c5bb063a950f5559e6bf10e27f33559172fd1f23aff4fd364fc5aafcff45c4da275))
(br 138
(k 9 14 0x56c4426ec33fcce9fa84619e69f8f3a79ff2d192419314ed671f21e495fe424c12148e8854fcb5a226e92c455a1a31d1e6439868f137305870f116465255265a52582ff508ff23b7508b9565bd863a7fcb48e9257fb04475a216c4d56c263ea32323f4b7688d14288eb44ad9693f2763e5497fccc4f8c122e1e465fe4ecff48c7ebce7e571e627c56ade6e3048ba38c1232a4cb5fe6b509233fd27131286ba96851956d18e95ab71318ebf63f130c94d8a5558998ad3260e244ad222c9a1aace619c4d94ac923e8cab56614b1728e64d24648ff8c937255189f28e51aac4d9468cbfe262323fca5a4a1444cff8c9137ea85e6bf1256494729e7fbcd4209ac96891147c4d96661cdc8fc955a1131d112f30b322c7d3f68e2a55d8e84b69f493fc292b320cfde6a11fe24e5bd34fda392d1571f8eb4461a4e152f39f89b16e3e2a5292524fe4af950ab6262b464a3a50e8eab052b251d2b68614ac959c5c2950a4751350bcd7e7f)
(k 9 16 0x9b08321dfeb308e9fb234d89b0ce873fd66b70ad2454a2ccb78e839d6c96c1deaab026942ff3d56e3248323a9f23a7ac5c4a8a941bfc7f9ea10660a563ab74d82b54a4dadc1fac90f2ad528ad32464a54837aa1d674b07fa1c4b522ab0677a91d7f88ecb522b75087b21c2963a91a7c2a63a2465a7ea12ab1ea84891a2e9127e5a7e8529224da545f8eadda24247f96f1d23a528f62a49dbf50e1428726ca55b99c438877fa0c7e8f2c9598d12762de2ef512d20cc94756e9b3fd823fc92a5a849ea255fe8d07fa952b190f67f922444ff43aa55aa315a2232540c2333b52a8d3e40c21d9256acc2c66495aa531a8e2e0a52b4e76b1362b4e70714a8c9faa35592d4cc6492756acc4a89b92a8dfebf10e1371d2b48f28d3e93820d824252546d747a8832ae12ad0a5599ea3d4176829b60c7456e2e52dfe91cb56e4e52327254e631d2927ac45fb130673256a5184e5415299cad11e4d946c9598518529424ace4592b4929fac959c5d0e15aa315a4199212552ab4c93196b19246a8d0eb37f8ff26c3266245e72325173e51d32828a54833247c9ea81ab68232425ec6ad7facd6ecd)))))))))
(br 121
(br 104
(br 137
(k 9 14 0x29a7ecc454a327e9dc3f57e59a4c5591622d0a5348b475421273eacc16d4a49d6a0de6b54cbc8cafd261527720e598fa934b57729096a76a5498a5a9cd64b446ad41fd421fe5aad458934b41dd5a53a3576262bb2426b14b21ca5499432506f27cd72d54bdc978ad2969a474752928b3f94d0a5a6a142969a2963a938ca4e30449accc30a3a48c1499f5fb010be3583ea4d6623a8b14d94a3ac150822cab1ad4aa1083a2e8d49c8952ace5a0a728460a967214a7706b528fa9384d349cbf422cd60fea52928950cb65e4b45483f8dead458894997625a5125a989b4a525a8ea2556771764b444a85565f0a5498c31092a65aa53f8938082965a8e9bd12b39f8ab2cca316651cec3f898d2c44cfd5651a8447582849311f5ee4767e93262245425d844cfd5622444a95662448951cb57f0b02fa2d4a1452fa94875188d08b538f751d3453946fd4289481b4e2a59293f82a342a50e4889fc954a4bca33e8f9304b325292a951b5d122528fa27d1617e872947f97e7d609259fd342cc7cafd0e28cfafd498ad15aaeca45750f250692958256d342173143bf5422eca327c8397e9305f2fe1617dee8706b2fd261fd5642cf725ea79ad162fc459126b51a965ac5)
(k 9 15 0x97c2425f0917eff498c33fd1d50a9c4be1253844c24ff5f966bb081c3d4a414b32fdfe24d3b1670312224d4e59c142b5225289353cbc40d3b5292296afe12c520629d8628462afdfe0bb2067b5487b56862cec9d96f81897ced274352a3c116ff91926a70c54884b58b3b52afe12f717e11d4266e8f25a84a3abf85909187292ca1ce128e88d61c2d4e15a538972557e59c2453b0c12e7d264955fbfd762b49da074d4b44dd3b4bd03569372ccbf96c244a9663f57eff62c648ea0a1532f2fe124254e25505112294752251f3f09da12935294e61cbc9692d4fe764dd3f8e8a709fa96769384afe1613f4bc9dafe16a512dac88f1673f27e0a14e93978529f45593e1cd4b2d5fc245f85fa0b4953966ff6285fc2c4f84fd26a92b51e53849a5aa55fc24568a7121b49ad5220650a0d8a2a4a4a9d1aff7bcac859766285dc649da13295f8a514b357ba0a42519484f71ee9d9213dd867f8f784cd4528a5628c37bc942ee127f92321261cd449a07257b8ff82db51a2ec61bdd0b216495ef3b0c35d9257bc0c62892b0deea15682ed867f99d0918625ec317662bfcce3fc94a94c341485a5321458bb849ac619fe30e16629e4315fe4a4bb84afc5a8bb4ec20d1a7354903568934253b52842a9c9f61bde9a1570b0952fd7615b2f2fd8a2a4628e6ad7bc249797e4849524c8925e6b04b9dafe1622c4ed2645956950fe39afd8a2528f224c52629322c3797e6b7ba9413e6b7b8972ad76c396c1c2b65e4bd238492f48459c8dfe3f64e0a5a6bfd0a14d8ca4a93c242ccfaff0b3939ff1d4982951e1fd66c3123ae92f22e94a5f455684787f5990b5fa9442e5e3f90b47ab69b090a5478a55f92759c760701))
(br 128
(br 98
(k 8 12 0x28c36afca69fa6920650883a2d7a0a1a7a2efd52c9c85a3220cb31de56838a7c5d2f22f2b7e8810b38ba16839e55a41482a2a83af459a56fd93abca48910a3a49f69a22dfa2447d29c97a7e8b49857516ad09ca928b52bf54209cd25474d25295d743c8a2c6502ad25628b2b8c8a59cbf55e272f72328aa2c3dc8b8aa7291093d262a1f4818ca72af5ec4c44c51c5c5987b2ed4e5fc569228c95a9c9aa4f1749632ff1465252558849ac424d4e5fa443094f51858cac58c8cee7dae9594bcaf11e48c0d5a17e8aa457b09)
(br 95
(k 8 13 0x5095e42607250a166a12156bd98c5c978af132bd8ba071d0ff12581c24da4257a244ff2bc8192257d642d8af478d659c263b350b18492542471528ff14d81c24af569354acaf103095e86b284ad8c13596650cd40ee9352cac7faf495abd038ec644ad5e6693716b2f8e8958a152c744a5424a512cd8b9374bc4989350849d5d672b1333189bf4569fa27e918e9452634b16b3f898534d3490879bc0cbd84855a065ec5cb517b096691726b474bc555263d87b19a9359cfd5f0b)
(br 89
(k 8 14 0x9ba0f6333450d2b83b0c474ad5084acf2459ac9329d4a59d0766c9c439864e62621c81b0c56c4e6e286a1838fd282a891684b348191550ab64e7f11342456b0d2722e93b369249c9390f0930c83a5693b36068f049d248babaa18990b4ac4495a282fd95c4d0e1fca68897ed245a91d84a4a93256448be44cfea152941424859413fa1485837a262695a4c1fd5685a56a166cfc25e5648d131625695f52cad1622e939ac8b14f2b4292715d57d1666cad26127a4a2c534b649e932b50bfc294ee1163db360e09591a042059a43b249287b91a4e79568cd52d191fa7f8fd16acd93cad07498508993ea8c4ae3a7ea554eaf)
(k 9 15 0x30c35889216813788b4adfe3f89bc2d1f092268ca1285d1485c145592e4183b9074516266d341fd565dd0c1226f5592e24b093f91949d3e6b838a1c25270b195861d2cd65dc6484c2d1f0312742e2642c7f83852d1548d17130913d879255170712a83a18859d422d4a3d85b42e262928b1ee0e7f47abc6195e35962116479f41866d47a04a6a4e85a461225424f598e9feb14caf412e831ac41cff44d1d455161239fc4d567fa1949474aca53059394d116811138ad2422b13474ff45ac48aa3a41d156194b4adfe1e495a2d4a6b8c93f105989374fe3a8f1165795d2ae7f132b2a4866a2cc3a6c1e16a11863f64e48d132632b2ac7f12a519226fa784b8de7d1865292e20cfe4245537ab41bd4afd9792b0c93e95b4b7f8a506b28c8b899fe0d2c12c69a7d1823da1695c742c54afd4290749c293133e92b5292b1fb0b37cbc1b6125254a8f0fd898fd93a7ca5a56ff4989549c60946c32ba147193069b13292ff23260a160be4b8f75287d609ac9595c744548945895609130d3210aab10d295528a361bf54249c56c1ca19069191941d1d2b6968b1271c4fa2555a0f641ac4957ecac44d4a50d2b6086f2b60f0b579274e48ac64f725e3fb041a460a571935828cfb190e28c8a3319a5164d5192a2995dbfc20c975086b28cf74087fa8d32c324e2462c495a5c6516305078584c92a5922a93a267d24e8f95abc9b85da048cac69a18225e9b2f85c257aa7))))
(br 98
(br 137
(k 9 14 0x549428328ca70894985f96849cfcf706f3fd4f7bcb64a3f4549027fcb442d463e53155a862e142b10ca5f0cab31022628abe542ad4582a48937cb428e5a9384a1c45976518a728c51a14424d64194e5fa4cda116257497ba12a7468a310e8b568a315abb1771720a98a0e5662a8b11e5f90685885a8c83a2e6f095ea440b68f2ba5f0fd16116a717e5751b0917ea68792251b254992514d494f2494a73faac576521eead06b56d764a3e47cd7493d262a4c4a7a173922ab2c65fa8b5085363228e72948a717126928a39dc2415b3ca8cbe508512064a6f2b24dd2fa48aac267e5562e3dc7b9a69e2167b99440942adaea2e5aa511617f5d5988f0a797c8f2587e8b5288ad3ca79315fd75461fab327c418d645a9c7c8a7c9e92ab292448fd3e4f27ba8d0a0f28f0c15894b2f43c929415758284afc3f693271663e6ae24479306921e69a1163c9832baea3484a3223d1226e246bb093057ea349845c645196224c7ba2c7ba8e6e3e6170910998829a566d9cc147b9194594924613155e9f4425254986f0bf37a8c97a4e2fe129385892a94bf2123e89da8e7d8c88f56896a4a792527d5fa8c949f20b240953153e64a4fc56bdd47848c13e62e83102524814652b4691921292cad26b32d828cfa495424aafc28cf22327d4697c30446be6963dd4683559231f24a5828a9743ca9414d4a29d8259cac5293982a1225693d262a42c52bde5a650811be2a8485d0bf232cca5948b3294f21c481252929e5f2ad037c56127c8a6a36530714b53e2a45e162f4fd10e5887caf4f34da38a753c4196653d1d0b40c6516af)
(k 9 14 0x1fb4f0da548aa3392545e5a2844ad42b145a3c40e4e87a2e43c6940e9eb322e4cd259dafc50822d42fd93a9c51d1643e4a56d0b20cb315641946bf8b88b43ca5a572722f0b53abc958bf9d8519673b4acd62cd7612aadacc2beb6838b840c933c89557acc528893e8af56a5abf9286b0d74b2eca5aa32b53bfc538af29e5e0ffa2d2454abd03568988b18a92fada3c23d4b371594795e7facc3495b3c85595a529dca344afe5a26b23163155ec244f8a94dd254994e2b41ad423caf516234a6a848bcb40d74d285039994e3e64b2703ca4c8ca528ad3cfa4dc954589f52c7ccbc549f2f70c2bf92ced4a2ac7ba2c1e4bf414f7389294ad0455c5c8286f2fe8aa7256558a9456961644a5267b9e446be43d956a9a295b24c3dbdc3d926bf9dc955e544929666b071254a7a58a98297e7b12627ca75eaedfe1624f89555c0c2ad2a48abc5794e4a82ae4b032bdee8d039923458185f9ec8b57ab44d4d6494ab13b4991737589254dc54a6a717b97e2ecab2bd2517f3b0379a54a3dd5e8b4acb43d916968af4548a48c931ee8b4b5359baf61307))
(br 131
(k 9 14 0x92a94ff24acd2262869a2ee5a2358611a9512aa7579092bd13414b10af2862649d634d3e825d124aaed9b2905d5788d15f212c6321862354b134483792635962494ff2d0a76186b52a3542214224b589a4caf07f3fcd6a113b8c942b13ec5445e7e3788f12a23445d34509172d899bd4a4fd861173fa859a29c952971957c2c19a5ecc4c2115989841f4cd98881c2450b34af92d44fe1fea109dca5153e99a5ecc49d9fe3dd5e2bcbb66c966a14d4b6261fcab66a84558ab24cfa142185267d4b54a156a166cc6164d53713584ccc3054a24d5f3b2125894a126bb2245d8552bc4b49ad485a8484a76b13ed34295762950925cb47f8931270b57af632bf2a24597a22d5e485291256690384d4494909a4a4b27073849fe2067b22d4b19588969ac4889fc4ca53faac14b49224d63fca558a2c9fa42538913fc5f9630930e9222e32bd0a9a597e2968ba4839cac8b53abe2a294526126199b512329298609992d459a2326b4a492d46130323228654d247fc662abd5d87b1843d91677149459034ecaf3d9494548199a5295f25a89fc3e9034ecd650aa222a7d246409cd131163dabc4084f9aed664b0e92102649cc45a9491156c31863e51655a86628d0bb4895e13e6b61aa5ee0459bcab9f94997b0c3f8a52aacd0cd37c4d1644ccd2955617c4bd166f20a8f61a8445845dad2223d86bd07545a965f8750e6a737abe16ad)
(k 9 13 0x2cc4c6528a850cc45094b257b830c5498a4af738a4c262929845b1fe2aab0848912964a7707bc954a934b4e2bb044cc62afd2124a4fa4848bcb4449562d5273f13f5a96645d5622a7d51d254223c4fe12771ee2ab2d112a19faac438fe579093bacc96a92a35682f53b84cbd171098a909b2856966558cd49c25133f0b2cfd4755884ced4623aa52bacd2ba7d49bde630b0fa19d2d52a120b635cedfe21ea544caf0f989a1244caf8794b07d84a4b3b7fc55260a152656fd1571312b4997b093fc95abd4e2069da943f68eaf16643d25499571318252a2a2925eab44ee9a7da3c24515254b496bf68eff5885aa2f1311d9993b07b9dd351d5a92d8ba94978a19ed2f5aa2eaf0995e95e4bd0f4984ed474c87b4790f499f49da556244d030f73b15aa529a4ee5a56a1d130985824cfa96c4c20487568a6a2b4940cfb0907d43d2607d3ca130f9d9432674f8186b1f31796a941f65e818424b5a69f4ad9d8a396bfd7719)))))
(br 129
(br 98
(br 132
(k 9 15 0xab2cc609a29b1a4558ab2dc9f4da2439ac428e469108f1de561ac9b4f8bf48a9447d07949079a8a3c7e0a7c882c8cff24682aae4a16652957233d48ba47010ab94c4c9498228d05919f31f0bb978bb26e467f91f55c96ba7d0978fa0e8ca6a167497a92f0d6f7928559ae262471f41c7a8f98fa8c27d764d89ac1d2b55bdc7c947949458bc4c9989b9b94995c16da2cc5292f3fd3659c94584ea5b8ab2cda2828b30914e6469b2ac59aee4b1f129929822ec4fa6e9b7c895d1d1759c4eba8d02acb789d5652166f547c4e567138287bcec9dacc1ed22129aea245fa454abb152488f73fc8395f4bd537cadcf29b246414f7398f70f7aea254a1e536ab92826cda2ada2a513b26e6e4be56146559dc8325e345ee9b8fc8c5b8792a5361c557070de23eab8997e58ace8aad1222ec2ee3e95a0ca2a3280a6e4644df25944889b9bcd44aa6f4583af44ad0624aa55f82be6f0b16f4759820c2bc9b5ba56c21054d9661ecee42d4637a48bb2ae4b1f9193b2cc919222dd5a9b089d555aab0a92554a4d89544c4b97e7148aee0f2d)
(k 9 15 0x156a53fc0d69325abb2ad4b13216419193057e06b4997655a96262ae0ef51fe47d132263597ebb1132f97eab528ff42cbb7a984598f91667cd155e15b3b276b3044d125fd35fe2fe76bb0d64a912ab5287baed2248cf912b83ca482957270af948bb97c4c2ccbf24576ff37c9423d4a3fd1315ef9358a51333de9af51472969a2bc44a95f3139d91f0d6f58591916e4690b37bd446abc51e761be16a559844a8cf51ea89a0e9120e1bd662047f13e37a257ea55d86b464bf0d70720e4b8fe4651a44c8387f1ee969be26ad44a9417d1344844c4c94c1cdef5559371720e2acc1939fe41d4d23283d4429642f726a8cb05ea1fe55b062614a4ad01579ec899363d5135d95e9f0793e6422ab3b4d45d8f651d3632ff14d8c91f44df244e0aaba785fa2644df26b06b8c8c10c64fbe6273b1eb0b2762bcf585acc465fe1674917f297a8529bc9f89aec234ae0f230546a50834de32839077aa268d318912253e9b14f2fe328fa0e4652929e5fd24bd7a9191365991f7c91260ce444ca626ab8b9230932acf3293e49495e7bcec49957270de5587cd75261564ad0749ca55e2ac97a4d821397cc5def1314d48cf229b1344a3215a9b7cbfe4a7d0a33dd5a45c2de469b25223e9b919ec1ee472b1078b9f225646ab0837b923488569ee32182932ac829ee7b9589383ced5e12d2b54ab325652883cb5229315a2555eab938a32eca68ad52a6c1f31f4dadc2ee5a51d5e2ed477c8fd0bf6095f4d4b65e304b382a4c20a7c9e4c13e8a6ca4c14b54a126c13e4a557aae2653495a3f0b484858bb8b8a4c5d13a6a0f2d22617e8999cafa685fa274d1135dc1e5b297a891a9a7929aa92565693b7e895a0e9b19151959665d87b92252d348d2661edeead4dc95fed1))
(br 104
(br 93
(k 8 14 0x232ff3d47aa33092021ee913d47aa1c4065e7ba6e861872f1eea8936ff9587fa6484ad57e4bcff152559ac7d10e5b899379563dd7f4389d341f4ff0f7545fe9b2124d9868f958771222dd1f093fc4bca331909475015ba6e3f232865fa3210e4dab411a9b92bfe3e26c9115647cff4da34991434393648ab626f90ab2de5a3e8a6a34a6ab4548bf5589544d6f2d1567d848ab276b716f177a92f0b756a3d87072468ba76898a312942d1a49aa5ea4d90b0a97a8bf89c5d0e11a829edfeb3)
(k 9 15 0x1254648c8bf4bdeb4323b2b0a1a6d2b97c4c20d69122f99d95d1137cc1497b0d3623caf2fc46d742fcaf89d3657370bf32556091324d72d9d897a36570707b598969fa8eadc7ea3aff1fa849fef92122563b234d9231234891364cb491992fd16e648a3256471d559053fc52e4b1d1ea7f8fd3aa5626c1566b548259b537251123ac4e3ac125f0724a2ae12494fd899fef949c7c2fc8e92f94d0c4997e4dcddea4bcff0c12966e8f26e7facc9b86b52982bf1fe3fc8f918bf609d426e5e4757e899593725a17e9326e3ac10ab84a3a23a9b3ac8c96864922569132d849fef98fc2c15355c4e0e8b90b48eba112c12265faac898bf60acc5f96617f174bcd6a5156137174bd0b4388ba1626e5ea535835a6c9bc2d467da692742441d8644d6e0b3559367f22659a0e6b8b89b97d142269b84879425133f8a1a9e8489b89c5c4dcbcd74d568a0aac9b15e51986305372f0b39cc2d237e89b2fc47a9e8997e14a5ba6e5f4d028d129b8fc8c1564dc7c85afe660d69b97851a3e8609525e6b5797e932ac9b49e56c105bca52b48e3e4ae4eb38ec0450cbf9286b838579fe6b8f8c12948d12f84a7620dfea9958bf15e3fd526b8985fcae160bf89ced0b51835c4d8648c50e4b4d0f549492b0d4a305235787fc947fc4c46c7d6f390932954d978af2fe161136923490d35fe15c3dbfe472b1252dc92bfdf216c7f52a46ad25e8b90991c0536f7))
(br 122
(br 89
(k 7 12 0x89b2489c2464a7695c1c89a4a84844cfaab0faff0b7a59571744c7c9d856c264e0feab8b8952dc95bfc4a4c255c5e3e4ad131191867655c5c9d96e6686f1855b092262acfe7da3ac49d84ad1fa89f5257f94f11211f4726a92d469e8702a66a92d469e6f8baec43d1f49e825b91d4268e618226862c489a0aacbb23e2fcaf35929184ff4b8bc0452e3e297351923c95f29a19430ada4a032712b1f849870b)
(k 9 16 0xb12fc4191e45cff4d8859f464c5d7f512524d85dc5d0b5fc245d8b12ed0b186a13b885a4c809267baac9984b90f17a1aed7e1175d91945c9797f2922616204a11e537809ee7d4d8bb129a19dc424af3de266b07bc4d5644d86a11264a50b61a3c27c8f8b9fe2b55d225ee2173726ef761a6c24e521371780917252999f44a62f435d93725343859371372517656d0deebfb4a94859ee5d90b6188ccad43418c32ac3baec808ff5d9ee6b1861fd013dd5615687a946f2dcff5da26262026b3dc2946fa1c2c42cde3dd135baec858f22ed0b44b0d1e4050b09361a9444e664dd2b44e5225e9330c61cacab80861cde1689508bb10944e5e28e2f011fe2be6f0b26e449134dd4af712f9492f8094b7b90b3fe5632445ea223e130112f52c2c9793ef79bb0d3614649c2c5895abb1226496226e028591750ca79f5764dc89a6e26e4a7d2168f0715dd0deea55fd34558bd4947d4984dd868f85889a571d7b91725e9311ec31872b2568baac30d1f0b8083ac2c4cdfe3de7642616930b1438939bd261bd0a3eaad7e3dc85a5e47d2f49c047f95664a249b9377b8284bd3591d44cbe02c34db047ba5617b01284d661844bdd0115e5ea4c0d6ad3c92e7bb0d3613624aa117abf9da4c1073b5dadc294fe0e2912557e1254daa71f2bc3595abf3e8a1035dae4ead37aac26c8f5682f5272b50b0e5204892abf64ac4334bd16e544fead2669aafd562967f27c668f24487935b0d370112e4191e27cc34d8ad26ab112ac90973e89dd44fea55faee2f07))
(br 128
(k 9 14 0x1371742c1772f42cee4bca1c5cd625685b0d1e42c55cff171862de132f4da94212a55590926cbb5b8f72ec379ad862ec6196e9b97890aac5063e2da4b3f8790c33ca04d69b11ebb8bc1c9ba3e2ec84a6e5e23c358fe9b8b8c32dc5d8c32dd372f06b6199b178384191e4db342ae3e2ed1e29e8f1ee97c7d370991c9412f85cac359ef0712f48d374f618c94a51904da16c39592511f17a1d8c4da334f6685d92f35c1c669177b8759790b26e83c5c6490740cbcd63dc31cbe869b0b750d761ef1716f2f19a7bc8d362cf3785a3e1211eb71062bd42a18bb47c5ca1cbe274d08f9dc6b2568f0b6509923c9329b5292f11e97d0d2b25e579ef13a692b083a8855ade824bd414dc7e471d1764d88fa94c10cda9c1c93a3f1d5589585295e5ac750935a4c9a8a57eaec8e8c15a89f2d29384a6e5e0af35a94c123e359134260eab14d849222b44fc1d9a10ea79ad4abb0a11ad4a0d647a94c122666a1307258425129951a6e2e47445dfa8ea942262f4d11f8eb043354a60937a6c2616bf2baa699a47ca0c9c848ff4755913335254256e2330f44d272266d256fd0fead09b3e8f25083fcdd2743d12cd61823d872b0fe5faac4c9562ad6f1f8e88395e5726aa099a2ae131f1864d879425567f19a84aee4649c48e3f1d056a1cbf14394b355eb5256564cd9bb0c294ad2c4bfa68af2fd9a938ad2871d8fc261626ca2a3b4b11342e8e136a344ccda1889ce451cd6976d0fe26d0b19abb478878f97f57066d0d565d85712a519ac559fc9ba5d062eb3)
(k 9 13 0xc943c2bd0f9d892cad86931095b855b36468bc7c4244ab36468baec425562dc47e122649166aad6226ccd2122cd9a7b226485135289197c7f66aac8989992f4ee4a612d59a4bc998ba29acd30a3d1f84adc978a4ca53344c92a932f47b0d762420de5b95729a2ad496a9a55c243592f4db0c2469d91148cea9f4d891a767f26d562ec6b25e9b6194b4bc4d9073b5bc95eead093aac50a4a93948fd1820ada1c95f2ab07cd4d129b8f91716aff1335752d4264a14aab56d0cfd5d8bb09f0bb52a87170faa1bfe4a9b7b87d4241f5771713b44d2627d174d888ccd1755a842957633496c4caac252755ab41ee94ced261ee8499b350ad8fc9d560cd9dcd57647c2ac50a7e76f71638b9299daed37258384d95717136ff1fe1827ca0f3b94a4c7f883cecff498b330456c1d56b123e7f8892aca324e1e16226d12958e8872c4ab28d5b0b11fa987913e1f527079d884c7e164244cd3584a267d018d12814ca6c1bd3228d12cd08121ce2424fa1254d98c35a7caba1c6f44a962e4ac9dd451f7faee32bf)))))
(br 123
(br 137
(br 98
(k 9 16 0x92a5b171127c87aa94f913e892fe2e0ad3455f4d15abd91a2c344ad3d4fa0faa7994ad3d51e2b4f54197e1ea1f512569a28713e449ea21d5a8f1127a9a21126d1129f56a0c4fafcb627c438d10b6894f97c2253e8f0914fafd1615eb71069ba7c41bfcd73b17e1eaaf9c8af3fc579bcbf56c2c0fead15b112b25288f9c883a2e229f2de7627f4d2762a57a5a49ca369a9f91898a34bd246ad05b2bd1a16d5b250a3ab84f96eb72d12317af929542284bd438f948c46a044fa94b75d24296a22f515a5e87ca3cbf2591a919395288d1f2ad14646ce5015bd362e2bcbf15e4fe72b702966f0947a1e16485254b410ed154925535f2ad2d2234cf2b2d3017fa6c11af94389f1fe871a2449fe102d14d8449bd4b2d2d9094c41f445a3677152634d109346162dca58b9ff2d34891db4ad09121d1b252122476d8bcb6224e52b15d52c845b94a2dc6f296167fcb5ea4b507454f90379f51e20537235eaec5ba6224a5d1bc7aadd1205b2be129c9eb5d53525609090af3594f395288b20c83a9c18c53a68b69b919232476d2669cbd42255b2520f2d88923485314543e84da84af46c9492a634d24a4451214b2550ab5f22bc3791145afe16ab)
(br 104
(k 8 12 0x1314a4499473b0a152c5c143574fc8c1ea892864a8a819cee46ce4ad98bfc52e2e9481be2e6b518919ff2b1fe91ab53628cc324d170ee8fc8c33bfd76a92762b446a9c7f917262ffa59ac202649dd4a1fe771fe6b56a2d8615a8730d2315b1724a7a95a80bfd3625b2323e9da1c969eac324d7743057a0d16535292971708d8b94ba6bfc9d8de13f172bd06a3358a31262342fcb506a92ba45d297a92996a54ad5d8f510a57a7e9dd34b48ff46d2c9d89f2be2e4ec50a4298a35fe831fe57a3f234dadc15e2ed7f2915a5289315f23294fb2112352dfe132bb12b3ea4d7f31a685d8bf95d342fd265185fa4e5624d767d1365189b28d42ad8a844942498569fd361bd773f1364994d1931541cd6af1925dafe5b0b)
(k 9 15 0x88a4648d6e9b0710d6b7459234db0c1ad6eab18698c2c8b8b6458c35d83588b9ff454588b22e949acfec3246bb568618992f54d4fc8c5288f2bd4717146569422474da1bfd361aca10915eaec91a6c8f88eccd42ab5bc0424d761f43e8bb476d288a4c8a9129f2222ed0152a871724a8f8f9525424ad01296a6c7662a1bfd3623c2265aa30f950aac4a4fa41e5a23c519f55a25a8acacad50d24348a7294ee176a512d364b5472771d5197f112488faa341d561924892a6d0c9a1b34a3a2a4ae9a7d11e4eca6d4d471d49cc616bf25227d3f61889252a58b880b0450a25fe14d4ed3f7fa2f2514a7fcb40debb1869b2ad131d0c383ca49d9fe26cbb8b88ea6c3fe5a949ac968898ea52a161ded522966b1061b437a251ebb2ac9c98223a7fce52961844c5d56a129645e7e23d164fd869b5b88b9fe3fd5a3fd466b08ba52a525252912a161a2c5b9860a537b0e5223e2e5faec5b9864e5017f852aed018ba6e8608f95c2417645ac54a30e0e1434593650cfcff212458de8f44cb423cb4c5cab5282ae675907550ce58214f4d0fa4794255ce5131d15752c35d4d431534d5293383ca616f5)))
(br 133
(k 8 13 0x1239fa5e5f95e12362d35fe9b0a7988a725a3ea3e121828a9f55e7f88a9f47f95e52d344ed4b2d5fa4c68891ab4d1578a6a5a4ac96b25a29313324d7e0ae5aa855a9b9885fcc59a4bc57d1450cc4536421f4ad94a5a4dc5f29e62d161c1c9a90f988a330e3a4a414f1d498adced47315f81c5a32926251c5c5682fb0c5db46520a594ab4bb8ba6c9a8a398a5a0f649a6cc916252aec51ab652bfa1856a1c2b50f3315e252af379093449b43a8c3265226e3a9312956a3a19329152409421d54d44c754ec39b85692b0f21e8f091224dea70a51a25b1ece699a6c29e1eab11e1f5362bda230442cfc1a48925f293e8609d50f478d74d53a4e5629cc313f498bf26cab9992b0af96b24bb68853b2497a7ead61ca60ef5)
(k 9 14 0x14e730958494ea51093babcb1a6c3163e5391f4dc042f61226d9a4ec66a127326d5a20256a949b12a2b52d38c258b0714e4d8a92b49b2927ca9dfe0fa8f20cb1956770c62da6e120ee9b05b9cd1e5383da35fe11b0513f090b6ff4dc7da2109a1af4629a2316c618a56a0dfe27c5ba8c774dc7e021255693b62a9429a3e85ba3ce749568ad0d2a92dc9f689454b49697b35628bd27d3709088d255acd83855ab42b612668bd7f8934dc04919154984f90e91c7d2d11511b2f4d952938489309398a471f7fb44286892962e7f90741447907173fd1a20e82b441bd1252c5c6887b20d4eff5489327d17126ff4dbd447c8797f3b5283da5e7310e55a0c27e764b44fc7cbd39937238494720c22507177a85ea9c53c8c348892a50f1edea837fb1656bb212508af28441543379185da9c3f9fe9ba18a1ab422f4b2ee86a726e295423057a3fcbd286469b808a910f989562234f359170a1549131dada9c8ba3a22e88ab501a19052031d4466e9b7a84a4de87a9c2f54220d5a8b0de4f841ab65e6b21e5693553aac4bd5a25f2180a6c5d93622cab14997aec9b56880a2cbb68c8e0ec3)))
(br 133
(br 95
(k 8 13 0x223073d41e52d439171312d3a85aa1e261924b4bd90a23073d45ec0423ac1b4a231399a6c4d94a3d84a9ee7643ca6c044650184ab43daed0e08c9ee7621e3ebb27621c7b8f91944e5a894cacc648995d8ea8098a40489ccc44d1f4c4ea5ea9c8ca0309b293323280c24ba04acee1219cbb4cc648fc044cc4d12a314248889a02849a291449134656a424b53442b7098cc3c344e24b626910e24a8cd1faee76304892330f16a68aec38a269129b014385896a6d0da592665aa12915e85d85da26273108e5a94d4ad1d2c977191222263ad11075357a47e3b014c86291398a02475a28911d9891d68a0299089538969a6664c51568d2441c3ec4e6268be4ea93)
(k 9 14 0x1214c5492764caecc91320fb49133313a94b538a72644daf5115d94d2656617a4cd14979235ed2490a321bcd64659b4d61ab44393257887265422a69b28e3e2bd1f2f63a0af6194713090a2c7761c1c619092657a28d5e265429ba6857ab4cd1098fc7451836c7eba568919624c52351c7e3a9915a30d42464ad18313518a166d344d89b3049751881265864e50f16c9727e89b0526bd5392b112b523f092bb3508f8af47cfb5d9a8abc8e3a990792843cab43ca664248d462b49ca859b4d59c042974328ca5c4d3625c4ac3d6615b0729689a6e6644c4490744d1aad2ca9c8a51e4a3808511642a626bb44a6c2b59ab3096a731341d5a29b2d15a54c75367520e5690128c8ca73134daf5864e53315244e7230e332f226a32728cb344a9460d74988851a26898e89528c556568fb3422d1260c4e727508b8994619a972329cb052625c93146812728d61af54ef50519be2626c37a4e0e13f305eb494c47c9fb21075498c151d345d94649af54e2f45d95a9b12ab329c2cd0e5ec045194e48d36598a348e5b1f84b149194323a4cc8d364c5194752623a7729c4c51d4d8fd1331d49c7c49c1e9603bc7d0729dfa0af404d70729e9a93035d360e12246d354ec304052661d36328a9151019aa654d91a6e5e2465354f2b0a549c7c4c845b0c488fa3a93293a6c1c234f243a7629c3cc0532b3908498bb3e95b152424aca5aee621264d9673f0fa7aa2c91abe72fd08b1ea50a6c939c953296774cc74276af90852c851d2f33913960cc6960f29b1428b91d3626d1))
(br 93
(br 137
(k 8 12 0xf53449fa6365222689ea8925a7ac7c5f95a68c541e547010bd5691f4cd3f4b5ea4bd0719da2a927e8f8bd4048fbd55a4c498a4cf51f31f68adc4c57e22d2d7a9311267aa2da2fd088afcf5458a7344b39f8d11a2932f52d8a8d12aeb32725367ef525e9ca7ebd80c6452849a06322b48d7c82d8de41bf552222912226911a535031911af91360de8d499ea88a24aba5ea695a5eaa67e14d1f4a3235272529a5ec845697a24e9b193c8a527ca3232488a53c9125313e528a9a991a1e491519be5ac5)
(k 9 14 0x909154854ebd8082a6421532119212a46d455305ada9dea18b011361e58af55f9053348aaf45bab4416a22ba8920ac920aa998bd44251582a96137054b92112f0546b447ca12424d13d5214d87d29ca920b090aa84be506c529204c9b663514252d4d88acb4a344456c258abf8f89aaf43359252d5244454c15214dbd43ca0a4b48354883234a4c4441af56ead1353e95a494a5a0b1f4851ad125a3c9093e5054852ec51ea3d6d2889694466a0f649c258abf83ccc518a75e9a231497946a7808d111a96a02b33145254d4d60214e6362af60e0e2a4a3446acc4d92a27d9a26d4620c9b272bd568a359c04465094a89b29e5e425498288285b5ba0c3dacd46c505ba6d2a978a891aa719246a6c46ace0ad18fc8c0b5a6cec59cb511a88b1d4c5aa4cb38f834a0c88ccc7ea4c58e92127250d22352688a56a2b323ead83826d7e59d440dabfa88a92ce9293090a0b3398873838829ee4626487598ada247eafd072cd271f688950544cf3141aa420e3230d52ad1334aa0a07b46b248fa259aa72a60f32115f3ac166654c83d2ea29b089469521e52d8f8255fa54ac44a91acda8acdea3d51f2f429d7a4d4a9d163e0f68329cb37ac642457a12fa5c7c90a96bd242a5bd6a69b8085293ebf1224aa9c4d94d2f54f5314e4457e0bd4fc152129ccc2d8bd53c8c5e83c9343caf55a21c349ed52831061f5093453624488a24a55fa4c4265a47d1120f2d5f9192a47a90e79908469e421d2aa982acd8b2b))
(br 97
(k 8 12 0xd6bd054aa3492860a41d13524a135b4433454c14f628d36242a925e56e0a83d444be3a2160a89b04d6f5045c4d5a20b0714e2bd4b358c923a9315a8ea8536147a4974a59ad171368c541fd66284bd4d89b53816e8335a8435a9c284f52f65e41ca12f483bd60a2f4f515a79908a7af4f551a6e6629c4e531a596e8c9ac294b3132ad3f87aab56e17a7ace6328b272989424e531a587a95b394ccf22848caf4a5bd51629a932849cbd4bd60a6e260d6d129ccd09135ab453af4044902a5a6c64d6a12969b14d8c8af17a66a9cb3284509433ba4ead38822c999e55aa120a90a26bd079828a5a59dd37491422843cab43c87aa58c89720b3315a5294e294ef4b29652cee794dbd65701)
(k 9 15 0x11f12d22dfabf0a7458d65bc045f94e1a4af1f44f97c448fabf9d84fa0c306669894f96d2cd6c5222688bd222c15f9557a860bd4234fd9ca3ad11f23e55e60a9c1a2fd7c9d41931d60a5a3f51d6884f8a71f592c17aa263e484c920c49533508a9a263a22592bf0fa5684c9525b4863a0752055ea764b462a2d4579ea50c746090e7d15e50ab48c8b723e50ab4f20d149adc4c96aa19f93907d5e8a72d5277d17aa107968add820d6a12329caf44fe422dcad2f672f545d4c1433f418689d49fa9e4614e5ac1c499b43469aa50c649b069677286448d632457a644caf4448fac153a8e021f34b12b8c93f98a435b23251c0451a233329a5ed3f4cd554ae5a2467956c948aa3e808ad2bed23e46095e99cad1a18287519f4429193e55e22a99a7f4d489254cd2b54842a7d82a72660f2a12bd5a4fd4b4ce56085a6c6602d162a6c324d18f90f628952642c47b2deb68b20a9b80889127152c441b142bd3b419ac325123262a6292380a6c47468a330f0b768b243e6868c95ead8a9394c45bc8e028b8991912e53a32f52a44a99a3d8d116cbf1ea83a0d2641c26c4cbf4b26495abf20ecd44856c1c20c4bb25fa54bd5631f0bf0d23eac487276438792a64256c8fd8e0a7b4189526c8d24c9da9a84a0a7b17b4992a1e4af46d1c29e3225a9520a8d8493b416931f2c97b1ec9d95e7ad6c2133b3dc7d5ac524224e0a568936692520b454d44da334d509174d49099b4d18b05a485f962994144d4e24258b630998e94182c9e3e334ad22e29cf719125345269b0f2c57ac0656b3))))))))
(br 121
(br 95
(br 104
(br 93
(k 8 15 0x7dc5c22f2d2764a0917ccb49d3f52a3f54f1f20645e027d91729c7ea5e3e25ca72024b94f1f1f628cfb8f88181c5d371d13f43a2e1029b7b8753245391d4c5126f0b6811ee910de264f63dcb67d1669f896cfe162752d629fa878f8f7091559373f25b1713651d32b33487ea542aa744647f3f52a3f53a7d040a76167ea44ee24a98a433f0fa6287e9de3f571824e966484c59fd1c9f89d315224fd213ec1c1f6160fa9f23e98cfd36f749c4c3e8576267d0ef1d276761227721c3ea5c1f626f71332453b074991d41d190a1a75ee83c96061564d9469524a1ee9b51a7483a263164a9196c2425c99598fd23afb09759cf63e26c8c84bc650931a742327d26a9d8392e9f23e464c5a38612373d9dacd2613659c949dc6606ff)
(br 81
(k 9 14 0x47d0129e24d130b1263e4a3c3dfa8587c99d176293b315ee25b1725af72368789ec7df2fd22ec548c4c7d8fa22f013ec7d3f89d406323ed131f689a461617b0f1358c8a39ef45899f44987b98a458b0910f8f9ee2768fc76023dd1f277012067b88bc760240d018fd44fe47440513aba6e4763e932668f86baba763225a43d2d3bd1c8188da4c7f3bcdc40e9a8e8891fd6344e5b173de1644c8f8f789884cdcf792d7447cf79d889c7d030f9225ef3b92a7426f199da274d2327da268f90b40e6e44e2e44def2d62a94809f63ec3ba0646c9bc0c52d5b35c5e027dd44fe29c56d338ba6e53a7632405fa14e448fe9b9ee771fa3e57a2971396c5c1132f80a6f038581ed2229d371ee8bc4cc942cc41f53af909bc0d2d4790324b2d48a944b452c0e4a4b6268962b0c40e024b94e40c80a5c8e8409b4852f49d98a9e3e4cd672264049d3143da24408c94d512578dacc4651b42d864cd0b84c0e6e24a23b2f23b3780c6c8ca6294a3e0c5a6cbc2f6b68fcd6035718252a028fa63338b90912a53a031f23e4ee62495314b58b1309da964a8fc0ca2a6a8fa4a5144094b2d8989d534275032d98c5dee9b)
(br 75
(k 8 13 0x1214b47b11d7fc7c424ff9989347e06424ff7bcacfb11d424c3ad9039d9f621e8bcc447e031d2022d5f70930ea27f07fcce123fd097b87d2769d0bd848f733186f78391d292ff8f9174751f21247e672b23b3b80899a369318684a744267f017dcd45352d4754a849fe14d23693529b461af602071266839da94294871ce670911b8fbfcada8e99b0d3a47439c248dbfc4ad1b5091b5eb0d4f1923e24e02256a740586236a71354f5318dc7dfefd212819033fd0914b193ee66266bd538ff1038e9fe9d0ff9ea9e3e2f4819fe8b9ac9d97a81a3c4293a5eacc8ba7efb13f7dc7e0245cff42447c049ec7dee9b)
(k 9 16 0x47d0b24a7dc2507131b4c5c2f53e44d562943f50147d3f375988510b371425e90b4f14a894d84d632771ff1f1574729c7e93717398899dd1f0fd89d1ca707ca853661861a2489be50959cdc212bd809f7173fc6c16e765e84c58a859f64951e53a84859f6bd6191f186528a58f8a530e16670fb529867f598c32264a4bb5707f61922bd23a89c7d570f1fe5589b30d099f92b49537425f21174dc2492a3eff07f8b90b2b27f9bb0d6653c8f93c84a9e7f0b320c9b9b99c80a3226e4a872769b8ff0d69dca64a4ee028f9dd4a1cc7f232c30c54886b24aab998ff0983c0c4b5252773510392a5ac510325c2d4a2769289da367f9a93144e16a54989f22e6b09f62c6d0b61850a133120640a244089644e7a44d09b4be44d52d496124d52d205f22069da6aa6a5a4b44a9536f72628e8a58f8ab26e2e47c52d1d1723ea71562aca784844acca745d3623e9b9567745d4a7f8d826566559f43d87f599568713a2763aa5879174248fbfc4de324ccc5968778ea960642449bfc3690a8f889cf5429b1293e9094a69a1f446d268fa766aa57bb044fd178e9253ee1214a294feb30ff9e8892128f87b599fe6e1fe2e9b1fe4266e9311f27d363f91f39a9e36474a508352c2c5ea7427cf6a7878206127f90e9d1197fa4c12643a76324748785a9447dfe1013f91d4493aa58b921465093fc7f43a6e0642c42d267d1263d8fb09126424f6ff0fa4a69a10649d0e4a9aa9489a4a24b0321289a4cbd2590928b0144c4ed124789340e8650c96d21296093f46d13139ea6deeb5))))
(br 140
(br 87
(k 9 14 0x1ff2d3f4a725ca29fe4f54e51e4b071265392e51447eaf1d23f2d14efd60cac8f91f3fd8247d2e16a5dcee0f0302052f84d9c8fcac95a9e2a0fab5216c342495bfc81c3c5396b1f4b8c3424b521e1c56b3514e275861f56b212768fc0e0ebd16a46c5ad5e264d41f52685ad4c309d2ee6b4f1479494f9aa5ea787885896a269949577474bc5acee0e264b58fbe4309259e890a3695d1d3a28f0910325628abcec9aa43475d825d1ca7c2c12a92d1e6ac50fa84a4a9329e51e4abb879213f449a55010956293a4d49d10e954cd3c9e820e7a814ead63e5152126b092772515a3ead490840ced6a9d13b51e4ac51fe4d6124ec3489d388fa484c34792aee0eb305ed2c2565297a6b57808bd20562514b325497a5a9aaf459936816285595795c042f556b126a96a5655b168e2a2abc742ccc12058a2ad63458f87ca0c7352c28d029b53935096a6b4b8e85eb14b1a29742cc8328d02b504aca68a28d0f9ad3e164d44092a255821849d55d664b5f34f07ca75023e47eb04308faa54a9cd7717)
(br 93
(k 8 13 0x1b45aa4a7d0fb5296a6947c47cfa96a76ff23a849fe83893878ff22a83cec1c54b0f8f93b29e7d96b1f109212b59d88fad636ff0b52949d388fb277094aa4b0f59cd4839074c84aa64a721f3b52907898a720f250b58f92549a7c25b479296ab37fc8455cee4984989996c1c4c89d53c7d3624b3b24aad3f483a9e929f72d52be43e94a8489d13a9b28a4d4fdaba671d26aff8f8870954ba661d6ae9b24a55c957ca943aa3e0e2b31b46289a38a054ba8bfe5b17030ccc5353ab5838770974dc7c1de9e4d48125537178e8b390f3303e93a9b1028799c1e120b39ed3c9ec7dff03)
(br 81
(k 8 14 0x30c9bc244ee2aff11b8596a316128f889236c57facc424c33b84da9cc51e49d22a4052f09b38618fb1507da254b1f09d529870109d5298629582c54f846e130b1371f21647c85a3e8923ec552c3c4049d316768dbfd673504c57aa74d83ca4c3ea754a20298a6e87af58647c9da970129c53a6dff2126e1131f28e8fbec448894e95a96ced4a14e7d2af2f10b5a94f3789853a162f58b3761be4999864edfe12e9b3fe3e4050b3146294d26ca585c243e4a5628812f616c323eff9bc0cab853e065ec2cc51032f60273848fb7f88525c2752da3be409d40d6eae818c51030b96a258615a8120615a6bab93355e3e2050f13e16891f299a3e52d4f8186baba744a9823f49d0ee34cb512c55294f14e406b63fd318fd5c4a896a2444b049d40884a05315eccd3717)
(k 9 15 0x1fe9f2127fcac7fc84f909bb0d3e47d662cc61936bd9587f94a9f23eb39091326cc37c99c848a761899a6e8f96c4994efb4f91f07dc7d4a6199d661f492bfc92a945eb0e422ae499f45393ea79f6a510e4794e5eb0df24a498a6aa3aac39af62f0f10b849fe1364193c8719c85884a4c8ba9f0ba69dd4a424c345c30e6e6721e9da1216dfe775989bb0df230c8089b186670983c0c29d7a12b4d62a29b2b4d54a7cd5c47c7ea854a7ccdd3e2f452c2d1f5987b4d461af450912b30a15290b2f586f909326aa14f9155e8c37c9ce1e274c329b0926620e16424529f29d4dc5c4e89d6194d45e1247dfe87099a76761373384c1e06b50a77f895424ff959f213a62a94b3157170933e94af98783596b3741c26e2f1d14d9ba160ab399371725b0799c24475358fbfe06c12123e4f62945ec2426ea15eb0e1623e9d24cb1a9c61c5c2f586f97d88fad47d8a74dcc45392b26ab35a92b0b3a3cd5f6ff26e59887ace6a95c244053e599010fa50a9d7ac38d8c326c8494a22eb114ea54da54214938489d0508fa613ee6a90a4d4a61a7c45ce61095893a53a05361f4476022053a53a8586bd998b54cc8f8a1a669b8bc745a8b58fbfc4ecd62c53646d2b20f3b809671371785c244ae0226e6617b3785b0e0697))))
(br 128
(br 129
(k 8 13 0x12109d83c94839071176291785ab425e3e47d4f8bbf68aaf2161dd4a2cf0b4b862c6d0b9b91b7b8fd42d3714b4f8b89b83b0c9292125264c94b6947174d96747c2d6533708fd165317858167599bc6d212531f0b3254c929aa2a9653177eb344c8a5618c33b89aad4c34b851a649712b42d32778f89fa5e99a246089b9f94a991fa42d4b298b879224991833511e12e60cf5428fa6def1d125478a525c92c1cd64dd660bda888966c5c4ba2e2a32b7bc743588f7b95111f4d13b552546d8393b4dd67254d841ca5276aa274bd59c5c8393759c966a0568da91a29338ea6b17859350f7529660da3f9229d83c958b09)
(br 94
(k 8 12 0xf730c26d02a314618aa38d8c37ba448d9ee46dfacd06196b154089dc5522af0fb25cb38d8cd30cff908c33fc338ff8da8e624cc7b95f179a89b3345192e57a9c46d4627f1f46d2efb1318d8fd4d642c3ac9a45184ee7e7f25cf728d2246cf722e7ba8d3622a90a2ea30ff1b1159abdd863f44d4f73f26b0711fa89359dc54ac9022b32b4d4acc851d49acd5e992628d885819547314da062e2042049a9b08f4fd22c58a8ab9157b9518b8b39fa6c9fc2e3a18697136a311e59abc7b92e5a88f2cd5e4542be164dc5d46810c59da466b09)
(k 9 13 0x136970f74da8c6289d3353628c25d469b50d5c28e9a14abb216a3568519429b66d244b84dc54a51369d51889cfc294f2ad4749291d3fea29d2669fb3576314a314a62aec4749d51a6def1f23e274a34d91d8598a19284a766aaf14e4ca7e4f4989fe9d0f74cc766a41c5d95e9929e1623e737e88e99afd13a7eb14529364253a2129d62bdc7d8fd26d4e9711d9a9098598a29c997eabe5623e3355e27f1f2be3b0b0c95193ac51fe4253a8ecd48e8ab66819b4794a6ac1578334afa2ca43f839a9cd244d254afd8ba548ea7a4f5176099a1425a99b3d7b9761226d13b096293747c970cd30e5e8fc84474cd3794b177e89d3f43b90a50c748a9312863a3ec998fd644f62a45d1f7ed2425ca3368a31ef3b8e8a317651ced3b099aa7c4d89b8f8fd6696a26ca51824256b3713150c5cfe42c5aa129b084a05362d6167db34858c30f2ff212813253630c49b35fb1b4b8424b5a4c6c0af574d98aff14a669374d8c51324d56a9babc7c6687fd26361ff3514ac506f989358fa6eaf175191719a44d09495273f26a9092516d4d64a6983cec3fcad3f50e2744ca8cfb4d9491172d6af3515a8ecfc4c96b3b529494ed4116aab89ba0cfd9b1f5d890a97072121fe4b3f24a8da42193258f8a2ca51f4952107b929fe0f7b1219da364952183866c94998fd942850a2949d388851c53242c7f40ad55eb3)))
(br 125
(k 9 14 0x9b314fd1367ea1647e6626cfd8da5c629fa4b8bb23f0f0958fa5c5d91f87a9c8a90987892c2577079aa7c3168e46d76334293159a90b335139faec3fccda3c6e3e0a1a4c5484987291294b449c967e3fc43a929ab363ebb8392905da1e167ecc462c945084e8fea1314e24a466c7d2a296931434719b1f92cd61eb31fa628b5539314244e98a53cd61e254c5212a72168a91562d254621ea71152f94e45692a12b44d9fa85a12954baf4296928a84d92b313363e518224c59fc4c25b0992c1c42c9b216919f89112b352172d66816cb543cfe271f5d929212c5092b16271f8d89acf413b513f824ce24aa74a1a8ebb142a713a13a9566c7e6a24ca113a66c7e173116d94843ca6264a5864bc4ecd612c587be447d9a47c448ff151422553659c2e621fc44e5aa4c2c969fe2f52d61b15460a18e89b1fe632903594e9b1fe63151257fb1636147250b63f9473104ec2e62bd879132a2cd0cd9aa6213a9b24b1309b2649d2264acd9fc7c4c90b495123350b5681feb681091a4bfd8a4c4ff4949aa16cd4a96326c4c616cd7ccb57717)
(br 131
(br 98
(k 7 12 0xbd3e513425570f09b959095e91f23e50c95f2f70999224ecff2584c0c1f2ab878f97ba06c122e1095293b3522e95c4c9a903255984967b2907f96c252a25a8ad649aa5b095e852e4a49626849fd0f12a5ed15f2af12d8484e94a692be4a0af4ee4ab39a87f1851f12a40abe2e14a4ec9452c7c84a4c8b94b5164aaf7c89dc944cd3b92c2606bb)
(k 9 15 0x15ea70af55a74f72ec8b925819f217b319a9fc2ec7ba84bd988bb284213334e8cd7b86b5dc0c4a966af92a6c5e9ee5d8aac855f0b24284a6a13695334bd9893312e57c2c66ca49d9fe27529668bd336633517b15508f72bcbb19a2a294c0e12455214a55e7f568b340c5a84aabca14e8f7102af2859a9b038abc98a76a14e84ee0657aec4ed42f766cd64b692129894247c84a2f317c909213258185997a94abc56a62f725290a62bb2122ee2e819fe862851522f1f050a044eacc9592abc1b64a4c5254a97af724a4489dc9566495f223e92896c7e2f6d4aaec5093f253451ef3b0bb1fd0236d464b034d89dc3c4952aaf24a49c0c4c5431524a98bdc4ee4a24a9398aec2f66226257a769d13b5d8957bb364a33543699a8618c32cd5ea105aacd175d9294848b9874957ab48b8a12f5862429329d175d9ef318592c334af928af3352a30d254c4cd5092122e4a509818bb90ab45d8bb4a859aeca17c97b310973dcbb9889d9fe9d059a4e7681aec81b349dabe4b35388cd12d4262e2be42ad176579030a525576b366c94285f25e8bb59cc4fe166af22e256522ec4a966af90ab45e8c34b9ee1f49512a99a4d773185984578af2ed664ac95abd7a12b29908cd8184b9eec37c8bd23e9fbe46684aaed5eb325e9d88166c0cfe1765aa429993392b3498b0c4f95e5dbfe6a30c27e7f5eccc47d214a88fa543face4aaf07d579423353727457be489a63214a8cd4f921226a15ebdc2d45167f255987d26a95908a7226a2c95f2bb2424ecc3102cd92c0d3629cc30cd5d91f4ac53c855e3366695050b0d2e25a25e42c37b8a72d4c357af4296af5a8af61ace173d))
(br 137
(k 9 15 0x1213e49089eb0421e7a9d7c96c4557a121a396d662ae2eaf1172d890af46696af93dbdc15a529ddf208156a4ca510e95598a52bd1f8b829c98a5309494eef9090a1e1eb31ee4a5211ef258f95f1738aec4a94e8b88fcdc3e4bd988bd9ea9e3647c7ca9d175182d67e53be5175d87cca451cb47c8c10afa0642f94acf427cf99d849be51e14a9fc5c5189d9ebe63e45e87251462d251a049f928146998aaf41f642f99ea8444942112c10b6bb4f89d0a34cc8419a891d455a74b656d47174a89fcf44e9a46693a9313aa17ccc5ee9b1494b496a433f8b898be428440a265b175182d67e90acc263092d67e4863ef92925266252e5b175d84a49ec85f21ec9328d7aad12129690be47c9f67a4243e6527da4a548e8bd8a8bd45e5a4f642a1212a38a790884aba930a3a29dca17c8a32852d8bcc5ef0b0ea4492d1662bdf32115e4b51551d254222457a4295121ab91b9bacc2bcbb9789917657a9e3ef99e8691762ed3e991465d91f14ea14ebe4598bb236a77ca2662fd0c15784ee1292a55ee19cc12ecaf4ac2af475795751d7651c51e133751d256627e8abdc7b93729cf751d245793751a1e455ef095e8a126e539fc538a13390930cb70f27a2866213652c7c31a864af714e2aca52848494e93879eec114a3dd0929cd22128749aec505291023ecf53a4f52a4ad1f4a4618fb3d439254ac87ace8e4ad4e1022948131c94a2883abcadeeaf2126191f3e87da394e274c146d099b89dc953127deea37c9090af92889294af96bdc929fa578750c28196aec4a61256e5a49452cb5ee494599f329a5a8e2ec5)
(k 7 10 0xfd3e54f1b1f2f71668b9f2bb0c9599f25ea8c948f98a8f9928b345c8790f3f57645d46f998a942ce0a7c8f98a851859a8e2af99288aaf42054a949931724a17655d25298bc0c94a82928a54d452b245295b298bace8aaf2362cd5e176b39e91740cbd0f21f512b35191717645d46b324a59c0d92ff)))))))
(br 97
(br 104
(k 9 17 0x12f1768d17651ab448bf43f88d5192e25dfa8512e42d46a12420febb8987f2344bcd44052e8151af462a668092b1f6bb1667db141757b019a8a7146c54054a9f0a1226bd629762ecfb4b91b11a9ec2c2753d8989d4391351a84518599f260cf626bd53c3c5097a8189aaf487a66c51335ec053e1570f539211073320aa70b38197b014b89fa428d2b42b49727cef2d11f0310f5390f4151e21e90cd53ebd5dc1c95936479218384494a9707f6092ebd808bd2330317a9f10a50aa58a30495a5c8dc4c52e4e6b5387da0e41d1e4b8839ad4ebd5dbfc1318292f84cb4a10de9bc0d3620c84a366f3fc5193aa1538a72b4c129f0318a8ba4225cc153af602146c11363f94f4fd76ad24294a4aa9098a9494a42a90d611a234a937d7cff9898aa7a687ca9e7a8514e5198251ca914e9d92a840df4d90af40c54daeca99f8a32a4a683bde521afa2e50cc59fa94fe0a926c6b3169aa54fcb6261ec5697a54a2c20c969bd524d52f53c2c14f431f52e87aee0ef7)
(br 98
(k 9 13 0x1f62f6267f17abb1525e8f950992a32022edf689850c04fb2022edf72f0897da8e6a40ca144c8992d7da8d4a9f0f9284bd899f609d28df2a12260857cc64fb51af54f0f1523ee1e4b426f3343d420d7334faf5162450f13d35a7e0627c4683cc3d1e4faf49793f035dc1c1fd6621f195ea0626c93a066b4151322682a9d522269f40c44d074788153af5760777da7c428fb4fc5c899133ee2abd14b9bc0d46ff0a18b853c557a4de060a392829552409fc9f96c5c5193a9e8a350be429e2a22c5f26c9f96af626136494ee9aaa4848a927e6abd045a7e4e92be42a49192c0e0ef70871fa8f0fd3ca16839594721f0b21d662cc87be4a35385ea9c49e2a52cac9390e82ace023dcbd1275ea571507bd349f05b9c88316e32818b8f754a948788b42c9e96c22cca16d5b4911622dfb2b9394b2968b16e2eb3045d1e528b8568819ec95ee4644590e1bc5b3fab43da9c879568f93be6261169aa069126a1ee53a0442d16a9a2845cd52b40d226f11a3e446af4a9a2aac7b9564947cca41c5ee3c90f355dc3e0eaf)
(k 9 15 0x20a972064f93f43c1e4e26f45466d1d2e24b2b57a74064c14cd44cfd2e4655f0b050a1f054b893a430b57a9c27d422750b4588ca3e0648442d5ba4aa44fd527c8a94fa84bd24226cb59ae4b037b84651f030991b4912327947af5764ac50d16f707395a9c22cb337929465154b45e9534527a458a7a2ab32141c2ca18f94861ebb57ab47f8a34f84dcc5217b8ff22ef724e5aa7d420a1bdd27898771165d91c8383c844783de867720c8f52a0f1757852bdc3dc4e9ad3e116849ac9d24ecd2ed1e2ec6f57c1e06176ff41cf708f8a89183abd7a25c4b946a114a42d4b3dd064babc3f5429f1075792e6087f304838818baecd60b250a7440aeca19429707d9ab05ee1bc90c4c7b93560cdca5a6e4bc5d46bd538970a58da069f11e4f85a92766a3c334d69f81c1c46cfe24295c6d2eff07f3ca420b74b898ad4ad9a27b1b4adfe4ac90c2e0e33442e427e9e42350ea70529dc3cab6267f93abd670108799a894b90f3fcfe177073fc4054645d075daf55a0f92f61e51a3c80a7c2ce7a43d3a0f25199aff8093149c5e9670f85a5d421475f1823f5532f146ff13d60946850e64b8878790f103171194f61ef951a8425ebb3590945497c648acd48cc3c7f880a32999a8a12b501465031751af54efb)))
(br 104
(br 127
(k 8 15 0x45c8ba3287043c0e4af709591ab62353d25632a709d8c9234fd3b8089da1d018292310f2512e5384ba1f3b43c667ab30b3438f716687498989ee9f27a27a98a2cd2a75ec4c4694b4392e2b48ca2690a3490a5d2648d310358a731c2647350d29ac84a5913a287d90c657b07151515ee1ec6f5389d3f43e922bd4f86f16d0e13b3509d90c648ca0a90bf52e15b9a8a7255fb390fd4b93ac9242438fd5152b1930812e673debf211634ee43190c141c974665e25cc116a48c8dee25cb390cd448c8f3390e2264ac8d4e2552efd262a28a9a0aa22246910e4f91e53aa425e76b3a4c143dcaa3484ea422dbde620d2f727c34a9e464860e21d67254689744c7ba9c4f86b26d2e3dd4f2314e17a56d24a74bace7b1f12f8ca3a167468914ecd53d12f1d8f9354c48cc1c83a2e8f2324667a4aa5d7afb)
(k 9 14 0x4855737a36fd0df0b05b1929799967154c1aba7f0512d2f51f7c9f71714f4b4de348b649a0a8582464a539bc971412464a4a96c43a42264b7058fbdc3ed361233c81c4f2954bc7c4bbee1e09d0a337b05371f53c742f6022b42052e91881254e6bd538bd87840d3653d152912e25d7b350a723e872311a569034e837cbd2329e40d1e4fa253648d4f257b90f1ee4aa3c4a9fc1de764057a9f080cd53e40cbd12e4fcb52a16abd27ca725e5e23c9f0771a4bd4793f2343dee9115a1dd3e4ec930ff2d4a88f27d0f7b9cc21e779d92f15a55c9526157258191929655c965a8783c243f63e3e8262fd8fa050e17b012629f87d598fd7cc7c3b8fa47cbd4b537238b890c060e26c9141c91af43e4de276461fa87cc4c14391b48c7d4e1314953d535226f246bd13137923a2a7a19227af9469dd231f09b17e7e0ef3f3785b1f26f8f854a7f1f11a549de1e870ee48cd61dcfa548bd24a96a628f96c224c12dc8d3625a9b07d26e46bd62a7def13))
(br 98
(br 127
(k 8 13 0x8942440c6483abc5b11f44cde5391510f2513b3510f2d7daa40fe57c960e12d37c4c37a1f2525afb438af0a3c951f3789ea5b477da1c4f63ea7a49194250f0fb29e3ea32923eca78ccf66ab32267d8ce44d1f7b87da13358388ca3c5364659a0454cd54ebd16683854696877d8438ea698985b3f448d360de43d8d66a344c8aa8a16d1e4dbde3e2323de3e839254b6268d578911157bc7c96c4cfb131899f6a942423d03195ec5c45d661923dcde9b2ce3f03)
(k 9 13 0x47cfb0bd7dc25130f98f9014da1208d3f52d4dc7c2a536bd89c5c246124242062f135e8b33e446aba7ea545ea2e325f29b040a369b0fd2748d34a95f218345183398bc4e3ea714e27c5ea9e46464f91f28d1f2a7529353e49a9f22753f3b166548914a93f2d12a1ac954fc0c254f2bd84884be51709fc95097ca4c8b93e53af62707123838a9146f98f82a4f940e4b071361527cc94ee0da87be54f1f529032f48197a2f492c0d2287c1e121a40de89137232964a23c4088b52a469b96c5c479414f41be7e27d47258fbe49188a94584c8c27e6f4dcb51e0de9126d3ebd89bdc598f95389b2cca72ce48e1243cfda7a562e53c15b4559a1c52a4684a9e9511b48d7a8185393656d162ef7808f728e438bd7b9f4928bd40e5e1dd254a87721eb3438bd40dee2cd4e4bc60a7264bde2f458f9230e24ac3c948879aa067d0f9a590348c9460902204878c8817c9032f49192a80a2c8188d7cc95173c8f92f443aa49555d1492a2a52c8724695968872ac4695a5e9e68a24a8bd2c516069ac8d2217af94945b4bda3cd61f0983853acc8a8ad26d3d91bdc12559a1e1e2132d1532583cfc11a6f5384aa2c8c95a47a1ca787845c55394f413681a2c95ee4249ec8c2368b2901ed028da2c960ef923292a5a46459ca440a1248c8b0b637ace524a633450c91f283a068a48c9426eba569032d46c5e26af))
(br 125
(k 8 12 0xa54b48ea271f0b14daf44650e21e3e12a975ec3c4d892cfd0f43896a1c5ea561223f3523e5ecc4254ff2d1358fc959b07092cfe0e17b3f43e2e45d3e1498cac423735a39359fcf44fe022266acd4b93f20e4d4a94668e9326a524a94d49e8bf19a3c7d0eff23e5e91f19b250e6a90cd8fc5c4949521c96b363e42526f908f84af60e4b443aa5170a914b96c662e4baf5fead113af909839134265e1469ebfd1311910e89549661ff6346c7fa752b351364e5fe30539898ff1366089b9ca56c71712f4f53a46e26f98f9172664ce631f23b2f25e87c24a591b8fa1f1303e95b4527b333584dc04ad08dacc9d9aa2f195193529687a8b194abfd7aa7)
(br 128
(k 9 13 0x2470329e0ef238988ca52a548e3e48d1f1708f1368cc7e2e25d7aff0bd40cbe40d178f91f3b85ec7c57894c5d258f9dc8f4688b2f4479435797a11a994a63f17121a19454763f034dbdc3f92e1fe998f8ee4955e47c4ba46af8b8af252cd11e23c7725481a288f1ac52a467712e6311e81a6c260615e4ba64204318d691a6c257b072427b8c92aea5a944687f56c2457def138b85592e3b93f2110e5189d3062626dee23b6323af72752a42d5126c609ef1d247133bc5e3e52d0725d231ee83a2c296871362349d2b686f740846c8c1263e20686974ac5d5e3dc919831f20e28c4097e3f311eeaf2464860e287217b84e69b238bc4c4a83fc8cc151a2653535839ef0912a41c359164d84a9473531c8c8b93148ece6f23e974092114690cd532ff5ea9c1bd253b90e08d2568b414b8a544c4aabd4e2271f11f4d891c7c46646bd89a7c4664a296779a94308146d2d09081294eecd0b6264df139c88f95acd13655e32569fb1391abe2e47c1933f89a1224b4b2072366a3c496762f487276a517acda589da949db34aba6e469f08acfe1245d9a9712927ea5c9492c848e1029ad15214b8ab9fd2191abe0e1bc972724e53d12a5193683cd57a1fd2157c8c4bcec466424651f48e6a2a3314e427caf91cd62f572264392e4c5254849783cfdfeb3)
(k 9 14 0x87a1c7d23e9aa46ff3348289743d0e0fe8d27e471f30f8990912f17669492f42f549a293d90c8c8299a266429714e236270f3ecc47f95e1e5210afa58992d52e4261e8738857c8487a1d4e13e57d2c5e9294f55f2325290c3e27190cd4266a22e5a9085151aaf12e57b365225ca91fc4ba1e44a350b0ff4ba1f1f12729988a53fc87abd090a3abd1f225294697b450db2d8c87fc645799a7fc844b4fe90a1f4113e5794b207233f8af87d3e7a950fa5299a1527f5782a4d33f1361b4d266a3c49a069f2426689922aa9a5abc8e136529dc1b446d151e690812349f66c0c2a69625418d2a8da2abe4647d030fa3251a2e854d14f24652a1e59aaf87c94598972d4a77c8978b9172cc53be54a12f210e63190f177f91712eb325a1fe7af96682d50e4b897a4acc4392f2105592e9998887a3e2623e12f94984b9f48988d1e64a54cfc53c844894a6694ef914a4b6262ac9766c5c43d527c87ca447ca7e7f968973dc911fe93093b8990f34946425e32ff23252519a28a71fe2b090a942d1e4ba447ba42242a7918914ba6d7a25c48d1e24655cb5253fb340d72f4b8fe4cc99c64a6c8c43a5455abe979495355191c951f098192947ca290f191053dd532513fa2a8292c848c884d244787f59c5e5a0feb33e48b88e51566a99287d29cb328a7f91e434b11711b49a290327af911a11c63548f3493f8a922f4348845e8a9ed0c9ec6643230f2819f242521a191a4843bca490a0725548f9486330f21229c5f18d323c89ebe4a1c84e24848ba1291a4887212798ca5d5ead)))))))
(br 123
(br 95
(br 133
(br 122
(k 8 12 0x30cb70a161a5c2dd224c89924593310ab2ec9b2992d47529898b750d063049aa52a514a94cc5469511326b4384864a5cc1a488314ac310952a8e62810a1cd527848bb1325d992972965a286ad26e0b736a468697064976489b456a5686a5948388ab22ca34a899a8c4ca3d074f8ec0c28e798889712335123278481864b26e9320699d852e998e8b70fa5ba54499c424d2e83ab49f96f1d94af460a4e45e6a1178793d64a8c5392a4caec84861a9d329d98849a44488a34caec518a352b265a28c4194e38a4c9fa6cb7146c91263d9321ed071b5224c5074eaee52d1)
(k 9 17 0x4ed3d4a51d21254d332d14949dac264c9b0a924b67e2be2a287155083dd34ab156793258a14269156c914299988a50bb4ccc52b2124294a62524c54c69a13a44943318e8ad10252a845269ac50b7449924a881a6cc65b1707d90823e5650c5456ca6924858a4ac56ca44455a62891508a12bca3a8cfb219e8a14ec50d143b87d212ad49d3662f91477c8b0c5495922f95092b212916288a9f2931294262a314a1245f2a356af449936578a13144c526508933e86f57ab626314a1122ad6191313d52642931222449b4b657334a9132269315e2bc9149a9c2843e95a9398ad4368c52849e2d52127aa6a444cd1d16c37c889cacab07d959134884c9f2a4abd5a930972268b3168e5255ac35ec1c5299a4d9312264c5473b176619472d096a45464b6264b587498b845449c753226c89a44c394cf44ad2d4d612c504998689c5451b1451a5523495ebec6495e455294c43ec9d225d8c924c832bc96a628b618931312fa8c5da6c4b4c949a942ed264a52d25a9551c243252651b0df629b31028d327b9ec84133214c517150ee53526534939489512a9315e999084aa4c45d2251a04aca665abb09d122a32be7a274a520eaf262a396b262623c7b0ff81a2c292b53d87b898204a5a695c6f81a6c8196a539431ed365286f18a4d9ed5e8316a1095da74b53e84552d89a84a748810d6a7b16a8f4d85b66aaea5b3b2534d06d1c53a995287fd0c5aa3c4f64e2d4c18a87b41e427d57a4e56d1))
(br 97
(br 125
(k 8 13 0x92c3d271331b24a13f929b6521132553c5b94f52c4c808a6a264b278ec0c49e3a28c38a447aa029794af45092287a0208564a1e6340d4626ca30ea7f43d3ad117a1ccbd538b74f8914d853844c952d4c56e81344fe1b4a51014d96e89668a4a7c4fa029b5a853bd46897c4092d688c55ec544ca521fc8564a949289f26ac9a494f8192588856d3cadd1e5a89519351eb1d1024a4d15b9d438a444c52711335a4a7c40cbd9ac052f17)
(k 9 15 0x9a96e6295b071eb0111d485421335b2acc526dea20a13b3555c460e9f010140a96b6a31362b517437ac5c4d8f6284c526d2e25e0222c7aa03352032726cc583af492a4243c2dd1707948a11428b26c2449f92a8e0a2744da8c4e97b018bb449081c65258d27a4a84c55e92d2849ab1525143317c8c5262579431727aa4a5245d294d88ad258abd80879324990f2949fe1e53f2107929f294b864a7d4b1725226d2e1172983af5ea43c3ba2e9113b3115ec515e489174ea8429aa64f8a12f4af275170715b4c5074f9354c61e252a564bd44893a5ec05a31b045a749b2364da5c9b8a32764aa57a888a52ad24aab46c62a6e062a7e4b6b939ac495229b8393746c49cd64b912a6c744b835c954b170d64dc1e03032067c97a688f54f48197aa3afa4e25b1714749be48ea6c3e4d1498d142ade622acbd2065e9a32945c4f68e0ab3d56be4344f6b71178093f14640c5c4f4a3afc84bd8ea6d42292ad3d51121e22294a2d5abd09d3d5162bcb713a8b649fed12364d83fab49d2d4b62b51b1dd4613a64d25112f487a8424521278de495292452143ce224d6e525112f4fead45be43f929649213243aa227aab5164dc5e8609f2d9361ed5ed1137032f4112ab818915ec4492825a92a7d12a35593614d649b451a25171715a5e94227b0328b114488b578a6a7b27485310ab56a8f254ebe58b13))
(br 125
(k 9 14 0x4564e7aa12898a538b44bd0a5389074d856c951341c64c443054d51c7606524952b494a3af529b015e90944c3262b431930768cec4ed262c3014960624c2f4e681926711ea1473b5298e6a26449a06c14d864c7492c245e8a32755331bd47aa260892966aa39db149b88a7c3193624c9b18e3a26c489ea24483bd53a31547354f84d64b093d4a6895838da9120292a9448a76405829b20e38993111266493524a809b428cc64da554a13b4d9b5831d8186d1eb0718aa320ecd5eaac12333a4a3a11622c93a9a465226c31a9445a45a22769b294344bd2266da689b22e0e9124a334a556993110819e89d2d44db34919292e4ec44a8cab528204895367614689a0c9426d024acf5831d81adc4f9030e262a7c22626b7489294c431a5dea24a7aa5aad23a809926312e10b1340d12b7668a51ea81a7c222cd12ef5a198c89b157606d304e21eb3549e367319a44982324928951b603412454b03080b34914798a1fc8b5bc4d5623a66a84bd3d45e8bd2951f450de408bd27c8daae6a910cd318bd0daf52dd22098a54c6f55dd0c4f8f55d8cd80901277258ec0c52d3f9295d948a59694398c4d3624b27127a4927648de2626f17d6e91031a666a29d925b84c98cb70c6c92f84c98c48add2e16e64cc44fc94546771d60bd4569924049f2ec9885f1a280a633b9aa4ec9318895b8089254c73b9ab258aa5098a04635d84c5325bcee3a4d5311025296f3b80a6d4717)
(br 129
(br 127
(k 7 11 0x4d5f29b13d7caec4d976535090c5a6c86561437c9264ed4d4dcac8f89d62aee4ad107ca2d6e2872547428d32b49a2a509f92a3ac113b50e4af94d91b0b4d36569b12da6aa626e76bb62c4cb485d9c53247592136993254a1355dc9499c7582f5)
(k 9 15 0xbb12784cac9b894da4a530686f527e1375759e3b010a18d91e49492a94ad3254d3e687130a112a25da2a5093b4522af2b4e22b4fe122f50b69f4db254f5364d4488d15d95df22b4c988c1c84a027a883ceca32261c5ea4051e41cf950a2e4e2d3010c13e54247c4c92a23074d844d1613628d4af992cec83a568985da244eb049192c258a9f111476be4f4a4a4b1127a92be64e2551313a36c944cc4ad063e5449da79292764b1d0b49927d26a998eb05ea27b2726c479122546d282504da7f26c28cd663529831d808a4992514a0cf603272be9b13da0a1249e4af927a2549f92c44668cd42692325ea8082464e6b09f50cee4b35838609093260f1112189a122ecad0bb9a8894acad52cee4af962aac5d8ab10962aec475469b8f88b2ec928ad55c9c50c8f5d8952048f28e3a9b1491761475d56be64a2965a1365da44a4c9521a6b162626c648993253ebb02666b435d93e46ca364a5c8e89b18aa30da26d46bb9ab04324c662856992489fc9d3155628c9f4d820e867123ea1a6cc55da95ea2ac1b556a50a555c9c296362951e11e8fa95469b24292b14508c9183096289b8fcd6031707ad0d0727f139d8d1334f51a25ac4e36286f54044258b130a580a3a1a29189917345eb1b51907182f5117475225ec0447d4a6099a1b522830ad4054a25460a3d9a106951b523135584752259d9b0120225291848ad4059b0724a8e864d0d2e1534ed22ad83bd422229a89949f2ad0da7c8a6ab5128f66888a3a4a51da6a25073e52313458c53d47a868cf63e33466a464b6311f9294222deb1d23a47ca38bc0536b7))
(br 137
(k 9 14 0x12915a8b2f4d121e56be5172427c93e192638bc9c23e98c5d2a5e8912628fa25a28d8d11313494a630d13e6629f3d8f511764cc44a53b689ea5e91d0da4ecec9398a4516b70c91929f2f5fe4ec6322c9f7c89f23e4b6124b0a2a7d127ca2e2ec5116688cd2b4a57c8f92962e0fb11256256539ec6f7c87b68868a44f54fbfc2749695e81294a33792d295110faf54fc5d8abb0a49ea7d2853145949203535e8bd888c128c2965a2c489929493d4bda6a3e2e09d98cac9e8cd27662c90a64994622ea6c953d4893d66ab5f22949122c989315188945c5c4fc8b45d22bd131648cd56be56e0fac9294bd0a344982192a352c5c37a22648bb0ad1f676a327631a754a4acc957be58aab13e4457a7c8bd3e4989015e9a24fdf24c49fa0ebd3e498b4656932d2315691773d7c8f9316229f9d868917010a190c756e1254c57680b440c5a6c069218c8b4cc84534af4b4bdbc8bd50a624b53b0af6897b4d62cac4f53113f3b5d89dc94988bd62d353d95be5fe3144fa84bd21294bd4988d157840c7542475eb690892963e988f92951e14a6085ed15f28f62a8640498c756e4b047a7d7711145040cee634d80844a042de77318ea8e2e9b)
(k 8 13 0x4acbd27c5799a48be498894cc5eb17062a54f9838b7294cd808bd20e98a2c98c5deb5308fcd445b15ea17ab7669172f4428992027966a7d3733095c1d2a5e898d4df2930912953e27c45d2214ac54fc9427c4da462f3168845bfd1d31494a3a7faf49db445b93626d426289129440a6e6317808b722cbd080ca56ed10c962a7c5b95b525365098a43cad252c9a18c93452998c5deaa32628f91f4987ab4517a1847d269f262809437ac5d3622c122c97aa7d1713eff629091f28484ec25a33b0c14554d57c5c3d91f4f9563fd064c5254249d8997fc04456768491f7fb45262129293127e022bda33b04a93aafa1c5c68a3eff31cd47f883cf4ff49a6ca995612d4ac2439a7e762ac4d89d5795350d4a638b83da549f15ed12421eea66312a7c9a2837fb1656bb))))))
(br 97
(br 125
(br 104
(k 8 14 0x2a480a5c838752853a4bd521c48ba4697a0d2e12e715b93c5d897a1d3a25a8aaa452952971ea968f54b65eb736848e2a294b78ba5cbba291b42c4a53580898bd593171760b7a6c5d924d6032f5197c1233f438a52075f2f6463d4899378aa0e871dc5253d5bc0c548a9838912ed2f3f1764b8a9152b720297368bd5152d489131dd474f94856cb54525a5e86b81a4442606a30a32fa1684ce45ea0701979bc4f6362a485284f525a99099274c52b65a28deb4d22617e2a8086291a7710a48a6e12bd9189a85f8ad24bd146f50895d9134888928e5f51cb62e9f0ad27b018d83ba5a7aa06a51ea81992a925a7aa064bd06b713f96852c4e06ad9485495b3f14677858a9129a6c0c4a4b6ce54a548a556cb41532d4f852d35312a592f58b9fc2a454a5cb79484f92f3512f295e9eb0f)
(br 94
(k 8 11 0x4fd1d18254a7c4a5764be3a12e9ea0f35878c127c4d4814b9832f27a9ac3e02a705f4b837a5d224bc2fa5e978e92923a94a6a5f26a8ecbe0241c3d66a80a5c4d52e5f1ea4bc9fa0f2922a83cd67aa78783a90f2faa48e91ac10639a87554a5d3ea113e41c4fd2f4ca9d76454f521f3d54ab43d90f8a90f83887a74a321ea92f887a8cbb13587aa54e10191a2a26c7784a4443d0a48d1541d22a94f90f12287aa425e9b48c252ec5)
(k 9 16 0x1131104dadd3a5254e1fcbcc454ac50ee3fa22ad05bad4be2029729e1ea113643d421fd5a18298c3cc953bd44444c86d44bd488841d2f46cc62da2483a3687a65ea9d53883cb431957110a36491b43d12f5628b55083bb142c34544d1228d5b2d14924a96c4d8a25b1356c44a4949475825aa8409d2ed4f3109b6093b25449411829b0a71475b4493f4ecd5320a896e6d3054f316489d26c28d12c5a4bd62e9f25e57cfe4f86d13e43d1d88a2446d3e3265e0c73141e1ef5538911571d1125aa7c4b93e41c9f25d0627c4ebd4be4a4275ea6353c3d4243c8a92d2450f83a1c4f88387aad8a2ec7f1119292924b5d1fc97c3deaa70a3ac688cf52d48841d3b2513af512f41e52564a788cf61ea126a5262a9292519248a1f3d888832e29f2ec9196b1494929508911fe5a495291fd0f7a8929ea7f25a2247b92a1e22ad9f846c95111354962253e5ac527e9892d49622ad2629a89d2b64a2465a1832529f318ea846285f27d364d53f23b2f538a729e544c56497ca4a7d4625ac51314d59252e3aa727e44ab4fe14f3527ea8c9414c835693f53cc61ef58baa44e94a6095f91a5e20f3f5d82a4ff5f15192cbe3a2469908ea24dac123a3faa53e20e4b9dc4a4ea4952280a3a6f1354b89d2d56e12f1d5497c609524891d5aa7d422a426cda4960e5b93c21d0226cda24a9eca5526f0a5408a311c91a6c1ee9a496466b3681ed373f549fc24a6d41d6a2354626f2d4953d54a7d5a29a80c6c8394d48c942ec9fa4a02928bb2029728c64a7e9a2027f2024fe4a9f55c8c2fa2628cbb0be9f16e91a484bcd602146549229f089295227f92c5c9fa4a293454962e1fc89a4a9f55c458b03)))
(br 104
(br 137
(br 133
(k 7 10 0x10721242146773d6526f123538c14185dadc9c9933748cbe2a49b272a7171539d434ae28737cfc9894d90bfc20e42988f525a7a94e9d28e721f2484ffa6a2a932f52d569fc4dc93cf62a15aa115d45a2e7d9493945491cf6422846b1168ba0c50d4a839de5aaf)
(k 9 18 0xa715e52d3e6b15e7b14e1ad3e13e8d3baec4fa6c57a2c53851a7cd62bca33d88923576152af4587a8eebb2fe9f40536511ea80a7e176458c54dcfd6e1768d26ca91360ee8d2dca93598b2d1164da1431546f54f8489174315ab7122a91763d86b4f864d146945b155f4d21e22cbb1ad271eaa91ea50a6d3e1dc8b12d45c9c3d92135aa55e992025d87b8787722c2866b45c9c41c5697d16c55788b1ad271164253935b149b4faf44d95218251a856e0c927a9c3d93645aa426ca95688b64a8c4e952b38be2354e2349b2b498aa4eebb14732552458a5117155185ec55774f3787ad1c5e95a549bc969eaa5106b701ae9aa580817d17150be3bcc4a556d7cfe1f4bd14e5487b5ba861e0a52d8f654c775d8a520d17431829697a40d3a41ca50f622d4b43569ac9693a0f6a92dd5aa12ce4585b22ca59ae4e7d57ca43f8c54f95e25a9f0b752abc294fe2f42865a7aaa47a8812265aa34f94d515254b490a4a3265aa557d6cd62728097c7f27d3629c770fa28b235e9ea05b449ac7796a7c3b90660abd771704f1224fcb66f43d4e29c5eb153e10652a4c0de6b56c0cbd3f85f2727f1430f0bd359429f60898b241e57a7f16e62a7c5097b0f518a1a622f8bd3793e9b2dcc55d8ad0ad3593d50c9c49e2a11721e72ad14620cfe9d92b155ef922e5ba8650e7a1362dd164c845abe9a26d7b238a864976a726ca68d650aa4234ad35942b70bb26cf25753d5355229a9eabd92c590854a249d29a4ea6c770b28d1525691a26d3aa10fe2d91b578ad20c549dd1614e9d2b5374313a8189d0d6911768357b164a1fc43d42a71365bb044e95a2764a22c999ea9aa92ee62ff))
(k 9 15 0x304af12e579ec549059787f2be868b08b54852a2d5f0b212919318d8b71bc7f0fe1fdfe931de8620a9f508a3284c522e529fe37d3e0642cff0debb12f0eb2381a167f93f377a8243033f9fe4f890a2f03a79f45e9178188aa46bd9bb14979fe25d7a48cff3b8971ea5e9fe2f4380a6c84a1e15b09091a198aaf13aa19186288bab49d98d2462abc4693aa18d85791b48d7ac511a5692614b170978ba755e5b48da1e91d649aa2b095ed0e0243c64c5c4f98a29b3149464c143793e2729d13e8d358af4bc4690a9f62c26b72309dad976649178788793f3756d421dc404ee4fcdc64a0b5b62c6c948bb11a36b250f98c2deaa70534bd48abc284f55493a5783e9325eabc922bcbd48a7e464fd0f40c18a7757c8cf61014b97c5ba0c41c3c2f58a404ee12287aa4b74184955f47404d61bc5f1421ad7a9f15a2dca9242c5a68389ac9086b48b157aafadc8c4064224e49d22af35c0d160d72f0a75ea063ba1e505351354c93a489ac7d1163bd0c4b93a17a7725a9aa8a6b48b155e0fa6b0d6f50fa4851a772f53f235d90307aa7caf629435b176488bb4f862a6b21135308ea62a455e7709ba822f66ac5ad836a42489bd0fa1a9c324915384bbd61e5352d4d5373d50f26a1f69296a455e0c52865a9143d3e538d82a4a114297a9d064f1062ecee4587722e9e9f97c324ad548ad29d3a2a4ad458a7489bc94a5a0d641cb45390735488ad9068b0c5a6a5a7790abe1707))
(br 98
(br 137
(k 9 15 0x41d5f4d2ac17d0e57c2c165931102be9a55c8cb210b4d2ac42bfd1164a7c1932d5348785f4fcf50a1119ea7d424f4ac922ad578ff48dea0f67f2ac5d936ff14743c2c19241a1cab9ec467ea909f3593641c9b55844aec48525a69ac153254869a9b7fc0c4fcbe22d5e17c5789eaa53f07888a4c55fe1ac838a92fa2c0f6bb40952a715645939405367f2728488b0a67f54a7e46bd1063f8569ea6b4f87f27d3616e9b10254992a71362a54eff0f2518ad549fc7a9064d9113d54e9f36845abc849527f15a7aa7c2bd5a21341485ea830af40a9c7f8fe4f9529b5284192222c81568ad549fc40ca1359564194b1eb0920c9bb3a7d122b4c92a4892145495e1125b044d153e57c8d468b26296c2c80a724e54624698ab5529b2fc5c26c5f10e5597a6f1127f9c93d285035688729d92284bd8785b206ad41c4f62281a253e2634d043a855b25192539214fa1e40cbd3fcf5522b4569fc64bfd0f10e4295240c428b65f44a7d4610e55c953d092a7a812253f0310ebd5d84e94c92c1ca6840c9672ad045a7c83508855e84f94d3a43cc927cfa5644f9167d56cf55ef9)
(k 9 14 0x26d423bc84528af5d891a442f93ea14dc5c4b8bb4091b455234daf45e94a9192145e9f0324248c9fc2d52236404bb91af454841aa60a4be03210f217d525da03172065e87f549232c71b4fcdd363249f12e23685a469fce502bd24225e2e10f9ac5e1622f314dc4bd6e364dd3f2ee46a953bd45da121572346d922b4bb4042ee468db264225f25156538ab4dc44888531dc5f96c2c2ad3e48c9195eab5d86321cab6488b2ae1f351924f94d4f55e4d52d4f5ea1ec568ee8b13e6b0a14fa6e6e4449f46e4a06facab53d10f25c9157d354f21549012bc91aec2ed2e24323579e44b61645511a9838a44b0d64f59089f246bb1eb0f9aaa41229f3594e5145dcd647095e843d4e9d10b439571113e8793a4955aa1282a6a8a48d219eaf49093d27b0528abd919254d636af7c892a02ab26a91a5e80891aae4abb0f6404ad2f5160f28b26a90a5d765f1221229ea4b235d8a117b2126e4d60292a455e6b24629a9f9ba4a2432f80a6e0707))
(br 122
(br 83
(k 8 13 0x64c8c9b0ad326b71b11d3250f98c2c4da1713083a64ab2631b9a88926713132509133566850a46294a18dcd5822b73144c4d49aa651a4c44c6b73544c8d769f20e4f5170ff469928ed9e46484ff4a4879ff1d15f35c5c83a2e4da522435b5dc8c9a8484c6485775b7f935878bb53e2f1b1925da1e53d0f8b90f9fc2e622163d87b4ec3c6086348d3f27f133d93756d138d824cfe171d50aa444d824bd33838992268119a519525da364648caf13685a5cc115b2ee46304cd4d90f41c91c066a26b3d27f2985a64fa26e46e0e27eb73513f8ea1f0b1023d93e44d0b2267b87aa542bd)
(k 9 14 0x28685aa44a4893ba1642c8596485889549dc5ba0652c6f548b752854c8451af6466bb3891ca4579461ac5f15e8345c5c5d9160fe898b83b8bebb22c909fe7ea907b13245947233b9214a4bebda1c4c2be865b8b781846a16af5e88b1294852d2f9213bd0d312528186f909ad53072421ec87a2c9fc2d5246cab041cfe664d61ea91562bc9d15a80d0d162342ad0687a7494ab553210be4950135c0c9495a4853e48535879292533580af60e41c94abc5794345c5c1ed6f0316e9f1824faf499822cbe13c833da74bd9093e4b5214a55a124a38e91d87aa626a1117485768984baee0e978bd40c2b6070712180d0c13a54ab442d525eaee861530b989214742a5214eab5433f2f8ad2852f0bb4752f908bb4767ea926e84a024060e89af4508a18095a25f018391d89c0cde2f4a950c2062e81addfe2f448448d0b2ccfd522a57a2068ba94c12f40df3fb3aa6271d0a1a962e2960644d435ec04294990f2818b840cde065e89bafe9fd9c9fcc49fd0d52ad3f9032f4c107f9194246e62a9121446664863613536a4279242bb91c1c1535757e463e85d835549d48ba26ce22e5eb04a950c4d3e9b))
(k 9 15 0x12f0f64da844dc444dcbe284de98c2c46a4e1bc37a46164d96e0831ad23292169949448d255e48c264d727079324d6b726d3e535254f42526f14f0f14e35abe7a9120a97d6497cc5532107990887a434342d5e43c4ccd7532b648c855227c4d90b485274cd0935cbcbb06b8587912424a2c91a1abe92bd03795f0b21ebb9e885ca52d06f2bd233d0d61231346d4325b88771bc5a97a2d5429f25a21693a467aafad83b9bc4da7d56f914244d1a46cbb5493d0fa50c948895f94c4cbe1c48d0af488de49612a93585bc95112bf2924b2f0754fc8d37030a1abe0e28494a46af3fe264d8919ff1326d3e50c4fa842869ba685f27d422955f138b85f24e6b2843b909a69538ad0c9b14357c1d7a2845f1ac978af9488b2dcbe49cd70724645d1da7a0e1fc9f3e85f27d429b818a12862ee26af19a6092650a7c839494de4622a8d8991b26cc12374f2a690a6b070fe60c4cfa226c148ece46d4f44c90a929ea6b07509530ff8d8815d9dc4d9352057717a1af54f01)))))
(br 104
(br 137
(k 9 14 0x10f7cab4a708349a2e2a6459ee46af21e8f89d2b4a38b9fe1ea6f23e7a87cb250f173fd4e09d9ddf2910d6299f53e8d1f228d0e4f8f9224818b8afa8c9f9192346c2d2266728d92d9c49cc447e2a47e4a24c872664298d7dfe9b0afa390764883abd261ea6f045aa74347cf6af12d7a95e60a7e4615e91c944fcb4379313d53e57d362e47c33a3f250d68fc844f54d29cd221d27317faa4274a32f95e2bcbd4f8bd1ec5e8419532fa44f6af29a4d90712a5f26d5e4ec751f54d7a84a97c3e909489ac9b5ea7e460989a51a48a9c98889a698215f4d7ca1c26eae1f5469f8b8831227b14d3da9c359064d8ce4c521107253da1c579ea5ea7dfec5262419f65387d9294869e872f94d24d2d25296bd4de4c4a77f84887d95c545688a983570be7b41cfb292ae83cb426c831327d34c855f0b0d6418bd538890c547c6d46a9c238ff3594e41aa420d2a28c949b5125f7a8830952f8d643cff41aa4358952fab43e529a9a2e24a949b48fa35ea485295ea9d0e20c1ec6f2989f1bcbe538534da3f41bd44b53d4185f20d4647d4e6905f56a4c25437ab4bebd48849ab42f92335891cf52d41a542f4ad2f85d2b417d5ac541a455e2bd1f0df5f24a98a52f945c4c67e57c2c9f89f7a97a8f83cab4950de41a455f232d218a792d67a18a21e3f2506991c853146bfd36b7)
(br 122
(k 9 16 0x10341c8da3e11ea92be0e9323e839077d88f3ec5791f070be479371f81adc1532b41d1f499531364ad8a24a90cee3f1b4f94347c47a3f035bc145381bd121bd82731365398c6091e1be1e57a0e560de1bcb70df2547d0d1f8188916e9708727d1228d2e5bcb45b90e4d9464a887136b741cc5f7170c524248cc54e27a9aa63538f862a9c8f0a8cc448b154f5324c87a0e5647e06ff2522bc40c950da8394a3e864a5f621e7f9528326c609223688387a3caf18a41a9e5626ca30da23c8badd225194387a0c7f9438796e43ca347a5445d0643e56a79884fdf623caf16f3f41ca60f0b04893a7b578a30f6af1469f1461a4af4aadc1bc7b578a34f9de3e2dc2649d0ee41a44f62556eaf0a93148d488913b8952649d2f4b72a496a6a90a8ac52fa7e0e112b70ee2fa7df61ec2f9bcff10b314f6af13a24a7b3691aa921255e1e3055262a7c2360225525549016285b1cc6b5bc7c296a3aaeaf1b455e6b0f3d895514a2c3d3e1b48d5bc1c3990b2fbec9d8a924a809bcb739848a1e7b2dd5f43478b71ff6711a54a1683a3c57ce61b49d2f82a69a6d1329d14d34a35ff3112227c7b4e91ac51522dd124ca7a133354e85ba54995e95b4fca2d8cff46c7d4e18c46cc6ff0a7368975187d2346d4c8abcacab9471f08b80d0d7a6f06d11f37af522174a1a3e7d9b5121bc8f3fc81c7d1ab70406ae8d0f295224b62dd1b48a7d3723)
(br 127
(k 8 12 0x40c316465ea9c549364b93d478b3a6c8f498919ac305367d0871ed4e25cf91ed06c50a2a04751ee465ce1e8f5781f56733c8c46923358f962a9c49884d44c510928cd45dd35849be468f5e8a92430b15ec50fa6292133a369b10992a3e072b135958a8a6b2b498b713e274bd2352e6328a516a29a92127a9aa4636a7a993d2344f55e4f48d1c57a432629a8b74d52217a9fa29cc2356a455354e53d488c54d48da2a9c4e97a1a4914689154857d156e6b27a2127114592a7226b01416ae5b46a6e46293052472512e4953d549ac4f5f216f2591a6e071f)
(br 132
(k 9 14 0x29c3793e9b04893a7ba1abc4bc9793b4bd1eb7a1c0c4b894d0e9a4be4a27626c9a8b7a6a3d7a45d0f16e3da455f4391c04978839d90f0ee5ea065ba3c3e8a2ced2d3987d5ea7c2749f9a8c527cb718e5a2dcc515a71a2abe470720a4d87ca0e4ba3c549ac245f29b9792d8b8a28d69f09fa298a38a3c378c550d1e29c6b0bd6296e8fb184f9dc5ba3e76910c53b8549bc62a7cb7478812869d2f54e7301c52ead2568a13b2545456d144a8e32d48abc2f45aa348b89d5ea8cde16c715b92d2f4254b638a353e9b91c7c2b5222466f4d84dc8c918e6bd539032f49690b8184dc8d7a6f13b40cbd3e9ec4d85a6765b2d4fa93478932f42557a7d11a49846a3ca75e9cc49846af6469b4f8389531f25e2356a40ed29b103a790397a1e8317aa712681a3d0e13b1512f4ec945e93b3509f918c596891a557a48c9b0f643b155b450359ee4618b453093517a3155b450354dc56d220ea69106f21c7b5392347843ced070f57cac25b1f5b89126c8fa1e5e0de47c561623c5ea7c4492e9113e730511d4bd379032f51f5b91f4b54d12abd4fa6e46fb)
(k 8 15 0x23e49cbc9789f4bd260ee9f12b27cb72dc7e47050de20e564b5f623c96a7c929455693a134952765b1f91c5c3ba5a4ad270b115a188bc8c8bc3c90a2a91a2ea7a6e0226a81169304f916948c569e87054d22591f62a930287698aa469e7b2464550bb490b08741c5523488594d61e8f097c55264fa6e560ef0f082a6a7b2de467c95309348e933d8aa463e4d52522a5b66b0f08fca60a18aad2764a24c4fc8e6a24c8596e838a90b2067796a460e21e8aa0f2f45c43d155e91743d070f3153ecd47ca2a4f849c565e8ba6c21e8398c8397841d4e2ec512b47d2e7c8c511f4b906b783c0ca1847a6c478879c54e4dd0c1bc7b5391ec59585692e488714c9bc97a7c40ce2629ecb78f8484715ecd44b93ec517a5a55ab783c8e8aaf)))))
(br 98
(br 137
(k 9 17 0x55a3caf13626d5e23c9b29d097aa7c23cd27a8ab1bd5ea90f54f8ab1163795741578f553c84a2a423e9ea2a536051a44be4d9bc5791e7909b37aa6820fa349ec4868a349bca95389f7d8479e41ec9f3591e9184af49688b54c3d88f91a5b3f5e85ba04c92a42f923579568b90857e4ab781884af49fa9290bd448e424868248df73d2127dcb4a48b622557254fc444ad3115f2d548a7055d3d5d45abe4226ca729e5f15d17d1653a12af25a48e128f5ec2c8197a11221d929f2a6824ac9f2f4534f54fb24a0931a6a22a95389b4ac44a7c16c831be9b0308737aa64aff15e5e88f445032f490abd160ff34cf49ec4443abcbd53895a625ed161227c4f85b1a42368aaf7f9d42be8e15e8b9d84720c5b1bdfe8714a2355eab92be4908304f947abe56102889f435a62445393e5028d4d88fa0709047c8edb1144820537233e57a2726d294895694528207d4fc8e8b1124654c85ea2acc12941ad1a2bca6f908d57cac1035710f49102f9468f929eabce53115b5c4d27c983494e8439a43c88f4096cafaea6c1574f8da874684789b4f96d03ae84789f2dc7ca4c45034ea24548874494a16c8714ea52bdf2ad9286b20c9b2228f1221ad3e4385255a913d51e2926916e792a5366d1224d9571373f4389b4f9490ad48a2c56a04a90872d9ea34a226d47a2412a40add0627c5196e6f53cd62dd36a59686f304a5204478f9578ad81c953106f27d121129f1466f35856a44a521caf418b728d36524349523d5926d1028186d7a8d28947cb4488af5283c9527c9bd5a3e448e929115e7915ea94dc869b17)
(k 9 16 0x84c8d3b14391abc26e467fa12bd037c5c37d3d370307727d0352848c5c3b8954793f3b2470309f25e6abd84829cc64193f2f077234c620507170f64790f2448aaf613235784f9234252aaf2f5ff2b25e82a768b90511f17918f9203232471713e1dc838b89f92ced4a2f49f4942dc8f918538aa4317202454c98b8bd071a4993179192381d155e09aa7b21a9a9c478a928ac93e54e22e952a4f941cac5389dbe64a0894acb68f0a324af92da6c2a4f9378f95ba0e2f2322e20c91a6c9ebe64b037f88aa5a9112f25ec93fd2a5ed149594e4acee4d84ed46771469b20a96cad2a28d520d24d8eea37c8772a43b936915ec8c9ca5a0eeb68e22dd060e323a4cb491c95221064dc8e8b0384c7c8589f9183e6767323e9dc8d035288b123251219192581892c0c9294f237cd155e10f4397b2f28a9697a515f213b3b4b4bd9ac8c1c65a27e6a15671a2c0e130710e21e87548a323e96c8c41e6b114f8ab2dc4da7e064bc96a6a9125a9ac1d1509f25d23235ebec5395e11e6d1f62bd069111e41c3e8623c48abe4645c5794f23136839e64210f2466aa702349164a9ea72b23e8bbec525173ed221079a8fba4a461220e84a2e7d86d53a341458ba9cfba4853c5cfb9aa45921f65f44c8d3e23c51a5d0705f4b91f2307fcae0206b37c041bc694d91f173ec26c8f1ae829ac2646915e92348483c3c4787723ce214aaf14d4c6568741c5c20e5a51a1f091239e85f106488da51a1e6a10e9128e5afb2562364c61e90cadfe18335237318b9314ae1618c6f11e9f2427b91a9d5212291a428b145838a2c8e3f0908f4868650c8f26c968a99aa0e3f170834d8be137498bbee06f5))
(br 122
(br 83
(k 9 13 0xda8d1352de1e89047a7eb72269223cda9aa449196f21135a98b78984da6a999192342c3891a4388dcd4c6ff958ab2567da163ed6f531f6a311a8593f5bc4c23d5647cfb3187f95e6346847d123348d4c98d360d71326d6f238ba544847dcd63622f359589ac7c9acac236639abeea626c4fe2eb789806f609b5122569f9b5214ca6c28b1326d12b708f48838a549ea448d6487d1fe8d1f67f89d398be7111a9b4c82dbfc7fd6cfb2369b44cd6469f27a9ca6a8482de469ac252a45c89a56ff0a33789ca7b5f46c8ca9a36147177d96720e94a72b0c7cfb91cd47fc2d32bd07fcd63e037c849128ea6ff98887c5c9089143d2112290cc6a61ed06ff958b714954e629fc5df64fd1113f8e95394adc445219fc5c9e92527b1d9fbfe264d52b27efb0ff41883a0d2251a1f31858ff23cfb09f3fe9243d2ba6cc44ae1e57e433d0d647487a74ae9b48d98a3e7dcd4378da398949b494ac29143e3e494917dcfe46a9)
(br 77
(k 9 14 0x11e17a54946998fa1c2be8614636c7e0650c84a0a81a3d5223ca1a2c1471f80a2741226fb28a48947095ec8c41c83bed0e378993ec899bc4592b48e92388fb42626bd2130347881d0c37cad0757c2c2bd1611f849f6915e885d0d1f2868b06f91bee06b711f256a92f4de14621d2b032f4fa21c9094d52e569faa495a2691af4b3a2655e3f034c9032ce17a6d47c4d16ff0b7a19f6206a1a1e3e226872ddfe50ca317ab7286899ff6715fa18a198e36519dcaba8628b0912f295e8a354c7cde50c5bc7c244909e6869712a4c83bac4993eb055e48c91cac36946fb04cc8d033686f54c941bcb79184bd0cfb819c448e069588b12e60af46da1c04348bda28a90ad3796f23368a94481b5324450e5bd75831347c5c4863e24e5613f37c7e061bc3ea3a47e2f5f89844e7f177d83c95723d1219a46d5c5ea3d325b080a94953c95247c90c1d131d45b54d46c05321bcafbec2596d5e51a44d07b49f699449b452562548b72f6821e4a92262e17a8f8491f17b4546c535414f606a2c1d3217b4920e9fd348d96f5f7da46469f)
(k 8 13 0x2f43ed2f0344440d0f3b17b2314a4b8731dc6b20d0f170f21652222e9121e20d5e37c85163fc892652a23c47c8c478954063e4a5f69724649c1d7a8d1fe579398791e11a8f4c8af23e1223df620cfb44c4aa3e2e1b4849dc458954ca12a1a3e0648c2fc4c17e53073ec848998e8fb26509918792445f2471394a3d7b0b1160da91224fb0914491f130a6244489fe8941a562e08b9846d8fa0c4888936a3c2451efb8181be528f0e237bed7ab710f1ac5f89a3e22c99838992351e2dc5ba2c5361f0916e2250f1710e99418b710b40e0e877d892c0c50e471f106246af3b8b4a450f47cac48d29a1848e4b292f9234fe3e23e28d21a1c8cd622f254b52947c4c3689144becdea9)))
(br 86
(k 9 14 0x254bd40c5e92681cbc4a97b2321e2955e8f88b204bd37c5c57844cf32124c90abd163fca5246af4a91347c91906af22684a3e060af91a2f1323eff0918ac257a8d1fe1fe91a6457a2e4221c84cbcff12b1335d424df235e82466f40c7caf12e1be46bd8b8139a7a3ea1a962e6f24d2381a6c12344e86af45890c4c123238fa540b7238fa062e0959488f8bd0c8ba1245d1d48d031f8188ba12915eadc4989b9285790e8d1269b84842d269924626616af1112bd6e85c4e4224c43a2243c8f49c4c49a42af4255210f2ae531311312323a4c257a50c90c4c9199a89a629927a1de62a70559dc9398ad448e5b090872acee47c8f499135b88724d232dd5f257c8cd4044bd11439574f0a2a7ab766ad44ec41cbd0e27697a3d1f5bc94af96ea8a5a48c5b95e47c969a11e5791143a349b0614185d1851eb7a2c2607072168f92612620f0944d0f3f5492313654a8c1b48947c4c10e814d9234c49ca056e4744396f3154c7c14a23d132589c462e2dc4ba469b04765f014bc244a4db135e89b0934da3c8ba221528924aa58982964b2f84a1c97a3e22497a47094751347ade06fb)
(k 8 15 0x1173344962f1313592a161074ea7e4709098c748ecd53e44c92c244f96f1d5488a9398ecc44da3a668a92de27258bc7c27a89a992544d1d5484d9132513692b362f1111325e206469ac2692bd25e44e4627c9aa470908d27e9b1314364b362e1928d24a9d4744e9a448d13192a522ecd22e95bfd1a246ff4d864c7418c9b91bfe6a1f691c5d6e952565ba6a26b1d33446bfc3348d2da6e4645e269f8f8ff48c7fa472124619a63a18994d91312b2346c5d5e23c89a1c7d2128e9fe5b887c266a951172b2469365bc8e2648d1325689a47497f87fcac4696e4dc8e128112b3ec7da3f234d92b2568393723848469372389891a268d1469b7fa657b01)))))))
(br 125
(br 95
(br 93
(br 139
(k 9 16 0x13527f132364c5254d6a280b3451892b3566496260a5a2ca44663a66cd4668aa8acc6c61376314ab30b392b3492c4e7f1f07f9b6324a4634d9fa0b1256a29b28b193f49798ea613608940a5440ab59a5ad0752919315ff453f5662629b2943e4994a93544a32cd14b3198aff5188f881296173f89cb4a29458c9519284d61eb308cd2e5aa37f88fcfe271112e24a50d2b2926b0152850e329514a8f8c12cea3252a7014d8a492b2d1321fd12112c94dc94a4cd44d6924d6324d64b1f25f016689fc94a9cb5012872989c0c13f3f8ca3e13ec107f5893a26c7f4aacea215181c1c1e53e2556240d3297206a50790fe879f4fd588b11e53a4c92ab39a8692744ba443fac4a50a5369fa25d47192329aa8e44e16999688ca8628e16752168c91f42d329d09534993519893f1633988781c1c9f92d46d3f4aa943194681a5c4ea260daad2764a0fe630da3f9fa874aace52f5)
(k 9 15 0x3f4316130718a2fa260a4a6a7f848c54d5eb0743acc8f81c53b077aa268eb449687326460e36286c19fcc583a1e1210f43c659a89be414f1f7a86743e3a4251318a89843cd5eb1111f132f5688999ac768e9f14e3d50e21e3e0f59aa7c7a887c7e3ad1a3893062a5613110e64993f351267ab44f91ea3d43fc250f0383aac988f9438a716687888d17a851a2644d0ed114689be40ca9f99c8f43ace3e087598611fd2a4fd2b3e495a553693166cd25243a921324893b2968bd60f0b15388911318772624254a87213074991f4448ca3a849369323e444998e91118aa314a8392e9384cd53e13b0b47c14e71222634389721e8c98c992924aa1d26cd129438c651862a4b2924a992923164a8749c242168c9dd264f94e13a56c4446eaa9343c4df209b49c744f89126d2624d0f091264f89f43c4da24750909b8089f84a5d0712a26d5192a0226cfd898a8d24d1135529f24d55183c949ac06128781cbc31888a3679464518c6997a9262544ce0e6312e4947131451d6d99a560e939587aa6423693a687acd53297257071358f8b58d88dcd61e875986d24431a8c8596c3a92f3188dacd0f1104d512b528cc624492ad50f1f09925e8dd4d2e56d1b09e4c88c9b4c74b8392f46d0743a4df225c2ce7a41d3a8710e23a8ccbd1b4b88da2a99a760e930978ebd5a2ff))
(br 81
(br 139
(k 9 14 0x939bcc32dc8790f318f57e9365705f8e9ea61891939ac1a2c9528752b6267a83d4b264b45867f16e26d7a49c977a986a714a2952d275662747fcb5f216e751fa4db249f6083064b1d25b131ea8e9414b6269d81c7c324358fe5f688891427f988295129f16e344bd285274ea441fc27693a949a9d68b26924c54e4451f1f43fab48795a48a864b1502265a94c74c9112915b88cc74c92444b54aad07f52bd4ae4a53511344cb5862453b2624a489aacb414a912b6524a53164bd43e85b9d4890ab2dd129d48844bf59349938cd30c294be475314652b3b26a4d632254a798bd61f0b0896187c92e42912c32961e224c312d44a955a1f4c109d4b586445490b69d4b51f52a253e26c44b0cf509d3f88f9e4929a24f8ee9d44a959228e8589696f2722296b0eb689112325494a4eea508dd253f1548b145989da754a294ff608b32249d91f4ed3aa51b864982cd1354a6163189d30676a530cfe3046b14a4e9831f0a5a69162cca54e9fe0630c98af4a7c0c9884ea966b3b87861ca4535518ecbc53d6e4dcc6364d48a99a13a8aa444890a34a95fb4908b27522474c113e319029d5291d4959b3b0ff031152d9662451619ab3133154eaf64f01)
(br 129
(k 7 13 0xfd192c5404187116291d80a5c8e89d1131d182c994889a44c962894a76c10b214a89688a54097b4d80adc30d2e4a494cbd3325280cec94a5ec35bc3c25e5e4bcf90f931a6d6f1f16e475822dd4a19252d7cc30feb70569225298355898c9a4a4e5230464be44963a4f5f2b78f959424c9097488a555846e9a915b864d2587292122b54a1fd86f962897a764ed924ea94c12ce0327)
(br 124
(k 8 12 0x11346c51e1644cc58dcbc7f884c9462c4e8e13666b244e92944a456e2dc2f5fe0fac589d1e371f0899e8cd30cfe30d8a27a8a8778fa244587722e7a2c689a4c2d222f42f45e9f69a4ea4c44844a947d4ec7c3e98229512c54f866a173d29a334919ec4c4997aa70938a8a16294151e3f2556885cec858ad8aa4c5284ecf52266c7d932710b186c549cb24ec3f98b479a8930bd849357fb148ca623fccd9e8cd4453b9ac2c126cd9ac7d2a24c5353d49c9cb709393c545097a49d26c547e261ff2f1425ec9c2f663091329492f31cd4a3c7d4f0f)
(k 9 13 0x29652b716f0b28eff11f2742253e64b15fe32617271152ce228591b21218ac327e36979791b2cc46e03312022dc4fb1523157f83ec2cb73144ea7c8a92f40c044ea2a0d7632760216e7527445c061623e85a12971164fc558a9193af44e8991654e284f52744252e4564ec54889d3149785f858c522a637f86331586a78792f21234bfc9b081878812649d93b0c424ee3fd0f49d1691808334674498a64a023250137c9c87a02ff5984ecf2a53251502fc9dea4aa749389397e2a24431a76a58fa249791f3fe662761e2f4b31fac90c331a764f010bd84909051a68c6ff14d21f3ba389d93a9487a4ec3448529874749d92c54fcd48ea021194fa5c848a6d1d5d89a3ab7999130eec31863153e970c962a02b78d84ed3e972125291b89d1c325014d844c754a252c50ee8948ade3e13a14a7f315574720262cbc2f68ec3044a449da968e61c2c52848ca58a2133b294c344ade1e13a44c74c922a5f0c99489d8ea542f65e2f53b30e3b010c3112b74894d648c5212913245ec065f49099a74c5848913249f12264a92ab30e2a22a9113aa517ac380cd4598c92f82692b1d3e8969945bacd4a44d015258609d9897c4ea9422d6e212772928b499568948c2e4ed1))))
(br 75
(br 97
(k 8 14 0x50bf68e670a13468e3f8e30f16e750d12f4ea1c5222ccbd87a4c14319a39263f8b345cbd23645c7593b46b645c688755092616a7527c91448ff1b09111232a7d263fc9e9315142246927a850c3c2864f497c86743d6610f4e8eaa15ec2ca3a1628a7ea84ea4648ca0445d354bcbe7ca84a2a247ca12714f850ca41d652849c61e27c6d2f4689c522c52c62467e4ea3614275222275430f142917c8f50ce4c519879f424ec5a28f531462c661e8123a1f47b13234a326787a857aa71fa8d8275a32746d260fd4f8fd93cd54254448d8d0902aa64699a93584c9c8c98a4dc6d7a45c849093fcbe0701)
(k 9 16 0x18a58ab45a96e5693f3320241c80cbc80bfe6617aff5398c4f8871ea84a7c84a6a58bfe661f22f4c6ff539cc40452484c065e9f2de67032021ce361019791d2762763f017fb445087f98cea0c654d6f2f212ff808b748af66620f3b404476031711d41e664763eb781a6c5291949e3a24f3b848c5465fe1ea849ff4d109939194061e2128c9eca693a389eb0799cee6a2530f05ae6aa187c647aa128e8ea5692921e9fc64bf5b12746e3a3d4a13a87fa655aa71421e4a14f894a848da12c548d2424f1b4891b465fe6688126462a4613015e88fab485a3ecd15b0919a16a48c7dfe0e2ad84c6c8f93e5653d21349488a756c9c508a14c8e2538a78f862a9e130f7c88cbfc25f270e23697aff8da12910a5939ea4be1227424ab699a36bd7fa7c56d1f16eff998849099ad6e4f1d1199fa3a23a5ecbe1246cb723a84cbe4e314b749c5ec6dff016890f0a54f88fa127ca7c629b4d148884d74f9569c43d53e47d0948d245b8a51fa46d231d11db3c265f0181a4c112b79385bd6c628795ba169587887c7cc5066c3cc52263eb724e1128787c2cce1f48924c276711fa9522e4c9f53a44c7c509094a90f3f5eab11f2516328787d8d8811f5ea1f612c54f85b92623eff10f09ae90916e49b35f27103fe3e87448ff0da8758a555a2165ba2e9b28e49e170913f49e162de2ecd0938dbfe02b3))
(br 69
(br 102
(k 7 11 0x11260c9cb72227fc1c839fe8891d5e919445277c8bd99a9c29d26464c94ad662f517898f90ad499124e92ab322e7cc4e4e2f6670b12624cb781a162f44996f039785264eb32f5fe1cc93c4cb30b73fc0e2f01)
(br 90
(k 8 14 0x203172dc4392f2dd1742e9245cd13e6765e8894a50b22a92be52616e49ca50181c9c9393e5b868c9d26818b7207174dc742dda23e63642c499fa85d1c5ea9e7e122998feb7818931f2a70bd8ca527ca1c68a06123297cade1e1f491206b713a498630da935e92912301292808ad94a4e072f22a165a697a93a3be424501a48ad7cc2e4e12256a072916f0128e5bc2e2f1307f27435a7c93938ad15a7f27ca487cab64a938385ea748897aa71624653a538b33fa1c21cfe15a92be51d93a4e8e3450328ef95b83452640c49b44bd99a74a4912b117aa72065ec065e3442b5f3132cc80901879315252f93a4e17091122f5623e4b344e161f31105f44c638c9f2bd539274444061243d3243e3231cd480a121f632bd11b8c92780b4413632aaa4e24b278abe526ff)
(k 9 17 0x11346c51c42d474061289a1c89a9e7e6d13e5ba2428f1b898b729c49a274784be44042465b0b8992951d0b7a8bd4550147494966f58d894a027f81c5c8596e40c932067f27697ccc4ce060dd26918490b4a4569fc94bf499917398bd345262ab2981a45eb0728e27d26267253f5036490b22f3145464a8ef94393b24cbd049be50e5b13e5ba66538569cc9f49a166d1263e503439fe1213e42e626d41c7e95ab37a8b74cc438bd4f8f54cd56730bd85896a262e2f5f31316e839f23e4d641e670312938868ca4ba4c8569745ba7cda15b5b7ca4d23271263e6062dd0324e3a3442de52bd40c9495b16f5d9791928f31a6a2af989897af42ce4b110b741d273b1670b8490946485a2f3116eb313584c1deb0f126202b3938a716e9314e29e86598752b49f4052727368a724c344f949c9d2244c5e9f2631670b0da2dd662ddf29387844a0f2b13284af483b4666ff21624c68aae8e538c98b84f93393cec29d33938ab62d1c53cbc8585364e83ac4859f2a7498a6899c0e3b2741c3f9a347559f6120db271a3330e213b015b90f3e4d1859a424d4212631d254e589f5fe3150b18a21e93c7616d10932de5f031133f8a76291d43cc985c5dea2161633329d3f0726681adc4fd4e3fc5d36c1)))
(br 129
(k 9 13 0x16a3253a336032f0fd4e8fe16ab13153f070c131499a74ce4ce0e304f91827c99e3eb706b13a7f948a519af9192c10c97ac1e3e4fc731fe031722e09b4eca42756b39c5e3e0ad4e90143c5c4eadcfeb321e203273594143c8ebf63e20e73998358ff2745d9a2dc21f078f907999cc8f93b47e1e1ad1f7e8a541e666716e056d36bf299388d9230129a9fca62e24b2724ac92529ac3df249493a770f24ac92460e7f4eaac9f92721293c1cd62dc7aa2717226a4c9cfe27f0745c2460e6b1f249d92879227f6291724e8b9ac4a5358ba4e1222de9aa5979fe02c30c51fe5e16a4d4fd808893e480a94e63fcbc668a5232f94ec3d0e282c11fc4a5823347f7cc7c4a5f2335830f5b866c0456ca47e95a4a69a66a2413b5f336022b4b594acc8f9415648dd56021494ec065e43cc9202b524652a51612534d5453af913d8ea522665aced2f39b064e3d47aa1e7ea7461856c9612b509d2fa4413cda7e8ad1c5223d61e47d1b2742b64b095a9093d484cacc9609cc4a5ea24ac9849095a9fe0e93)
(br 135
(k 9 13 0x9f4eccd1322627513689fc3d66a4a935444a1d1d7a4241c68f1d6888aa033b3d62e262a5425f214ebd23ef9669cc98a0e6088923e9d9cd9a44493cec8cbfc14a8398d3b354f9311b4cd13a0e29113b1912f5360253c24da29cf6735e85bb043e8bd38889c64c54393109f97cf64e4f5315ba74989079da4e1650947e267f0ff8da1217c9528e83a4e714e99a737ca4c1ea5b4e91e538fe049c94a78882654f357aa753e12938a744652924e94cf431cd429cc7314ea849e8a72ae6b117c8f5688b52450b3140e7474f8f94387347a7413b0139a4c2053aa75eb0c8f8ce49844a94224f943a8446d42933f849893284953fbd445c67448ab3f87741d267d608a110e3da548bc049d833a86168fa245b8b6936682968e9f24c56dfe27c93a3a2e8f11e27a98be526b71474449da953e3e56e8599c47a0e20f3b20eab8f9cc30c83aae8e294ab30e2e4a4444cd9ea62f95b9fd3ab3)
(k 9 17 0x3e5334eaac4056a3444daf40c57cd1cb69f4e85e9fa9d2454ec308fbf53a5aacc1f25ea4c5eb0e5e10ea6e1c9f3e4369f2bd7f8ff26636a7444a66cd19a618677fad4559336684297a9f24cab4e84995735488bd2cd6a710b3494f9849fe0eaff6090930d22c513f305ea6199afda38849eaab30c2d68eb3156274b549b44629093363ef91f2688b54f966ff83855a750113548986a71112f4f553a6c345018e99a7abf62e46d430a58bbf45097a914cc8391d20ed194a326489f11e38af438b44da0e2d1528568e26d245f2930f95e89f142d1142f90da245f2bd358a12f54e1b526c30fd8facc2549d93aa6bfc4ccfd8e94d7fb44a3992f94987ec7d66c10878f82f4818fa7d3a2742757b016188cc753505f508b1286324249d80af47fa02d122a51e9a455254e92556be526b5939cc4048e9ea80a55361ea8aa031b6187344c4884aa759242d09455252cb1356a4c44d5aa4838a4aad96b0c39a2620f5314d64aab2f056ad62747499494b496c5d871b7c8f50b799c7452c0451d0704cc043e68e2ea4448b254b274998620e7320f3324e83a2f1b55a741159388dbe48dca626276134723e93c7484c0526b5688b741c406622532d8e9eb170ce5b8ab0f54253a599a9298b87ea2443a84c10b28aa74cd809091865aca49d87aa76531712d619255a92d66be55a24c9509585a02cd64c9d667f)))))))
(br 135
(br 83
(k 8 13 0x19ab3112569299e88c912879aaa42b54666be416df24f4549f29d438674d59a1031713af951866acc495299e84c4899ea32879aaa410e51cc53af9b2a847c93a224aa90992ab5192b33d548205831722ef95182ad433d3e59b111462ed3e26a1424499e16cd5992f0c15462ea326a8b91720f2fa88aaa333f2124ecc6162632f20f119ea1d52f512f9f83dc64f54e93d1063d8fa4bd2942c64f56088d20c8f5d84c90319132f506d5688bcc5ea3d47b3e4e6a92627ca0e41d324c50740aed0e0cf671279e95a49e32f90993e9023d51939c5d46262f50714ec64425ea27f45535558cc2c7c8accbc471534fcf9389ce333d097d353d8cc059abd)
(k 9 14 0x40c4392ebd13e54a245b8bd2a52e0e33f45d1e9d13d7c93e22a2de7af91294789acf52ebd4e88ba6a9f12ebd8095c18283a3c4f49ac04aa975e883a1c1c67a5bca5524953744c5e8f3014fa4c438b78b88badc9e93d4ea5d52041d449d9aa5d7b0b05087f46526f91770311741d76bd4788ac44f5047a75422a68749be449977035b9112f44e946932065ec053ead0cd4b8b70be4199a974e86722266a5c4b96e66a761614b33a3c06d6093b031e652b721c46c879e99a97499012b44a421e6e899ea4b1115a80c0c8bbd4feb311223c9711e4baf4f540d3a17b010bd4b90e899469d2b8fe3d4bd1eab78584bce2970e280a3c41d1e41d0e23c834baf43890689bd576d10bd11b7cc4c5297b2f10e2f65e25f13498569132544c833faa483a261c4bd3d50ebb1a23e9118a9f23e481c942fcdd12a34f8a525e9f10e8193744cb6cf5f259a74819a2285377ca8d6e16668a2446e521c622a9142888a15ebe44a66e252bd3e50a20f032528caf4f59a9e47a9194253e819a224c94a13372127aa0d521523c8a984a0d7b2f26a53e5240ca1808d1224b1a365f9ba8d2ec5))
(br 127
(k 8 12 0x2f5229d2d42f58a28497af6029f12f274c15ea9c6893da48ad969fc7c966cd226284bd8098a18aa92d4bd4996e149809e4628b35bc4cfe0f5549f27f3354f1b0c55e8fe18abd488a9202d112b50a021e58a53af65e3e450af44fc9fa857a59c2c465095ec059a970cd88896b149312d89bd53e20e8bb14b71eaa754849ab4c57c91d4ad1b29a4ccbc46d6f13226f5688d111741d22c515a19b3f839133362e8f19a9713d28b2f3599aa75eaec18d4e4f860d2d2703bc24a962a7c42d01509011221dcf34962a5c8da4e4bc80c9ce640646404bb9aa9d7a03acb4ef0b1159bab418e4ea71358da4e13e53c9d7ac57c8ad0f553d448ca5a113257c9233e6a2c50a750891a9e4fd258a5693729e97150975084dc5535265195ec062ea3)
(br 131
(k 8 13 0xd109362a7c3f4919e832692a997a9c53a7a66c6c5098a18a7aaa49f7e8c54884e98a2cca9315261d4831429185cfc5098a9f4389307e97b2b50c2c3a93e48b14a714f27978f90b30eabd9fc2d9a9715a5a92224e6b97859a5c8f0b59fa1c6895b2f49851d522467a9f12224e5e9762c0c4b51195a0627e362b48aa52223154a536216f517ac59a9b44555a62a467e1115396b3f0ad818ad244b55ea3c24a916292b46d3f53a7e7a0918897aa72065ea3d9a45c84b44478c54f851622a7549494b5a229c949b4912d57b3f12ea48c592c0e5ebb)
(k 9 16 0x56a8c1834b51a3646c9750851c9d1b5e83fc4c44cae35a84224a55187f4eab6070112f8188540cf525e4b626a93f92e294f92469ca4435aa43f8ee42b2442a062b49d8894505b4deb6a3a965a56dea8951b142354d4d4fd26a4d860d44ef2d22691a6abd3d5a213580a4aa32022a4c920701a2cbc449394e8f526e7e2265b1362aec3d6363d4fe112f55d89d304989eb1b25c5ea22bb9784d9ea449829c847b06962f492c44f59faee2649d1b08c9ea995eaed9a21456c448da96f5102234810d240b057a8f089204c99391120696112814e864d25113d6362168160cbd46a725227d2e4a50b3f84b49791b150142c3169a2267f192a39483ba8e17496885095a9d31451a9c8f1226495a7f18a11e8524ca129e2a9f7c89f2024044eab6527f07f809013e529629dc13aad898919fe028f81838a0210951b1451c2d01a4c9c09132692a3628fd80c6c4f48da134d2321de36fda48195832918a44d2256d365abb0a31a2971a2c149860a4c3fab43fb460228c9712e931fd8a11e892942f9093bb1484a3a30626d15dc0e5e080912a7314d11136898a5855b2d3fc9c5386294f2f3fc6c1fc96a25a25084b5a27f11a429224b4f544a7d8a3d4449832f53a8c5198a166ad07751b14598b32cc04ff03145469fa6694d3f5a228d2f6289f11e1f34b3fab489a5e1153faa4a323c2da7e9609134cbd36d1968894644fa5ec522666a5ead888979dc97b4444cfead23c4065e9b818a90ad4952da5a248f2269f7aaee2eb7)))))
(br 128
(br 94
(k 9 14 0xa317e9113a5d9462cd1557a0450b042ed4e176a714e5fa8d020a340a9cb3314bf4e835b445195ec54888b22a91982a32368593697509a4689424d83d54681538a7122689429b4b8a1204cd598a73441ea8f5087d4db046095e2059ab32c84ba8425d4625d422847d60a9c4e942b334ce44695e4b8594e88daccb508f34a742fe1e8b246a310f95a168d90b46cd29750887afc274935fad453aec47859a74d641c4eacd7eaf1364ad1b5fa5c8a91b4ba8d0208f29e1f1310f50b3453a8d8319083abcc52b44e9822ed02a73589ba6ca7518b3668611368598a910b38e90b4ce9a28c9741cb39aa057f0914e1a250a7ca714f276088ba3c4fc1c3f89d90891d4666a75d92314e5996d5e0f58784dccd0f2fa2a1f5822ed2e2164dc4cbb91a9d4643cb510712635acd023babc40a8c8d8831de16971064d4e224e774992720f3335a2d7e99)
(k 9 15 0x2847a92b0b7358ef1341d5ead0ada4899132b52b55e232997a88392e9327542bf14b5688f14352a0e6b0d6bf5783349d5fd25422dc5291f4b26aa108f46e0a90a9626f4b51a6c4eafdea28c56b34116bf4e99a46c9b5185fa6d2ea109d3592341e2614a6b10735c255a0a5a5c4ca35391b5fabc46c8b5f92e668a5243072829ac8d5e0a791d2d1b123a5a369b51bd5031720e8d92711989abcd62ed4e46d2709d8dc657e4d91b49c9189724ca78dc6542534a693b1910757b258a2844cdea999a91b1133591362abc2bc8b306964d8bf1829b8da8487a2622cbb1829b9985fcc636f58b93d53505097316367721e4b92730497a4a848386b62abc3686099c9799866a84c519a26a895da9e1ef595a7c4149722d4219a9ed26568592b0975f99a4cc2e1e1332122e22c9790a8443c979586692f394f642f518255c8929d9a13d49d3abf4589d4f5214149eb252e12f21415133fd26360d645d9a90d6c8b83dd5e431326a55e422fcabc85330b19a5f9274e53d226829fe9213285cf6431b17e668a1264d69396a464c549ca3c6e4219aa787cad5eb3082c6d2e2fc46e2682b0495905212bf8da5c18ab78988d83aed264ac3c97f1b16e5394a4cb0444d1245d0f3c8bf4ca74898c94682354e6b4c8630f3170a741cd689a653abb7a822a5995749e466b2fd32424c92644c922bf52c743592224cbb27a939133b92748e0e6b4c9f464a0a1458396649424ab88fa5b24a5a644ca44d60ee1ad3e47c8c479ec908a69ad22a2c1c4caccf2ad1392c9920979ea0c8f21e8987b42c9aa6642b33c84e62f132432b05926642b324e4d643073591b0d72b1670b5fa755ed1))
(br 98
(br 137
(k 9 15 0x3e49f1a25e93e8d89f51df27f0935f91b53c3c51cae136bf338569927b0c999a6d6f030819ac9ba069b33a3613b0f0fe13e852dc6d4ea91924487911b3aa2450a1e224856498df246d521f2bf29d7a22432489969ac5fc6d3ea309d7c9174084e946795e875122bd2067a8499eaa9224ea296898299c3391f17247074f8224d249be48184dcce2e810897a9269f0834993e2346d244794db456e29699a7f17152f511a4088120d52bd53aec11ebb1a27b22e4f9a2a50696893f150b24f87956ace920b2b311e23d66bd20627cad15a6359815d669323c8a966a7177075e83f6aaa6a8b5b8ba047e8bda289f13e49d1441a969a0f659a4c59a7e7ad18c917081a2e8135a7c4291e29d1746acc429214953a24a9d2a6fd0f73d48b459245433a2ea526e7b06f216af072cc414ce8ba0c16c42cf48252cd648cf6a75495517a3ecf451cf65da372528241e7b2307b1ae96466173727aa6a1e4853f4f5fa4f4fd534bda2cadf2af)
(br 131
(k 8 13 0x17f4d41453aa429e422a60a121829cd7f1b105548a94488cc6c7c84daf482a42f55494f2b3a8a92f4484bdadc6d3e2a45fc24549c4a7488a9345212365311195cbd92970914f44f87948993213590528eadc845ea42a8a7b27145504bd536422fea2244fd13f210d7239ed8e56414adc84204e629c913d8ad24526bf8d94d344bd1665e8fd7ccf47cafc28b2b3584f545b19ad4f2185abc484a71ea5e94f2baf84153ef512154448cf4d6af13e23c9f29c48cf4d6bd9181e57b2f0f253c8444c152ebb)
(k 9 15 0x11b10599a36a70bf8da069d09329cbf8dabcbb21e4b85397f1b11b5fa422860a972ee924249ebe47c93e3e54ebb2427c90584a5d7a424f914584a0a25ea925e3db2643730bf849fa48cfd8291b90d255e24a8f29a3e55ebf0718289b90a5e072b11e10f47abe6e26eaf41885abc8189bc3e165da3c9b09bc2e1eb31235797615f37819ae7a4aca6aa43f69ad114e43d3a4555e5d84da56812565d9e52ebd978af0835497623452a0d5e46d0b56c9693f5eac65da0d2f2b2062b72b4b8972dd769b2361e56e5488d11aad2369f216835792eb31764ad5ea7908338bd4fc6c2dc3c958d649a17030ad94e758d8819d6162f50325a46ca299d7b210a53c8a750bf453a170f95a5c1a25ea9e360f93ba064dd674d07725cf225d02bd858b315aa525c7b0bd5354e484a2bf6b65344baf68e7395abd7e2f49b0895693e46e4abf2964d8a912e3baf6173709321e8554a9d47190bf166af1a417697828bf0ea978d8af25e42246af2569728cbb8b9e69227cb745c59c1482a5c25e0abb26e4fa8d1229c5fc0c85c3c1e57a204599e64213f1b40d7e970bd166adc8485ab6bf40856e2e8112ebd2ccf2af2ec4f8975ea8e32206bf41427c20692b396abc82aeca36488312641acc9b9211070595a7c9092b418c959899c14adc84c94da5c9197699890a233321e99cad1b8291b51a9d52f5)))
(br 104
(k 9 14 0x20c6b90c1c419214da5c41e5e4767a8f0d67ec4c92a0e212a53892b4964e41dfa14a6745c84992974dafc95882cad2e1ea549ec5492e3997a7acae1e1666b0f61427ba5c4c52e0a5f92352d2735cad5e2853121eb30f554993050774ad2ebf8d9072fc849430544c1fe2628450a757e19295aa60b4917e212bf1ad3a44d82bd0c123a50aa60a2757e304d6f599a9c2beb6358579ad4e2433714e4da84bf0f64850545c1e6620ab329ca4c1c7e97a8c94924c48a84bd4e89abf5254655ebf8d8a714e9d14e2dc4ea9cf70f21e27cb3498a75e9fc9b8fd839075f8935ba2c24c7f4188b5f87f598d64fd4b46d4eaf89c545389d5789e89cabe265fdc526468d214ea917e81a745295a256f94eabca22849bc0cbf29c53b048388b8994ea915a23d3a14e45c4e2a4ad137c93f464a6c860e29c8f60abcea1e4a708f41cb33c9194ad073595d534770b3abcf626af1378193520e8994e4757afd320eaa129c97a7a40c93a0e8b5f8bf53a745f8b31dcbf9b94e27a5fc75ea1ad3d484bf9584dd663bd5e264d4459072183abd7b0b23245c975e897a7abd2464cd1b82bd54e2bc3f65e42e7a3d5058ba3c4853a485364f50547a5c3f67a2749106d419021b51abd0754f5324e86d46bd4d6a795856a9a7eabc8caf42f506324c225ca746c84918831666705838a2c64fd2430b17a13a46a9cb77a88ca74a75790352ece6b17a11d6723307579f441e0a20d6e132468832353aa75ecc626bb)
(br 122
(k 9 13 0x226a9095ce57a8f152ad117818a15e8bd28695aa52e9b0b222e5ec1cf24d44fbf532bf29643c2cd533f8982a5faaf0bd6687b54c3e5613244b346499ab3051cd532bd146a98d826d2ebf226a30226365b1fd9a4143fb35829f09898254d2b50ce4d2334c12629d4caf44fcf64da5645d460972da6795c1489a8d4213a609fcd6a999a9c8c9525b899a3c9097a9708f8b96f130978d897959219189f17a9799c1d363245460a545194d59a891214d666464368b73566a642329ab344d59b33090a347faf9079acf532bd24620c8d9589ea43073066613d83ccc1ec6741e6695c1499a8e62a953aec568959d5421ad4e037abe264e51966cfd1b19a5f94f0f2265fa656608cab66e8f26e9b19ab312e9bafe0613a4cacc2bcd62ecaf898c12cd073c860cdd468f20e4e92b4fc3ca75063a88cb356628d36971668392e41c973a898a6443d2f195253abf0ee5988d9dcb39a8cd4cd0f958bb232cd9fa9d7b0b)
(k 9 15 0x2b4a108b34cc425a88a2e2e26e06892365195ea708b9097a13d50c85257cc54284ce5b97a292bd07550a62f9518f957c2c13ebd8d94b2bc7c97a45c3c7c8f92f55a214a124cbd29d3f1b8a89d21eb315af929e25e560cf0f0a240ab66f0312e4dc97818a3274a6ad45186745ab5f27512e59851cb5f210f2b69b3781a6451a6e3b9153e4ea28c87cdc674e89d2bca353833a9c750eaa14baf617191364f87d224a14584b917495e85b9527313e5b9272dd7e8b568499931b0245428b99850c5cb32f636bf08ba425eccd162f45eafe3622d1b57ab62a4ac19d9a19cbd5fc6c3e450af57e970d61ce56334bf8dabd4e22caf0894589fc655e833244b95e2bd661129d2d4a11f2752651646c96a5e8dc6424516a15eafc2cca9334e61213e549a6adc29b277ca925eafd1646496a7af90bda28bd48d2406f9fdac53d8d5b55e7a534bda48bf20c3a9beab2157ab61623c7c91e9310620a9099d1a11a9ea649111a7947af44250691abd7707)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [] [107, 105] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
