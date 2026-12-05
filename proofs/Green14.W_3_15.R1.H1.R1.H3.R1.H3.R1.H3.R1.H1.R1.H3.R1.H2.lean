import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2`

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
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000080101000000000000000000000000
def rootB115 : Nat := 0x107f440000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 117
(br 98
(k 9 14 0x1030ad8fc0448636fb103130f9404f74790125647e02935486b3ec80a5e7ba3d4ac71139588f26e738e847c0480906995490b0a991c051310740cf98e8969034ae3a8f809cc89a16496068352afc40c8b20df61069189881c95012fcfb44c8388789a2c50d1e40c85a2f399ba0d4a1e485a068312f8ea2e4de36fb10e11f39404f3070ad8d91d40c4d26af0e692a0211639c7481c96922067545c877c84590e599c91b125486168ba36272798391b89abd2648d1320cb590fab91e8db4d32226f90738fa1e89c04479212fd1394c0d9ea71f244d4b18e448ff41d01949137ca148ea424747c9132f3aa2e1748994c0c94a42a910b638c694a2e42d0f394990309190bfc81b1c278558192942a2498969207755765231cff18f43909749790b98a4af70ca638d60ae4599480a0685b1e42204c723dee4b48d20e859950f3923e4961640d0b3fe427b9cd32b3047ce6168190b43dea7d9493e429e17398f8ff43d0150c3992547c939ca9c5393923f011ff1d43cef07a59394a4468f35927317057c9459c7e7208d8fce52d496030b1668f92d496870f1334695a4a6024045067325a5c1d0e2033721e2cca780d0c9c9fe8781e4ee991323c9668d80c7c33c32c5e722347950e02fb9090b25307063a1966234e609e54d0e16496061cd0383c741cd1fa2a8e529322a49983c057e3e4a9242264a98ea0294974819164190352d2d236abd763a52cabd243fd052987a2626ab)
(br 122
(br 84
(k 7 10 0x554790eb39055d1c5793f1b898a71669d09f89a3eab87c8491a4248d1f28cbfaa8286754f91f619a4a2a72993cc04a483aaae72113a2a0ca1c3c428f721ceb3928893aac8fa56c70faa325e91a4ebfaa87523c4fc6c21d869d1332424397f3d3aaad422ac31e729e8c324c8fa9e8a850fbb6a7aa487da0ca7a29d4f311)
(k 9 15 0xc307310e7bce51ea510a18c839c90739a7c47ce62f48733e962f4cf9ca8c1dd123988fc1c3b91f47c3e72ab2369791341e9627c3591ea5284c217f0739852c1d0f9c9131574b1465089f52984a3a368fa56808bf839cc20c8f578772428323d565188da8c991ee51ae54b3917e619422249957a16867f08f2cd221fd4e3e53922489ae53e2870f17f0711b27c4d5622667a444988167a8c399079caacfa28c46d4e55a245195e2970744d56915e88921e89be44057243d137c98447e022fe0e734e90720e448f244df2af08f47e727c8fea742cd444c7ba3d3e12139926a563895a4ca50c7908650c635ae6269f658992848e88f80906a50b98987510a6388a7d7e2751f23e8f2268887f0ca9f33c8f80b2c4453e8e89980afd464dc2872121e80a8cef1f3ec1494e954a19fe22bf1012e8cf23688a027f4493547d3f1355c9c5389ca9e3620e6e1ad7250d1e2244fce44e67aa59e44191f50d1ea323e4fc4d561ee8f6393123e8ecfc8e843d2c8592c3d2d0c7439467ba3a147418fa5b3959841cec8713a2e4ea9f0a4c464eab24a576620e65a995fc2c12f3aa644e51ea524e9f6584854f1b31e5624c4f94e75272ab09f53a663e4fd1b14e47cdc92acc4c84ca7eb2276a39cc7e1613f231670b0ab3c8991333951c7e020995195b558a347c7c1e63e52888a72f707921d1f3d42a9c25aa2a650a26428ea6812ae72b3878bd2644eacc8f9374ca9c51ca18d8b34ea7c264ba4050f449274faae26d3))
(br 146
(br 133
(k 8 14 0x912a7310aa2cd433588d3cc0455881d0d4e50d4b59c3c519664057e528a524c9f8b856cdc9d31d0e0aaba88f46a7c5197e20c2aa7d1a895585395e5f96663d1c47ce70143c1ce8ea1a96266551953a0e6419674718e8dd0d0a9f4cd64b7850dbd273a8a18e9432676f52c28d7f274f855a3ca7089264ea146554eace1e2068f3fc4f9e55b4909352d033a88f6384cc04419329f5f89f14b7b9d47ba356647d4b1cc41a7c4fc4c47a8c8093ebf55ae4838ff53851c1d37478818f76393d28d568f20615739a7cff55a9e8611e9f12669aac294d6c711747a8e3e13e8f9fe6b12d195222346d155124ca1ca30992e49abfe869bbdd6739)
(k 9 16 0x196ff1962fce628e72274b9226aba5c1c23cf232cff3de521465fc1ce62e50f4044c97307a58b316701166ff0b3439311acb323d47079c850c1c8f20e6b20e8991eab33c95b1c989424a4b935afc9792f4dcae4bcd649ace068d28294a8e2b547888a314ec308d5cace1e11f52d9621c41a757e599568d0b32369f428bf33c9f1fe97137c83c885aca725cc3c5667259494a8e7e90c7e022cc2ce1ef72fdfe2fcb317aa721e7f91d5f91eab06baab3c23d5615d660acaa27394c757e256bf18e8f67a36074308f0f29327d722bca72acb31ee7307953956484f759ce5221122bcab2cd223d5e8244931e8ab21cab4b0711e89123c7fa1cab3956969107519075fa427b9cc3de2680a1e2e60f4b4e9014a4f913e43907a089f2bca73cce47f859ce60e50c8f29cb387da50a41d0f20e1572180d6452d5640459c3d47290e6b914b89be421d5a17330d0f075588f47c3593b47c1d463fc7bc3c9da9651c1d673946cd44ae2644c834f87c91d1f518873dc88a068fa8d1e11ea5106ad638519dc8310e51a3d862067fcdc077aca1d210653ba8e027fc7c23e9f7cc4d5628d1109f4e98e5c91e8fc0490bfd9613f1125628c834e89f47c4ea8626f9156ff0a5286561429d8ec0caa832a8e3f015fc9c2cd3e56859a7e2627495a3e1e20c4fb2ca7236a113eb312f6596695c443f89d46d3f137c89f23c47c9c5392b479670f0f252d3b4e52951c7e020ab27e431f242cb242525397bacdfed3))
(br 82
(k 9 14 0xcb2fcfb22f1f23e265037da0e3e48bbec4b6929cc1d46106a90732a60e8587381d2493a06f95f855aa4a2d242ad1af989c74a28cb9c8639275c94e7f1568d7c9494f539858bf17ec71535fbe6564bd2d4e48d25b0b1465faa60e1eec72147c9728d1461d47b4ad7ea97d8af90e55d051d1728d8b9bacf52d13e3e51a9384fbe5a627cfb54d1627110cb7f90f2baff17e5753d4e54f0b8f9030ca4ad3254bde2631cbf2569ea7c5e88367a924ca7343273271465f889c74ee2ad06a97dc840a38fce6aa14635be65a1cd3912d428a313321399111471f48673433f8bf4ec8eb3c25b1f6585fc751f55be433cd640d7eb9468cb2ac5588f6389965a1c479723ec8f47d862e5533fd964858e6b1f6658b90cb458fa8c3587328c6bab896a8af988afe4e4e5214745fcf431cd72d85820e468f8fb41c55c7d465fd541dc8f5588f6784751f5123f3b5fa355301)
(br 66
(k 8 13 0x42c54a72ff1fe2fc46952b3286a781cac4e8a72be371328695a7218e7fce463a372b54bec5155247d3124453cadfe4ae06166f740c81cae261532f44c1074595afe0e16d7bacc9ea9d1f15e59c4c30d0e89c1e1f290a78fa56276261f72bb688f4a67a0932629f29ebe4cd4c4ad06c7b28c334c69a9c5693f130bf0d2b3468499e4bf44d52fb0b3468735b55307a2c44b291743e8a14f0f9a8a1c45f64b453cd63e1665395e4fd145994e46d5e50d1b4fcd626f90b32be5a21c9b9fe2a58e79054a351f3d13e4c953214b6ca0d27ca7c498c73fd3e7915e4fcb4478bf5483991e6959a366a09f349326515e4f9332d0a94c8af23ea74991143d130e6499a71f4f9e46587921d3e20d7e23e8723ebf1326b59a368b01)
(br 154
(k 8 13 0x3fc59856be54f0f1fe15739273218589cc3df31f17a2a51d558754f90f236a921e46ca5ee14e598b355a44519567d11b4f94b49d9e55ab433d1b93a742fc5f98d2921c20caa11d223eb3d4613e6152d6655a35f31313a4684ed2e9214741235521265055656a8c599468d9c84e50f55a34a9065a367211b5987a8cbf08d54c4e530723e448912a4ea3e8bf41d1f43d3a122ab1264f9569d968a907723d567d28a21c939529ca3c4e6868f92747a7caaad3c81853e51a244851355889d74ea9109ba3e4e4e63e89ab4448ab94851c7d137c9729d328bf19e9f0619e51e5cab44e867a7c634791347d0794a8c28e72227293fcc241d0b47ce6b31293091f398b324251c7e7252d3983aac95943898c3838778f91e44ca32168fa1d661d45541c47967575faa51b01)
(br 58
(k 9 13 0xfb44d1b17f0720e7313a13e652724e53220d3e7909f5591144d9639a84ff430b94f96641d1f11e795588fc451313e599574b166242fb55ce49e15b3915729166f93087daac4050e3fe42445eeb32221734b83afce68d1ee80a3e14e1565f4fc7cf20cb29e231f44c9e1117bc7d0139b4c11180ae53e4443590e3cc055a33cc332c39afd4208fa1a3e5fc049097efb11f4fc4d572723a46e428f8510be41a344fa84579664f95713292908ab31e227922651e22bf7d94922623e735fca4899475fc460e1f461c7c8facc59a3ebf0a7a19117d8a78f9e602a91a680a0623ef941c8fa4652e53012568f883aa4d349e9711438549272a572930837dabc5e8d34c8b949acc8894222d035690740d66579ac2ccaf2a60e7c869952b332cc7888a980a1e5e1f28d49c4c99e539f70305987b97aa63b0107311b030e655aa63b0727ea591f4fd4b40d1a47c48e8afb28b07257035490193c457f55)
(k 9 14 0xa928c698a39385598e833ca6411359b4d274caf44391e31c8392b49d1f80a1c34ca949e221ec8727e028f3cab469952939272a6823ec54c1c2a60f291527dc444393301aaa748989f2acb328c4fc4c5b53f117d84e63a9f2b5fe2db1122651ca60e2cd131671f2db07878558bf4f8cb51bec599564f53f137c856952c32fc939274cd1f5f873679a69f10e5f9132b9133589f8facc8988f8789d93859cee3ea380a342872983861c7e0241e5a4048fa1f2944527a5821e22ad2bc4e51f43e5218e8d88ace5e4450f12d4e62e23622fb25a40c46ce6530712d4a61e91a4e27d3f272d349e3f015190711a4064f115f820e529d0e623ca12029d27e867f1074f88327d3227d724ad137c8cb2ac41acc4fa56899132ae02f930883a0c4452b7ca7c8fc04e610e9f10eab11b45df68f89983a8e728d21e139469324fc44ff8fa261e4a31ce02d30f995a2645d137d890a2621cbf46aac4c91347d1aa306589f8fa654644cbf0ef4355a7421e22ad80c9e8a65))))))))
(br 105
(br 137
(k 9 16 0x294b313252adc88a9c7caae4852d10f157489390b4588a7c5994e54832a8e1e8084bacca30ee53946991663b916b72b625d039d95d2215a4ad0f50995872907ba5d4a2644b4f7a28cb48a5d66455050912b63e77a1e2b4ff4551851c55031170f538f74b515149ab8f5888c57c92d19675415d3454fa045683be4e913b8959ac8fa1e775b8569dc568f9505226b0ef9592289256cb4b848a6442912c30b635996a5539050ea82a94123519a8ac98c7ba392d40bd53f1b1662cc3fa8cfa40c4ca8ca7488a740449c418fb1551c3d0e1fc23ae96592b474d60b235cbc7bba506972568792b35a3e74a9d4a0d6a314235906872024bd069712935a36a76192d0993dc7c48acca09274894a4b496d050ee94fa7416c3599d0e1aca71053d5d3334b8ab9d2978e9035689780896a5c35c9d0348846d2da5bd56f18480896d9c7acad969719628cf9afc54fe22b4515d585eb2147482ab4914063e0fa7b07d3590e46d4e3fcac93a0691048a9e06ad778871dca71214a51d4b515749742b63beb31b8f890cf482d65412c96f2b31b9aa261e0f28b2042da248894b49ca920850af43fa4a9aa3490a1688a8243e6a75a492d4850f628892a444cc43aa8444952c599a1c929f2828754b8a147e4e914faac4050e515214b87ba3745117214f8ab2064bd6680a1c80adc56a029711b4b89aa631b429529fb488b1427f21c3f8ef99a5c46e6a98a7cc2196ab14559a1e80adc871de2431d404ad359669724a475479891b9aa7d1a3dc43d0a4ee072509aa8a7d558894b8a5cd54151ca94fc6ceeff)
(br 127
(k 8 13 0x11522af711b8287b7b84ed4b909ef39048ca52182c6cee27256a4c9c89cab6369727280adc16f4b9c9218daacd71f15331e2a87a0a277492732512285c7c47e7685c06422067b09c9464b0b7bacc82859c2dee90890a6424263ce5264151ea511b90aac9f7a89c95a9312163aac7ba42b320a4149990a7e3e03bced275593959c8602cb03f90f398a9318d84bc6c294a93a95b159789722ca528e48a02ab1968da7e422025291f54c860aef)
(br 122
(k 9 16 0x14e998fe63cbc29e36e909f4e5dea31666593e48c63cee7254c5e95349d334531e56f713732dee07b4c8c70a5639eceb4b2724e49f99aae3e29477a644cc7452d4e659d465a7e461fcc71df270e62653a638508faef55c8656035a5c8f5296e2dd324accb3bd565925e4ad1f908730f25497e7a75077a851f90a7e371103c946aba59219185e9569da8c9583cce5561e677218fc0431c88aae424852b7b85484c9ad56ef93921494a5a57110ab96ba63e15248971445214fc7c4fb2c528a723e2218aa790cae37051053a4a3658406cecb1ee74cdc4551b49d961d28b31e6e49cf795dfd1e2cc2646143a36a3b2c7b98f2b12d4550f370f73a66e4f5053a597274f89e9ee7496f370a38aa36a712b4e98eb39f93914627cab28d1e20a519d29f65c9c7493914165a7d4715a7882b1c47a8c4f8799cc6c8293951cb63f0b14626495a7d66455395149ddbd4e1522a67a93cac3bd1f9d851c7c2face1630c54c148aa72f716e4153ee995d4d1e28c90946ef276a705f8592f3a676b316629e5e3a51f2b4e88f105528999eea941cacef2cd8e1399dacc889d256e731f272ef22a5482a68a8718a5391e799c87523dd32b559212b2aaab7390ab2fcac9d92b61a9c4f946276a990bbe370f)
(k 9 15 0x1d241c2c5b8f72b2809d30547cac13f25858e91464f95725828ab146559ac51ce6031f15a4f86b51823e4b0111e8f8d70555bbc23c519d29f92851d5447c2c92c7e02cb11b9292127222f3992a8c8b88d5588d9289f62939584eae9858a318b2180897cae071d10e3de763dd0f2730b20a4e95703a790f13f1b0ab8b8ab8793b2ae0623e174f748819f2872764f94e42d06f71177c893c5455a2f1d8589cc951529c9da0e06e99b88f10e9f18e4e62ef74148ba36f913b45df21bc8f1178ea4e9f8584fc9d1b82ba596125aca1c32d5663c8465a7655ba406b63a1ce947843c4498a773d53c0c9391549d0e2a693c55d2f910f9091749e4a13b45d064c99474a862af718e4453147847c44419215388365cc53254846d4593a3c8aa36cb74c16560994e52735c844ca724951e49d3965a8c9ca3a2ae42e90a15062a32e22f70738d8cb639272633b478cb26290a9d324455208f93d053111e5389f65d15d3058f9111ac3591b53c848794e8a8ab90ba432e5a878ab0ab47a8c8aba46b93be44790f4858e48431cab95cc5322228f548a086ba2c9c4550f3174c15dea51019184fe4aab81a3614ee93dc8d8e947c0c81c066e1571111e53c3c1b4c74986d244c73593d0d7292b2ab53c0c40d4e24b0347821d568f29e1f01074a9481a4e87a9eab4792911f1b43d4f05958a72b51143c478ee878749568f95851b1c8d9dc92a3d5a46c87a432b53c148283ba8c82a3d561dc2aceea3a5a57018f851c9c146a1295d3152570f14e43d27558a29d55243ca59571f51c04202ab35844a8cab8f856952c723e661d2a52a447a9c539274551eab95c14458529ad1e1ac359ec3692287a3d560d72b11eab53c0ddec3))))
(br 129
(br 97
(k 9 15 0xfb41d3744c89c14284d628d1e3dc6b59c944392567a0a28c89ab652691561acfb24a8ea0a8f569e451d562ccab928919ff554965282ba43591e598fb25eb3a592b3ed8eb91d2359f6495664a4409fe46d1ee9429374ac4ae428ebed8f5f2363a5059588d9de2625cc7071405466f0d6af23a82a3df72708795b0506947542524794b5413ec542accf52a0a77899553a4749471b22a8b14a3a62aab83874874c5505899ec3a60e476271b08550cad4e0c795a144765628ea5ca52d506271525705598a322a568af3abdc94915474ea4acb982a4c24cda224559de424ad8ecf7daa45382467f25297375991b838ff21e7fd2c59a2c142758ec6e2623d33075508ff31d6647a4c4847fc14e6a7958aa8a33289724d732f07d49abc63a3df6b715244d5a33d46539151fe97a672513a7fc842530f53d2c87915a3894c3c90a6294d1e97133d89d22a1d64282bfc2748643d478989d67d2d16263152732528f3749d0f21e4568f13558ab22c8f172458a927494a850e21c8aba498ab30547ccc4a4b931cf631d561429d2ad164151ecf1562452139a9e5622aa31424e9224795c4bd1ecf7d9150fb21125518eb39165909298a915aa82bcfb154967291094a1d4223d4a21c8f31d5653cac1729d888ea29cab2729d928b952c04d6ef)
(br 85
(br 99
(k 7 12 0x24e878fb67921415de910cf7d83e8ee3586b39c842b8be3b8d7274c5de19d010fa46c757ea508ec9462c057e24462a2448a0df6264484d69110e1ad232777abc0469ac89a1afe4a24b21414a188d33afe5651c46cea489ac92c2ddeff)
(br 44
(k 8 13 0x808b988a3b550acad2ef09d2abfd0e1d55e16f7792ccf24289c9d22272ad5cc947487d9f4ff0f241d7f1d2823ec4d52283133fddf1515a879317f8892b522574ad5cc149683ec85fe25c8323a4b6428923aa157b1495a0e7788720d7e74a4250483a1c95afc8aba4959d321bd8a19c490aae88a4b0b15d8997e25d32c51721ee42ef1152232d43888a028723c835f88321e42a92628aa4a1954190ba69e3bd1b256839de871f6445de14f3f2aeef3fe57052567d89977c845b91d486861272bab91d83afc4c62a92a423fe56e93987142c5492b859279b9fe8725633d0f3fd4e7dc8492a627fba672a5)
(k 9 14 0x3a474d9642485132fe5aa523a14a44c4ce996b147d9fe17eb73be624c55152477d062628f1374c5496a424ad5746c998ef3594f43a089112289266b91125cd5c2054a518ef48ba663050e277883628505597c9d2911053aae48e3fd01474e621e8ed24939df4114380a1e95d65123bca30cf77c84e99cc94a7a1e77892d3d371ff2b18a52a62245feef908489325cd3c5c9217fcac90a527f972ef29e7f9721b48377cc60a173313fca7925a1c757e2174f2fc48bbc94a4219c752464aff7490f3bc8595e879df252863fe4a33cff959273fddf2116653887ae4ff959592635750ddf050917789129c48bbdfee90ff2e6568093313199a43438eafeee430ef17e6796e7d89874a427521c11b213a95a5522a7d12b5fa271d7f889242c524275113484ea4b5154850648513809f43a98b1d5788e9d48595a46c943a95b055c874a2e8ed5451a421de8953e27252423be260efa3c4dd3150ef898485de754c8899de7557c15236117e1cc7717e7497e0e49521779073bcd609135bbd4f2564ae9ee9048a9e7e67ce6623bc62c048392124a91779ad5e3bd074941df1195880c465a17e359668d1670b92d3c446aa3be0a4e64b315c867a1f432cc2f99f2b41c628f92a54a11aa52ae755cafe3a4a52124250d4f2b22a4c47724642ef7f862c75012441de7d2462a2bd8a5d2424065a234a98e92b8288e8faa98a88d122ef9288087919caf8ea4c9ea428ea5a9762d3c4889eca61e4750f9285b95f1d43c4b5de918a88b21e9721eaf62a26274b)))
(br 89
(k 8 14 0xeaa93142643ee42755b92531d1a18f21628a912263b155f1d1314b5228a8af2458a4acbf43c28ea5aaeb78a844cb58a7d22a2050a3161e912be5211a914ec4c5b8870b223ab721c931ae960d72b63cbcea0873dceb0b1eeb711e87887a58f763a364a122b7126a91224c58e87a360ab9143929474762628f134592118a21e48ca53182a2b1312256c96762ae9da6e3dc87922e9a1c96164947d47492a3a61105496428783ac851d4152563843d0c9348a34aa87b1ac46a4e4a82ae656ff)
(k 9 14 0x1055cb1c22a5723cc7488f7528a541572b70b918a8148a6663913272f79b8a531e42af0ef52913152236428ebfd7e0772fc8f34882cad135492b21e6953bfc3b91e1059bc9d136294e911fe29d050919b87fc2e56e93989b8a77fba672a55b843c1c46e42fb2528d8b746e42939feef10b4189c96f2799853c0483908fb24274c9d233707d3146548841adcc52e8a397a20d6f2144c4d5e8b23644c8ea265f48844e0a755c88da0a53d0c6291b3ac4c1d505478b953cadfe13b1d0c52431d49e36a512210e48ab502236a54ec4c446567d838ab48da748d928a5a354a44cfb11a54cae0ab967882898ade421424c56e758ebfc0b6a73a93ab91fe1732b828cf17305468ff2568e9cd8aa55f8459138d88f17c82cdc6d485f6a911e4188511e5c9d5057dadc40482ba66e23a2fdff25a1c2c808e923aff99894c051d9090724282a3afb2a2aca531348b155e29485a36af404809073710185afc3dc98c154a2744e9d4979eea514a46c157220ab94192511a1cd8aa55fcad8e93202779013bd5e3bcb75c85b91a3be4e276a5b3e269111e42d5aaf0c7938bf8596eb99287dc748786b488875688dadc2af4b94a36ef3e8874ec4e2a18efb18eef1f677abc4a61e2bd5a19f1b48c4cb9828679acbf13b5f84057e83ceea641cef8d9bc33cd64c4b9779015fd2c85a025f89c9c5017d92d49d3177b1d4aa3))))
(br 141
(br 97
(k 9 17 0x4441fe26f922afb1f292a42ff0a974c1c07faca9d0a49cb75288529d53052264442ad5f3fc4dea3d4958fe4ec54a531df63a418e6a9fa8e0e11647aac9087f89a7444ce95599ea52cc7412e45aa4fa22c9750882a5c8b12ea3838ab1ea8f93983a8c1eb2d44c151e4151327f1f092ce51247882cfd0b4310a5484e4f3352a52f2b53c3c3ec7aa9e964ac3ca62f523afb978ff256fb908a7152fb07f5288f0fefb32d563ed5225c7f53bfc25d5653822e8b1d54c1dd228687a9c53b2cfb7b814e5c9948d3f92e6312e7722c25cc625cee1527745c743f92e45c3c32d2e1967d3fcae2641c4b91713172748a79484497ca2a5290a9d532b829d44a5250ef35898cb8a86594ee90fe2867f538cf3bc4df24ac748ef1f2563dce9a1a9c4ae5e909ee29cab74b2c558635392514f3512f1d3bc4dfe514a508d9cc940de9d318a1ce4e335038cd52e8ac4c539551572d3887746ba60e4b428c57942e9948c74ae3a1f4a11de434514632c559c5d35507b9d33732d139396f157d8970de4b95e3f88efb0739b9dc1c537398710e3414dc579474344a3c8383acd63e89a6e4a521a19292435995a9e0a9112b978a94c43fca6264ad1314f297487494657d1450c445292ba2c748988f2a48ea527f74c55f65151d4941e67254cd43bc4c8e8a98aba60e4d5251158f93583a4aa310729e6a26f278aba409367974cb9a88a9749a90a8ab2cff137c8c7111a287cc4e6a3fe4a777b9514d4a0a522347aa2d2c226afa2c9c7b996850e93fc54428429176d8a84691647a2aa60aad)
(br 101
(k 9 14 0x13249a9c1fc8f7a84b8e93fbd43fc4cfaab0934eae47f88f939dea508f33d463d48f0f99aa2acf0feff55853a643d5255ca4c4e4e97a99e4e4e97faad3a2e51a49d0b0a3216e94799e4b52c743992e24c50d32499cc3e4e93993249bd54e1357c9fc4ad4e07fa2ba4faff1de3fa7a1fe268287f74bd5563dc4ae26495ee9320a2865052705127133faad720e68f25c499394b9c41d273538c74989ea0a45dd27331d1f0b3bd4a7512625d420737b87374a3c468e977a5c46837c5ccf38a4d4a294cf2267f9133d4ff38a4d0b538971fcf91ea8abfc7d895a4dff2123a475f68588d7fba454c49e4a7aa2a28446ba66b2b3fc4d560c64e956678f55ecd41ce0e45d2e8d1157d93123deb2724a8fc2c7aa4eef51a44b489733c7f949f24bc8aa1624def27023526f794820493678971fd5735455f313488063949f3133faac1427cc4c50bdd053fa4dfe24c679dea34e477be54a234a30a2c14fe931263dd1346835a354a2768d82a5d72ad1d24c9133a5215e8a0a6aa198c938288524e48512bd0b66397dea3fc7aa4ea30937fc8457dea3e50b8e8752adfee922a455f650dfe2649aa3ae97a915157357cc4d2224ea344c93c1539226f910511b13af88d42e3ae952885cf43e49693a8c7c88d4b8f94d5253d4ff1324e25c7fa0c15729f)
(br 81
(k 8 16 0x44c5b99e4e91a1ac8f52c1c2e60e2e63e23c838a577ae4538a52f5def5258a727307272ef57844bbc7787d294ee3d89c3c4e95e07167a3d4a4147da75729f0414f9939393e5ea7109cdc5ea4144e55947c2e4f252e63e1dc2bcd63b91f2505599f5523caaba63a3e4e97a9c455ae60e0fa358ef27155939c45bae5f653885cc4495f327035cb5357c83e8d6ab264bd4be7290bd5de2bcef1dc1de4a9aa7c495f27787724e6a414f5ae93c3bc9c3b9de1ad3e9713e778af2dcef3ec5626911f64560e0e292c7c38becef93927139839f6711f3253bd4a47cfb3bc8f9f6839deab5c850d029f0e9528ef3eb3e2650cfb0639aa17070fe27e6b131024f8c63d9353fbbd5ead)
(br 85
(k 9 13 0x11f3bcf91255c8a2c551d4955f0723a8a94398bfc4c922499114491d4ac53a44e654c53cac0fe91a1bbe72f514e8f84f9cdde7d9110ef9c93e7d8779d6224e61e797acf48f9de2568fa9c9ca56ef077a1c3dea1de27cef1f7f83eabcff2724de3a0e72b7fb149ca9415e564fe739bbd5f7210714ddf60ee35a4c48a5673528a2c1c9bbed5e47cfb03eeda5f95aa447cfb48829553411232995a4c5494a4887314e9194d0dfe0ef1f256a184fd666efb29c5166e2a527314be53c45ea0e71f3ec4b88fd14e70720e49df6af11fa2a4f111f68787f1f6af1f68f9ccea56ca57305286858cf0e743839f61f6934ec85883a4c3fd0e3a50e773920e24616246764fccf8e9cd4a25cc743ca19fc4794f631394794f3b11f2570f998959fd265f0ee5392b2463e1d5073153e737a94729cef20e9581d6da5f1c5f733045cd60e0ef410ef458f9f617ca29c52595a4c494fe1cd3e27c94a6a629fdde1cd250e6ef3b8b49774fe8a489cd4f437f835a6e26a7d13ec52fc1c5498afb06348bbd5ee90773f9161153f9f6561f4b92bc2bdd28b8e91d4b47ccd47cd2d271d315488264fa5c877cd515489fc4b5153e83e9d27f22aa748a2c8ea1e4d44a5413ec5522af2e88b090a5c7f3ecac9a99e5c82cd65ea03bd04fb217f8aeb155f1d2a629d3549d161153e9fe5677a4452e4a18b299a8a1cd4c53d65a4d49ead225eb2f590c3d1222c9708d11b35278359fe4e2832d8a92e910ee2b4fe0e2ad4bae40d6b912735a2686224a1548e95e89e855a0a6a476ba968751ec5f1ae428962abd3f13)
(k 8 11 0xe277bfc2963a4886b4fc4c7f95a4154ac70a62f8909d282cce6e4cd23778ad15257d8b1d89abc314ef528474bea91378eb155ecf18e3dd0522eaf31d1e1d282abe0e3fc8e92299414245ea1e5213a63aaf5388e8753ebfc2663a4e4ea142754153ef50be7fa269120a1ee89a0a7f3aae40e61cdd31d5287bd14a511a568eb055c8a512e1dcfead22a6294b1d89b3c415135684f9d5722448505f4491e27d535c9d56e1218e9d482aaaa2ae48f11328ab93aab5520f31d4e47aa7245e3a5f19e82939474bf370afd2e3b1362abdf693)))))
(br 123
(br 101
(k 8 12 0x18e4e85c54929424451331d4a2948aa45461ff1342d674708d1d572529ea8a84964e4951aa58b820492a3d4a12251a3d731708ba3d4a51b1c9294353dea495feb385ce4898bf24dfe11ef5049c86a6ff5388d0c785bd4829218588f0ea8746bfd6642c4392e8d09cc2e4a9d5c890c148aa0a24b054192727093898b982a345385f673254151547882a4c90a0d7e2a29cc95217fc2d4b2b22a4560a26648a5c930eea39381264f50ca45394621cf250c9461a4f110932798f1512b4998625d73053f92904b922935cc5c1dd57948a321cb392c4c0d3453287f4097263c451a1bc37ae47f2929cbfe16ad)
(k 9 16 0x4c4af24409e7f31d1e49cd698ae47f9725f95e2fd8ef518e870c79c8a195a644785ccc58e495155fc5c639315c9257a8bf31c93ae6570519e274b94f935275293d8ad43e764947aa9c24ef54fafc2fd3f1385a8c455fe315ea24ab94c487bd6962bc455225ca7c2e64a94c3ca2a2a173314a457d1e966b0a9495354e9254c448cd5fe28f2526f35b58af26a94a4457d1c236530fa59ee26314b726a92a346291a812744156e62915416a64158ef524a0fab716c7ba28b7234a99081f6728f0fa970a9469ee1e2645751b292a60aff04696f29a29ea18e44e968d928a92628d82ae65608d9cc9418e8d92a0b3124a9084c9962b1313998965316568a82f493236a28545426487a1835a651a2e4a3390919c8a27392bfc4e9254d5314893112263c968e4d48aa9642c961e55d0f2e4ff31e5624a2761e4958e5110e5e9254c99672f585acc1ec829ae3e1531521e2a54e8fd2e46234a1c3c5188d087468ff4b569ac888f99a8a123465948ff1676b1fe67d2e8e252b3879ee26c309caccc78581668d5cd1450e8b139485794b3918f0b44e422dcc716e2728362abc5289f11a62ab68b131415287919459a341d566b7a2ae45b867a14a54194556b0c28ab325eb731d0628cc716e62d1467ccc2a53d18f434dd07214f8af0b362a165f18e18e83578a9599d48fade72f58891713713e8339c842dc51572b395cbc4696e2dd5e0be9ba7ca28af9b98e837a9862535d16e5b51b455cc460a1494dd3e4dd06f516ec304fc2c9dadcca18657cdd453c824cc39bd443ed245bd141f56f2950ba45b8b32ddea4dd5e1063f94663aa4b761ce62afb))
(br 135
(br 97
(k 8 14 0x2b282bbc5ec9e4d5df13041507338394720b3377850ca49493a832cc549415142766b493e843a75436b89a2c3d9294951644d43143319ed4e47c92a87135984ea1c43a668fa8c21d724ea9c1f288a1ca74e88741572638abc4e527b2661432924a9d89a2ddf4b04ba2b352a5430a982a0e0e20c2bbbcb310e4ba9c24e54d060a5262a2a454c1e6a5d1ea8292792845cd60e2bc2da1c7fa1a2626ab0835b817cfa509e52e1425492e63a0c50d524a542ef13a548a955846a5ca95cc1d0e3d4086615598e870b94a4c245513054783d95659a1c8f24e9c844c160e978f87d1722e41f6528b4e956ef17222d3a165568315682a3cfe284ab0a12a5170715a2e54a27259558f53e48d2ad4283678565f339214a94544143cc066a54a5d4f2b)
(k 9 16 0x33cfa8fd24f924e77ba55315a33d222855e33c33e8a1123fade2a653eca4a594e9d0ef3dae454c9c84090ef5a1b1d1e3d4b95384e5024e97263bd5df0b20a88a7274821d727f98686415114e4e908f9d8e97f8ff0a977bd50f4329925203352721853f1f3bd461732b256f51de4795362ce482959999472509ca2af595ba42e51d29e43bd477abe724749ca5af54d553434189721c5710e41d2e3197c52ca1aa4b63a52e0fb3547d46770af9993551a0c4892ea7121475277a82e64e54d05294b60a52ca90c22e47d54c1e6a0efa09f4525423ec1c4a6a2e98a974928a99a9572b32524e47525486961d553432c8913bc8d0c28a9fc3aaa5422bc54a1d8a22aa5c952d74833c94414612a4b7430eea38fa7c28203d3ed5e7b2114b90c743152f2d7a9754f48fca4a08e9accb60a2e52729250e8294874a3eefacd2e4a5a482d640fa77a582a9dd53430c2548519f4c54bc1e6a15341524e903fd25358393520f41779f62a8989aac3fd1a6283d57b35314a95393b1ea878f90531c20a7555aa455b141530580c7c4156e21d8a54a9c2343a9eaa9438b72a44ba360ab91d22a60a48454c154eff958a31ecab12e4288d2aea1aad522ac9728d6f5b04fa049d2e4964d44fb144ba34b6234c52dd16430b63d84f96d561ecb78b6ab92c7c4284e9fe94af4a1aae6a5b87f902856289d2e552a7898928ab74c7482ae45c98e4e4928bda08ca5525a81519414d52d10b25828bd1d481274958ceab74bd4958879292574bfe16b3))
(br 138
(br 133
(k 8 14 0x156e91573147474bd490bfc479fe24d7e4c45fbd51127274a26fb55821c7d5faac89a7d961f6ff1d2958ff838e97da26ab10e083a49d2ab3eafd17330e9226994152624c8b5f8bf23d1155d561d28f15a558e94f9fd9727226245332048f418e90fa2fd13415f674a042af1335913265f6ff1338ba3d2627274a456624abf2a64893999c1cef13990bec838a12927dabc4c4e5f65244cdf677ce4fae955abc4ca922ce72415d21f49caf454a72415d2a5478994e4e94e8f54942793ecb15e9884fce5ea52c389073f8ec1c0af4fccd3fb0bec4c5eaef0bf459de4c4e94fc4d56a31660e6ab156ef0ef3e89f52b2c7face421eacb09fa4becef51889264989eb110ea52c957e4c60ac7)
(br 125
(k 8 14 0x7f9873f28c4fa725689bd8d3942abc41986c711f5985fbd459bfc829d2c39f8ab23ccf24c49c842ae7e3a54b9ba267f5788f44c1d5ea44cfa20ae952aac3d516bf083398419d47d5590515649ba51eaf998619f420d5647a9546106af11241b0cf50a551ce40faab7a89722586e963aa41fcc39b8a309330e72ffa585187574a2691116a52264dd064fabc1f5219cbfe6630c35907331870523ea318628c95b0cfae963adc31e0a5f888a65464cc8ba8dd24dd234cd5e1223fcdc2bc8f74b1c74a3ea3618618b72acc390ce5fe89bbc4993b658c3116b72be6e2bcb714628d5ac394822d4acb20a94a4c51d5f3f8a52a4a139b0c4a5054ecde4ee3ea307f2bd2611e971fd8630ce651dae8a48cb715228c18e6e8f56b0d8f27)
(k 9 13 0x25ca931dea3fe46b302dd8e6b8f8a33a4b710620d16a9838910f645ab44e45f45851ce51f5b0a12bca3488a39c9ac33e0e837781d5eaa90ff979d222c244d6af28e96ef918294ab2a58eef1de49c7f15a22d4252bbdd2f908b16e4a5df3374c1c3be521455694aef74842d14a52acc754c1656c31fe3fe6a1eaa31fec7047ba60a19ea511e3f89113aad43a8d861f2a528deb337789d264ab2945692b01a6ab3320e62e952c144895a91bfe4ecb16623aff5b9311f5de29cb320a7aaadd21fd9627c4f9fc912cccb838a92dcef1295496e77a5c658ef083cd5d24faac5593ecb3fb3e664cc779ec8e95a99a2c328e93bd034b0ff54acc99852a847d0fae9a38a13a483b3e3aab5792b07f358ef45be45694a7ab2c525417a9f2282f992aae4e2827ca747793e99a961027d13e9d7c8a582d1c2bc7f55c5fa2d56116ab528f90fa7f4ec7454a6a4ce823a4a9a5855ba42ccba65ca60a3a52f29735157272524e956ef7cab54713)))
(k 8 13 0x54c82a35fe91acc82855c7d23808ff4042a5670595b0c7794a1572722ef51dea58084ca960a24c91a9446acdfecb20a528998a941c45ea7f9434152211a4e94a3141fd06a97ac465614ac30895599e314b70f2a93abd45794b179c94349c7d246619669b906751565b9522dc912a4ea2a53af50d6a51434cd565991141b163a0a53163b434e602fb15651835a9452862ce452d0ce6ab28df6286ab25680a4c4054aa35f84c4ff39aaca37789124e7d0faa313b414d29c932a565892abc132851d6722653992bfd670b))))))))
(br 130
(br 94
(br 103
(k 8 12 0x1969f12779a2caf0a530a8c28d96f710965913518a76b8fb28d5e43c7ba06879631467125d647b92b142cb87cd5872910635e067989f1e6a70839aa8c79a96161ee9f2bdf611aa30e91a48799a4e20e6ea5659cc43d963cc87b2d6a4250f40d4e10941bed5e2b50f1df0321e74a3244d3784bcc20e121d284ab50fa985786b48a12ad43e530b21287b2d46811967d84de4ea3858fb0692671952b2c29666c38a880b2dee2168b10ba19dea3094cacde52b0e068f14e27ca76b891294af232494204a553c6606232a779b5d1624e898e6a56588990926f2747a444560e659090e29bc9d1ea512222a6b8388b53abd464646b9fc838a757a3a50e526f15e32d464654e1196ba9ce6147371c51f5909098d2e4595a07f56b2c56a3d465783c9126311e7153cd423c35cff517484891e718ca95871b)
(br 83
(k 9 15 0x32c35e9713296f30f32b54650e7e2bc7995aa3a5c2c32d5aa38cb42e3a79ccc858c344d2e42cc3579072021ce321cddec31353fb2e662128ec2d1330d471512b2dd0b599961973561894c2cf30b7459e64a65685acccb408af10a8aa530b09a90e56c3186cb4792b30c9aa86cb7f8c31353be26870a5438779b5121294390913d1313112c33f8b316f13226f345d2c83c54798c3a187ac4cc31ea6198e6a77a5d570f0f510150dff2b59873424f52564ee024050fa1bfd96464ff1ff0f196194ffa1c058642439b0de6f712e50dfe22c9712f430e945c4d4a4749f3993344c54e6a16e86ff13b99a26a515f3fe3a736589715123274cf516a51cc1ce7a45b5de621e39bd40f61e4548b23d5aaf5184dde6e90adacc7c4f6b28bb5c4750f132d72b6b27f921528651cc94a3c8ea24528de35ce925a14e34315a3a4a1799ae42484a252987cd447de66bc65871b07b579ae7f8a53fd564cd290ab569af5307b22d021666bced1e35e3647452ab4f355cf443986212ad57a8e32424a1a8e8e94784abc43ca7a3d56a507b5792987b5e163fc45906a50e626e8f43cff45b5d6e23cff21e95a4aab1064255a6bca5df03)
(k 9 15 0x2acab8c348a6630cb34cbfc6ba269390b35d1d45432d465a96f2747834a3493a45564fd337fb4c698c37d843a8c5191a69a5d9610313efb57a8c1ea8f95b4c79b0c4ae523d4af4088ca532b7facc439867f9e6cb04893359618d34781cc9795acc47b2dff0135bdc579ea6b88f11e659af1b4c8579ae65c6dd2122ab35c47546af0d3489aeb7949292ac69c7c9b93755a0c0ba8355bbcd71424fb2c4de4e519a6399968f8488fb5d134744c8ff4bc84618f9559fe22661c7c579fe61a3cd794c3e0223ea306b8fb4cc314256880b0cf551b2dee41d1b44c23e362b4a189aac12b098f9de898a5839aed30e614a835593346c3e54b2b47b0c2b58613e997fb2e2a7f2521a48d18e367f88722aff26a7b8f74691577b0d421064cb5c79899699cc50a456e11691236d711e8d834c55fecb0d78d93b4c444eae8dccdfed34f887a5c42e4e819097bcdc6192140d0f6b83de3e735090f1ae87a34d32dd2f291ee5a89748887244c387a3c32da632d133ec69c1e2a7ba8634c2dbdca8c3c2da7ca1a5e02ff59895848cddaf0b080ccd6e85884c2d06fb0fb7b88123e16b31ee23cfe77b0d5e30c8dd7443e2661d2c899e661c9c4ce367305f79986899096590943d1a17d6e77a5cac8973fcd2398f343d861cc9749d22d31065b91b43d2721e5f1cdea27d0f439090ba93cd47d94b40d272eadd2243c48c0c3a5437791e7dc255f0b22612f079089799847cce4e0ee578c34b2b2a1c9c3493583a5e1f010ff1872b43e6216f1d23683a465226e89c6d5713f3d84c555689)))
(br 86
(br 138
(br 82
(k 8 13 0x4dcff1a665b1c9596d898d72829ebbcc581863c4cd78585598f3365d5c6190b3ed5e30cfb25c32d0ba99f68b9989351847ccda7070a74590334ca3b78ff0af38a6f451fe15f53a2de409275214a36d49c6c3ecb8c4e4e55ca9c6c8dd148dd563246c89d861632c2765b4785b539971f2c313698832a67f4d5451a655869a7d1f3d26e99d55df090c5819f623d860fec33ed8e3bd135588c9dec76589312719126c50a330e3e7da267f8dbe44587f6187f51853a2c42d9ea31464fb4d024ad0b3ec24ca38595328da74f0a369a7d1e33ca709334902329fc458933f9741fd462265b69a7e3614e8b1a689a5c21d2f170d2930cf859a66299c348ca19e7d9d4779948e46c8b2e9fd56e9)
(k 9 14 0x62acc8891163b2c2042a622c7418e9222fb51862a0566af07da8e6e0fed328e36d715e21d965988d9966969bfc31c48a055e0f640c4c93a2644d5e103516bc6c40887aa281488ef41d1343c2d4642596cf0674051e1d2839d4839d2b59744f946813fc539133fc250e1273ee664184d21274976267f080c4ea6a71de464e926b292e8ef3e52716aa7c4d02cf48aac55a1665883a3e3faae260fb67a0483a7e8f88da3293a059e3ed1b22707174feab48822e17372371941c4a63a4668b2b1665b4f94658a16dd313236b09277c87cc9dd28c91b84bec47509408fb2130b3a8a316cd28f578ababca30d33faae3ed47290fe51a3dae32d110af17c6980d148e8fb32cd3411f63dcd365cc446e0e186261379fabdf72923e46df7090afa2923197fa4c5488cd14de29c8f22dfe1a68549887116439e47f86b6391b13154bfc84b1cfe95035b3ca79a8a8c047fa4e32778e918e8dbe4fe912e8f708710ea323dde54b3c43dde69952a70c718e55a37353fd22479fc3f9a6933489515663a1c8b23622d8e3bcd3479bc5588720d8e4dd1b08354b1d2a1966b9fd1646c69d3d1f350659f67f4a87f47916ff0fe0afa2a66a934c7f7f87f47a4ceac3))
(br 123
(k 9 12 0xcf126b31a659a3e7d90b3cc798a5c9616b332d0f091262168f518837d8a705b8fa568f6991b12751a059612b47b4c81a8d8ea521285a362130b4790b2868cc0d4610992c2c9ea8b2b5984250247cf449ca438a4e49e33457dabc35a4a0915151a49d4535cad6652d451acb3698b32324c6d250e124ad090db19a2a4d96ff07531d2923293d15f61e72b2228cbec1c64a8590911938d15f6af4991b10392c2cfb5188329c8fa568f12b47a344be3e145a7a9c8f95a4da61a6a50fe35a34a32d284849eb3439295349c34d6a57cff4b077678ff33989314267a1fc2fa344ce2e95c644c6568fb4c3ac9e8a9365ae492a328f8a9166ff23ec7232999335163e939aeb62cc3fcb93b98e69c7e9628b1f8d89b834943bad650994919a29941b47f5151b49bfc51433ccf3323e7f4988751ae5962621fca3949192347f49e8a651064fd31514feb925298b1df6c3)
(br 129
(k 9 14 0x157372cc7f91d57cac618914750957bec579fed71563fc91598ff6b848accd70e2fb5797423c48acd1a69ad45995e2e4779095451ea5558b329e28d4a28d728f35c50d7284a324a561959d26babd270b095b0d5226e5cabc61a3c47aae321ff4177849916ff1ff6942454a32699565d2d65235cc32ac53c35d5f1349ae47786d69a9452902478c316aaf8d869a3cef55c267a14a1265b5cd0443d73311af29125b093f2be7b09858af11ed721669a9447a36c30e95298689aaea2a7051d8e7fa456620459bfc296379b4b534a3a16b2948abc5786d479fed7499314a55609eda5517c853cc5d34f1063fcab498ab459754ac514e6b8c718e18ec51c55efb41848a9c444f63591131d2995a1c959f653d8e8f618a529ea71292373d544d71313d84a52ef0ef949198db5d460b594c4c16e52d71f70914b6b9f695a3c1c5097d8b0ca53d546271b2861ae262445b6b847ccc9123223d525b11ab59582daa519143949c5f6b9499191f689d4450cba5aca4498ee41863dd69e554899df3d84a944691ec32aaa7aea0ce8323e4e858949c48ca6294dd485cb68677ae556cf)
(br 132
(k 9 14 0x3cd1b0ff236c335cafa18c32365ee9e2eabd522c2f993bec32cfe2ccd757c4c1276ba8cab898a37d8a34cd27658939fc9730ccb8d8b92972505b4795335d6d1b0ff5291754d72cb69c7c77a329885b0b6d30b697172a93a88d972d31a6cb07fa1a3244da6ab08e2e4ab2e996c33088d92eab2968db0c38a3254b2c46d2fa2823d4b3b514b6d38f8cb34c10b4b6189369ae48f1960b6a5699871b0fe699163bc47ce2d3a592eab9e8f31af1b127131e68d8975598625d9743186ef18647d26d3186a994a9ca5a4e24e5a35ca7abc5198e928559fcd328c49abe5b611965598e478936b8a327c47a4d5f593084d64eab29c23e9e2ce3e2ce7e54d3f57a4e5214b53d5715f6d42cd43090b613a8cb34c23abcb916669a3c478a723d565c90e6b8b324d5f4b2c6ab8ab23eb2b0c9c5caa67b0b26e8f9de1754b0f64a696a321e25e663a4efa5a4eab8991f49c93a6b1323e899276ba8c2154e6b91ec38d889a1e7b09acf43b92735ca6261eddf4b2329ba266bc6de61029f31c8329620e4eab09ba0c8f93952a38591318654c6c9ba6654b1c46d3f4ce3220d3377a5c2671949906af7d841a8c77a5c3f8939fd262952eb911b49b0c5191f4b93d93a1d96cf)
(k 9 16 0x30c8fae447d7215642ae6167f14a47d2b6182f91f0b12b83a4a061174fe338df632c65f65c7d7212b8fa16b96ba4c53cc727d4a6bb1461855a3d7211eb912247aac47b0cd62ac5c94a758592b2b623c4cd7277558ab0f32fae48f958a52e5971f1d2489726bc2d2635c998da63a947492e5994a49a458b270b965847ae5a60d2a2bfd6606147ccd1f6185cb4c8f9434ad1ec318616d1f5cb2cfe2bcd71274fb2c5c91f93aac5c855a3e52294d7a89d6160e92e54ad314acb0ef9993f252ef0ef5c96e962a6563fd96c31725287122644ea244cc3a19fc2448f4a586ef1e70ba5847ce3134baad4e44c489fe2a616b31664f94ad311e24e812525d3fd0e12ee952aad8a2267b216a30bdae4c73d82a4f6b931e56c305d286b9296261068d61aac12946aad8649c549133fa7c95a4e5a55989a5d72cb67c3c6592232e2634dfe12e504f93fb2c17c75a2b4d724b4cb6186193f57bec2e55615293bed5e5d12225d275c8ff698fb57ad43f86f1fd861bca3069428e2972c64ace27f5cb2e521d2a523e83ae441d26af172cb1a6d7858aa9d44adff791fe2e4ff558cb61ca42e48c9a6a52d8c344ce33d113558659a73b0cb559a7135295e244932148f618c327daf510e99ea529a9a630c47d7252986d34285c9feab2952e2bc9f12a49b0d53455395116aa8c4c55c9c2ac89a8dd249e32a512e3ed2644d2723a93a269755841d1349d267f24e89a5d96b92325494523b513881fc7135c4d46af0e94645aca41a56a4fd4546d70e9a2a7a52c3a91a1734549aa44dd3d47c9c8e4f4938c29ecb429d22468fe1dd27512e8a31534ae867d9fd96c36786ba7c44d4a578f36ba2c93a260e244d37a5bed5e9314b0f93fc9c9752aac4889f5289f6bb4d8b1b)))))
(br 70
(br 123
(k 9 13 0x2a4f918a8c953311666391e11e27d670b398c72523a9cdf709063cbd0f599334dc7346d967db0c4ad7511e27cd659c944acd64ad66405f721ac921464658d62dc8ca4d672b23288a36fba294b4ec5f9670b1e687b2c489473abec1666b24ca39d63254d5990a1f2b98ae4619a640c8794f54e432b5990f07347875499672b14a5492b59c0596ff1965990b216b31727fb2e32232b912f4de528cc25f612584c2cd31194857250e12fb4f89bc2459b0c4bd66b923265859d15862426b5cc7de612665c641971f1e624da66b3ec5485f4993eb39087da4ccb0eab38cae44a42e4eb1959890a4cb365bfe5632cfb26e652cc6192b598a1acd96ff23e359860d71f69890aa596445f60d3a2c7d273fc50e4292cad66b980d7428c5b97e65bce3234ccb7c93746c3eccb8c9f345398cf1f23ed9e93206a311780a1e3e656cb34d1e34c832067d9a634d0e8f216599a6445f6799ce12286cb2ccfb196f36189597f0b13324c735fbccc306b8fb4c4b8a9ab91f69880a627ca3e56cb21e0d6f342c9e43da65150f95acd733d)
(br 103
(k 9 14 0x3bc830a577cad0b10b7788395bccfb23e77852daea32ae2647414f99c953e58d064963aa38593325a8eb1c6bcbdf62a489a8c458bf20d4737052ccdf67308b52946810d73ed2eb910b7790b899374fd477db1de70911644cd7518a931c3d94ab961851b0c798f32628fb0d2eb9658549d24cd435cb2c50d96c305f1de962a54b839532d21c6b335a19d31355c3c559073ece615647546bf9382c33739ba4799963ce3327528fb17f271255f89f1d63e4ddf6738488f8474ea737da4c49d3ecb0a1a3e7d9ce6624e3aab5c8b513ecb14a3e4755ca4c8794a24d295449748aac359d248a8e2641ccb0de1215463aa9499d43ba4422cee509463ed4af36188b30c9ea129488f8c92d83a3aa36bc6c899f6117296b94222c8988b779f6c31f60eafb5ca2693548849ae8f31c544f335e331b11b4ad26b95285291948afc1ae5241894a85e6ef237130ef4951394a36d75187da0c89849c741ae7f095f951131aba872941a44c30be87887ccc48a1e83408a1a4489a871d1654a4cf2b49898a427543e8eb918e549724ad47474c78c93d84a955703)
(br 98
(k 8 13 0x1262daff474f339916039a4526a1216244799cd26a581afc0e6f38d85292239a0c528996ba2c488736ba4e06b72362460612641a456e3cc359fe89a4d6a081a26933cebb19119475e6f952b1c8d91e7c9d246cc723663be447a36e952b4c6392940c3a5030f10f40cbe40d0f899133cc2fade4ec7488d31a72743c8e8d248c0dfeb304b4465a2d2a8cd61e264e90e72920687cc444e1e51d298188dca6ba692324c881a375d9493f2270311b94d74d31d7f91b18f03236474c73ce07191de476361e73d11f3381a1ef912b3ce0687ba54aab)
(br 128
(k 8 12 0xb311f55b0c77883a173f598f38fae4999668fbfc47835a3eab898ab23c55c7d861cc8f6b9110b3a5c1c6bc2d130b085f1def2b8a4e0e92c7d732d1566b91e5147fa456632c47aad7251459ae67a2ccab166b923cff8e855d6499ae5121971f35d26484b50c347a8cb312e25d66b90975c9224c93d51491368ff47e661feb38eaacd7270d751865b0d1e1668fc4ca50974488f3fb0d561aed311ec311ecb12e54912b37f8a919616d66b4cf45a52d54896b0cb34ba2469895aa5862ac9f07b99a2661a5c9e85d96a8aa9659fd730f)
(br 133
(k 9 13 0xcb23a98bcc489e63a63a6bc6c17283559966bc3c479d223e3a8989f6b86badcab5cb4c4fa3e77829542ab7d933474638a99fbcd7e478b727dae1375b9cc5ba3cb9143b18bfcfdf6ab41c246596608dba489c25a69f1166998e31e1eb31722e509b88b91664191f091caae6a2ccab18e31d66106478e5570913e59b5c18ea9598549fcbf558731966f4fae68e23cef2c68315650d662ad7e9104cc0e6e43d0394a36d710f40e621ce5258469a07658e90f40c54c267ab95b9d423c4ce6aab0a35b8fb3bd56599ce12157331971b0835599659c3c5f8bf0b68f5588f43d670310f3cd562673d54b4d7216f0334c87acdae890e98d88cafe06899591f698ca4e99384197eab2068f226c72a481a3719236e95288e906ab226c717e41849d0394afd562cd8e911f617192a7c63c751e738485b9fc47a3e83a3b1b16e928ea24e6b23e3ac70378bf079889097e3e47b4c2f91d4ad1e0d6915fc0d7213e7f34c5fc0dae93)
(k 9 16 0x79b0c2ba96d6546d71ae5aa6696a42b90f36191b1665ba372d6b9331af2d1e7215cb4c15389a36a31534bacdae23a96a3c438fe4752eab618aaa5d21252b88cb12ec32ccd3accb5730f11b6b91d558fb5993335c55a370f618a32ad3369c245f8f32fdf610327ea3c6eda84855c6d0318e6595631d0359d1cd27517e7d9a6559961965995644d8f8357c5599cd31d7f82a4b381cac639073eccb196ff31d5231c8f51889b1d671d618d346d0318e698673ee06831a61cca98d85f3fc2d98e5aa3cbf81cac11b3ab0cd318ecb1961756efb549032076125681a267fd2c819037dc255631c9759c746396620eb79f8c72ccde0fb9faacb32f9035fbcd720731254dce7035f98ea10fb0e693c6d035fa8c4fcbe1f65f20cfe1aca17f8fb46c8dd747da37270832789fbccbf035faac4b98e27e4268692bfca1a7ebf25e7997e06b3488898a37dc243997e1cd225988f51c0dae11e35922146d78989f24493a671d7dc242e5e611e4758e475572512223c5f1ae3a6bae6964746b1865c9af2d23a11eab27cd792c26b61868f0e9529ae952229686b90ae65648474a942f91d96a42b965b4c349456184a9ce125c9130b7a2ae5e644c69c24a3a66ff11213c5b3aa7ab94f82fae49b95663a844849a2d6523a9dc749f249d132e6532d48c6e3e93))))))
(br 142
(br 98
(k 9 16 0x1cc74a52af17e41d29565212436157c6c93b1c498b72bc52d2729748b72fcaf0f528337aec4c2fe664cd37679cc565221228b2c2735f8529cd9e1c444cdc4a88948a422556b4b57a4e362be9b93789c6d8efb18e19e2bca75bca4488b7585595a92b90c6d1616e1cd4e29c52d6e53d5dae244539f689a4ab557ca42fca72be56244a18e290abdf689c6c44cd794a32ff0a52fc8395a26c749c0c16ad78189f14a40d22930a55b94e4a5ae8b0e93e66e2fdf6959ce36284a913e20d6e9112645a958ef307da5d274887496a81578136529112195bfe062dcff8781e4a95784d1d5229314f1cc98aa29490349eb24d48a658eb308f1cd4e31cff5987faa44891e8da9d262450b31c23e56899af1b236ff4f9270e61cd4e478a723d3f1b2324fbfc11993cad1ec752b4c3e6363a4f9878892a42ea66424cd27152508933a9034490226e809035397532731514a636878fb8a8398cf29819a5fe12e1e5266b23c20cea41d1324cbaa90ea252832ea84749293a4d22bb29484ea40d5d25315256839f7212ea255e5043087f24c8b20e4e3a62a47077499061dd2e1dc8345d3c8c915267517c9d2731212a4a8be4e93a8538ee9322c83126419034788f1dc8345d3c49916419ccd23d1410ee3fd65262a4e915dac9a5160ee7f12181a1e834c9754aab)
(br 82
(k 9 15 0x1fca911e559c4fb15238b2c638c71c596212755c8849d43accd2b47b4c4652e818819cd723e509464c2266c3276d343e3e1fe55c3d1b2327fc0ea218669a3cb905ba19a6ab46c6594b46d8679874a3f1769c242b30938c0e7aa721e818fb0a723ebb258487346c49aac8ba068f5867a43d0324b1b23e89b1c40d5632d078d89363a65190cb20c65a3d26a9a8890d8447cfb84d74749527d9035cd053d27a8c88346cc754d44eb0b216496120fe85c84a93a5190aecde4e8ca17093a92743d19041c2d1b32cfb3988d99638a4d7246d0b2b31740d5642c85c5d0347c267a31c4a91ea918f19a8b3c9586b6581fe4ef37dc0411e7dc2d2a23c23d96d3498859cd4e47cfb08fa4da6cb26869a4c6b29c83262358ab8f9f67f2e88d9fe63a55520cbb0b4c4de36fb849132367dc9c46c2ec4cfb3f90353adc23ec289b4df207169cf43eeaa49cd39ec247da260c33f91b3ed273793895d1440cf5a620c9308323d26699fca385d842dcd30a3b0c2d5619f3327ea39bcc5d315)
(br 90
(k 8 13 0x1747529c519e67f18e8d93d848a32cd730b0ea1f28f53b4c49c4891ed30b94f8b947c2cea23c245725d3f84792e46d0f40d23430b94889ec24b940c2c45881ae51e3d49892c5d48b4d4e49c751e640d09a1895c7e4e0e6a724e81a3caf85a0442686ff44aac3cccba1847b2c8b28e160d78da8ccb05d94aae8e17446d03a188f254489126912a5d859ec93891a18912eaaeb2cf17e95909286b96592b599157d894c6c93c2446cee0e6f942493ae52a5d3f90346c3ecb324a6b23c819f69557ca492c2484a4220e98c86961d484c964e4953181ae6164a481ae4204755ca3c48a528490949c755cc7da69314e808d7448911f6af14640cd328d4ed7122508fb3ccab1133ed265fc0d1275142488d72bd2a5d948d30d753c0d0b47c224939b82ea4d2afb8482e9fc11eaf408a115e952ea4c3985d48a9df2b7)
(k 9 15 0x7f225726ba8c81a161fd0b51abc35d4669a9c5798e42ca77988d972891f66b9fc84a364b5726391f0b5192742d9612b2571b39a9da69f07faa489895a6ec77d94631d527f8a81fcba1acdea30fb8aabe0222a286365d256818a950e366f119256d337a3c426868c881a367754bfd4ec31331f70315e8da8c7fb0c8990635d466985d619fe2a3ec0ea4cb1d871507f6b93b4ae3e1729935b4e020af418d76994681266818d769a3c698d33a8af35b1c35835a8c358c2d396ae61628c488d747b4c40d1ec353adc63972146c74f84fae44fb1cba3eccb0f98d9f665a7c8d99646d462e4c7819ee8e11e63c0ccb15263972f328c8c85d4a552152c713763976b2c337b3c65a16196539cc0d71fa58a995b0c96a42d723e95996a2885b5e4235d074ad1f96ae5a60b631cd71f23ed305ccccd38fb2cf315e8f921938a31ccaf99bec0eaa96594e34dae5c8e93ec8ba7f4357c2e1219e4798e18ea93ab0c1fd3e1f689925aea4e30ca5461747554ae495884976867d885d0ca5abaa8becea3ed3eaf0e93e59e41ccb85925286fb12137c1c1f66f3cd532b949ce3646cff0afa19ae31e26958d72fc38a42af15f1b07157cbdf72923228caf3891311b90bed52cf1724ac958a31b51f43578b96bc2e0647cfb19646df6ff0a3698639d48d9417f98e5d548458fe2d913639d47f98e5d5bb0c938b7819a640d133ed46d720631e2623c74b1e5641c95a3c93ba63626f07296425419bc6df64acd73ece985abe2a93))))
(br 150
(br 98
(k 8 13 0x12608326a656e09a8102f8d68131c9a9909f4098f1359a44102e92253e4c81cd26c75481b5a687a2436926a911bac9d28126556f50aca4d2a24c9f548f52d244cfb94849c0c95bedd2914082251eab1227d92595a0254cab31d1b40626931f62acc7898fb44e369f34abc24d5e4f91b123031cd32d70f318e934f8e61ce0613e8f31c6d6991b1163db1cab037a2c7b6386955d3c559a647cef3ed8e732365f9a622c936389391c3b8d641d3d564d4c88f10f3cd56770c7a793e7b156831a631d2653c930f369a1e87559b552a5)
(br 82
(k 8 14 0xf92e41ccab31d322fd5220e1227cd71066bcf57207331d2a47a642fde641aa4879e70936835e365598e990f39b98f091aeb92686b9f655a0c7d9ae8d98e9510635cfb7c91f44cfb849362a3e461ae45598e6d0c35c95663976027f0cb246120993fd644fae42faa2a91517a87193be63618e9527a4fa3c9e92b6bae5a631c36a3c8d9566386d47a646590632c9f47aa440c47b4e564f9aeb91434968e79c261618e88cacd70cb3ece231d2a47907091ae46cfb939a6f98a91f0ba549f31580a4ca888323e167781967dd4d374191f0b1e61968588b25df63941bbe121cc83156ef10135d861aec32acba7f5c847a148d98e879dc24c875c88b3b8459970f3cd014a974202933b91f3ed2a479b552cf)
(k 9 15 0x2ccb70b78d98e2a4b969a4c2dc894c88d91e894f8d32666995f0949c2c878a9132b969c04216fb57b3c4c95e5b84cb4d72186a31467d98616ea385abc35c912bd6e35c912bd3f1b01ec6b85a8d3e34c1ec6b8586b8fa8d6eb91a610b5bae546213332267d8ef1ea84d0cfb85a8d5e810af236b77a91f0af27cb751c2c5bb4d72994484cb0c61abc10b84a8d5e42c85b2d729f132172994487dabcd72e53eb703796f0b405326d0b95195e21eb90fb57c5428d73016188db5c42546af21642d017d90b65ae53e2052946c57986c71a634e0234e16b95b974fe46cc335c6390161aa442cf38498640cfb23daea32160baa9958cb2dc93c2d3e28d03146d36b88fb4e02b920e42e560fb84c2d3e2dafb1f7151575cc2dae45602af498fb32c0f70346dae06b77bcc4a4f68db5d861ac40d133d916ef11394c2d22a310711b74cad8646c95a026b8991b6b9f61eb433ecd785abc3ed5e41ccb40431cbaf36190143d72a967a547c8d35c8a31e6255f6699026390b5ca7c23cda2e45ca7c49cd680a44baab3f8a3a221a4daab44891202af09557972512163cd1216657c9cd31665fc2d2269039c24f579a026d0b218e39bd4af2e53e12b09166f5798b9808859a6b90b985acd225d49857c2c2e6229f0bf32e4e931264892b43d12ab043c7d4323c8db5d462248f559b43b8ef1ac9f24e935c8913e4b94a9759eb5)))
(br 158
(br 54
(k 9 14 0x21e7bacc8490f3dcd37a90f34d036ba9c43881b3daea30b33edee24e1242452d26c581abc3dc81d4cd62068b32c1ae6ba9b4d4e3dc7ba6f271ef0341a9419693a2879b0c808a72ccaf2de56f508ca56f39b893c048fbcc659a72ba2a95ee16e8330c4192b0b76294e830bf8cbce6ea526e42cc52d455e176994b5e063ec24e16a72cc4a90332c9bc2cfb52a0c33e067d857a4e16d7081a966e28c65a4e4e29cb594bce12730fb2025a656f50cb808a1bec54a4ecb34e56a57b852b4c3dca752b2c95996c38792721ec326ea5043cdf295399e15e932dd8a5a9372d54ad78190345d270499d4e642d5e40ca9c2d4b470a9b4ccb529870f0a72d6067d8b734c40d5e9385b5e128f1ea3d4af87847abe0624c77a8693c3c4994ef384895c0c5796f2a5eb0f6288f0a74c92b47d277c8cb54c3c28e59418cf24aa7878abd65379585f9df1979c0c4dd0b29c89a0685a0e8e14334edea7879e70952aac24d4e4dd135791340c15b5a526a784c2d4a15634d4f097a8bf33c7f283270c589abc52b0c1a6a788bd65618a54aac9594e89abc53a26519a61a685a3d96a508947b0e1e17e1cd6e5592b1cd4ef512ac312a33cc5898cf7d8fb126ab3b88b4ad030934ae3e73538424ff5d215032128c9cd7ea5798a12dc67abc314f63f91e33d16a516e23c952959ea314640cf542d1614669ad51e06962d65090bef539a9daf1b)
(br 46
(br 92
(k 8 14 0x202f743c99a4c7ba363cc35a3ed3998b387a9c4accb7b8838794b24f0b0cf879eecb2271b238f740c95c6cd619e85c0c51c3d1b6b8d31464fc2c5fa3e35996f713e798d342dae93848f740ccb0938da062ddee5b1a627cd78d9fc8d8d63dcd38fccc6ba3e1acd711b9fc7d6ea3aea544cd1749d2b7b88305f9ae32f32272b216d7818ab1ec29e0683262f318651956658ab5390349d07432566b94e65cbe1e4ac7993f1935e3632ccf21ea711f4987b34d2a29d0f42ccc85a2e28e0628c7f9390a838491b34c40c6bb4cb63fa9c8da06cf06b8ca564ae3ef7aea942acd328d0e4a851c2cf343cf7143559662ac6b79c9c2bd563dd471b4f88d9fc59c9c2363fafe661d55f0b19629e568fb4d26b5)
(k 9 14 0x11f46527186939af032567d986255ae2167d997271973b52c5499899bcc65893bce167da0d4a32cfb3cc7da16d74a8d73cd6b0904a96ad7818b5938d72bc6bad6132920687887a1c7994e1e67d9cd3eb5848f743c49cd35a93343d4e2d547097a8539034251551a542128b34d4eb513e1170353b15ae42cfb1664dd2b7dbdd0f10f35d466286bca56b0320621f433a4d78584bd2ad77dc255e810a7798a74f89f4a8932dc2fa7c5b93218abf1a6a74f9cdea17e7b1968b09f3597e7f25633c4992a62afc5aa3e95a9de61fc29e13334f9cd4a11f53bcd861eb2b2270f05f15949cddf69f5789522c22e1653a642dd0b818a714e67a5546af05aa7da61134f94f6f16b592fd16c56bc6c43cea43e2a80933538679dc404f322b0f99a9d1619e5f8fe809e7332bd262bc7722c29e3687a2a7f4c867c9c45a663f9471519e4acf39994703256938e98ac3d060f33f9134584fc4d5e575697ac6c1dd261dd1622d334195f03089a7c3fa0d5e2663fa0d4b151273bcb4c4d5e2643d49dea21c77a268b20d4b0f628848f2f521e948c53c9ea21ea784a1caf21e74899a9d1634c7749a956aab))
(k 9 14 0x2127ba1e8da7c46d0f539d49910f5990f4cd4e3ecb357a043cc579d52646c80bdc619961ec6f59c3d32b903ecea93578d314e51b5ca19453d416daf094984f90987d0cfb25284b5d46af4086b9ea84a9c236f55150949abc424d75194335c8ca52848d78dbed5e813994b46c99c2ccb22633dde27d973120249d1b7a8af27e166b0f321ecb4f8aebcd0f51c7c33d0b818a387a3640d1bae90b84b5d72950931d55e0694fc6c4f8755bb5c29c99a7c934289f1e6933483cd4eb727c53a4ceb0913e4989f24cd24a5093aabce627c3c8d215f0b34cea935c85cccc44abc4cd26579d556b5081a9d1651887a8aa76988b34ca333c79899a5e8b69a9e9e24e87bcc3cc456a70b67a8cd34f8d328d2719f0f658af2dcf30f320d2ecb14e65b4c8f9033cd7e659f6a37b899a0c7d9a69f22b2b07c96e69bde564acfb32c7bbce661967da0c659f67193d14859f227683749273e465c65ee14ef3818819f7472663ee4ef384cdce632c3cd7e7b19e85a2c798714f8cb2fcea931a6518a314669ccd3e17ea37b90f27d96812c69591f3ed2b7989f579ce3614e3f887c7cd74bb0c3dc87b3d2ecb12e1ae6b1fc6ba5d4ed306b7b90121f1f35cfea311f28b2b38879a66f740d1b8c91b1accb938d7426163cccb47c35a3f2b35da6935c89315e33c4ca9e564fc4c9271f2fde71b127418831ccb5958a7a62a779c0c858fe20d9e22ca19de9753c3c5390149916578931fca7256809ad3223357276e941c5556a5)))
(k 9 17 0x404b72a4a2c252116e49893858d3266c31a69353c6c5493249865aa4b711341958cb34e02f70419e6f75b863a0cf340526126af29d0e4a47b8f729c7bade52f31ee93c05862428ca9ccf1ae9346c53a02ff282c711b6b8959f6af35c6bc252620c9108929e36d75bca4ba0ff35c6991f44e36c3948ff3c8d33d51234c7fb0c859a69384a9c232cf7d8fb42c2dcf77d94785c2526485012372942586af23618669c85ea1cc127133ee52c784aa4ea18669c0461bcc94b5c578d339921444679591b799ae34e02f54ca54126ab12955cac69957017f91308f3aab24851274a532b1ef0157844c848dbcd017a89b9ff211468185663656606a75bca5aeb51035f95240d4e46d2931cfb578af35cf52329488cc0d02915b8578c78988ccdc52eae79ca5ae23290cadff030d231d5e4adea1fea72bd231b4981291a6572581a36af0aa34bfc79895c6e42f555b14464ef32e8e2dcef46656465e6185a644cef466060a8bccff1b1ea8487f90b4c5598e31c8f65879c6cfe32cd70758da9c84a568f69a4e3e46d332368ca132524e464758dd043f94e49cea35c9d9af1f8dc86161531124b0928e7992b3ccd78d86bd4607190fb9b89151d2b558913cd2b35e37216790b34cfb126cb1f64966e8328a8cbcc1ccff908838ccadee2170334c6bbe47b8914ae374108b1264597447dfe738d895d1d33093afaa646e8f37819ef191ae34dfe54c858aa5)))))))
(br 122
(br 94
(br 138
(k 9 14 0x1491fe28dde2ac9d28da7391394ca84a48cb42c40b4c9da4685a8e720e49c9ae8184ad4a4869cbc69bde724be12510b33ec7fb2e4e10f519ee43cd7a5d242cdee205234dd47398587fa47490ab27ea651ce5a6791ee2a739898cb166212b56590951c9c8996646d46b71133dca39c8cb35e36d39d88fa8c55d1ba4c9c28e72ef0b5a4a72d391828e87cf5133dca39ca8413e519a6922bc8728e724951b4c53984ad617710b734ca3aa8a315644e360d651aac51c6cd2b522635e36938ab2cca38588d9fe7f699e69244cd3216699aca322642cd335946a1087acca3858559027f9fda6799cc742dd5644c5b9a707a98658c332dde12251a1eb314acb85851c2cfb5b8839de8343c9f69e253230cab22677b2cd33ec4750f519f60c3478b759c3ea74b0fb939de43d07699bc41ccb3e86986951c2d1e2272748d6628d337d90b3edaf61a489db4ccb42c899ee3c869c4cf7a28f7b792c83a42899ef531a6206165b8408e23cb4cef0d677c2ede3ea8e734111f899138d87da8cab12f44ca34eace4e0d7132ccfb0a78da8d6e21e2548f5792351b0c89a36ab21e14a8f99a3648d46cb778b508f99a1e5a9469d25e4be1e898cb1972f7f8cb3bc8f8d9fda6f9)
(br 123
(k 8 13 0x34d3b1329274c2c2ce16122b31a659a7e27471a659cac6596643847b2c53b0cb3a5c3c2cca30fe4fb4d3a8d8a0d1430ccb9ac6e1e34c4d54e1a70f59b2dfe0d347a7c244ebb08917face173909ac6c47e824e66a9d899fe3fc69a746196665a5e1f2128a3ecb323c1d669ced0b92dc53e34c8988f92ace8e54c5b9a745878d310b538d33aeb2a19c93734c27da66189d2854713186a7113a290b07b4fc4d3ab3011e63b792e9d87b2e6b091965989d1a68f289353aca1a721ae6ac32264e63e4ad1ed31174784b90f47cd53acb328658b369a2493c256b01)
(br 128
(k 8 13 0x5a47c912b513e097aca24bea653a27c839fd1f5584ba24997fc84518b330c4d5672708b618a742d6651ce444d0b5993d4d539698a72cc9aa2d865649ccd5976f4e93549c90a6a97146439594d4f9a9ce5564d444d5629d8622d6616ab343ce5ff0f113579460e71f13985b5d4e28c12569d651221ed37c984859354863e731216b99647ccb5183b93f471126f4d567274e88f9cc2263f3923e8989f59c9d56eb057a54a22bb251a73913f4ea5e9bcd42764a13e55a2475996619469d9adf4ca24f0b48c52e168fa422246b93aad710fa4a89d2c8af10e359cc9744d656b09)
(br 133
(k 8 13 0x12b35d0f1666b8b335dd68d9270a3479ae1468159d2e1f490cb4f9ae52ca3d4493d061ee907928cb526e93bac3cc3ca58d73cc6e9235ccb43dd31d0539134b3a4a58b374bfe1e29c51cdc3f94e14f4b44aadd628ca72d33d1561cd4e43cae9fca32d53ee98dcc48994611e659de4ea8ce954c116b374bfe1e1422bd6a3ccf46594e47a8c4f87fdc535558a75189f65ba6360e6a72cca9aac102795393e51d573d106598812654ea326e4d5571375ce45aa621d2891434e6463a68e9d929391d223ce99cc8c102d7a5a721466513939ad473252969ec9eca112e911e23d2a2553a51057a569627caf1fdd2898615186b9674b0fe75c4d3a6507f539663a513558b344da60fe6951a866b09)
(k 9 16 0x13584bcc93bac25e262729f3fd0f3890712f133f8fb26b1393aac4251e3888323cd73f839c25dec308f27d358492143ce2135939d30f0519ac24fe43c938f343eb225c7328e6b0977b2c35e360774bc860e0ef51a5f270cb51ce61e1dd3912b4e51d4b9ac566724e5f2a189b4c898af4bcef8d879c5c50c4c6b9de1e6d71aea19ac6e1232ceb2744d516519871b0d73aeae35ce92748f2ae4a27445aade62dcef29284cd6374b236a996e77ce44e51ba58c33795945de62ac528d2318ab1b9a8ab77a5e1e1539c8c332e9679c3c35d2b61a0e89913758284f339878f328c7311e971af0f2bc748f36b9427f84cd44e41ae970961bbe66a71864cc89c9d56247395185bacc95b0c778fe1fca39c8a32264e0f3539fcb73bd2eab878564f94d62629d1313589bbd2e3e4e6ab0e921f593e43ccd4fec31354ea8e360895594e71109398849cd3e13987a6aa7618449dc3ce264e66aa7559fdd6484558d683a1e0be7789ce443e623fc8dc4e72237133fe422ad711564fd66128969c7c619371472344de66589bbcc3cd6acb938c33cc28e4ecb77853b0c89a8c59d174d546cb187530a31ec8b798a48d7848a19ccd58655420d47433a5969d87851a749cc4c35c9d878a1899fc52d3a524909e539898d744c799af3784cd428e1e1f2a389c9dd6cf)))))
(br 142
(br 138
(k 9 18 0x34cc5909e4629a649ca334e03551a69383fb2d1322651c2eae34cfb216a383d041a498a65113c80e64fcc53235cea79c4aa42272d83a2244d1129689c1d5614b7dabc7da8cd310b5192734c8634d0b146fba5c4489847a8e17579b8fb1f634e971119685a27577f9372ae51c2c5994607f2d56e7d3ecb3a5c4c5789933d472322691b4c146b3858bf3fc5aa3cb365875294997dc9ec224e690408d2a0a8e27570bf859f695c458e4fcbf13241c8f35d4627d5f8984fa657f2d0c314757cfa3aaac9f3f8af2ad222644ca55467912a8991335d4627cab3c84fcf44fa8c4fc4cd2b58dd244999e1e489558156a35ba2444d5634c69cb5469d25a3c82dc4c7955b142968db4cfbaf8a39d91b3ec59c4c89d9d56b5408a5a36d31a651a3644cfb28d8f3b18a54aaccf52844c4c48c83a6ed33ee425856789a84793a83fc57ccdf71328c3eccf8988d9f5472d216698b32ad8a7921e5187f28d0b34cfaa14cce44a91b4e8fb44d6a2fcab13a95acc5f946fb93849a84951f6b525a50a6495a362d626ab5b867926b54cc5fc6c89b1c4e932b30f25f8a8c6c508f33989aad8a2d49511e87cf42854a4e5614ccbc1ae9d91a36a30f227cb32541ac7f559f56a13a3ece5431369be42054654869cb5561271b0fb9cb1c4dc839ea72ab508518ea67c2c34cb7a48d33a8af22e4ee5aa340cdc5198652d4949c6cc74a859adc9315e538c759a0444aad8a03f9a663a4d42750d3968a349869cb556814e88d956156c50ead31e93b5516e8587f1d4ab69a854ae9)
(br 141
(k 9 13 0x639a6f93a4143113e4e93f9cc4a850d64f98993d295d2970aba18c32ad43392267489927cab5faa461956798e92942ad429d9a889d749713b396984ca755252c972a450ce49cc4c6998645e964b9525bc9713aa99095b9cc3e7aa712635de64c8af18e559a68f262a735e962b6a732c5793ed79e855a2f430d613eab45d1f0722e4ca9ccb5189313aa31265191128eba4f0a335e9327196a95f85594aa114b5d74c2c528b72fd322269f089a958e5b94e8b798a7226af2fc22d7e9975835d0744d4a970fe4b8e61ae631cd32a71ae539d2204a789a7da6266ad943592b74920e89a227d98c8395e5f98e0f3494e6be3ecbf1f713ae9d4484915b8915fa6413d2fbed5e49d7f1714e31e261cd7ef3498ad9dc7da733d0778389bcf5337d89953c843b9337d90f9eba41175d2e93e22ce6bf0fe1ad5e25c2f8d689638a7159a38eaaf2fd0f45899204a1152aea5a894fc4d56c5)
(br 117
(k 9 13 0xa733cc514e62c1c2652a264fa45ccf52c2c7c8a9144cf529274cc0428c9094648d0b5fc9d321a71349df254840a2450e421672128c42e82bf93a641665fc9cd35a889a4d42f90a52657ea9b7a742d5465f8cf28c4c99ebf85a261330115e5f99f0b0cf85d6430e02f99690714641d4f010a728d274c8bf54a764218b1315e518a32959f0b9ccdc2d5263c879a49f242cc5448cf47d0b10b44ad443c44c4e96c52791f3ed2d19e3e63ea30cf315f650cc583c842960262afce64850114347921599f64457f490cf405465fbe64e34c3fa2447e26a721e4d626cf11e3e9669a84494a8f518b389c2c8382e93240c3d073c8cf1163fdbe26c59c8c50f24d5115f9d42feaaa554aac49cc57c8a91f6cf47e222a449c7c3cd162a4284ff39558bfce526c51514e4fe24d8acf898529a4790a59592d89d248fa26f9156528bf7cc9ca98083cd26b311e950f244a925489327ccf9cc4c49e9254afe16c7)
(k 9 14 0x25c4b9fc959967dc9c44cfb3aaa41d42827588aae2603ac455652ccdf6c509d45cc57d82ae863cea27f08955b1626cf196958348ea972a62614a7f2dc5999695c9c34aa5e70129647d3a6291f315fe28c4c93e559e42cdf2b5808d72cc2acf28f2665acf447cd62e4994ea8c628ea28ca14eba61625655a7474b142ae3e25c9f31c3f902ab62c4c5c9511668fa754623e7f18a9f89c2c0fa9951a270196874c4c91a0e27aab27626a720e1529f31e262a499226ab7fb141e5523489f05d4f90737a744faacb90f2ff4cc0642d30a74190b5188b26489a7da622645a1699598b322d863a4599061fc9753bcc112a33a51e59c2c6794ec31494e8a12d54e564a50fa52cd59e4e5515258b1311367a16628a7196cf42cc51e80e34365b3ca8b152e42d537d558c31864fb2c47966a71666998630cd33d913225571f1865589713a4a9fd96cf0cb4a852855a2e8f5aa05470b5c889aac2a4e9658ab898c334e3e9d16665c2c1d2ab598b320c8b0be41aae26c50c589b3d8e226c3226ab11355b1434d2a74c2dff0f))))
(br 124
(br 78
(k 9 15 0x157331e69193389cd44e46ba73336193379bbc7d8f367a5a2acfb156f39ec9c9593963a66282679388131c958992ae27275989998eef6189f8679993963b1452c9df644c406267dc9c52e4689bbd471527620535678a31ec8b07b77b1de649cc52656622c50dae28c23e468f9ec99a2dde59d2c33e6a7785c9ecff2b6188fbcca33a43a5391eca38a89f4e66b1355c3c44de649862bcd7e1331f132132bf4fc554627c4fa5c529fc4e44e4bf356293c89a2a4d63e455dea323e8a98ae9096d262a9a8734f9e6bf5589aa9ca314e3fc4d871b17d928a327c8faae7a96823f0946c8fa5711a19ccfe4b5091418fc445fc6c5992b35cb3a590b0f19e33cc233d0b139a88791b0ba91bce27356281566793ef39ac4c1e680a82a38f87f0caa0a7ccf899470ab264cb015fc44679e6959414fa2e8792b80cf48791f80cb64eeb12f4e61e12b43c3c4393e4e5571310e51e269ec458a0f32ae5b0725e236ef35e5a93a730f0e95284e50ea523651a7c9caae6b131e69ca6e2ae0e1e68391e879592b4e49f89c46660a393c444453941d0e49d470f091ce61e93c4e02254873a42ce464e49f4050f899ec1fca731d4b2f1422ae5611e53ba53f1b26e30c3e906877792f4e44fc8c5d0faa5898876ba8e2ad3)
(k 9 15 0x13989880b4c2859f2788bac4454e62c6c67c24848ab9a96e44c2bca389a3e93c259e0f352c4d8a28d1324e28e3e2ae26eb80893126b3202a3202ab23691a26b72268dbbc46d264bcfed30b34c95635d4ac58a9f411f3f891a9da711139538a728c9f6788f95e9327ccf5c89f4e5571345dd649cb70eb8f8ab8ba9c29d0acf848a7166678eb4e54f530b7294a33f8cb3ad395398a8f0a23a8855399eb9054e72939b54a49c65a5d393eaae1e2567f34cfb0ef52b2c24cfa1fd4aa35146990f598fb34d2a34d4a2649f21e43da6a71f669a54a32e8b71f6af2cca33ea0434d0f598fb5794a51a3c1e46996ea113343c49a8c7a50a94faab8acf475a363ec5fc6c7da36b713ed312a528bf3ec659f7371967db1c4ac6cba196699873731cab1231b3e9fe2a0ab3fc7c518d39b98e55c546194632cc35c9570f80828cab87cd45462e196b92ae1e3ee2a7f1e68abbd9f2d))
(br 136
(br 78
(br 76
(k 8 15 0xcb3148ac2c17d6665c9c4f87d3a92b3acf341b4c13f33908f327e365149f3cd2b758878789ca4a8319659c3c9f7b830cb332dee27da627dd74724275cacf3156659670f24e8584fd9d0f69ce68249c619964f8bf79c6c93bac2f88b1fc97a7a832e8c343c3eaa5128a23ef715321b290f46c678ef34e3f21aa897a570f4cc34ceb4514697a57151234acd38a9ee99c84485a627c758d9ee1a6ff1eec31a68787ce6da46c47dd6bf19675bdc598f7658bf559462a4a5d25d7273bc8d851bdceba0c2c0eb01a59e61d63e4ad0147eaad3ae84cdd6bf3dc7ba362ae1ec512187bbc80a2a4ddee514406974999b4efa65)
(k 9 13 0x1fcd323eef14e5cb3c8490b1fcd35ca4c116738492717d121fd392361fdd67349d729f087a8c61a85123ac3bd42f31870f848418ef50a8c28512a79c90949c85bdc406aad314b4ad870f5ca1c0e63ba2c831fc8aa1e7229c77a4e7707f43e6693a0c4390677a861249c31dde538fec31a645e368787f8aa4e49dd65f22a8744aac1e6d30fe698874f91543d574108712ea5df515879e6b54486b21c8f99ea310e43de64550f55d0487ad67211b9a91b77a4f5510f27cf385a4e27cf377ad612810698e69f0a19e8831a7373be4234d1b89aae72216cb216eb2cc8f9de21e75a1e7a1067f49cef908871f4a189aae121a66597c69a1c899ee20d7e43a7c3ed1f2fa260be41939899dea1438eb49d1b11b798a1a3ccd7eab54842d8ef3093a0d7eeb2cc8da1e75a4e2a666cb18e23da63dceb216c734ca2931f643cf76590b49dd6cf5c9d421ccf2ac6390f55b146591354d37418cb10f3747b4cb221cab33c29c831aca20fa832aa65249fc8990f859352373d79bbe1233c519865a8519866524839bacc3289fc6590f6188751bbc43d0e1ee8f0a2a73a91f79b4d7249d1b23e32cab328a3211a66189320c8f65bdc34d1e41a1c329961013ccca7f558f70caeb41afd52a5))
(br 158
(k 9 16 0x79a9c9f0d78d972991d68d83bcd33ca9ca93988d9a619e8fa9dd6935c9d4538d73cd463cd6e4c8b72a4549cc1d6734f96eb93aa544ca6e43d5609f3abacf743d72a50ab4489322c7f0d35ca154ab50f79ba3621e6b98a81b286b21c55d041274b579e415efb3acd3478b73993955a84ea152eb10f0f1063dc41a1d4e43cf71a654bad1e14eeb55d4c548a155612425397bcdc2ac53b0ccb8787f758cb7b847bdc4391ea769ae46286b53853bcd6a21669a648594f092165b98a53ce5431b529b48f9f6658ea284699ee990cf848bf28e2a7ba966e22a28e1f5521e15e45c3ca38ad04678b332e1e425ae295e6b5408cf069266fa42d3328cd310b5794669d4d4a2bcd33ac541a6cb80bdc1fd8669a1665c3c578d31a54634d4a54bad1e1425494a49c5c315ae991465b869a4cc552bcc0bf9b9deb7126afaa8b724d42758d88599eab9a7090ef798eb1b2722dcef3152e1e5530f0734e61647da61d552eb21e21e69266fa1fc2ca1cbf1ad4a25caf21643da687152bf3ac55567d21234e723ec69baccb4f887bbc59b162e4e429e730f15e599a651c553210b34d6b091866995535d471503ed43397b90b848ef12651c2c5a94ed38a9ce6e14e57a4c1fd864f9271714618a734f82896a50c2450d741cd3e879df3953bcc288f212651c2c1cd4ed350a663624c890d3849d63161e316364f2362861246d1f759cc29e362268fb4dd73907d2263627295a1f5323747859332570f13f1b6291b3bd0f47da71555846eba4294129485196b5a19fc4291f2ce962d6730b0b551a362acc329e1eef087529464ad1f49849ad44c9e68553b4d725d)
(k 8 13 0x6ba24759ee6b875c04d73cd33650c20ff339ae9921ccf2ad124e6025d0ab3f9a6858f335d4e7b89cb1d9e30a942125111f8d9d6951e6961d624da71f0a175b3e5e2168fb1c93a6680b4c8f93919ec750bac8fc6e260935b9666989355c7c55b3e42126fb18e44d5e53bacb332c638af759a62ddf62a5962856747405ee750990feab859ee6787f8b72fde70b272f733cc2132ff1d68dcac46cbe46dded744899aac55cacd78a91b1567f34ceb16e548d32d8fb156d332cff1515e2be668d8d346cb6255132fcfe15713152bf75c2c44d56cf1133ed5e5b9a63fceb5999619e5bbec57bacd332cb3a3bdcea47c8a89528dd632dee8f1a62cccb7bbfc5188fccd2b8a9454e52775aae027d)))
(br 82
(br 160
(k 8 12 0x8f8757b8eb34cff2acc7628f785d740cb51c2e1e21687ae495a1f691a6e922685ce5ee2db1347c89bdc83a268f887bacfb7b9fc7590f55b143a5398993347e0ed390a7449d2189895bdc699d727858a723c4853274a749294b74aac3de8629c61a764ab987cf413eb9759a641c4add7130ff0f055c7e0e89b4d3a4f434d728727a9921e44e72ab0d6479ae12b47a3eab69a4c6b8a38787d47cd723c959ae6b69a76160bf858738393989bac838c789b4c31da621d134e5570f62cb4899462ae5a23c87aae7a0c54ea4432e4e96855997212267da167f9ed1c0ba65aae7a30c53b4ccb4ec3d323ecb098ea30c589d4e7315)
(br 154
(k 9 14 0x8bc244286594e8524e2e1cde71b03ac26baab0a2b921e8d8e99088510b3dc936599e3a556698f6121ee753143a98b1342c44cea798cb20dee3cd231d31367c26ba7d27246c5cb4e0e45cab3cc7f27628e2e2fde66185875c4c9cc2c5cc3cabc259e3ccab4e487aa4b915693a468783cd1345aae51a490f48d13b8c26022265f9a45491343e9207f1655663c4e727d62cb42571342d0f4042acee6b88bb0cab418ab5f85fccc9da2ef765c85520d6eb11ed31944ae268590b0fecf87cb475c0446ccf10e7999f5932c857210b18b132a6d23d1562270f3dd9642d0f44da6512427ba363dc8728c5c9476d8799447e2644e364bc8fc4e1f2d9c883a674b2373d0c33cc2eb2dde4848d9d6bfaa8f42fdd62fd5643cf31633cd23678c6dbd1b99d559646c8f1561c596799ad4e510a32feae28879bbd9e0f3acad2bed5c7b9988f59c89d0e172d156659e632cc30d6f397877ccd0b51875c8d275f8c332dee0fe779ae2659c4ce965fd54aed0cba0a1baccb7bd7433d5665d564246c99a4689a368b10b32e9e89a870f1ee85d743cc65c3e664de172dac996129d)
(k 9 16 0x79d44c59093918ef746c3ce3731858cf24292bdd0b84d7442e1e5747f2a4aec2e122145ca5c106992e6867f07375b1451d1f278cb021cb37d99bcd1b3987b1139daac1ec7199b2d2eef2fa4e62647e1ed30cb7b8419462641cf7be93347eaaa99090f23687df445cca2d6867f21e4ee12ef1068393987b4c23739424a20d77598f5d11b43dd284df4ca2e4e921f094e56b0b92a7427f398592544d177b834daf0b11735cf385cc63621739099538a755cc61e42cf713a30c77b2d724e5570f8089d21e0ef9b8594ea1c87b3c3687aab85c944cd3e2ae1f1f1439993b80873285e687c5c32d3a32cd32ad17539174f8d317f0b2f2ef79c6e133d15217307698ef34d1308754c3c21ecb21ef377c2443d527785f43d1369c7d3a099b0ccb3ce12ef6789f35d171525ca1c6b9069927242506ab1a635cbf8d87d558fb63bcc35c6b75895aacf369a369308f9c9e63cc8323cd71ae6b75a1ecf21e6b97235d524ac1ada71f35e7220c79afc87b2c5f9968f84a76161d648da70710e3ad7f0b0c746e567983f98ed3106eb9cc4d8b2d)))
(k 9 14 0x10f2ab09030a7e1667879a8c9395e3cd470b14657a1687b3d2a62cb421684a4c75a12cf57847cbf79a4c2265acf5190921642de6216a325e1e43d8b2d559f41d70742d0f96833e0e27e1633cab2ce1f2da4820e8fa8e16314d38988fc4cb3216a387cb672266798cf0bf558a365cce2e33e464f637550799cc89aae663bc87b2ca1a26ab2fcb385cb6129d02e8eb1f0fa1f4eaf73143cdd67bc2eba095ae6265852585bdc0be3eb15561ee53c85730f9e8eb23e28e170f0b79d70f6989f29ca31feb385bdc2fccb7b91343e4e1d622ceb87accab6293924f0f41da7214e8d322487a4e43d1369a745c82eb4e7a5bc3990b5344851c3c2ccbad34ec2c42dd62049d8796e44ceb2270f55b165a27c59c3cab13e8789f9b9565d02faad8b2d0859f665d8d222ccd31ec59c2cfb32c89a4e96a7aaba38911fca39c8a30ff85acccb146ab879f43ed6621f135589143ca30ba499fe7f6583dcb64891387acc4e62687aad8a24e914cc559475f9fc59bdd0f2722cd3e87a8e1620c43a7c3ec3c438aa20cfaa369a762a99))))))
(br 138
(br 124
(br 94
(k 8 13 0x32c95b0c3fcf22ad6b1311f09d35c4cfb5191311f2b3ec3ed2b4dd1f1b618871f6a344cff558979469d256f759c9c40caf898cb7b881ced2744d4628c81cf491a5665bdc4e95632d537fc4eae32c51df63ec4e3644c276267facc5289122dfecb97c6446d13558ab23c3fd5e5590f0ff3c9fd1f4b15e3fc4d86424ff65891b0c55a367dc9c509967d8911f6370913b1351bbc5587facdee23c2d557133f859956ff156a508b81b5d4eb716a28cab3fcd60d6ff1feb31fecb0a53fd9635a3dee08f619ff4547444d460a338cb51ea512f99b5d3a3fc831fecb08f529872b2124cd1b4bdfeef08f9eb5c40483359ae14b6f508ab3ec4cfed3)
(br 78
(k 9 16 0x4894abf19ed71267f9ae31d4ac52661271335d9e46c83122e9638cf23c4fc6c1f50916b1d0ea3fa9438a4636935fbec294a70e94653e8eafc3594a84c7c27e1252bbe361de24e4e91276a57d8830f641b3c4f926bf0f64c8bf499f4539de8717ea58984388724ca59ed9e21ccf23a514fc4cfb6ba8c18e75899ae2327518d2235c518519ae4e914f8919f727232464fb130fb8cbfd32b31035290e3ec81d5d7e3ed1d749351ace914b2507120d2218b3935dac359194d6663fe063bce9879ec4390f3bcbf3e9267f8629de7d1396299d4b5789831c7f3e9ac7d93e44e563ed138eafc8993b4754ae98d91f11d8dafc3e92252bbc488bf3bd4afb13927d222d5393e8b54e54b1351aac4052f28c4d5567d899132cdfe28ce920c74a2ea70932653b21d1f2b116518d6559feef07f31c8daac43a8cfb135281d51721c7490e8f99a1ea511d4f88745d4aa36bb4c779ae4788b08d9765a7f4a93355c55e32779a65b1de34e724aeaf0f0d71ae664b6567d9fe7a2ccd70fe22ddf39206879a67b10f0d6ff8c893b5cfe77d5c3f83fab4be53c6e262cc6b0a189a3e599ec53c6dee29c1fd4e4647f35c7d1311e3fbec8c9133ecfe0ff1345da6d715b1ae6652e460a1a4933397d85d48c21d433989bbd46c3)
(br 86
(k 9 13 0x1fe261d2c741abc89b5c899ae46cfea326e7facc639fecb0af31df65193b10e9dc64ef65a9423e6e4660615c246325aa062649c7545df625262c0cfb6b86b9ff032527fc4c5788762ad418d027fa45660ff132121fe271b232ff65a4c579136391915e44e3647bed2607b9b8876383fcec6bd2d031311e8f87d49dde1de7d89c6d4628c21c9389ca424e271b65b3c33e568d83c942cf89867a3c31cd6871464791b6798e4e29c539272914e49a1c4591346cb647c8f2be6644d2b879d44190e478a32575746cfa4a465d4c65cdc89c6d22cf8c857946a722651b3dde3ec7dc6cada3665929958a37dd8c9498e44e365b12a44e8228c40ba65a28c93ba4f711651adb133285d32d1711ecf11d4a927474ff479d4f3371357789a994798989a9965665a1cfec30cb3f9de6291d0fec33fcf2206871163fb0c4b8fe43a967a4247dc743bccb23d9e3fb0c3ecfea55187f30c8d98b1d748754748ea4cff13343c3f99f4b9c90f31d3365877a3f395184b8fe7d8dcd433aae1427f21e194fec59c91965a9626ab)
(k 9 16 0x53906c334cfb17e77b2c9d8d332cfb1a71750d149d93230cd38b97e8123c1a6899fd42ab16e4f4a37793d4be320d6a332c6590f28cc789a56d37b846d324391b55c6441996959aed34993d08b6988b6190e44ce9559949c8e62731355855c4cd769a84fe7d07a558fb2ad6e4f52f28c5587f28e2ee96982add28798ed31277d88dcac9bc4da67f50c744ed27558872ac1ad1b559c447996959aed349846e2ec31de6bb4c49d32fb0faab3fcb477a2624f1f1d2fb3bc4999f134887bc9c7bbfcabc4e024ac46cc728caf498a367c4c33ca323651aae267f25624df61567f24e26b72561fca389b4c978ab3f91367bbeda1fcd312b559a617e93126e97d967270b77d867beddf09969230ab8dcac5992a24ccf3ec4c959f61f69359c9c1567d658bf28df61567d899fc4ad130fafb318a314f1355adc9582acfe7d89b4e3ab51ae34d4a2d416e957d867a2efb49abc15743c4d2605b25eae8798f134cacc7f887a56b51333989aac6397e6b88babcbf31df644c47cacd731da621c9cc4c95afce955a94fa31c52a6624c8f5acac7fa361f58e45c4c2859e4c94a2bcc74184cadca511b28abc2555e0b2af3ead526fb14e45d4ad30fa4f87f9e532b317e8987d97e89a855e1e4b53e8e917ea152aae3ac5))))
(br 116
(k 9 14 0xab89a3628e16186af16661a2c559fc61b4cb39161fe76a383885a26a3226b334c69b0caf851c4d9f197bab4558ab858d332d1b7b851c2c1a67533e3228cd35a8d330ca333e7219f1b6bc1c42d068999644e7295bdcfa34d1346c3f8ab33d470b08b1fd5622d8654c7f6993723649c654707035c4d4646d861d53b1fca369bdd5aa50819f72d57819e779193be1eab3e8a72ccab48c4cd74e85d41c57986fb22644c69b0e0e49df72d0935798635c499eec3988ab19ea30d74594616d5e933e8c32ac2bcba9324e6b88b61de5231956849b1c3fa1eab35c0be3fa4e266ba741fd56439ae34c8c9df033ecf761ab4eb2916630ca38d95230cab698ab2861642c55b4d3a2ac4095eb334d8a30c1fe36d311b0ff1355986cf28d4a31c49c9c57c2c49c55b1d4242d029d18e18eb31a52224499a4c4f95652d3349a055ec507f274b707357a3699b141fca2525213aa2f27aa857c2c399567f50a95f71d)
(br 128
(k 9 14 0x13a63c24a91579d99f1909d0e23f9f4ad28c8f2895333c3099f2d11687a74ad0511a4fa56a8e0eab15233e5a256cf2ae32c30659684f4e309051bbcca592a53a31d1f5685a98f093bca93eb2c26eab9e42acf2b5294898795691325aa3529a69220632e5eb518628ca91169dc9d962de067da961215232e4e48d033ed6f551569b98f2d25a549233eccb4b64e41ca369a74246b334e4e679f6c54cc7440c52d2a5194963a8afb16aab57822d56791526910e49c8f91ed325e1f546ef4ca758640cfb6b82743cab4b5a5b4c99bedfe2753d4b4691961fcc728df6476062dd274e65a9905fa74ca96aa54b1109f69841a94a3232a7618a33dd667d86595e710a5659872f24e1ccaf6199669a1c7d90925f196190969a54939092959669bdc46522244a5388144c67f3e8a5424d2a3478a525a77c24528c32267baa69eb2e13351321869528e1269c753a051c268e4256e4654b3b27693851c1e1207d28ce44f87d8795e122529ac5a9f4ff0789cd4849471d558466ae979acf744cab1273beaa44e32c30d641c83c4d161123ea1d56d326a465ee4d53b69897c6484ad64ecb3edfebd)
(br 94
(k 8 15 0x6b8a3b5e16698b77d857b0c5693ed313e52b2c9e9571fe26ab1022052a3e86b32c5288340c2d9e23c52a0d3aa377cb44cd0b779f642cd31a67f1f6a38e8d328d13146ef9a8a320e44c3fa8ddf3534843ab442d16d70b344cfb5b9de69d1444e4e858fb5b9a644c65a1c69b5d4777ccc44e4e166ff23ccf85843b0cab779133dd6e910ff659a67f077c5d220fe6745cd233cef3ea8e52a10b332c8dbee4e14e659032bca33dd662cdaf2544cfb859132aca3095448d6fb5b8479d51d27cd76991309ca1e66cb1564fb4ca377ad497a26518cb039d5d470b15669c4c699471b778b342d1332dee272a31ff2f25ea395b42ccb9cbdecb19)
(k 9 15 0x23cb311334cab779f427dde46cd36bcf444c67a168dbbd4644d566191341d66464b56ba7444dee35c85a36cf34ca5a26c32addead0a3c4cfb3a8fb6b848bee5a14e599133ed073bcd69120c3beaa40ca35ab5c3bcfba58c3978fb7b86b9fcef899d53a146ef0cf779f72d0d383a267dad430c32cfe93508899f6935a9d55b2913e34ca36b81a6ef3ecba9f20642df62accb1570334dde751f640ca334e36d79e8fb32c61bbc77885bbcfb2ea0c5596617ecf2adf642ccb43a7c558f739881aac77b2d0e754e8839df35077a866a690699fc8120d3e4990e35d292ac40dde87458832068599677a1d425d0778fe87a5a5e7b8af1272f1f665bdc40d561fcc765a1d42216779a73d5a9d55b110b569824cab34d6b038384995650a8c49d462057e9d2062ac65a4cb75184ee92815fad42dd022a4b7284ea957dc745f99634ccb7ba262b60e1f53d0cf2759669a7c69a26106a385d1c3e865b3e5a1d4cf8c942ad778831de7d927aaa7485a0627c81a3755778266833aadd0b1061ad6aef7dcf441854d070b778cf7dcb477851bbcd3aa8fb3be5a42d2f21665a1c63bdd42ad888d308b69a07072ce818c74ecaa9d52a144a798e81aad4609d51a7c3fb1d035fbee3aa5)))))
(br 142
(br 128
(br 129
(k 9 14 0x11f192352f18e2cd0b479e41d632518ab3c91b250b93d8c73ec8f61857ae48c8a28f498b946a541561bcaf94d54d623c1bd4e9d2ac4e94e2748d47a8e4a14351be50908ca9cde9d15e46555a384b5474334d19378a314e8f5bca52abd08f6194e23c83132a35f84894ecf23c555064788d35afc5f92b7992b1473b8386b0f399afc4695285a8e9e14690b3c8fa1df55642c9d23cbf17e559b41aec354835eaecf4696e20d7e5b16e2ac35afc1a4d6cf46c8447a8d72286fb0cf1ac934a9468f0d6bf63a9421675a652a4cc67932913acf2132913ad7e14aa711a06f2ebad32b30914c883528eb2451abf4e8af44c9f9e6122b3abafc254bf4996f2d0d73ac734b5322dd1b21948bf2265fbaca38a52be87215587d9335fd5420e264cd7f190955b932292aca6642132912beba79122255132fd325254b2d63b140d6bd17e51a36123adf206f5e88946acc7cb4c7c8a344891498a352afd3a44428a227908d4488d3cd644794689be423d4623c83abcd7095584be927512244cbf49be48596ea5638932ac24c8f9e8a5acc2c2265b498799ad7e20ecf0f28f5589797c8f59a344994b4f51ed35c8599465fa345992e50d5635d4650ca19bd7b5908f5588f1bc57956599472734d7a0de2eaccab28d1b4718a6989791e4850b579ac42cd6bf3a8b31bc51a3c244b9358ee2f91ecf17248afd1a930bf468ea35c912eade52b5)
(br 117
(br 84
(k 6 9 0x4a9d43a9e459851b3d1e8d05f9cd1647869175561e52617f2317e978a79097497a2648d7f190c7246ffa8a8a794cb141468f0bf3db1c7a13af32ac55884d9d2b47b3d1a08323c77a8a6632a5)
(k 9 15 0xaf29cab11a4aa8c3e51aa512613a77538cf5788d5985d1e556c508d4493f11b5d9488f18a69a4c479568d7c8930bf59a745292a234d335a3cab84ad42f52a5288f469194e9593e56a1e5191869d186951f222ca38ca94518ff23d5623d668d0f246a3228d1352a7c478b31f29f46ad68a11a31c9d23d4a6b23246a561215e6399e79c650908f4689d5ed644ed1a5e8bd4a90b2356aa313a4a98a5a8ab4a65a2d44fa368b13ae823d4a28d3a294bd34d2b550ab23d4a27c8f4acb40ea8f569e444a5234c951a68f7cad427ca34e8a52b433d2669a7c56acc48d0bab91f69a8d1e17c8f2cd568da59844e94e1448d3fd3e518a329d2a3e490a641dd320f29567a9c468f21fe8d5faad8a10b46a7c4683a91e9f24c55a3696790cf2f54e3e53e9521612685a3e8f33c9f4fd1aa30751c53e1f24ad129d23e95acd1abf5a87f9dca71f653dbc6791e50d07909ac7ca326399e11ec74ca5447cee4fa7ea312b48537468c5a49670cf3cecf358488f8d6f37c857cf399a766b27648e7e15679d9e676f8cafd4a7306b979575f92f1e45d4992f2fcff23c734c9212fd5612f37a74ff2aa7fa7c950aa47cfb4aa8d7a28c28d1af907fa34d633cc331d2a235471908f5999e1d5865588f11e7facd3e795688d1fe28cbf96d246598e4a9465fa423165a990bf31d3796be4274ff31cd611ec331d2a2acaba75375184ea0ca31cc7f93f4ad3a639ad7f19528ab2f44788f31d3e49891559e4156499d4f349166499562f5472913e55867cdd4628d7e1229f1462b89d35a349359be56b27))
(k 9 15 0xcb4b8cb3ecee44cfb32cf33587dd56b2690fb398cb1dd2e93a644bae43e8fb3b87d96aa4558899fe9959839a64a57db141565ba26525c94ab511f10b6ba3e2e60f4b4a895172b5132445564fb1626172ad08d5cad40b9a5a3cea11e59a7c1ad1eab11e935a8932ad8a7921623e5642cb93ce3e55cb56ba545988d8f885a3c37a74c35e88d2e56aa3938949d4aa9ae950f235e521668d5cad4167274c87facd1a26455a5ca983b1642d309712f2f256321a61a7454b9ac11e7f61a5447956a3468558d7458cb49c9c7315e31c59abcd39390b13f21399351e7270af7dadd2e6b1a61ae8b28c35b4e4e25455966699ac7dafc4999e42cb33582ce167d8e512a3398598b96bbcca187fc864efb4ba356a13e55a3435cc34e865cbdff35039accc334d1b2515e274ab93893b2cf32ccab4b8fb39ad423d1a11e8d9288d0fe359f56aa30a316e85abdf613ad779919235861aeff0d68f69a557a1f6ab16e6195665c9c3cd4e6592f7da2c65b1c458839f7213988b1f685abe960b72ae86fb07199b2c5c956f34b8489fe2acff90bec45b2e4e3ec97bcd8e6b07fabcc77d8c779847d2c8391e8b31c4b95e3cd8efb61a5424ec7658737d8c779afcb18a1c7e6642e7e32c33d1e65c2eae17ef332c55d0c7d97e45d1f0ba58cb50c2ace3191f6b74b8ab0cb3e91ecf548ab274b92ae48b1c55a162f5f73793a8d4b09)))
(br 116
(k 9 16 0x1099ecd442e1e33c932363e64ec3948d74ea541867d8c37fd16363fc69b5e1e09320d9e7d0977996669b5c31d9ec3849d46b832cc3a1bfd4e30d133ec2bd4661c1d9e14e92996ff858d707f2de668ca9c619471f0c348cea9282a8ea46c6e6acf2662841fd5632dfe759a9272bd339287328caf4ac2e1219ea332cab23685abcd70cb2ce16ff87af41d5f612e75659566990f21e2122ae1ef3156ff999dc10222d56f38787f22c55a5c8d9ce133d539372f4f321eab17a55887aac5fc6de73d109698d315750d4e659ce36878ab236739e9f646d61939d6161f7190fb9ecdc8f0eaab43caa8559fd0b5090b08d54bee7b1b67867bec21693a0d9e42d335f94ef3133939178cb2c7d81cdf683b3c54cceaa2acf31f67991e3cce2cf4686591e8d85c6c25d06518899dc54a0c899e6a7558ff65c3c8b828e171714eab83853c3c90a728cc2de6d34ea944ad66898ff1fe8d7d814a39b3c4a4a25855d1cd9e8babd26fb2266394e24c735fbcc3e55e3e449a2642ce7071164e52e39bed4a41cbf13f1312e2428d3994dfeab8d853a2c799fe204ff85acc1fc8b4862627313295f22cc46c4dfe22c0ee8d9ca95e6ab8782954f0f10f52be45391a55873236972ac8d52c1da6c5)
(br 124
(br 98
(k 9 15 0x4ac99b5c1cd7e2fe560e6bf34e0e0514b549d2d5e9505aa4d5f2f15e9392951ce6bf7d84faac930975a96e2d539559f4545e650a943a9260d6b528556af89c6c22cab7996635d07698d312eb30d74e9668b09fa58b329d514b8af29672ab89c3c579ae2d60e126b531df643c6795f3346d291265283ca4d5ec7898ad1fe1e6735fa94ab14e5f99e33dae3fe322fcff8996c4a94e89ccc7f9570f1f620e26c717e89852c4c4098ebf8ca76a250c5fc9450d7e97bec9996a2972919f332d8b31663e8ff33caf35a4c9495e8363c4ebb0326e928b34c89933c7fa4aab478fb1ff370af8bc952619e8f09320672ab0b3276066b9e89d23ec7083528d716afb49abc1e49d4982aaba5d23f394cace5e206a719e49abd2a2969388d11aab39bfc4be520953987353d0cfb14f2ba8c0d7e2cc45a9c3d9274b16653956a586397607511264c8ab4687b20c9322e6e24c8d2656633c7f1acbf4ed74468af4088b15e936388b1427f14247d1a4f26a409267955ce626eb)
(br 103
(k 8 13 0x9b9e44b89325d0397d5428e364e5197588da8e4e1bc8d0e293a329381c94234aa1567a44c44d8e758ab469264f226973a8126a18d9d7130453ea8d3b351518d91b4b86b836a4d1eeb938b923c3ee321be5a9d81a54398a3478a34e88d08f51a764a23d372a31b2068d8a175a752a0c38d89581a3c8da06730c33ad2a46d1311ec33ad469da3af41423ec6c3e93aeb89843e0ef31078da1ecb0e6499e684bec30a52a893a2761f133f8cb28c1cd26fb04fafce651c1c6392f131e67dc2451a3e89c3c51e0e2e65624df624e270320613b4724df64a5618fa4a2ac9d89bad1a4dc819d6bf17f2b47e4eb5)
(k 9 14 0x11e7f956eb155227198191b11a8cc0e4a49c6191957c0d2b290cb23cff31c4dc7151aadd6a50ea2baaa9d455d45d60bacb1f62fd13a1c6c5197e8996644dd62271b18e5991e5fc0e868d0af2fcb37dc9c41cfb8da264acfb44e0644cbf255e6b70d64dd422551ed394ad42361d5d6799c92e2ae061fe9498655c0e323ad031038c9031fd427521e8d873758b781a557a21e75c7c84a1e2ae073d11b798751853d7590f46d035b91326f3d69a846992e575334f5d64f6071952844e1e4a6367f21e4a63681adc41d2f94a26d35aa9c1e64bc661e7585d54b1981875acca31ff1314689a85191135092f44cbf8c9d4508b328d1a2bb038c9a7250d35e8818fb9387fa591c8c9197f9cd869511b49956226770eb899ac8f0eb3594643e26b32fd1a5264e1267fa3cb31671369ad6521a68c9f63ac5594f0334e7a6b081abb195296a2beab1ff033acd335c4c27cd7698a717a8f61a544668623e6e295256b83ba7c3b8c2818a54d6730f8987f14349e129f7da8e661874349c6187b5984696c12b43a587d9c9ed4614a9ac4d570f12546851c642ccd651a34c20e253a4aa30ab3cd4abf07fd0d7a9539895166bf24a4897aa393bae3e9d)))
(br 90
(k 8 14 0x9d29ccf42c1fe4cd7e734e8752ad4e678d70e6bf29c478d60e68d5f9aecf9a887a9da609fa5a544dd1e59a8cbf85bac8584a94743538d30d669ca451c2d662745ea9ccf6b824d6f29069458a3294d649c2c46e4e85b3d7f031e63ae865b9a61465fa34ab1555ba9c5b9a6a1a4e060d6a322c24cab35c0d9f072063f9374864e4dd6e40c2ac9381d0c5967aaac9c639465f825c734f8ff6740e8693ccd3a3cc932662fe367315649c0d9e50c9bd2d394f44de961cd8e93d2616fb196698a32dd0b49df61cc4ea8c930754f9561d51b431565992651894a8e7212a51d2445d2b5939c2c32d2653b4dd71f)
(k 9 14 0x22c75a4e327508d9293a33d1f42c8d464ea1d624ccf3ae06750eb3aa848188f75a367a6b08ca766a1a467a364aa30939a72929c6b9869d408ea10b7da3e8196881a9c29d869d1a642d5e4cd1f619d6323eceb1af2918e1d5af0b46a546794e42ccf7d8b734c8d46434e33351f6106fb1a675c7d1a5152f8c9d48593a1866ba760629c40d869d97c94d647cfb23e285f667a3467c648ccd44a54233d1a1ccc33ad3b25518998738f9ae47ca1465869d0eb3f96e3cd038ca9c40ceb6b94234ceb8f8ff8c9f70b4aaf4479962064959c3ccebb3ab665cec558afd9d432ae07255f8659ac9391e3fa8c49a7679956bf7d9552844dd2a40d7f190d343ceb15675c0e333d538bd2ac9508f46a8c8190355afc8188f11ecb29d2a23d4645c53e06ab13af35fc6449caf17aa34f8ab146af458f31d58efb858a32fc2ad1b49d0b5fc0c818c73ae5e3ac8f32d46146859570326e1cd034ebad7f19116519652a51981c1c8588b9792242cd613339a06915fbed9e266a5b0c24d8ecb2ac3aa5ed324e32e6624c2f69693a754628d8efb142518ab18e55a4c8ca16a72165491acfb28aaa54ea0e273127370a79d8ea67a2e8f11e5f94eab9e86594e6b055d0ce6bf23246823d1b3b08f46c94e6a34ebae3ea5)))))
(br 98
(br 124
(k 9 16 0x8b226b302727d2952e4a6da8d14a3ea7452cd23e94aad89aac95a26274c71f4a579bdc4f94e09d49c4c89afd4a09d3993e79afc13e8d0efaeab5fee915a4e84595e3f92eb515e4592e275df393ec4d571b089d754a55883bfcd711b4f9664050f14a43c7f3ece55713469011f4838fb1335c439ee0f68721eab89a953ad305f9ee8d276ba31c9caacb35692b8d8ab07bd16029d2b4468fa52d763229c4eaccab8784e55e932ac272872ac5597ef3aea942fd4a16af323f3955a3446d5e63893678931e68716f8fce556ad067cbc0e68af32f856cbc55d0d0e2acfa3cd4a9d89bac7f843a349d8980d29f275d2ff15a2bd3e29673138d8ab1ae89a944048da7dfe6b863a1d172ad4a8d11346d017f9ae1134fc6cf752a75a6266692b42269356abc0d680aad1a2ad5a31cab4ea94266a54695a2fd3ad781843a9cab2845591943a9451cd75091706143afd4a23e8744c40e02bf5585fa3eab59a3429cb30e62a94abf95846d145517ea58085fa95ae9d11f558cf978c72cd1945d0e20cb37b8af31c49b3c47e72ab89ab5d725256599562cc9f13eab89829e2ed31455989f698bf29cd32cd3b137b81f49d89acc3e9ae4e45b2de8b52b4c3a54a50c45bcc9aa7c5bce626ab878bf2ac43d562ad7f3b0fb4ad3799a1eaf1665b90f21e67ce556126812ad5e17e9d0af43e72ab52c4c55d0f14e5b9488f11652a9c5289c9b526af12b49afe6e29c3ce32a54eb5e0644c7b90f3cd3ab322e8f84793b2f2731f5990313940c4c9cc5d5e9309d56846526815795d1cc2764a94c0d3953b3c89a2e2ba81b5cf38c881c648ca3d5e10379c657ea50f38c88fbcd398b91f8785287f33d1b3989aadd73d)
(k 8 11 0xaf8582ada7073cc27d5a18ed313eb346bde26095a168d7bacc13e8d2b636ab7fcd440cfb96869c1cf308d81c94599561570f3cd1b2d89896c1cfb25b035791b40c11a9181a1eb311b40cea8795aab7fca47da062ac83b4e6a24ef3236fb0de2fde703236226d37bcd63221eab087a3c4ea9deed30bf4693b45cda2fd3a16d570392a942b5d627606207598888715d2fdaf0308190e5facc1cd7eab46bae522ccb716e91c4cd707359bac5f881ade266b8ab75a342964e17f0334dae15663a94d389c465a2d4ab10f89ab43cdee3dc1a53f1369c4443c87c4d567982fd529d2b48ca732d75a940fa791a6263fd661feb37b8910ff5989cc4d567916644d566969852afc2b2794793ab308997e618c913349594e4f2ab75a366b01))
(br 94
(br 128
(br 154
(br 132
(k 9 15 0xf730c458d6d306b0d6a3919197bb2c6990e4a87349d470b0759169f798770fe779274f9ac3f9de4fd0c439ee8f659862b30f27c939d66b0e61ddd6f759843c8bacb0c9388c96a59ac8833ac85a4e7328b2c1d46387891bdd1e1d75b49d3e28cdeb3a9a741ae895393a2754630c61abcb30c24e9434aa8e5a30c3bc8f41d9ea32cd1a28cd314e5192ecb0aa1d47d24acd6b2914b5189f2cc8f699131661cd46f313ed33d8d31ae59bcc41cff1345855d5eb30734fb4c57a96149b3d5d4b398b393a8e1619ea3106255aeaf07fa19aea715eb375cdca18939a68f22e1d61683a1eb322e3ae1612f6f87d0d0e4842be970b49cd6196779f44691749cfa8f2747792183a4e6b5192725c3b92ea196653c3c35abc798b5839963cd07358eb52d0fa19fe26ab14349d215586b1ae8b2aceb6188391eab0953dd1e484956ba7da60d75741d2f1a6235d6f7599270fa52d2735c8475cbc50d4e2334359bdd96ff)
(k 9 15 0x12ad723e4f8a4c1d393fc4c2ad2e2268faad860deb325c2253a9f6b8b30eeab2729f16683a5dff2104fc2eae27c89aae662749f2ae4227c42d0e89aad6a23c48a754727159699ae6182cccb93a448987751a9442d66d72de5beb2c34e89ca949cc9c4ba729394b04ea1ccb53acb0c4b8318fe97838a5145599cc4d562cccb10b51966af139958a72ce961df4b13352ce23eb2d4652d2ac3166d70ab35cb34b94f54c2bd6b599cc4e52116c314389aac9da164ae5e22d4389acc978429dc7f89b2dff0f1399493a7984f89d51c4da614a519dc50e96a70ff276268f9ad862352713b132320919c96e56ff5992705995d2e5394647c912953b1311a28cca232a72cd3ac303ba75664850f10b192d54eff65bdc29caf16661a742eaac3288f9955669ac87f9574b1cc4f9572729639a4e14689aae5a69a4865a7caf2cca71594394622626ab9c837acc35d074aabc47e864860e50e26ab09cd66aa5aa9cac8d233c8f9ad223ea8e52eb))
(k 9 16 0x225192645292a2946195e3fa54a3091273ad0f9c86b8c8952945194a4a946135305bb5cc369899295d7370449470e63eadcd7095a8164f381c642dc93a073b35c254aab12712ad73ae161ac52a76468992311a3e8b73bd4aa314b13092246493593a295472de6e9584dc42a6529ae3235da62ac4a8c352a761e2ac97c7dd6f91235796e206eb5184eacc11e6b91abc1ac978995eb7428eb06f34c699accf5186f5796e911860c2c3518eb48d5e2bd6f094a91335c12546eb0b734d2a2ac3920669924d62acba9116e254a3a38972acaf2dc9115e8586f698735b924d7095aca406f359c4ef2de0610b02da3ce2ab359df0352847a8cacaccab0b74c90334df22cc4e8d6d30b247b2c1650e35aaeb29110b51835c0d5665a964e2970f3dc731195392f48cd634d1947c0c28c1fd1e146ef4e88755d2e1e26e651cc539669d7b8ef05977a9c779ac4dd16558a721e5635a3cb381d64528cb0feab4beb22cd1f7cc9d860a76192a1231673baca74a58deacca4d70313a274d613b594ab4dae157390a728cb38f8b330c4692369a653a47d57592b230cab2cca393be41670f47da685ca5d6093acdd72f4840d72b598b375853d0c1a686b365bddfe4ec36c2c858a3818699869514aa3a99448f9219386b818b714635a9616ab1eea1a7e50e4e3dc9528bfc75873698938e65bc2c81c8d4651c7588f699973b7bdc43f87f779d623c4a9471f6988f2cc2acaf2551eef08d479de6b818449961ae068f10361a765e1d673065a155d40e325b86b69a3c3dd038ca76475916e1a656a3ca3274ca1a6b31a7470a36996e6b5a8b710e7bacc40cff43aac40cd247c6b2ccc2a346ca61325))
(br 124
(k 8 12 0x8fbac34d2a59b5c0de914cc48c7d2ac31277d8958f8c377c2428ce235e32698d377875aacc38fa946186598651bbe1220c3ce32958191f758eb08f32d46c32be36cf0cb30cb73be661d3298d8a50d79ec647f9aeb78188540cff2127f75852aac93acc4cdde93b0c4894a61c6c4265235cc399c0c95909a39136b889c7e4eeb0eb488259fe5293f1335e66d34e927226c332c13a9151851a269d61c6c24ec328cdf031478991335e4eeb6786b46c4ec4c5195e53bac28c871fe26085a1ab54ec30eb4ad424acd647b4c5383fce5464782d4c669a3ca77fb2c57986758ad24427d229d8989189f75a344fb4c48ade124254528691145a1caca1b2c51d1aeb7facdef25)
(br 132
(br 154
(k 9 15 0x196418d6599aeeb0a389bbc41a2641c8f1461ed1eef6188f27c7f0799ad4a439863cce61cd46ef658eb30daf332367591343c89a75370e63f8a16188b0e69f1fdae275df1b798971cc558a1bfd867998c8da4a3accb838eb899fc0899ad3a194b74b61bbe66297433ac22687d2d86ef94a9c538af087a1c3d661569f0b5a3abe262a6a712aaf2369f6b85594e7f2261d693c4d3a34c41a8c418e7279b825692d78da7de632d4b125599ae65c84539272bd6649d96e97f813e7374a1e44d5eab27a74b2c39a52538734e8c2a377c2c46d8646c1cd0e74cccc3032c9c736592713b4b8985698473253398583eab44ea4636a37786b12ee90faa31cc5091944dae9d0e9458a710baba4e8351cdc30c73748c328e2627ca714e8b6b8a728ddf1b798a727287b2c4f94ed71065391b4f93910646985471375b3c698eb0ad3ceb675b0d4e0ff1ce163cc39c2e32a71a624450dfe8713e732be1606323686ff15f3775c956613f430fef30ad6195e21e775190f3cd4e3ac358f6af59a04519662cc43cca50a8e722be872906b618eb1229f59a76261ff392963fe870f3a44a49d3b8a325d9e194b5284879e69d3fc4c43d0210f4ba04911c8a72cca9a5c87a668f3a88995399ce43b90a4bc3c5392ef34ec6596f7)
(k 9 17 0x32cc334cb327cab08f4f95606b5baad6a1f6af4a91335cf31566592951bbcff0b1966b91a44cfe22e79a1ecb778fb196ef3ad0f8f91f35d1328e6bd0c7dc9c659866bbbe520a577b2cb3166d785a744b8f38c8970f3a5a8dde49c4fc2c32e524fbbd0a1473744ccb146ef5a9191970b1f661897658cb42d46ef52b3c2ae166b8c31ae39c2c6bbac85aae8e33cf715e1a6659d54a6bc2c1de57adc1d2754787541a9616ab0c38782ce16eba394748dae9d288ef35c40dde40e32a71865994675c7c819d6cf19648d66f71ee8f8a3778a33dc8fbae8e1deab54e1e3ac8795eb36bc2d0218675a9c939a675c7c6ba1e16747266d79094735c659670f74c2c6190b08da1bad664e596f77f881adcef1d232dde9d0b32acd31a6eb44861bfc8d3bd3b1f24e77b3c11ed33ae4632c8f91ed39dbdc699d620481a754628eeb898ff206750735595e891fe0ab2cdfe592049f51ce62cdae9d74869a3ccb28ea783590e39bfe8651e6eb37bc2ee227d0f32cc335cef0b73be66a709d7789f234d375c7c81a329389db2ddecf091accd332d1e186699eceb32e6e30c619d6b332d3af7ac842c8e65bbc91c0c11eb38588f69bdc478ef275462bc40e1669a1ca3226915a87bacc40cd643aac619222ccc2a34687f33cb719659bdca3059baccb7b9ccc30859de6999cca30a1d43392865b8c377859bdda634dd7470b342ccb7b9d60a189aaccb1470b77c3c7796614e678d74b12a52cd70b819a62bc2264aa0616a775b5e5325))
(k 7 12 0x6bc84a30a735e42c3061c854eff1fe5788b6bc2c2cc9f236f389825ceb131453a9862727565bfe32f715640cd74e861c1c8d9e70f67cb46ba1e294399aea72169f2bc14e733a8af4faac1fcd753b0c85859c2d5642d970f7f84e93f130af899134ac4d53f0b7facc2cdfe28d4acb30dee11e778ef5b8b37f95f0b3dc2ad4a2950644c45956ff87a9c529664e88b1df3d297291170b53b5e0725))))
(br 90
(br 150
(k 9 14 0x1f5e648ca423c931e66b858899972742c489e6ef6791349c5f99647c2c5590f659e6ef4e8ef1e60ab46a2439a75df0b13913a63bce2624e52b2cf31571377b3e6a12e81d0d35226819de27c2e8d2ad5589ea86ef07377cdde70b226938fb44d3785851c2d1340c1f516f377b3e221e656a4c899a42bc67ab50f22ef3898a19fcb710349b4e0e089946af9c9e70b122b77da0443cd72b636bce264ec81a2cab126eb83833d5a33cbf48cec33cbf85a2c489aeb77da3653091397583909d6b8a31ace6518481cdd644da625e1e515c83592e519f444c6b55a445f85b9cd462455a15651cec488e68b2dcd60d67dadc35aac43922b31167db5d2f090ab2ccd65f8da2ccba24c89aacb321e9728ae65221e75ae45197e051bbd965fa74ca28c970ab28de655d96ef3e83cc45b2eae5135c254a15614655a251a7d2944f9273acd34990f528b316655c0c5f89f59956eb10e89b4d1ab988c048b893c5c246b7097d90983849df7093ae3e17275a12fb21269c1c779073ece9558eb2e5a73324e8492b245d71f4e8af0b324cab28da6b90931ae061ada7270b32fe4e8792f43d1f32cab0b947cd6bf469a6eb80897196978735fc6d032bc17f434ae072706b799967d893bcddf0910f9592b2fe4e17f2b3ec4793e55927499471f46bad9ef9)
(br 124
(k 8 12 0x779a6751564987543c04424919490313eeb6783fcaeae5669f7b83fcb965966f71730308f13e6b439662ac35a8cb38fbae028d17219f030cb28d1af7898f74a6124051f157437587fa12cb127031564986324ca367bae6e0ab24e531326a3ab2c23596f724e49cea1ff1f23f2780bac3dccf46c0d0e40d27048bae4f010eb3fd1af759ab4598638a551ce5278989392b46acdee14b1f3a48f97252a8e362acf7404cf26695a028d8188f2ac89b3cbf2cc3592b479660b3489dc4ad7e6ba1a34202bf2cc49966445471f44ebb2775859a7c7f9d649d13489727506b13e3bbdd663acb947a34749133588f7ba95a69d)
(k 9 16 0x3dccf13442d3e21ccf2ae1f3d2869388f858ab32dde9d1ee3dc75b3e7a4cc44d5743156518f765964659d6559ac859eeb3266af87328d9ed7266a18ab1eecb28cb23ac77b2cab35833ce6eb27287b2d1ea54e82867375afcab35c439465f8bf2ce762cc75a3c47bbd570b0a33ad7e69966f707335d4644d560d71313ebf13e4e89d51b5dd6cf46cd4879036b90f35d3a0cb7bcd55a20693274a392624dee35e073d3a8bf296f70ab3b8d643d1e5f87524566275aeeb0d610e4bcd6b32fd2214659bdccf0d2935682cc8b5f9469d146cf6bc0d1b2910b7586b84856a1d565b851bac1547975d645596611e35aacb3698ab2cc951acbf75ae451835afc67946d77588f1ad561cc871acd7698732e30759c246b86597e59a2432cb35b54655514917585fbac65966f715649c0d72166871d66ba8c858d72cefb4b2143592a5f90b519cc4797e21cbf599ae0deb32fcd735c0e13294684ec244e903359030d70b09da5e6b81bbc75855a3e1650c77a3c559ae073d8490b2163fa746586b758bf2ae068d5cd654b011fe8188588f7b8499572b43cd781cf432c8bb4dee2169eb4c85aae0619649da6f71ee2fcd785c0e829d5290b217030d332d3af706bc6cff8590946cc73fdef3510f1231bd3ad781855c3c55c6c5992631d57037fca51ae91fe34ceba28eb948558872aeba891567935eb252849a74ad09369a4f5d21649d3aa508f0d6b369865bdc4793e559665fbac5fc0eba8d5c87ba7cd714b89a1642dd62970b16669819d674b85bae1e3ac67c0daf3d16675839c2c39bad3e21ceb49e1e9d11a10e578a3cf55575d2d27292aaa7b033a8ff2ad291573d34ab61311)))
(br 124
(k 9 14 0x24e26a8728e733313b230a59fcaf948ab538c32ac3a994778fe3aa853a4cc51d2d2767c4c5198e52c42cccfe77b2c30e964245c9869d5192913acf093678c34ea84aec7e271b186559ae2ad130ff43464a186bcfe333d5393d12d4fa74aea73350c327cab4ec9e3e4e51108552d3989cd51911e8f89f8991313aa36bc9d9e50c0a3aea3e861a567270d64796633c9f13d5648531e868f25e7f93eb393c64236ba9ca6a28e4f1f80bac13ac733d27898a188d41b1c20e562862620c4fa8e86cf75835c4c89a8421d8e1fcee3ad0611b3fe7271272429fd4f431431f61831d0e7f26e51a35961d73913f4b464849fe3fdd68d09d3fdd72759bdc7f9ae8c919127618ff55ccd3a15694a7b195386395f1914f8ca4e8f50c35926b38089330c465260f6ff46acdee1aea30f74e62628dae75d0c759ae898a1c4def190a1418914ad1e24ca36bc9d9f03)
(k 9 13 0x19e7b91933cf79d877a068719651b3c4f9de81aae173d274619a6659fe43dd64f4439d43bd866ba76664f49d21c898a59e93aab08d759d61632c52a8c3aa7a21ca31966b35d0244c51b5d1aeb678469033d27430cd332c59bae6e30cb30eecb7f84f1858e757bcd442d9e156a110e42d568d9e8874e834dd71f20675b3c468a4a1d430b196598fe698eb32c49b4d4231cb346bdceb1126a858cb77833e06618a32968765bbeaa186a73dc40d46cf3285590ea7051b2ddecf206930cb50bdcd2206871eec324c1fcd349a84ea10eab2cca312a35c899473981a4c6194624d2381b3c5186b61847c2d66f746ca423f27619fe11e559a53927319758c334c23cf210acf35bad721ac559863dda6185468f146b3848659a6f740c43aac81b0c69a063dd0361859bddfe1a681a8cab29681b0c439467bace128d94840d8623cb3758552bcc3190eba288f3acff1d675b48ebac9e430ceb478ff948c310e67956ebac9a4818f710aeb1972740e863dc7fb4c67a96eb49ca7a4f0347893d763eb988865a16b9217092326390b5cbad0318633dd630ccb7b8cb2ad0e3bc43b2d46172eb4250335d0c43d2761833c51aaeb30985828e16b908d9ac24214a228cc31975a068f47d4b01))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 96] [102, 106, 120] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
