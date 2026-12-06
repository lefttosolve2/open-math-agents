import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000000080140000000000000000000000000
def rootB115 : Nat := 0x7f000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 79
(br 117
(k 7 12 0x141264588589f5434ed24968a3c9682b9049ebe792656257d17283275cc448c888bd4afc663646d158f8ababf1b05ed7e36789725b1724d636f58987923519236d38bbe4318998e8b921c919a699236bd9285e98c4e57ad38f8488f2b91534d5395c9d4919628704346e862e672998cbfc589255c841ae51a1e2bd2e45ca34274f15e9621fd1f5c98e6a54c5ccce3307)
(k 9 15 0x828c18589aa33131570b8a88cc4c4b60e60c2de2a31131823fc2d3a0fec15588f0a37787d17a7f85a741f6164e489a0e8fcd4feab8a860a4b050ff0b2325b91642d463fc1de33308ac8d177c91f8288fc8d21455fe4948cc8c9c9121bd333111f91a62f11fe98c5616c70b92c6461f54309d5eba6264e4a53051522a1ac438cc8dfe24c98a33332828c8852642567fbcae2c198c4c4489328cc7528899727f28d83250c18983fd4cb931e57112629094a1214caac20e82b91124c9415ca8d8343828b958c21c54898e99ba3ec112691b1c18e74afc98ae5121d29d31d4a3a4448cb1f60a8e1727055ba62608f8ac8c4ce6e4cd571707d4c5e3137c88ba268fb04306668f1626088fb0532ab17a58d2560a26f1828a53051527260a048a83fc7c90ba5822728cd551f5ea74254998a88aa8582ab1315e91347d314e582f1858bd24ac11054654a495832711e23f39a293747cff150990fb398aa460fea160c85fed309ab05d24e451d2e8d18e798888b8c793cc48e8992f646264752f662891393a4fa3c8e92673144c548b8a35ea9493946c18587d2844c9731f464998b978a24ac87518e50e6631eb6858ca941e4998cc5447d1a458992268fa25462568f47da6c18294123b390c75c97b230a3a8319829194e57aa51358c9539cc54899264e5a6c17f8970be899173317244d2e2f51691139449314e4fa89a8e0e24424e269731c89a8c998ab17a4b234b94891f638952247d51d8c4ce323fe8622f339588ea6b5f89855d041d557358f96c1a6ab2f49631d3622e273722a1e5552367231c8d55662264ab13717968ab9abd5f31b))
(br 72
(k 9 15 0x8ca6b1f838637fc6c1ddfe83bac89a2af71de1fe4f22c773bc7b9be32a524a3290749d0b10e4cbbe2a265ea2be38c6cd32370b0637bbfc7b8f73adfe83b0c8590b69a654e45c85853c2cff90a647da0e7f87b9a6a785ce4127177d9217f88ba9c8785ba446913699def952b0425d2a08dbbe53613062a20e8726c8f92877a5c8b87cbbe2a46c8dbec54433d555d8dbfc69bde328f52883ca478be425dde20e813c4de1eb1b236fb479ac41e524ca329d51af49388bc2da6236fb47827c9c9742c4bc1c9992b1558ca6a4f8dbe63e0c17a9f3131830b41cfe0c695b04086c347c6c899f2d37f88ac7c24f1522a4ac663e3fbec2c68dcc63f0b1f28abfd8eab03fbad2646c3d5d67bc4c7ba370b4d846deabd1f218c46cdf177da163e5de93518ff42d0712e3fc4acff0b60c9c0eaf947c6d56b91f24b94a11f939eea524e69c740cea1c654a2571d2aa7aca5397cc6dfe1fea50b97bcc47b898d14afc7636f9898f746cd30f7a7a3e46ddf311a68d98ea5858ef3ec8fa1622df7331567fc9c47a3e24df647e563fc8f0ff8c9f31fa989311f399275377c6c44ece0c699a992f47c8f95bdc3ed0b998a52367ba5a9923eaba9b1e2a54c4591f3fccc1dc8fd4d4e458ef4bc6e0eb7)
(br 142
(k 8 14 0xff4ebac7fc6c8391b3adfe1ff271f31b0e23fe32eb3aa943a53a18d296186311f17469321d43aceac32162167f1dda6216f13aa654e50d2741c4688f69be50b0d349cea34d32ff52b044e89d4687f275320ff271fe10231a748b61932eb5084787fcace61277fcac774ebac1cdf642d3627526c75284a93a94b0c839f293a428d0c728a2ea522a74a6546bf11b4cd1e6392e2171b4d8c70ca19512236f94aa8c1d5829d4983064e8d9d532b907f31c974a90724e8d943639d54a115999fc8b12d8a9e2971157d9437fa16c7126126ef3993324d164bc6c295fe7cb4d32b714611e8f9f697167859f27f9987f47c60a2afb0fb4ad82ff93851be433bfe360ff1f2268bbe48f8eeff6989522a9d14a8aa642657f0b09352bfc4551b4cbe58eab)
(br 149
(br 51
(k 8 13 0x23cbd1d6930f92f4938d849be5d620a8d262937ba6c8d8b97b9314558eb71057b907758eb618a99a729464ff41c9386098dee3fc150b5ea847b9277f83e51ec324e3623d152172711e5fbdc4991f1bab9070e98abdc6988f8d91545deef9236a4c168a237053fe4226c9323c7cafc8cbfdd642cff41422b053dce6bf63a94415164383ea2d3a5087f4d89091975bfc6321622b1f88a1c8f9df1714944a2a31cb998c15264547cc6c82b1c529f22728cd4e2af71114386324e2eeb47ac48f84150b60a2a7f93890c7c24cda8f8d90b1fc8f0a53044c6226d82c7da6217314558eab)
(k 9 16 0x9b136ab0eb1d65c94af74d82360b333dd16bf090a951631c5c98ef74dadc4cd1607352afdd60e6a52c4ab638ab69869a6dee87099294e693911415a66380e699588c352be48cbfdd611752956f90a53096305998a50b67598c5b8b74654a4cd627317a5bb4dee8f0a2c7ca1bfce6243053e443932f1698a29cc44e8af128a82a2a929b5ee3e5110c34391e444e71f22a83a22bf26a2663230d1aff75a9c5b911559337ca0a45d337b8431725b95c75bdc61a9e5e4cc5594a2f5ef1522a7ac4453c151e22af91333ae6a5bc1c30cd353c163e4150777a5c2ae16157218292d4e62215334e5b610d349d33210f14b60b134447ba4e69a670b988f1445f226af94952f0b97ac45d60ab5fccc53bae0e14e99132509294eaf48584ca3df2b11f224e995faae2a7f23e3f9de8887caac3e505a28ab3fc55a622c17cda931fe5163ea72ae34cda8f1262dcab11ec324eae20a2f5f32f47cefa2a5e3622c2dcab3c51982a5c88882a22ab9884caae2a7f9391750c8aa62bf28650d325146d49b0429c8f608abc657ea5232262998289529493aa6998aadc7c8991134dd1662b97b883a0a85adc3bd2e5b88bbe511186a4c151e232f75fa940fa978f91734d1e5f842d8283a2abf14982c7cfeab9982ae625c94b05237110935b91f55c558e23c89a229b039af4c38f9074457e11b197fa9c7ca72888ff1eebf8ca95d6751315fa0e4141fea71577823d7a58c550b6982acff0b3fe4e2630520b156387ac443fc1c2c493a94a18cbfdd6142eb267050a55fc2c24e8ca3d6223cc75b8369d2a55fc55ee83))
(br 65
(k 8 14 0x1153fbdcd33ac83a167f88cbdcff41c7b9a70b2c893c2dd249df67724626711277157b9fe16f154645bc45f62fc8abae0e8b0fb8a88f51827563153f9a63fc305465888f52c164eef26a92a0a16f33162eb3ed238884cadc3f9feab13a4cac62ac7027633070ff0b9992f3fc8cc1dd62e4c714a63863ae4a52c5d6ff12f0524b0b93869cdd271a7671d66305bcce0e7d8eb7f892bfe4e8b0a11464592d3987c96582a51d294a744eac666ef07da656e3fd560fa9927562c78ad5498a467594a0a2699eea51320eec352badfe3bcf73fc5587fc647f588c75b8b177bee2a24e91bd4529565b9624553748d8efb8892f0b72ae2a7f1324e946ef146eb8392753c7b92741cfe49dfe773be1739)
(k 9 13 0x11948d073ac338fe639134c5ee3d51175a6c8d86d31dee25c18c8b938f542def3141c899a63d50b398731fcc731c5532b70399a6b718ebf8888f0e2971a6ef0e6c706f3fc8f3be6e8b8a9315260a3dc4b9172708f22eaf1b0d34792e45cce32a501fd6ed38a861a5c8f907319cc8b8d894c1d15445d6a70e611f334b88f3fda6253132971f18242e6327292949d224e634cc54fe46c4cd331563aac9187f31d263dceb4d81eb1142e628384789717d263ed4e2a995b860b4c3e507a2c6c858998a8733062ef711141d821371f5ebad4e1a663c7c9888fb4c889fd832704f1ddfe4788f93d174b98f1b11f4b9a66390747cfe2a71b4ccd31f6c74cc55560b77da3f1111b3dcc722d6e31e1647da71524e4ce362a645bfda60ef5345dee22dd719528c125c4b98f2324c9b216b711741d0b46877a2efb5c877a16815ea8c8387f9f72720f1b5c91b2966990b93b051a216c121631df7151468dc1d3aab0fb41c69c2e9e22ef722e93a32fb4790b1ee759a7170f955b1e3e54c938938d9dc7d8b78da0e8ca2cc77fa9447e2a8b84558e45dd71f7c88da2cbd21c7590e932adfe45445cab49844c9515519b6160ef8d89ac7dd6a383ac4cf39))))))
(br 85
(br 156
(br 125
(k 8 12 0x45c2c98e20d5ea50fe45cc4164f531666c10165070bb288d42c19d1b3d628a39acfc1fe6e28e2e2bc9330c3fa0c6b8af1fd06a39f87f28c3fb048fadc3c91622ca31fd828f1534789d2c4a941abe6620c19d224eba42be66b7106a363c54858978f83b8d62fccc83638999867f608712e4418835cc2c52c6547270af3e849bfcee0c761d1c93131afccc9992218cc363d6cbe18f1f11649936af266618af49a3e6e49c51b5c9f9f212730eb6979ac7c4b8ce24cee63bfc6192651a3ce215e8fd149f89723ca383cd4f55cc6c628c328cae4983da2f1122a8e91541c1cfe122c30e649a643f926c128e3e0ff0723ac17f93526b331871f1226091145d725726a8aac447e224de2a8b9fc4651145d7260a4d1eeb)
(br 133
(k 8 14 0x1534cc1333fcc56f27182eb1438782653ec79883a55f4f8a824a994fd0dd69b1d227e938da1e7593f43c75cdc2456f4f69849439ba54a60c3c315254c89f60bae86a718e18ea54c5154c90f315d23149fcc49fa4e879a6a54556e49c3fcfd0f1a6a760cac8d89f853cfe1e63a9487b041dca660bae8646c52b1c60bad260b753a9453b0453bada612556d4a759dd471f0398f69f8d8c5698d31a70f106af52a2a24aa19171a6778f93e9975b5c20d5e0b939a463622c8a9fc494d641abe6627e530a6a19ccb791d9fa0dd61067f2bc5c8eb41a7d4707)
(k 9 14 0x989825062ad30c12ceb98fbac57e569ba3e4c4eb46c6c14f4327eadb5d1f8d91b1864194ec1958538a78cd0cd71821c51b305471f7585395b8f87f20ca795b0454d2b69c546b8304a3adb4cc38f8c51fe86eb7ac3c1eaeb1d7158f8e91d260cac628a30a6c58fbae2e093a66d36ba86f507760871519871f1360f2c51fd1e0fe4194ec161cae1e0ee7493e4790f53d0c1a69f538f547cdc8789f18b0f53838c5c24ccf3749c5deaab69eb0f47cac4d8ee2dcc54d4be56561554e29b84d6870f53c7e36f921e8a91f4ad82748d722a1dd831f6981834353859cff4347c941dd831f758f5494338d62e66649cac7c89731c9fad9723acf92ba9ad6cee24b5b454f90c64d6b629bad1f1f1d64987727e3e1229395839c3ceba1a9c528d39fa2ad78dbfc4587387841aa4f12bc2bd070f9990f0d6af125514f55c94e7314e33847a3e7f99cafa28712e4a787d0c3fd0f3b8b94f96f458b94b8b957ccc468a994ce21c48d54d1e47d331b4ee21e972454ec30ee929720a9a6ad73bc3cad9254556245cd68f38a8e361eab929c3f94ec10fa4d5256b9c48f1823f8860e25f1dc21a3eb60ea58a3ca73308710e9f1fcfa26a7f3b8b92c51ea32a62f87fa3e753b8972448d538ada673554d1ec30d79f90f0fa2ca62164b1369fe761fe66830ee20d3e19d1e23d6223471538529eb110e31d3fd0c9b9532f88725c4bc3c46aa65f1fce243c32c7c7f3b89fd0cc35393535d4308b0ee799ab0d5347b15d707)))
(br 116
(br 129
(k 8 11 0x12927b2114f2f89b3f91f15085cfc549294ed6e85cde2a4b498a265160f2927b21057cdce61fc9b50c568e8304ac5e5a304a3a9642949073ec9893b838b79ba3c41a0e7dcfc85d3e2a23ca726e4a911156388592242d6e5f9f93f304f97f888cfc31622f904d99cb7afc548aa23073f9251f298a9f112929da9f15478529832114aa7a631115194a231524292a2b0b5fcac9284ea2b254d8f924aa7a18c72dc7f27e60a2b0b26c60a3e56304f910653937158982de9295c54a3cb462ca60f0f)
(k 9 16 0x12af904893e95b06261165792e4cc7760c4dfe45d2b0c199c75f62fcfb50d2b0fb4ad16518c569cc43f895a2cb694e739f91f2fd464fd1f6995ea51132fc8ea9c9fa0d4a234469d66a22c8d6289f4ae4ac185c840fe5796969d1e2647c28e3e3f8d75793f137c9194d44cd532b13e27cfe4749aa8d3313e7f57c4e0e29ca9a0c3f94b554aaaa68b5fccc29cd75bb4c1ae41d56662aea3c4e4220eaba84959aabc2bc9f8389f5fa8e164dc48906619473f0fe0fe755f823e9e4ad1d8fa5c7f22d6e059aac755f3302fa44e64187d2549fa45865191928c4891657ade66c77dc54539ae0974dcac9135e3e24cd729c777f883b5d5e3fc4adfe4fdf6a51f6c111f15048a3e6e8f89195be42bd470712b7f95e47caf8a9434dd2b11e917c93328c23d46672be0f91238a723c5393347a2c6735c7da0e41daeaf22ac718263a44ba3ec8e922a735c48848a56566bc7c4ace24a8ee6b91d35c9153bfc4ddf683851c544ac1daeaf3988aa631127e24b4360bfc98a2a60c2c9b8afaae6b89a3e1e49153be45865a98a6a3168a2352244c9551c1d3f1b1ae25af98f8734ce564b5291334eeab1983857b5c9b24a4a9dca7a19214b45052d4648d25ac54b92b4a536538c13bd3c5260e4552d6097492a5a3e6829f8993b2269da82c129e6b9334a626086998fe8f26e56f96989593d8e88f95d959ce321cc40da64a4ac50d061cc833a87346cf55d90a9448441c954ec1456170f))
(br 131
(br 135
(k 8 13 0x2aa206b70ff4396be41f532276a9ccd1f54a3a2275f50e5a92d2422b49496665265629f034ac38af34396c4475a3613a38d56662b3339289dbad1346e5b1916e5158a5554f16e4c9ccac903aa974b21454fe36a330e3f292f244c4e98e92274553163220cacc6c54e32a4919a1bac7ac4c23cb9a496d3ad13948b10f2a11468d274918cdd4ba20d2b2b31b08f61bac53e52286931392823cf2153759e6ea96d24a189561878b0e92f906725e2650d534fdd60e6a723c399de371938830eb240d241f491234624fbe44183e98b13a79132eca58335)
(br 117
(k 8 11 0x11911e2f94f2924a1fe524cc58a6b3f8ca0c8aa222273511ac122a8fa66520b998a525f11a388fea7488ff13533a7ebf252164a1928998a9fd07470a71c5fe4fe3e4dd1e2527723c2873f3fa9d821cd1f252ff1fc8f629432769ba2c9887f9d8a7a1c0c1fc7b20eb21e6ca292792a51939cfd7f1d04466671399332867328e3e0999698ca385f11c9999a2c19c5751892a3a889c4e73f5f93b25b431173347b5c455458887f42e4a23488d0c50e230b9684c9d4a72a2a19fc6088ad4d4b4fd32495730b98861164a49e249115549725d08d5cc945c9e2a4b066a25b4312f331433990642d1f51cfe329f)
(k 9 14 0x9f4c4418a961cfc8990b368fb44cfeaf1197d919296bf1fc2a6969f899312a51985a8c13e5a4fe9985899017df641d1e8aa98889f35c4cadc51df6285550fe57bed064f8fb28daea9a4849174c10ea488a14ad55419aea92de5223cbf2bc488af41d5457a7e1c516d72a651a7e33330e292a5613ea312b92a5b4b1163fc9f4b89d4ac9f3fcce264cc5ccd45566719026b2b5c9fe662269f51cb616f10ce518c37f95e44cc32668b26645abc2048b5791ea32389123c4cdfe4cd1e8b1334593347abc1ddae5788c9c46bae51ea32e91d2442327199b5c48848d65ae4c44b53548d654595c7c4d6324d51d7c9251329529e52ff23a28d336babce626b1914f311f3451727c885cc4f92daaac64933309723e675c88d11af960a443c572549f24c5254d632a34fc6c45e5a2a62a2664a2bc15f3b4190c2bd1541966520578e2995b8a4ccd2d54c5416e54c5486514c508f54c54b329a388f1452227353839ca666bf22a9284fe4a5994925454316b32d889fe562bd2d54448adc3aaa4c50955495150caf3fa743167e0d66d28d7e4ed4f4782e89d39cacaaa933b1722a58b2d3f9c63b03)))
(br 136
(br 79
(k 8 12 0x11524e62b04565831f4646b89b29c8f3065612e9911e53b063ed306296d2e5c54728e5947d8313047b063e24ec18984dd1fa2a7ac14543ccc63650d1744c98c6ca1c7c164c11ee268f9af332662c5ae89a86575418fc9dd6f525626ca7a1a3e26650e4ef5464608b9255471f758d71364cd1f2b236a76993328a609472728b1b89be425a46ca398a662a4c498d1d3f1ea92d0c5fa8dd64c48c9ea50e4a89bac4c953153d9371255394341a265914e89d2cae88d1e6ca23479ac881a0c7d830b)
(k 9 16 0x75c4c23c63ade6675bec2a49928e2a44e4e0b2bf75c2ca7a624fe5a2be27030b1a8b1f8da2609949d83132268fbac4d91e5155d8fc6dea22693a3e90d748fa4275cf5158593327aa2a7f1b2368fbadf6262fb819d493a3617ea7c0d1b2663f98f2d9883f97f4b2621ad0b17f331fe5a2fe42592371f60812b414f6eb0346c4788f998fe4acb5f22932146cf924e586430b2921642f8c5254e699aca36fb17e2de660f6730f65d3fc0e7e4c4a93e5290f214f57ccf035084d97e418bf23edaa92dcd382d262b2b029d4a4fd2a8abae3e46e2649c38cfc9f93f3f8f92927cd7c60d3d1e295150fef9242c15fcac3e4eb3057e578eb0c599be6bea7c4e0614a75d0c5c932b722aa931422c8f8d8c529ef94c606759618a9641fd21819d69b25653c9599826cff159bb1c4cdd71f7d9133ec44cfb60a2aaf24e75afd1f2428ad3c564b26384abae3e3ae333f85c741154dc0c4dc2e9e0a596c2c4fcc1818c1858a723dd72508f75bd6862c42cb04b71627f31c7c8d3ada6c3058a5093d20b592ca9c608ba8f9583994b0b2b6a1bac609d6d30f93ae86619a69b0e63f9433a8d36087f5ba9c2ea3e3f0f0a32caf99380974cb14a99fc8428e7e23cb78accdf649c1ee428aabc57a2b0f8590f44cf512b87be48795f0b6990f2bc5d23f3145423499ac873172a37dcfe360991e63e1e51ef511f4aa4ab913389a4e8f8a99e48b85afdd6d7))
(br 146
(k 9 14 0x46c8ca2aff0d38ac3ca1891232524bb1d43c9f7fbac244a7c766252450923298a85ca451d1730f75c0c828d33ae1e81835d4b05041c54eb5fc2e3242c899ae7b2067a89127e16eb5ca8c34dfe525298185cc2d0398885c64b94a87fa1e81a9c8da568791b7fb5c2e61681cc43fe3211e3994c55222569991334e9e1ff2b39c654ab712b828a735c3db4dfe43c91274bf4dc0ce71a4a532b8188ec0c46d218f97ea791b2427b4fc2e621c443d218992185a066727e579a66d0d36ba5646dfe45c6bc852b8591c8591d8189b50d1f879033fd0f4fe56735292943c69a26ff21e95c0c54d3e87a570b8a881961545497fc74292a19fd8b0f12185b5c8194387a3c7f89b1dc879fea7a190b43e3e2870f6b9cc17e9d51dfe4c53351c10c73a9a434385a7dd69910b5187729c8f69823cf6418ee9921646ae60608d26626770f6a7141526068f1722ca0e1e42d0311e40e5246ceb40d72912922e61611ab9216234b69981c741ff494c8ff40e532b238a7216286bf81c744de06832164fe067f8b95fcace62168782362669bfe9242eb27921e2375982846d1dfe0f35985a643f8812a840996162267f46ae53ec1)
(br 141
(k 9 14 0x13710f126ff53cac3591d3bbec638ce2552e2653634c935390f3bc7c6994623e959f72120a75c6532d71f69589128c8a9d67ca3e3e2564927e7587b8aaa475ae489a56f9b093f2568f2e45551e23e2a35dd635e7f191fe2aa918f8910bd48cad1ef93892b232fb4c48f9ae7dcfd150b929eaa958aaaa2fb44e3af94c9214a40e25ca3df71d14e47d1e911370917c9c51e2448b53cad82471727d8b96b8b929c9b94e4fd1f5cd856e47c5cb5c9b848a9e5608d8ccfdae1435556182cfc96be63eb738887a9c3e55f370f94149ebfd0f53cac57bec2e5221724a9dca7878989f2b90933a8f548a9e571f053c65fe7d81d6db21828a1c3dd642e62d74c8489f2829ff2b0777f95efb027a9d221264d54348a9e571f609cc4658a47519aa8d74ac6bbecf63ecd729caac7c4890b314f54c97c8f988879dc8c919232ff3ed8a7aa64465fe465f68f758d74a447cff48c6489931545f653a6454a523ecd74ae328f8a84c91a4897c8ea1e485f6af1168ea1e771554c8994a47aa0ab948a9d825d07fc662a7583cd0cd37c8f912a5cc7cd7172505357cc4d46464415ae464b98fa26972428cbac073a9b14f585cc4544ff42e331526218b138ebe5320d39ba9c5c85f698c534d4f2b0d32fa6e1e54e5c9357cc7c7aa0a62877548a71ad7218a3c91b357cc4d829f)
(k 8 12 0x1294851923a8c9ec266422bc4194e732b27b8cc2c8983fcccc72573f8593f1054897482a6607311411f681a831d0e3215483d91e4193f38d3c738c8339dc831fc730f18e87dc16422be32754ca9449d0f89829499b28e71d81be48ba168790b0599f87553d154790545453c757f030909653553c3e56454548b3214ac90882afe563163a29e1e5d06b0f2a1206c58e85b34c6714e35a5e574f1421d67b1fd4e49d214b4d69f89828caf8ec4c89913106a98588e9fcaf7dc840ff1f828a37d80f34182a7e2727252a48ee7d91f85847cef1d1ea9f89bac106af8984a60b21958a73ec549f2564f92ca943b87144c835f8795391ec58ec0c0fe8329e564844f84f9fcee53cd6261fc8f09f2927cd95d6778fc3e86c1)))))))
(br 97
(br 135
(k 9 14 0x81a9c539129c96e112a3274a760bbc1d906495de818efa196714f0313aef89892a871327292982484a1ce4acc953a6393914e50c9652efa59ec3d894aa45891a6291154a5e0e0ff54a5d823bc4a4c7998fe835b89284360a8441cf94e89c98d2e2229ca5c515f24957a9d25ac44944b46738ce57a828f6a5478d3274889e439adc9f846d660e314d37ca14478c643906c10a20e707429295b89d478831fc8f6092c508789649ac1c88a6af9ac9113055213a3fbe6867b53cac26af93052e1424aabc9a8f94a5192f8294a6719ca5ca3838acbe492aaaa9c1c8f83abe58f43139838564e2b6a95f32b4782a68b292ab354e47c894c1c9abe4765667f1f27a306a7131073e4e63790731882a8c389cc7b9fd0c26a54a25394b8a1ab285253071454d539a9a22f9399073e4973dcad4f1b1254ac296571f478257298fa1c8f89c8c5589c4be970a92ba0c389495894a8f8391b17b2511b4a67f1f078cfd539c878cfc5ed4e6a40d5318b3f94c1c4383a9cc8f1ee360856291b298392988894a0c88a1c9a9ed832b53bac5894a232274c73c52944c9539518f131d6e4aca298e8741495ca62248c8989aa5a6331e3e95be6369b)
(br 142
(k 9 14 0x9cbac778ef44d25236a981939838957ca8c126fb4855241cfb9c9f2c10af46cc77da0e18efb4844592653c6dfee90f1898af8d9277d893a9e54c44c11827591325819033ac57c6e0e1d7070a78dba453b044a952b77f91b3acfb40cf92067ca8c7f9f2e92067f9f6c120629e36112a32a5d70714e62853c5465315221f71554844c6cff4aadebe630a77c9f646c8da737115e638a94e636fb0fb54c0d6e0f3490a989c0c44de25790323eeb46d4ef90f95295e1dc8354bed8224e8da949398e15f49aa636fb060bec8b939138d84b8ef45c9c3b91f1b5291b53bfdd23ec25d395495e18af90e6e90ee9fce54f1b0a77c945a4c0c9ca324e5524643bce54eeb839d45b9de7491b898eb0a12555ee912a4889545552b71525087553b05fe3bd1b14e225de3e53118a8989adc75c945388989b06064ac2dca795c0c1dd525788f5187514339a4454a249ca354f1b146122c52354e5853928cc154bae0f29)
(br 149
(k 9 15 0x69893bbd0ec110333ba446e0a81a0ea188ac0c4550792c6cce8f08b3ae2249d0320e49d1988baccebf136839824dd1b242ff74874c84839820fe6507f9bd55d3151394795574c64ea1a64da5c1ff253e6363e62a0718da45338ca3c749fd7a182839ccc723692a228f11f31d1f4911b47a248dc660aa50419393ace2978389cc6c33c0c46ce6459114bccc7f20ac71f283a224450eeb47ac497a7e7589b20d8e26cfe3ad7e1d61c51199a2c4460675a1c979fe38a5e0e41c21d7f031f683c6c46d231073f90bfc81a221453d536419462ac77480eb4990a665f099c1d0577a1c7f9127f1074e87dc5511414fe8360aa4888a93c47fc858222a3c60ac1445a611b071219eb043fa4294c46061c44da1436a3c4490a479cc7f8ff4b9ec23da60c190a247fce52e152c118a850da8f399d48287f9cd0a18d824e48292d1e918d807539a143a9edff1b15281b048a88d9a87b10ac51253d90a9ca36530705994c45d6a71163f90341ce629c9b8d845a7f217f9153fd036391522a81a3c26ca7afc6c54bfcc62065053f7fc847fc64749494649b9eae9b886523cc797c54ea1f31b18f0308d30491818c1245a6a720683a2a14f1b455eaa99488ab1c60922a724222692484c78cac45248dc851234c8b46cc7236738ca9456d3f41c53c6c94b05fe46d0723ec10fa8fc44e62228363aa60ab7)
(br 156
(k 8 12 0x9a94ac72be3aceb1b045af6464fc52c9df67592515b4b91f1f0c614a549c4eafb11e74a3e0b691a1a9e36ff03ac6d4e3dc47bfe6e1f24b28e3e47c29d825bbfdde1d418ea50c78daa4ea5f1524d83ab1d6f3716e3048f91a0c57946ef7dc5447dee137371d62a646837a854906877dc441de839984e9465788ca3cef14a4ebc51733ad82455251cfdf62a457838af51f4511e11ebd38a8c1c54a25c8b5485f579555154e750a3928a91d451af4e21432a4e67515b9aaa6a198d4e918d8831122f4e248a8c25f193aa944a4ea3fc5741aa44dd433baa64a48ca5275252919fa9dd707)
(k 9 14 0x50e528ca9c47d357c91f94a328f1ea7da062c29523e7daa62ab71f68181dd528b2bc972068da9e2644cef3ec77a3c8da9e2ac123223c47cde2a908fb11b899f697549030ff44d2e50ce71b538f71a67b98f150da9098f1b22a90c0d36e92529fa660c145cce2a1f715818aaa6b1915e5486d5154f298d854c543054f2975c1c09b9189b7b93723c7f152c77dba62a3c43dcf63d5167db044dd2969ba6264cc75c9c2bd3f919d64dc9b3adef298893f0bd45ccc3891a45552eb8384cd6e3fdd31924a48d827492748df71527e0f6af0e9464b7182a98aa2e662669fc65d707aaa0c8d857d1f4fce31b12374c55f64a5250ef6096f1507129e3614f1b7496f197f87d8c1252e977c547791b5393725818a71c48cadd251f68fb047da3e296325666f1b82816e54c551733116359157dc0c23d3a9b88cbece20e62b53c6c4d64a8a92f3fe3229cc194bae0e3bc28cc141dd6a70f6a90d23dadc3ad1b839157d88abedde3a494c1d5246cfb2063e6369b5b87c9294d60f1b5398c3be2a908e98c84dba55241cfb11581a6d6e13625c6c83bad4e751154951e4558256483be40e28f8dc654a0ef83ca446e0f19226464e277be546bda388aa328fadc8aa3ec111e3fcf90e24dc163f1b23e779ee14f1b7fa06e907fc6426c8f3a90f157484b9371f0718ca3e36fb099a3c99a0d1622b037d84b94c8f29e364645494f2975c1ec691)))))
(br 105
(br 91
(k 8 14 0x9f7cc6d0313b818b38399fc9f98c951109f2662ae985a0c3d47aba61e22b3b818368ff153c61604b4989f39cde36a71ee3de1e4fc3fc0e6e1fd0f0b2a9948aaa627313f81a1f29131498d64fd0f39c6d4e14593be50522af717f989f28ac0c2d9153e4e70f47cac454c12948789143e0aa720a879de7621f2921e88a0a8f958ff2b70543c489054fa5687a3c879214ac39cfe0aa78d9113a41b5224ccc4890931ce364e5e2a78587ac4411e53c6e57053fc27f3978c2cd71f21627d1627cf6244992552d1eaa9948afa7c7c9dc54a9c47ceea30ee7b23a959ae361f46b7f84c50635d1c4c532265f31d78c4c46c8dc3dea25278c4df213f225332927689bc452a2a1cc7b1326b29e7f1b829314b43f93f150e63d8ee56d3f1b8587b23290a2a8b1ea52a2a294d7390958a882a2c7b1ad4b2505b4f8a53dc6dfed7)
(br 96
(k 9 15 0x113256415de20c3ea3626a911111b38c151e1fe829ae3e1fe6b29e7ba0e263fc95c15dea52365e85e9ed421fe82c6c2a6364c45ea84e93dc4cee16c8b1fe878ff899ec7c9414e5ff1b7783fcac9bc2c8783f8984fe673785dac42e6e3c537899ed0622c4460a17a8296c3293a3aa0b4587cac3d622879254ae0a7fc6c8fbad1e9f20a2770f237053b90f277054783fa0c77474264ef0f074a751b3c4ee9f8988dc3c103398aa3627e26f925247c15dea30979fc8f43cc64544792177c0d0f22a87c143c67a416232b2d8a5c7caccad13358f18580b3552dbbd1f0c7132564ad1f3a90342d05489ce3644c4ad1e8fc4446d398fc2c4786f8dc3dd63dd051062165339cdc81845c0eae2565b2068b97a749290b8ebc443e764450f959d68f0e63a90f4286b23e959cc8292d231b5288fbc445505446568f23a20b1f48839875414bf3f47c75a3e571b49882cac85845c451742ccb372ae9d2d64151342eaef111543e5623e95c3dd68f0499d495c5c95c14be42c9bbe5053991f1f32b7586389c6d3ea7)
(k 9 15 0xff1d68f11e9b1133bd2e3fd034151f1b11b4b89f44cf627c9712b82a951f1126e7789f8d91140d1ee920687875ce4d743c931f29f8d84bcbc529d643c53889cc429393c8eb3b89108d75a1447dd6791ea972b91f0c70f3bc9f39c6d3226491129878a6730911de879cd3248d394691d24526132734fc6dd21d292a230314a95c3c7ca06828f987c6ceb47a9c27e266b91335c3be72879131f2ef4f8a56bc6d0a40d1b081cee4a4dc87bbe36a5478779ae9f089a37056ba95462171d21683216d7045ddef98d8d785a7c8c90e4ed3746e2e4ed0f818d70f683033a0e6e871af1785a95d246d0324a236f940e6e9b08dc2c8dbd4ea42c9b46e1ea70d63a491a2aa18e89b878f14fc4c7a8479ec89a469b9292724f1d43d03749332aa9ec753943e36ef1d289a2244e0a3e5231ee1e222f5416362366b2427b85b5d32af21e4187cd7c75c5d054f9054ddae25ca714e4bb5c8ba0a9f8d86d11585cdc9d13eff06d9b8834ec4435dff2f1de3bca7958a71f29b87882a9c82a5c9b6b839b5c7c9dc39a9c9b4fc6d321de6bbe51111777ce48988cbbc88c4df29d07ca7e2643c9f8f931779196bc6d46b10f6479136b9053fd13418d75788abd44c6067a95382a048aa0687a3c81a2682bc53640c81a1e730834e8eb7fa7c4d9aeaf20a8187b256a9a952387915099cae1e894f90540d0f57a3e4a20a378ee9913a44cd71ae7abbd32971554d887d55de13f82a65aeaf22677a623bc9b8f9056b8acbaca3c4c7cbbc9b07b859ea82b5d329f09cbfdde4150343d3605787bbcd7579152747fa244cdde9bbe53e8f8d9132269143c3ae1e4f83bc3c9f898f943ddf1b08f8291f858a12531f23e1f25040bad0b8f88aa36f977ce546bd)))
(br 117
(br 95
(k 9 13 0x8a87f90e332344c3163a6b9030eaff54a2c5ca2a4752b8991d81a6c4ae06485197fa0c819032947da663a44daea313e106a527dfe8184a63b0313a5cc2d4640c7fa072b21659c42d0dfe478a762a0c898a1a0ca198dfe51c41a434328e169f0b985b5d33250a53994e4591f4953e24a495324954b1d8188328ca51214950620c7b959253163a990632a5ea9f89841a7c2653f2585b047a8c6948a73a93d59525959450f9519524e98c758e8a12a494a8dae31ca94643d92b4651e751f22be7340d8e6ba1d4a22c899ec90a8a3ea4a2e5ea8309d31cba23cc7276471d27e274b93189d2e5f24fd4381cac47a525cb5d323d489a4e99bdc4e9ee7ad7c8fa467aa16871532e454d15821eab947854b1cb93d9d48aa8a275ee287234cc4e973277a8b920c2e4d6a385a653f112569f94a4ac755492b5384cc741e29999b5c81a9c8e89d3a9aea9458929ae8ea32a12a440e3aa53984c95146a9c4451aa92928c91a5854588a9506455194a43ed1c224c652929275331d252528475254a5192bcfc318f13dcb532d7518f124ab91325c84ccfd2d1724cd16228d222a927e3d93323b3f418f12f5470b2864453554e662e4f19fc653f07)
(k 8 13 0x466369941c23442ce6998da9c7a8266939e5ea8f8884ca9c8b898bd5329b8d8852928f20e0e222f5127888f5878f58b9194552d83a3c455f28c91983a7447919838a9262997ac6d46b109f8589b3e4fb131539314fa4b0b4ca0ebd09942e4a88892c2c85c44217254c9061d4f7074f8fb25a9493288a544651b7da0f3509f83c9546b92060fb4ca6c938d847bd47a9063d51f2b13647c7c0fe994d9064ac8347bee223ec9f24a4e4272a0bd6569312b8b83cbd4ea9f88a3c4a5113a9114a881a3c85a6e4a995c8fb222832324ae2a3ec938d87dce4819eb2b88a3d62c7))
(br 81
(br 107
(k 7 10 0x2bd0f13220a99579154856f2921e4ed293a62a83a7456e0a1ee1eb91324f9273e4a5c1d7e14b252528cc1d5e0e2f9266a5a5b074156ef10ef9988ba4c990a58ca0e4e62ab12fd3a4bd395cbec4493f48d074c9054644ca32ef529051354660a9f5c888bd477bec92a52265299fc1c529325c9122667f055b91113215e2efb0b998863266330717227e7308f428fa9f8cc15631b)
(br 125
(k 7 11 0xc715c638cc8d2068aa3693206638892556e630ef4998f170778e3558a89d46c44b1d4a13d57c6c29f2d2bb1d2a991de5c91722eb9132ef578f509a38a94224439c54a2247d4cc558f3902890e5ea747c9d29cd1460a7281ae55e0998ace421c998c93b2662ae915e9fa471163a0c1dc9b44e5e226778f9de23e77c6d72224b91de19d1b8fadd8e91)
(br 133
(k 8 13 0x87a9c4fc1c43c2da44ee4fc7c2629b1ace6465395ebbc8793f4191f24b314884fc94f54c9315e841b05194c60ab92262242b71b3ba94c18f84fcb60ef109d2e4f14f84492a9f8392324a89c55362b63a6870f538e90d739232485d22468a96e729d2428c86b4f889136998e943554bd0d6999cc6c247433065a8ea323d672b9778e91122f63221cbd74a7483bc41ac7da7a2640d3fa1a0eb941abc7491924ae94e97241de226278c1c274b98189d2e64f251254553ae9aa8e924a99132b904ca9582f18e905264e91d25e849cd63ec55329d222b93c53ebf24a2655e4957e4e42e67331043ce6b61733949662890779c8adce4e22652a92a944dc8e3e23e8ca631b11250d314cc94263154cce5dec7)
(k 9 15 0x2752108b5bbc41c49d45c9c5c9e29120a49d7e1ec3e6e26b2fd3a1117ca0a6b5c898a670778a7c4e8bf949f2132b7305e31d07b26e5a1d27b6089b1ec4d8f72d3057247cc1788e91f417ae92e4ad94274ca5de7b286928814a5d29b57c3c4661e2bcad8c77cc3c828b97ca3c3c5193a61ea7a189f0a7488b94fbe44494e3b8b96393f051f27aa76304f94fd4e224a5272f94d87ca6d8f0f8f83bc7d1d141515357c94e3e4ef0f1471454d4fb5f28a98a64bd7ca0a3d5053e4ee9f8988b9329cc3c4f96326e721132d4e4a2ca61e2449512a632663a2444dc3d8e13f4126a4fc655ef97793f3bc1cd123e8893d8970f14e4a5de911133b8f535a7c3bcd629cb714e47c649ca6a51652ef878b78e87d12a449ad3eaf83c6c242ef0af3dc4ed64d889ba48ac1e7609b2de4a4a52f3a5df15125153159dc1eaa11b839154851346ddeb74889b13f5ba9c12e9649d439d93148d36bf0f9284a8cc57e1e294a36f94c56f1306b9d95e2633b14f1b5bc1c31d4a2bcc74991b318930da254f64552544ade5226ca1a625094e35c6d32ef8e8ef226495214a5de099579ed4f4b2862847cd0cc1252e9899154752983ceca19de246a792896adcaf74a6e1f03))))
(br 125
(k 9 15 0x11e77c6c608f711ec1528b949c1e5322e583038e9ae1fd110fee912b74bdd363a51141c749264cc7488a0ed710560897a0e9d4caa516bf1157481eaa2c8c778ef91c55329b0999f91b778f9305158b8c109ba78c526e8a5cc442f8c59b93f305723e51577c6cea93222296323a4c19084ed4ae91de8f0a93a926c18aa0e721825111e751823a4c19d88f206c13aa0c46e2a315821de8f11681b04ea15548636e911247b062e930fe368aa1de571ad0b5284a9e5193a8a2a432326e8dc553629490a5446eaa8c9d526998e92104c9ee431141c9082ba66671b6babc2332318d32588a517257a65362bc3d9230759cabc9cae5321fc7b23c4b50395afd4a9b08a8f64ba65525788a92e8f58a0e2248c0be28c8c970f649d3f4b8a3154ca0ca1a66af74b1c7b8d78d8af23c2550590a2aff2220ea999cb1c7f8ff20e7c8a92c62a8f389de4a98e66266ff1222663a4cd216bc6e261943dd1548a3a8f81877a5d130917cc0c7b85b2bcf781a3c25cc67b848cc606b911f319473de06c74d9152368ace48ab5c988549231b8a98226cb1b898c4ba624851115f1d60822666ff23c225531b8a9d4254755c84bc7521267157f92f3fc3fd0a8ace49caaa7504d9e4eb1d0be4ba4636992362e44cd7331456566bc15264dd2111e485fe3fc23d17153f94f2e43be724e642ff4b8652728f1398abbd5f330fe5791e0ff2b5c8f945495a5caf15b3e6728b7fc9c112671fd4a578af4783f95f1d0ce578ff115cc0c97a324ae2a20b1918240e63115cbdc40e3a3dd4318b398c8f98891d05154933470fe57cec4ad524cc45398ab1d06b7)
(br 129
(k 9 14 0x24a74c2c14f4344cef5ba445397e3043058aaf02fd5d5f8dade2646c8da644c4ea50d3f9491b4cadddf1d0589fcff4189897c398bf3f3fd4e4c45496315478a2a9315122338a9264e73f7783e4a588a3c9789d1e622444ea9909d1d54ae90a54187131452a3ceac10c12e4ea214754cadd7e09958cc45896e1d2ef20a8f54c558f2b20e304e91df07418c511b4cbbd078e9253a42a67707082a2a62a64b211b073054e3044e91547a65532b07523582305072bc62a85331d5f8ef2431320e20e77a6f151693fe4b0baaa0c8d94e42d254192145441cc4529332577894c9441c560e196269113131626252a4cfd1523694933317788d91e7183c74194fe0e73f538539944194a3a5524854e737783dd33549cd7e1de539d33f14ec13e5fe14e3e5157bd1493ccc7f15230a4e9147cad6e8b0ef8e85ca9c931fe56578a92e4918a98abbd8e152ef11d89abe3623a87a5649a464757e57a3c959229892347462a0d7e57a664a4acf94c48a94aa923a89abc42d3248c52533153e49689963a9656bf8891525e4548aaa490a9656bf085c54bd87abdd224a95925b4a6446cf19092563a24e91111332952513112a4a524cbbcfa0f2ef0f32b478ef44ca287331e8f2b74c544750f898a3d149143e56f926e9589da451d4acb486748a4263a2495bde5e129ab9732b0789e6af1d5f890a649098e8923b2511e42ce64ed1563ba42249948a3b1b77cc56e9b)
(k 9 14 0x95a3a4fc94a2a431113e7c89f1ee221f31b0f98da43474747a94392a370f4c892a5b0f3dc4fc547ba364bd2987be5d2af12b7b81448da29458788d48be636122a2be42453e95bdc4b9f2a1c3d72474a49f290c3de2b704de22992dc4eba62a2e5113a4959e2b77b8b915e5cc444e95ee91e2b78787784f9231f15348bbc4f8bd77b5e6235ca9bbe2a730bd4f8bd778bd12177a655f238d8456569892343c4488892cc45fa968618aa1a3e98c4477c6e46991314c8ef2569ba3e77cc51539add8e3bc77abc579525c8d743c443dd7e35d5e19d8e1aebf23a6babcc78894326c8aa3aef1362451d77b1e36990f75f91b11b8ba9419e2e4cc555ee923a538f15c505418f711657c749f5fb048da221df3f3063a31cf71df1b988ef3fc4c5df1b31e2a31c8e92b908f13d519554db3f172788ef8d8ef63cc4b491b969e2c11fe3be3663c553235c6b8914acd72ea641728dc667e608c798d6446cc7489252c4c13c91b449524fc95b05734182add270b)))))))))
(br 130
(br 133
(br 131
(k 9 14 0xf32fc778a71e6a11e2995f8f14fb2c306a6948b92642665a2667e4acf360d6642227314845c92baccb43057e4fde72978aac23294c54aac8556434f1242ab798f12fcac8833ce9e5bcfe26519484f14f8a9cad470e29dd557eab99a2c0d72463e1325d20462d653e73558aaccd171b05667e5cc85062649f0b93a93e6b9cc45c4c528759a96214a752c67e27ca5286668355abc27ea2588a7474ad9485499409fa9afd12811621073f4caacaaa629ac644d6a64d533778ad9fca62a2bc9fadc2c4de53cb1d0d6e6509f47686106afa3a7f0d0b0a9e3a32ec71b0c1bca52548af4c962ab0994fa3a4754e13234a7d12161a3a7cf358ae6424c53508bcce622e44f9e656d665a22caf909fc3ccad3fca42bd4a1ad6e27efa0a8a7d47bccb465cc529b1a25e2a31534a62a51e5a4a5319982a2b54851a48824499acc852d3faac2b29190a9cb1a8e3e4541e25cadcab29e620beab9ac845389155cce9e1ae56cd456907330993c68f2b5787120cb908b129798ea8d172912faac1324351321464e24a47f41851a247f5c84a5528d1561d552912fadc568a555506af03049995d651d9082665656d64a99482456e5d14ac11228509139a64ad98a9e7ed3)
(br 96
(br 85
(k 8 13 0xa33cc2393f132124fde6fb11a2564734895d5c99a7e87a57432ea0c4fc4890733a193f79afca993e266560728d11595a668e0d2a108394a366a2645ca7d02cb2262bdf61fc50531408ad9aa7d9613e9f93f3fa1ef30d75709f3f89f5789acae1f4341899a074314f81bcc8fc6d7e750be21e3e3ec9fa0c8fb2cfe0a5176868357840e868d9d481903a191f8da445194f81bcd7e93045a7c4fabe267d93f090d5d169f121a1895d8495cd6aeaf14f33c3d064cd0324220e074323a4fc6cf35fb1413f5724a1cd13a19fe662644fa13251199f93f57698a194395cfc24686bf8189f07348c7e3620c928a5a1a1e1ea7)
(k 9 16 0x2fc1f6529030ff3f43cef4c87f1cd3eb70a5818a97bafde68313e0fe8311241a644dd06a90d79ba269f112949e2ef1dea75b890b5cfb578b726f1b5fa2c4f93f2248305b3a8e63fae441aa49fa3ea708978889234b88f746e82755ca7d6e252990fe1fde6f123a7993e465231b0915383ee821ae523ce62917b8feb95f91944d2b0899d5124ac99a7f1d2b54e3c43d67eb9418b93d52544c4fe5278933485732b35d0c4092b2b6528d8abc4c4d6af2b78b1490bec4495740d1526a9ba4b09408a1c24428ea92c8490d5d72d757a4c2a57289a3e07f5ca65ae15744de28335d3e0cab7256f10995b86b35eaeb91ae22491122938fc6d4ed3056d0c4f839a356e89778fb3bc4fd6f370b798877ade867da25062bc5c9e29f3ec4fc7ca39e627d5eef35892c749fbcc494d6244e21e68124572930b727cca13f335c91d78a3624e4a27cef40c7dcfde6895f8991264ca449fa9e9ba3e225e25cc744c90f0f1e2ad53a8c528699bc485a71f0dabf08fa12f12e55a7f4981ce56f746c2369924e3ed343d4e54c4495a87c5c5687f87bbd464cc1473193a1e2aea306555d4669d4e12810ea23f2724a48509a194754e63333f8810d632a2546b912d8987f2865628d0f8f844a8c87bce62f11a651c6d3ecb))
(br 121
(br 82
(k 8 15 0xb72a2b4afc44ea247e5a990bf7895250d3f21a31e4f4717e21a750e6895b98f3b4cc84869131ee81946bf788869e2639d45d14663863cfd7e7b0eaab2a234cde49dac868bf7898f3b2061eebf86841adcbf7898e0e63f8e4c517e879d557474c82fd698687563a6553310c74c8bf7884dcc792a1a34e3e7f18e0e57e5490d47cd293a885598e78afcad2a4c217ef16285fccd1b041c856e147033dd7f0d44d6427e7f5593f638a323a184759ba62c777935898cb1267ba66bf46c2fcc2ab28e2fea258b1e4b09)
(br 152
(k 9 15 0x4f89fc0d36b7125408ea314ba176b2ab0939996e2444fcfe99a4d5a22c8d2a2a115a4687f2e8ea915587ba4d63290f71fd9640cf75f88b6389f87395bdc4192677c0c9f9fcc75b893a069fadc24ce61f73f3f9142fe06878fb4acfe5d2a22de8253d3f29e9fa4eca31d2143e8e244c510d4853f3b8cb939f67fac8e5569913e4d887a7ca3a6cf22ac559ccc79f8a78912167e93698991965fa4c9f26deeb9024d32ef32d8e21ecb13ec7568a12657a27ea331c3f952f75f90f4fc9fafc878a921e99a39d42fe6663b155631c639a631e7e935c9ec588936594640cf72a477a7e4dd4f81a8d7e4245192611651d3cf7408a32c4a920677a64e72905a4a928d073f8184cda5ef0d093568459d45fa4c2f97e3b9fd32f15b849a8449ac451ab456aa42fcf63788b1fd6e2fd269963893206a905f20d2222677549743f86397c7f43e521fe12ad21e94a132525613349d3fb28e49385f9fca5265889329e9fd945556d9494321f4f0ee5f93626cbf2fcfeca4fd0349d0fa0adc2fed3473aa65566d0f16984cd0f40ac44d93eb965946127031524cd72f727e81a8d7e485330ef498baa90fe698f145a7c19c48cfe06245ee1ce1e9b1ae26e061e26b20cfe2d2813c5161df331df211df0f39a64869379f95b778ef81a8d6e89)
(k 8 14 0x9f92a56f743c4991b3c53ed30ee4f9dea303fa6c3fcac1fe42fb558ef3ed8e0b586bdc5593231552c70912355650952434f74c9fc86a8d7e15a4cd650915a558c7136b721aab3c93746c8dc35522567f0ef47d6e3dd7e9310d47d6e752c533411e22661a16d95a65572116e18e7ba657e2fc62a86b7778bf2ddea05f55895a0d6e2149928d7f0316e2657ef786ca4da252172459469b8686b26e3e434b90be17ed32921a5cc86564844d8c5459472977adc2530d7b89b3f841c34fb51afd133f)))
(br 101
(k 8 14 0x9f13e27d4727212d3256f7051cb68294c3c5061e4fc6c5196e27c4fa8d7224d6af11de4f88e95b6727d2b3bcfe2fdee1b41d53244bc41069f28d12b98785f93e55a0c9313ea30a39388926642d30fef70933db1ec234c1567f4195a2e4c74fccc5f95a2253f2715af725213eb113e895c98f0f92cc47b8ad1a69f8485f93f273de6e24ed33de1a34c3ac3d562b4bf43c49da651a7e3626221e127513eb10678e9093a8a94fa4d8ea507f28d5a3bce60b7879ef2b146ef948a32530f55889a329f3bd8e24c4caac95bdc95b4c77a8c4987328d32c7b0a3715)
(k 9 16 0x77a8c5f87328ddf0312b41bdc265570f2562ae329089121aa90a755936998e8991ee57a6ca30a9244ba4292b4ca4e533f0ef51a0613e8329dee3c4308eab9878a92e52d18b210ab435520fe51cc43c4612ed657224e131d11a4889110ab9316b3191364883a9729bb1842ac32b1064da4527299f9ec3c5213dc3993178c3c2fd0f98c0d360e66bbbc2fe52f70ef2668394a42af4990f1de81812ddef187cc48ea520bab9434b1ca5533f51a2413f41a8cf740e1a40d0f10323aa0bbd12a3788750af81c650914e6292143d031dcfb3aa6556a523a2bca38c83f96a51abe521571915f293687b226ab0d73fc0cf728c5c86d55c3e6202e9fd0f5595e991ef190f12055e55c254aad16e12b86972b76992743c5fc2546266819eebf172d313649b1c8792743c5fc0cce43cda3daac24e0627da60db2740d33206265a70f558ab26d8ead24e4a4732525c9fcc72ae662ae1e2ceb9435a635c849724dc6d4c912bf2870f044d2d36ef8190f13ebf18e87a069b7badc4cc8384a0629e1e17f5143c87a648795b09368bf2dc4f9275fa4d12a3988ad314256d38693715f0d51a247b8e649c5f9af033de1a1fcbf2bd5644cbf26c5f8ce936385f95e81435121cc45aac45b1d8a9918e0af62aacc7818c77bc64106a315ead9b8ad558ad24c26d3e56d4456ac58f0952c94126a71ae9f6989f24abf518d71566987751c7c8690d47c4fb5e820c74dc96122fc499a651a7e335b52919119539213d427cadacc6537431462b6828e818b594dab6333704c9cd5627c24f554ca44ad4984895a9327c36a9da614e6d225471f9f8ada9cbf35e2b1b)))))
(br 123
(br 121
(k 9 14 0x26262b1c4c58e2956e8f03fa95e243d1b5b92f43da69b06b1ee668dafc31d4a4bc949e29b9fc2fecf3316e2dde226d730f11a9a96ec798b2c2a4c520cc39b892a530f46c8790fa78a29bc249fe6ec308f2e65e87b4d364ed1b5f87cca426d437ca4a1d4612c66226ca93e49794c3d970d07309bd15f29b5f8acb143d906a905ca1c1c67e7f4d92517c834f87cad4b947b4c23efe136719f8a2a3c41ae69eb728a093296d22e4b17cd165ecb2d25041327f4d9525bca67e20c4c952cb13654932b9988b72e448a7ca516e2dcfe997cafe1b2b1f2514d64ad7e06d296564f96c389721415651eb7ad9ada646d8627d251f25855954545529345154a7127ea2ae47c8739f8f1122b9112226925ca5c8da1a789725bad87912f4913fa497c5267e7112eb9a2adc253639fa8a51636c31494ae622b45f494a4a1a789c67e13e8f4345ebc6b60934ae634512e37cfd72d34d85ca5c58da654a4c989f26316a93a6615a25d7331304a5a2cad971f)
(br 101
(k 9 17 0xa4c6c4dd27150a52649246c8f4dcda2fc8f99c642c7314c937398b91c498cdd270d1274ce228dbd4369273f9259d9271172f7d8589533113754b04a50c72f8c7478a92957f1999a0c464a918ea651447cbf4d98e861371f16a5494a8f698a108bad4b17ca2a608f930515a7a3c60bfc7c982448b578c7d260fe9916e9a8998c9cc1fd320fe5fd5c528b14cd14a79fe5fda4e74311f23c8f9fd3229de2d324aa184391f194c63e22c731ed7f332c850cd386878d866af909247a66294b72c4b9a2c643063211e5fa94a9ad5f223c4cc36d2132f9305734103c526b5132b17ca2a126a760ca41725fbe686172f94563f4914e24d7e47c52afce61269b6382c5f24ce3285478a1a6c2f90e935ccc4ea14254ca45098447a867525e7f91eb116e264975c8995485f9d54a294f958c3414abf398b72c51e2c4a963c55072b07f29c52a5c4ad2e1fd16b7998972569b0ff95add0629c296568b23e9d87f95a6c4c94a976988726c3c5327f2368b6190d10f2b2c643c7c0da78cc6564944c5732ba7878cae3e5f22e22d6397a3e6f14560a2aff2624c4f9869f68f82fcc4f92631f456567f49ab441986698c7097a4a62f52527891e5bc96663d418d1e4dc9425c9b7a8a529c9b929dc14a734792e2e45a6630d263454dc5e862944c94aa908d41a673526649447d5d06b705b972734b9416084cc345691af112e5bae6620e2a50b139a9c25a5c418e6b703096379a28fe9b7cd0c1cd4e1025c92d36264a50e6b747b4e570f)
(k 9 12 0x2fc5ba6c5796e4191146caf2dd374718e16d6e2867b1ad1b22d4e4c5291378dc6431d4b254dab42d5458d8f92955a1ac836088a92f52a6d8e294499328ac6c56632c15f853906450be2fc8f259c49797e7f96c7f90d454f938a2c9295e277575fa7e2630d2631597a6d6f2b1158d849c65822328322a60a4d5a2e44d8c11829149c6c99c457e29440d361ed5a133151ed07116391146c38c0c2e65622b2b4c498cbe069b23646c8dcae923051538895cc44c656c15ca4c8c92b868b931e22207474ae5e835bbec4d9f616ebf1354bbec2fd0a9b8d849666a747c31e4a9792f4466e9b03e686930de915391f4dc6c8d87120c8487faccdcca4fc3fcdd1b63bed5a0ff3c6863da36a726e1ec30295e25c91ead43e4a0a7ccd3b92ab50f5386b2229b8f887a9c24e328f0b724d1e6b0c12dcf1126b9538525025c92978ab53616c2e5269b47cbc2e4f15393e5b98a29494ade1a2d28ca94c147c9656d3)))
(br 98
(br 121
(k 9 15 0x19d1e2233721a92cfcff0314b1b060bc48b93a369f14a27e60a4c496a29b81899a7c1ecf93989927ca533a6c174713e49bb04e6938dafc23cf19390d0ff2b81a1e1824adf3270ef4fcf930657031279f8671cdf260c6d2656cf926e3d4cf3f26e9fa8f03044a463f0f4d84466e1fe5677c0c89a6f271829fc6c11b7ca3e567da0e77ccd16b708b3fa524ac8b47895ca49fc360626e1e06b4cd163e4fead1163fab699a95e222c7cab68f8db0c9584aeb31f999374951311f44e62264a9528576673744d8247c4fc4df27f9385f93ec114126e89cd53e5f9355063ef9292929339b846926731ae8b38cfe36133a797c26e567f14f989f28f099928368ff3f949110e72599afe06294f928eada6d1304dcfe521dc21cee47996924c44cbe43bb06831f25a24a732267f9893f94c1e1eab08f5695213338a3d4a40d0f46c4b51b4789fca52d3c4ff2b14a1fc789bc5697e7f1f4d887c34f115b6b8a53063f1b4f8294f947cac0e33f8da4ed727e27e7f96925999472535b87c1c9fa4a16a1de675911e43cee3fca6b612638a626d0fea5a4c7d56d31164ac5fc955646d263d8b12568997eab1135592b44d5a79126558f6a91135592b3bcf69998851e5a49d0f1ce629913744e5a23e62a92068785fbed138dd254a49d1b2fcef236fb07f5584fbc516116a8c9d1b49c4df2c7)
(br 105
(k 9 15 0x5494e8f3fc4b86d3c5154988aa4c97259133bcf621a714588f10f4b5151b5032921e96c34f14dab42ac9338a6256c71528ff07f52aad3210f3110f438e2a547c942b71f44c909215894ad74b83feb64dc7d13122d74f89710f958a58f9cd4e26c3b94e931ec29d22a51261f4814fc54a4a324ad134f95b86a5d5a2b6d711227c7152a2b1f1121c54a8a8b529ca09c5f32b47c6c14aadc6dae2566bad424d5995a3e40d1b4ce32a509f8f8418e2a595aa51e604a4a326113f6b84fa04ab0d28f9589789da446c8f4f847cad1f49aa55a23ca7524a4c7c899ec45889aacff3f94747ce6a51ae48490c6e3e1069f23e739589f89a5d331107b1ae9e47ce644c47cac95c6d524ad1f1c4a5568ff3c487a3e2230f95a3c14e3e56dae89c6d3e12b4ee064ae1e8f0f952bc44c8914f88f9cd271b5391746d0f087d3e4a1c43f91e87a9443cf239a654f2b087d6ca78d892ccc94c3d1f1f14e4fc4d56c1133458ad4787114a266364591b4ccef44cf6a91163fcd6257210fe6bcb4e2b11295891b4cab52e1ac358f6891474cce256a5ca5a3630e568f5784cd2c78a2c478a578cac26522469294ad3547c6d4e08fa990f95cd4484d621f358988f95d1c908774c9295651a07fac9c456a9e573f054933318a9314d5e22665a14e9990d2c898389327f2bc8f95887264a3a9e8f8789704bd6cbe53de47156ccd5707)
(br 97
(k 9 14 0xb793bec0e6b1a95320a599a2e0e08f529c4264e6a708f52d8e3622cfb40c44c6c819f641d5b8dd8d6e9111e40cfb7f82ae7f0392892ccc97a669fc0d6e8391329c29e0f21115498ff0cebf23eb620e7353a4492cce371d0b25391b4cca4c5521508691654a26c3fafca715e99a0d5212e53c6c35a3e234972454f3f08b5f94e4b95e22caf25ce33383899a948ac4499c1c15e89998a548c6d1e07353a5c88c5422e0e12e45966233309722c6788c9c529159787f0fe6788c0c22c675f9332451e25c489cd4f1b4c8444999fca42be6e26653151fe86c9c338738a8fe53c0c92a224fc8b2be521adff330918a891ad858a3e661ce3e132489cd4f1b5bcac264b716257a3c5b8734ca9c5b91141d1e4b958b723d3626414f2b47d331111a25d3247c1d5620e8fa5c9b16e25c734ca9c83a3e370f12b889e21b44ca94f99391308f16f293c60f3345895bc4aba527f91f150937f94b4ad1f335793152486ca44dea24dd334a67e2647998c94989339f92b8ac460621c47cac4788f3faac8fa6e1e07c96c6d57a4c41cee53a4457a3c5793347a2e36ad)
(br 129
(k 9 14 0xa50ce578fe8698eb70889fd3318321529331ae54a657e22256582568f6a55389ba76d73bc959119b91378ccc56889528bf23c52c35327f26e1df3b276d7b788dac97ea75ba2c5291522b114951e1fc3f98ea55683d9fc494fed72fc39a9d3225ec72bc789372fd0f39a9d6e9b0929fd5a27f254447f91ec15391b1229912239845b5c34a454206939a454ec15f841aa4446564462a7ca3c2a499c65299f92f2527f4ccb58a8fb1495ac6df2ad2524aca1a2292d2e6614e41aa48990b055e26d2b494456571146d8e21a8ca967b46c8c85f9076394cac368ce4dcbe9b0f629cd744e9627e90c34b4ca4c79592f2fd373115e1f7610bf4b4cb040578cf2995a265e8d9f62662315039c645ac76862532b25689c763644c8acac5a98f1d97be56e931155a855e271d1f28acad320ce878ff3d87323b5152a664a29296d1c4782da3e5687cc429d473dcfc4c44cd3e57158884d964793e48c8f24a5191064d8f72b9f8717ca341cc45966327ca948a82e9fc9ba561d54e73528a1aaf1d7ca656e11e929e447a9e7b21ea797c3ec88a6cfe5a83ba4ca71293fa6cda253372fcfc4789fa9f2b88c543f84666f3f24b4f45a942d686f95692b28e52e526d0a7cac2dcdd1e5f8ad1325696d4f570a7458a94991a3fcbf4cc847da9e132a71ddfe164ab88d39a0d7e4dc5696d1e22c8f22210d4a50a0d5f330a7418b2a532b47c3d82ab)
(k 9 14 0x43cd711e53cac368af90a1f070ce638266b25f29c9d9ae714bc7c27cd6538af23c9f29cc625e423044951f5b292b1c7c4ba9e1e41cf914e38a5d6b4308d5f897265ae2fd0735c8acacd641d2b071838772fd8343a384ad1ab711ac12a6469555261e998f899539cc27d7e27c8f29e861ce6e27c8f15a38a5c4f9ce3e21f292875109f4b95e27ce7550732bd3f598383053e4792ca4bfcaf0d622c8d5f94e7395ccc47e7e47d8224f3f3e43894ec111e679587124e992c2c11f30d4963a16b1f12eff56a4c2658e2b5e212f63ab4869e263ade1e26456abc459153e47cd6e3a27cbf2be5618e1eb713751d517cab61023ea7d5a454f94cb1e360c157d2c83c544ac98a7e0e2b44b8fec178ccc35d2e92888a832b5b89347c7f1f29f5688b1fc3fa7d832713109b7c92e794b55a1e499132a592898a6a96a5c6726a7f8388310241a7d830f18eae8d7ab8af31c6b8c75fa2cba10f4ca5ca8be61a41c2b6521c5529715af95a840be44ba6440b0430a227b4fc6d57130a95267e57a0e126b708fa646bc1cc155cfc3990630526af9089ba0e24d8241d5aaf111419262bc2bd12937fadc2bd821828acacad8889bcacad83aae6610649ab41fe9357b043fd063fd0d49adc56982ab93899a645689941c558e44c2a4995f8549d4ad57ccc8a8c72fe8e1cd138fa6c4b98e16b431cd133588999c5aa5c959ce3e17f592922fe8e751331d12ead99aac25d823fc38a5d5a17c4bc7cff5b88b2457e11260c741c4811a6a2ad57a4e36fb)))))
(br 138
(br 101
(k 9 15 0x31cdea318e51a7c8fa6c27da61569f5192b25b3363a0c2b49f7f837cbcff2269f266ef63a2c6992734cd615aa38f92b08b639dead0d388a7e668707316c95ad6361cc8363a1e20d460755ba644191995a1e711272a6571199a3c5b84393ea39b85f947294b777ccd1f1624c96f0f398c349c4fa8d0f16195b4c1d49f77a5f334784fb4dfe2269b18c8b1525bc741cd365b93547d2e554d347cac1531f519412dcd399a7e36891868989595b192a416e6583a2e662b5461424ae3e891537f93e8b13e8c812d527330e568f8d88f3fc3fc8f54b061e2248720e95a3e879cc43aac5bca98fa1e8f69a9c1d4ad1ec9f4be6611d4ee124493b15b534cb4c27ca2945a4c3e23338f90f2929aa8c56b4c2dc99304e61a75327d5733838ad2c49f26eb729227da6ff093d1ea624f611ff574faac8e8b7568a92b5614f94747532c7898a90c639a642ae6693a0c49cc74cc74519fe55845a658ead7d87cd553118f490c709733549de5864e4a4ab69d1c638492a65254d8243d1f31d5a156d349ec3351628f98e5864e4a56169adc4ccd349ea64a434d3254cc69623e87d8c2acfad3a4c46567f0c74c8ef1a71fb191b49c7d9df33152c73888db1e6e12777a2c5f96a47a3e465272a6ab1b17e8f8fe47b043e9498f888ad51ed323e49cd34799e561cc711dea118e1c636a908f8da2438952305510ff273bd4249d1b4499c69a360e2a93091f9389bc6df6758e8c711e6998f2b266fb418639751b14a19563611620eb1f54c4434dfe47b053e4cc4264e7f2267da8c518fe77ca4698fe8faacff0ce47d2e13ea325cfa4bc899f6ff45c6d5a93)
(br 141
(k 9 14 0x22c4d87ddb51e26ca4a3e561468f6bad48f9f626e6e2dc5b93361a3e5615e28e3e9b1468f6b9cc8f9ae699072c71f34cbe9b8b73e4992b6269f054ccc4cafc52666b77d84c9cca396e7dc0c47cfb5bc4d363ed134dd330b7949332de932b13647c4dcdd6e916189f2932b16ad7698b713e8e8716bd2423eb62bc8f9b91d0c65296ed7a4bec2fe3a2fdae1aca4b5d3f131865b9ae293094fc7d46890c74895a4f89f4789f0a33e9429ba457e27c514faaaabc1229b4c9825856e1327d2928cd54e2bf2c25a919a28b61a63ba4a6e34ce28f958915851112271256b189f9b891389cc2b48f698a39b8ad38b063e2449f1c438afc146913ea3eb723a2fe56990be50a3ead142c18985b96a7515226d331d17e5ba44898e223caf9bab48c88eabc4dafe9223c9b9b8bf389cc109aacccea0e31948828aaaaa28c91ce2af56b05f6930ba4ca0e34d3e0a347c1d5a28dae16b351529996b49182568734cd165611ead27cabb5c4d5af130932fd1757e9245d2f1a68fa2cac4495a6ba571f2d8aa91f5b048afe32519a70744c9aa928cb5c2aca34895a28daf1f03991f457c839aa7458c8ab11ed323e47a4e932b3891126c479132fd162fce6ab11981a269315e244e6c315a30c39a4cb7488b76ba8e6ea7)
(br 131
(k 8 12 0x2c4a5252b71ae9485095a6bd25293f85f9825bde51281132568af3894e4c4b7131a5d44a5a1f353faac4b82c53f3fa0d5e1528ca0cbf1fe1feb141adc4b95e0b241aa4a4cd4feab998a5156a92645795a6bac49ba2546fb0ab878888737788f9cd6f3f14f0f9581468954cfdf61527b11f2b2ac959cc22d6e5252916f11478b74c87796e8b56ac4458f64c54977895ab7295ba6a8999b0c2b66623c6ba243fc8f56a669623c5493251a24f615a7f91e7f29d1311e23c58d55061fe7156ccd1629c53a640d6af4c92e810ad20c6b4c88954839aa54f291125385ad845694a5496b53a485baa6522dca788a3e560e2ad12b38a3c4c88b25d5ab110e2951e1fc734ca9d56d3)
(k 9 15 0x1feaaef10f538a71fddf2b2562a61948f51a9e3228c4ae52a777c0c498ff618a5112b707f24d7e1fc936b8d735a054614256a4c2fe325ba9d5713049a64b763844adc569ae932c44d95a8ea1e6ba0449b1d461fc7b22c5b87f63a6c5f94e4998e31d361fca70c790a624fc51edaaa91e8994a4d6f2b09b22d3251847a2c9b1464da247f91ea713627f2995aaa935b895a4d8eef8189889baac0c207298ea1f1305492244962b79487796f294651e2c4a92b43f92949a658f2b61844c49cad6e89126ad0f94a6568f8971aea326e261aeb1264c12b5de812262b5de24daeff09b8f94b7784ccc5291f2949fca72622a4ad94929a296a9395a3da72f023d5652696d38f929524948ad294b116279a4db42fcab31e92a91266ba624c48f126d7a4adc2dd274c93507d4cade5228453cc5521e4348f3350f656aa44994a4cade92c316a51d561329b20ca723ea623e52204ab156990d794adc8f8a787a3e92d39589b20c63ab45a98e152c7152ab99a3c569aea31ae4ad3341adc5b89b11ea92de5616e9ac242bd1ea9569ae9317e5b8c72dd0628e41cc463ac74995871256830c331d524c53584cdd5a4dd3f1639ba7f496b9fdf711))))
(br 88
(br 153
(br 121
(k 8 14 0x7115a92ca42f8fb3f91e49e3e930fe4c4be3ed2e17d0f83d1c23e771fc1c4771fe873f3692b13fa19531f3ed2e25c7f292b6aa60f111063b8be47846cef1f4b855a5ca98393746c22e6e8f52b0c3e5568d9279592127f1b08f54c45f625292c25dec70893e4a5478e613e8123d1628a3be6e94cc50708187be4fe49cef21e6d08f54892bbe12a53e58ecb17217c7f27e56103291464bae5de12e40ca4b90be4c4feab8383bc6ca4a8aa0aac1265f1ad2eb98fb4c524cb8f849d46fb32c4f90247a2c7dc266e2432b242fb63869a4c499e495a3e839cc359f6a323e1ae42975c92b2430724284bbe524ac3b94535c7c2fbee36b7)
(k 9 15 0x5bbec47a362369983aac23671899de0ee38aac909ae0ed308f8db2c81851bbd07699075592f41c2de13117d8ef0be778ff0765845a132534c52b2c32e124865efb1f634d962bd5707aaa0c4782955e69a0c2f8a717e7e20cd34ba6430d4a8f888972bc42a9c30d4a30df28f8d8388ff4caac7788b222af25ce24a5114c93547b0c48511389114cb4e0e11657a7e8310715f1141bec3988f4587f98f213591b23294c949fc4496c306b8d87f25d72d35b843c7c4598eef0a528af98da3c446627c8ef839fd972b025a9e3629c20e2229c7ca3d6e2a68f2a67383cac4b8851c495a86735387ccaca4c1d4347c6d8611b53a148da644ad06b728da646c41d0c89906a312e7ca3c0f3114793214e95cd4d326af929ea49a71138c1d562dca7146559dc3bcf963863bbd6e832525c92b17c69c1cf9559fc889121df494248496d4a3bc558965b256779c477a6af57ca3d970f1726388f41e3624a41e22a3090c1dfe995588fa571122656e3f1b69887a134346c87a361fcd384c94495025c92508169c44bf310692044664a464a98899546698a94642fac75b8d9192a58ea507928c7fa18b734e36f915245945484ff0765a7c22d6e25c7fa2c931168db1df613f13222fb1f6ef5180ff439f9b4a1a36972529aa36f92370755847917070b623d16ef18e45adc2d8b723d8e51852c951141d174f08b528a37ca0e476191f29e4fcc47fa36a52568fa5e8da5c5196353d2e2ad2945c1da643c2acc7849fc3f840a7c936997c2a7094089322e362128722d8ea50fe22da70709f6391b4588fa1e713bd461570f3fbe596ad))
(br 143
(k 9 17 0x65b1c12eb7618c326c5b8e2732e42c74938972ab0b94d9f6077549b556a379cfc618aab2c32eaaad24ad74fd463ec10ea356b2d8f0903e49756c4d562b4889412d956d73ed4628d2b618c31f6a30a3147313693f4b8817caade615a4f9e62e4c795cc4212ad51a95972715642525519250ab1ce2214553a927383cad8613f5ba6c50e8e28707073a19373f88aade61e7291864252d8987f28a794b47799de73129284a9498a5a4b686f90ab29ce651c1d970f07365873619375144fd043b9b54632c6599c49b1c27e322b49f848771c692a31262b4d7518428f24c8f31d55341147198682dd02a34f838aa5095aa5c4d9261e69b32d6a282496129b87947575355048793e4a535b1d2492a930951a26b60993987324ef34baac19c975598e9318e43ce6c311a4093b38871529121aca71c4894c824ceef32b4d736a8e7e32cab073659864d5570f1267995643c9599d96b513227d9661926c709fa88f32b6525465a9a8849c4f31353196e9f13638ab692a37c850d2e12e711fe9939aac23e1e484a4c3d2ec30cbaaa5219763a488699663568b1c64a92dd3e4a5494d5aea383c6c51509889e615a2b61a0a6774fd143ccd78693ea38d8929e72d15da0946505495ac6c5b91b4969226d5da0c3c8da4b0944895b2c95bcc958a7a9a8f1b042c6e3243c4492624c892dc6e9246e135b52890cac93a429dc94a092da495b1564dd8e5212e52cec434ab38a4a6d1365c86d55a6642f30b0ced811465ad44504b5adac3453881cd336190c6e7e2d479d14928a4d15e72d153568d75ac241729b16336aade70f13265a4a2ac4492eb979c866252455b5c9499655bcd2b0a79583b8e69955c3c156d7a58ab29c44a5e57211214b89929c4a55aa315a97a2c6e0ed3)
(br 163
(k 9 15 0x15e6b22c4baac1372f2b45289f98c452551c244d92541d570f13e8695e2648f1273f1ae578e61ce861529f89c1d561f3431f33710f27eb643caf0d69f7cc4c2929fada7ed71564dc714794e16e9f35835abc8ca7c38a3daf0751c6c18f3188845adc77a5ea3938930736b96eb531c86883a3d3f6ba8e36fb1f6292719588690d1cd32b716e43686ad09b9fd5620d8e3ec8b26c835b8732ad4f119891b12b3ec9b12b3ed06852436113645a6662b744820c9b38886a0d0ab729e86ab41ae6b3ed462a4478b2b74584b4d8af35d2711528a307f7dadc7dcbc958c77dc6df30307f81a3611394a6f091372127f1b0d67da372712984bbd460399733f95c844fe1a7786b9fe5703083408a35c91f270f95aa7f1b07725c674dc3d6e46c8321e22e4f131274793f41cac8da4e23693a3c419fe5afb27e5192b4992145bbd8e49c87893cae7e6d127478fb24f2b9fa1e9727e50e1f0755bcc538f314f1b16e1367f79c865621293947111127cc6c46d2e236997c9142263697a4a718988b26d25136f3779294952f4b479c0c0ef51ae4d61b5572724a979465b8b92ade72106b0d639c652b9fab71b6b8ab4ac1c4993bc3c0fef35584cd1657210fa53844abc4b956ff358af26a94a5a38a429728daf1b83b4c1fe0e0d395cc469c1e42086956639fcef3688f2525ca4cab0fa54a5ac711e44cf363a2cbf31111548a3126c78ca964e19cd328c1b6322a54928b19ada947f8a34fc1c378b531ca34786734c89b1c8c9a6a34fbe6364a4f5494b4925a4a94a491b908ab0ee77a8c69a9e530709f286f52870d9689da8d0d1a6ef44e52f918e9489da0cf344c79906c71ccf23cc398ff439691315623dde63bccce1cc4d8e7291464dae43b8daab69cc61ecb)
(k 9 15 0x44d0949c3fca723e5626ca36bc6c28da64ad25658f3236a334d635bc3c798f343e5650c799ac2b4b6d78983ce2709051b5e27271e70f1429594e1af134ad6a21f134ad131bada5c7f9465690f8896e43c49a2292b5d2b69855a1aad0fe19d262b54e5bcac444b74d9464ad26d7186499465ba260614f2b13669946d78d8971aea31a69b04dc94daab069a8dae4d92b4bc444acd73f8145332b2363bd2ef535adc958d34d9de1fc90cadae9379cfc36a220fe77d5c77d2e2644ccb1de65bce4e2a30d4ac5bb5cf310d4d94e26de620ca7958b7256936bcfc7988329e572f3bc136d70ff2b5ba260644c9b2ac89a56c312b8892b5bb4c898b777bcc4acce848a714e5ba25a6cb87cc489895ade062570321e205ae4c92b5bb4e5e1024aca79a87f29d6e0ded3226b797c3d9621f752142accb3fab43be1289a4c4de4e898cb87adde609b87c4c3591e2dd4e4fd272b8dbe49fa2616ef315e69cae423cc2a54e61cac44e6a265a6ab14f898a79585bd8e76cb8784baac8793f6ba8c5591643d4628d1e4311a658976989fb5d466b0ff90a1e56a9e3707))))
(br 83
(br 153
(br 101
(k 7 12 0xc111639c6c8f91f8d8559e2c10acc7cbf39c6c4791755b4cb32b1f260a2e07faacdc4991af18f85fcad258dc7441de24ec938d9132ac838b789bc4fe3c47888f8db05a69f0fe9491f5589f1271f8d8259fc4c926d30fe45adde2ad11a3b88d20ea9948a1982699fc38871a1a5c445313c87f69a35561c48d0e3350feb7788a92dc428b744c6c294b749513093989f494398556d27161cac9a9a654bd51f0f)
(k 9 14 0x24e12b910922cc15bbc42b526469252b683a868fa450f5bc6ca585bcfc1ec8f92a22af2863fd6e23c18d727fd0d5ec1959093046b21e779193bd43579ed46304418c19595b254449b84fe4a8377a2624a889ccff95add170316e13e992b6a213e7f608c123ead8483192e2da124c45cad3414d58343878792333f4244c8991437f9ee7e52c944ae7e8cc4443e629f8994fca58890f14aff13f4893f4c9ce86b712255c2ccfc418ea48afca7a3e3212550d72915bb060650c41dfe305423fd1e8b07fd560e958ad8f8ad1c56a971551ae0e2fc60cd4b79585baa2918f82e56e60a4499a19ce36ab06b2ad822b68f96c738d90941d064a4ff23d031de518fef11433faacaa91f1b568ad109adcbc789568fa32c12524a5e22348984c944fe4b1b8e9310cac11de838a9898f1a19ec838f941c13ce33f4243fb0686ab2b28fa26a1c6e1e4944bc4454e1f07252568929cd6e2a47116e549ce0e1fe94d0e233f24a2962223d2183abc78839ca4a1aac90bfc3f8e650d12f1b495726b07a989aa32ab3fd2988b04284f6478894b9214642257938a3254d4c5655d2cc44e71b95b0c6082dc3d6e1112a6570f4791141c4952f41cba88a64932562d8d6b75c9134bc4c6268fc94a395a22657077882dc8f8795914a8f8fc9489a3e18643a3e1f1116a23d1f3a95523d1f488715687f0be8f098b04b28787c1d564ad07099579ac8ca0e112c314aaf95a3c112772b68f8795995c7e36d3))
(br 143
(k 8 13 0x30465c24305e22b4d784a8c39cfc1f260d0d560c1a1aac888738388f2ad832b618c3183131834365c3c65986226a1aaccb16a488a91c55a93075245219583ac3437a6a8987b0d2e1329302fcfd6e4c895875aac658291159514a29d65687b2c54d3f90a6e48490a4656514a9be45bcfe1ec33989ba42a2b0c4996f470de3ba7f0f10a4787149ab446b5d471b05cc1c4c94a49b06569f89fa5eb732c32cfec115a5665707a593b0e34b8489fc4425359a2c1e1e3050727c4dd1c5b982d71964bd833b049cbd8288846922305135983cae42126ad2447a94924d352da244d545ad8bbd4d2b38a42a52a61ce8e484f59a945566570713249848c842b527353b8ac926912b4d711e44c3ea64ec87923354853e1274595b0446676ac95912761908b0ae444d64489af297acfe36d3)
(k 9 14 0xa5abc5ba22609113055f2132c578ef0ad77b04afa594b28ca5ab43be96d784c4c929829082ca1b218382dcaba39af0989b4c304839119f8b74d58359182a9618c32dc5695e60aa62618227eb797cec4949fc449a88723d0ac111e264e643c1eb241d1154cada70f2124248b34e5e34c849a65d26ea5a4e4a10fa58d743e769596c55d25a894b84cdd6e52d0f036cae5e87b4ca5c26221269b0ad49cacab24a879ae51925157435682b4992a4da3dcae2287232869ae444b795cde7e16f2b056c667e84d0df20b79baac2de4a778a924e274b08f6995623c44b5d6f3b0bfab9de55d521749369852cb6b90b7691af215b890d1d4b88cac55d6915f21958b707b6bd2d4616e9155d0d83031ae56a1e448d743d824750f7c8f9304ad35e322224295ab51530f21e891e212cc32dc932668af914536a1ec195811eb721e8d2e88d2dd0a2155b7515a1cd3234cb742d160e256cb256b5286479ae890d792a3257469d1656c115a87a3255c49d1656f92d89311239b0cd31124295269b044c851a34a9508a32a6c321e57b4eaa474474e6c32ae87079086d4ac8f55441d7e9135deb1b)))
(br 143
(br 68
(k 9 14 0x6b4b8ff7d87d99c4adf6978dadc3ce1e13f7999c43ca4aa2f312d79a5eb6b7067ad8679fb5e369b0936089fb05e613ec12e6360f13589f9fbcc24d72fb0a9528931dd3f7985b6b85b12546953094fc6d7e3c53349c4dc3c4cd3f3593f4dbcc1e6635cbec3b982879224f86327daf1b5ba8c256b724ef33f879982a91f64dadd2e23cb71e61527148a5e3658c31ac71b21299c743ee7e282a49dc3bcfe36f351825e0f2b05f4b87147c6c4793f8da6e1ec304fae6423c490a1220e653c48124d829f51827cf33fcdc6083fb053e292aaa4a9f84ae44b9461fd3e5bbc6662dc6097aa116e79a64262635c93314cf360a7c4f9216089f48449ad6c2242c179a5c779092e4a096332b053ea39384bad43051e24cce2dc4b24cc30a92dc962a4b549d8d274bcac5b8c1908b9304a951a7e362d4a928c908f3b1adc525594792e51890a34a34fc6c5a8a0a656ef104c9cd2e3cd36141899e65b4f8549de3fa7d46b987b2c27de625e0e28c4f96f2b258f3146c12d82932b5b9470712eadbccd62945b98293152970b735860adc79a4cc33b8c3478ad8eeb716daea317a212931528496d829f8d890a644fa1f2516a4884c9be1e6b823c99acd6e564f8999fc6c46d4a46d7a27e6f5a90f484264df3f5cbcd362a41bd6aa525c1e66f5a8f32c70f56d729b28c79ab63cd6a1d4f328d8293079a1e99319315852946d2195adc9090f1fd215b91b58c9996d2160a7d96d3)
(br 96
(k 8 13 0x32c3c4b979cfc3c6262b49f6586b1e6fb9fa8c7d8f3558f32b49f1315e5e32b6582e5e6ab08d78b2d2e15a0ba771ac7179d045ca4547331867d889bcc79975562e4c33ec898b29c5e6ab4b84fc4cf30279dde6ab1565cbed463cc56d4c3fa7c388a92e45c9e256de4ff2b65c9c27a7e2de562dde64f89297238afcb7488b71cc9f07156b2d2e0ba770e2ad27c7ca321de529151c6c4fe3604b6525f7985697484a7e367711b4255a6b0ea53d5a4fa3eb615b4b1294255aab15b1b9293f1e733091205474b15a929332667779aac26690bccd647cac9f84d3b9223a8771755b1b5c85497c19e564fa3c9592b799c43c4fe369533592b38ab596d3)
(k 9 14 0x2acc328cc72228caa32711e49d96d32325487713e8d1c54623c71698a90e31963c6c99996196ad518ad08d51a7e3632d8e2b5a7091594a596252cb1963c8ab172569accb69c464e2dcd316e266b969bccb19434a64ecb788fb34d112b44768650e52cb84894ae4ad0f32b6a22acb72a4ad3ac345ba7c5698e5bad42e53e49c95ca55acb8da5c44ccb518a5c4c95b2d8e1972515678972f3999134445b956f306795b2e4e2a69597284c44a5c9455a5649d3348572f323a959274cde65683ccbeb92b6c62347d90b2da7310ad2de567d8d74942f82e4beab92adda626c51afc95936b71273f9272a2a55185f1c41c4721332194ae52eab02b6525f559361cc852564ad5b35a5d72d37982dcad8c9b417e71a38b74f959264a97995b512429b97225ce22a4b91222b4db19939ea849d44c946798d3569619092b3cdeb298dcfc99884c4d46978c74cc31d338e8a8a8d3356c25962d40eeab5b9973312b5b8b527eb955c9de6172c72d4559725b85b996675acac5196a11aa35f8a4ad5472a3414a56ef311a2048d1d572227415aa7c6398628c995f8a3214995c8ab2fc2fd57513881345f4d8ee31cab38d45295ba443a8b519638a8ea216eb5146cb94ab636f9)))
(k 9 14 0x13150d5250d5acb24a2b5de35da630596ff1961a6ad778888d35bcfcc190cac5f877a5d962a4ef6389b10d5696acb6993f15ad30d33bcbf26c5b972d79f82feda6bcfcd360c865617255b5ccb196ef93bcc2d489ad93331c63a96672968b988f335cad0ada599c8b2bdf20a1659fca5add821827509bb2cfe7795ead1dea593163bcc518afa5b5e12182cb1560c14dcff3165ab455b5c6ba622adf2f393c4c438b986a4a494f35f88315a79a6e6e7786d24b4b6b8579ec5f95e5ca6469823d0d0d579aead0ef5f9aef305f3ea1a6b90d35e6eb7958478f35f8b73ccbeab08f5b89b9ba262ddaf4b0b7778ef4585697c832e4ef6991110e3bd7ef30bead2de7f2b988569a620cb95bcac5fc644ae5f137c8ab2868cafd370b72364ad70afa5957130835b9ae10a831acd75788d10644add7e0922dd5c2155f3347cad830305f0beb58999616e5fc4c3fd6e5f91f2b0b56596ef544848afc2155acb1972505b47cac2f8a15fc4d820bf2b05f4d96e928c18c9eabf9f858d22bf32c3cc915f996f50be578b70b69b2bd7e2bc5acbc6195f5747cac2247515a7d5783793691099489e67d5fc4df31b))))))))
(br 124
(br 138
(br 101
(br 119
(k 7 11 0xa331d7ea51a63fd1b4faf431d0f9490f25d7a43c41b1d32b709b22d175288fc6c971eab096169a3d7a4ad3943ad44f87fab5324acff5e9fc6984cadc438eab50fe94ab6661cca3132b71398b84558c4dcdceab51f625cea28cfaad8da4c4789f252933f842672874a484a3d464a61e272874a4ff69899a468b6389b22c4a692a2a4c959539ca3c19d36498a34792945d5636b1)
(br 105
(k 7 11 0x46d2921eab2943f9064cca71fd3e991463a53e0fe7d08f3c9133fa9c358faa34c853d546b2568f2323288f99a1e51ba54ac110d23d4a3fc95a267fa64fe2947f91e9f44af44d9165590f7aa1a12643cbd0f1fc8dac22ac7588a3e560ff2b10e5591b49855cad1e7543dd2b503c8fe9f0732acfb2bb392f07f97a372baa87543c7fa1e8327e1ab1)
(k 9 14 0x1475e96249cacfb2a66185e932eb518992ad271f15a2b4ae13e499d4ca558b528ead63c4c2d58e29c97ac5d6ff1325295a5587f5884193e991d67b89f8dac4ad2890d2b447a1ab123687aacf2257611d631d1b259473928e294a9a4e36e92b56a23e7f1623fa8c28e3e0feb5898b591b1c91a2e31c95a3e5e23d0d31e3eeb22617e7323e56f713e4ac4cc3495ba57e3d4a3cac1d46d499473747849cbd3b51c56a8e95d4e3f1ba8a6c58e3e29e464e4ad7d856bde562449522687a8c8991b95ad41fcff49ab4434ea26c89a567f3eac652304ad0899696aa50e61f54621e9b3c8479cc8b28ce221a7d8798fce43cab4feb19d91b0f30f23e5198e2fcff47e369311e31ca33e887a8ce211f0f3cac423f394ac61c3d624887fa3e55e1e692267d90f4ce3e75569fd5735095afcea4391354d2b5e845b0d5a18e24636ab17e608bf304c74c90e46d56a50eb22ca325e5e2644b9d636ad4992b25cc122c8793e3895513e87a3d1f6090f27dd29511b3dceb9589e9e61e4fa644395649895bad863dc54cdf1b28d7e910f2459463dc9722ca3b788b28d2646cff75ab54e116479d44f91e7912b439264592b2670f479c421d461c43793e7f9d51627c8b3cab47b89b8b68b3dc4f92b4bd37478e6eb08356b1ca3a891b11ef715a4fbad0f3ca6563192363ecff43cc7918f743e562c4ad1ea4e4e95aa248e8ad3a4a29515a43cf729c53c6c538fead2ea465246c8f8952b4918d98e9315a2b5227f5589f11247cfe23d173309348c6c448fe498fb44d163ee5a24e36c70918983f8e75314656f72aa0a32b7b83f9f4f24ae5b0f4c88b12e878fb47c7d9ea8f23f2b8da24898a9c7e667f039caea60fa9189bdd7ab7)))
(br 141
(br 119
(k 8 13 0x5ad7c993a51f0c7588635b8b12dcbf31d322fc44adc52932c74d94522eb5132b7132bf49bec4c9262656e5e81f62f495148fcd5414f8b124d5a3a42746b4c96249beca097aafc7e7226f45112359634996a24ca732d263a2f49912945d0258cad27cfab12528b93293aaa8c5888f5a8935189925c52a3ca71625aa4e562c34518a23d6b4914623d6b558e849cdd5f0c25164e17a7d23d475b1321d4812d9ea2c4939bd553ed3)
(br 83
(k 7 13 0x1a634dd262824586519a73918655cd61a1d651a4475946ad1a69f8cd6c4884fb4c28d5b1947839a7d8a30cd315aa3868a31567118655b14479264fb4dd33725e7f89328c9e51e0617ea34587498b39a989aa6e614fc4c27ca0a6aa9a45562458627dd61329151c7c4d93545c244e6bf558b745c3dafd860993c96a9b23eb70f2c528b192a75549823d8ac37588915f75a3da72b)
(k 9 14 0x27eb716e6f0675b8c74c95a2c546af1a69f126818b12f5462644d9d4bd618751465b96a5ea7da6474aaac48ea4d568f0ab34d3e3a4992222b606698ab49ad55e2dc57e062be662d526ab122758f54deaac3057a4e93a283ed7c2cabe662ac3a93755a4d6a57c4fad5d6d347cac2b49b13e4dadd4631c4c8ea28d7a8f61849cfb490ad499c4952a6222a9d252e5558e4fa6c8894649e5616b5328eaa8f55c7c2adfe2ac74932d324c8e95aa3578a312726b1951dfd3e272b78f857a2c931193155e5b84e98a8b24d5ac313ed316a8ea727fa3e475354faacbe16e6f1322c474a4c51a64ce434c73a89356abc16cf5af8c59ba7ca9875244ad0ea56944b5638c74fc7d371313617c51c7d2e25cad26eb122e5ea8d1e3fc091b1d25515552b1f16a5186728d268f5589b2d44793262ab45187547ac4137398f8aaab5feab6388f0ab6298e1629b5a844c74ad5195c4d8ab6298e12aab15658a6d6a2ac93c74ad519ac55a322ad8b3305a9329b3167249c38a2ec526e3a568999c49f96a9b3aa4d5e26c4e4ce56aac99116b108fa6ca333851d7cbd48a2454d1d5588ea72ff12e33c7d32935bbec2bd86498c72d5361328b14a5ba0689a6c8994539aac2bcb74493ac308b2bce20e74511eb54da4e5628c933140f239b1586224732d5272b1479695f1274795a6afb1495458b138e858d1349aac89a8c26458e32bd518a54d4939639aa4d56711562f49951a6c136bd4491d0e22fa6526b74892313655c4c930b744849c6444c7d2a1f44ca249389a8d3ebf)))
(br 116
(k 9 16 0x10f3dc2d61a4e902af1322655a1456e24c755ab1c27e7626694adc99a52933185aa2c40abcc12888b13eaf4ca8c89a566397e2fc5fa942be8e938c84195a936285395a95abc95afc252af958ad97a4c4ad7ea54d937252d725e22c9b94c4c15b2915aa3a652628f4528e185ee51d27294dcad6f0310e8b8519513bce67f4c9270ef8e95a9915a8ec5d2629493a4c3bd22a35f8aaa5aad6389b112a311e224912b58e631223c91e22ca8a247f63a656efb13a4ed1e13aa3065464ea4ac95a4d0e3bca78ba95820a34091e146814fa545191749a748c92b4381ecae2ea5049a6c3f9268f958891fcef29c3f9129b8789b4fa655e28a23cc61468194a54a52261268f95a656e23c0eb3747d1c898438ea8f959ac12a9f9b8871d51eef5ab4c4a52a488794ac49d372da663f8ef44cfb63a0c3fa45320890b27f95a64779f62dc7323d069557828a5477a45461a641a3a991a68ea544da454e4ac958ef2fe475510623d231910d3d8ce4ad1e23e5fd4cb6464ef2aa329fc47b4e6e7510d4deaa1fc9ba3ccb1752824ddeaf18a77a1c7d8a343a3c49d2377a261268b2bc7f95ca49593589c3415eb708157bbd265384091eaf22d8a3bd1740d130cb2b10e4c91d8bbecff371134d90326efb44cfec756b0c8f847a3e7f958d713626cd740c3da64ed4f0b723d5a24cb7445073728aaba7653e232b819190b59fa0640d8e2953523ab799b142dd1f0af47cd6669322e4dd338ea762bf3326e33947639a9fdf608e4fa72c515e3f8cea52529c94e3fadc3f93935d1d57a3e9313e578af1fcf63387f51cd626ab)
(br 136
(k 8 13 0x62c8c27c830ea5389f4dc8e6e6bb4c5f8b16bbac23c6b48d862b628ebe55cd4a0c9dd71f1264c87b16a8f4d84f4a3375b82653abf758c52dc3f98b3726a9398a9d22e24e6d1fceb35a3d8609b29d333714e9d0875280ed5e539e45b6a72d4c8755aa3da608f87cd447c9cc511e5b98b030ce5b91ed355cac4cd5e51863a3cad28d0e0fe7b0fe75a3c1fe6e58e3ea3558c70fe63ab4638c74c99c5f95e18e81cdc55cacfe7b15640d5e31c95c0cab2bcb1388c72565682dac5af039ba3c91a3e2c4289fe6ea34d89722caf15ac70c35694a31d320fe5acfcc740d56671865f95e2658e4ad33559ed8a28c8188f3fe662b58e630af40d331fd5a418c51fc8363a643fa0663a568f8af9fea7a0c505fea7ab451916d799aad6efb)
(br 151
(k 8 12 0x40a1a9918a86adc22c671fc498feaf4cb1c136af274a231e3e24d47266578b72bd8f390994ec3cfa2f463ce4ad13b0f8688b4a53b6ba8c5b85055a7d4d856a6d8a3149b14e49982bf17e4794e29658ca52623c2896b294dade570303d9657e23e07f4ca6e26c75691320c5eafd46eb11322ed7528ef5a9133bc52e1a9ba2677b5d6213b133bd7a13aa305b24e5611f2b5385907f2ca048f4dabc4d893958ffaaac426d4ec54c9134ac1fe26779aea308b52a9d82117131451fc86ac50624d1f2b162256525eb5d6ed3)
(k 9 15 0x15e7793e6b1267d028a7c934eb5c4997e35d4644d2b5bc0c56e3223e6e0473fa2c6b7783f9f62611e7f09347a9c479de5785d1ccfe6b95b0c4de0616e9dc0e5616e4ad1d62d3c7f8a0a058a9f89aac9b93a4dc676395126663a1f352666383393a812961ec5559130a624d1f1f07f89b1c4d89323eab62b5dd624c458fe1fc8f9987f23dd6ab0fe3fc9d23e661d45145d26af16244cfe559331372313655c4cb2c77d91347cfb0eb8fa5647e2623c837d9fc4ae1e3ed8e9b1321747da2681a091f3eeaa4ad133ecca3ed1323c959f69d26aab1172ecdcf2c518e579163fa3e2749ba528b6294b26e45ccd2b4787f0fec77dbbd8623f350afaba661066787b1423f2b44cfe22c479fcaf0f647a9ddec307f55855b144c933479fd5efb08323d1352895a3d5629449a3d4ed36082d55e879ee264b51458e4f487d4d57132b635a3e264554c54cbbd1f918998991f1ac3bd0f4c8a3530da3e8ca28ca656c31239b9ae43d2914f2395894c34d71327d89b4c1fe934c8992ad5e24c511261fd06990af499093faae661125109199aacf563bed6e0b734e473722e75a46d715b2971769899ab66bac44d88fad9ae9d08fada9c35e96ad9ae46ef09b29cada96ef6184dcdc7129dd71f07f2249d289d613a49abc274a249bbcd613b57957352dcd31325ea52ef3e8af43e1a21b3b0ef5896f2913e87aadae31c3be82992f49aaae3f1323e2bc8faace230cb1162af4d93f0e31710e12640cdc718b93255d444393f55cd4fe2bc99d7c63c7d6e0999badcb5040ab499619fc578adcb4a39446561a7491a2eb10d72be669377bed4739))))))
(br 123
(br 134
(k 9 15 0x9cc442b4b563ba49a8790fab5a285a8f228a7c288f2996397f1b23e43d5f9890f0bda2d1e5694adc27e2624c8f0b94da269f8d84fc4d5a18a9913e1d533115fbac1353dce4878fe63d0d5a29ca526aad7493949d314a56e26e5386b20c8fa9e86ad7584cafc3b93653ce43b93653ab426ca78f89b2dd7e9115353c3e36c31624dc3dc4d3e13eb574893a53132521ad7b2b5bb4c314358f675d0d1e0fe9326a9f8987f31462a6a0ff1345ab44b906a50de5146f4592e44d370a31f3fa6d862c42fad45162e97ae5371722e4b516a7f4d8a54785f16a8f20d3f2b69820d4a7f08352b1426e419fc45d2b3fbc54a4dd6a2d5455ca6d7e29645a531315b4dc7c4c6271b083428833f839a0c9b18b41228a797ca0a9e832e4b60f2b4d154138cad6ef312b1474ae3278d14ea1fc3a8fe8d92ea3af441a4d0a0911fe8323e87a57655150a995b92b1870f0c33aa643a93246d6e50c9ac6c3c4eb3961a454e07f4bde6930833ccd412f51496937981fcff95a4d068508f8c9195384ae8b194d9d562114b12327511f43d364a56e3c42c5e72d2a2753fd944d843a45862443ce5a7f49cd55a15142a5c429473a9229b0754dac426c913192b5e92b44d439492b1372979adc7883fca55a25a50e524507f56cd5e626cd34d43ce5e8f87fd4656872a26986d4dcdcea935a8650b14792f498c34bcb430c8310a5885fd7cc2f3968f35aa6c9697a47d2b79adc978499372f8b85a68a6d20c41c3c3aa3e56d30ea17b1b237634895a46c8bd0e1e1b49917e9321e47b4c2c50e2fcea8395c654acb)
(br 154
(k 8 12 0x49abc3dc448d98ead09f8d90263ba447d138891944d5a14a44d3ec14457eeb1d220d2b44c89a56a760b4c8c94344d1f609137487729cbf26e3614ec114ee9319110eb8fc3d0e29c46d4ec13a446e32ad94b0c2458243c89a1e916188889389d1c3a6272b2230f5a91343c44d1fa091334d6a2fe3275232875291323f3913653c3c9d90f2b588619d48fa273b0c324c918cca48ca1d5acb0f16184e98f135f865c7c5f98f135a81fd268122622c9b94a364eb0c89b1d5af3)
(br 150
(k 7 10 0xd315b0322256bac21f434d97f1b26e40cf318663d0d363cd7ee90b58d816a9b8bbcd7e3cd6e1325aba5a72b09b2dde62370f16ea1a36ad3cd871f049cac52bcc56986515e69b34e2e8889728650dd228ad395a6c3cc44d0d8e22656b78784ad2ab709323d0ab10b142ab4958b187a9632cb)
(k 9 15 0x4c465c3c3158669875658b72d5e71117e2da8d7f8a196ecb10232c94ade62d38781c536f318279b4c4b90224c5aa948d14e5887352b4e62cb8bcac3ea86162cb264c12dc4c9825b1829db68a1b2c57b04a1adc5f8c32fd362156ef3bc893936af2dc2456e3cd26b57489f57c3157e9916ae90a5618a55fbcc235722356a1fc6f5888bad4d32354acb0f32657e87887a64f322ade6218c5f96e9917e4d9a6659d47f95f39272136752666e4ea7c4f9234c57ef388c4c4da5621f43256d317e4ad4e50d3eeb6081ec9b4c8d33ad1c75c3e2205f9ee8ec314ed312989a469b15e2bc57c4d3669cadd22445797f2b3ac4de8e17f479592b87a6c4d97e2fd2226e1ec38d933262948ea4de3699d1c8b847c5e6611f1b3a6530f0995b93110a5909342a3d4e1fe47b04bf0eabd5290f3fc24c49a1d0a8f58cad971903dabe2213e95ae4f14a56e20c44d164dab52b2fc44d5a95ade06445d613aa721e4ca948991952887d0d1953b04e922644e7287adc47c3f93662c4d022327b22ceb7f8c547ca198b194e9430a250cea62c4de2ad6189b29c13a47b154e0998c91a8511e755cc4427e2695b0418b0f53ba41ac7d8985391f0f95adda61293c53652b0c255454d88d3153e07b88a354abf21e9590f8f84f9ac9b22e26b7799133cc8bc3c87cac07f79c4d192564cc3d0a226f311f318abca6570f4aadc5b8ff6188d2dd0a1173991e934444657a61bfceaa711343de224cff8c90f44c2dc9378c7c789ff194a898c4c78c7ecaad28245d1a1ff0f8ca95973d))))
(br 98
(br 117
(k 9 14 0x63ac424d8e0d389a5d621870f11a49986755384deb70d0a5618a51a6a73acac53855d6e1b1d18647d570f4788f2fc63ac48f91f44e723ed138eaac2fcff95873879294e5ea283474ad0f8692b274731e63aa74cc6c8790fa190f45e7221c7b21a8bce54e465131161ecff4cc7422e268d83fa6c8fa1c358e4d43cc74b51fe4c61e23e4e23c778fc348f9f689a3a11f5b0931de829ac7e1b1b08324e4e8d8d73ee2e21b4387886d0c938f90f1354b8fe49c7e2739558791fe47c6447c3c23cfe21ca723d3b0d12b8782a9fc8b86ce42154e26f0d47c6d86ad11d3990e4193946c89a3a23a959cc9a8739ed5c3ac6e32a52327a8499e4778ea654e21f3d4a489a1f3508e3ece71d05394c7324e3e26a7f89ce556c12064fe1a43486ac5a608dcdd1f0d44d8e03cc753526f0d47ab44781961a8f958658fa958621aa55f8f503f91f378ba370d0c1099a5c35393fc4c4a44691e49c75352790d474ca0e24cc341fc795693b35a0c7d56f3)
(br 129
(k 9 16 0x55c1c55adc29cea55ba451cce41a1e9922e2de46f31072dd0a2472b4cc8d96f474c891cac52ccc52d1dd31910779845c1c4693b134dcfba3c44479024a93a4ad0715e5bc4c8d87583a9d0a1565f89520c8d5bcad0744c2d88d4ea9d322bcb72ac5594e9927424cd22aceab574ca4609e643dd22dcad306262ac2b4b74d92b16e9b53853ba5570f15b13988bf2dcab1562ac27556a7568b7182a739d0c1fea3a0d0f0aba7ab54e156ad156839bba632266a2c64538bf2dca7256ab308b72ad828d88cf42fcaf959f62bc2fe565b1f65f6567fa8826e87192ae3f8b65a8af11aab388af6b8af0f25a9fd3613279d14b5132608ab9e75138a4d7f2b0ab4c8992ad6e60bee9215a60a23190799fd561fd7e579331fd6f2b16e5598efb418839e6c30febf20e60abc4d8c1948499e47f22d3241d2b79adc3ce5683a1e23c458f239afd07ab8f399aac478ab3cd6eb54a82bcb7388ab2dd334514723532569835d15e558715b8b74c9824cc7f31d5b51898559e42acf24e96aad11613a3fa64ad95cbcaca8b1127655d562ac8b8987f95f3395b042e8e65a8b589c6c4686b4c879275864a51655c1d4f1d)
(br 141
(br 142
(k 8 15 0x55444d8655d7411e5f94f5dad92b44ea25b14a22e2acf3308733b9f6a5092608ee30cab308ab2bdf695aa89951c2dca74cd6cf23ccadaacb709969a9c5596e3bd135396d1b45226538c326e8e0c6a70ee47aac29cf29badc3c22de61d3134d82fde75b2b7135595b4dcef08d44c4d26c707330e8623e6e25537222a7959de236261e6b72ac25556af7dccc3d8b722e937d84d9262053e8f698bf17e932dc959de4e55189a7de61022bd33889fe7b2aeb711195a0e9ba3c16c8b4088f3cab556b5)
(k 9 16 0x45c9f226f313e2acd3878992162f5b1e62ae1e34d134fccc2fc45abe6e3fcaf23cbf565471477f9ce5628ea7878ab14789a6ed34fc6489844d364995f699d4f39b9373ed1399869cdd0f24623d6af34e429e6e2ae321e69d89a7eb7111d2429324684b1cc69956b51a655a34899df393387d20453b4cc32ae1e2645a924c10bf29e5683d8c6995629cef919fe2fcef4996cea3bc5b97f1379ca4236720c746cdc23c9f9ba273309f13ef35a8b729cbf2265f88553a7d1b5ba289da7ca70ea29e1ec316ef30794c8815a84e49fad97c4fa1ea746aae625442496a2368a1ac57a6c8f29ea32b1862dd565b627391264d95628aa8afe26f394bd424c5a8a29f578ad6388994abf2bdf623c93294b114a49abc2361e234933aa9c9986353853b06769f6989cd1489ccc5b11e4dc3c23d622554e5698c8388f2fe568994e2156256ca58616a9f15a52b1c52b0c19c9327d6abf798c1227392724e44e924c14f9396386b0f6a71e627ef3339135697c9ba3d6b5b0399c54e50d1e19c8f5a826e26ad63c7c3ecbe41cd656d073ecee56c4fd0c388f72b538acd6caccad434787b1c4ad27e273327211b5b4f84795f393ccad20e89a7e6623f3927d8e2273311e4693e1c4e71f878878794794f2b1fefb11e9c9d3070e93ccbe4a84aba6c71f1e64acf327dd256c4d6a5325643d4e5f899abd0f2b49f83d5d573508f55844cd649abcbf23c429325055f3aa9e5624c4e8d342932a74f8c314e49aad5a3ec9b8c789a7c31e6e8f0ba4cafde607b3a9334517efb075a2a1ec316e5f89363bce8e1418994e9b282c31418788f5a89363aae3e11eab132619568b03aa154e1d4f34788f2741d54e854fb4c5588f7989f49b1c539413aa2e1c48f55abeb70d))
(k 9 15 0x1234347496e4e53313143568c13a55e21a995ba0c45c8bcbc8bb04e957857c356e931134e9134591304fd152989a2d6e0b13d53545c4d8ef308b4c88728a995895e23c8ea548c945475328ba95d24a44e52ba2845cae1a8ea656e226146567da4caba7495a3c8990d9590d7d9fc7786b3be268b568ef4acfb25626e4e9fe268b79b0c4451e7991713f1310647c658212e4fc44f35888f22e2949f89ba55e23c479d279a7d6ad310d7d833cd62613f134745a4fe63c36862731d44d6e23afb26b136092b34c8687f2bc9fa2a6b13888d73ec959459ba3f1113e253452724fcf495cd4ff1379aac18ead10d5693d6088fc350727ac10e2b79caae262731302dabd33898939fe1aad27e25c8ba2855cd6670761845d4a55c642ae7b130756187f11721d4b455793926a86cad4e4d55707698a50ab69a6b071560feaba298f1312311713639a70d79bc409d5696eef15e5695547d6e132972225b9327353853c1c28a52b725cad862bc3bd8211e949bc4b74a9c2948f578e94348f4f8c144460c5d4f2b69833a862765ead1e2948f257adc9493a2bcf516f4563ba4338869fd5a1fcb79c89d4ae22c312b8889ed4c52d152974b4c3f91d4a51f5b9a6f34d85391e19c8f95c44398a799c1c9a87f25e864d49ace4ce4d5434e93315f395b894d151d4d60e13b293d44a5334e53b1d748a720c2f9353f94e41ce420e6a9f60c4c35d1e26a9ea3e56038a051f2b44d8226c2051f2b44dd227294a6b2b111a288f9acce0ed30f24d8206b7298387f89819e623a6922349d9cc742275d5255540ca5351827aa1a12a790e29d3066b418fbcd570f))))
(br 88
(br 158
(br 101
(k 8 14 0x2b48fa7c77a275723e4796e45dde44cff330799174fa161a13f1744e12d3116698f20ff5f47e5a14a3d4f246a1c247453c9d41fe568fbce222726f15a799fc51d5fa2a7e260cf2d1e433833a3de68d10d4fb4e2e3fc2ae8f3fd0a9f1fead8cbac2526f1dd462acff137293f8f30858cd0d11077cc5e6a18619fe5650cf38fdd4ce03bd0c3bc65464653e27d2b5ba1430e2e958851c61aa50ab28d1a5b8a313e8528e7fa1bd65a3bd2f1cc436869a9dea3276949fe26cea4bdea0f4519a9fe1226c5b9fe85163539fe4cd4309b5693188d8c479c5573508d5392b4d91e0b69f0e6a742d145387f4f8a74d9350874355bd4f2214ef4ac2a8a327ca74287352cc45c9fe559f45283f94e9f42c35a70f)
(k 9 14 0x9b0fa408daa30a54254626e1e29c8f75b0c7f9133ac89c3e6aab02964e7f13655c3d861173fb0cab7587d9d63bc87a2ed744da6851133acfb8ba9547391d626d5e21f133ec7d90f45dd6d75192b22c48e1e9b09cc4d0687852ceceb6ba8da72f12b22cfb428c37a889a067d90f40e5644da68521287bd4c6226819a611b0395a14f5948899f669a061072b87a1487bd532b70ab898871d4ab2664dd46d77d8958f555b0e1e0995ba3235d1a8515e559d446a96064d51945c0f2a74288d518794b51ed721e23cea43deaab75886cdc75a731308329d0a43d1a96cac3a94a25b2b14e5cbad0ad769c441265b939d61294de2e88a1aeb4d927234ef55c9ba1aa508ba151184bd5462d69489b236227521210938a062e3ad0f11f87a128d88bd5563ad0f23c87a3e2127147c9c87a6c0f3591d5294090943c84c4e8e25b438888bd5425cb54a7f1174a61287bbd86045d5e2693c2495c0c4dc3d6e107370eb27c419fe222143f93eeb86cac2962e1732b888a50839689f75a161ad721e2e424d0b2984bbda6f3))
(br 143
(k 8 13 0x43d2720e43d97091e621e65619d62dc7f28d961fd4a032a8d970946eaa23cf328c879464db2c79add6b391517592b25e9dd56371914663a4e879117590f16e77d56361e72715179bac84c6e52f501e656c3226ab0ce29cb1aacf2cb87899a7e3ca5e9cab4318a7438a755c44878ff19c9dabe799cb2dd627c4bb0c24d9661bfc3c846a8cb5318731d6c33aa9c4689f2b4f211e9f2b5fe11f0f05b47ad656ab8dcd413e2e4c6949325ec6d460997a96a23cad9ac6d5623655a3c9b11b6387151ab586186639561567151ce52f1571b75826e1aeb1d69393621aeb43cfec3056a0652ac8e2ab21eb77989f2b53309f51c6c4f95ac705b4f9364d5564d54351c3c9a8f343d1a2f52b4d8fe21c95a34991e4858cbad972d)
(br 153
(k 9 14 0x1fe8d5391f1b0a332e36ef10fbc887aac1c69a3611aff4c94634c7f6596f130f334c69b2e1e2dc34e1ecb898b70f30f0a365956d38385f23d0f21eb71138793ed3113519a665bbe37311a607155996699d43ad1c5b8328be318ea7d69a7e27110af15665c3e0e15e479d41dc8f65c3c17a7d23d0a9f8d834cea9f09928c8f5588323d970f88c642acd388847c6c2dcd3b2c46560b52de8f2ca7fa1c451b7d87f088a3d8655d0c7d99695adc5785592e5f2227f798659fc7787851b2ca2c45062adaed38387111e1970f27e234512b4193e568b96b89f32e8a1749f1f6b921e4793ecbaaa141dc61a3ccb8b885146699c4ad32d0ea58ccb4759a646d8646d13465962b48da26a3113518c746d3ecb2891944c28e267dc4429e56779f689c6cc644c28e271b41c4793ecb9d88ca26a308f958a3778a32b6271b1a615a9d61c1c83a3289a1ecb9490f1967dc4475a5e888d31e597191a7074392b35c53c3c7d90f83838cae368f06bb4e0e1f626a31134fa5687b2c839fe1fe5641cfb44c47cacf23fce24acff28c7f2044b9c48a21f2b44d193aab557351463ecab1567793526aab87b0e0e424988a72ae6a45c9f2ac9996c3d9624e779273be5296c5c6595611acb96c3c9494396c25e625618e8f798ab87a34878854fa57351462769aa7d96ef8d88db2cae86188d1fd970f3ce8b4313779946256f313779a568f558ab6bc9c29dd6518876586591f2b55cd622f5)
(br 148
(k 9 15 0xad11e65a142ad2e4ed1b32d462dc5bb0cd3146cb0b76186b698a365d550a2accb156d311ef35ac1c3f843d2b5bbcc83b4c34de6eb1a6758b734e1ecb0cb87887adc3ae7e3fa1ed379d950a106a321491996799073cda7091e6eb1964d8f3212cb5b83ace48569c3eaa226a312b69adc3acea26e1ecb1466593643d6e26da6f35ac3443dde1d49d838a1c6c43dde83d567244caa8cb468cb8cc8c468659568d8988d83845b2e32ff4c853c6c4acf38d8cb87bbc79887a36b76185bc6d964c48d9ada7070f3358fa34c8d2d6631325640d0f8388f48c738d8eb46d0f65c650b4510f868d329e26286c344d5a29c30d1f2b053c3d46ef0a71f50a56c4e3646c28cad8daac51a364acab87b0c8d93922c53cad1b42b4e0e1a691a0e89c24465fe4e626eb1079ca5628d5b1b1365188f5593b44d2b3f8892348c8fe8553c3d973504595713798b71570732c4092726c77a8cba32d0af38482a28f1fc9b79c5c79c4dd632c9b08d4c86b11a8fbaaa32b0c777bce36f5)
(k 9 15 0x11681846b2dd64dda7130d34d8779e4d365c3c1a6659d418d1a993ce271113b8184fc4d03889962566b2264d9f441d3751a3c4ad1ecb8dc641967521e75a6495a4ef323693d162224f1118f0919663c3e62f526291891a5e9b32e1e137230cba2cadd616eb503ead4794dd16360d7759e42f546b5938fb43c388cb4dd2b1d68b1b8cc347599631ccb196eb418cb8991b32da64ad2746d196190732c699471b20e658a334e364b2891343c1aeeb88c9c95a868984fc26b6a28c344ca38cc6cc644ceb23289a8d070698f31987b2c6593744e8a8cc6e773521e8189f6588b32cd321ec38387732c86a569b1a6519ae3643443d46ad41c83c6c3f9074f846546c71ea9f87b2e761f675a074332d1b15e4f87121547070a31368d65c3c31d5a8d85ca8e0e46d071364649ac1d463d51947c3d973b028e1acb8792b50e0630ccb34e0e23c4dcac51c1c28d1e4fb2e375f3183adae7d90732eae3ecc33accb9590720ed769a1430ccb87bd5324bc959f71b119619372e51b69c1c27e361464f9370d87b2d7a093bed8f0928a63895c0cd39bc44959f71b1365b865cacff0d20e4d8c765c3de72d)))))
(br 83
(br 158
(k 9 13 0x30ccb0d391c341eccb5184ccbd39699430a334c8b42adc4bd169399c4c2871f5580ea7f2de3f33659a61aea32722adaed30ab6bcce27091434ec9b518b70a5a1b0556147430ad11952b0686ab0b79c935888c11824e9fc73a1cad8629445d4ae913252b044e5461234cae65e9b0b98888f6096f2b1827491e2556eab698a1a543ab0c429ea48cff3aaf48f9439a9fe7887586ab42de6614626254434d2ad0e6a5a1c245591f04b4a9334378899c6425d0c1c686c347b045287342982d365c3c4ada61d49da14a58c8b713622d6e1648f4c5a72b9784d8878fead55c4c5698251885276c139c645698287cae8607b3aa8b1926c8e89510f39a9632ab07569cae2220cad232d7050e1e7348e32a522e91a22136558e74315645a3c7fa1e7b8c9d5d30300f238c3c4ec343cc65874356889d0c4e61e899fc4ad3987a26d30934d4ea226475289aa46752064e8e655a9687196082f4f2699827517a60a7c1e57a60ce4869fead17a2b5866984abc48f60c3d961a643cd360d044a93a569e42b4ea27cc3428752acad43c5f9829f4a84fd0f69b054b1913a5ca3622eb)
(br 148
(k 9 14 0x2dc8daf48d19640d1b5ba4481a36ad1e250cef7f8d33aca1a0f034dc998ef8d943819d6ff1438192b16cef8da4eaa75236b285691960c0c83c6ea21ff1b40c87c7c81a1e2dd478da6c8790750e06555438d9beea147435948da3e83a6f5584a54659562ac934d8a332d1a23493698cb46d030c234a542acb21471b34d1325a34819a61de36910d2ad5bad426cb7428cb5a9a616a9b2dc5bb4e1e214b51a6cb75c348d93a28c4d9a6cb2dd222746596e919c86f1a68c9d48c86f32a443a91b3bd0737a558215e2fcaf8d88d34c8da6e46237197f8eb32c89a0ed3379d5324ac95c6d070efa3c4c7796f0f1a6878932dcff8d91b778ef2dcd383d5489865b4e0e2dcd38789148c932de37311a67590f65903a190334c87b2e0e3ac95d0c3aa4e37194288c96a9128e77936699d44185fc645bad523031822ada628c3dd3451a647dd68985aa44228ff2d9d636254759e28523278a4434c7f4288dc652a6920e659e28787496cf10c14a95a4e8c148c6636305d6756183f9149d087b2ce9236ad34a5446d1e2459674887d558244c3fc3c2dc6d5a755582d5a7070b54794642c6c759a6272b52463687b2c4e56a48ba51b351a66585fc1d066b88ba26cb758699d68d0855c9335517e5a9323fd3555842ae44c946bf468bf5ba4636f5)
(k 9 16 0x27227c75b0875d1cb207569bc4eb42c4c468ef4888d34d3e3bcd33ac6c779a6236c316ecb34d0b0f09f43e8643d1b5b874a74749d5a7110cba3a562444fa9486222751d617a9f8da1ea52c85f2bc34cb74c857a1e9921d4a4d22e32d0e612568793e9d18643d9646da634c77b0caf2e49a7542c643bc55b4e1e57c87b4cef8d84193e6b83a567a2a14ead38895584bd49caa234cb7b29193a68a5a91b088b0ceb95bfc1ff432de57031fe3f8ab28ccb2d51a22d6e222513ada713186698d38dbbec20bd65d0c8f5542dcee32cc38b9432dcef4657a23556a50aba196e699deb52188d2b5450c132de21a68ca648da28919fe992b48daa9d45b8efaa9458c91aa51462f4ab5b8d3658ab2dd5ab52c8c384c7418274c4c89c6da621d1311a4fc6d960d395c6d190b946d3f13758ff43d1944c95a8644d2b50cc71b61843d1944d82749138db4ceb11ecb9d91141c4ae8630e0e122469643aa3d970f44c4ad1e16f38c1eaa116ff4fdd21d49da1c6d573511d30c4761223b093faac608254753fc263acb9982730d95b0c9590d15a60cd68650c60cd4b789aac2c6750fec19a93578a1acb878c31124c922a314661ce4878a5122449133aad46196a51ce536091559cca35b8a8a944284b9c4eb558cc3418c4693f3b0934b8e6756590f112488f2636188d2448f10f2b4a8a44e230c933aa5c1c52a564cb3a4c1489cd57358d91103bb050f4fe864cd3f88860a945591ab59cc744467e26c428ea30d4b198d84d8cb3f947519cc341cd3e32ca51468d9d861b04cb0e6499871b3a887d0c61983391829f93b114389f89d3bd0c3bc6c88a368f11b4e4e223cfec155cd5d71f)))
(br 143
(br 73
(k 8 12 0x9ca8c2ae3b330b78eb1c23b1363a66cb0b5558ab99bcc4cc2de72c7898ab7d84faa2a30ad27e7aaa9172ae3b330ab5291d5ab1d97090d7a593223b4b4ad864e55613360aac55adca3146e97d87aa6a89aade727139253554b5ea282c71222fcc331cea9916a489413aaac214b53d56ef3868c7196b528c25ca365ab4f312e07738bccad51847cac479d4f305b408fa3aab56a18c659c438afd221e4711d46595538a458eab9ac6c23d5630cab5688b9c51351a5e25a86aae362e41731746936ab7984a8eab92b4a521a46ad59630486c6c55a1a8ec445c956f39391119651ca489846a7d72222b52b4b965bcc898910e23aab636506222e4b5245e6ab9a82acc7998ab1aea39fc44568b9638ad55c6c3054a0eb635c87556b2e32eb)
(k 9 14 0x3cc79c6d7e1331b3a58e0673cd6a434f548c6c89b1c389ea1e25ca364ba55e70f5ba6c879d68d90946c2652b0f2124250f8e89596879c3c31c6e6a9f5c8ef26c75afcc75288da1e77a3c21ce946a5c87a3643d1a31d1b52a6d6a0bd849093fccc84b1d1b0c74d91d18f2d38c3d6ecb04a8971fdeb0f4c8eb31c9b0eb799fd4ac30eb6b875bcd1b11d3bd2a9ab2d3e3a4a521d6a3cc9a92a9f2469927e8da124262e35d3246de6a55f879a544b46579a95862a284c4c84bec2544c9c61e2661a2ab29265eb1b1367d92d43636f35ba8c798a1b04f35f8798a53cdd6bf14ac74d89ac4c4f91aeb13eb931c8d93e2f44c97aa513b4fcd68e24efb25e88bae3a6b896a1a9ac6de6bf51899a1e639173cdd68f1e68798e3cdd60c6eb4783fc3c8db1d36ad04a8ff1d3289aab493bcc4dc3e824dc608fe7111b3ccc6182bd3ccde951e6ef968eb26b1b8ca8d862274341c1c68683bfc3ae8693c444454643d27798e941cf3102a38e8e90e2569d28196a543f9493588993d7999c3fa648c8fea33b9361948d0fe63c343cd1b3d2368395113325d65e72d38a946087f234e23cc87ba4a3264c1409fe43c87a4f411659393646ce622f518612b3f97e71799114e46b9e69c9c44a8e291519391d6872862269b1de36c75692b2b428e4e8d9ac75a36bf21e20471799fe7760cd5569d))
(br 78
(br 153
(k 9 16 0x1171e6eb23a0ca358f3389df2d4754a425ea9a844ecb3d13f1d1e63cd3f355ca8c83a264f83bcea9f47847c1c35d3f1322e4d63227e26ef5189f28c519ac4fb5c3bd2b87a0e8f5e889c748da0e47cac83bcc83b5c89a0e1fc877791e6ba8d72d31d6046a3e86f37a84fa8e2613584bcdde28cf37d93556b1c14b11958569467f8990f25e0e0c73d916ad0ad438fe1fcd6a3778adc1d373bc8e91143e6a839358c89e9ec8b77ab4329174450f9e83cda72d8392b4743dc3e3241c32bcddea547b0c465d241c465df1b0832d9190ba28a7c9a98c28a4cd61de833dc4d4644c51bbc2327b89893a6b2b47c444ad1f1b03dd16329ac1d864bc95c4414b2b1ee1e89ba4259353d84b18c959ae6b21e7b96c1c3d935778ef748529272b359070eb3705e9c4751f4c649cad1f1b699194b4bd10e4c97aa31114bd1b3a9190eb1d4ca4df6af2228c9d21ecf3958f526b3911934c7d3d8831fc35a7d471106b4fc6c2b58e0c19a9de1e0d7393f911182569471d0836090f51cd53f43119a28d34663ae9898799fe88a33451e60eed350e1f2d0af3e946256af3883cd0f699dc44cfe7fa1e7d608ff1fc2fc3d5b35838839e65f2268e8f52c6b7d953523a89d7e227f063c76868391d4d636ff146838718dabdf6135839e6711353e8f54d4e2a32b5aeab)
(k 9 13 0x1828da4e06798f33047aa65d6bf1d626c8ea4e361ea86a4c44dea8d126ef79b1c839e6608f54c88f21e86bcd3621af346d26d3041e068d91d0d12b8794389a0e86d946390d44e4e26e1e26c8f8dcd586ad0e920e8f10f44e6ad7609453d446dde6ba4d7244c3590f47c8c8391341e8b475e83fc4c3fa1e9b11b83a6e8f2460d73989856d2e8644de6ef618bd24c89a348d90744de7350d73cd26951ae24c992368d79bd57ea312b61845e46ef26a7aa1a6bc4d461ec9b40c479aed39783be56c306bcb4f645e56d38392710726e5aa2c0c40d26d37487a97aa317e41c9acad1ec31de1a628a33459587d232e989a4e36af1d2838579ad2a2731341ce9a29073cd1b7a879c4c569e674a548c9d23a53917ef389d14749e68dbd5263a50725444d828381de371974d148dbd5fe1ae87a72a309244e72f3139899e650e36ad25643e0e89b066aab))
(k 9 14 0x4accb34ceb1d7190cb5aa4e3cdd70d1de699960cb34c9b86ad423d566b9df2779c245195a28cc13a5a61de2fe96a326c4797e4d89b2fcfe35da6ab798b51de69c25961725abccc135c5c89b34d6acb75c5c2ae8617f1974875255ae15e132952d56e2bcb556895608b72b469ad5e71d95c0c2d5d63a6065794560860b5c5a94b51bce1215640d5a49d6a670bf518a35c96a4d55b090a3a28eb9ab040faa39c89b979272d5d2af228778955fa8c7484e4fb3560aacad18e3cd7eb518274abcb62dd512bc8495e8ead4798f384cd66e3a455bcceb051ae4a5a4eb579c25eb1308d2d57e16acb2fe8615a8f1353aafc56b2e321fe2555e5fd545b99647ac256ad45b8ab2d51e2dc3a4e69b5f84296a9b57d143191b35958a1ad45b8b77f83ab2d7e2548c9d55e26d392144dba56b45119a39473cd7e2acad7fcd62614589bcc4898e3cd1d51ae44292ab710a4a8eaaf15e1ff4355596ad7785595e2bc8f5acac558ef579d42ddde1cc89ad57ef3196898cb7f9552ddde226a33a4995fa45eb1b))))))))
(br 122
(br 136
(br 58
(br 70
(k 8 13 0xa71a72309b5b956970f75b84fc6d561a6a70f797a3eb70735b8cb5ca7e4618a65aac659e6b74b96c26ca75c9564fd272929ea8ad32aead897c8eda314a7a2c6ca28cb26e72f75b9b47d907558ab848117655bbcc4baaccb938b9698fb34c5b9625ca72cb7b9fc5c89b7991b14eb914eb7698b111e83ae596197333cc79a161cccb8dcc47989d4266669c1d570f09b899963ecf3106a92c447d0b5b90b3daac588a97bb2e6224c41bec419f65fbce7ec70cb5484ca74a728a51cf63dd96a95f8c713247aac55a9c53b2d6223e90cd4a18d68f855d4d1e2fe433d2ce7d8b13de8624cab34c9b8fd142168fb1d3632d3e5588f91ed353ce572eb)
(br 60
(k 8 13 0x419313ad964fb1c3ad064d8275323dbad3ebf085c6cf743d96236a942dd623647a4c46dae3ad1e505458fa65a63ad7ea724648dee137150c74dbddf609ca566b4986ba1f234da66162a453a65a6af0a7608659fc8fa3ca7758f3216cb08f63996eb4fae4236d3539070a769b04a08498ce47ae68a29e72eb8f92b17e41996a907f65c9c8da4e8fa56d38a843e9f310eb9e92b43663470cb8a9d61fc5fbacc79888329c9932e73531319387b32e2a49d1f75d0443d8224e9f43c79afd1f75cd616ab0c77989711f1507f99a1f075588f21ef34d88f0fe87c1c7b8fe639238797d96216a72369b11ec710620c9b7989b47aac5391e14f0f1fcf74db2dd6b1)
(k 9 15 0x28a94adcab09c933749c5569d1e665a4e75863bcccb3ad2609738aac93998f324c9389727e66ab62843d5649d3f3585857a4c9f7baa42bc659d69f418f313ecb196eb4585f3ad363ad1e1f6b71ee3ae468f4bac431cab4a84ce6a94a723ccc1252cb2caad3a3fc799cc41a744d996c71d63ee6632e2a1a6976290d4a493cd53185aac5389522a8b85931197297badc6594e7d9ae0c134d07273dd6e49cd3628859d73f22665bdd8e35cfb57a4d5251060aa6664851502adae79d3e6615ed33ce9616ed33cceb9fd96521a733152eb196758a969c547b8c12a454b4e675da48ab0934eae4316da1d70d47ebaa99c8c52c53913a58ca455ba4698d38fae4869234cdd227cd320eab24d8a12eab1d6938faa68a42c7492194adc42cd3579494a5569d09d7989f65857c1d562ad2e4a5d6b10b734e461fcd38384fa75d63dd0b60ae43cc3ed0665a5c859ee8b5b89507f958d799a2c32e5299a5d561378aa3e1ec87b2cf399d1432cf399d24998419cde675cc53e11b3dcfd312566bc5465bad26a9be994455561eeb711623dd623cb74bac4d21eeb7275d212eeb1ee1fdd6cb196758c169a9c4b90b8a8459070b32e4e3cccb87848ed29cbec93a470b7b885b049726e8fc55a6b704dce4d77d8930b687a569b858a735da6af127314d34b90b34e2a34dd6ab4c8d309b32e1e7b87ba169b5789969c8c5790b938cb878fb32dee274ab29da6c10d323ea72fd3213ac723ed329d262867f09360c7c8f5587f0f64ca74539ee85a3ec14fbad7341)))
(br 121
(k 9 13 0x2d484afc4a8c14f91a4cadc87a4e8392760841b05d6ab11b5f828e9f2746d8249d1b9f92735dd646c5b9733f0d35ca5c5c9562caab938b9698d328636c11a62ad821dc23479b2a7ad35cbae3e11ab72fc9716a5c85a97d6512e8d5b851c251b5fcfc1a71f5c869a3d6aeb94a4c3ad7e30487c1ceb5590746ceb13eb9172c12724ccd343e0e49499cd52975aacba2e4bf1721f493a1e75a0d565f9445f9e5324fceb30c65a5689ab643e0e50d1f75aac5155b879457584bc7c75a3da61334f91eeb63ae428e0e2af351733d0cb4575afd1a9d0b56998e5b8992a445935594fec155899272a12a426cda2a435d3eb53dcfc35d3e5b97f2317e4cd454fb06362dc60a0eab2469b87b146386722c4f9e556156639e5960f2ab0f2cb8787308d5593e4d9e6362de4628c5ba2c999464cc9fca4ff0926265c3e0e20c61956711294ccca47906a927e47e3687a6c1372b47e7e26e1e84a36b7226959ae8f91f35d2bb2c9c3ca264f431cf349388ab31d728d4b84fc4c99c1c9e8479968a1e6831f07f2528fa1b0c0ff3f23e5689b1c4f44aebf334781f553334f9294ad33253273fb2c55a425264e5263624ea32529b9fb5dd6b1)
(br 107
(k 8 14 0x12b5ab4c438579370f17eeb4cc2c183278584cadc85b05a675a4c234ab8d93315645c6c55c3e162148f0ca47a36c124c42adcab1568d8ab46d6e8d0c18da65a62ac4fd464e53d4a5a68d305d6a725243d324fd331331b7d92115f3349d0f08d266625262b1b558a12a4349529f2344e502509355490f4e51aab01c6669755839c6d4e9969b14234994b88aa4e162bca325df646c51c550708f21271998792363697558994a45193347aaca989b9491f5599c293334551e86847a3f3349d567921a07f4194ea394cfc4d9491023e91b2951899a868f558a49e48d4cc6dd6b1)
(br 79
(k 9 13 0x95c54c51d73d18b350eb7b98a8d11326c8693b2b09b6287353c6da62759629c9d3044994eb513a608f6a90cb999ee8fae5d61471b25627489b1460a9e36d332c498bf7b8a92e53a32d62eb31d7c639461830b246214c185a9c29c8f628a760cada645428e4f0b4cd9613ac10d353ad4638a346aa465ac5d68711b5188f758eb0939e5621e5531516211a9d87ccd97172368a8fe24698c6cb987a2642d464543fa9c235721745960a7443cf2b16588aadc8fb041cd82a71829d0959cd1b53b15a63dca7274b914e5c53abf149514f2b175a646093212765906c1266ebb2899bae7a20ccb8a90b11ed30baa125446d0f23eeb8591f69a648388f4f5d68d538699e41d67d47ca23ca644245942d1f6090b34e2a1e5d65d11f75a353a2848122a2a5826912e83a340aa3ec3eca45531143392e889a5d1a996290f1333cc6c3ba269714629e360fe519f4999e597150cb4ae6687c1c50c41d0733107274c91f47bad62ab)
(br 135
(k 8 13 0x13acb05c92da6a71a6b718a14ecb5b89aa5646a9c65a86f70a795b158632ceb5898c274a72467594e3ad4648d36b16589d2c4c526c58b2ca761c5c29da618f2b13a20d6253bac95a6d868712b47cc56984ad4358a3d8618675ac4c54d83b91ed311ec318a58a6c2c43ba751acb2c8838c12e656d313650dd618aff95b0c5c8a92e53a1e562cb41a64759064d84c9373165895a3c95a0c9b132cb8a8a127a8d1d68353820c7d6594e8fb048f8a720e5665c542663eeb23e139a9a92d31a665cd66622a8fb0e57074e84c88d5490b11e41cccf2cb15b8da56972164c4832ce7d23d97151434d66616999cd657070c38f88fa1bad6227aa4a735b0a78d9a7311a629c8323e571511e53906c125656d2b69c1d8aab)
(br 149
(k 8 14 0x30cd34c95234d7d1a6a12a5571509b265720971fd1ab9658eb6395e132af618cb1971512157c1cc155a74698af6191515f070814e932469ad562acb72bd36c518e2428aabd3607f46c858625c47c5499c1d562668b22ac722a7f65847b0c47b2dd6b12462ae8e2ac9fcf58a4fd231a707948d38f8af10b31582ab18ad332e4e30c4a5268fcc4628c53691f12eb13156b5b8d8d32e49d11e6188f65ac5d60fb49abc7d936b716e58b2c57885abd1f3988f47c47abd26ab0931fd525b93f2bc8f1fd8ac3040a3d564d9520feab5088f31426d567f4cb4e2a6720e6082c4c54c96594b0e7e1f73f6382ad42c524683ac55e15e53c1da63145b95e55c2e4e2c42533f1fd52c324eb70c56190b94abc509521fd32d305d2c55eab0a254b1e2a13a3fb0c46b1cb929c4bd3f9488f6588763ac5d683)
(k 9 14 0x26c8b23532b712f4a5865b851a34870eb46aac5795699858a117434e0e8f8c37da662a7f142548b74c875aac5b95e99858699d75f16e990d3608c775aae3e4fc2d4b98fbae522848f47c509522bc5d4cbeccb8aa4c1fcf746915639133ec9957929618c11f68fc5457c1d569d1523ed5e23446a656e4bd1346d862bda6595352644093744d424c97493a3683a3556c51f6659d63ed8e31cbf29d1a3ed6e34ccb3ec235522757258bacc6246ad89fc8d36c334c22e46cb1962a5862fca746962eb94811362a2d8665ccc2167f65c9c42cfb5b86b26cfb4cc7d9fd864cc4b9828a9fd96f711341ca732e669090b3fb4c1fd961fcb16184360f3f538a728686a757eeb4c8c703fa74c5608af1fe0e0fefb0fe57c2e2b330cb85a2727286838a70fa86a757eeb558a7182af30c454c55090b30499c1d3aab12622aab628af22aab4ea043ee7e316666990b34cab13acb93865c8c9fbed0b0ff85b4e2a13a7f92f3fb0c1fd6f0b07f5bbec5c96ecb7b847a7e9322a7f29dd6991073acfe3ad26538699eec331d3a62a367283)))))))
(br 94
(br 138
(k 9 15 0x1a68f32cb7142c198a245b9a63ac758fed397839d1c812de1609d65c9cd30d33eca2b790a644956a1972720ed33cd2465a16919072dcc1a390b25ed36bc241a6b785a4634cb732dfe196d322669add231964ec2c962bcb7216ab0895b8c32ac55adccbaa944699e434d1e2acd35b8ab29d96b50c11570723da6a1a9891a74b522675a7685a46a151ce4196899471b4da4e4942253f1b69889425392725111ba994632cd769ad56e3ec93b2c44b4c28637397f89926292c2421a992256e7f8d328d6a34ca350ce61624ab518292c2434ece6b8cb34caf29d6a0d6d350ce647710d33ed6e1a6ab23d961a6c10de3be4642cd33be1e1a677d84559de275a749a3b2cf218669b04899f669adc4e891a6669d1c9f43d1ecb44885bbc28da62c49d658a72167f5ba0c5f96e910eb13ad392839c2d6e21e69a3c1fd0b34cba9d65a7d323ad132269b0a389bbc3bd1223ccb7ba2644e8e2268fa8d02d342c265a634ca332ddf23102488d32168994ea34c886c4ccb21a32ea6d344ade73410a16983f9dec31ae4ac83d4cced34782bddec3077a84ce41b4d3241c3bd7e9111346d0b77a4739518ff28f2742cef27244d2734cefa3d04a390b34cef918d37fd5423c7f9589b48ad59624465a2446d5649d1b65946225a7552462444d9123ece4d78584595e519f627412562ac9b488d36bad56f29)
(br 133
(k 9 15 0x990a391ba4839961cc8b2bc789fca374cd47b9d7410f334d121a72b1471b8385391f51cd5d7391692e5ee5a491ae61e22435d3a991e6b97581829d226a70f1ee8d91b60d45d207faad42839fc4594646cc1879eea7266419966994632ca32be4683a7414e4fba59647da689050aa7474d556539aeeb9cc9460a4e50d270d328e3f6514347ecb239c8d332c40ae2c127213f53b2c8e4a27ce91273fb2c8d9ec2729f65851a7dd323065a753e539465584fb2ca7788ab50b066b0914223687b5ccb4d88d9d6d710d46d12d307f78b2d3e46c3c61ecb18248d32eb53845c9c5ac6c4cb4c538cb78c3d6e2dc991e687a04a72c54624e879745baa69587fb8ce4306a6b8a6b092668d88129cb29d61ee955cc499a36699d62fcaf17e57c8cff4c87bafc9fabc41e36ab7487faaca72fc98a0e7f659271de102358eeeb5fa44839d641ceb9a8a791ce5461ee7f29cab15e2aeef4fe364fdee9b12241907225ae33b4c9ca8d6f29)
(br 123
(k 7 10 0xc2e912b4968243cb93c646b73eceb053c250d44e7229c9b87b0c8489f1370f4c884a7d8247c3ec4d6ed322e0bf94bae2684869a5f2b1a69125248a569cbae1a1364ad6e4e5d70d0a1bad3647c9453cd61ecb)
(k 9 16 0x33bade646c4b8e70f5ba6c43cef3992ec306b5b8f341c77c6c90add2e3cceb46d3e43c9915b2e61af34db4c9c89ace60e89891841d56a150cd79ace4698830f650c968f6183f8f307558e965d661e1fe9a8bf27dd7132da3f8eb565a618657a24b99ac1e42065c3cd797a04495e74748c26f177990f658c328d1a0c383c95df590fe6ba1e15665c3c469de3fbccd792847b0cf30a183a8ccb9c8479dec30d641aac28dde3c4fecb60cd6121ae9b075a1af323d3e21ef34db4c2830f47b0c0e343273350719cb4e0e1fc899e6699dd82ab1239c9431239cb4eb20d655a37399a87f2829975887a273942582a38f8c332c8d9137490d44d96971473f11b699133bd461de9728d972307b8d877ccd1b618ef46d9608399a375528644cc332e6a77ce5464e46bc6c20c6b1fe566bd65a70722628c8d14735097a3a566bb4e0eeb94a7448e1a26695b0ccb838972bd394ae261864a597072470d2421467294c4de227291b0c4ce8e16e9a94673131354fb2e1248c25cc15599627274a5d8735186659d3291364ce6a39a7cd78d88da8cac8c19a90726ac189aac92895bbd828d892a0eef055a3695c1d1f3599883a366092b46e73358fb0cad8b74d662136e94d64699b2e1e21e83a3465a6c23f0f60886c3d964a4619471f83cd5d6a71318d8fb1068d89b1371b87b0d3221f1b51825e369b21242662ab0869fd12485094bb0de613f0912584c3c848929e4890f29987cc449d16518a72744968e6728e1f236581e5564ce373128e13ac323ea32ae86224b99ac84a4a6251e6a4d4ef92c2465a12234ab32ca38dca60e09b6bc6ca32260d7ac9fe1af3147908a3948a728e6b0725e1e7133f9071723c9330d4f83194e262909fd3f4787b2dd6b1))))
(br 88
(br 121
(k 9 14 0x11f0f21a4fc6718e55947659e61f311d6919473ad2389865d1d1f879231565bd1e0f210c725e5e0e32115663c968e91c2483a1e92862a7f0d26e8fc2c1d663d6e1a47cef85c6c8d820ccb859e4a9558cb3bd8f0f9889f89f9d72b3f8eb8fc34659de3be3f0f17227c7f18665a74b92ae6612eb705d3faae8f079093343c4fc6c92b1c418ef8d98f3f1965bc8c25efb266d73893d77a5c5593707f8baae670784d6489863cc61644c264b986cfc89a1b2390842d06b730c8f88925d6e9b12eab085a7c9b3c899a7c9b918c744b2e1e47d2d04fa64b98f943619970f0795598e96c2c31cd72a2690718f98e4b5ae659e6b228d3226d0b5cc35d741106659524d92b5b8b79188f9deb488dbbd6e9748e2631c9f863bbe36898586b99677841add0a4fcc792a241fe2631cb777a5e120831ad2eb709761957331562a47f2dcef84a8e0e0c596c7c6389b6bcfc136a8b2cff1318a2acba545030723e9fc2dd729)
(br 131
(k 8 13 0x5587965cc42656e7793316f3ba4c545586bbec51916cb97a47211963ecab26687b2e7691c24157490a762924a198a99988a390bac96855c2c92b5d4628e121aefb09995b0c0fe8327e66cb2ae424ec8db0cab0e699b2e1e23687a3e978d78ba17311868bc85d75913341913484424e33308b5793347c6d5648490a571b08b25caf2128f55ccd8627c4f8ff3365855a7c18cab8db5d4609723ca78db0c8d871538a74ae4aab32e1e485571064f91b87a9c4f8ab28daf610b953a628575cd44cd1611a8511a998d93311f1b5591b658ab27e45a9dd60429333345b0c55666ab07f99b2c3192f45a7eeb4182ad5f2115e61997331124791616e5f0928f29ce6658af16a8f55c6c3150a4c996eb9582d51f1b0a92349fade36a30812af3551badaf29)
(k 9 14 0x20c57a6c43d3644d2b43d864b53142529858a37da249589b8990d485097da5c87941455461ee90a12b715e51b5df60a0a53154cd1c4a62b2b13695c3d8630c6ba8dd72f044ae427e4eab21eb70892ae1ea3899134ac27ea74cd159589d115a99fd454d91555c3d8622aab21ed711535e52b7063a261ea385c946195675a2e136eb12e91c242ac9998c2d3e26c8fa864d94ec323e5393148ddea314375aae1e25c4cc8cab10a48532eb2761762e4c89fcec4cc8d2e47dd6a36b855cc44dca798bac498a7758750a787c258685063538af2ad3e4ed171d6ab6ba8e6a1374347d13156226268a9d72b099559d61125d49546d794c6c8d92727e1250ca0cb50987827e6663a370b26697a76858a79a8a363c3c46c4be56f7868f746cc713f338588330c2ae37338797e6212986c9c27e67091214cd3f1b10b4fa8c27cea4ce2e2869f29d3342d3227d17338319331b51c3e46149b0a4b2313144a4b3b13284cbc939de157471df0f3c88343c92a7d1207dc9cfe6324e8b3bc458f24ea7c7b91651d0f3c9d5334111b39916639333f8f731c919fe3be17554194f0755bcbcef95ca62a48c94c9d1511544cfe13294c565f470a0a530d47a5f2b1725481fe423cd1d3210b4107fa0a66269f09998a422635f24343ac9270fe27e8e23def43a087f29c53d1cf79ac3dd6cb)))
(br 148
(br 76
(k 9 16 0x1a6b930c4b93320ed33faac8588abbd863dd361fc35c1d0b69abc628fe316362344dda5eeb71de8a8ad89d3163675b0cab83877abc27e9328ddeb7858315168dadc4dabc3acfe49aac28c9b1fea39fca1a4d5e46c49a8d6eef1155b95641d1557d4e2610769862bfe36ab22683a2a85abc46cf789a1626e2ab79599c65883b4d4e47c839fc83bfd5620ed327290c6d6e46d075787b87bc347b9a7134ad976925e30cd32add3211963ad4e226d3579561a64bc4c7bc2c77c556f39a08699d65b5453ae27470d33ad4f230a761956ff11b8391b2d2f7898368ff3985add1a3fcbf22685a0eab2265563634e0eaf0932d2a2d1e26287234fe1646cd383adde2751965192312365c9c22a7f65bdc2a596eb868cb28cd311a549a6eb8393322cf71725bb4c18a8b5fbac29d8622ca33ad5649cd33dd6f391a65bcae2607f65ae47faac83a4e75afc454b64c5074553f3f946b785a0c41d4e07f75a74f70eb898eb85a0ed35c90711e45e3eeb55848e3649c2c4590b455eecb22a8390b45a36ab14e27f0b4991b27646a322642cc54091b9190d1070711713a3bad7e48c65c343dd968dc548d9a7070cb4ba0e4b62b1305d4191b25ad38387ba369b0ee931ee69a9cda46ca7a7ef72fc2d6e9104858aab1460beab62bac2ad8ad3839070d35bc9c919562bda71b22e247535fbae16d70bf126b79f8a911f55b15d649c3bd2f1b1563157eeb898659569d0ab96b4c2a423d72d34e8ab62bae0e08fa4da6b90eb8f8feab27e4fdd6bf24e4c53f8dade16f3)
(br 70
(k 9 15 0x24ca70a761a5d3f19723051c8d862726ba8c91adda647cef0ef5b9d45b85ba9d46d78d877b1cbf18e4b8bf988c72dc8dafe7e9379c246394e7987f31cd35b877adcf3518a72d4a32560d6931364b4b2c59cadc95829aacb729e72e91de3be12f307f9df395b92b4e5963bde7694b85b9969716ef70a75bb4c539e6a3918a72fca316a5c97ecb18e47d563157ef375c4c5b8fe2dda632c4e5def3638799fc9cbbd4628c29cd75a9563dd7ee916a3dd7ecb099a8cc746d7ef30f3849ee938d73be36b7988e928c26ca39cadc5f8a326d6ef39f8e913f5391b3dd36b732c3bd6e5fa8e461255fa8c45e3e9f82ecfd7ef375c2c29d8630c4b8bf3fb2c798a77f97e0e990bfd2e1e65d32cbf3fcfeab9984ba9c53b0c4e98a0eabf4587f91f3916ae94b889b14ceab8d8156f35fa74a742c618a7489af1b518a7079a727f55b144b95653ae428c7f4fe161d4a92454eb711223d8a53ad5a62e4a332cc313a478c53faac51aa69f9132ad8a18d211226bd4d3f4eafc30e7217ecb4888f41a9dd707)
(k 9 15 0x7f31e12f30849ede6a3196424d34fc65bade6b5069bcd463cc435e6a39f8cb1a6a375ae485a263a5066babc51907147132271b09d8390744dd283236455d227425b160f2b57b0c50a5617307488a12d5e641ce928e2a3cccb2363ce1331048c6dd235d471511e21a8bc7de6eb498cb0af2fea620cd72fd471508b9750d79bac95851abe7228caf85879afc773f9a7074e84cdae23e730720e226eb41c9241e72f33a58aab16a7b89696b1343486cfd154989726d8a1e646cf71e73f8587f83a2a952566b91b425e6b51e6850f1454f74a91548ba6fa2d45197232d6a12b159599c51909246f75c98a8321644c4fe730b93874a26938a9ee910e969b5eca4ac8335c4898a24f1549aac31d723dd229b0d73cd263cd12a32eadc8d98a10677b1c28b2d52236d331c152c779cfc7989cc3596eb5c889b148f5784b885698c575c1ccb3a44784ece462a160eaf11b7f92314eff9c87b41ca3ce5e646cf7089a1af7b4aab3965aa58603f95f399a8b92e85ccccd30973b9731b7f8b947c1c41d3a41d2228e7fc56c241e72cb262839072e88fbac3f91f079cbcc17f154e93141c4da171520ef148ba556236c3226859138da6c8595634d4e46c4e52b91bdd36b90d33dd0b41d1574a543dd1b499a644d0b21689c54858bf89bdd1b4d88ac9cd320e54d138ac6d569110749cf7b494735c69a0e2a2acd314e4fe0e8b27e8aa4c971a90d24e7b9431a632dee45c34a3690ef8a8af20cef85832ca748b4e0f559caa56e75)))
(br 154
(k 8 14 0x9cc3c61a5a30de3091863cda71f1060d620c5b44a7c8745d970b2127490947c1830979c2d46bf0eb49834cbf79a8c7994641d96146cb60a7e16b91468389cc1cc13a58a1871b3a4c17b860a1c3052651c5e16af050c1e7232c388f70707f6597e3db06121395cbacc10c19ca763e1222a651ce53a2e4f13fc1c23f395cbac1f5263a91f4253ac18582851383ce4c13a58aab0f328c85b2e723ddd247c75c2d561968f9ef393a465a3eab1d22d8fe4e5d63ad0641c872727545c83aae1ea76190b1214253a539ee51c8c1471b859ee7b0a713aab8d9333f8a70f384a754707152eb5f87dbcc75afcd320e87b2c8da0ea70539a655bae3679853956d383c7c53a0e425e624683ce5970b5c834dd2a70eb798879e43f8f33983889a5c44da70774aad8a8d)
(k 9 16 0x31449ceb8f857a74a1a3e6999627d1f75ae4959064893ef11a6ff7b8559a675855bade71f0d33accb5c8970fe895bbdc34c973ad56c5968b2a563fe7333055d7672798f375c7c272c13ad56c590c4c79a862dc759a6b90b96998655a763e48c61bbc9f8ab60adc98931b7b4c495a6eb53832d729b075a3d8232c9b5cb4c4ada64d93165addee26ca9bac61936b7096c4cf3608a3cb5d650ce923ef398aad8b0f21e4fc4fd6f0f3ae3e2fcaf17e579869b027d0f44cb62609bb4906fb12ecb95addee25c2ddf661bdc7989b29d8655c3c47d56eb62c345b9279b87499651afc938cb87adde249d0f558af13f95bdc79bae1a0b92fdd7270ff538b93fd122e4ab2bd3b0f928519a665ae4ab1aeaf2dc5595e5ba7a434ab629143c4b9608eb106c14e8b90833fa1e51adc3ecce6babd125d96c2c3bcc524e62aae263bd861dea38585596e910a3859d669a7c6189b5789b5b85ba9d570f9287790687b0c41a1ed33ae5e13e9d13ebf1ee8790f27da6a70219fe4e69aac48a1e458831274bec69121b0f7b92f20c9f69add96106d30e6ef073698779d58662a9c858671d5a63ed8aab0fb28e1629d13699231ff131470b77abc9b887b4d0b13756d86699972315e45c4ea648c9b9df0b23e3592d86957135188fa5c3aabc91a3ef77dade7315))))))
(br 120
(br 148
(br 146
(k 9 17 0x2dc2de7e609d69309b136b77b810e069b14206783a2d5a57b0c1cd2a41d034790326c952d89fbcceb3fc79c1d0eab62865857b062616e3675bfc476962fcef8d855bcc1fcaf4d9de6bab4b79f8af2dd82315d70316a3bc7796c8189b79cdcf62d465a06b709b5fbcd120ad659fcb760c25260bf51b04eb07f24683b155a2b47b578658d6ef26d46c30879fc81a1ec5608798f39a9fc17c7787a66c58390f3fdd6ab4ea045b861996ad136af2ddee08b071de699d62b6ca3bc3ace6d322c8ca19233061e9badc46cf76585b559d6ff5385b91d35e7e20cd7609d7031034ad1b35e7e608ab75bfd261d62be47030cb77c3c2a6ef15ad391875d442ed568f070cb3ad4e1fcd31dd562fca723c6b57bfd3a9910740ccb3390607f65a761e1ac6524dae48c9335ccb28d6a3aca311b3adfe83a1ecb10769b1441a1e3fc7fa1eeb3f90f518f746d0721e7fbad224fc51a1f0714648a1f230651be1e40d3f7fbad3ac3538f30e619d0f0723651cce60c3c41e56879ae41cce19d82ff20ea384cbadfea712b608f311eeb1394ad1ec12da4c21e3f8f633b160e3fdd619c87b2c6b0ce32e1e7720d829d558c148cff1af030c16292353c3c699e67fa0e126d781cdd6e8d)
(br 154
(k 8 14 0x47c225237fa1e2aca714f0f7590b1df0f518959deaf1d649afc53b0d0b1b16a55a1e42c14f315594661c3eea29d0917e5ec2c618a75ec3d0a055a761e85cad1f9cb2c5191f5a82445d989d70b55bcc8c8ce6b8ef8487792b53b0c5194ecb1068f91f6594eab87828d970f099aaec52f54e57841c3d572b0cb55bce16c114e2bc24636a76186294e9f9831b55826d6acb2fc6097aa32626091a20d7aa717aaf0489e73f3d865bcc7520d82ab85ba4254b551874b154e28c2bda6659469d1d61647565a9d7a0eaaf2b64650a60a74428694e4e94690f46c95b4caa98aeb3aa9d862544a9d48d1a61d295399393052e1d28d908950eaa743b143151a4ce561fd061cc8b11a7f799220fe8d14e91254eb0b18a1d4c5c4840b140cecb3ad56720ee41a34aa8fa62a047560a755707)
(br 142
(k 9 15 0x5095a2b54e2b4c31de5395ab72f6aa6513d4c9825693f3ac7fb054e2bcf3156cb2167f8ff55ba440c24d4f0b9eb044de7e40e62608c722caf1434c9d33f1434c9d33110653b0616b713181874a873f305fe3a49f91663cc4c185ab6ca32c42d6e8916e16ea7818ab236b785cc45591b50d1f29d32eb0992254e196759a6ff9b8c3106ab1fe87b2c40d0fa38eb7fa9d3ac1aa9d45e851afcaf4987b25c3ce163aa256e2bc3be16b705fa4e061bc938588940c3cd1b448bf0b5bcc42bca72de0646e162acb779cfc5f95653bad322628118e658ff40ca1c2e7e99568a33cc4bb2c8caacb73fc1469357845ace77ade621121ec79a26cab79fc2dd22747f97aa7119234d381869997197fa4c699e635d1329e06b71135b95e286755397e10fb3a8d963a6cb0b60a541e71f44d6e12651bac7999628c755ba261622665a4cba216932dceb2273d9c8409ff0b2064c616b727e98a4d5ab5)
(br 162
(k 8 11 0x3cc2d4ad988a760b2c798ad989829196c65895b0ceb256cba18c307560b2dd214f23069aac5396cea56b0626ff2623dd3f56889cc4eb979e61ee16e273148dd3031134d897304b765847d134dadc26d5ac31e61d5d244cf360aad8a26ca58c195b0c60aac4ad82cb3ad4f0f0cb3f96e215a6254659de5ba157a1d6659fc2bd86ef2dc3ae8e9196ed33a92b081a158675cfc3ad0a8b10a5bb4d1a1568710e7504bb0ceb34d4e55a358b07)
(br 150
(k 7 11 0x83ab441d3abd10b75820eaa998385560e835e8c720d5e40d1341c47e7247de641eab0b5b9233050756a1441d321ae991ae8d608e942d7a2f4d75788124d5608db0606933dc2f52241de70b5b923196c141c3fa655a952262ac9c982b723e77ab6162dc1fd5a14356dd6274fe7779aae0e40c8f9d2608d71d644cfef383aad1ac5)
(k 9 15 0x2fc87abcb709f9824749ab45b97e21eaf2dcce418d340d0b0ef5796e53c3eaa40c41881a7ebf2dde70b053bbc9b5789b32ca75bc3eca99087dd54e136f724ca75ba34518af7b83099c8312e759653a0cb748a330cb275c3c89a161ecc1819d68353af4579562156e569824686721e41a1442d0614ecb87b057a2b4ff1065694346daf0310656c2c26ccb5b8fe2dc65cbc35d471b53c3c5583f9470b5f90b44d6ef34ca5443889306164c489b0481a1640e27692d9090ad2ddee4b983130f62dc9360c2cfe2bc47b0cab14e85ade1e182a7758d74242de724e54355d5a2dde71311f3fd565789f9829350d6e3a4cb55d5a32c5faac34d03449829fadde70b1863ad4e5790b1d2ff5585396c659370b5bc3eca2123ce1e85d6c79a368788da9e06236cb126ab236b785cc434e3e47cef8d89329e0630cab2de1ec118255baeaa7522615a79a4e4e1ff4320684a26933a9430e94d996f75e8d721ecb0cb87a06e946879c2448d970f40c90c4d6e21ecb1366597ef30b779a140ea9b5b9462dca35388965ce49b87553887cc52365ba42469b24ceaad85ad48d85fcacd73bc2dcaf2ad831381860abc5693f47cbf79aac4e5064fde656ade1626c56b0c568eb9c9d260aae1e15a226c15395f0314e3055f0b1d243d5ac3139799d22173f25d5a42d82ab11b12a48d365b8793f48cc181860a549fa1e27f4357a6c988f39f9829385adcea10a40d0f74a9c44de643d136089fc0cff1830f74aac306061366787add1ac5))))))
(br 142
(br 133
(br 82
(k 8 13 0xef10644ce4578759d8d324ca38b91355ab4a181a6c30914e4dce57a425192264fe3e86ce556b72121069d1d632c11225683d8e63faacd31368b3a855d0c89a3e8683faae86b709b77c6cee47e4e0ee63c7c378fe57c4c8dafc830898dbbd46991399ba561327f146b7272d38f8892af393ac9cb1e2626eeb1373db1c9ba7e7f112848912747f4c9dc26f0d4ca1247d3144a8d7ef307587889a2c419fde61fd7e22c7f1168793f3f9dc8d5589f11320ceab711aa7698ab49d5e0ca1dcbf3bc9b650ef5783beca715fa4c5595e194b39de715fa745793756cef5fa2546e9)
(k 9 16 0xcb3a45cbcc748bf2e5e69309f28d1279adc4eaf432ce93045cbcd3e3051a0e946cc479bac4693ac1558f332c50936e90cb46a9c60a757b3517a146468d2892ac1fcf6bd5b83fadcab2f5962e45f851a04695ba25e64255a4243cd6e65a34bd608f3182cb0af56a9c50ccb23ef3b29313acc132ea24fcc19ea4c18e7f926cb5c849a8d7e46c51927435791f0db315ba25320ee1ecc151d94102b72f662918aca04bd60984609235ea743cc995b851a04932655e8974a549c95a26c49afde64e662919397589ca4ccb2dc4996ef344ad432d6a3bc5aa2d6e22621b3949adc4fbcd8e22677add5e03faae86ad21a9c8ab15a9c8b2aac934c9b489a1adc2fd390e66998eb9868ab34e3ef30a19cc4dbcd6e50cbf559a6e99f8f314ee909b56b1c1fe868d8b9798812fdd2ab10f40cc74d97a10339236a0ae5562e445936897993314e77c3dd21e7550ee53d9440ce631d16890fe6397d32b7133638991e63a6c6678790f8db2e6215e4fab4e90a76984f67274d9536b71393a53e27cce27da6139b1a6d8ecb91844d565fbcc26c4dce58ead75819c7f65a7caf074b2cb99eaac9e912a71961fd5627da634ceb4988313ecb2fc459a6a774d942fcd313ecb5ca128c869a7cb71a6a774a558275))
(k 9 16 0xab1d28118232dd2bd10f659a630ccb778eb89d944ba1e7f8e93ce7e065aadd28c9d582465d7550a3212cb7781dd970f8ccd475840932a3608d332d7228c8f618759fe995f8879fe4f881264ee5fb04eb55c943a5466997a35d5620cef256778f392a3d862ac8cbac92bcc40dd7270e9494ef84a8d7ea50c63ac6098d262556e16e95558ff3a487b2c32d6a1ff5b6198c659d2ab4690f2d4eb2366993f48e06b70899ca12cb1094988cc0e6234c84a33039f91991891c65d6ad0c33ae1e4251981b04424ff8d8cb87ba4ea07560c3d2b10f3fe8621ec16590d3bd461d33561c6c98983131d27f860d6477ce4e987c8c519235b91960c0c9cbad7a15e51c8d1b27e8dbfc9898250cef8d95b898a1b0cb3b2c2be869b3be470f23234c93112b70b72d91b398fe75988a2d65199f89b46d2591c0d320bd2656e9ac6c226c1a5a36c31d26094a3066a46d3f5baac4c4c1a1a325ba6acb25630626294c14fdd21de92a643b9df39236608ee77a7ee96192575bfc568ab13f48ceba89234ea664a22c98a7eab5b889adc52a4b1960c0c23465af52a2869bb0ccb34cea0e246a6ec334d4a56c81aaccb8c8699875b7789323434cc332ebe5114aab92c2666a713a8784c94ac743d364ccc70c14ec3d562dc9b0e24eaac4d8529dc9b55c3de6246c709d93a470d2660ea934498231e470921260963424c14488915977c8c4e440d666ac14ec3d9648c4ad264e8ad3aa5ca50c155996ff2465291760c25a60d351ce4449332517e69bcc2d5265e89d4cb2c3048ca755614ec12329d65c3c568ab6084eaacd34c8a727c3a9329365bfdd71f))
(br 94
(br 123
(k 7 11 0x1131971f186799973528a3a474982c313ed321e21e3aa9d82cb9ac643cc5bc4d2e47c79c4e462751f4ad132268fbcd4b2d0b74d8f35f94e3cc53b0c4ade6d30916992b7993549c3a8691f49d1d66b2bb4b2d2e26c8db0cd310f26e7f4d884a6c8f6996e4b5355fbcd4b0d)
(k 9 13 0x247192cb090f35fa120d647b4c91d960f2d0c3182cb87887b2c4e41de1ec165bbe1228c5187f2e883608a31dc7f38aac20d2e5f88b28d1ec30793594247b4caa9424251935b2e0f35107519071e70d758e93044aa8c1c61af3182519e73555875c6c558a30f33baae6b070852ae0e4e5461e4759464bae5e70d698eb1190fed383cb48384fd654175a470d05cbae1a3ae1e48d1b3ac35ccc4bb4c318ce35a8e0f3565c7c48e321de8cc24183196181d5831965c3c8c8e227c759d64228c3c946c332ceb4ec1c758cb3adfe32e1f1f9a843c754bb2ca30a350e82918cb28e6aeb8689a89a9d52f1b14665a3723196eb04fcd63709075d1c74c8cea304eb2dd2341c0c0eb1b4ba4675bfc658cb9584dc6ccbad8c39f959505359882661c475a1c659735608c325e8d91b4ca7274a6c1d6863066acb9191b272cb305d70f9ea9ca08994e43a8bf3da46e924e146c18fc26ca2144090732d6e950af26c839e6a320e8fa7d0a20f473cc83a3eb74ad9484a72a520e65a868f860c25194a8ebaa91952a765a4b49cbad23139265d6246e95a8a726428d0640ceae952d044b5218392734d9609b28d0ab914a997984fd3e7993f3ac85d365868b923e839de65ce432de6e90f37496c5ca7274cac182cb878734f8609d68529506a710d9c8a33cc3d947070d328e0ecb5c8cb8489c94aa3146cb116579a65553951c1c659a651b06329d0bf4d9a62660fe7141aac57b4e0e2bcab1d6a76088d85fa2c7f99aadd211f41d3e20cfeab0b975afde646c53a4660c3cd3659d66b0b))
(br 154
(br 82
(k 9 13 0x35d0911945cf347b0c14719838f384afc24ac3878d31de0b67574a4ac38481ac738bb0c3491e232756088f3887574aae0ea707fa0e51afc5f94ec17584ec1da61d2bf799590eb3920e1d6879d583191fe86ba5571f1562add21d6c13a49d8ea35d571b8c93912235dd71b11212672f38684ea36c3156c11368fbce1e242879cd3317e1af194e556eb0eb5f9393a556f30439ad5e1d275539391ae3ac64e955b4c9092b11eeb15e6b8b838ce4e9558eb4cde6c383b140ef198d919435d23a46b2727497f1b1d29b8b845d86e9305a60449d29b618b49a4e95fc346389b6197f0979bdc5797e2fd3951851c5c4ce56ab15e62c6428d5e2bd573983821cab20c419d58b19608c51d408951a0d5e09f44a8d7f3b07f0ceaf4994613e48a9da7170c538a564652b4192220e95a2c458ee5fc6c53b4ceaab748830be3faacc721a3098a44a123dca374afde70b)
(k 9 15 0x35c32ddf0f41c87c7c65c2c618c7798c141d1f1e70b51afc35c75a0e44a12bf7994642d96b510d43d07619ee3a4c141e16af060c3e4a0718dc244f8be3b97e3fc960e1829d8f8759830f07b3ade70d2b24cc3393b5b13a710ce75c967274c1d8a2622fd1f75bcccb071ac851a74c59cc1c84b04e985aac5c94e18b2547ce95587b99632dd6a70c18d9d6ab8c8ab0c18cb2d1f0f34d8f325641b0556c53dc30dd62ac8ca56c38d9462ad96a7878d724634c51ad4c38da9cf78490f45cf319692aac69996b909f658b5519571f065ccc41bacd3558658e2ab45ce961a9c46d2b272eb34d4e125485164b88fbacce3f8339d7253cce48d87b998a743cd775c6490ba556c5838cb08787563a6c3f93163a7d96b908332d82a3196a711f799962e51917217c9f1d66762ce60e4849f9ec34d8b0774838973072568313ecb60aae168d))
(k 9 13 0x107123538e913b37a3f07629177bc6434cc32fe0e0bf5195669c1e3e3044ed172ac8fbccd307629ee3bc4ec1c20e7f4ccc43ce567785b95ed33ce0e6b0912b5322444e4fead558b72fc6979c7c6086995707256c123ef334b16172d1e6698f34988bb4d4e1328bb0c5bb4c26d8626d7e6991f5bbcdee29c5592651afc8c8a383a7274a7c5f8ab2656e831d28cab41fd6e4dc835fbce160da3acc322ed348ab423c71838ab5b8710e32d799a58b0d053c8e7a079ade26f70895ba7e759820d6ef1e71fb28798fec1224a1a268fd952b0b9688f9ee48c5cc7c5cbdd361e6bf2be1646c48d964fc8979c7c20d9620c87cc4b6f70f3b2c2d6e8510f89a0691a3646c2dde73f1972311b4d8b2ae4aba1bae3e50c579729b2268d8e2b77b8b1cfceb2428f8cb91d961675869032470f27e918d72b456d0dd6182d33adfe26c4493acb2864eaac4ebae1f1f09348c8190f91b1d366990f658cb21ec334d4e27d5e4e486a06f343c86a065b0b635996455bbde4a063ade723de064ac5ba244895a95a64899138fce6172d2362add66991b26ceb13aab878c33acab11f558eb44887aadd2ff628e92648989b87a2ec322ed340def2503aaddee0af5696e758591b0918db14d21a6871a62fe1626cc534d1f1b0bf4e616a313e6b869c7cf742e763dd1f42ceab7448a32ac9b2dc27287c4d1b61bdc2bcbf8d922418c72bd5b0b4c88daac8da8c44b4c819860eab769bdc5fa2e4392b48d0656891a3eb72063fafceb0b74c354b41)))))
(br 116
(br 123
(br 136
(k 9 13 0xfb32c4d9f66598c89997290a91fd8642ccb5f9251f7451fd6e32c8abed8e9918e12e4d93742d26cb5a89b13649ad465a957e26c4d8837d945455976321a34cfb32c9ba29c486c2d6e751236388721a9985847a9c89adc3291eb569a7c40c9bbee2a40c41bed4a40c26e7a94c2c45963a291efb5b853e629194b48e269b116254f641bed8e1371f0ea4c88f53cdc5296e2049d4fc4da61ec2652989a367d95c3ed0e6508b5b82d8da5f4d98a2644d9f6873fa044b6ca2dc9ba2a6a0fefb23e9b8ab1d86ad1a618e4b88f52ad43198eb765c3c315861067b32d8e27c9f90e3fb0c89b1d5a27e9b31ccb5a8514b54dc8c3155227d6a7b5f89498e0a23c9d4950753ca668b311160c54085b3ad153723252868b50b6389d68a975b89b8bf6288d4ec946597e3a847da58b3517e26f09468368e28f5acf44e98a07361b1427646bfb48715ad154af3)
(k 9 16 0x32c8f275370819f665a1d174793a32e1e4ac8718afba2c64819e648a1e34ccb27503a28cb16af30bf32e5679c2c2fde7039b90332cc33ce37251264185b97f2b8188f08329e76b76988dc5d8625e95a0c47cbf2693a9143d960d63fb0c1136995adc3fa8a5a64abf24a9ead5e70d10f629512745bb1412e8f256659cd6e75a288595e5bcac69a7c5bbcc32c9b5bc3e4a0833cd7e57a14618b79fc942de8a7586869c3c4ad3234ccb4384d9967dadcc31967db041b656bf3ad142dcbf959130bf9bc2c8598665bfd0634d3e32cd387c94659a634c8fa56b70a2b2e56bf272c33a8d34f92f276438ef2509b5b97f2b41c354b411e627cc70878ab0d5a44cfb15ac35790b1fe63ad4a71862457e63c646197e30cfb07b54bcd8f094684551941bec1cc937dafc419156290940a1a4dc95a1c8aa1b3b47b4c1e91b3fc8d91346dff718c85fc6e2ec32128b88720c918a9193a91945d8610699cac3aa2e915f90d51c3fe4a86cad6acb0ab8fe83848bf2d61af352cd487832d2b3ad1442d1b255b83ad15355696a21626de6bf216b70f340d36c39f89296a5384dc9532bf14e56b0c2da16b7918a72dc8d0b746c95822b48588f69996b515ac312b4d99632c4dcacb624ca716a9b85adc5784dab58644c9b5ba045697e196915b9132fccb93a662b29086afde60a592c0c46c4ed164af3030c4eb6af119a291342e521cc95c0d131124bbce1ab74d91911b4d90d53ce48684d8653fc354af361935256879e7251358487543c3f96ef386a5c79a6a43d451393acd6322272b09b4ec3c4ebce4a12bb4969a296a7543c25a7a3b9254ad2fb4bce1aa5256879e626a971338ca3d4a24b0f53b0596bd))
(br 138
(br 136
(k 8 14 0x12b13725656c50a39fe664cd5e2bcbf27d470b14e45c4ac764e94e4acd699578ad29d8629442ce6995b85095a7f274a2b1456a1ea755835d568b14a2acea8f5ab4c2d54e4d857aac55c1d064c455a9c61855b1457b4c760695a8f2ab538ab42d07371374a4f64dc9d458c51fd5707568ab1254c5569b13155c1e1e0ff4b0ab30c9b3f8699064dd7d274918e42d2a34e93310ab6290b5f892aac4e9263ab1d374f958d346c4a68ea78a55fa4c958459d66e26e52b76bc0c5b84c9fc9d638bf20663adc1c53646d26b53a8c51fcc32dc242ab2d58a3fabc5b98e2ad6b310c340d8a498c5638b223cbf2dcc73ad3e561fcc309929eab99adc99a36bf024d17374aca2a9f3355932af09d558c54cb1e3a18a9723c818839f9fc81adc40d3f3fb0c628c33fb1c1fd86518b5144654992d4a88741abd5afb)
(br 142
(k 8 14 0x9ea6ec30eacb1460a2a35283aa2f552ab3d0c63ad25271b2366584ca52af2aaabc6d2629481137578815bca43993a50a65470b07f15e459862612e57cac5484c903452458b1b6185791b1ad4e5ba648b9862556e22d564b0955b90f1fd5661698529325594e4eb4c9489b9fd022653a55c4c294a79a9a62bc99295df1b08122ea5329424a4bf252b717eabaac2d4707117528a52661ce369311752893a7532a35f89709728d02065529fd1f271466295f49c6d861d4499164b9673bd46810fe8f5b88f20451a9426651a24398739b9fd4a2ab1b499442058649c5c9593377a922764299578a31359b9fc2fcaf8598a11f4b95e3fd9d2b0ea84a2d6e17e57d866b3309accca35795f51d7f1b558569d44492d408a93aadc4d4b73a862a7502ab1615265a2bc90adc549de9d07399b142bd867faaa658efb)
(k 9 13 0xea28e2f1b2370b22612e45a9cc5a992b4cc2454e448eb1b6183fc5c8716a750feab12b4387555d4da61ae711a4236d75aa25470717e083388d3455787f2b4c32fc43a2eaf478931271717e758d88b11e5fc6d3f10649abc2867e7f55bec46d462be8b90eaf698ad28ca161824e2eaf28e162fcaf22699b147f0c515a7f55b4c5098ac31825f98634c56c2cfea383846e2e56b0c52afc49833a2ea59c89356abc46c5792f3331d8a4fc9c95b330e7633faadf6811462fcaaa724cabd2626c8b0a9ccd26af28d6e42c5f96e990ad12b0b264755bb4c5b85f8fe5acd4b70fe47b4cea28ed3216699842fe1662d4c2fe1644cfea340aac5b899abca315a48b150223669a9cb73ab0e0e16e91062aad065fb0430d5a578c55592c28a93578d342d561ae35cef44d5a9326d6e61056922937786ba4c4dd0b4194b26dae895ba8c8795a29c5593645add222dc7797e9143d469909b3bd196182b4dec30efaa91b8ca4d4e43c7f23cbf5581fc30a2d5a34c8b538d74ac45bbd375513229d2213f85a4537195b89b126d3093699312b516b75a9d60729)))
(br 98
(br 142
(k 8 12 0x45d5f1b15e2573f2bc4fe5691c9c4797e0e73f53c6d860a541cad130c189c3c27e865fa5627e271b55bfc1cc4a94e362bd1b07f4fc3e2614e2bc39a9caba384b91e45d145391e91adc6d862b423636a511b22d5256b0c4c89d46a1e0ee992728d8da9c4094aaf28a103572b695a267f968af11a7f90a1eab69c1c15b3faae0e1375bc2e4e27c9b8a9ada3c4fce6bf1de5fc2e363bc9b31c4dadc8885aebb1f44d021dc8360a0e524338fe1dce7310590fe33a051b3952aae1ef30b712e1fd82ab99828a2e55a955e6383052645adc4bb0c4488ba4d821451752abc41b1e4e25c56b1cbf17eab22e14b3d55abe36fb)
(k 9 15 0xfb0e6918958bf41c8e8b030f38d90b0af2fe172b2d2f381c942acc78da1e2374531df609b5b9570f928639565bbec7d89746d860ea9755bfe420ab8da1e2968d91b95b0c9eaae421872713f1b43e4aff08fc6e8a46d4590bed4b41055c6dfe1862355630c31d1aab7f852aadf71b8c883b4c7fa9c25cc17f93923689a7e0eab01fcea46aae0e2bd1b27e8daadf63ecc307dabd06ab7fa964335055c3de627e21e8d60aac2bc48a9cad8db0dfe11b251562449b5b94e16e8d92cfc22c5fa6d6e4f49ea6458e428d53c8c5b841a1e79a3556c1818b73cc5395ed31165684b92239c6d4e57b0c2364205f3ac868a2048d96aae0f2923644d2b24b0f13e9e8979aa7f1b5592b2572715b1b619134ad0f30ca28ab43c4d556ad96b4e0e2dcab2bcc70c74c9572d18e2d53f5593f958c72bd5b1b7d93343c20eaf1f64dadd024c507558d3465322dc9faac89a6ed33a891c654b4708d2d6ca9194a26c98aae1f2514798856adc56b0c95a1e2368eab838c331cbf132b791cb42acb79691a1064d97f2b43ce6a788d2ad6a17e55a0c4fcea2ae1e56a9e621164dadcbf15a87a9e473d8188d2d44c5570f09f558a55f96b1b14a2268d2d4a9296373529e5aad22fcb72ae7e26cab878b4a964f250ab3a85b9565f9533fa081d53e61274a9328ab1a6ad27e47da624e36a928883a7c4fa0e2369f26e7e755a92717e91a1e93da54b4516e11730a355631cbf0e645ade4629e91c0d3f3d8c334c4fcbf398fe11a7f23da610f4356c39d3e1eab83cb5e711))
(br 133
(br 142
(k 9 15 0x4f92624c44a524ea3546bf2bc949e6b726283aac28d1a5091220ca33fc5193f234eaf43f9224092623646d46bf46853cfc90c1c9eb055628ca129d7b3517e5b95e2ac5ec6e622f64627c9310f46aad83252522f53a2bccb7f84fd5e5ebbc698bd51c1c6b8cb7f8af0f651af5df5d8d8ab32cff15e5bbbc9495629cab988b73fd135d87841d32af27e838a0a7e997fadc48d3a8d9febd09398a0eab908932f43fd6e55cfd230b735d1ac184a54aa97e558ab8485949fd55fe77adc55afc2ae7e235827f9983ecff45adcbf32e4e32c123077faac4884fd1721aaafe3616ecb182ab8789fc1c20d3e53956c1699d41e6698e6539273d17a2dc51afde6890b7aa9d6121559fbcd2786820d6e5f95e9915e65af5fe11b3d17ef327aa711613256de6a35f877a8d5e891965f9d63645cf31363ccfe485192aaaca8317137ada1255642f351afc46532af1965184cc86aa8ca82bd4e91b14287d94348af3888b5387129c348e28b8691c67f0943cff3d1fe235415553d908773ce1e11a590cbaaa049f9c6129d1e614e3bbfc849fe666983bbfcbf8d84d9073d1e677879d556a5)
(br 134
(k 7 11 0xa541abc106b72fe7ef322228cd394c1c6b97e1a651cd60f1b16e65c9c2d6225e8752d65214e4d9d43a8a35fa6428d7ebd9192124e2bd3f95a462fcaf8c879a364eafc959aeaf92d642764a48e7b11091d1c5bcad06568b72fcaf6bd054b03)
(br 146
(k 8 13 0x94c3d1b24e24e3687bfc0ab28e072946855c0c949131b4c894a0443e528d07317c8981a656e2528d5a89f29c5b902a30b781aad7b31129468518a34cc0d7e40c995b82369f6594e32d3b0f10f539ae28d7f035ec8c43d462ae6a28cab1ae2fc5bb5e0628cab87ca51a35c53b2c2348111a439029d77a8c29dfeab5eb040cb51424d37986badcbf1ae2f506af818b7bcd562bc3b9434d50941aadfe2ad1b236818732caab87bfd4e1af031964257ef31e71b132ff13599a364ae0620684a36bf79aad26146af09abce1220c5fcac5b8835fbce073717a244f35f8ef57c6c46d962bd26ff44881a1e519941646543a2e43d5649d1b122998f351c0d7e3bd5f5915e5590f35e07410bf4c881cad0f5590379c453aa5)
(k 9 13 0x2bd3246ca457c444ea5229e464089f29c4fb2dfebd20687a422367fa7c2dc8dc8e067fa9c818f648582ab5e90f15653c8652053936792367eb7206bf889d415665bfc7fc257a948750ff53a341564f93675156a79f9ec26c9f3ac8e22b50757787348e063fe1e13a55c0c4c9571bac8ab057a0c8b28bfc1d5563be3622c9332cab7fd06421d451c7c45cf34e9173ce6e27d0f1de65c5cf38d91946d1f55d66122dcbf0cb7fa1c4de0632dfe9915910f46d94b59faac9b85aafe36f388a943cd4a20eab156a52f4122bfba9d4529e7118d90714ec108d51afcbd2bc2c66ba76a51d5de2fde71b19627c8357bfc7d8145e68d1d6624fc8f97e44cfef32668dbfc3ed06af52865a26f3608aba0c286971309f2fd1669a9c3f89f2fd1617c7f699d60eab908af1a62f493bcd4634ca3419172055f371ae26ea35f839a6ccb24ca3126af77c6c20d5e14a60a1d2646d96ff03f9d67e2bc45a9c56913799fc1068b7f8fe7552865a267f29c234fe7560aae1335))))
(br 83
(k 9 15 0x11334c5e8bd1d53d9a8bd2945e94b3d8ec6c4e8992f63621a94a3a4cc9723e4f97e739ac6d56090aae6b3321a948ad11f90929399d66a8ec6d862730d4448d888ab4a791e484fe752431f55cd51d10f5583a91b1d8dca5a70709723a9aa2e66878839cc2d4ee9713383935ada2cad8389ce873f8d889d2caf4243591d3d9560c71d23a7523abd12eab84ccc4c912468634fc8ca524fe3a44e42973a95a27f1d4a5231b618c117a3a893236528b24694c3d96ff14a5e90f13aad156758889d35d0f21e3fdaebd4464a1d41d63643e4b232323fe4224719435065684ea6c4d8c1a1aae1e2d4c11a48dc8491c650d6b89da1b1948c55c3c8d9238c92386b5eb2a51564d8a3c843be767f8af305314fe8f1909d4dc8d0626c8c8a530531a1aae1e27eb73fc9fa6246e469b6baf42d51a3a88b26d4a50c528eb193d8b515aa55591b14a5aaae6252c30d5a6bc6e47119e84697a832b49f8b7909d49f8b734e46b50ea1d56a1d4b5918d31d4b583c3446c7fc8d1a48d062469fa6cab87834d1ab516f3f48cc16bc945693141c6997f234c88543d7a46d3f1df231166996b073ad165303)
(k 9 15 0x21af31963be360469d55656c6d82ff24a4956e5595a5a828cab46c958303086c3de623ac77d90717e27f0d5bbcc9a8c78ebed46109529fc5b88e9d552970fb5bb1c212fb8e8fb46de6a36192123afb24e8dbfc1fd3327d0f5e9373fcc78ec25964a45b94b0d4249ac1da63fc69c350900eb3588c6df646dfe3ce1a84a5c65a362231b7da13310f39390d6982b47588bec659214453549556ff21a2fe22f38d9110ea8b9571d84a9449c0eaab9ac6dfe2329ea943a87593c75f6c149c7c819fe246fb8c8bf2b27d8d32ad030bf7dd068b1921e2fde7090f3848ab2bc79afe072552883d949e9033eeaa1f741a2c65090c17f9234ad0f35e061965597f0943de7255e854bcc7dabc3cccb3ed8e5fc8cb28fb3ce8a970aba2c1c1528caad064ac514ca46bcd7ea58882f54acb2ca2fcabaa877afe4a1debf528ef14a63956cb8792332cbf88bcc44d524fe86ff0af2f4ab4b854b1cbf918bd2fc5f8fe7faad8223cef1fe3faac518febf1deaf52bee3a056d1632fb1364995a28ccb34d825f83ab050755c7426ccb2b49faad2e83c446b90f48c4fb0497658f332c43de6c10ff075588dd0cacc649290265b0546bd0a3136976587f559410cb7dab3191197da133d1ff25156659a71d60841ce679c6c7d92179a8d7ea58f84fd565f982f31235e8bd6086ba26971258db0556ff156494895797e1254d946bf91892a3424aa346afc92aad830315e2fc4757e8d2f5462bda62664a8bf2bc7f8187f799a7550ea206758c9a74555c1e529d))))))
(br 132
(br 142
(br 138
(k 8 14 0xd332c4d5866985a946b7274a4aaaa708f5b955525567f81c1c4f672272a369824e4e94a2f550bdb0cf59641e0628c6394f99b2e161ae23cd7abcf4698a75183c96a8f285274926e20666206999d56e45c9ba66755293d22e254ad23ceb3749d5636ef1465f91b305263bd869d8cb08da8d02c303bd6a49c6cd22b49514649ad502b73182b526cb1559987791e8dccd26af0fec30fe2375599adc1de65ccc4dc0d6e2b4b72668db2d26b53a851997613057a28c8f2667f13a46d264ccfe8b267035593b11e569967528e9b8eac3276449553aadc106a332d3a2dccb3faad8efb)
(k 9 16 0x5aa7ef323617e6b8fe5b9373f798d70ab46d0c4dcfe07250d32ab1b0eacb0a35f8975c95af3adbbc659e64fdde08da8d7e40d5646d3750d8755838126a3819e73f206c1103468c377c1e4a17ec11561967b0bf46c8c30d1e6597ea5798918799ac8f52982bf0bd60b5e072505eb2d2e32cc33d8c328c30cf6f39f88da8c6186b5fbcc478bd3b8f61c4d6cb52bbc558ab2f596448bd9183d9ff55609114e488a87650ca3cddf6117e65cf43fd56658af3be3679d554afb99a7461824d726196a43d335ea245ea1e9987563a9463bfd962943aa66c1698196c149c9c659573313752986498c62de76275565ea8c6587591b1df71f11f465828381c4e63fd0e7e03d91e7fada3f330b6ada0f1b6199614a83b4c2b52635d1a5e8a569c6dde0e21d4b52955a888a3151595567192cfc11e51a34b792c8c698accce32c105bceeaa2ae870781a9c4f877b1d260934f637173ed4643c8da8c28e76c77983aadcad47c4a4bd286aa9d56e28c49b1c1d6aa44adde6ef9f8cb47cfb10392af64632c3ecc75691f5b8ef659d463856c4ed5636ef518a365c5c3bcfb5b851bbc41bfd96bd0c232d3a4fcad18ecb8c8c78f8a72b525818a322cc77daac4d9964cd1b40cc75f8224e61ad02b707f28d3abf0a19ba86c777877b1df6f3528d315d3ac644697a558bf126d781c94b3857a949545bed830b))
(br 154
(br 121
(k 8 15 0x4d946b92d451afc7791b899ec9f9de97226c1092a351221ecb44cef4b90f186ef6091b43c43e4a8991346dde570ab87a0cf62fc28eb6c313f3fa1eab838cb06b2f64652afcd71254692e3d88117e8d608cb25c7b3051b4957a46d2552bbc2ad2e11ac73d97afb1865f9962fc7f5584bb0c1fceaab18655a36da2ac4692e47b0cf62e43fdbd255ec1e669d1f6146b92fc879d45f8bf559fc4a95a3a91ac798863ad47791a4fae428cc7928a34951abf17e2e53ebd448cb236bf0fe5faac286ef49666c75285194b3fc4c22e366597e51bbd830b03fcdd862d4bd295964a5375f8890f25a9ec5aa958e2fc618b55fa0443c7f6197e9d08d44b1e262d45f8bf32d6a8117e24a89a6d1232d2ebd2266597e30cbf41a961af7)
(br 123
(k 7 11 0x408a563ab42fcf61eca531d5a233432fd830b07b89887a9c87c4d824dc4dd0c16ca16094a4a4f71356b0c27e2613ebd47840c5ca70f652cdc94a1b135684fa0c47a9c4fc4d82d318e294c30c31ed4ac756bec7f927af94354eae9988ba263aa958e0ea58c54970ea40b044d9164be1a7f98ea5568bd1633114e0c69d23c4793aa15eb0446506465fe25c8f2267720e1a63a961ecb)
(br 125
(k 8 13 0x17e8d0837fa943fe0e2b4f6ab2f448dfe63956658c331e8e18f4712e5e9077fccd061571b04b95f3355c1c838ab4ba8dae266c72ac4b98eff56ac49f863956a55687f49cc76583a93f559ee230b0ab156a36b87f2fcc3038aae66d7838478c741aac14f38ccd56d788846c935a87b23e66af30c25e664cd5e41cfe0ff3347aac8da66cb0811f69e4fe1a27eab8da8c112a533865ad4eac79c8870d2ab126751568114631cab4bac43f8c721cab968ab49a955b15)
(k 9 15 0x13fa1a9cbf35c2955a608bf14e3064b4335c08b1cd1b5599c1e36ab26629e6e5f856ccd4b14a60aae864cc43e86a72fe360c63a8d656c94d55162435555ccc23d553a8a756c6e0ec310b418ad1ed1b2ac97092c2d3ec16b8c11567f0d645956b183b4c34d1b43e5243c52ab4918a169a7c69a0e1646d0f13e498833061e27da610ea563c2c6998f158c887a9456a7315868a727cd383b2c2c54e5e8a1ab75f15b57c5cbd35e662f46bac4ad95a9394849ab4ad8d69f08116a289f562d78a831e2aad041af53a2f5726388ad7c4eaf6362f445672569156bac48da4e52a3898bd29687a742b42855f39a5ca4c720e07594a9c41a758218e7f87594a2c4e6527b56ccd861ae0bd89a06724bd5a1fc3fa8d8214251ce4ad8389f16a56a4e37151079488d29636a711625c932b69f8d88ace50720eb921e4f831d6d156bc6d461428da941d636971170756ac5a643c69a945698227d0f528145821ae0f3907b60a0f0f5e89f13e6391b69a944387f4fc1d63330ea5e8ad4983fc3c10f3351c1d632905d8d93360827666bd2668dac6722533346d5b15658a516a4fa4c3d94aad30492a866393715b57c6e2e16260ce4ad94846d398aabd7aa322a24c9f8d85ca7e1e2958e04f90e9d31e2ab129452982bd51b2e16ef))))
(br 136
(k 9 15 0x26225e3e7912e1ed7211f034fd6e2ac8fae5828d1310b71aed399a1e973c8c3216698d34bac5422e45c94f3f1727b2267da5cc1081ae66260dd51a8514227c85aacb73a87badc5bcfc81a7e7b18653a5c27e161e6b730deec146a54699f62b447b5e061e6d70ff55bee7e053b5e07313d9133cc3de86fb4bad47b91b798cb1968bb4c65bfe3e1d4ab3cc2ae7eff7da9428652c1c31cbf79bed3a34cb52267da5c1f73731de6a55889398f131565f95e2b4ab0fe5f87b63bce7efb85863a945a94aad4e44f97e63bcc14aad43bedef2d026e52c334dee858859a6f74f8c141c4993a21dee1b5624510e4fd56275293d845ac60e5d10b4f556a55690b10ba1b2c26d86698b1304a565bde1e12658b4c58860d0c5fa1e17036b8bf4fc5f8fe18ebf26e51d8e7f52c2c4d826e7ec32dcda19663ab4b53d830cdc30b1d4af70f6838c311e8583fbdcc70cb33a1afd4a9d055b5c9b9f8b71293fb4e0e09f23eb33731d4ab179c944f8d31363fcab53c2c698ab418ab538a54dc0ccb568c30b79cb2c16b393a83ad255a4fb4e3e156156ad20d6f03139a9903a382d4eb391397fab696d383815733a4b4c538ea4fd3105d1d537374990b2529b58c0dae31c47adc2945d3f87f63aac3f91e23d8e4cd3d16b315b9d4498c62bcc7438930a39f9fd5627ea316e55ccc54b1d062663faac99abcb7152c70935b8715589724d96478ab31d36b53ace42a6a7e14eab688716e639d45ba16ab9883fa662accb5a9d67a14a872a6a7a7eab96ab426ca35883fc5111e755bccd260ea5bccd3f55b5df715)
(br 148
(br 146
(k 9 14 0x28cad284798a1a6765aa8659463dbbd429d10f2b483bccfeab0952469b7ba1622420cd74ac2eaa2ac85912a35aadc7791315f0b16f034189b3bc5b8af859de6d0b55b9de7b3055a16e4d88aadcc185c0dae0fe5b83fa857e77cc41fd365b9df3f79a4c51996458a7428b741828d42328cb4ea0c32ab45b91e46d0351b5e2a08335de677a8c56a4c9b12635d564d840d56ad0fe77bce6e156ad11577a8cf385a84da197371de870854195a8b1de8f156658cb77845cdc91a1da6a10cb77a760e146652d4a10ba32c5b42d0a32a0c3bd964d8a385c3c4785d3f8a3278c328cca25e77a8c9b24da6f344ac469942274892d41decb34ccea19c8b51a64da84285df591de6787853a549d2d45593669a85aebd11e7b9de2ae0e0ab99b0c7bc4c7fa0ed317e6394e49c0c207555b9470b41877a36c334c9b2ac77c2e1e34c5b982ef0bf5189b588c18594e2dc5bcfc518bf85b0527036b83db1c859363dafca7a7e83aac4d89b2ac83cdd624fd074ed1c69823daeb15198e18e51a757f230f75f8a32ad8eb718e31d4f0e63f98e4dd0b51afc99a36ef9883d9eebf3bc9b0dad79fa4de68d)
(k 9 13 0xbd65c3c51824a256ed70ab2dd1af30efaa97a42c5f96ef710b6b8a379a4d1ac12b4126efaa942097aabbc25dde69bcd625e8b713f5b9828322646cb777c3c5f8b1126b777bcd1a851ae5b9967986badccb1565956ef3288f308598a7eb70ef5b956c14691f1962dccb988c329d82efaa9d4216a75ba3e1ae56c0e2679ad448cc11623056e2352a5abce261967990a891a62f59679a5c5189528e1630d3ac177843cf377828d7e619568daaa74658d332d0a28cd32accb5aac60f2d1a65b94b659e634d0332c69c1c4996e1a70732d62f3032d6e69ac5e765428d340c4eb2c43eb691bcc21ef321ecb34d620b753c0cd332ceb07aa8286a735e0689adc4984d87ba1c0cd33aab42ae0669c1c21e977ba0ecb13f498ada7e933a86d11f5b44ccb16e65c1d62f35ac348d89b9066badc4bda681ab43a95a13b3b4e4939a6ad7fb2e1a2b43fce446dae1564996e5d16a7556c0e2632c16e5db6ac260d1c236b15196e28d82d7049d85552e84cd97553aab469863b2cb7142aaa8e162b4b71425e841cb4a140a8e273977855c0c2ae8e32cc37faa42731b5193328c8b61996ef0ada9a9e46ccbb1899b0c4195b03206ab32e6eb7081174819d66ea8933a78b7a98b71567f08b4188b56ac496af45aaaa75a3b4e0f15))
(br 94
(k 9 15 0x4e4f71e632c85588cb3cdee0b525512b7246cb112f312ac185cb42ac9b28c8f79855986ff137a39fe29c9f23e46b11de295e623dfe91a766617e4dbcc6985fa75e73b14e359361365bbccd347c8dee32cf311331304418cb878f74f9af2385c9427cd799a5a4cd234c52db084f9af2d60885a4632dfe9f246d7928c332c4b01ccfa9b5b8d3478448faff65d4ca39cc5487a7243cd30d781a9c7dbdc47e730b5b91f1ff0f2167fce596226ab3dca394a9d17e558ab5b94b0b7987ba1727051bbd1b1f6094321eef13b1f0c32acd38399679ac48999679bdc2ad395b877ce59614aab798fb13aef60c2e5a3cc4f5963dde67510f35e5e47e0e1ef0f658d325af779a161a28cd732c3fe6698a5a32dde69c1c1ae9596b047f9533fc659470b77ce62a1970f35c3dd3f3b09b34def2308b6188b4eda655891ce50f65bfc468a53f8a57784d869c1d574713f235888f28f0d0f652a75eef30295469d778cb7b84f96e8917e55a95e627c91b5c539aec114387b2dff0b92d9441d6232cfb8f879b2dee3cc23de652ce47d9e68523e46d2a29c65bdd4ac19e865a14a747c25d9625ecb79bde1a21ecb162d346d030fe14707779231a70758bcc10f4d93e8f6990f658d32fccb10fada469b79bde4b59)
(k 9 16 0x1252066193b45c8ba7d0f65bbc2ae0646c92c0e7aa711b6993b45d962b5f71f26e93a3e3be36304cb43856bbe2e3ed560c765bbc2acc72be72fb968832b5031de872ae4b0b15a31cad43d961a665a1d3b197179e93b1a6ad049c5d5a4ee1ecb868818c1699968719627cad69cee4af701ed861ad833d77824e6547b0ca18b7a366b77afe4a26f2d25afb1de5b8d36590346d7e3bc99afd8f258585ab2d3926e56d9641cb46196e30cb72d5964345acdc1ee6f335f842cf6bf32d8f257bbcc6592f32e3e35c18e8752ab42de664fe16f37d84ce6f5526ea58391b3cc7d9968d9e63ed1b2acf39f8fb3cd2eb5047ab5de7d9178d845e6e8dbbde6a59e88da0f471a6f31e64b51f83851d1cf3aaa1446e7e91838a5c4dcfd2379ad46593e3ec7bb2d063ed5a1a75b09b36cdd071a6831eecb79a961a32c6590d6998ef309b98f0b4389f2b67632c619966534de6a509d23d362bc8f8189b13e47adc4fb4de72319655a7643c5b9df33156d379c1e4a40c35df648e4a1f73943c435f6d797a8c6b88b26cea1d50334dfe1d6464548ab5c979d5f617286a6d0310d8989f8fb4c9c93645506fb9dadc16e3ac34d7818418ea8b6189cbfc4e5fe8b698c303fe66b78aa0c43546d77d92d455251c469bfd570709f43e6209f3be4e8fa1f5b52a2a839151d50f97a4649ca1a4622a7f31cd39da7c9ea4b0f12392a2b397fb2c55913638a52ac93a26b99e89f11252a46c71ae32cc7528ab838c791dbe4a10aa3cb435d07a3c846987bb2cd3528eb2f16f2312f528839fcb726e8f2586bcecab1))))))
(br 123
(br 136
(k 9 16 0x2fc5b90b5fa4c9b9318593116a57cdcb98192989a6c4d97eeb18e24d5d5a927758b72d45ac9ed2265192e68acb16e0caa563844d8e9b8589312689adc52b1df62c49716e24d8ea565858a5c62a95a61969326449ae422c8f21d9610ecb69ac5d7390ea5095731c6596e6d589521865b97f451f6859fcc74ca7e44c0fe996192d5bbed2e28a3149db4c64a90cbb48fb42e327518655c7f5b90b5fa654a32c24e96a64a952afdd630cd332c2dd4a2dd8a294fe25ea5a298efb26a628b72bc5b9fd4b0b1726194332c8f58bae728312663a067d83fbed860fe9b29da611e5b2d426475659fcc70fb26ca732e5e44ca70eacb3f8d3479b4899136389b44d1b61913699965f98844d6efb15324cea4cb2c3a8da89b4d2e26c8b30cd312634e2e692d23690330cd332e8a63c6422cc730d8a995291320c7f89721c938fb2c47cea26c938bb4c5391f438a1c9532c375ab41fcf62a54a2d487262998593747d0b1529cc4da6136479074310620d331316a44c83568f647b4c1d46323c7bb8850d069d262754cafdd69f07f2dc8fb4d3630c92afcf6136548fec3226c7226b711ecb14531c791fd321327f50952bf9884fc4c0b1a2ce6b71f4b92517f2d0499684fcfe1fcbf628bf4ec944e83fc4c3dafd8b2db4a645b865a298e44d1f3fce49aa622d45f9fc3d996c796aa54a13f5b0359069f89b1c4bb0c8b852ce63ecb05ca7d365493f2941d4f69985afdd6f3)
(br 148
(k 9 14 0x34c95a26f317a2b4b73a9133cd6acb18643e4a162d3125a5b0d5a21e34e565b24b0b5b8b10a94c89358b1cc329e87adc1d4855c952508852a2a5c9532bf799510812c5428cdd458cd47995a87c9421e51b28a92c66a750b75690f588933aad59731186162d3206a1b0d5a10a5acad395b84dac441b1cc313624a9b4cafc1328541936b779cfc42c97c0c89b0d3240c4998f13162d313629f4b53a26c3568d340c2d9a72b44c2aea9c4d4f9cc2d6e1cc8b1fc9d15a7d27695aa68321e4e8593e922bd12ba5969a98b12a45b9622fd6351d5375ab94728f2bb084dac441aa67208ba5aa769464b5569d49582d27f89d5c95aff511aa4e51c85a5616e5eb7a9a65971508330cbf29d3209d5c89cb0d522156a7507f5094e2445c96a7512b3d8c70f4daf49587fcad0629c8f878651167526a850ca4289b3a9fe72b128ea1a7248aca3a94b13654d5d470bf54d4d278a85c9fe4a99658990bf3aaa442932b9196b50d34284d91ecb5aac5e6eb)
(br 94
(k 8 12 0x2dccb0cb4bbcc34cb732d2e572bc29d6e16e976595e7904fcd44fc94b779861c6c6197ef3136b72b84dc6c87add5e891a634d2e1254dbcc215254db2dd6b9186454a56596e2dd133ad3e26cc310b52b2c65add22136eb30ccb2dde69925e27c910918aa6c87922c38d8971332b0994790a4bc3c1454ea95154ca459719115282b7899d625c45abea5798a711b3ad4e4d9229904592e264fea54dbcd8612e4795b494b90eb8fd7d36f32dda643d69282b48ca3ad143acd4619a679877879220b69d3cc35a4532a50ea4890f16e914cc5434c7f4b85c91faf9d4a3a6a7f4d8751353ad7c879fe9953bad9739)
(br 88
(k 9 14 0x95a1ecb10f54cbc548795cbcc54cd44792530d3220c97a36c325ed35687dcec4d9064cc2d6e25a4be56830fe3cab43cc3d960b731e568304b6296e8f18a92a6c1e50a52b2de7590ea4f91e2567d9872f06f3ac6d322267d92585a0c859a69f1314fe763a8c5495454ccac4ac83698b94dc3d6e25e992e52b22a514a53ae56831060fe9b23c83549723ad154cc3d9623c75b2c4b8b723c9b1d6cb3c8c32dd122d4c55492c4da3e2268b26d864fd8e1e4a9659dc12ed312eb7428891366d92ae5e74121630d5a758fb9790324c1d56e569154ca6c87b0ceb8d8754d4959068795aa510e20d0fa0c5428b2ba090f2b66aeb65c641a69f1a665a0cf3928d330cf31e67dadd8a43c699e7454b8b706d31536f39f8c334c8323c44c967dadc3a84941b2d4a30cd33ec8f1a68584b42e267dadc0de993a8fb41b2e2a0a720d869923cf308f9bcea137379d62a1d48352b2dd61723ed12c7186659a70f1e7451e63ccd332d0b98c94106c77d98625da6186639dde6c50c332cd342869986ad3cd8aeb15a3ec69ced6e1166d25e83106a965863865659dde6a5ac8eb23c0eb153ad8617c8312f1329ceb69ab43e89b23cea28a87a0d4a1d44993653d7ca1a568375b2e6b39)
(k 9 15 0x3cd391a625d96b50eb9c9961d73961ab444cfb30e72af1722465e799310be3590f41a5d6e3cc2e5962dc75ae5e72b05cbcdd71f2d32f3a85ca6cb718617e9b32c12637a6d96eb5c95e197311f665a5d6e75a2826ed275c3c4193e1fde6bf186af2a24e863bcc4f9e69b4484f9e75118e890c685a75d6b92623cc8342d12b79288312f41893152ff53b0c51d962449f8dafc44cfb9ca5e8793eaf10b32d133ee7226c8993b47ea6cb3ed2244d0b272fb4193e30c55e26cb87ade2a26c8313641b0c8d854cc420d52eb79afc3acff61a9c31e2625e837d9391f69143d8646c63a25e6b762a640febf7995222e43ab4f332c4b91663944479153155a20d9679a867224cc31d64188b45d8669ab4186752b95721d064e6becb8c88f216b712562885add06f310b20d6e79996a90fe7d8838198643d2f658a8a848798f2d1865b92b42d7e65da5e69915e16995bed6e2b4112839dadda62647d8fb8dc5d8647c4ca2f3d11761a75960ee65b1c3147f2753627596c32d20ff0b9eadde7391865b92b22e87d0d9626636106cb22e4cb0cd397c66b234c9c85f9875f216af448619d63240d171d51f1b0fb5789311b49a44835f92f14e3b92e5f8a748c6d86991a627c97a4a112fb9ca0ca20e319106a911b619a630c837da17393a885a6c48a1ec31397da0d32b713a21c9c87334cc324e2e43d7c24d7e5b86b1528c9dd8699488712be3692436a44b08e2a908ca4d7e51d0f61a645b9711b587393a90f0a995adc2a656bf41b2e82a5)))))
(br 121
(br 98
(k 9 15 0xab2a430d5a55ca45696a54c4491a0e44ac45a5359c88f1fe22a511f23e9f5584d91f3722252c7d6e2acaba7dae4fc9bcc454c457e4fcc313747adc52a7ed74582ac4da4e7e7702dd6d1f4d891225ae9f23a8891152a3da6162529ac5fa26931628894b4742c4f8529ed1f5b63c6c4c8ab98e792a423d8f59588a92a299217258e83d91ea1116a505f906c796885cc52528f2db4a64262c74797ea98886998f2f2fc4dd6e6397f2316e55c1c6197e5b8ab156bf2deae35cbf136c321642d36b70a936aaed22ac3aa6d6b3f94c0c44cfea388eaac69a6eb623ea523e14aab34eb71d9c8d330cab15217d3244a6e8230c69a6c98a0eab94c3c95a3e5296227e1de8256a64a511e4e4833fac5ae44c89a4c15138d7e560dea9294ada52b10a52c6a28da4e6e8f639374ac549628708f87f9bd05295891d4d54a8f6191d2c4a92d209f3f43cee991ae8f91e23d1f1692e87f1dd5a43d1f47a044788f8fac4f223e71548d71fc8f22687da44de7e87a3e774cd041063bcdc9ea8eadb5d079f83bd1d5b8787f27a8f1de3f390774081fd36a92743ba84ba13a4597c7f25a8787f22c9d9f9dd32139b1ab73750d4b47ca55613a5482eaa49d94aaca515624685d04968ab9fca6d223f4127f293ba657eeb)
(br 133
(k 8 14 0x2950715741a7c29489adac71f23e2de0e28cbd11152add073f17e98a0e17ea56391f698a512b3ed8e9920e519365585bc1da6132fb639c45b8bf518b741da6830eaaa96ab99fc845593e24c9b1a689099aca963e2629f6b93f5fc6c6b931a79112641fd3244c944c90a2264a51d3c98a4a0fe44d65119ba957e094cdc41cacfe2faac4189597d36b716a245564193720cfe4a4b920d46bf9fc0c3f87f838bd2c41beb66b8f93e47c4b6829caae2e696494832e6769f6b94326b5709f1fd3626a83091265293a97c7f83cfc278871de7e2c4ff1f5582b4d69f6393f27f1d4442e849622949753a0a92e6224fe525d3aaac4489f26ca327572bd10642a4a2a622a5089276829489d8893b50c4ecdd4713b119295528e88aab413a9434ed3f25b1152a657eeb)
(br 88
(k 9 16 0xeb222752d4a5246888d732d6a15f88ce54a9b10f1d6624467e528a5759fc45a7e4fe064b44d996798796f43c4deb33f8dadc95a6e6b90f658491c46ba15120eb9b99641d649f83fbad17afc46722233f4bd0f1d572d309cc3d1e4b88f6390f40ceb27e95a0e41c61cae0641ccb243134add7513f82961e770a58da1e8f11e87a5c296064852b759fd3623c5d2d4478933888f65906a5243650ab3eceb28d06659234789fa1eab0eb3fa6c75b2cea23ccb5ad044185ac8452cb4fe46d1f1154820cff2b0d79fc6c41e5a4591b1732b25645c1e7f2126290a3612f411e5362627965c3d6f4717226d4615665aa456d5665d641dc9b2265a91a7f41878a5172971121d52e52aa41366d28e7e5292eb78d865941a89fc0f2b5ac92b888b90cba29e4448f2b5a0a6c9c88f28e82505452363cce622a97593b0b528d0fad8b94b86b1fd4a2e5d68393b90d644d89b1366d25a87d6d1256d2e9184992e32d3e852d5d7410ada5e8a4fe421733f1525cd1457d41adce5d71169c7c30cab32dd644ccb41c20cd79fa0f030ba3abaea243c87955759d4919d69fad53610647bac3ad967503ea1c7f6b91e65ad55216b3f11e22c9b9fc0c4d9969fc3d6e41d2143c9bbac2de428785d759d43b90625a8b27eeb839968513f41cfe53e1f25146509964dad5a729)
(k 8 12 0x87ab4b909b819d6bf16588a6a26cd30cb879d73540875aa5353ab0c928ea9a854a6a89c3d2e21ed31fe0e1fd0f09f974993fafdd6ab12b9f869cbc0eab7958b726d6b3f9092f2fc5f96e2dd0a2ac9b34cb7928b6a6d6b3f8189ba3c31e566bcfdd69315626d7226d461560b94f97a97295969d8785b93a971522fd26a50995285196e99a08bf146c39aa263630c5ca0e91af4a516a54a522e4cb4b8a94e54a930b54085b947075284b92c909ac92ab65ca6d7a896984c96aa30715ea6c2954644d252e536bf09b5eb4c5494ac320e4c8991434cd657a2045591225c9b5caf4518aba187754a668215699282a2a6aa9132b98882e932ab94a7469a5a07954b2ca088f8888f94b4d6a0eaa913f5593f6bcd49c93f9493f27f5b272a2d7e22d35ca4dd71f))))
(br 129
(br 148
(k 9 15 0x1364190d2d2bc24e1629c36a0e573f0832e51e7f86f3fd8e5b95e08751274ff2bd4e16ab907f5b8af62a0cb495115769368755aa9e7ead0baadc5bad4c545895a4c29e565aadda614e9b23abf05aa6d722dd06264b753cae7e28e9b147898a958656b712b5f857ac6754d90626d2b51e2626ca353a6418a698ed2b1a634caf22d6e832aa9b9b8af34cb717c9b8987516f651a75553ab62b2f1696296a1d4266d2c52d5161ec8f4bda60af2dcda3f969b2cacb28ad1524ca9ed2750f60fe7b1362acb7419ae2854e6db4b142b4b70b94d92b50d4e7b3a89b6bad67e27f2b35cb517e15e9b5b8af3d94b4b51ec59185f943464755396b2b16ad775c444bd37459a62a269cdd2f5693b099459a7376ba1e15e831368594ead0af43eb32b146d716e2dd062de566bafe462fc9309d22d515892b4dd2f49ab4289265fa644da16a30a3a8883448834c89ba168b48ade2a26e7fa64a317e7f8ff9ba2c5f8bf23cd79b93750dfe87a75d64ed0f1465b951a1c742fcfe106991362fab52650c7b264a1ab54e5bcac4c8933d89b518992456ed79fc941ad47618b127496aa27f1ae761fc5bd1c2a27f5797e5bced160a91fcc54cafca3b0dd62dd470d6a38593fa742b516478eb43c7f4cb1457a1e1fd322a27f568a3cb55147ac5561ac9f93fa393fa893f69cac2d5622c4b79da2c43eb25f93fa1aac9f8b1a8a3254847aacb128e9962bad4f07)
(k 9 14 0x24d195688948d3f5b9d415e9b46e469913f48e3648c1e45942933315baf48c89fcc521465324655a34e5e5649915a6bc6636a516a215322d5190a95a8a3ad7458ccfc26d6f23232eb3a826e8a75c654b1121e6b90f35cda2566bc44ea43cd75a853cbc8ca562d5af119f8752d646282752d457daf117586badcad1af115285b9e4a53ac22c9b2f43aa66832f1ae95a460eb4152c6c22d6e90841d1633070eb22c9b3a8d71d6754c83a96b0714eeb55c468eb11ae38a4a2fca724a4865e831478ca448cb5d3241c1e5333113228eb74184dcec996bd65622a44796f5914724c75a0ea756c643acc7286a222e422dc989d6a741e32998e82acf6a9464248b63fa42990a73a8755487f16d33310a93a906539332314e52841cfd0755841d145094a26e6d558eb698c82bd26750833d91eab5488b16e539242ac9e45c844594235c83969fc4c55641b1d334788b141333154847b4c4c512b707f29d6e9926e53a0f195e89dab46996e8315a4ca6c26e1f130bd5b9522dc58ef69b4ca9c2662614e99488b11369344c579524ca26a7568a728daf1b0a7879ae13653ab44dc3d3325a0c542be4215ea5099accfe564c498cfe3a46416b315c9313ad4f1d56857cdc57a9c455328eafc2943daf49957b5e362566bd64acac51d141959ae2dc75a3aa35caf4115a0afd0613653d055a3ad318e95914f112ffb4d065648d313adae999283da942e6629307fa9ca52a5164dadc528f65687b6ba1c5287b1163da965626d312942754e1fcaf4d9ecea3143d947313ac2dca38c8b728d52a54185aacab956aac22c5f95e5a67e9b958559693c9d6a7256bf3a89b29d5a314a51417fadca1a7e4fca595afd062bd3117e57a94eb6ba66230b))
(br 125
(k 9 14 0xb7444cb07f568af2728b5b8bd51851c8c4e516a565c9c26a52a8d5a22618eb6a36bc6c9c87f3fd5a1fead5589fc451b6b88f15a9cd7cff65bac5a93930cb732cfe1073932d8e4649ace54635c5ba2c972d483a7e1568f4fdaea311e91a7ec78d8839965f1ae6f3fca192d8893944546839274b5967f75d1c4e54a4760e8884992e30cd73fcfcc74c83fb0c8b23a97858a5c63897a775b57a9672ad045a96b2117194e63ab79393f16e559624cd442bce2899ac6396e25d861cc8b18e995f861cfd57470912b67e931565b9ae638932f8ab1ac56a3a9357d6e361866383daacc33fce4618935597f1b09c9fd5626a8725d870775b1425641a4711286a5c1d5e4ed2363814b5955947070b2ae4ea0f651aad07119f88324ca52dc4d51d4494aa3091518fecb93c2c91a8e4d64e232bd1d69f8eb8ccd60e093549470af23d5b5b57e33351d6639521b4eb31d32112a5464994884cabc8f56858a8daf418d88dadcad0c37598e8311363a3675075659cc4598e9f8932a5175791342e5a11e57a4d138da9425a45b1caf2991e18641b1d6e232eb65857a0d4615f6344e36b107f0fec55598623cad28d5e0fea312e5193f3fb0ccb31c46d1e5688951abd4a1d644c8363ab46b8ea83893389068f22631d3f2bd06a31fecb58cd67315)
(br 127
(k 9 14 0x264af4fc6397e5bc9c2bd5a5bc54106af31d4a8385b8b741a964e41e2a11152a644badc31d5a31d6f1509ca529d5696f0f89aac89862cbc25d3f62c444a4a79fadc3155f0795899116ad4942dd8f138a89ca4a316232b9383d83fc9557130a797a7213954a9e532b87b0c58e16106b19189924c15a9989a2c588712b52324c834c8ad20c7594a762a119499069d22c0ad94ac517230c331c4c95a8b94c564e48c54a8e9ca32b10bd13eb13cc549489ca333d5293546423d4a4caa62a9d87b2c4991546422e5f2914a10689cd5298ace55a0a59cc2c5497b150859d5521399b9af4b49ca43a88335e7625c52dae9394ac56e14b0b47c89a3e6bc862247d291565b9299cc2c9c9354a617158389d24cb104fc2e72a524624d4b2143c4188f878bd4f89ccd5411272956c5596d318618a859278faacc313d8782749155cd67ea78c8639a70b0c32967aa711f9ac5450d56619a6b19c8b922b39157291729cab442e3a18e5fc2c3caa209dadab6d2c5a085fc2c4fd4e4fc3ba7556c594a664a08ecfe86a7216bf2524a5865f82333f94b0d4f2b04ed0d564982655a9d618ada968f69c7e221cc4855185a0c4a4fe27f1915153963390999fca686ab119a28a92c425d512aa9e720996289918a8594a9e7ec3058a97394b93952d569b84761694aae7ed38389ca2275294bd24626586133111114790e18c919ad3f194e9354743ac4488a65271f2724648fa46a94c9395ec541267922e722e4458933cce4fe2764c8eb414443c8711d5173954820c6b4fa74a289f8a95f58e6a790ea27d392b62a8b8c849d1f9ca7da6b105a8eaa9498215063aa2d620ef512468b5382857a6334c618c6549a75b0ea87a2b191625e926445867f4eca596eb)
(k 9 18 0x464d318669c5d151566998634c47b0e2ec5156106a35fc2c858a502a5966529d46619a71f3149ca8a34d0a34d4a0ad53b4cc362c5c315564fc2eb2b123e8a91f69869947651ae264a3a3cc469ce616bd062aac53af4b1162d33c852946bf30d1251d0b5483cac5721d461a2428cd35298632ca329d7b1513e23e751fd570b15652b1469aa65c91542d1b47d4632ca334e96216a38bac6722a71542c34d5ac509f85a3e55d538a91f42d179cac6333515116a759c8245867529632152c3448559864c94b194e8419a6ab28c2748926546bf8588ca724bb4c3b88b25c8f69aac529521dd3211e538a73ba867254447d6e32c362c749682ae865191961a9c5198690861a9e8a9d27ea2852d2eb19cb4e3e29c9f25aa1a3e1327527c58a0cad9faac96a969fafe17110319524d5153fac54626e1bc891fca79fa8c16b3f27ed715b9fc3d46b1698276a9a8cfe26e9d69af44ed4754d513f842b4d4eb165845a9c41a7496a7ea30c62a5061fd2545546995f94317e43d6243c58a0cfea30a39d93943ea6a1a3caa90b92a2a51c730ea4fcef4362a65561569d12e4e50f47ac4a71631925643ea69b89d10ab107542a9e7ed322a9a86f3aaa43a9322655225c8f5888f5583aa3c3aa149953b158729)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 104] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
