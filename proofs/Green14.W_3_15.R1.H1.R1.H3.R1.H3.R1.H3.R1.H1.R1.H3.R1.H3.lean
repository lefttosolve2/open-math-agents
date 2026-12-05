import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080100000000000000000000000000
def rootB115 : Nat := 0x107f441000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 120, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 90
(br 132
(br 142
(br 103
(br 81
(k 8 13 0xa79c91111e7129c47926cb54a16eb06bc6e721aeeb1666bbcce23cceb2a41bc6975a354e0e229552eb65c348d93b56c6b1ccb2aa34b0e645aa5e628e710893894ea981c1c35d3a35d562cc8f2bcd708f4691238bae7223c38a7417e6bbcceb38a342966a3cd1a85a24e608d6bbce4e2fcd71666bc9ca7c2e07250839e432d16479c59223c28e8f32d527d24a890cb4b84be2b4b24685d5c85c0c9bc9d1e715290310347bad0709740e1a478bf35c9dace6b39bcc8189da96a39c449a24e72546c04273370d27349811361494ce9d0968f5295b79a0653c99a72ab95739cde164f45253d5562b63292aaa7b2708b8aa4ea526e99a2a4dd3f0d3574967a730893492546b5e36ef)
(k 9 15 0x8fbad032070b0b9498bf39851eab1b4de6a85bec14b2fce649c6df60a72eaa4276ef4594b559c60707133558c726a77a46499ae1c4ef24ce71b7d90b31d662befb13b9ebbca49726b86bcf5df110459755277c1c35e4e4edde2b3052fe17258190311f889e43d8d649cbc8a95211b234451b39a06bf75a3c8f9f63ee063ec77a230355899a3657bec839de7dc0c4955b97bad263ec82c2c2ad1a4989147c0d66ad1ae24a8da7d7e3ecd713f26b2f6ba5c4ba0631cf226ec72ea3c4dcf23992ea708f4ddd6398eb54afcf612e639011c4d6fb02e9f4a631c9ec6cd6ef0713591113a8d9753ed70a53589ea7cbd3c949494ef82a3c3bcba3bd424147947a1a46d4b3acd627a9bc6c3bcbb3352daea74591b3ac3ae6ea7236bf41c1ce36fb2b67d95b2ee938e73d8dbbd262a44950d45c3c41552c720285c0c80c9d66f31152a445c9d1e1fceb4987146c23e0277a1a3ce7b273acd61267f0932eaa42cd224583ecbb1b499cc77c9c809f677a5e423cc5492e7315623c9739d6455839c9d1e2a4ef458ef4ba9417239bbd2599a364964e938285e8eb236939cd4a8f07b99a468b1de3f8ef93a4d7ecb))
(br 128
(br 146
(k 7 12 0x48cd32ceeb1d669c1c75b2c29cde0b346bacd3478fe11aeb5fbcc41c9fbcd2a32c4d88f3cd1aeb5f93313b2f646859df5726f3f5182cea38fbac5e9e651c8c3ccab9ac1c2fde73fa59cc65849946cb3cd4a9f851c2ccb3cd67270bf519664ee4650dd62af3b0d62dc6b2ce5f45838a1a4cb70932de533d51451d567f03)
(k 9 15 0x6593835c9d7afb0bd4d94a2f4a5136c9578324d6539c5670306b529929497aeb0ba518ab13d2075955c2e7e918970ef459f648d154dc0e5eb714b3881ace2b314316e64d84649ae76a317a0e2b79d8b794a2c1aca323c5d0fe579c6960fe5d90aae0609329d2a11eab2e8ab3591f2bd474b69881a34d30a934ec2a30e6818a3549a65d25e40d7e20639d9c46a2cb0ceca23a829ce677112a3559c5d7070ef2dcc94b97e1d6815185b9929722a75cf44492240afc6492740a8ec232445cef4ba9452afc08f1be7717528a555a8ce228699a76eb14624dd62ada63fd2c5289375aa41468f2467fa2c8ba4d4b2713b45d4a64957152eb2c4794e2cca7468ab29d2a29c6f20e7f3bc639a68f35839d44ef5f89734c59c9cef5185fc8c50d3b81c1d6e25e3bd564f96e6b12f868b70d723b0af44b8d328e0e50dd616e69c8c698ef51c1cebb0a049225cab2dc27cd67585ba54bf12e81a8dae13e77a8cbf39a045397e1af232ce4e136bf23c5194e6f2de062244f97e5b9ace61bcb72542acb7358ae53a8d2e8d0ab4b8ab938ab818eb40d7e2745f96e559ac5b9fd46a53887f11e40d7e40d4e5b89d29c939ad3f23035d2ca951847d2da628ca724c9dadca1a7eab81c1c55916518ab32e4e81849916ef24e6b63a944684fa7e6b39929548d72fe06eb2ebcc759e62cc69967070eb53966f3a58b32ac55a04559668d324819d6658973ade73d3592325c55bac819a7070f65c93675bcd2a2068119624c9b81adc1ad668d2065990394a2ec99785595f150ef55c0c5993627c358f28f75a34a2aa20d6ebb08b341e52166af1669b8bb2546ad))
(br 83
(k 9 15 0x11b0d328eb628d670b48c59869a94b335eb613e46f3129878b3cde16eb2469f9d60ff3cece9fbae7a09b5ebad473927e2531b7c8ab3cc6594679a6cd3758b7918b348c798a547946eb859cc1feab11aeba1849a6c399366badcab3ae7a0ff26e86f90ffa1baca196f3f94851acd233ae17031e60d397bcd03358eb5f8d32b6f312687bad035188d8a314697adbcc5bc0c40e8643d175186b2fc5ea8e3624d9611a52a3c35a7c81afc348e656d470f79bae7b0d039ccc4e5f30f658b3455a64f48d0d324e7a34e4a09eaba1ab44f93d3a869a87494fd571117e5e926cb0939c8bd24e4a569aea375c7c85825cd73d8d8798f346d468911b4cde697ad84989329488a24e656c2c294ea448ab9e93d56c0c8da8e7e34cf37c90b08f0a3adb5d559ec6e2aef051a3446926a934dd60b751c6cd312f69bcc4697eeb28e2ae86484a1a76bfaac0e5240c34e222dcc92f5474b16181cbe2b07)
(br 78
(k 9 15 0x40c3ad571f0ab85acc26d5e59899cd50348556fb103559663ad032ac8fa5255acce307133759230eb9297b034d852bac3ae4a839f61118acf5de93578934bd8e246296069b09d9cd4a04f8c725999cd1aeb11b7d892be494c1e06935f875234bd51c8884694aeb2170392afd668f15e40d360c66bbad3e26d073bc3abed260eb85a7d661d641e074b22a4b9663ecef8190375cf556ad1665f90f1fd560d6b30babf49863bec49d26ef156d70a549afe6618e5f8ab4494aef1ae1e56640d7f2585bcc35de624cb92bcd77d8b33ee161aef30fe57885abc9efb9c883bcceb3ec35de63e5f7331117d855c442ae96a8c95d71f1f70b39855a46598652acf3529492544fae5f25ebee4e157070a52ace24cc632ae221fe0e1567f2bcbf07193a7e36fb8a824d7e2ac9b579153fbec1fc5ca4e868ac1c3253641cfe50d2635e6626cb32fe1725818af35c296167349c2f489858f352a0f030e63ed1b5785142c579af1b4f917528955e87d22d571577a8c999d61fd1b31c77a8e721c475a3e9b1fe9648c5eacc7d9de858b324ca38fa964e14a29493978fefb12b1f09399bbd2e41c4f51e24cfe2957efb1564cc33a8d4a2947549bbe2acb)
(br 73
(k 9 15 0xf925cc707577a0b271de16e28dde737cccc4159683b4c3e4e62e52e1ce6632e4efb11e569964951a32d52255250c68b8eacb69bac1dea3558bf26e9ebbde62ad033cd661deab45c8da4b051def3ad85589e9d42ae22895b8ab56855a6c1566b5b98e7327aa513d88a25e6ef9f879cdc2ae4b1f75c2c175f6838b31365d2fde615efb518579670528d5a02eadd1b3cc57ab5f275bec698735482be8f550fe3995f4381c1d2a28cf325c8fcfc27acc7d85d8d85fbede647cfb2bd5af91f628cbf8d9a7075c83fa5c93acc52e5e28e3e7dbe425e3eeb1d68dc1d963ac41d5ea3236859cc9f96646cf334df247d0b75d2c8584dbe68642c4795b4359a0f0392ca4759331a6eb6582dd2b03146eb25e51b4e0e49d1b16e2dcaf829473713756937838632ae2295105478fe4cd1b5fb2df61619396139b2c4d851c5d7e2ae0faa3aa96347aae7b1b11b23cd623d370313946d46157391571b9e8ab88c2c9990313357a8e7288856d573d8dbeddf15)
(k 9 14 0xfb08f599d7251422b5663ccb74d89ca4f5b4544f956eb47869a3cb31e6599a75b1df3f454eb35cf40f345a95df2123ea1aa2a488b0b334eb68aa3e7a23d155688f1a75b08fa58d349eb6b392c14156f328dde2fd1f1e64f546ef026cbaab0ab88a8ddf3f1a623c9b136bf798b93bd475b52851a6669b2c1467116e9581c1c8185ec6d0b5188297a8f28da66588f32d0508d9f516a355bbc65855c4455c6c4aadccb999110aba3c6c2ace24aadc55c1e0614488a36d70e24a996c92dc4ed05389dea50af3899651ddeab51bee2a7f1035b851cdc9516e718d85197f61658bf09eccebeb70a79c6669baae220e2b30ab5bc0c55a8e0e27a2b6ab51c6c998b72ad46fb13d4784dcf56e28eab51c0dde31c4da8c639568396e3bc5b99d46fb1562ac55ace0e13b52afcab4792519c86a6ed721a494679ba946baad46eb063a2ebf21f05479360e6ef1fc971d62552e9b5e9234ccc75b84452e950fe5852f05558672ad46cb8f83ceb6fb3bc5589b2aca38d8ef6589faac93bede6710ab2dc6596e29477add566b9e8fb11556d5646bbd47390af9e8c72b62de7eef79823cea791de6b23e3bde66ba5477a8d57111055586b2fde6518c728c5594663bceb691823d56792fd0511aa3598f317e55a3c23d1a55a8dd6146b348c1e4a34797eeb81c961689))))))
(br 134
(br 154
(br 131
(k 6 10 0xa33eceb196498eb43eea3ec6bbac87b2cd358879a157f2906b94aa38d89311b498c9519fc519c5f654ca31660ab57b5c9f519c5d64bd4b324d72b4569aee969c542cf3b48de687a36cf)
(br 87
(k 7 13 0xd3081809eeeb15b80a26699f615b1cc35d2e03231ef13040c050aeb92867927ad8597cc4c5999e53a2e2ceb9d1e26eb12740a528abee72a306b809ee22eeb3ec97a8713498205462ccf7131ae4e626eb25efb678389664dc4cd322afb64ab45e92e28c3886bbacc669a156228e6b95b371a651a9c7115b9c8bd18d0a0a731da55b138a8fb12642c4c538b16ba8d9f1b0bd2b626e9)
(br 43
(k 8 13 0x1eed317e879eeeb097c064635d0f759397da8c97859c04f76991719e7bc947bd0dd628d434bdf6ad3a46ba1e5f90f32475b5d6229cd72fe2a0e6fb17eeb08d205aea367c6c75a2a49d2f6787c88da873d75ac4cf276a1bde1e1f2933dc7592748d0ecf5695b4e52524efb24aeb1ee43dd7431622c6b297c8e022470124efb3dd92cb0eb25e3611e2167e87a1c9fa1ea30eb42afe5212e28d67171932380825e5e47accbf1174bb2dee43d2f10246993231f6539ae5fc6d9ef3)
(k 9 14 0x1e65fc4c2cde621f1b1e717759170eb518f33ae270f94a9c46df632df211f1b0a787b2dd6b119645de625f5325e87d2c27cd75b59832d6250d4f0f75c04898c94b8d3192cb14e4dbcdf21d3133ec23c933e8c943b2c4d8a5ab72f43bcd6632ca5c9426ca787bcdd6f70ada768751851d4713759f614689cec93d4d963acd71f6731726bc4e361d74753c65c3c56d0f2f14e1ccd73597f1b79b3c898d723ccb7581c636fb44cf9236eba38a3126ad192cb3a62a1ad1514644cd7798bd15a1fc6b38b2596970cb246f319679c4c4bcbcea4985ecbc89ab45eb2c9fa5e5fbccd6b30751ad5a659e628cbf92bae0222650d6669ab423ca375c942cda6e917e0c62d88535c5d66f315a808f97990f5884dbacb325d7a3e447acc38a5d92cb7b87d9d6ad10f3de261023893b2575a8c44cb935c737d8fb162d72fc42c4dd609f3ec4cbf22ad751c6c388932cc8b1666b428d72fce6126519d71317e55daf1bbabcc3dd5764957809578788b25e977995124f5b20249d935309787a024ed9279d5eeacb6790433d15519394bc17e7367c6df61473919e5897f1b75887b3c4550f3263692a8c879d692a366b92f14e454fa29dd71b67ab4e9898f714f3946c89a0227def251ee75ab489ba5a621eeb12e21eb17c90f10f58ce5d72910f44dd7011f243dd622c8724d4a4bca1c3d2ef721e938a31465fd463612ec94044bc3e26cf6584b86b75c5c3598e69a7e75c0453827a9c7f22e97659255fbdc1f50f3ae2613f1310abf8db3de75f))))
(br 148
(br 131
(k 7 12 0x5591621c53956b18781a4d745956a951bcc25caf1567f0bf3f9529311a3f8ad498a964a8e7efb058cee1ecb0d7519475592622c67926fb2ad5217e58cec588b138bed6e29c49becaba1c0c4692632c53a34799ae7158851de68d5fbac1d73951864cdc5595375953102876592f35ce562d3)
(br 121
(k 8 13 0x89be47c9d6bf1623ac21ceb5b53c3ca18c734c9b7c853a35672f13b46b3c568b734cc910a3e8ca38ac6fa19638d0c589929b34c8a27a34e5e6b09764a1c6596ef70973ae7a7dac4ea1a681a4240cd3979ac1c5928710a38ac4598b734d363ad034fdae3ac81cec8ba1f5b53a8c40d36f714e928cf3ad0abf4695c34d5a204c916eb19c89b34c7b8d75b843a9cd769a04c915235da63ed131ccd75b8974dac6fa35c598eb53aa458a6c3ae7ad31ae4dadcea25d03166479362e48721eaabac9b53a141275142a0621f55a5c947590e25e8f2dcd62cc9b09e8f29d4626ca758ce51a6d)
(k 9 15 0x14b0f73a8f746bac0ea5e9633735d360f73aacceba1c0c192a724d0e4edeed31a64e62644c2f48d53d6c12d1b25758d3053aa59e579233ada6b10852c86782b955672734d02bd2723ac91b4ca1c0e4a8d808819d73949421eeb9c881c8e4a8d1f634c468fefb3ae7292a05ae0d3408819ad1b6104ba1ccf469c433e262cccf818b37dce419e8d81c9592a314631cab12735acc46a8c5787f235461fc93558af43d36f90a32cd1a498b3a1bde262cccf11355c9c4da2628c6b6b99f5f057b253623414eff43a2675558f71926b0da57a4d67438185999e49a1c6795f1319249a8c24d5e24d6624d9f2f09357903126a355d0df612659a35390f729d9226d272f69ab41ee51d010e2c958a6c1cd6251836ac5361ecab26e86a7202bf296d78191f073a5a76a70a7a5b5da61926ba8c3d93935b4c7c8931ac7f496be1f4d73695e8b06b5e857c0cea25caf43d031d86b63a6c1acfe878809ac7557aae26244c92b44bc043e68e649ae80cbc57e0651a267cce5f6b70ad348d340867c9c588eb49b4c244ad49993432293b52c52d4340c0467b24915e89b272d314e4787fb4d0e49acc4394b43e2652d5350dee9709b23d6249bacea3dd0f1a650cd37f8ad43d6ef90813254645c49bde860eb01324abc3e26971fe5f92e5387f903395896123f3949bac5e9274092664b3ebe24e75cf421d2569aae25cb333e4e1315894757878811d55b3b1fe49df628c40ac5d739162102973ad7a5684bbdd9212f4bc9ceb166f73ad0caecb)))
(br 124
(k 8 13 0x2dc5393e64a8c3f9364dd394b452937255bbcc197398d93989851c6c4e52d4968ef344c898854e63751468bf0b35694751c4e4ecf051961564e71b3ac09f51ac6ab4b064d65472792826e4a53a8c4396251bac54546cb10222e93489123a95136c4e731f075569d6978852768bcc52d65832d0b2d799472b2a5bce4af709f26e53a26858d99619751569130cba99469b0a391a26b70479d592d392849b2d132367da26659469b1f61b626b70cb8b94b4be3689b4e7315)
(br 100
(k 8 14 0x26cfb34ccb23679880a3e8aa6cd365c5c808a5c04b14565a3dd1598867c567221e9b12e5eadd1b236fb3cc8ab4e7b2f14e598f729c7f33d963dd3f41caac556e1155b8af809ac81946799fcf71e6a723e809eecb1e6518a36584b94ef328d1acfaf829ccb7bcc453acc9cc55a73b079cb60210ead1965b865a6f5369ce62a2749287f29c5399e719da2f151233ce5a92c05460f332e8a711a61a693ced9679a072509b51e067d9a62950733de633d973958879867ced972d13b45d97317bdc47b99e1a67992725d96f70879a71765a2679a36a715293b3e7a3cc679eecb4e87da8cf31e64944391e7165a9489a061ae7179a5c8fa4b230a75188f49d96cf589273ccb719640c79a8697978cb49e7a711234ba4ead123a5a4e48c51acccf81c960359)
(k 9 13 0x34ccb9da2ef71a68d8eb8f88992751b2d9e44cd322e274cf9db2def0f23e28dee28d9e46e2e57a7c69a3626ccb0cbafcb43890b21207257b82fccbafaa59ef32069393b2ad6e0858fced2315f388b742cbc97a7b2765835d7d23485e649cf324e5b9e66b23e32e4ea39c893ceceb25e28ce6a5c8c97bcc2fd6e4ee4ea1c0e4b010ab2469b899a60a35391f1b758eb33d23658a1925939a6a3246b71d66792591b2e021f669a948db3c4e636eb23674a4a26d5f234f89ec6c3ed4669cbc748b734c9b92c8dae31cd31ae4da5c2ddae1c4e94dcfc96bac26e8f230d64bce274832cd71746e7222c7328e4a32c65b4cb7136a30fefb1f64d996236e95f88b5392cdaa514a2a2478eb46d4ea314e8b32d52cf79ac4838f75b9d247d27658e90cf9ba5a43e4af3a3832e3f454b53111f5191b1d71f538cf14659c7d97391963dde626e06a196e938f769c96762fd4b162578d383a1480a2aa889b136d3588af5fc94a2ba64628c80adc96840ebe69cbe7af3101165465b893b3c8ba5f01658b1404cf79ce416f3d53865d459e16ea7448eb28cd31a6f31e6cb5885bcbc3cccb26cb797ce53d80a148d84dbcc79a5d23588ab28e3e1970f25af37bba48f9276794706b529d64dbcdee1d693a073b15f2309b49d967987b1acb326e072f80c96b2bd)))))
(br 150
(br 88
(br 107
(k 7 11 0x9f25c1cd5e4fb4c2028f758f3115319e6fb3ae6e1139cd2c2496efb1433891a69bae52a31d65b9e634cf32de521ccaf3ecf310b4a6464566e92c0caba2aeb47903246759258aa8ce92067592ef34ea6c42e8e256221139ac1cf33a489c46fa26aeb34d07444e98788399e8d23e4aab)
(k 9 17 0x44c83b4c13663c7df2cb2264d91e1371f65849916d32ae0eeb0b728da644c69c1ce955855bad1e28cb73a4d34d819f2344d162a546559f445a9442cab998c7a19cc3992354a6c1f556518a94d90b3d4e94792d970f04dc8ccf81847b3c9a8eb33cd320623c92af94ce4859a640d0b478d34dc95460d667a8c3588d5fbac4588f758389ac8f81aac4a5461ad56d38389b3ed3b2ae69ca56e2468f31c9cca4528937590a33c22ea6a593887cd483ca4e6810d33aea63aca56392909244d2333d17353388a9fc9488fa9c9ceb34c93a5ec7259ad97010eb8fa261f2ab7d8294cf85a3e4a34d131155599efb88882c2cd30f74798efb5b8fb44c4d9a72325dd21ac67bec444d6eb2223ad139a91144d52ab83a7c6985bc4cd628cd33ae0e34c81add3614aa1abccf23ea1a0eeb4786b20e679d67d11742d2a4cd0b33cfa359cc1ad4649a044da744c4fa2536745c7ba4e758e7532ea3d96c917e6588b2accb83849afccb27e75a6e86405371d6bf0a53ae7a9399e80b2c41693130cf459563ad7e22d97073e90353c67b2c3990a40e021370331e4abf13e6789749d8f1317e558712ae861cd295b8559fda7073584e89755a6ccb112bf08b2ae23077483e4fe4b87f33d162ad374fccc3f93f270e9023c2d167155cfc5254f3a516c77d94f50c7cbec292735bc1c3ed07918f98b8a39cc42ce648d370392db44dd25678f93acfb6395631d176599485a4e33ce625d36bd1479192e83ba51ef3))
(br 78
(k 9 17 0x2ceaf898af7d8af59ce5071665fbcc93a72cb19e0d713559663e8ab33ccb438b357ab425ceb1cde62bcb30cf85bbcfb3cc6796644d570721644d2f80929838fb67b2e723ec5799f1320e44cef3ed9e4f15759c9c839de7d9671556cd42cc819f691b5e722870335c51ce60e20f397985997e779f6899aef31e63cca308b2ae1f1383ce66a8d21675a0621693a1f254e54649d0b26687bbd9626f0b24e85c4c1670385c94b08478d73392bbde621e2ae02cb3cc7992f65a2633caf7d879a276f83ce66aa50af2c88d3be0e659432064ba6d27276ef798ab2cc858ad965668190b77a8c41d6622daef326a1ade621c8177b2e721e6bf11f9396754c7785b2c2967319c7785acc5191e65a5e2026ba6e461ae8d26d27798f30bf40dc6166b1368584da8dd62cde7471e614b0b5195929596ef9292309b799ae22681a3e9b49cef2cd65d2bd10b75a0e07b4dc0c45536eb5688f0f69b33c1eccf819d6d751835bbc77a3c47b3c2354640ceb25d36d779867c9d3921693c9443936ad0fe4da5c1e7276789310e35bcd2eef65b2481956599de4dcef7987dcdc79bbd4611a7b9d681a3c33d92a3081a4ef733d1e49d66f3928ab1157dcd47dc9c2ae3e9b25e1f6cf79bbd5af908aa6e0640dd2838c93ce263acaabcc2b66e4de8ea7aaafb0f3a5c4e6a324f341cfb0cb13efb398fb1f689aac87b2d2e17ef381ccc26cb321ecb4b859936f381bde860cb79c943cdee67c4e4e13e798a331ca5abeaafb15a558b3679e725858ab1570322665839bcdf6cf0c7798f344823c9ef35289b9cd9e2b49f8ac2ddf11)
(br 103
(k 9 14 0x779ae59c0c4156655c2c152fb3bd163ed262a5664dc649af132a41f7334fc2cf640c4de6a85bec40e1725206ef47c444442e667357d864aa4ef81c1c85a2640d1383855c4c5ea230b7784391b2913944626ab6b880c4d073bc829372ae22d74484097a94c04d75f82153940c4c17b0144e529bc9c81a26a91019288fa2739949259bc2d6640477a52235af0326aeb23e9b9de888a9c049f3264b0b47a8c859139a9133bc4ccaf44e6a40ddefb11aeb4992910b89a0e42dde81077a1e1642d3575a3d460ef88cf492c148fa0e779aea3107949079a8d788c4d5644cfb06b2ae2727125409930b20a23d92a92066385797a4a83a3566ad0459f5de224445de7d5f9132070718eef35877a5c549de448d68b116c77d8445169f28c45ca5ae08b8595293cdc49c9bab70b1392ba354654ca456952c75984d62293cdc81a164de4f251274ec7b8ba5ea2e6b012968893b52e4eef47bcc919f60faa389899c1c56bec404adb3a1f133f9134dc48d7a4de6b4922717135294bd809055687d2b593539384391ea5122ab157948ad9b85290327324ad2af39a9a8e163ccc92b479c9c49927a99e620479a1e66970ab2055aa37788f1e656c14478ef39b247ba26938e628c979d85d4584bae4ab87a9552cb)
(br 73
(k 9 13 0xd38bb24a18872adf675be434cfb5b8e94f8cb34d5b0509a5687d98c7dc168e47c88c4c5c91ecb64847966a1c9440d1e599d33718f1379bdc88922569133bccb8b851996a5245112b55632ca3c949f8f659ab60a1f640e4a8f14392a26c70b5c15119e882a3c92afd13370ab31e2211681aac92b1d4a28c9fc0c88b1d12ef79c2c226759f7072267d8ab83ab5023ecef0c68ba7c348ef40ab6221df1112256a1c77c5c56a3eab7c8e92229f06955889cbd02ad82856cdcc71d645d9656a3d93151962145d4385d558b37991a18c2e8b356a1c779f650d5a65a0e89aac45bcd022bcb732c65cd4630ef65859996ad9aa1c408b734dde3bd8e47bcd93010ad91b077584d102af2e5f66585c95e818988d34c8297e41e26b732d2220eb7047abe7265a0e4fc65c1d6e81808a31a60d6d375c1c8191f85835abe26b710a25cfacb648cb2cc59cfc658a9235666f1073e9367f16675a0e5b9f28f16e7cafde615eb31a71f1f24b8f95b8f9659661fd0557bec4e62a2bd67130cb518cb9790389c1d5b29)
(br 68
(k 9 13 0x44c81c04faa30cb878fb1cdae1ccc7205e71119647cf7318d33eccb949e6f90d73ce6e3cd1e0973ebcd03050b732d07809e614689ce66a3cc8ab5e223cc799a46b9e66d8285bc7df2ab10b399254468e216879ca022cc737985c6022ce1ea321ecb5c8b71ee5f90ecb1f6f363865a268fa16871728990b77855c2d970f4044dcef27349859eef33ea944a56e698eb11e23d464db4c3adee28e16b32ae1e1a655ce49c8b334cab838734e56f298088f21625dd623d36444e955c3c8289b948d355addae2724de0a21e55ddeab2aeaab1e230b07b26d7e5998ef716e34cb73886b44c36a0ea39ca232979a3412f016581cd6ea516eaf0f35fa6e6e1a640cfb44d36b716754c39add2e15d36cb948b316ecb093d6d2f65b4c598b765a5c81a16599a6af0e97d9258590f659e63bc91c94f36992510e35c06069b4790b40c3f9a647c1c24f0b47bcc47dde49cfe26c809e6ef4b8f36987f1cc9787b2c8591f3bcd7404f3b090b32c404ef859ac55d5385c4e7223f370efabacaa9c2e4ab73a556bd)
(k 9 14 0x49d133ee2274a2a9f22e444f9438b31a71f22afb8291347e52ad0d38f8b718f118992f16f1f1438fa3d96c911e638c77492931e26f30f34e4a21c49c8e2515288a8e6712148aab4598c74f95e5194b15f1355ce50241c5195e39adc978b322de628cab8395a48c69c1c799567da5d6e8d94891d84469449290b71122ab0d3578b714697acea623e599cc41d1f0355a04578852c8eb40c42a06d3838a325d962bc7310a595bca57a13e57a049d8d35689765ae44bc31abdd61c497216a3659e60f3a5c8d1569a3c22aeb40e5e25de6c720e1a69b16e3791e97a8c51a5e83abd0a4bd0732cf31e665add2e16610aa357d0c69c1e072964c045e9922ae222dcad444222ab779f6f39f831c9b0544428e3e4e4f3252559e7117dcfcf63ec3ed139cadc518ab2cabd4151f2521e55c445b88f5f887a6c8f3bd563ecef23cbf63bcd4a197253ec65c7d130d332d7213703639345f9a665879a951e26cd332d733d1f64b9f3297b89741c1571383a04559464b8ab40e0e2ac5f9aea32dc5ba5c3cd03519a655c1d1b291e62dcf332d2e3cc40a8cd332c4890eab83af4819e6087998ef9daa679b2d2e146f334ccb83b244d93b047c2d02bd518a320f35558c91173579a960231c47a9441e6689adc1226ba3d6f0306b98e7b23e0689a6c35c64a6c82c4c5fc2c828d788bee6e216bd20264a951e41cfb44e52a30d74f883b24814a841d5e39b24bd07164a951e0c9569d2c714a8f4db4c39922404915e82457a8f64b2c8f89bc45f6222a3779113a51383888ba53634c9ac04829d2914785ea45961df111de839d289cd4779970556aae2a7f))))))
(br 94
(br 146
(br 129
(k 8 13 0x2ac6b1d250ca55ba9c698e95295e43a868f0e985acc2de522de2a53d5785a6c8599e9110b4d8b713685a86a353966c914e1dea3358b7a18234b2a35984dcbd0b24e5193741d5619e91d3e16a190b59a045593697a16ef2b243a5226e5e918cf48e166b47c042adde14235a8d7e1163bcd6a529e77959a19cd4e4050b33c859a635a86a7a4ea520299a163bd9e7347847c2d661d6a72870111ef742d36f31d622d7e2856e06b85a2cd3478eb2168b538a7216699ed6640448d1f2929e48cebab8b73aea70b21691c5536d7)
(br 138
(k 7 11 0x7bc8d1313d479ae1ae8f858b789aaceb2a63be66758ef80899a3ca71d69b64b2c9385f9ee8f85acc1fd3642cef478952cc85a3d3e3ad23808673e491c044dbad92a31421fca30ef54cfe854d87f0ab6b9926b4a8af2dc9e99c5789b2ccce5bd1d014487527a26ccf4727c4a8f23ab244f4fed712a44c051ed3)
(br 147
(k 7 11 0x67a3cd7075898d66b9e63cd1eab0b17c901274bf1e656e168f52854e163bde68f67a8c2256e518a3779ae1deab3587c9d45789121d568947b4c1228f2dcab448a31de8722c559015b9467723e80a164049d518ef7987569a3d4a1dea987379a3d9ecb07ba3da63dde615c6b47cf733d963fc9b9ff3554ca9d2616b3)
(br 57
(k 8 14 0x80ccc7f8b73be670f0b38fb4c8f91f0ffa1c3d96eb11a47c6b4d9d6404b169c8c659534d8b7558ab17e77a8ccb4e8d714a4cd12e93ac9ea1e64b2c64a8d4e15669997391234d9970f09b34df29f35d6217e77a8c3f9decb67c6c8d9d63e523588d72fc6b8087f17e8d0f953adcef99813e53cd636d73bd9ef321e2a6b75590f6588f2a6cb6994629eabcd5535447788982d247f8fe21ecb296ef55d94808ef79da54a524af0d6d328e462a66d1711451f4907547b4c9b9fe47abc8788180a8d6614e47bcc8db2c1fd1ea36784fbcc59e3e67a8dd70b)
(k 9 14 0x29c9d166cf113559662dc57a3da675d1c29c9d0eea9c2d564a4cf658f759c3c2cceb5399e3ac74acd3ad70b334d1e26a9126d97011358589d16e8f7b84e91f3b11e4eb5cfe1669d0679aaac8f4686ba2c45acc3f87f489ae8f67bcc699d6216b328cd315633c9d51c4c6990b59abceba3885acc27626cb146eb0a7898a32ce1675aae1e2cceb34dae14e51a043f8b3489ae9d07f3ad4e1af651d66bcd616ab1ee4f41d4fe4b529ae8f7993c3b88b5393626ccb4cc5ba2c5bb4c67bacaf3583fa9421f7185a6c42d12af74879aaccb10b599964cd133cd570f0cb2de2635de62ccd74ce168b166af0af44962d3196eb07f4e847a055e21677a050ea3278a31565b99621d467723643e2621d9635de62bd4675a9c579d63ad1a3acaf28e161d5a6b3162296162948765966216872bd461d5a68f0b22471b4e8a38088fbe436c8d629b15ce435d162bc9f0d73cd1aa7758404f75ba943dceb80a1e3ade6a7658ff2bc35cee9f10b19635bdd4a57a3da614a29dd623d9f3d0a7759932913e79ac4439d621e529b865a1caf47c054619eaf19e1a4eb53a346b8d24686b13e479d4519ee75a9c5619c6b57c2c14af7478d62bd12d3598892162da9c2ce1651dee48d4e3f86344bfc28dd6859a6798a742e36570ea2cd23808b30d7233e5ee43cf3246699e72f44a3d3685)))))
(br 138
(k 8 13 0x11334c899134de02a3034d0347b5e7a324d79889ba3d1313647beea31b023ea7314f5924d47f91f2f80b2c3f946779a651cd3948659fd13202a334e6b07055c9c9b25eef1aed31dea38d847946d38389b29277bec44d3618df63dd3d3ad1c9f1f68989b8183fa55a6d74056e4a50165d84203034d9a64d45993647b25460fe35b243fe6b016591f44c29d134f9926bcc4a38a74f9af6113e34c69cd5ae26d933d8d8ef252d319632cfe28da73583a147793635d4e2ac9b34c5893d5592f69bbd1e3bc1ad1ed38392f4f4699362246b1f557135b93526cb73bc1ccf226d6289c6c8596e77ccc4dbac21d424d93d47b4d9606b408f2c9164859a6b32847a842cce872bdde3bcd380a3c284ce1fcb242a6c26d0b34c19d1eef58877aac338f22ca3cfe42c899964de1657e36ef679f54739)
(br 130
(k 7 13 0x11310b44cfe47d0b2270f35d1243c89a06d753adc226a4add12678a733cb14f8a494f1f44e1e23dae47c879af1321e26cd36bcf50b1b11f678a733cba47c7fcc53d42b2c26eb0cf64e4dcab908a735c67c4c12f3567bee36f30cb9b91e5591b197274d531196558ab6bc7d1246c42d1b9e8ff98c3c81881cf636d7039cf636f3538733fc6b9e69aa246b9569721e6bcc562e9)
(br 122
(k 8 16 0x15346c8ba3e2c47796e9797d14085a4e8165cf543809aea38a733d923e5075bca4809015b890a5e0e79840b251b202b724229e361cc9723e2e93bce7a3dccf23626e2e404f393cf4658a332e4e405a6404a75bca49361252192cb3ce7a053cc53f3ae7b1b2361933d8b8c940652cb2469f99e45d1b9ebcce62dcf319ecb14a32d9f3d9397491a1616f234ba4e216b32264c616ab28a9eb2e1e42dae5143992e93cf5e6e91011decf408ef4e90b2a6cf4bc5b997131e685cf64e28cd30a751bad0b8f85594665a749ea9d0b8d90b11f0133c6794e49d6f4e88933ca727453835a8e0265a3ea76513a67d16461a707216698ab89adc1f497a44d622467966b3a050ecb08f6791a4e81ccd7011964792742d66cf03b64a9d0250a8e5339)
(k 9 13 0x1d7011a66789733df63ed471b21e19ec97d8cf7787322e89a5d2780b2c3bd018ba4e29c77b3e36f319e4bc1c33e3643d016594733d0183875c5d1b798ef21e3ae02cb19ef3398519e63dc47c0596a51e6404a323d96cf9397432ca38592e46c21d2e51b2d9e11748d274392333ceb58b2c286adc8ea656e52a38089d40459b3cb11a6759972f2463ae528da8e0e1570133c8d9562367b67bcc29c9b2c8af26cd633d42275662c425ea68db3cfaa309d4ce5e4cca7878fe3ac4b9f51b2759ecb89ce464937808248b3293bc2b6492b65994c06723acd314e18d9f1314669bbc6b99efb8d8c92528dc3c33d92fb21628d9eef04dd6c7f948eb48cb37fc05963ed132a21aea79ec6c67875c4d4e33caf377992121d2909f519a6b11decf089a8ccb3f891d6da70183a14559966b91b7986bc6c25e36f39e8cb51c89a469f07325d1355b5d621ccb34e43d94a49caf59a7c9195659b5c28e2e49e6e113378dbce1644c23c85bfd669f1279bbcdeee9)))))
(br 158
(br 130
(br 121
(k 7 14 0x5593cef2146ba4e8996727eb677a5c4cc7bdbc65887aad4e2adde169999746d47d2d0392853a7d038d9033be4ea51292b6a78794b7b810e6d47c960693acc949de1368dc0c8d9cd7e0db1b6b90b2e5661df0b12e3bcfb35cdab155cfc4fd4b1cc99a068f206b992903948214979ac4c1c47b39bec13e539cc979aa16d78d8b324a59916d732c47bbe4ecf)
(k 9 15 0x2bc1ac8f57a14859a649d672512644d5e46d03558a1c0d6623689d6c8fc548facda71109fc6e167d91b8989b22a53aac8abecef81852c7da6b72060e64bc6d035588aa4f035984da3c46d4e599cc8faada6e904d4afa5c4e221a71f49dd249d0b34e4a15b33d523ed1f4b869a6d138ad2467a2a45536af8d808f52b4e3e93ba48f85bccc5196f1f7dc444b84dc7cfb8a826a7b39bed9f1bb1a7c5b91740d56136b7236938ef29e06ab9f869d9c89c0c7d8fb29e073f3d8b727c24df63bda624d96ff0af4996e34cea8f16e3bcaf69a0423cfe23cb74987f1d5361d493438a71263eccba88cb9d9fcd2ab8a849936b732c3491f3bd261d481a366953aad2e093a3caf859d44586d939ee3fc8f8195e935987da3cab2271b11b4b8812aec6cb0f728d276591e871de40d1b4955665ae428626599f6af67ab433cb924a949730b19f1b518a18a547c9458d4ae90a7a18539cc9b8fc6c5b83eb3d5b135588f3a4889d33113653a95a60cf97a4b13029d1f4b49e4a74c2d660da8922ead966a72dc3e8559b662b1216157595251222c8f5888b214972627353a9499a4e4cce625e26cf65c3c34c34e8eb78d8fb40cd344c46e22ab15616e4baae362ada71f4485bc0c819117d8974555b8da8c4954674aac5593646e2a3a512d35894b2ccb92ac45e96d31d22ce4a4fd6f030a340e7e1168d2ad2e2acb734e2b1b538ad4951b0e640cd34791555ba6162ac59c2cfb40ca595627e93c9606a320611b13559352349295f2751c6d9ed7))
(br 138
(k 9 14 0x6321c8da4b0b24b3b166698eb32cb311ed33a8cb2a6d34381751ea967cbc9c8a735e361c48fa6c175523ad3338a3d971715a648cb1666bbac3ad5a192ad4ec4e5e0ab779632c6cf7da7c7db242accf22d4633d0ad71561ae57becef678fb64ab63627cd728e3ed628f0af34d3e6bc6c859f63be36ab74cd44d96634e3e6585599f5f2beb77d90b19efb32cd3778afc7ceb42c1de7d1f6cfb195f1b23657e3e1df1b8bb4c42cd33ad4e5f8d38f89a871254baab33df7334f87f942559a475a2e3bcfb32d0e1f677a2d563ecef679755a3ac5bbec47dd64d5f669a1c9a839a3e16cf19632dd669c5d92266fb3ac58c0c3ed039b90334dfe87237171f63eceb40d1e22c45bbe36cf07d9a877a8c54cccd32eaadae01cea6ab0da57a4ddf1b08d95e9377c2c1ccf78f8659de7316e9a9de938d847b3cb735c5695357d1e14ce2ab32e66fb1ae47d36236fb2931f54a16eb1564d90b5985bcddf642d4e2beb76b847b3cb715e5ba6c5b95e9311eab77c0c5991e6b91b0d781a3dd20a775d7c4d957538f847c7d03272aa9af1b77b4ceb11)
(br 122
(k 9 15 0x8f2bccf9c8ab87823e6ea4bac4ec3c658815f91e359df3379c944cd3e2ae1f1f13e0ee4794e77c3d564fcef79c6c0ef99b2e0246e1e3ad1b11e5f99677ccde7170cb196eb9793f1971774865b3e4a2ac879af178d91746c3ae2e732368ba5de61d29f1966b8eb80cbc558e692a5e2ae4ef3b2ac4a9ab69f9d623c75b2d0e0a347c952f1de85b2d9e33d671d667d4e7623ccf0cf75a1f6724e8dcfde6152eb11e6b8a353c6c3ad2759bcc25ce2428ba0fa9329ccfbeb2e2ec91d6679a62de7e42c97a4a5884fe730b34d02a32dc7595b33ceb40b2e022a71b3acd31a649cd340a8c53a7eb76b8b33accf19eb38eb8ba7e5722e9f89facf47116932dd1a6d79851acc34d1e57bac0e6a385b3c34e3e85d9c8d9e617597170a942c53c6c43bed461b5e73f64ca42ad164fd6e67865a3e53bac29dd669a1c758a72c597170ef1de8bb2ca72ceb647dd6ab33e1e42c7d9d75f26229dd6ab45c85b3d3e1a6a724a5ba4c7598c758ef659a6871662bdd63ec59c2ece3ec85ace7f291367596624ca765c5c4591e77b3d923ac4b95625df612a8f28dd6b10d38d917236d375a9c59e522a6eb55c2ccf6b90f0ff3334c77c6c87acc971173bd468d9a626ccb22ea72ce1e45cef4bd6c77b3c8dace8bbac4d8b3a196e46dde0db2985cfde711)
(k 9 16 0x49cf74e50f146698b165c0421c9e52e6a3dcd3b3bcc55a521af112022bc4d9b55a1edaf2981888a5255a6c4990e46ce6234f61cd034dafc8889b2de5226a9d3db5de73f2168896519669a07113a8a31923be1ecb2b6d315980c0ebe28cd307328d9614e8f81c046982ea3d96c99d8e94e4564e923d4377c3c4799681c055615669a6c699563a536ef112508d677b2c1ce6613dee8d8e92b26b81afc9a84ea2c9326aab27a7222d1b2e50a4cd4b46d0f39855d6606a70e211a4f358e681965565de3bd5b9a827d6c8d96246d03539769259cef40c56e9681c44da8f79a9487a4e89846993013dda60af649d4ab15e87ca4a3a1e2229c9d5a62b73593bfcf7858478d30b4fc5c8a4c2d294d696f714b3a8b9087296968f7b93a50d4b2935b53c3c9a993277986b21cab24ef31e71110223c4da4cea204ff24ca32b4f335c596873f46ca606b3093acc47966a385851c4c93a9685acccb7b86ba361ce16a308f64b2dde2e48721e732169aa4e52a8439a4e8f14b9a94b85a4eb32529fa663264e1df594a45395b3dcd636d7798779662c477a16a547c0446a22ad17e1ac8f77966f310b94a22d781b3c698ab8589b42c39b4d497990b3ce062173919f0135c599ae47c3ca1cfc50e0250de66bc0e522df0f13f79d2d0306b9ceae55e063cca9c3e970b2a643d1f39a96d38884d9d446a1669a4c35cafa5a7459e16cf648a1c3cff1ae32dfe50e1e4dd0f79dbc6490143cc99485f9ae7b11e6bb4c87a9de62a66b2ae8f0c629d1ad767a14a3867c2e0242dae0d64e94ebf33d3f799430ab53acc558ab53a3c8593a5399ed787d2e6aeb))))
(br 86
(br 130
(k 9 14 0x10b3dc2cc3fcd293a2c7c23cc711e639adee2044baad4e46d1324af70f749caf59c2c5590e4dc7d275110e15f033d92e32c9734c8d92e69a4e3e1264dc0cd31f2cb027a1de681acc69c7c3d92759bedee24e5464ab318e558e9598b931cf731859d49f90350c7dcfcf6598d32cc4da3e7d996b77b80d29fd0e06ab13f429520b234a7f43819ec50e06f911347d56975390334c4da3e7dcfc69899b2cd3b38ff818af9f9ec89996971f689a3e1f6899fde63ec7d26d6e47d33658fb57be48f8f342d1340cda44d5eb349ca42352663a3615f275247da1649d97310c7548ab32ddf451961af257991b7d8c72ad1b156a7126559ee27353a8c73ec93b2cf322657855c4daf1b27e2bea642c8f1af1b428ab2cccb1968da4e4f25a88798d78d8b352e1681c9451a171f01ed5e912356624e81a054646cf3498872e59624c8d20635e369155c4c2bd666595621caf49bee52cf04792e578d36b936b72acea26ca32228db4c4ddf6898d769996b726e8fa623ed1f44ccb9991f3be92ab3f8819a6b72ae8da2240cd38baad4e44d0b23f1b25eb311f44e36ab0ab4b90ecb6790b34c9b47ccb3bc8f9de0f98ddb66e85d1c549130d39abbc34ea67da6cb2750fb7f87d1de871367791f659fd56691f644e5e29cfb14f138da052715)
(br 138
(k 9 15 0x5bc4c69c1c40d4e6b897b4e0e898cf0fe5ba4df65d103978fb7b857d4caf9261f49b1ae715bc0e26751a65b8d721dde2dcd226c4f94b55b4c69a5292d844399e55d241decf2ae962add3552e8479666b8ab2cd0f3729cef1967d9498f84faccd31f665a4c9b9bbdceb11226204795788525c933490e15e146fb32d0e1c537292e90749426e072f23e29ccb98bdc5b55f133ab2428df632cab24e2647cb33ec33d46559671393891a06978b37bc94fb0a3ca52fb6c4c81a3e7d8c7899753632c7da26632ad6e0cf2ea8c99b2cfb29211b51b3cab9cc4ddef926e46ceba48a1348679571b3ec4bcef1967f67957137c87d9de2ce6ee9293131265588dc4d9f6d3a8ef13951bec69c1c45d66778af28df68881aecf519a6ef3ee361d667a8cb3166d383d2c6991b3ad9f2f1377dbdc3eca5b3e66126fb252a333d5e0d775b3e5e33c1c59e6b19eef29c5599ed78d8eb34cb31deab33e0f1340897c04a59377bbec65966519d669c1c6b875c1d0e40497a0f6d578fb13e49acc97a1ca5aa2d767c4d9335)
(k 9 15 0x1e6659569d13a7b13aeb0579d5662747575c2c758f359bdc65a0e1ac8f758872bd67010cb2cc57a4c24c9e42bacea284b315659946d74e90732c8f15e2150eb380b3c3ae1618eeb1e6b37b8b915651b5c5386b899aeeb67a028d0f67594b3ae3e858eb40d2f12713678eb2cc5cd2d0316681e35ee33c67bacf316667c9c67c0d3b11075c7d0b3a90319707206eb4e903207070af3591f23e962be06eb1463590343ace0240ccb2cc9313a3acaf49c4c79903599d63ad968712740e024ea8d9ec923e1564996713206659d687678f33ac9b32c93acdee2bcab47cf70a189966938a32addecf4ebe42ce027b94e26ca72cd1a1eecb34c7bacd262cccb146648d30b14659a359e06949a54599968744c859e6659a66788d59bdede48c21caf409f2a30fe6790e31d362cd5f139c879cfc6d1ee57acc3ccf79ab3c28cb3679261fcb779be6960d7a5a263b043d5d670106d4d9668389b89a4c559269f8ba08f53927574fcf62aca9abe9b7c88d59d0e0729)))
(br 78
(br 146
(k 9 15 0x3cc9a8ef7cc4ce91366b9963accb1d63be668dbcd7e1e685c45d2730f73a5661aeab1f31b17e5599e59c2d461165599eef23cd72cde6324a4c4423d4a3dd9e59cd597271f219ea32aaf38894358555948e9244c929e3de86f3162d7b2c0c4389b798d76784dc8c1574783a4667bceca1aea321ecb16785a065d20217e679cc9b79881a6c4da8daeb10f31037ba3c97b2d262ac79a6ccb589d42acd75897e2c51328e7228c8f3ccd781a365219e2174b75a3c1371575885a9c9b252d733e06a3075a6dae29c8f67bcc83a2a679d6cb6484da468991348d3e64a8c27e3675a068f07b9ac8f469de40d36f37c8f30cf65ac491a168da8c99c4c658d72cccb28d56192cb1d68f2ccd7678cf1668d19e46bac872e483a66d779d2c52cbf7585fa96eb47885a1e83baca5c6d4643c67c6c679d7336590f46c839d623ccb2fd273302fd1b6f9988f35d9f4b799ce6b6d146898bf0e68f35de61dc8f35c458a541cf935afe064546b9e7233e4c92720daf39f9574fe072914a45636899e63e4809926bc56075f4d8cb3cd132466793315f01838ab2cc8392933d1eeb1ee33dd6cb17e5286b7583db3c35a35aef31e8f70d62fd1e599336bbcc9f4b21e9194b948eb48e021e6759570703f9ade6bf0bf678bf75b5ccb999ce6a12659a3ce92ce6bbcc2fcd72cde64f29e3aca346e6e46ceb9d8d732e6633c8faacb3166d7a59cc4dd33aac54749e73914b5f8c911f334e69e4cdae1935510e23d4a23dd61eca323c8129567599bc0e160e649c2c74c4c8a8d7898ab0734fb3e16a320e8a8324e71b678b110e43ce6a520e67b2666cb146678ab216a30d745946cfa590b03b678cf65ccce6f31118a8c9838c92b2f3528f328c58a3cd767c0ddf7d)
(k 9 15 0x3cce9217390cb3cc83996555e7653890732c48ecaf3a292374ac444c8f1568f99ea319ef39cbe420ed72caf35891b0e70717d8b96db3bcd1a46c80b2d072e8a18f332e4e8114625e0e5945f92f6d79a36c23cc4bccf659132176d51a049f9f25d20e2cf13798d744c48ece7cdb5468d9cca426693c4e7294851ce474c9eaa1e687d0cef1160aba1ccc559d71f87a368a4cc972670f25299bcefb111d227cc935d01519963e5297da264a43a4a326f1b7dce435d6264d4536223290cb4ddf689ce6164451b32c29ea39cc4c7d9968985196689b5ce307226978eb838b132597019a91125e46d0332c8d8cea34be22226a37cce48391b10f336587da7cd7405461aea389cd5de1f6f909f4e4d77dac4899f2227356b8b1404c99788dbbcfb44d2909f26a94b5df621c8dabc9b35ddeb11f6778ef26caf89be4c99ca8c9799244cfb948fb156ef146899661aea3588b367956719ac1c7da261c423e0229f357d93377ce56264b2c8999635c7591ba6db15))
(br 70
(br 146
(br 190
(k 9 16 0x47ccf3dc29cb32ade6891d6648ab9ac047993655ca435d46758d7798d313e53bcd722cc6bb4c58a1621dee35cb394bcc26af3449353aa52eb4789aa52d72264d5d70f075cd6164fe52f35593c325e641cf96994689841d568735d6228c9aa76f36785596651ced23246d38f8d344c53e2658bcc6ba8e5234cf31e65599e671e693858f32ad0f34c35e0ea38093321687a3e2cc35b5de64d60f4b44c8099e8fa16a375ce4699d634cb326c47972930f74d91153bacea12227eeb8788b21e7b9d6b31225fd9de6a71ee2fd2643cf353a6e5228c699e6a535d628520e5f9ae2fc698bf23de66bac6520b155c6ceb1294989b35d62d38f83bd471b0a36bbac3593352d1b3bd1e252a36bbcd9e28c778d72fcef99bcc83b4c20e99afc83d2e6aeb808932ac759ac4f94667a3c9190f9898e27d569b0a32ad1228d9eef0eb4db5c7591e74946b3859cc648d7324a7bce167b99e42cf721667b24ea055a1c859cd1e4dbcc42ccf53936c909b8599ed75885ba444d94e838a359b24aa88f2fcb3a5bccaba7e23ca3a5b5e521dcbf0a52ca9c9b1de5f8ef519292ae0e6b1364a546d70f651acc1cc5b388a32c8cf41d620b39dd9d5f1d64dd5c35d9e759674b94a3e0303)
(k 9 14 0x2cc9326c79ae4759368f19e8088f499f29aaac3ac9abce6e35ceb47853b4c26aeb49bcd7251d0f2b2b2a6b0b5593c9aa52639d210799a46d3126f31571319eeb19e14b47946eb3fe6b0b2784d88f51ca421cd744d9e29cd328c89aaca5ace0e41c8f28dd73516244e52f915ce422ceb20e75b4d4e1ee69a9c8f2e453bad2635c3ad0e8f51875172f7172cf20f0114e75927295985cbdc23cff64c04758f33ae5e23cbf49ca536850bf8d91b1aed30ab83bcd62296f317e879feeb09f2fcd615c5f9ad662c46b6bc8e0228cf317e28daeeb1de5f8d6479af1b678c7146cf18e9b11267bbc919d667b5c33d4663ace167303da9d051e6649aeb19989b7b867b246bc161617e7326cab10e4da3cd70b997b26021fe75a26a72fc2feaa98a6c5fa0e6b087838f39ba3c4beae9facc799d6324f36385191eab46c2fd6e2245947a6d274335e5303))
(k 8 13 0x3ec6bc4c4a5f61af2989adc4789733ce2429ae3e4b133df71b2166790b33d290931262ed259f1b7d9350db2989bcc44e66859330d743d1e55c2e62e906ba266e979ee99879ac511909110d788a242ae2223675b5d4e74ac66240479b3c838cf3ae5e9192f48de6b11e63cd62850a7879e61d70f3cd6311a2889b250135c5f9926bc6c548a7389374fdaf111d6698b334d924fdaf0714b8993b53d374fcae19efb35c2e8d73894f35a9c9f99e75afe662dc549174fd2f5125ed383bce5223691ac482a143ce0b212467cce45b88f798b741ccf20e33d3f798fb5ba5ce24051b2362cca37d9d645c1c33cb3a88cf45bcc898e64fd36b74287d966b3c4c29cb335cfb41e7ea39cca6daf5))
(k 8 13 0x1d3310ab519237d9233bd0b67ce4779f6266cf89844dd6cf9784e546ef0ef1c59f138d9961d47f1a6931a6388ef89aac99a36cf839d244c809af2f27227df627e264dd136bc6c4cd2f80b2c35d0a32cd344e729b8eb32c99a26ab22e67889a2d56a338c1c2ad4632cc72acea31c839f689aad3e2adaee958cd41631b0d732d63397d85bb5c7d8c7b395781ce62628ccf1fc35d62a91133a8a36bade0f2909abec2ecdc5866f138da5e26ea316e6589326e7f51bec2ad6e518ef67c4e72f91ae22afb10b9890335d0f94c4d6e65894b3c999494d66f152522929ab5e2a0e242cd59f138d89089333e52fb051e6b1b6786d33e531379898c2c5589bc2cfb44c9bc6d3e3bd3746c9b88f2ae630b09326d8e55c4c6396e998758dbee8e227356bc55d305)))))))))
(br 116
(br 123
(br 122
(k 8 12 0x69a3e2b3d0c746ebf5d2ea7c4baa24c52325c638972bacd224c53d16665c3e228d1262bd36217314559622a9311e9b28d3e28c96a628ab2e1eb108da6e1e2269b226cb10db88cb87a8c92a2687a2a5061ad39d8fb34c496268aa1b2b10d69c3d0e1973d09da8d2b65828e1ecb9ec6c486829d0b332e7a4ae830d8ba9444d36579962166759886a8c7f90b9292b86acd3e28c52b2ca29feb3146599970d1234d89b599972187af422a8f0938aabcc77d845d298aabd460d71f21a63c4c88a1a2962a8f12985a2221d3b8a92f4a51586a9da631c3d98e1edff5b24634e56455f65f0ff919314a616a721a94a5b135982964f5d4f44b8924450b45d1e2cdff3108d59ca487cb424f3d5285b8e246cf5294bc34328874a4ae8692d43434d0e6d47c5596c9)
(br 127
(k 8 11 0x2cc15a5e98f134d8234f65ec4c9097b0b599973512648c930f94c6ba31d0b1340d3617b0b1712f6169f07b899212875d85c3c7c94a46843d0d7b2b5991324cb327a46aba2ce4f2b1670f65c9463929878b79591324e160bf95a2c5a6569b8189b26a253434d9293dc4c6490e505353a9435ea52505354a4f72b15a4d5413a9515e864d76530b5983aa4c4288f26c3a92293a58c9aebe44ad473a92264acd970d)
(br 137
(k 9 14 0x10f24a7cabc949661d5f2087a8be4294754fc45412085159279c7c21c9729682324b794c3c93a5a1c49b599a69faf9294446987d5bbe4a28fac928aa892b43e82a5368c90c9a08c98889b17a52992b39ad6c9396e2765ec6d36f957c345695e5997a14abd9283e996b129494ab62a13ef309f69996b1166bd9686b16e4fb4c10f4ae8a7d245f21e71f1170f52b2c324a58786b42d3eb322a294a0a8a9ab2566af869945e99215ec93ce2217a5654530a069b1f29116226cb35eabc1a64f40c59c9e8aa592865a5c4a51a5eaccae8699ee8af92d2a0a4234d27a2a961a32421ea3a287da4be4578ea588af64ca62a9d15a2cc2f9233e53e9b46929324648cb79c465a1d4f90774599657ac44f92247c9f43d368d9288b26c3cd1a8795eb313e4d5264d52214c45bcccb4389f43d3657be61a0fe9308743d164992921d96b121e24c9ba3be45996e69b262ac7)
(k 9 15 0x19234c4ae2eb37ccb4499a613e69be48d13e47b256665c3434e1e818b732c7d2b62a43cbf25ab127c24d96578d888b4c8aacc1a70f46c944ad2669b2d1e15b1119681be488a5a1a691c3d0392a358e9b10313b49e1611ef381cdc14bacbce160a35fbce0634c8ba1679acc8bb2e4e9d20643d971b9291b21d3b0a35f88f6990f4ad967d17e2b8599a6818cb3e8c936a1ca9a4f171a664ced1f3d1461f27d698d32ce4e9d8a895a6c4947c9ed7ef30f35fa8c32546cb15b538554d95d3e464c5596d310b4990b325460d68f6984393e7128c1d4da8f598752b29110e3b94547b25972786a944ddf22fe4e14ec98a8928a386a949b88f49c56163e4a52f45b94a911f2ad3260612b5892b5284d52993a6e9da2ea324e9364c55f61930308ab24f943a5243c9ac357b2b045d927cc5421d17649175297b0d9589aa53157d8870e22f64a8f85c9d66af))))
(br 105
(br 122
(k 9 14 0x559f4559e64fa1694c348a89310e55c567a274932aeba5d11b6292d25a5d558a721a895b82fc6d2712b96cc44ae5b0749c143cd07415261078da1a939489d6285796e55cac6594e4cd570f12b4ee8e26d1329e369f8abe46b84dcfde6486464ac3156691ce6261af1b1669fce61608b46cab96dbc55835d6cab96a37398389ec6c94847d570f27f1b9ea1b5116e12b98c7ca8a53074989f2ad8b2d829274cc8793e47ca779c862227451c938d8f396891a37079cca427e368796d9cb15f28d0d6414f35191b435360e70f1fc4f5584f5e7114152611b1b2730d1058d90d46cab2468d9ce1f3d538ae8fe53aad0d1ae4f95679a221966bcf60b1b8590b43c4ec388b30f9ea830d07e4390f55c841c5e7114e93d087a3e7a4ea1c9593a43e7aab06f448894390f55be62aa50692954621a574d91b15b8fc35074990d2ba0e70f9e89dcf61b1b5384fc6d0d23686bcc9cca61604d9f68b0f1134d94e5753d4fc6c4f9664da0e89cb58a29c9317447a942949d9751e8dcf49d8479fc95225f294cb422444be67294c362ac9)
(br 130
(k 8 14 0x11f15a8b85697c9532c9ebbe571511556c0c58a5263911175570f27a12b368891fcfb1547810e3fc3cfb1555853cf44ad1f0b23e23cab9e91f86c3c8fc6c3e85261e8f2ad1b9ec5676a514e314a7599de1fd0b11f159590729c83896a547d95ac4838569fc9e95a9395c568aaf1f2449662cc14547c5526ef5791b07d448891de65a4e7a8f21623e3f0d52c9c0fac54f92b0a58fc3e1a27c4d9154fb1443d2a4fac58e40c54aba81a2b4713396a064b62b2b25211347629622963e25b6b8ac3d57131561ccab40c52c6d4e2baab21a94c0c14a9f8691f27057a25564f8af29c9f29240e7a8f52c6e1626c83893d454b0d1365ba0e989cc2360e43c57cb512ab588539464d8fa1f53e52c6c4c47d5b93d27aa49f54a8f25a226625292d4f421d63493eaae2ad7)
(k 9 14 0x85c9c539218595f2a2909b63f0d5292713f96c4495a3e8d84e89b27d632d48646159448db1f0d68dac67e1b488c854b0d6bbcc578c92266bac44be272996846962d71ae2b2f3236d753a944c6262ccc913f46a9c98ac5af2904ae762ce4e8f528b3578a74c41d49d47a944eacdaf0b9283cc91b5d4aa722615ec92c49fa9daf2908f528b357829e5b1ad4ea52ccaf6bc2e1a35c2b6626bc441c5314d85bca62612b1b29c9da6cb76bac4126a75783dcec43c4d314d886a36a72369b275aec912f4e8a9a770d275921933135e22a58ac0c56856aae260c94ea5255c4c4e8ab58b5e5a156af09695aab9a88764a53132364e8ad4c6524d52944556d78a8a09354a4a0c2eda42c246732925315adb5e1b070559f6262069384db1e268d2064ce4e237471232912252cce269d928c920f29136b19689cc4d278689b9df1b4ac878b34f853c35922368ba74659f48b8cb8dc354b3b16621c4ea7dde13ab33bd4b270c90da9b13e64abc1bc9f1fcea43a961a0eaa54e855d154943c4ed1c43877cd557393ec4e2af9)))
(br 129
(br 138
(k 8 14 0x569456f0505d558ea2ad5b1111e8d97e5bac456b241de7d5591142c5b91f05095bbe2285aad168d90d46c859522c49b29d6e8b1257c99285a7676a50fb4ad6e20e95c3d62528fb18aa718ab313a53e1a9b6487ca4cb113ac911e7d962192ad49adc7c96264b1456a0aefa2abc9693a1634724cc50fa9695eb794849b1c87877a2d1b56a5aab8282b526c50fa56addf257cafabc57b144d89b24d5eb764c4c4584c6529b8883eca429e6e51d368f8283eadc25296d24ef3ea3d0d08f3ea7491a22a3c6c9d9362a4ef8d93aa3588b312945adc123254e92986a6d9222c1f53d4d89d9fd471b2170d27a51a754ad7)
(k 9 15 0x2564ad3744cd78dd0495d15310a52bc91a6e8a20f1b9cc3411b95a1aaf4d86b21a9b6bcb41164db5ca1c354a43cf3246598ef26d4ad74357a236d7888879e6a513f87a36ff2bc8db5e0a17e43d4e49905247254d92b49556ff125435364351621af35fa9429cef87abc46e0a8692307f4ea964a24b2d4dc9d43492a0b1b51b5d633d1f2446266b93d1fe8d116bd286899feab064a2dfe22d4a43cc9579aeb10ff88a460f388d0d273bd4a3ccafc4df29d9292b1570f3cc47887c4d5643dfea782ccc87843c914eace2650cb70ea4fe1e29c9d64a6c64a8617e59d751a917f8a29222f5929b3e4192934dacd5e1369d0aa8d0b346a4459d75ae22659c3cf335c49a445f9434d85bbe62650d4e2dcf949d160a14e26ca79f86908d2ba4566ff0914ec4c27eb75384ed234feda9b49d3ad71365389359a0eaf868bd324b11667da0e166c9a1d14598917dc9c49a0f130a326d922451a2473b2469b58b5e5b290ff3a8af0ef55a6259bfe2215ec91360b39ba2677b255f119688d3245987f23c94c3d56ff059a7e9ca3464a76529b1f264abe4a12256cc53d27a22659c3cf311a9194d7443d3631cab898ad57cb60ac52222fc9ca6c8d93ad70b16b855bfc64a1e9b07922d36d74681fdae45a6d7b311364a45ea75ae2f44a51a6497a8b275fe324bd57acc2f51e23cef558871d4ab1666b936bd7f8282752c536d78d8879af3d27a44af55e564b2a221e6d7acddd234ea964a2cc46e7a92a945296727024a53a3e7b698d92959b5c55cc60a48459c9c5385eb2566244c952abc4953622d7e2952353947244ad0f63a94ec959bfc4ad1b4953626ca72bd169187fa2c52a74af59b5e1b0b))
(br 135
(br 101
(k 8 13 0xb17c82dd63632c70b82a6c9292986a0a11b291f4488a8a6d630d2a3157cc4c275e63e62a23c4494eab46e0a11f9dd451b22c8d94645ac49d86a94919664950d16691cf54e22c7348d622ce16ff1115589db24ab3f8ff0a33bc6c558bd112ab98a2a7f858c92f41133d236a2444f2ab1239ebfc3262a91c348595b48e7b1b5388d10b91af491a661dd1185a2aa54e855cf463cb4519164150da8a9451cb1c2ce62250b51839a231b31c39aae673148ca2839a6c46cce5a0412ace68d4341cd1b2da8be45461a445564ec5562f5)
(k 9 14 0x45bfe4a8a833af5eb230ff11a545435ecc64a8a9170d729e62bd7a9292953125315829cc116b131476315fe4352921a43652f91f23253b155788d22a4a51a9d05b90f157c83e8eab72348fa1e0ac563c4c29d4a41dea89885a2c58a5c869ea734d98ef325226c4551222d6253c4e1a0f98ac347ca0f292263d47aa26f9539054a60e77c6c29dea77c2d5e43494a83051114a5054694a052ceea2f5414ef58c6daea305898b073bd5e4ec9d29d4a14f056b899cac82a4b437f839a949ec4452a227ca741de8625c839cea235d3141d52b109b39a66a72227cb15ea2620e7314cdff251ae35e62225514c54b05053cf5112b2a8a73255286b94f33136539cc47a8e62f520a52899a56f588c56161f28fa6c4953925eb6a725b077988faf492a1ab110d5885393af54354b4110d7fa0f2913146c83d448b25297539624b4a8a250710f3162c1447ca8cc5298283d8a65bca61af920e949292b52d828ef252b77cc5626ab09b6490d52a4621ac92ae261d47fa4ebd1fe6b8c71dd228d14b154e8f323423626ab1ea889fe256ff6490d8a3d4519ec5498a8b08b1ed3a18a8b55c4c899eaf35385665235c98a955705037c954e0e6a731556294bd4453af51117a86d3142f47536a2c9497aaf92bfe16b3))
(k 9 14 0x1eb293247ac4c3d65264bfc7f8c513e235e69d7ac442cd1332cf50b346a26f394c34648f53fd561fe44cf31e7117aa347988fa8f134d93e44492bfd56f91e644d36c94e8f30ff15b31c7e269b1f226af9227057d9e69f0974a5fe3fcf58881d62697828f32b5397caad8a41494bd40f94fcbf517abcc7f88f7ab2c7c95e2a4977a88d1f27d7faad62252f5434416267a9fe9707d2528d7fcc44698a7f8ff0ef79c4cfa2fd132267fb2cef488ef579390ff6583f95f3989ca427cc9ae8aec4d0a09d92a1b133d6731f4dbe5271b0cb16e498cb2ac933e8691f449a465a2367da383e8d23aaad5b13828648c92ad5e2b49d4d82ad3a6715e26d3a934889f21ccb26aab3ec4df2193270b7324ab99966af04a445cd4fab109f2acb73ebe67246c94a768e64c4df62531332c4fbec2c53a4fc445b865a4c89add2244d3ef909b59b25eb15)))))
(br 124
(br 138
(br 101
(k 9 14 0x1ee33e367d3fc4a90d10f5899e7d5189333d5aeb2365587d1d68da459f1d063a4cab19e55a447ba1e2624cab7f86395615ac743c4c349228ebfc8991387a36f5a89fca3a5e9d93b51e269188d892ced297bc4c964b497bac928932e95b1ba982ea3d2f112a5325463ac91a563ae3e46e267d1d689ab45691b28c51bdcaf0d4766a23b13256f525e43d2f1471b7aa5755146a9a463ad1d9586d1263f975ea8f043a965a294915e95a31e3b1f0a39c91f2fe370da8a6c48c7dc6dfe2470f46dea5448b11d2b63645b1c94bde26b718e8d849c6dfe46c58c3deaef139868b321c47b264a4349ca0264a1c378cea518e8d92b406c24ce727d89889a572f21b0f759252024957a48c58ced2f8695c4365e4064a6d7f93346d254bc99a5e7d12a51a5f2d21e64c342cc8f267394482ea6ca3254febd7a8518d69320a51a3c9594689a842acfe415267d07fb0a563ad3)
(br 91
(k 7 13 0x8d945545393dd1b0d22147d2ea0ac74dc4c26cff9b8bd14e4152628f61445371d9588d82b4fa48c6e0a9322c54d5f8da6e270325227c8992b4de0b1db0905193134288ec151356a2218c0a2af89ca672fb0af4a94b414a50934abd65625ef5538509eca723a809926b89b4c8e9a63ed46137370934a8d72b47cefa589fcad1f828ad4942b5022951d448f24886b3ece626ab)
(br 86
(k 8 13 0x599f71d3fc518a357a5e8dc4c2cd1f3ed4619f2b272fba588fb3e5e19f2f06b2be5f67c6e26eb1d633ca32ae267d848c952f59c9c2bca37d89302ca049d57a8c928918daae267f07baccab7f8933ec3c8f740c95cbd0234acd5e2bc4e55e930cf3e90e9289322e5eb311b3e8d2ab8988f2da87494f709729c0d35154e36936793555c4c6399e59cbdd6c511355bbc7b8c726f1b898eb3dd6611e97bac7ba264885734abd261d689c943acbc7f98e690ff46cf31d648eb40c92a363ad1d88d2d050f29291f3fd378dc4d569b)
(k 9 14 0xfb3ac2555609d648f752a3b03afa6c7aa3ac51ea4bd3759b4c599366992f779f62cceb9683fd136389357bec07d6795f139a98aeb25a3ea1a4f9923ecef44d7a4143ae6ef713e64c4d8e9b1ea3d52f9b90d3d54e2f5273fcf5778c917a64a6ca721a1394d9fcfa9f89b4e36851d619eeb2ae4e40cab3f895a3a64bad8a3d51f162639565f0934ee07374d9de12b2b3bc32457af66e2bceb95cbc1863a93c15a63ecef0bf7d8fb26a93bacd380a743bd3a96a947d9de1de95b4e4e40cd37f90123e95c9c9b256d3759f4939de6983caccd34ebd424cb32ad364ada633c81aad2a1d6599a6751d6cf978eb40d7f1d8880912964f2b7bacc0962ca96767f98b0312d275ea4892f4d98aeb025e7bc9e1a4e9d43de4ebda28c913e27cc94397497a96bd7a9234ad2716964a572f13b95bdd4ad392a3c46d39898bf2cd0d0b33491146d393ec7c5fbec4e91d8d87d9cc4dd61670144c8f9f689c6c8fc442ccbf75a2725939033ec92a73133f90f4048e89d216024de36928eb44e72bd09d378893dd1e445255fa94448892149d57b2536778f50f564c3421e8bce6023d4eb4ec52c9e4ab31ee8d91b3ddd6236f53ad4e2949dabc97bad6615f2345c3fa2f1b4dcdc1f622928166967d9c8559f51b494a5938a5a1cab0febd7aa3aef1de4f90d2c31d3265e0d6509669d25f0d2765e9567d9c857e1ac992c4da6a3))))
(br 123
(br 146
(k 9 15 0x1d689bcc79c6c5986591f0d7592933e26172cb21aeb80869ae45297233d0e33cbf4e83d8d28d315671321a4351a21a8f6998aeb79d2c809e63fd7a44cff56c0c21aad89880a8d7e3acf328cd34790110d7589ac36568f17af310d9588d489fead59c9c44c47c5c47c0e563ac8745d03808eb1665be46af96794c4de62e48ba3c5190147c0eda26c93acc759a61671379a067b12645d66315e6698d32ce4e33c294d70114af381a3c9384dbce06a34e8d30d36589f51c5c958eb32e02870c54f847c9d4b95821686a5b2c4996651bac2768f9390ad380a3450d1334c899d6b34293b24c22e4e4add6b327695b4d1e0b380d0c95b4d967507baf8eb628a34d88d2e22dcd3ac9815c6bea5428b9234368b3afa9696f3868eb46c358cb14381a6e372b21a89d1c599623aca526d3af35ed14699e632cf30f332cb34d9d7432dc9897275b4cc22dc8d9725ea6c80ab28d098a1d96435364789f59b4d0a4ac2e52651d0c69acc8d94f809e653d5a9b81815e52a3d170316ef313a56a0626ebf759e6a311ed320621c8ba3e5614647a3486a1cbd2b7177593779ace4f2d1d623da6658eb48c3d99713598d327e9d88528cb327686eb11e0eea389a6e3ad1359d1d3e1fecb0932ccea4350e50ccb67baca189b0d2b3a3c4c53a26598b724d370356869996ff206af09b818599368f24da64cd96b92762768f28e4e4cd43167278889dd6446ae63eeb80829d8b4549c8d93a9b030a3da6658a32757e2ce4e274c728a93ace26a509d8988549d424d52716653b150243529314d209f2f50a1367b4e9035924e4bd3662d14409a44693669a94c2eb1662fccb09eb3166a74688710f032153626ca70379b54a26ccb16d374693a8f69ae5e75d)
(k 9 13 0x9f8991a8507b8991369c4444ccf7590f444a1c4d66ad1d615a1169f3ea051b111a2867ab4fa9d31e26f325625698b2e2e09242d1636172f314a5cb2e3f0502cd730f65842c5de615a970933cd3626dd68549c13685acc0e3632d3123679c9c286cb87bae3e0ad75859ae4a1bad970f0f393897ab4cb3cdd71f26ea1a9e2ccd3938d349c4f8c724e633cd1e23d9f4375c46032d192256d35b9430f6545295195d545371309f21c755991328d9eeb5690111f3714b988d393c4c968ad28c50e028f93bae220634ecbd87a568513e18c9347867a4d5a50c9b13619f3162d7495a1e44d3f4542bac578eb2bd4e49d722fc7726a1150b0f2b44ba4ec989a8e361a6850854ee5210b2f0b326cd342cae8ab910a0cf42cae8a1eca599e51924a8ab421cd24894aa2a166a1a4b92a26d94c4c949295144bcd494a6b752492d888235664bcd55a2b64693669cb49b846a7c4fb4ccf95d150aeb79852bcc4996ead1435448ba574534c9214397a6f454b622611d64d8a50ea9bb0896a6b01047b4d4ac93ce222349b2dc278b93fa4d5b4b14a5b9314d52d0591a51a4c4eb51569351433acc4a1cb622970ea22669a870f9888d2dcd39491b50c468874d94b3b11a14e6a69bae5a10e9118479ac4a19415866a4ada67514396a5e244872e49b1b65701a28a1c3c958b387a76a525646d2b98852a1e76b925647c7f33cb633d661367f9b9014ac16e3e67bcd0f132528fa56ffa8a15970d))
(br 129
(k 9 16 0x59a27273143fd628988f2dc428eb2bd1e5bd144291e4eae65621433d7a8f2dd222754334ceb798ff0b331543b4957246731356ca43aca779a568383d96f2b19e629433153aad16e6795ec989ccc28d3a574ad052a3ca34ed155e234147454e8ad57a6c428f647b4d722568f11e5195ab39384e99f4375c042de621457dc6c5187d43c915b82fc6caf56c4e523cc44e522871349d9e62ab64b051d6959f62acad28e2627495a26b75388f28c3d8bf479468d226519feab08d1bcff4e68628e8f69a9c28e4a44e729385d2fcf32b53669a4c95a0e26caf7d9572be261262d913559169117e2fd3fa1a6d4eb79485f2b453936598b75fc941568b56c4c29d253c92a8989529d070af99c951e29c79a0e7da552525255c4d6f450fb97843d5657ab4b789ce58a13a5691eb909cc1cf63ad1e3ad464a55a8d16695c9c3ac273114e8af8dc4cf60952fd3b25479130b32ac9389ce55ac56784da86ad3cca1a3d1304dc951e5bafc5b8fb9393f33e86a307f4e8c5579a62cca724a9b3c83cb3d2a2bc4d95e2bccf2ac8da59e4579a69524ebf4789f99f435187d93663136f3226ab5bd16031d1e67595e4d92b1f61631155d0cb79985552648c6c8eadc49ab45c8a1a4e3b07949071d64448523c49956ad5cd0d27678af11a69ae41664dab44da8e862e60f0f15f2ad3650cd316e69abe8a4ac4799f43759434ae4f111e65b85bca4cf3ccba51d4f136166f32ad1e67d0c26c4a947433d9a755889490d6378ab3f8b92459f4356c76032d)
(br 117
(br 98
(k 8 13 0x31ca733c29d6231caf33e275d15e24d9e272a758c347a8bf8e9392fe1a4049cc5c9c86995e2acf34b2fe030d0811852a5f8c91d4ab1a65993639a34f2aea731d92a3ca193992a2e2872708f94d03398685591f1d1570d08f2ae3a31cab0af95a3e8786ce4564798f88faccab2be1a8bc969643ccf18e4e56667c75259792f15f5f2ac559390bf1b4993946d4ecf2a233cab9cc7421e1e678978d8a723e872bc49b3c24d9e8faae730d18e5595e2ac8da7246cd69313aa767c9626ad05395646c4e720fb0105d2151a4e8cf29d5b139a91714e8d98e559270f7454ec4e4a0cf80a3c4793624d672f14e67a54bf2a22accf9cc4e3a12655a3c9f91719f1f9c887ace968715a6395667c4c5154e11bacce491d151eb128a24a8d3dafe1af3)
(br 105
(k 7 10 0x9b88f95996214cb89ccc197179290f958cb3cc49a4e879e6a32c61a14e29e1e9ca8ccb89ca48790d8988747413eb393a8e4a0a393acc27e1a21d1f2b1398683dc353f1388886caca714b4366e52e568f798ff14e518a758c3d9701)
(br 77
(k 8 13 0x10d25a2727586b2c96a1af30932c51e17a53c7489c3d462fd0f2724361eb111d44e5e7fa4d961272f4350f12687c4c86afde72913579a220f653c4479cd67e495358d8f51e71d1616589f9849779c3486ab6a210e8f28c2b6a2930a38e8a324cb186b2c5287b469254350e4451b44ccb49b1c2b4f343849ab62658aae723cd25166558ab7999632d47390576494a852a29324a56a743cc86b2e72b196c7c9288fd74ab88886afde687879c7485030c765f114968a2b456863c7d0b2f23f2508528c618fbccad90fa18bf95c465a14725113468ab5ebd425263c7d0fad88f31e5e55cb447ebe5592b0a71f11e569974b438cb58894c3d1f518bac7caf89c367301)
(br 70
(k 9 15 0x25a10a9ca9e1acb2263ed1363888a3d96475113fd1353ccc2fd25478ab10f97a26b329cbf798bf1e687a9d461ea89cbcff11e51926b121a8ba2617f138d91387a9d972905d2b42fca32ad124e94f118e851cfc51c6c2fde62fd1e51a764a215252b65a28d3511e5988f5589690e97658cb51a242b55689946a725a28c5391ecb86ac6724746591d799742cca7799464b51d14f0d65ce48ea1a28d1d53ab6a31f09cc7c9cc4de61471f9288fa267b23e224951d1463cc7c8ec4d5a25b5f09797a3c4f91e0bb1d97a26f315189a4a8ea5aad096c7cae25f452a24bd7b278ea8d661852723a2ebcc28e4f2528a4b6be93c457e43c436c739116494f345021e3f39868ad8ed44978a323c9ca5e3e2c61e4457f2d65c0443c89ca48797589ce5ea28697ab455ce50f19717968a33cc23d1b5188f1cd96227617997432d4689ce418f1f3ec63c4ea280ab63a3cc29d9632ca751ce4588a724d96799468501e66a9b90f5189ab61a27f1f04ebcd7e49d470d45c28caba1851b26364ec4e4acf)
(k 9 12 0x28c51aac28e1a898a8ac73921b1b1472d8fa4c798fb15b13998b32fc56946ab8fa7447966659464455e227111665fbcc5fa553e23af33fc31ca39cc7d2623c89ab44b5398fa8d570115e4450d47889a027d5191143c51c3596b10f3959433ccb1ce63e2364ce5efb2369cc7c8dcae228789d0978d98e28cad558a32b53b1d89865ac446d1e43d96a32fc46ea2a28879cc4e1acf10113b1f56880a8cb147858c6cf313aad080cb50d58a3d8e0f2a8a5b1f0a38e851c34ad3c91f28d2f96c0444de61e489c7d5a51a75664444f8bd80a8d7e236a309d4355a2f547132962a70d9b91d4450da18b195a3c40546bf678b12230124a88891c4602bf162ab0c639b3c27c8780acc4791311d80a3d9e11f1f5591f23b0159bcc808274754fc05665599ead15622296aa31f4e95723f412f44e94a5eafe0258892a6e50c8ecde028f0812f602bf67a8cab27)))))
(br 105
(k 9 16 0x105226286372510f65a0f2d125445ea43c92c143d61f13ae814713ae984519172ae27398e90511a5ec9457cb56229c57911899ec778f5838509393ec752589a8c4ae1e1eb374ae2249479cb60e8f4eccc435e63cc858392f41c26cb789a5644d967991383dd421b13979e644e0e85878f51eacb10b2b16211ef5828af3fcf542c1c274bd4748ed74c242c4e362cd139387fc1c3fc6b48c341033711a9b51c748da1a83bd4474f550857a8ca7598a3122b786c4e732908b2ae0e3d5e627c7fa228f256475def3938a71ea9b0af8389f899ec6491d3a9e63d556256af26e5e20e92bfd2a49d1d3d60a8f1ea8987abbd3709a9f53f13ae84fc4c579eb5b86a1636c510a51a0e3d6222270d1468994595bd67223af324a9ca23230f59ca230f12b42a9621d05296ab5c8ab25291a8ca088791d2c92c15ea4154b8ec1e5a0fa9f20a0d655d2e228f15b59a260f588a4a6b77a8c89adc8e91d4165627449a7ca311eab77bce4f01)
(k 9 16 0x7f9eab14144158a9b1055b90556aac1fef547d2658b2c3ca0a3d5623157e4dcb91621564f97d8af549df677bcc2728eca5363143fcef62c75560da24e5215d499d49f62a6d0a08d27d8a9b04d6727d26d8a4e49167aad5a2971d27227248a4ebb1f2c5960a15fca45c8facf13e2152610b5d1564fce4fac579c4c6292f46c63a3a21e1b395691d10b0d18e47e37051458dca5395b8a70af5399f070a77ac7c25a9cbd63eef21a0b786a15394490d5893a26c27499bd6bb1b10d57ce54e67c4d4633d1f23e33e96950f58f98a56c147aac48f8f577a8c518a73151d5b93514e3b8c547deab70ef3e8892c452a74eea39c829e1a3fc33cd58a8709186a3a9d56c4d561114bd37010a346851ce5114dc7c22d1aa73143d8ba4050a20aa762a22274c533d5b2b18a14e67cbc2354e4e87b67ce5461569d12f4d91655b142750d3d89155b3d5b13598c50c533e3b070b9828b326c82946ab8ec7c8f851a9e3a2149b5cc3433e3a2ac9d2c4cf96867c745899f2d2e90d19f2d428276831f14f3324e2868f29e6745888315664d9de539e4628a767a1c26d4e77a8e72f518a4bc62d061a19e97d463a26cab13655b142751b544f6cf9a8ab14e8b26c6798ab318a42d14174ad2146759d4652136559f426d8a1ed9f1d08b26cab6299ef50f626d6e6299e26d470d9cc4de617251cb45297242c148992a51a7288c748291322c89c6e3a22ca8c147928e1a2ac216a28d7aa9c11a55bd4f225ab92562147f96bd60a17259c149cbd44b8a7458ff0d898b90b382a1b132229ca5af551c041928b21aa35292d08fb26730d4d95d2664cebb114344d88f2e8a342cb5eab122644c64956b910da89465651155bd4fe44c2b52eb90a8c352d42855c4c39a8e72f546b3d970f))))))
(br 130
(br 105
(br 131
(k 9 14 0x1de26ab2931b11355947bc91335c8ea266baac6ba3e9247449bd447956d79488094785aac5261694a4d732d256524b9908ab0b9a38b90e3499fc2c24d732b9691d1ea6ba3b291ae4b63b498d9cc46c8f9690d46ed246c85a022630b2570149cb5725448f91e49c6c40491899722dc937acb652850d7558937f8d74ae3635c86880bd4d7558d7405ff211e66bcb51247c474e288aac4782b4d26155cb42bd1f6bc6e921665194e25a89558b19eb2d2572149c7c2ac6ba24939686bc96430b09fa563ba4e5b015cd2c5b95632d4e5890d1eccb2aea2049ab652ff1265889394d1456a3b518d83fcbb6d1458f94538c346294e49c764208f85a9489adcab31489ac48e8339b4857a9112025d29ead2025f5ca4e5aa92569aa4243e622566b9c6922ac4ad57130a547888a2556d7968a315647abc44a94ff12a5591ed75e84591e7108b24c8f9592b94d863a22c8f1aeab0cb3492957a4d5b15)
(br 138
(k 7 12 0x1f4ad2531d0d7478ad7f898a3cff4489b23a95a9443936c721e8e84da4d5aff54851936a3a3a6b95b1309356cae532f07f29c9b8e95a314a3d253e2bcab29ca327dae2a48989f4edaf498f84d95f47c742debf1313e51d6e47b5c8e8c523d5e6bca6571b1de07d4488f2a444cb54b2b93899c041f5531f7f877a7c3393e52cac1e4694dab66225698a7a89263290b723e568dd25af11)
(br 89
(k 7 11 0xf71aea708f62ab418a9b638ff4f8c5558892e546216892563d4b9a5bdc2bea2aea570f1015c8ab628ab44c9c539ee53e170347c94234a511e23e172714af73a83792d47cad0114952a5f0f448a514af714b0f53b2c87a421525c91235c9e022b4a527d037b83491240d2747aac9f11ea962880bdc3d6bb0f40d4f11)
(k 9 16 0x10d2e44dbfc929522dc7ac946b9eb11aec3c4d88f98b5d15242c3c5bcae2623d0f7f85765288984856bc6c9e85ca3e4a46cb732e5211f23e675d88c9c28c80922b78988da4cb724aab7a865a23015c855c6c55bcc47956b713649d57116bcb47ba062070d798c52b70d5391b156ad0f78698af311b8695a3d56ea7958569e7671e6c57781cc49aa5e69b2361367b24c9f888499292a4de9b27de6224a95bbd424d4628cab1e656a3a9b3dae63e40462a03590b18dd24568b15196f29222798f313f1b40d8a7b0858d83d6931b5b82faac55adde629c47e36a311fb192b47eb247e4eab88a25af3f113878b16b91329c5894ed75b8c51025ca9c53adc5c94e8f881a6cb995a4d5a0ab569a423cab538d729c8f858ff136c72a28f7b86ba34ad629627915a87a0729085ab526b909b2ad0b87a264a27c81b5c898f74d893b15aead14e588a7878b944ca756d1489831556896b9732d8885c9214da4c4dac45c92d47a2490a5a17e663696442e431d1363f8b72ad12434ab26d4e26d630f0937f849bdd361ee93a6685a4d72ad65cc47b91b3dd363cccb538f33dc79a9c43d4ecba890b11d23596a70fab1a484d89b23c4d9d596f71963cd118f91b3cd1147a4c7787d6591b2230d4dac5524b4a8ad253cf465bdc90a5a46c8facc7c35e7a85abc2571147887c95113cd5647d2b44e363bdff33079c2c889e71f5591f21703125859118fc3d1e47cf544c30a06d78dd251226c4799679aac338f67987b6ba8c46ccb95a3a79a4c799ae46cf34786f21c3aa3d970b11e3cd3643c9ea42f31272b65bdc4451b4792179a9d72a5))))
(br 129
(br 121
(k 7 10 0x27a92d244dc528c5acc9566242cf77c9c29e5242d4a0ef85d2424d6e5997f299f894a3cef494a567c7423e166387ba957e2954e29c9fc2c9088d9286b1365f86bdd664a45394349d0b59c944851a548f623c8729c2daa5672b3bd9eb916911bb4a9347588b7628518b762cfe5217eb3858958f72d0b995a5a42e37491732108b95ca59ed7)
(br 86
(k 8 15 0x2373d314f71ae2bc4794eff35e5624df63149389ca45497242e822bc62aac42d56b918ad7a48a28c524d565b81b471a1bfca1d154f2b18a57bec26d6e53b5e533f18a8590b1fef76392609ea533fa1a9c2e6870b096a6cd226cf2c55589498a91216d70f79490b3dcf29b5bcc496854cbd1657a163fc49cbe5791e445257fa4dee227490a4cbe263fcab25293928499a6236962acc1f631627295787fc6d5635cab2929b09395a2615fa2c6df729126a95bc5444e8644c8f31d5221743087a1a4d723bca90ef2a526b988895abc5998e1e55657d478dc4c8db5c44e86779133bd26b9a4853c4c8db5c28ca94391a4794348acc8d893da57248aac2e4af959f609162abc314bf1b89a4e52cf)
(k 9 16 0xd710b879af3114e6290f476167bacc8e9aecf1f63ed2208a314e34712752bdc1c5ff29958a56b857e931d09351ca3893afd263b2b292d78a9271f69282e8e2fba4c749ea8ea4b5d9e3ec94c4c9e9ee4fe528a92167cac468cf4552949a4442d154db5d0b1b22a23d9e3ec2a62a67c4e3633c59ca64a19f1314a539312ce1667c961e252a713f454a4a9636b12528db3daea31de3bcfb529214a5454c5364c4a5115499167d252af898a4a3c3fdee9b1297f885d247fa8b294dcfc2c3133ec54b490d90952a4a94585fe52889286794dcc43bc5f2533f1ef317f817e533f4c53652966564ac52a9ca28ab52bbc53c4ca19314552953a169b8790b10ba484d94f2b496533f0bab0a4b31038d2513292fb8d8a3becafcac4ae532fb0c563a0eaa921621a92bdc86c2ed2890ab44c8490a3692a268ed24113258590d495ee4958b312264750d1ff259fa6329028f618eca549253319589b22ca4c6e2622747525f7154884f54e3150b988b7a7f498a9e44da1651d0b071a4c5636890abc4d2b4fe360fe1ed4f3f92ca5aeb71de33cb389867c4d319e93729c6795e2bd6e33cc5252af3dc4c33ebe26d5eb98683e8b333d735d0b9ae91314f3194c348acf65626cb322a4d9663fd4e67cac6284dcc62aef878b70ef2de7f3d16e2374727e98ca546b10b74db144794a6288f28dde4dd2b257315bc543bd274796625ac53d91b51b3daf11)))
(br 123
(k 9 14 0x11e5fa1ea521aaf14ab921ef52625c91b09f136b798c94ad49843deb431725685cafd3f2551c2c888af27d3f4d911136b7318b933caf2142bcb94fa0311046e2b292e55ead0be8a89b98add262bcb92b44555e5cc0546fb0b9ae93531446bd6962e64e24d4349c94abc548a994bfd5a15ead1154d95e7a973117d823e967a9722e64f2585acc49851c3c54867165272b47836cad8e31c08d47cc52799a2424e98cad014793b49e1a2569363aa54a16698a3c47b3c2cc93369644c51e26c889f4a58d9432a61a63c3c948a533c5492b93acd1e63c05ea0da892a443e63432562b490cae628aa4c54927141aeaa2a9a1acdfe256972cc5683aaa56629299cac468bead98a4c499662cc4c52733958a387893952b312f4ad2549ed29309354cce02a512e24e8f256872a56658c428be8d2564ae9ea92672749b3d72cb08f2a60223c47acccb9385145189ba2c854abf12b4b888d152152b2c2fe36958479274bcad96cf25642e4a47c4dc952bae90d21a9b12942a228da293d93acd72f3)
(br 135
(br 101
(k 8 13 0x55c544bb3c67acc2a2458e6a7989138a850ce6a759bfc80839aac1cd570b44821663511e43fcb323ea28911aa9539330a89fd5698a242a55686c1d6212f4924ea19cd0d1514b91a0d28da491144aad9ef511b2acff44850ea2a7125444e654ac439a5263c2e6228c6395631ce3138aa6c1cea22a27311aab67899946ab4485388d67aac5894e67c6cc72a29694622ca31ce3689a489722d0b1467fa368928a1cd362928f51916b1116167453988d22556cf54a9459a162acfe2948d0a3ad9675d0670cea3528b346cb51212a266a19cd1aab11a25621cccf31cec61cd138d9130e74396a5d9eb9)
(k 9 15 0x8d96e7315a097869fe890c24290d38ca5155bc4c2187794f313995a13147ccc989ce4a16d839cc0b94b9528f959453d60e2e4f58fccc4786299e6718a67a5ca63d4ff12ed71aecf3191133c2e95119e539634938c1ce7438d8a8a345451b352a42a682a88516a6a8cd65205f3f962679f4d7a49c43f88b0e29726d8a47c8a9c5254489122d4eb725a8d894b166217ca73160e4a62a1593ca36a89c59ead89aac2b69222ea622e52225010715bca46b94f3133e1a5c9012c4cf1154496267c1d25558f544c899eab7222d711f41dea41e264a4add25aeb11ae09631b5eb683a9c29e2644559243352f3516bb3e3611e77aacb90f58fc6c67a625c931172a547c9616a324a889118f9110e25c9560675c9ecab88c7d1211f1147d8a1726291a54c1c2a6bb11538ab0aba4a525c9530715622d8e5cc459e33c6785ca9ccf51cbc2ad9e29ccf51c9433d15a48cf234c59497219d5707898949292e546524a4a25292e51f2585acc2530745886a244bca536638ef0efa4c7c99a4a2240e3494451262bbe5a44e535b11f314b977cfc538a3a22f5588f56291394c1d5649cb90974d9562e61689216a890b4a516a718e3d527222a955b156641c42d1b39916a718e5c8c72e4f645acd9ef3))
(k 8 12 0xf69f18a4999e4a4cf315672b2dc0b331498a558a3a12699a94b380b2c8590b7d8ef4b86593b5f9df0b1525cc054a49c24d5293c044ad499fc2d6617245bec43a5e85a564ae4eb367bcc2569695afb888ad1271d0ef95a0224e3a56a2c948b124d532d65c543fdf64dc7ad243d4af3fdf63fcad8faac52b2e662ac9b2b4b12944d9562932b475961369f2ad5b1509194952cf89937149494b948c7d2b22a5bc4c4ad1d5292b2271d8ab2d2616297162a50b949e562929bc75f651d3789b3de71b)))))
(br 122
(br 105
(br 136
(k 9 15 0xd64f4ba89a6c3f885539364ccaec5475a2b3d47a9423d662026b3dd3635c4e5964292d4e8d06b8aa024f48d539eeb71d6908b33ac7b898899edee9f20249592494ce4aceb9e88da2b2b2728ac74474d6c9979072dccb9089b32dee9323e29caf8d893c0435e6e93c54474c9a59ae1934b75c7d4613f5b11f64d2c65864d2e3eeb7b8a728c28d1246d4e46d8a32def310939ef4b4ad1a4facc8da5646c35cad6e4f94b4ad1d2573d64c5428d1a4f895a3ccb49baebe630509765680853c356e435921ae4f0c9272d75389ccbd1f23d366b09b809926ba8d1b2907f9de8b9e885d748acf6561fd3d42cf7314839de216564b8787d27493a7e3f97499a7e9c859ae4792a68a8d808a921a8909b436728d6b846a1a4ad1ea71fc47a747ba2a629a462aa53e3dc75d141fecb29e2a48d334ae0225e99b2def5d136959d62155d7b8ff26e7f9b47f9762b3d18a32d137bc35928710735d1f998732a6361123cd7462aa61e47c8093f130eb80d2e4e4349d18a4ec748e829cf3313ae7a5d11243d3a22487d6c8fbae7aa52969e8ef47e26458a344d6e12b989d73d87a367223eb329635e3f079080f25d808a49e63b4b1334aeba2a63b212723c87107d6ba24a9528a323ca99e4bb3d8aaac8784add68f4fc80bbe964fcef1e47789d14591a9cf30f11f4ad1e4f89ca7c4fc7d0f53bae7a26ca741c8da02d7093bae82224a53ae723ae8a26e7f1f202224a58fbbd4614f334a44d8afaaa932ae0e2e48952c7e42f3)
(br 94
(k 9 13 0x93a3b010b33ad962263683ca4ac9011073fc55924bc89a2b1b0958ac1e525d1d63acf78691f3de4248490bcd07809233ad2f11f85a271b41e52095a3cd794c6c2549d57887255564591e283334a52f51c1e2a7121a8383acb365c4d07949491af2911d41e9235e527f8a8f341d274851580859a1a8ab2def610aea6d9247c839ae41dd7294e90f46d5d2932715e1672747d2e164ad0b2930f7b94b10e7b93317cd6891121cd274ab260216647c04d70b30f28f8793e6bd243dcce0c2956bca41e428a54fe26c8f44b262b2511e4555623cab26ca39490729483c044782bd1ea3408fa28c8f3cc54fe11335adc23d6622a859ad6ea51e621d9644c6b5b87921d1eab26c558f62026b21d1e11e6b5babd120d6ab0d728a027b22a1ac77c8d158da0e8f136f313643d664549b3f8a51e51e4050ecb14a0e2a5b790fac871246594a55980a8d3b39)
(br 100
(k 8 13 0x12a7b08fce61a456cb2f0809ed1e41ccb495271d075c3d135191324675c05159285061af727315658ff22b1d8d98c8585d8a89f11362a6c86a2aa78d915224f709544e367b92f495398aa9d6e08f859ee8922a7f21e1cd1b11d3794a8f8a93d454f786a9d961393b91e891314fe3621a899c88123c4d9be2aa721686a0246d254e62a43501454c67f51cec44d238a889a1b1597a4a4047bc347f8a09b50d97c559614b05d42d065b0114186c560e870ffba913b090d1d7134565e32cd747cff44e364fd1b14628d0a54cb49fc560e2348920e930958e89528d1b1b4564a0af85a0e6b13653c4c83a1c2cf2d4760e20e812248d86a8e7329065a3f235398a4a451cb60e14a75cf451cb451ca61647d2708f51cb6024b48589b28e3f3909b51ca61af3)
(k 9 14 0x216f31fe89c6d074e8f38690d44c4fcbb0720f010a38f99610aa383bce5a41c83a5ed78a8eb0fe49cb442d077999651a7449907518799969328c8b0d9c84e64b01175798f335e364cd1b52e4a2dc8728e730b27218b39808cb2de57130d7978a39c89f9ac26e7f2127eeb79c3414659cb4c244ca3428a711353a1552314b327ea79ad0d2562e90e29cd72f2ce6286f59c4c23c7f6b90ea39cc1d1b29094975155398a4f8aca5254a2aa75b8ef2528aadc75a2acb1219488a98b4b55c1c75a164b52183bcd262ac9f9d6f311341c146ab83c56c34920e49ae452e363acb393897a270796895c1c95cbe2b290cb2dc29dd6f39e88399679a4e5e32cb78991529c3b96655a74839d69351ce5022e5292a49f93f839664fdd61d73d39895a0e35d079fc6c44e52eba58eb14665ace4e54d445b92365853c8de683c844c486bac94c1d260a38f9af231565191f0714665acd3a09b35e1e89c8c65acc89c1c659469fbad4e1e49189b29dd6f314e55c1d8b3946c74799214f54e4952111f79997394e898b2d257b92d276a3c84276668fce6261e64ee731f042c3e5ef78691b0d79d957250a332d0e35d0f55ce492bce161730f1ef0d4549386bcb6161573d2761e11f0f35e2b2510d95844cec4494eab87b2c55915a4973071214553a44c89c5444d5619683a046b43c2e5a2270b1471f86ce68223ccb0a790853b2e2613347e725ca75473b1265389329e7a147394e8a911651ce62aab2664363e1492e4d6a385bce3aa5))))
(br 117
(br 136
(k 9 14 0x4344996264d143de5e224b9236c98f9474051f95d74a4a52475931511231caf21c579748f9e5262949f53ce486a6225eb93245c879809e62cccb6497c8fc3e8a31cb32aca30be934042cf1f3ca3687a9e728d13d8a9398f91f46823e2b3d4a5ee28a8d4344794623d9655cf5624ac6391e80cbc4688f17cae1dc8f17cdb1f0798fc752608f3eac428d624987b28d4f3f0b111ec90be87a367a47e1a11e938e9e427c3ca3d262354e5144fd750d58c6c19331aea1a2e67af7afaa463956324abae95d04fa34c79f8a5579ae0220287a521acbf1e572496d28d4e8b3a7e4ea1a46d1415ec93e8634487327e8d9f5535d589254344f9922cc9f32459c3d1b4513e1626321c639ed535d7b8f31729f3244521b6923b3967d0c958b9a2858c6cf70ab449925508b588c97baa411eab4491b2a526325ee3dc55679b45ca76ba33cf7162d786832cf36394655a245999693274a4a72cf8ec9ca5a7e4952949d3a4c529868a344c4fd4e4fd1654e1f3d0cf4f88b799af0d9c867c74678b335d573d8a90143c31cd29f35c89854c7d461628947aac4cd133d8a194ca19cd1e23a9cc3546cf053c6e7a8990d31c29e7b1b349924cd3954bcebb0b)
(br 121
(k 8 13 0x2c46798a85b24648cf42d7b2518a6792585c7462a2687a1631d92216bd9289d24e8913d4993a2aca344c2c0ba7955b163a216bd0a89c6b2b186d0425b1326e44d372265b0b528cf19e63c2d9233c5399e4fc2d7a15f8f853c7e16a514e8592b67af61a44c558a386a245998e5594641d1f4dd1349c2c1aea38f887abf0d9e90f85a9c44d562acb3a9d1ac518e116a586b3e3b3914a1273c9132d589274949bce57a26e42d1e63cb459946838cf31e17256482934b49d02790c7a8a24a98ec049685197e818e8b1314b331cbf25acf27267cac3149da2a5a8fc5e2608ba5ea28d1565fb1446a3aa9838bf4b458d4b47c5c4d9665fcfe161c485162a912e2350b2d18a5594628d9e44ca346ce61b29)
(br 101
(k 8 15 0x43433e2686a0327020e6f498874ecbc89b3c86afd2222d0780a348790f808f7405154348aa0287a6e82a52be9799e56496d244353741878a2c3c93cb5151432a6272980ac49799e252137295fa74a489d20652f733d2224b590a1a6e4b4987897aa6894a6022530121ea722686b3e72bd2022a6768b8bf25243e72a74051a4044ba1e22b295fa7487a9d7a49c2a52794cbc94951b09079cd7d26146529272715149e529ca359f1d09b236a9137151294550eb122af72525cc065e46cb1262f724e7bc548ec051e22a96a62f706327b6f3dd1eb18792947425cb989a2e28cb987a344993711d4647c9d9ec9)
(k 9 15 0x20224e171d1ae809398ea3447ca73de1e11a33cd6892e6022ac29b5e16a51270ba9b19e8d80867cf49585b2486a7258892c5c6316262a16d7216c764835b5c53926ab4bc952fe3a2569317e6ba3454d2b45daeb10f72c55e3dcb124d8ec99485f9aeb122631485b1e62c916224cbf469132bd932942c6c28a96c4d1564896ca48ac4e3a1aeb13dccf879132925c8cf64cb454c8b4b627291294ba7e25b614a64f1d19254c56021aeb12f498a2ac90bf152a78588997f498ac7485a2653926215926bca6360cf13b415289b14e42d67495ec3cd7159156b95297a94c0408f55a370ba4a531d23e8a8b335d1f8088f11eaf8591f24ed723e4764e85a3d9ec992929252bd23e4761635c89a1a85c751a2830110f436be2ae3b1f08f55c2d4a4751f42d928910b3ed1323b1f55a4c4a51a23f0b5ea9c4a63e54ca787852c74205af298688129e2623a20652a71168fa868f85b3e72a313a505624b4c92f6024e5018e8a311f3baac51ac6523248ec0429cab8ece444d6612f5114e6492739519515fca51a21a24d1a64ca45288d539271d548a4af49891796b2445caba889bc5525a4c741ae559cc24d7285968bd474854945f8b155946713262b411621af154091349821546af64ca4578bd0af55a94c9518ab89ce61622aaf44cbf1178985d4e5271d2722fe528d28211eab09723dae7324e52b112d475264a51359b258b07))))
(br 123
(k 9 14 0x2531b22e94c942bd931114a5e8a52f5298d8a4af495ca56e8886397a1ff2b40652b72031189a6c48d3e5297a2bc57a4e522bd9213eb1242bd262c921a8da2a0c645af52224d93295b85b99e4599491936525271521a3c90d549ec44d6e678cf0be8aadd26c988bec2f5362f529958bd4a616234a911e404c93db14236024fa6c8099225301324f713047aa4c564bec18f3119f258792964c2e22b321a2268ba94bd8d85cc2e4a1f71733c2a573718885ea6c92c4c92c2c4292e529495ec6c50e3685c461e49c2e54a5ea6c19f4588c4e023ec4a50d7dcbc436262bc5991ecf85945575157dc444c54e27b114a447c555f1b64a8c8a91542e9e21729679fe19ea52f5332c85999e45d0d25c7facc24cb34eb3d1b29115a084793b15a4824a5ca2a5e4bace52bd4884d898cec12d6619c3792d4717116cfaca9489867d0cc6454cf51ac443521ac8679672545692bd26616667d1467d7687118785c85cc5c8bc9521aca944b54a6788f1f62ab108ad4cff44af42f492a356644d9f2928a5764e12f455768611a972966711808cf44c6794533cb0da51e5cc5c33c59ae61e858b3166b923e2e8dcb450e2e44d0b5985192f431464694393c5d0b67ca43188546cff8788549ca98b88ba527fa151b85cc416e54cf4b124838a5e8216667cb4549434b943938972ce977594c342cdfe28d1e44c43a8ce210ea31b50b15097a28b712e8d16e85c567a505290b146d161a063afc6c67cbd3311727aec4592cb)
(br 135
(br 101
(k 9 13 0xc911155a8c2aca3529921e45bbfd7b151562ad2a1dc46c5c5291eab51c2c2f4ab988ab2f54615711324bd8081e622ab146c909b2e92a3c946bd8a9fc9c87d2ce221473912323cb33cc451a4844b9364cd57131393b82b8974911eb98b956a3529591662ccf34910d23cb33c92329547395ea7412e8a9a5562de22564974e451aa428d364e5e7114691b0f3a8913594e54a2ac546631b15d9e931a8d64891e43cce57a2626345cf316698a348aa62bd166ff018e568bcf6631b2721e62b0d64a9c5589728e1a1565d21aa346a16564296730d07f5588d4bae63a4843c9473924a496b29cd141e4a39cc357a24e812ac4bae41e4e6858a593a76220fa9729c4b4e6a32e428e730d64b3c8893348c45a943983ec6d0a891454354610da19cd56cfac93113b150bd3cccf90a5a126637517a112a32ac9ba191f250f333d1b19e44a2aab3e91a454cf4ec469223647c8d154b50d0c743662851e64c55618cab9e883d151b1154833e235d11e48e628a99e262517f88bcc6373d1318dcb4a0c3592b1)
(k 9 16 0x736bac445c956497a58c6c2257a58add1108b31c8dd7c53af56f1322a5b8589133133c0f73133cf33908f99c56222b2bd0c5a1ab64860f1d27a14e449e6631122283ac6360592c4fe7798b4119e62c748f9013f844c758a22d4eb789aac4da5617a878590133c64aa48e92b64b160e2a467a2c4ea6c2acc51569d8f842b154e67cac4799e2567f9538acf46783c9754f5d43c2e22b313a1369d8f94e6789cd052f09d29c9ba0d7c23e892c4a78684ec7ca759cec8aaa614f398693abd33c3b8890b27f14b1f20eb1a088fa2477a74cf8eaae2611a55c445297a88a744e4a95b88d88891a626345d923257aa7131648495ae539df311df23ac91f15b55cf622b18d8ab2469688f26cef29e631b22e2cd9e3bc8f5584c45355bbc9b1568f0a58b99e5eace9208d40accbd33d92156a55cc942951e4d86797a9d598bd8d8a5324bda98225158eaac2dc812acdabd77ce45c93a4e53123c226628abbd5667c4616a30c7648cf8e841d628f0898588d42d9eb39282e89ea9c9d224c540aac5398a44adc1e54e4e912bd1564d88b20eab26e4a2ac9b86ac496a1ac9a085654b1f0ef29d1655839add36b10bd3d916cf90828d6e29c891669d31556146b35ad2318a53add1b1d0b326d3a5390b67863a365d23e67c4c59a8e3aa51568584da16b34e8ab22c5d28c79539451133d9170d67af48599e46d4e31e5a23ea7314cf86b267216262d145ca4228e729d1563bc9b46d4690c7447d335385596679136b94e962216b367d744d84dbbca78d88dbbd566789b42cc559cf622f3))
(k 8 12 0x33d1f23b333dbec474a5559297dadc126b394931588a580b2c27e5f86f59a346597e44cbf59a4e5244cef4fc86a66a5588276b21763aa58090d1671324e2568b77c459ef30b132616116325294d92947557135b84ea3b0b04acce3a4ebee222ac9313b111392a5264b51d44899a26894e53aa509d80ac597150b118d13948630c98a862ade53134d844d2e85a3444e2a85a9447ac5964748ac44b10ff47e52889158ec4d5645d0b32444d8a859138ac74998ab8fa164762b111fe47a568f97e25c8ec559625c5fc56272949913222949133bd62972165f9f73f10d26711588bf85a95e71b)))))
(br 128
(br 117
(br 136
(k 9 16 0x266939433cd649f8a1d64a5a5a4e9d28664ab42668d0c2938a1a3ca1c7cbf46a26b209b23702acd0cc0b4c5993b275cd74528f2648792942bd3ac94d8c90575991f3fd03559e51a2e465966c9938648ad4f4f2751925c88520e8f9ccf28d69d1434ca4a747d966939a634ceaad3c95225e99a4e8f25e0eaad93accfb24e698793dc3ab4d5a11ed318e9b4ec7d9219232536174f754cf54a0f2630ab3c8ff2ad129b0f327055ac4f22ad12d30d33fd0e1168f6788f47d2755aa4fb1524a95a4e21669a049fa347d9483dcea589f55224a8d152939d5722072b143ac94a564f32513f50c9fa36b329b49430afa1c2c1623ad5d5f131fe9f8439628b11e4f9e6be0933c9175f6789f23da60ea9b1626334d5f2b14621c33ec6a32a8a5dd5593c8751635f69c7c3c847cad134587557da7279c818e7934e721d4b18f7350f28d0ea1e51ad35c88d1d5531f023c47b4d1b5909f23da7693c8b11666597e755484987547b4d7327a2c342c48d3e88d50d27a2869962469f440e16a188b93a95120934788f1ae9f08758abc58b3e1a42d0f41d2744d567d08faf8af86a967249d0b2c48d0ba492b6a18e4234c219f4334c47ac4934594834ccb4e893aa6ad25d1e7d0c25791e23ea61c58ea50f64d94134d6643d27658b3abcb3b1e2745648d329459a3444cd69f11a930935793e5f89f11abf9388f27c428f2479274fb2417f2b2fa36be634a4478a344aac898ab24e4e13e7b2ae8f85b3d732d0ab8a8ab1568dac839a0611e759384f9569b11e3a956d349e2b491a614e8b59c6998c53aad1b593c89f1134d86b699ec1e5a6930f24a8af8998c1163cc9d454788f63b3d9212a5fccc1ed7e51cfc558cf294ff2ad1669c5428c7949847b259e2b4bf3ad15531d)
(br 146
(k 9 14 0x85a0e86a24919fe52af4a8855d463a4cc558e699d44a8c751a24e9d24f0d21a4359e558bf4750d79d454a2fc4eb2d7a3ccab1277991f40d2755c7455881a8c49d1e8faae3a8d3cd6415955a1d5a2ac42d5f0d51883aac869562aeb28728d1a21a46a1c7988f5599e23512a35289a9a63fd968728d7b3910b568ab2fca38690f1261e556598bf2accf17ef339d4455ce51a0e659a3c79a8c598d67b97e8d13a275965593579a6c3cd7e2a2f32ad470b52ae435891439ee55939145474e34308f438af4a97e15f3951c2c86a3a4eb150240c7b91f28f0f698a38e98491133ac9224fd3341d73692d23fcc34513f34d0e51ce51a11a5932d1d196915eca45985ec8cb340cf34d91519f0b11e3152659847b155e40cf34dcbcd62a2b951493a2b7115e23c6b4fcec498ad47936f33c865c541a69da5c1c31cd34791f65831682755691f46d1424f6130ad225e9a984598e671a8a9435eba2f527a885789d69a3e1f594389b049a3d3ed31e6c708b47b3d2a23e879dc9f1666b936af33c33d965984f9accf6b89c41d1f32c3b8874db5d3a35caf33e6e24c815c9042e6162bb714a61e574a51a6b94764e2962a8f094b2ccf8795915e3e544d349d038ed1546c9)
(br 121
(k 8 13 0x2726111f44d572733d0215ab3226cf64889ce51a0a39bb2451ce57b3508d292b13c8a5162528ab5ed251223eb125e47d1355897c4d8f351562ad465e8ab31d63419c8b30b38997c6f1665192e49c974ec7c8fa6ecf07bcacb38fa3c33e26c76489740c5899f391274090a0be858fd1497a7e678b31263e7d19e5f845c4cf72fd1a9194cb44e4a5272bd0d329435946bd9cc7c9fc8eb21e4a94e49caf6821ef1f1722a4b995d152d10e17aa38f862c7e27399a8cf23e67a7e873dc47d3f859a6a32fc3890a9ca349f91f4fd0e7b97e751392a4fab194c340b39389f56a0417e4e49d5a24eada8d64f2081b0961434ab38d451223438855a54a32fc92812ba206ea5d94867afc56a342ea95531d)
(br 131
(k 8 13 0x4a4c915a44d1b3915e2c556598af89929518ab28da6bd0aba4889aae721a6ab5c828d1355ce51a0ab9ca24b95296926a559a685d241f557395881c556895e92f12f1f4dcb9648409927121489a7f3911a62c0e532d08b27626324c22ac5297a64acea615a8714aab2f54654896ac459b258a21c4e4faab08b3eac4c92f5a7150bd2ad0b156d3a485f9d44fcbaab5488f27c9315e65966585473b0d627546bd6484698b031a654d16531d)
(br 101
(k 9 15 0x48c7c94c3c44993512527fce42529324e4b9ae5e27264a8b352e529678528249cd625ed24294b163ce46791a52ae412e9d0973ea3caf99eb9b0b243248d24d6663ca63e0853199ec90b3528cf64ae425c914596697a732987cb49a93633cf70ff3a99f3d548d307db0d243688b23cfaa90a94d4fa9687d69ce5623fd7a127a2a3c23e4eff11e23cad548bd4dcbd931513907934e731f2732748eb213669ce43aaa44e53617e7b9d552a52f68247c8511a589272714a4999eb928a1d4cf5294558aa444ca32c59e5e893a3e870f2459a6b1afce66a58450e4f6907d246c32d0adc9e7aa38b1122bd1d6962f4b11d6877504b9548b34d0e2f5461f5633994c3449d1e6785392e63c7ccf899272763189dacc3251e63b0c7c23ece45b3d461cd1511a52947270cf5291aa95f8234bd4e9fe63a252922a28e4e23d292752ec90c73a85d6799294aa65f1d)
(k 9 13 0x4493533cbda49722f447b3d9221f032074321f2794cb419ea95286baa5625e84399e5e9c45ea6d931514a47c469ad922342a6eac994849c9230ca57a4a445a068f67c7413b2ae5a86d054a26c6bc9d0b34c55d0469c5444cd747e830d588af0d79d88f6787d87d898699f63e8155cb48d1566791f2accf4088157c366a2c48d0da42cb1579f4b90da2273542d5e226af698579f56246c365229cb315e67886924d652de57b3912f15697843aae262ac53b3caf518d351429d46cf24e28e3e21c9189aacf3390c2978499565198c89b4e72b921e97847abeb333c93815d663e4ce26ab9c95244c1ad1367d0d2f5ca366a49d034bc11e51926cf97aa63a33c47d1eb309b87a26226859ad8e282874ed6644ca367cb43598e25d66146af9d8c723d9f1d0fb23c8b24d8a1d53623a8aa3c8ebfd661ec4da4e8aa1c756391d40d1311d46a4ca367cbd92ad))))))
(br 105
(br 131
(k 8 13 0xa30f31114690ca4274d628d56b108d242c9a7893234659574f96ae42f6422e42c6722c6526488d5cdb64a133559f62a1929d2e52917294d1c2c4c94e891949ac2c5114a4d6ab96b5c234cb9a97a111a28b12f4fb4b8abfc5e827672bd12b9c95aab8784395a5e851aacfb358a840a1c438b74897257ca4245020f6af4eaf41225c9fd021fc95a06af35aae5b1315217ac907f55ae6962bc7f2aca9898b92521574b53e5b138186b9fec912a45c4e2a2f449b244a51a711fe55972948a72dca364976431d)
(k 9 15 0xf321e28c5b95e52d1f1193c341930f5c9fe2b2af24432d92b993c9424ac95c85ca8cb70c95cb2e4e2dcf36ba261967b946b935c2ad5f1388cb43fc2c61ad75b886abc9dae4a0a5286a6ad7519292e48d23ec923a47d726ba8c579fe8e9036bade4a2ac539364f95a531aeb7035bbe4e8e91d6ba8c6b9ee223bc8692140e3a9b1925890e5181ae4e5f5596e4fb5de73f0b996a1a31c8f3fe3a4345ccb4938bd90c76c222628d7b351298991a146af5e8628a357c4cd758cb67225a0d7034861ad719681a5a1ae9f13eef90c75e60af93c3465a261373d44daf2d1468991396c762212d4cc96abd3b64ae42c5967bbfc5888d206b1326da4a52252c57946c95c89ca6c538d623c359ed3703acb5d1d92c8c579fe20462a36262342047d57af546474ac97214587a1c7fbdca394840eb27928e3a8d1ee51af49390f43847abd5a2b2d710ab94752751b264a234bd0c9a29571311e4e52523e87cd51a23c6f21d92b924293c7421e4e89a427bbfd9621b1312786b5c49e1a44e5a7d24e3fd27928469572744e5ab90af93847ae4af81864a528540c5793f274b6274514615313968af23e071d88acc1567d899fe44cff5ea3a44c45d3b44d5e133559f5aea31134ed5e1355590d9d9f5ae1f4d75b87d3fd96b119644d46bd9c832dfe08f3aabc13d4d9d676ffa2b264a16255b5c99bfc40c3bcb393d2ca5ab6c9578b49e458aa4c97fd1420691d24c90af5987515eab3251f4b3c8ab51c762315))
(br 129
(br 142
(k 9 17 0x793a83aa4cab8a82fd52a56780794db255e6386b1e5675f0b306b57a4cf2750a9958434f29b9faac448a92e8c92e4a94a893216b935cf2cf3dc442fccf3984b4785f9fc629deaf498a92525e846ca59e7145845b3c62abc3c8a9458c557accf611e2e8e34b25a33c2c9fc35abce31315e528ef1fcbb2155c1c968bf83852a2d9e2e52d4fc678cf4fdae95166235724d9ae793d89b27e3cacc52aac458a5a2b3c234a2a9536bf388bf2525cacc26cb959a4ca527eab18e24e525cb3cbaf308d244456229b558ab126b315f0733e5216649b3d5209705da59fe7eab1564b526cf5c8cf2e422d0b49abcaba864562648d1597a6d92ad03ca7e9112aaf498d72fc86c8c2f6c3150a9a28bf48653074582255e9522a839e457c4d5625f2325f150f20bb29979295fcfd36b716e678969164ea1a890b367b2488a1a3bc8f55aa54a27eab3249693aa55c93f13b91a7e2752996a344962e79a944fe52b712d4694acf6b92312594cfc4ecfe37b2464af42e91145a4aa512944add3642c44adc3be0eab0b2a516667a0ebd0fe3ed2629d1616f6149511448894db255ea3)
(br 138
(k 7 11 0x2be57e7264c94598b39ca0ea9057195165f9ee518589ee8f2fd52b710728c26e76b7588b75e8589569b3be222946289b5bd1592af16e97852a8b2f6490708b26e5e17cfab7a0c4c969367794a294c99294124b3b5ba0e07796f3d3ecde22d7)
(br 146
(k 8 14 0x5b936b111e23d9ea32d24349d3deb289166c92b2488b73a891a3ca1936a32dc5b94667d65622722de529119e59d657a4345b9de595289b28d59295922cd2913659a527520e29d9eb129477936136ad59b268aaf19e2f5662f5220cf519628f2cc5b94617a2be1b69478a359a2459b254b2708f4ed4a20e932fc9f8f2ab11e9dacd1a15eb333c57d3e1614aa32ac798a54451e51ace4e1ee8d0afa1a4659c44578af59b244b4f7428f61ac9d286f74788f2fd46a54dae416f0725229d92cf0d664a95161ec35c8d0725264b3c679921fd72a55189d1472713a539468d15f0b599113245e962246522c4f26489ca74afacc8c5e95964acc1ad1e1469d64a9536d7)
(k 9 16 0x5054a05c8872cc7740b3e272910b5993633d722cccf89b255a12743ca424652b5d62b70ef2ccd787a8c10f2bd4aa32de8207d51b3e53139c894992af2e4b71670f18e5b9922e4c7528bd2b56628d9f1397852967271439492985b5de62522c4bd06b58ca4c99dabc4694a64ae44e97294b5c1ad021ad565c992204b93265e2e43595f3faae822be8b2be2be86ab94c4e0e1f60f649a1ca45987b4db2445956958654ad4b270fa638af558af57d662bc870be0e26b57aae0e2ac63957692a463b254a0ca56a4cab28c25ca93e9ed9f13043ac4ca1927d3d94ad717e8392b6796650d3619e83aad5a15707256cf47907324a50ef83aad4633cb3166579ae5599f4320e4d84d91a791ad6633e9e2bccf899af5f42cf6b988cb485a4ea08b34fc6bb3c678cf588b333d7aaf9491349c67ac48d324578af26d92bd141326763257a22c649ad9ea59783ec6796743938b317246b3e27292824ed4196a520b3afd165ec95692744c6bcfd2312f486b254858946af9ca956e32495ce44292185a82648bf33e52b913bac9412dc9fa6cc59189dadcc542e52d7798c90cf3c8fb26d932f067cae722accf9683da341d56667cbe8ab925e1d55e17cbf0f62fabd664ac5a6bf2d5287b4a41ee872d4ad9f1327a42d3f948b1234a0a9452946899ee5ad714635ca54591355821d0ab32dc8f16f2d95c9e230d))))
(br 123
(k 9 13 0x16e3259ea306b678a556c3db3e1a2530d0a586cb5371125e14b158882d917257f8b94a4aebfc5cc9c548ff9492727aa2bfd92ad959592a49a93596b252921a33cb99687932464ab28525a949eca3a2c4626b30cf949924356e4b46796625ca55b859abd470d979291668ab2412651d3e5ab905f95f290f6cf96c4e22fb0a9868cf25a5e89d52ace4e059d15022cd3a63cd4948a55f83598a81678445414a68a815988b2a58f2d12e2a54a5145063f5b59856e5aa8cd52927654a8a7d152a567c36262cc59a348f9669b1665488d44442a95370d5cbcc27626244a5939fe1923261e53e22b914a14b414a56688c9c64a225296621c49e8a3fa0488ae59f1396859bfc909fe274ff93a945999e1171de869b126519672752ae64a2bf1311ab908743e262228d5c8b924ec908b3aaa5feb314628ac94b89da8d0e2a446a5d72cf28249e4a8884b9c428ce32764896ced272d32f54a961a21aa9054a8cb352c9cff1495897a64c4e2acb)
(k 9 14 0x2272d19244e530d1232ec74325292af2d8985288b24d665d8ebcc9695f86a3a29562cb1274744463b235987fa3b117d855ce51d32455ade2605d54c7444d1d4492d54a942a4fa7f8892a54ab165c549f98e294e624aff057d2c7392a22d79188ab24639593252986ade264a49d0ee4d8b94a5ae67cb435d3b15052ce5ae1bc5297a7b1155e992635799f0d08f3bd4a5cc2d464b433d5a12d52a3cef51ce51114628d4a67c949695a33d1514ab714a56c9ac5433b3daea39c82a4589fe8294cb49c8a32e857b1467b5c2f8a67d388c556cd60f135587fab51141c2967283a4e11aa733daea318e578ff2194e1735d4b4ff88894a6a52d160e33d5b2b25a129adce546888ac97287172ac99279172a392c2c4684ececcf5297a14a435933b4a4bd33e5e08d33c45aae7233e5f3515697ca486a5a0869b97b255a54d51514b9096458f69d2ac6293a55c542ad9f2d83c4d6619e810cf59a528d2f45598e10d91a2c86a760e2276733ba29cd6213aab51464c348aa5a10aa932539a291722ca93261b3b51a945993a9689b2cc2ce6a88aacf20dec90774ea9546b9064972b392859b262a2351112591a2ac93c80fa5745c8d62ff116272771fc974e92914b3347c3e9fc3252e51b3e5a1564e53a7d2f426cb79c8ab54a94c98a89728c3690c2752f1f14aa71fc4b946cf86c4d970f)))))
(br 123
(br 136
(k 9 14 0x3ec85acceb44ccb15e4d9e4499d63ac899ed662267b4d92765aa44d9f615e7b2de2649d9632dd729127ae8fe2baa54d8af4991e2a596b92166993657a4e8986128c494c27b758b3146eb33c49d2d24f6975d7c75966af3c8fb26d273fc67c4c1c6beeb5492723ea35ca7c30859a269b62859a2657dd68d19e4e8ff2bc9b24eeb3ada4f244d2d1366989b899137d92765da65219f1311332e6a9491332ebaff15d3aa6a47e7aeb54822eeb69a34930ebae9d4cf5cab4938a31fe1d48b93ace1650c50c63cdcf6b38188f11f2714647ae459bfda60e224e6eaf28ab97d84987545d146992615e754a517690af498ff2bd16b7043a7da61f4a521d664d5295799e7b052d7c874f90349d5e67a8e2633c33c8f548cf8994534e4ea508f24e960eb459392eb915223c8b529272a566ff65b244d86b32c35997431665292e9b27ed3a28971362b7458f89b5f94518a690d62dae53eb30d63f916153593695d25a9ada496d6c5c993451febea508728e168d88725d9628b4f4dc969f4f6cf898d315b46ed246d53350aeae67e13e49ae697254a485996a19431135f89cb5d6f3)
(br 148
(k 8 15 0x29c64c4c5794e819f6235365199e09333cd31359ab417253966127634dab47f95e29c3894e9b5bcae06172ad4ada62bcb97dcbc758ff14b46bacb7958d344c51d46eb87885a4ca30ff2be16b31664d97275226819a6678ff59a355b2508d11aad1d424b2662192b928ea1bfd6615a64ae59e43dd644c2274b2275d10249d455a24b138795d2269da86a5dd5933124e43e2650dfeb31922b4c95cb3c87baebe4ad0f22a2b4c959bfc4992e598c967ae44d92e958a387bacaecb0bf11a9b9f96632d9e33c24d6628c7b679b62633cb10a8b3d020e351469623d0ea5755146962531464d8cf4b92626c9723e932b925369a5d6f3)
(k 9 16 0x89a2c9326cd32cc5397292a3c9291387a8c4dadc4961ecb2b446c45e1ecb42834a7d0f92a9426e2645d5f0eabf33d2669966126699665f29c3ad6669c951e49489c3d4624442c3c43d0a790ea294b11d50aa965843d443ad9e1a659b144ad666991b8999769469e453a261d596a956cd4499666994617ca71ff135b8b115244d2e7545434cff2b9273febf616585995f659d49da5e65a1c65bfc28c93659a6b956b2443d4626d6e33d964eccf24a87a8c43e76b7028d0b3b87922cb528495465ba7c5b996915e8bd0854968e196cf9d843c9572a579889bcc53add93211d644c57a26c9518a740c95b4c958af64c4d6e25ab4d7cc52be62952eb798c90ff64d7d961471b09b819463fda617aa326e26b725648828dd6b12f454a961e152a515f89a5c899ff1564b2c325662cd523252e25d722c4bd75bcce220669a26b70914ac9328d4a14b59578b115eafa94bd89848a2428d625e9e452aa5d65cc6c3ac43ebe8b93d1dceaa554834e8a755cb2c1625ed64a975972f3428274892bd6675af40b387a250a81a9417b03959e769049966699d50a81ae64b41)))
(br 129
(br 148
(k 9 14 0x5993633d1669cc426d5e69ae4358ff4c50e15e67ce45599e57d1e264c45799f136489b6b9ec2447fa62751a6d74391d35c8b2bd7e58845cc4b910e3ad62d788a3c1a68eabcd650d471aca39c438b5e422e4eb1728f5f838bacd758c1c275666997e34d4e1527b67826c719f99e6b2fe3a13f27e935994e67a1c4dd1e53ac45494e4d91ebf758679ac9f93b4fd9e872fc47ac5aef30af35d4e2ac9333d7223a9b2bc57a9c2bd2624d9eb99787f1229d16657a4c42e632515e4e92667ae42be163fcafa1a9d0e1669d11623491599562ccab324d6c515669a9c25f5d55c245175f59862acd1557a4c57aa64b569a1b3e26ad0fb579ae35d4e1a67f29c48a5a22a5f57a4e260d74767e9b21624b0b4d89b4749153a2d7e07d2566945bfc47abcd715e8a8ff0e62db5e7e98a6d62b71e62e5928e9ae33c4d9d66ba9caa1e6eb08db6b5c454fe4989cd4d4367c4c49992b99683f90f1319289a3a9b1e6eb09fb249fadd4e102235933b67b5d161e6eb13946b5c7d2e45e859468cf64c753a14f1341c33e2693ab45b8496da9b58b5c44844c945399e71ac89b5cb24b3a864e5d650d9e83c755ea3)
(br 133
(k 8 13 0x47485192ad17e9b9af1b1596ba3a2dc67a8d93251e646c67bcce212b324d73cd4b5992c84568af2fd3711e5895e5fb5e364fceb798799af690d752ae453936569e629eaf51b264b4119e7f9471af5353d5e2bd2109b5bac44d94f57a8d923fca7a4223cb728d62afa0843946678cf53de633dae164d757a945b8af33d46c915e679d63accf6bac6b20ff4d855d36ad5391e6b85586f5999ead3ce9e790cfa793d568cf2aeeb479ac9f99e17253cfccfa7a8e3b390b147921599ae0eb313fc5f92d43b5e6e2fca31e4f335c6bd6467b264a3245fa6c4e54a256a39e66210f3156992ff3ac909e64394f67b5c1fe75aae962fcab4d9e71d538d72acf32aa3ceb2cf07f2bd36438eb53cd629f1da58cf1c45799e7b909d57311)
(k 9 17 0x227391461aef338c843ceb2bd113272d751b2409d225467190913156459c48f226ad1666ba2653a8e731d1465386b0e23dc85721eca3272712a41d4ad499472789c441e483a3cad2dc5b99e559c4234753c8d6a716f139c8a726c1e536b72b48ea5e89ce45bc8592064abcd7539acaf8af5599f1388b1428a41ceb3e94a7129d139c853853b3d9214f396ba8c5788b528714c5394d93926daeb7136539d66bbceb229c8515e53a262a5aea315e4d9ae89adc5e9562acee3ac52b5d4671a087535caccdc3a9565799f1309b2acea79a9e22b123679a722145899e2bd7b393ceb22bcb716ea52361d4d75b8eb79ac6820f31e6cf38c8489855ab4a309ba1adc55cfc3ce86eb538ad3cc53a8d9f398e93744cf313689b5c7f875579ae1573189b142cc1e6629f95e7b0af9cbae8644d1d698ff27e9b5b8eb2a4559d62ada6b95689b3149fb4dae1ae5cc8ceb79a9c1d63ace4e21d4853cd7229cd762843294498a7428f67554b3e233d16e2dc2c676d39c8bd24a9ca944e66e2be0e1629b28dae35d3989adc53a268795a272a56bb4c3a89fa36a36b9071af1b11622d6e35e371352aa6822dc26d6e3fd5b3113b3d95a2be9b518a728ed709357cf23aa6d6f391a612f44ebe9b25e89b4d5a29cd7127130b19ba269b5b857a6c5b952d71531351d059315)))
(br 117
(br 121
(k 9 16 0x4fe168fa4cb497275044972719a9a604b94751389a759071a8ae63e29c429e438a24a8ae61610e3caad8a8109b25cbf4484492f5126d4e27cbf85af49681a6a23c9c4348f285ac849a8f2b47c51c8d52b122e57d7a45d3757c3cc3e3a0aca9c6b5e8a71ae3b3d2822366a56c53926798ec4c8e97a14ad3498469a68129512a38f88ba3b4b26e2ceb6a320e9f26e83cfc14e35c767a5bd5d14e4f94b590de4393f5b898ab0ae378d75b51c7e1608f55a045390f8986b94e29e967914f138ea358a1b4a91470b0d6ac946bd14a1acada9cd75194351cc589cd425c938988f2b6a744c52b5d471d6788fd1ca395b44d1b47d474122633e5617c4dd9e87a9c4fb5cad863b166e8f8d84990b40c6c23ccb33ca3169e427d02d31a6a58fd65633913950c65b4c236d357e72a79e93f0f20bf46a745f9d5721d5534523632cf228c51ae513448af9e51b538a1abe79588539ac53a8c53ac5a7398f9391125c9139ccd4a28759a92b1631f44e72a967829d138e8508eb5b4fe3f3911eada2692cb6171114e4b9564989724e5a4589729c8f4fc9fa4c9fb3cd6226acb3c50d4b47aac22238cfd0f23d567508933cfa48a341664dc2c42b14939f8aea9e1e15359679a50e24ccf19e27ecf8588f29da68116647dae24cd34799e53a354628c5490a51a344451b2d5f9114e454a141464dcfc85a2e72549f4969a56329)
(k 9 15 0xb10a94295b3515b1d67c6c2fe524759ecb14a15f294988eab58a26e65c7487135568a3a5d97136782b75f9aa3c4d4af6ba8ccb58ce4498d74ac6bca4389974758858ce43da5651e27352464ae721d4bf272b18d88b1cc7b24e7ea967c448ea520ab6294e79474454f34114e43ce55a29c29d569f14e10b9ca9e7a752168f87b958a74f93d56a1c42d3ebf15634c8f3aac62224cbd22a27aa79c82ace4691269194a1c948a953afc3a90f9484d9e42ca2c9313649b4e72b165bfc314579a70b9c834e2a15f2585ce66a34c53c2cc51a42f4a538a2453aa6822a49cc2e2211b3934d0b2168a8ab42cbd0b929e1615aab62a0673350a724c2ac9f29d1b0b11ac59cc74169539730b15653b150229d0b1124eb4d7b4111a69875a289295aab2727585c44f20d744cd434d2624ca544c7424da629553410a722673111525e852ce487b4c49aa66b1505e91aa722672205112355a4fc2c24e722f454e72d304b44a361e275af295188d47485af4528858598b41445295f92b0a36bcb46590a0e3531aea3a0a22a90ab39926658cb0e29f14747ce2d75189329c5594e7128c09352c7d4e43b2da73907334cea28c98b4e1e0e2a36bca56307))
(k 9 14 0x9498ab30ab5bc4c4d9662ccf6226ab2269b5b95b0b09d1d61648e5258b2c32464ab626294b165c54115a0a72c94a55a455295b853a52b71159ca52ad5585052962ab5662529d192a7064a95162528b918e6b165c3c52e3e62a163150b43a2632d62246cb24ac5065d753989898b2d63298791f2725794b55c2c85a522272947c9fc2e227b10744c1527144b5e1644cd758adc42d293253a3256249b2e4244cb708b26dae3255b2f1132c65223d9325156486170707f1362525745ac61e5689b23c4da1d92cb8ab4c44c7b8592942d6e42d961924a56f1332e2a15ecf16267c8c8a8aba399f138dbec44c9fc76524742a6567dae51367867c4c9fc76162943583dafe16b90935298a67c4e3615a8fa1615ac96291f518ada2416f3fadca464956c542cd628c9f26c4d94628d6e6b58b5c29c9fc7d7229e3a4fd2f23a4feb27923a27f598fa8c9194a16e3889f2fd667eb16bc6c14653c7d724a483c2e3a27f2942c839599fc7daf2169867aa4c920e29d0732d9e32e3f39166658715391f12353a6cf22accf26d471d15634cb311f69a6ccb4e8a32b6d35383dacc4bb2d9eb92b628c8b918ab12ecb2cc22437a755b59a8e3e32c25e829b5889b192b36284db14559375b13a2a54e62ace52236a307d519eccb67c4e1ef3))))))))))
(br 105
(br 138
(br 78
(br 122
(k 9 15 0x1138d8f625e59236f912b97a951e10ef94a5463b48174865ca47b90e74c44889d2ed08f6588f21e22a55491f1134dc88c7e363dba48f91d1135790f3977a8c748ef3fe5221ce98885913e893a5da3bcff43d4acb55b1c4a60e20c4f5571d7489f14e55ba5f225641974a90a21750e9f0f61ece92eaae2223c88a0c9f03e9fdde4faac2369f20ce64bc28c44eb43a9d32139a0c1c439571115629d2f41a642ae3ae952b1444df29492983887888d71398e8509d6530720e52dde4cd07113d94b3ad1b2528895f44488d2df32b111958758d87575a9c0eb3997a951e41c9b29c9ba3e83a26157397796455c3c3bd1f1565d889f301252d75190125e7d0fe3bd07579ac95a36978efa592f52a3c25e8f3aa9c83a5e3ac97cae22834cb0c9d8a3146ed928ed658758890b1f33b1032d748cb0d79287d9ca8c19552e907d9c88f7c9522a5d2755288387b87ba429512cb558478df25283070df2f1ee3a4da40642484f715296ba61e23e87c8492a22f7759cc838eb978eb518a0bad4e5a496c3c7bbad1ea520e65a5e256cb40479478cb147114f91341c4e6272f379f4202a31eeb641c7b28e969587528d0f8590724a3acbdd6af4cacc508f2524579364f93352dae95be47bce4a23e6021f2a11e49ca92518d8830f2b30f28f46c3ad072f4c82f8d63c9fc2a66b3f90b3ad06af0513acf208b75d0512949ec4a501a9a3c809069983841abc7694a7f27c83a1e41c7ccbd064fbac83891d0673015184bd71448eb948874cd544fa1e43c9fb784c9749cc8e021fc9f75d044f91e1fc87a3c9fa09443989f2889f759e596bd)
(br 116
(k 8 13 0x162548f90fe2aa8ab10f67cb253651d2310f27d4655be4ed3ec4c20cef5890749e2243c4e58e7d1325593e43c8327cfa49d15f221e93bbc42e1e4facdda40d131034d84dc0d4e938812067b4b62683954319261ec9381d1592af107589f242dda1461166f1eca49d55a1ec51ca4408df175795592d71ee8793e087a6632f9628ed0b651be49d91976a22a91f2938f96bc5d6615e9914e81cec49e22978ea4ca4c8189b28df29389e946f96bc5d92a515e6592143ca3598a518eab08dbbd136388f0f65192b4798d1764abc23d138798e45d3713f1351acdf221eaf2944450f28d4ab310f57b260f1d)
(br 124
(k 9 14 0x4f906c511357acc12b75cf5863ad662bc49cf34b1665ebdc4aceb618ff24cc9578993ad661bd233fc57b257b3da2896af49398a6498e31dd6870b39392675bdd4a8f14a9582caf5ae0f2af06b75a959220c20dd6b111d4ad1eaf06b52a9ca291e5398e8791d4acc743d5e16cc72570f3e92b75acd332f1de166eb9583f95e63a6c0f2af3fe02b3035abe46ef3d852d3243b0c26d4b9b94b778eb95abc529014aceb4cacd1f1108eabd2f2c4a725e8f9b897d14eb2643ae5e8f95893cac9f475de2bc6493f4529418d3e7d0af3594e9989c6c8e8f74758615eeb0a54757a3255e9b186a711b64986193450e2a54757a8f9b849676a5080d6e464e5259dabc9788ba7e4aeb5989ea973924a8d94b2709b5ec74929339cb0dde3bc4355ec927c2f456cde53ace1e2f63a2f5932f14a0eba3acd3e51c9b063579aca764c940c9a29ad5e4d94a15e552961a21caf21e77b0d422bca5598778d6b12acc3132b33ece62622eaf14ab32022db4b77877b0e2739186648872ad1752c95aea3)
(br 128
(k 8 12 0x44c7ba2658cd443a46166af14ec34c9132cc8b956c31366b8d759ac66a5ea8c0de3ddfe51df5325e87b14ea31fe8f35c2bcf60eaad10e3cabd1e51d1593250933fcfa3fc49a467f9f45489b21cff9ccd5625e8eb15a58bfd921d6998eb2c0cb2a699beac430d4619628d0354d337d58d168252d1311361a8c658ab21d46b12f41aca321edac99a83ad924cc4c648b32bd33210c32bd3211ec335caf64a8e3b070cb5894628cfa20f337f87920e6592b47b24a4a64324b24ad0735899479549584f8feb1658b11d495a5a992ad667d7582bcc32cce441ccb58aa421d529ca643a893a3eeb58893bad6623ca5c7d867908326c8f9b8a5a6e3e23eeb65b268a32459875ace96790af4ca8e3b11)
(k 9 16 0xc9186f716264a52ff06494b3b89a8c32682948c3192a57b8c94a5ff2f17a2f47b946a59ca5264c9435e8244d931b0eb5897a649393254a272a52522b46b9cac49c9d6bd25252d539c952c97fb2c2ac90b0cd7a0a524846ba7264d2dfe4d42a5621ae87a8d4b414a5d7070f635d6226e8fb0dee3dd1f2170d3bd462c4ab45c7bbac3ad66991661866ba5461bdc6185793f4564c4c64bad5a7b0b37ba3c2cc64c4e16166eb26c59a9448d3656b0deea3928759ef1917b293242c475a3cef6394e29d13579132bc529193ebfc8c9197bbad66990b318eeb226af4c83ec65624dd1310f898c77fa6cd73ad9240cef0a2a3e9597cef9cd7c89a06869ef2961ab447deea3978d73bc8f8ef9cd14c71867788ca731f7fa1b2f1363fdde25cad6bac4a30c67793e81a1b138d89bb0c45d0f4bdd6b30c78e9d661cac5054975c7c2b586ef88823c9f5283ea7e270b1194e54a1294665f2b23247c7f4cab48cb25d6f70c95895a5588eaad8e13eb12b5262252152463a1a2addf393e9215250d1664ed5b1913e27d6624c9927d5b2575bfd96ed)))))
(br 94
(br 66
(br 141
(k 7 11 0x99294d71de44cd66b8779f46b4c8ad35d2aaf1966b8629ac89254cb64a5c7f835addae619331fc3be12a29ad5e1ac35cf465c154a8f07f4a8819f27f8988f2bc35e0a7f38889be44ac25929b0899e8f94a87f91f75b2c869fe14d5b84b5d620eb9ac243ea1af90fe2dbfe2623c84c7cd782a7c8290542dda1d67f3bc8f4f8f93b592a3)
(k 9 16 0xf711323eeb868eb325fe97162899137b9fe9f07f3fe26205197ba6c4dd017ba3c6b8d611f7f9ae7a23cb37b8af21aa51fe7d89adc44cef4050223ea7c4c89abe1ad5eb321e5793744cfe9b0eb87a164dd4f89a0e1a1de809ad1ea3035a655e15e2bc877fa65660a59ca130d21633bfd3e27a7b9cc7bc3491a7644cb4ceed633bfd362949f12a43626830e67f9ac27dfe3fd4ab313e4ab5d6e424f744c57a3e3ad13418b11ad660a59b9fd370d5186b1fc44899c2545358fe3e64f4b09f1fca57c82949b3fbe6133d2124253649d4af70f7404d630c9b3fa8d1f25035acd0220c439929b06b648871f61e10f2575acdfe35cb32bc868eb325fe971da7b8629ee35905324fe697f8af27264905326127f4086b2128cbdcae9b5687b1fe1fec9899ac0fe87a961a7fa0c7f8ff1ff0f52acc4ab5d6e0b6225164acd6a512b35abc458b6324d6ad1ee9b9de2a235d0fb4bb47f9926ba8af91ae64c264a9b478415098fa2677a043bdda4edee8f15a3b5070d51cbc4d8ef8489910ea526ce6139758fe9711f1d70f37887bacfea30eb28e3e878fe9b11f45e127c9069f8687ba0a3ddf2a513328e726492380c251e22499192405328708920d4a20c3e9fd32b707d52a3c43a6c2c68a4ed0b8789ca6b0149458cc51f759311f4833fa7dfecb16e1d6ff57880bfd321fc3f87f43c35055288110e64a964589ac05d6ff0fe1974b75c352e1fe6b986ad14b4acd685abc35909978ff426961fc52a260b5347887c3457a264a5d62b4c9849fc8493575c054707))
(br 60
(k 9 16 0x28420542970e2ab07d9c8ff4f833bfc8d9567fa12b091342489be6727d0ab7c9dad7508ab07d89a3e83bfc126367f956d74aadc272ab4b87cc24248ed43ce6eb07cadc589f2879cbfd421423e9070d0ed3e4fa0fe7d849eaab12a3e8952243883fd16727da490b3ad06ff4fb2c5b9160ff6badcaf2ad2a35c8332c92996ab08b5b90f1fc8fbad96ff07f6bc6d3e0d73f8b375c346b90775aac6b86b839d61172f41ceb59bfd2ead0830ef7f9ad2e758ff3d5660569accb7fcbc65c6c658b74bccb7fbe42bcb3979968dbd67a3bcb31de59bfc1d6ff599df2f08727dfecb0cb4b93f1b93a643e4ef579864951b6b8f713e6ba24579fe1213e64a1c46ddeaf23e77b0c3be36d70ab4ed23929968dbd6de46c46d3955865a37334fa24559fcfa5147accc5990f659df2f0d615ac5224b63b68b1b1ee36a8a99a1f2593a3c898eb3d506598f57788fbaced3bc41bd672424254feeb3d60e1eb1f0eb3d4ff070f52a6eb3f93ecb0fe5791d7abbe36162359393fbbc43b2d56113569ac27d62b30ad324fe4f8ad4b90ecb15e44dda3d44e66eeb3fa0e1a15e619ac156ef578ef619fd1ea3)
(br 54
(k 9 16 0x2843d5664d89b77a64ad226a312e2128b0af26e7f84a6d5a10f4d9ee7ad6d134dc4bbbd3244c6495b093dc4186b64bd47aa12ef51a044b8a1155284fe9b6589b4a41fd364b917095683bcd6970c94496232d1335a2c8fa2677931659fd32ff26e3883aa94a16592b256504fa988c97aa24959926b09b3de6e6589b779fd323bd095686b23e779fd468f1161fd42414a125e224a582d4d1e3d4cb4b826e7f84a2c2132f193314a5fe970c51fe0a8f568ff1867f9217ada4589d6659014147fac5163d50135d4d32056c2502b10ad409564788f2e9967f51c1c0b1779133bcd6af4c8ad07ca0b2b3d532569fd364244da6e779964ad5f2f1124aca4b5ce265c151e26422626c91962d24f5926b4cbd52e44cef32c47b2477a0aad51c6c15b0945844a527ca12b722d42142ff1622c5427f12984ab53643c599bc21c6b4d962ff15a1ad6e1db454c4a5142f5202ff4d9fc449554d9013587aa2566af4c84ad4af928250bd5091fe6b936848f93d509578ff4c4f5424fe12b579aef93d50935cbc871453d5323fd093d54243d4a56bdd1e46cab09b5087f52a3d4725)
(k 9 17 0x2dd2f0ff5892f23deecb41c2b4569acb1248b19981d56664ab43ab2dd6971424a8fa13e7d13980a0562a31924f44fd2636285964d54983864c6c55947072e895136404d747a0425636518d75b996a1b08519f4648f728d1e8107d658f71ad6e1f546a19c82c90734cb428cd24ab24324ea11397a0f352169bca4d2a1569fc508a1142b30feab45897a42829ec55a1c95578a52852e3dc7bcbc7f8ff4fccc8ea5226d930f25e44cf74fbac7f90525f0f212eb4d894a12814aabc44d07558ff6490d21a4bdfeb3325d6971ee4b47fa6aa19c883c14a14765203da6d02928af25c44cef40a6e5e83cb42c66a26e52a11de8dc16121094dcbcf7649fd5a35c44a7c40956950225fed74f86b21eb31567fb5d4a8b23e32626839070fb3990a5c9b8529ac559f43ea8626474a5c4cff14a4a942f514b54cd7098385f23a7a953849537f9ae3e2248da7ca11fe4a5098da55ae7f5b87f87d1ce1255a8486887558870c61d9f51d20dfe9f02bbfd621f2b12ae5651d1d13ba4a3aff4f8f5474a5bfdde9b0a19483fa84a527e1a2b4a52846b1393254a56942f707d4f9530ad2bced3620f4b54c9295b3b509fdfe8b2128692f948c93d6361f4a51d48e93e95b08ab21a7ba847ba96721fc86bad5a976583fa84136a5254a13f87f27cfb1b1921fc439c54a1927f509012b4f90839266a76ce4fb0d1424a8ef1019c9013be130710ecb3eaac3bd05569133be523d5921929b3be362544b53580d850d2126497445ab60e1de7d2266b10e3795eb310e5790d4ddd67aa0c3f83fb25ea4ddee808f543dde9b9ca054661))))
(br 86
(br 130
(k 9 16 0x4acc3146d7252294af35d6e26457a6ca359a048f8a2cacb659a3c899ae778713591335d1618aa91de7f1c5362270f23e899b566ff0950d75b26e3e46461ca65631494a126b26c58ace261f4a530c3fa6ddec712f25e93d2dde1875b0c230cf21fe9b54a134b8f88798e9b30c4798f2706d94b5e57110ef6185ba54778da936b89b2dd0b16e214d726cde2f95e1e53eb34090347c5293b14b2b5b96c62acc2934f2154a1272b5790f6bc2d1e0fe9b35c1d4fec30b34d9ae47c3f94f3f53d8679558ef1864dc7c1fcaf9593b09f9ad6d4f8996c57acd8ee90b357aa61470b11649b5cc3948c352cb329e579af0b4794f18a598c2a521e51b5cc355825e9eb316f4b0e230cb73d8714fd5630d17337fc1c898b77f8ab14a9724cbe25dae1e4850ab529fd4e1fe4d9af1f16e61c1c9faa638cac8e0b69b152931ae1fd4e47c8fa9cd72db0c47cd79f92995adc49cff4263e1fe26c72e89d9fe84884b1d371f15e475372b0be53c4c3f946d74fc6c25e92548ab31c7f4c8ab13ec78491f10f47cf247cfeab1da3f8369d47f55932c74d84b9f44f92684a141471f3bd2eab0f64588b3090ac75290713e4d9e420e8d9a526a91664bd2622c7d5b9b50f1361d55226cb342916c71261b53247c8f9c53626c9f23693349fdfecb)
(br 118
(k 9 14 0x1ef11156639133ddff250ef8193b7f962519ef39126226af35d6e4ac7bcdd872923a18f493e8ef44d374c6d230c11675255af0b3beaa2927d47542e911335ceb1d6a3226af8588b097588af97bac4592a97b1dfe12eeb4a5ef1909b3a8a4a04749d4d244ce98eb241ae75ac4a3a08f72c857adc51a267bb0e5214689c2c5898e54dd6ff252f78c8514ea8ba94c708f22d69286061fcc77bb0dd244c89bac74a36d70e94da270322615f98a6f3975bdc49513a0a5247e722a67f136c729689ccca9bae62ff64a1427c4c899559fdfe42c4790b89abcb791f25f1332cfaff13e4588f27c8b7fb5d6e1fc3fa043a66e86a26af13e24ee947b5c49692988cb35c54cfe9bb7bfd9226ca723ca2a6ef711e44d3745936ff14e47847ce5feab618f71ae4788f4e5ee2931f7fb241329f7fb2dd67910b8d9291415b9f453d161a1d2af35ceb478ef26cf746c2dca24c9922de828c850c4cef9491f75cbdfe26c8f23e9528c26dfe25e8323dd6f709b61ba58ea9)
(br 116
(k 8 12 0x752ad1d44458b1c4ee623e93b4284d8ff3b48d531028689b63d95922bca89b461d4c9da2698986523bc57cdc175361754b3108f2be6e77c249488b0ea8f11e7f9bb5e230315e528578ab849af1110f5592ba2c7422daf295b88528caf35d6656cab23b1b1164450d4a6576326a1e63a889291171199845c44da23d473761911214a323aaf10a2bc8f3686b46d46c311e45d46868a394b5d9307063cd626226b3132c74d9130a7a2b249a9930d14f3708b89ca48990644536c76188c9928521a4793147c23e8b37889b54af7)
(br 132
(k 9 14 0xa59ee89a5e4de3683b0c7bacc7b8c72ae2645e5e44cef8d8752768ba1596146cb2ce0ea50cb7fa1a32cb3809de31cab898eb1d7179793735cef8d8559fc7f95625dd6b383ac4103398fa0e0ef46d02799e9171d70718e61bbe5e2cccb0938b957070ab83c048dbbd471d25e519022e96220424cba52a862e25c6507f25d621671f7ba842cd3e2bcd75b9e4ea186659fc75a9c1d6753ccf477a8c6ba0e8f8509fc8b25ddeb155c4430cb7196933488390744d5e285aeb71de83a264bd133de6ec3408ef41c116a96199430deea13a89325c22e6ec31fe77a6c3fb5d6329146898eba5883bae6a3fd254450746c4463e8989325c8f83baebe32c27c8f9bd4a9aac4479362949b8f88dbacff659fc4095e52a9e761fcaf0bb2f12a58bfcf79490d4044dccb75a5e88c7c869968d857a4ca99fdd7078b91f4351341c0fe1fe769b58a272509726d6247dee4351f89ce489a363ae5e3ae0f3525e8f92f9283aecea9bfe7b111ee2975d9792f09b5892aff9292f2be2683ca4eac9)
(k 9 13 0x41c7bc647f87d30def392265194b226ff14e898a142bde6a4bca33de32a5059ea651a950a1f4f222c899fc831f4851363acff3e9e66a4d51b0459373b7fcbc54dd7078cac44ed2f9c835c9b3fcee621aeb14bd13a0822c795893b3fcc44bc4bd3679b792f1d553410f23a8631d4ff397f852cc44ed4b397bb2425e26519ee4bcf725e58992ff98ca419727a5a7a1a47d41d39898599ee518b330cf3399a8759277f9e426e796184d9e5ff251466183ccd5d654c99da5ff0726aa083fd567d0fa61923759ff650aa2acfb353cce5624cca30f34b49c23cf231d524f54b3dd32c316226479a5bfc4c8fa1e4c747a3e0ea792c449d1f3caac3ca6566eb8889922624d46a9166156b3a58a3839e63a0f251abcc308fced1e63bac26d6223cb39ebfc15eb31371f6383cb0c43e7a519eeeb4792747d3309b8f93747d2dff112266188f759337fc1d9301)))))
(br 98
(k 9 14 0x879d663acca70c759859bfe7af9043d667d7c887a3c87bfe0a2cd9226c75ace3a790ff8ea52136c711d43d36ff1164d9760aa90eb29d864f9564359227686843b5cdaf9529332503ca649d83ca9d32c94a5ea0ab47cacef2564754f2f2c44f933137c8939ff1f44c4f94e13f1d47cac8cb5e0b1b08f958af30c97bfdde41555525ae2a4d71f26490a43d52ff15e5394a508a742bd4548b1185f21de891fea9829f42c4ab4487fc15522c4a51aeab7c8318a52a50ef5649b67a4dc82cac4ae0aef11e11e63aa5df31098a568982b5e5a2942eaa63b112729a93521f31828a9264b1222ab1322a59252bd443cd7449324c50111155c3d5305968509e43f8eb53a641ed2e4591e88aa63a0eb5894b0f0971c56252b5c9ca82294a93d843d2d1ec986c1c589f264849cceb130e0a0e68d91f3b3e5055287c93e879447910f98c1413663ac5ee2950f0c29f7c8ab1e4a931c2371395a774982d74fa40c87c14af1625395255b0c1c4ef82a947c8b329d92f520a415622bd9221c1ec6723d0ef911e8dc148d91ec9529b488847abc77aadf213e87a3c2951e833be0a7d9e93b1367aacc7aabc7aca43dd3693c4483cd427d6213689c3d5612644abc4b92b49936b136863ac4931f55305968498ef4fabc22e0e77aac26e7a599569929421e997a84c87125a7d55c460e46cc782aa63ae9)
(br 82
(br 84
(k 9 14 0x41c5bb5c21ae95ba0c4fb2c9ea0a7491141ce9458a0c1d0eb31929c96e88905659113a441966b721a26d8ecb3abdca08b711ecb11eaf8285ba2e55c45411075991f41c5f44d6e2dcab65c14fa4442571155a3705968e91ee8994635c8328e5e8d8a383d061a890e9254ef26c869d28310d74b5d860ef47e22255058da6c3265e88a3a21e1a2371d82a3d8e2564165a2628fa548f8ea1ac765a4c6593674865b24429970541d1b10e41c4447d2b82a6e8dba4da1d47fa0c65a7c32ba465a0e8d8b713ecb7f91b32d8f053e87ba8c599ae4ed3941adc466769aba420ea651c1c2148b1fe9796e4fa0e765062ecb86ac41073b58895a0dee3d50d0e31f518d71399d84f3aadc8c845acc8335d6eff11f4c89928d6677b1c5ba3e5e35cef44c95847a27054f9af19147398d8d72ab3708f63bbc4396282cac82c7e2225642e6e8335c6b9128f1191064d944ea8287522556c30873aa3282acdd2ed)
(br 66
(br 134
(k 8 12 0x74a72ed4d46b8f7236b11d6a39cd04659355062632dee1968ddbc83bad6248d35749231f249cbc8dd07064bc849d3351134dd4244dd6f911b759f220e8fd2d1b3ae7341af9d432d8e0eba0c1c97a0f194249ca4a97be4e959a1c4390f5390f4f84fb2d8e424418ea53be4969d65389f84c94659473907529e32e9599414644fc242ceb1196f7a9947395bcec8394b196f73b67241ccb849d230c1acc36ba8d1b21e4fb2df317)
(k 9 15 0x3fe3305193090c78c87fc66aa31deaf908cd1cd77cc94226f99b9ea959ae23ccb64c6c3263e95843be49992c447c8959cc49a3e0a196731268f64ba4599055b882add1e2270f63889be5096591f4acef8890516282a7cd78d882b0dd21aec3256748b11ae63a4e3241ccb4ac44a3c43d66ff196c798c16da7d21246e0a43c9f7c87ca7dfe35c53a65391098b8a175c44589ee1b50f53ba43ad458887bd150f74996730a74387cdbc849f2eb3a8a72260a8f10f27c8765887b2cfa1253a90ef975bfd66224994247ba22e903fa3dd2143393a53228e2ef91117f91e8dc15865a487a6484933111061acb333be42f94e3991e47d1335ccb7f92b35e37055b81fe2274cdccb0c306b3a4ea43d4dea0eb2e9d4877c875a1dee8f22e11eaf7ac6c97a228d9964bd111af1b32ede47ccb16223cea43acdd6ff64cf42c566162b310732d62739b8a31467bcec870ef4ae225ba0e65c151e26e51962f92263e6566bc1636464938b39dc947cc1447d139c91b2832f649f2f563cb41633b18f171ff05988899d505a08a34ac3fd06b712b5b967114c92b25e2847d8dc4ca091b96bd4509662cc4ccb4a1a388f286566bc95f223c87b1c3de1eff1ae5894627e2635e0b1b1fe5465631ca3a38ff87887bfdaf258c8989254ae8a5a5454091eb306ba5623e6f513a92b82b0dd240c4cbfcf50fa1af174ee4ab10ff23d6e51447bad6623c4cacc4cb2d8ef713b8c8a214519a9ba423cc759996419aea318e4941ad8f2d07d3adff1959a1e72ed))
(br 54
(k 9 15 0x192c71093aa0ab70831d4c97f90f1d58ecb1065b8649f28b658b1116b77f8952dc4592643b2d8e2a663c15091eec93e51e5d08ec25663e4f510e1fe770d64882a3cb121ec76593b233055b9c48994e2cea64ac829f35347864bd4f99b8b347465c3cc97f895a4cf910f8cbb58e9916e648c939875325961367f24c82875415f227a7564a3cba414f9474d711ec93887ccdca4bd45399628e2677c7482cacc94cc6c2ce0a21f414163225e2ad471d8489bc5d2d3d4a0c35920cb1fe3a64a8d330721226496c3d0da0835d6e65bfc958a34861e99162639ee1670f35dff1976811f373ad1c6596f2b1465bb5df325162518b328c95a3ccb82969055c853d7a8c749e0b2b0509673790c743a89b3f94f0f4c87ab2c8ecdc61962ef35c5b9632b7c93d25e4de5a20b479ea0c9e8ab51c76124ad1f41c23df27b9ff3d132519ee4383ac6cff256619668f9ebd5931111611eed10f1628335ca2a627d06f419ae5176cec478ce99155849ae424a18e9371430d23dda7511e4ec3fcace7055b87bd1c4850950c744591e5565e3d68e51d537c9274f63a752223e5078ea6435df22bf1b8ec5c9592b47a3705618919ee2be6e217053b4f7a9a048f1164392351a3a14ea9a048f82dbc4190f175992b21ecb126538c33f89320685a0e3d9cd5f37085abd2620ec32cede8f0a73f8f92bd1f1b03a90e49be68a3e67a90c3592e9)
(k 9 15 0x27e0ab7083619055b9746389f16e55a8cc7448c7588a341c41adc41a3cff2d0a330cb7418b74f8a364c341d68b538a32dcef41c83986e93fc743bd8e415863fcab31d662cc82aac599931d07b64c360e21c3ad0e7bacc1d65e3e4f535d074aa0ac312a1df1d13b57c3443bb65e21dee4460ac74791b434a9a3c8ea2647936475dec72123be2e8288f35e364351d11f058386bd2537156ef8887d13647cdd139cb0c898e29ca4a204858d64fa262e26e92a26f926e86bac86ac488c2c87a7264bdc88a4a1eac743672ed43acd4610d1f50ea304f9f5fe3b58e25e752733b86a2c8b91e31c97aa6a3bac3a94f3b458eb13e64a8c4e5dac743acc4348f9de4edfeed1093e5393e8ef49c758eab658f906bbfe5e35e3635e23051f225f194449792b35e3688cf60a7d0ab889f213f1b23c2ad12d782cb431e7284841d2b093a8f955889be60b1d1116b82ad132515682c46924bc4b91e7111647c963244df21eecb1ae59a2c6ba7655a248f9cbb56e61))))
(br 74
(br 118
(k 8 13 0x10626d5257b1c1926bca586192f563a8c29d2b10b139491f21e61cad1e47d2b2bcf56391f44dfe4a48f08b30bfdaeb70ab1de4c91eaf6382adae64a8d8643c89abc4798e325fe94b0c7f98e3251e17cc231d0f1432b36bd47c91e949564ec949f2617fb5d6f251133d56e30c618f94a5eab7958a930c28e26b78e889add3e3d5051125492b94addae28c44e626bac47f9374ad1f7a8a3898a36badca964c6c46dae2bc85a52d725647e76579276ba3c7a95e42d0f47daeab5b9292ac94956f911d5395646cab549d44de268313746d621b54e46d2951b244a4ab7c8ab46e0ad7618af10664b0d1d0ab87992f563ba47f855c4c13f1b7cbac9d84ca153e64bfd6223cc724263bfc7a8f97f9f56ecb)
(k 9 13 0x21e80a5e83b0cb71d26bca42464f6568f35d1b3a5861025095f2893255cf487a372d5bbe40cb49aa4e96382ad022ea8c990814a4a49d4c20fe8124d2351ba5860ba1a475174c3290a394956f914e3aaa436a641fcca49d1e29ea39495663ba56f1d11b4a5462366d4c91d7492946c8ec1d520d6c317ca911b5185d3f92963cb51d2523a9321471d8383fc763623cc7749b56ec904da4d321272b579622bd131565893f1f8d89f09b475524ad5e93093368ef28e4fc4cfab17490f35c4752b498a92bdfe99049a648f958a36bc6c43c47c04d7968af29ca32a4998ec1c2c4a94b6562ac49a8dae0baa70c75494b46d46938eba5861fe136e98ea4cab1362369b3fcda226c713254a12ff3eac59623c8eba453e3ab38c72add3130992a48f3a63b0711d898c795847cae0e11f1d8d84798f1d74b0c23c8cb1e568983591f2b8d84763e1fca39ae26c712b30a3dd247c558749327f42d8f1313e89bfd96157130a34c8ab74c74ff839f4949fe257298386d11294a127f112a38d83694729146ab74b5d6f05))
(br 118
(br 66
(k 9 14 0xef29c3a536c90ff4194e2bc64bfcd62268332cfab712524b4557864d1494a8e26515394b4858519ef539ca52c97a92b227474dcb49934525e27def5375885abc7bbad8e09c9935b51c6b97da40fc6f97d4dfeb313744dea21ca30fa759fecb26e94c449588787843cc4f564cbc89a8a54464ca5eae95988344c889d2ef10e4add6a7619191fe89ca457987451924acc9619af311134ae5223697b26a2f52321064fcc5327d5ba847f82ba6c83106515362369b20dea3d5de3d6569311f888f574a7d8e1fe7acbc89c6d9235d390a2cad4e6bc6c95a3e6bc44828ea888869eb3914e4e52b4d9074528ba58614ec31664e63eff23e2568fce5eef525e51b5c4a61a7f87b28e37135baa428450bbd86758ef32cb39c885abc8990595b0c9b98e86bac6593b26672ff418ef142748a128e1a8329c86845cbd257f90d4452f75ace1e32c515f31b21c89abc92a362648765bfc47e228d895d1cff65bad3e14235c4c978a1928c374a0c979d61a5feb3050bddd67fb2d9212c5b3ac5bc2c51c349dbfc859fe82c6daeb1)
(k 9 12 0xeb47abc4a63a7a8f574adc0d27aade4a2ccb788823d517aaddd26d055ba5864946bba5115b9e447d131cc32d212aa4ded2e939bd56e4943a4e6f51164788f1565e88bac494e963a6d663d490c94ef1d693c4c53936479e55e9923e5983bd1f4db1c3acaf26e5eb34c895a9cb347c7fa37132261668fce5eef507fa2e5ed75b887aac418972f8f56badc4d9034168a8e94714e4dc8c86cbdeac30a2a6d868e8146568fa6deac774aa4779562ad6630d461aeab749960cb8fd0549444a49f3610cb47e8ae95b8af0833193e23d1332cdab728ab4aaa5a4a398a324ad3788acd3218e87a36992566bc4488a6231e9243cd7b4ba48ca7235cef44df24653925689be56e292f909327dd67fce59624c87906a30fe87a6c89a7c585493f8ab51b5dd261095a268309f9cb5d6e0eba4cac1070d759ff39156868997fa7d9679588f53bc6391913b43e32c74ccbc779871b1324791f55877aad871110e3aa0a35cef558f5464a4c158ee90a4bd56610b589d3371872b41855ba51b8983ac2c9cbfc4591eab6badd527d))
(k 8 12 0x74b0cb30752ac28daf3720e221464992b3f98cab7cadc748142e93dd6e7588aa441c95c4c52e22ef101a983fc465677aaca96191d2a56e4451d2a43fe027959a641d7115982ec44f90e97c9d586095cbceb2905129d292ebe56e2844f4eb11548b725e750c69d90e46cb30d6b73a8b71fe8dabc5790f6f0a9a3d1b57bacbb3d0f74bebe43a521fe8dcf4eaa964859e26779ac358da26e7f2ea6ca71f41ac3d92b35bbd5e2228dcf54ec313d539060f92ecf42be56649b4d625701226446568332cfab70d6538fa15f011019e9d4a740889948c9222979f4889f226c26e1e891ad933d7facd3285))))))))
(br 132
(br 94
(br 88
(k 8 12 0x35d051234d9af2503fa6c9f929748f9de839072e8919d621e0e2028395567359c84da34879e6809b45c8b9419667992a8c4593679a024351f4f8950f2808eb4fcd4ba1666113e5c93639c3c4dbcd0192875bfc7f135184fe9b065759124587d3acf29f02ce6a554087596683cd4fa10f253ca8e72cb11332d1624725197054d861a2ca5a4a9aa8e0e21a4fd1444ccb35d073f8cb35d3f357589f13ea31fe37a2d662e52920e59a3e86d1497a0e3bcd7b18ff3ad673523e599af054bab435d5e35c7fa3eeb1ae75cbc869160b389cd50d75c1c77bcd1b4b87d10b43acc59935435964d60e41cb392c0477bcc4b50d4d60e1ad2e59841e6a7f75ab49b8af8687c9d65d16645d2f759bd7283518eb0f93ae1aa3083869ae59c9477885cddaef30f93ae1a24b3b48c2cd319ac2d1f7fb2c868eb8f93316ceb6bc6d3e85)
(br 123
(k 8 13 0x13975a8cad9d69796e3ad466b12e4f851dd70f0eb3bab49f1d647cd7395196f1314a44946052ce49cb26b66b8fa3c8f89f9d93b818850d6a39b64603bc3d0142c947ca4647dd739519354bc4de4aa512f8fa6a0ea8f92c8c9aa5e3fc7f9fc9f92bad5a21a6f24a8f12f8691e4fcdde69b0879227b8988fd150f5b91347d463d447cd6920f57596e569343ad46b99791f43c9f2464361e3adfe4fab44585cd3e1627e96b7147a584d9b64628f0f2446d858915246d44a3e4ab31355085194228d0b0d14279c95f22046f2b4a124a25e929867223e6f2a6649fd0aa375842b243d6022550d3d5936123286bcc51945868a39a9eb3911f5c88fa5f4525f3586ab52e06b4792e4f10e1929cc7d2f1728a9b9fe3fd2f86899c6479c951e8b5292f22c519dc649fe8714594a0a3ae5e9711f4bcea85a3d66cb)
(k 9 15 0x1ea244559e64a12287c960a8f0359fc6d245ea0911b5672582adc4a83acf33943e4a2367f9fd3324b0f82b2c868b31fe75a7e4a26cb715b87b2d1b82a142849f6b91e658ab28479996a33684f50547c7d1352835e4a89ab48fa8cf3759253d4929ea89a7c47abccb23e899134f596a51ea3d59613e850cb21dfe479b50f48433a464ab3035cb33090b255689f79bacea51c87cf449caf2961e2953f0513d4151f1b059bfe4a255137a847c960ab7082a7daef31661fc91558f321f0547890a6a9ebfc3cbd442c153ecb44c2c167353596e3acb30af919667588fbacfe8511af55193d102569391fd1948cd49189b28e5249d23b0a72f50a3b28a39493986885a4f654a67a2cc9f09735ab4a39aa1596097559ac778ab6b87f9ba5477a8de651c1fd472924694a544b5374ac749488d9cbd42bcab28cc232d2e2ac57956871de5791e3fa8e72184649ad5a28c54cff35ab50b358389108d245564d95a6b0cb23d1232c8f4889f26c8599235acd0a8709b2be460c2ab8384fc7cd775a548f8da21a59a34c223c85a46af20e7f42a8e4b01)))
(br 86
(br 130
(k 8 14 0xad9971f172639970b09db1e3e65bdc4994e2dcb1a7888a4b1f29dee1f458a6d966d0b98f99632d4e1971f7b83de3eb926cd758a5c478855c899a8a9721596172851135592f4957244e36611725591e8d881368388d62dae50b3d1224b8b94287f214b71f538495728da9d1313645bbc3586d25d371f0c73fd1631cda2e51b3fc4fccc519271f42b2d6256c5391f2524acb05b4794b359362a68525cc765c7dee56c63c7c63c4c27d0acb85a944961e638ff10352e4a757b91f1372512f2f0c73fd4a40d364b9b49493b7fa1562b3)
(k 9 14 0x3dd0141c5392f3fcd62027bcdd1e6bbac809eeb310a21649a84da24e0e5986198ef71ef230a342a07072020ae9b245eeb346ca45585c8a755bae7a2145d10a36a0e930f73d9668d949072cc31cc242baceb11075c7c88ab275cf54e1d43f91328e22acaac4794e65bce1617263bcc5998e18ea1889d5eea514a35cf3758a52cc5995e52d1eeb3a879a9494c1c79bad2630caf0fe45a954e29707083a151e8fbac3fcd6b380b24559e6948f32ae162549b22e4618655a34931866ba14126d7388a19b9b60e20c8b1fc284fe42863b25167513e3f98ef35288535c4588b9da9422e5255a6d66b112f79842b2e2e22ea78f822cc2cb25ef314e6396625c9e9bd97177b86d514839672524659a0e1398fa7b174edd6850cb7b89f25c7f20f1f196f78b92f22e97cf5e6a558814e6d52bcc4dc7c8f89dace4b01065bcc2969765c5c22d4e4188b65ced4af76488dbac428c94b89bc6dd6a7125146f391842ac46b1ff5b5989bc8d1375c044b94a32dd61d3130eb5888552b2e2e21465a5cb32b68999692bacea4dc2154acb79bde6a246f3494499ee7b0b70a35cac50a32d2f3a8cb3ce6a9711f358c926a92a34757b8d70da9b58acca994622c971b4146c3ad9968558c1e530d0ab52a0e45cc90eacb75881c1e5223e65a9452cf274acc29679599ae45cb331e3eeb85864a5c77a3e42d033bd1f4a8ef40e7a74a9446d0394c1c45e3e47d179e93d0eb1f65bad4e2cc59823cab59c9459c1e96790eb7994b8391f3cc54a9707a28aeb248d49e4aa308f47dd61934b2971f83a56031d))
(br 122
(br 70
(k 9 14 0x858a38f8e920c44bbc4991275a3d52c720220af7528f70ad9de3e77a4c799468891f74a25523a48f11eeb1d248d1e649e479992809d63ae72a30ebb3a5c51aa486905a891141475bce7a3a877bce528553b0c3bd261ad0d538ef14e779ac1dc6b26cf71f888ab12986a9e0e21b0726c80bbc77897ca61aa77988dda44d94e26def2308553be44aa5e7b9118fbac5592f75c1d1eb911f88847d0f27dd6f723e87a5ea720307429252230b20f012169d90b439d6a71232964af74790f24b1f4049289f43e2229e874a672f729e4ee1e1af294153b8f8d73249daa65ea751847892d4e1f0b11e8698ef774acc3e6262963635c91a376f2768daa483a3693948369463f9ac94a0b1b25288911a9aac2a54f3b8f93b2262433b91a0f298091f23f232531308b53cedee4450514e3a5678f9114a5056bcc447d4f94c8c519d24ed054a4c7b3892c1511a4ace16b7)
(k 9 16 0x3ac9ea52811f2949d67553b0c3a967436527cadc2de1a4f62216f312ce0aa91074990d16f2d1d61e63d869d6521552ceb623e9375cf62243486a7aa77c8b3126f90bb2d82ae47b8f70b37b8eb41d2729051975355cc065a2bcf706591e9375aa4226658d64dd1e8fa8c9b7590147c4a53bb3bdd2e3dd66b99eb240eb290d7ada630524e44d4ef91e68d84bd1f35926a35c9313e56ec99e8b3c1cf32dd3516e4b8b72e513053e45196e47c6ba3e83adcfe2dca949b265a951053e58e4456607589a84f92167bc156e1137ba84af2021d5eeb311132deea9649f41e6659595bcda429d70f16e435971321e56e8e30e5e6495b43cc9a99de4fc6e7a1673b13d3aa76c90da1d4ab9ec444965a9ec163e226b723e89b1cb31468798ecb18e9ba626d236b48ab888ab46e0a23d1f5c8f364855c3c9f658e91d27521c4961f052ad673d0aca0a8f929055b9e618e9f2b282c3d972d8591332cb3272c713b879926d0b72e6be9d85cb2d9216987ae60b3d0c729e82acd465b8c918f0f65cb4748b73a456e1ecb9d8c997c35eea5))
(k 9 15 0x758a5ae4ea3a45cb2e2e3bcc7558e91564f5e63a9d28f1d2b332c31d568bc7e161168f1e66b47d211e6658ab5b86192e8d47a3e952765596e6589511e45974779ade73d0f3237172693925c59c44ea1b67ae9539171932f276b746ce9083325fe4ecb787861106854fb2c8190a1b53627d96f31132770f659d2474c98d88e954276adcbd06851039da368b83b2e4c3979b5e6a711b13958b2d07ac9921aca33a63b1f14b59a7624b354bc75c5c5c88f64ced464bd3b5b8c325e8bacdd22b67c9221633b41ce44f55b9dc3ca58b19db259627645ab6a711e4d907370b131e5ecb79bde1aa527a1d28db5cf36186bbbd1f23f255c874ac443d9617422572851b5e73d0cb5c8f328ee95891347cd75bcb6620d789a3f1b1def316ecb0b78f92d58ba52e1962c5e6ef0cb9ec4c8d90323b3346d4e2e5ee46c6b9b563257c8ef13e6bc4c29ca9618d71e689588889e67910f88aa4975cd6c24c74a24a75498e1cc4d9066ba8c63ba4f358887c4477bcd7213f1f2171312947e962246d85b5d6f311296b8f7079cf50aa75c89b16e87c4cef35d62f90b729e262de3e18e6b93f132971f888893dc42a9c51ac64a21eb142dd2b346892c748b913a39038e9e6172479847310232d1e5ca161e2b6718dcf421f1396888c4c8dba5254b68e3cd1125ea9ba43690f42aa6cb166659cc87835bbde621e8565ae45b90f65bfc539971b9eac41733d798a71728f1e663b2cb392bdc495194756e31c1b4ea44a3c1b67a87a3ae9598c73a6262e431de68ea3c639d30f08f46d0a548a963a7d970b22236a7a31cb724ab3488a4d6cab0e63d91ec754c5bba51146e1e1f4a9214c714e2668565adcb34f94b4ec65cbc6389159c94e98ec7d4b05))))
(br 84
(br 118
(br 116
(k 8 13 0x7ac442dcc37ace444dea10f89aae0b2d1ae415de266ab1124fc6d0d8981571d96bd47ac4431e367bc34898c322e4e0a29c656c30ea6298ef58dc16b69723a618c3276b77a90b23a31c85addea61cad062bc1cd6ef507541636c353847d560964acb72763c15de21a61bd5af3f0a2a4281cdc3de570d41841c35ae3dd0d2251e434474afd061a7522686a06ab04d9074595c15864dd1f3bc779371b13677aac8c88fc3d1b49e0a88a3d8aa5136778a73be36244a51ea9f47887618c307561a6d8f2320a28f1323a0de2fa969e57c2e4244c446568ea5a4ac7acb60b5b08d215059da9c6b9ea4e4ab8ec2e1e28f21242af2429692b86c4e0643c85a228992b86bd5eeb3)
(br 136
(k 8 14 0x56ceb21a1069d7a875cac95c3d0d35d0a8710a1468d272857aca4778eb7a94aab03dc7ce63bd1f5591347d2b86c142bc82b0cd71051aea38d91b879eef5ad84ae0ac32568f8958758d9b54ef511b7ab5e7e27c4ae1a83156d723d4ab707ba95361eea54788324675a3e56514f511b9f8759188752d5449a3dde246c30a33bbd4a51ee1eaa29e53647bae3ec7126618f649c42b5d6215b77c9d0e3d5ee4148f8f5475de899ee424744d91f2b12b8290eef15680b5c8d87b55c4e5a20277a1cb110dad94a91c4e8ac512128e3a47caf89887c2dae2721631fa2a144bd2b4391ea57582363ea314e51e268fc84519234ad0e82c3c90a5287886a3e8d9cbddeab3)
(k 9 15 0x869fe6298e972972304dc7dfe80a1aeb085bfc7fbae321673531429e6a62bae1af70ea23e86a248f9aeb34290f27687a16f77a8ff42c85acc47d191070d9dac43fd66f752adc2acc77a8b33d43d58f1f8588f1d6850b346bd6022cc61bac598c375a1429c8346bd43890b41a961aa306491d59cb6522564853a63bd61e2471d12923cc78ebbc01bcae992b68ab394c4e0631487acc8c9de8f92195b1e0a106b711eb31de6ba26232f759a2c8ca3e899217787bc6487c4d1f599ec8788cb1c43c8fc8676a9acc90c8d329b7f8b335c830f535d66a70858786396664bd4a59cd6d131397a90f35c9f8d759ce50a4e490a733b528a744c599746b9e420d4a7abdcea2270f28a90cae0ab71eea286bcfc7bace72ad8692b04cca626f50a9a656626cb38fbfdd72f1ea4161a3acf50ad2154e4bd1f0d9b93f14a1219fa9d870521a82bd4eb958c311228e72f523294a8a9cbfc2b4a7618b0c85eb3f0a0a8b5b8288cc151ea509bd7453c8616485fe4ee1aeb8f84cc8451a430d0e65791e4853e56d570b2b64aa3e8cbfdae13d8ec0c18b219ea32ff7785bca4315324155a449213d5054f8ad86a5c4d92144a1a4153ea53ae271b)))
(br 130
(br 98
(k 8 12 0x10f4a48e90f4dbfc3d95d4752d17536c711f44e526389b30c9396ab4ad90f1ea38cad4a08f52cac1f52e52c7d134c84fa5d5b1b04192747cac31e62ef05f2369f99c4e5b11055c7c8da1a9b18e55bbe7e47ca721a63cb66221a9b086da5330b6c7959498fa3c2232d63bbd4af3077a3eadd764e8790f47e5a11f476bb0f23a44d1f3ea1f2d5592747d130b393d741bd114c9621b5272d638a3ab62951f2b24e545eb1f0f62252e14a7d2247b4fc4e36e911d8d8ff1262e91b4cc7443d2b38c36421268b42c30ce30d15e4ad271b28ea7901389d21dd324c51388aae5b07)
(br 88
(k 8 12 0x41d3120e98ba446cf341e3e41ccb3ce6246c47e7f4509ba3a3f2d749b43cce91d25bcfcda2acff839f444a0e1bd115990e3a495a3e971de444e995cfc444e908363a1ab79591f445e73128a5161a435162dd0f8d890a1f1155c1d862cc7790659a64b741c3392180a1ecb7fa3465887b2e8e41ccb8f90726c1f53ecb8d9072dc8793ecb7f879bbc88acc49b2d8e21ee91367121f131468892b7492b7b90785a0c22d6e4ac8fc3cde1f41d64e8792149e16834fb2e1aa5)
(k 9 15 0xc7479ed2b0ad3cd863cd4a9b0ff46896bcc63a1b5121f3d52b2c65895a3ef39f90f5992b47c8ec860e0f52e56f1f0ab27d96a510d2e643071d2b38592b0f34dc7c2e4c75454acb1ea3fcf597acdee7516e2de1a0b7a8c34909f4ea1ee3cd078f92d74b0c2375d1565ccb63e74add2a14988c3c88c8427c8f99aa33d2430d10d79a0e2dc9f8dcb474a363a465c6e7a23cf346c17d565cc1e5a20c96c1e1b0b08386a3e9590d7991f888ff65bdd4a46cf3098a3d72cb41c93a5a32dee18611f335cd763f110b785ba51a891d279817caf5bc348893156ae43a4dac7236809ee9b26252a3e563a44fd5b5cbcc5c9ea2e4c3adc6c7a9315c88db1d4a8f25e8d911242f327f1b5c8e946d8e9b8f8b923ec724281c44e91337a94a48572f377811f44c9c8da168fcb5735b25623e165163e11f0b47d8ea511d4a92b48442ce6c73fc90ae51a4b5213dd0b528b956cc5962b51d21a32d5a196ad94d142e51146865c7d0b86c8417dea2155e6591b61895122892b44495b0b10a42d5b2910a468bb015ccb60e930753dd0f868839e67489e8bb1f3a636c311eb74a91b10d98a0e9112241d113a61a47acc0b790cae1a2429ec3636c31e641d0a46c5b88ae51a41c9b2bc86851477078db0c4b91b83ae55aa7)))
(br 122
(br 136
(k 9 15 0x6494a1d47bb24fb3d18b1d043c2cc53dd4a31c89bac6391f75bdceb0d112172eb5395b31c3d91eeb7b8b930cb308f448b332dee30d4f0f21a558a75c91eeb2167bb1cf2266958b92ae7b0f186eb31d0e32c8f24c6198e2ae1e3ccab5ba24a751a349998e4cc2f87b3ab1c264ab9ec3cf225f0f438c32b665ccc8fc3c47cf665b1dee9d23e438eb4348d4991b16675434186a38d8c32e5d68d5384f61e873a58a23f0f10f3cdf417d0f3c85091f3343a3431cb32645c9667b14759b2cf21ed0e2cdd2754ed1453992809121924cbdcfa10f558c743a24309129ebdd4a29c63c2c869e41665ccf50a42cf68721a5c91f63bdcea23e5c9667b0b33c9eecb10e2cdd232deea5083618eb1ee8fc3d66994ed74528639667b2dc77a8d1a41cef32ca305c9dcef46c7d26197291e6c3252b72e54e22c91a6c8fbac87b2dee2aca523e21d863dcef47d8e226f747d667b05f3c8ab52b2c20d8629cf747d66994e82ac9e439ec41d56e908dba4ea4388fba556a523a20c9f4ea658b21)
(k 9 16 0x31e370b0ab44c3c32dee276262668fa760f2113a2573b4bccb7b851c7cc58388fa74f7132c5898f728d0721ecb3cc51c6e172d0d7839e62ac9ccec90bce3e2632d46e161d29ccec4865687cbdef0d2ba13b079091b32c6bc1cf3968f742865a7446e168f9ef0d1138fa1632def2d9c8859ef0d74841e42f314ea314e7b883ace028510f3ac43a1e1d5d6b930e0e4850d20253b0cc7798a721a791fe63a1af7658859ef0d1ae53b0c85b1d4739089a570d7ba1644c51c358644d8ee946cd43cc9092a43c1ccb4e8f71e72110e799965bce61a1e66b8f732a74838c32cd3a62cb5323cc8728c5b9475991b538eb14ef3438a75192f7ba1453a467f92f25a1d4a790c1d66242a75ba644b98e5385bc350720e4c96f132784898eb7113599d6cb7b907438671667b14e599bd473946ca41e6c72dccb4998a3a95514689cb521528899d4a5107226a54e90d498755398b2118a274c552cb4e22dc7923e62946a5107274a744c9e18e8f3c9468d9c90b20e5b996930eb43d2146a9c619071fe87cbd669d20e899213cb153227421a4ec851aa70b34e94a1d6730b24221f214b53212787d752152b15d31d21a4f6022369689cbae3b071e65192b0b2530d4980be43ce51a8f4349ea3a2653946c6d4e0998ea1b1b11d9cc1cf325e86a0e8725a25a998d83dcb60f136290d25a4b61e2352d89852a8e1b390b3948ff89a1e0eb3986b2deec9))
(br 134
(k 9 16 0x27c18e8f202799ee7b1eecb9aa34202ada167ba0c9b3d996c90eb35cc730d1a19679c8d076487d1d63eb2d62650f7404619663dd8e10f4575c447598e61879b1ceb43d732946887c1c20ccba2bac1f5fe759076bacd6285172598b923f45759033acf71731f2cc5cc4cf68d9d23ac3dd0653b0c4da463ddd6b9798c32cc61a9cb91d70b2428e973298389b0f72abfc49ae47b962eb659d45b92627cb710142a4e221d6b312251a8a759011472942a4c659ae43cf75c92341d865149c8f380cd4a2c45d6a74683dc4c4068aa72528099461bdd9223e52ceb858b914588bac75d2e027920644459ce60232c8d75c4c41e3e85ba49490f166c73ae6af73aab435d6e1066badc3a93b4f89f64b2dfe4bc32643111d7390e65152624c973aa2e28c39ba5570708951849c464274962f38f821cb19c85c9073f90bac32e4e9c843957071666b906b7156cb90bfc11e8788a3620cb315ed774c0c27dae1bc90a7d06485963a51ef3858c90b141ce42833b57e72b722620e7621f1359986e909b0a33aeb6839c8b320c8f64c442e53613f3716e5ccad06f310621f41545393a897cac909d30f32497ce6761264d9bc978b9350de47cc42dc6f90a5a9acede6cb7ba948e8c3978819ef2f6491d8d8a2a1cb110b44e42ff2264dd13908af58c0c458c32b48f4d93110f133dbde2247435d6329156474c93dbfc3a92b46438c854a2a73912b43c4bb5e82949c562eb838c326c49992791391c51152a1e295d6870eb20c9b52bdc2258655dae24c8b21c83528a775ac5e6c5)
(k 7 11 0x47d0714b0b075a0f45a591f0eab389865518969d70747d2b0113a2760e08f64bade60eb64bdd5a3cc6ba2635c3dc4d921867758c1c18f13438c313f13156d758c465a3ac28aeb3bc1d1144c2e9923fd33218e89e859c0d0796ac426f039ea943dd4a41e6b21098a47033ce8a25e77b0c4fc4c95a0e89ac65b1107b222a57992d1570f2363d87755a172183c75d2c5)))))
(br 78
(br 122
(br 156
(br 89
(k 8 13 0x7b8fc6394b2f41c8f855c862642c4890147e434b839ec878752f4f221e8d29485af5ee8f2168991397897c4e5a444a2c4c48c2dee47d013fc55c4c8fa023da5651d0145957079083dc4cf706f3d9e44acdf2f87a644ec7b87a268591343d0b3e418c3f87bb49092263ca51a2de755289f42d0720e3dc3d56e909f4be26216e913f139392f27c4f98eff9092b08f4898f0b0777fc4dee13589c0474c2c2f656f787b2c48d0b44cd70df3b4691f528ed234c64450711f9dc3c4f95e3792947c8da28949be5f1307e278de53ddb0b4c844d0b7ba1f6f22656c2e63f3b87d643786f2beb643d1f76c057aa3)
(k 9 15 0x1469a89b1e729468a321ee9768f3226e921a89b2d2e44c9b1fe87b2d4a3bc3bd47137c8ed1df3f2362ae26f911b4ad1ea557b1c46df2237594049741c26c8787be51a41cf94c8839f29323674a0e8157886a1ef31e7111d24ca5c7984cc4e36f92663fa1e46888c850f2e91335d3307558479d2870ca990fe87bcc23b1374933117211fe0e47de644ce987aad4ac511143d327992b838839f25d0ea6b9e441cf93a933138d91122687a6495c1c4ad5b53a0e1ee271b5790112e44df29911f4b90f7cbcc12453c3e2647c8e9d48d2664307559072364860e7510f0d72183aac539074ad134190743dae990c741d0f9793311b1f90bcd4a11144eb689133231564a6370721e8dbe479a9546c315b439074991148c46d87073a8f311b4351f3dcfc94a3a8891140596445e69708f10f47b2e6647c8f8ec8c1eccb3fc1d1a59d1f222b3a3f3f226475fe59e229714643e8a167779ac51c7eb60eb1143e5f2312647a3f074c825c9b28e3f3f12e4bd1f2b10b1e70d3591f90a26518ec519e632c7525a9921e97bce7a41c2d8f7958f665cbd0e2367f28d0fb893c359365191142d0f478871ee75659e6c752ae42bcfe41cadc3e5e32e262273314b1f5187f11e6591b4350b35cf41aeaf26ccb87cbc65c4c89a0e7689b8fc8447996f7288ab12f2ebcc3b9ae418af35a6447d378da16076f91ee9b87a0e8f22687a0e25ea541e1acb2668d93352d134be6a44c3b32c6b919233b5f2554358e34152a8ede1ae4eca18f92b4dd1f4794665c6c4f996294f951c4c5186bca51f9092199c1c1ee663bd1f26de65551f35d3221c8da56793dd1e2671307b99bbc8dc1d1f5188f3dd970fac907107909ac2ae0e41d9687196f70d68f9594d60e7ca8e02bd))
(br 144
(k 9 14 0x3b52977abcab14789a96b312675ae40ea52a5d864a51f5c94b11a52a2297558ab5e875294bd16651c8fb5c6ba249ac057a23eb35cd2cf7071074442ea9ca561856602895e8499365d0ef889ac94c343aca54d88d2954e1c5112f4a54bc7d72f316623692a244961e79ae54a23f0f3ad015e85d1125ca96223cd134045ec1c3bde711a58a52e452acc47dd6bd172235671193a8c405114b83fbaca5a4e25679c452e8d1e643a95724d4ed21f111db3b1fe97ca453a949f13e7fa1eab59886a1e83d6491a0e3fc9f59c04979274fa1eeb5eb2c2ad8e1568d11d43d56a56290721e89bb52911376cb566e922279a3646c53c3ed207ba3a5713598f346ccb918b341c5791b89a0f2b17241d667518683bcc2ce0ed7a588fa7e91bcc32e36ff0af29cb39fa4647dd7111669191b3cccb75c3c80a3e4051fa5c1ce609f75af4499d6b91d6cb14627d9697ace4e3cc35e36ff13e51c57c75d21d476a7e37130ef2cccb958ef44c3f9df2b418b34f9e63ac44808cb799ae20d01186f335c629af1d248ab35d161d655a46b33ac1d2e99)
(br 150
(k 8 13 0xf310f44d0643dae991327c86bca4f911362a66362648f9df2921e63be5e625c4cb160e21e89a25964a4ed2269741cf974aac226ed3e64a227293e63629455be41468161ca60e4c91341c993e4ed74abc44e52216a50a344bb4f9928f929489ca4ab838529da8911e5591397ca59643c76c2ca09db1322685a1ecb06f87cbc75a4652d0b5190189c1d323b4226ed9d89135d0744e528d0ed87aac898524e6ed3de1e9974acc92a3621e0e1f287a271b22643c1c8e883d3cef4be52cb468cb23c25d973b21e875291d2568d9970b10648a3b0723a23c3da0e97acccba09f30f09310e4792f236591383c0532b9)
(k 9 14 0xf310b0709f3cd0b1b10f7b8f721e3ad0f7bd057a1d313292132b374c3dda2662cddb1341df32512246ce932c8d92f75cae262442399632d2e39bae0f290bd8f9da7b9073cc1725ec8de73d12b8dbb5f2166ed74c34172eb132b38f90f659e623f352272926b0f83c044c8f91d680906996192741c227338da4ef93ad560eb29080c4e822276928942f93a499578f92525927c3d9d2ab21e2267d938f74bcaf1cdd699598439ee7510679aca44cf73aa6479843c0443bcf028d5c83ad665c9d423eeb59a7c5c8eb5992755c3c758eb479662ccb98f8b911a4c956b393c0447d8623572f33cc448685cbcc52966cb12959ba61612959ba452966cb898b9146b30bd5c9f2f311359b2e0205c966a385a272521a1669f17259cbe26cb1f28f8711751f8688fae616f311f4966a8e89794c1dd62271d10193a5ecb41c8e899a3cc549df2f30aca9465af512234ed1d6bd3c88d1d6a523e478a359af5732524e166ed92ba61e35c9fa0e146812f5d71d3a44ad074798a23c95a0e89b163a17aed86be42f63e6b8cb35dfe28ce9838c74749795f2b89ca63751))))
(br 118
(br 101
(k 7 10 0x9297a56c048095b231671d15a4864613f2d4847ba45671309094f1f23c4e62e5ea7e1651c8ccac8893b86ce5eea52464654a7ba364bc52ac44654a49566f79c89f13e5ec8c9cace42ff23e23ead88945868216be15742d153f1321a5897a47c9c928792cc88ac68a4d52590c7e0221a92d1459c85feeb)
(k 9 15 0x35eaeb10ff8c859bfcc386bdc0a5a7ace1614b0b8f9de24ef90af5994b0b86844a475511235e4643df227648e2ed759cd445d674580a8c2ccd78791d4d5458988329d13869130eb41ac4528ef44ca34191e4b4ff6baf443dd68f887d1487a071d4b6264b4f72aaa9bfe32b34c9273ac77ce45165689c0c4b9672913b7fc6481828a7564962971aeb39cc355b2f25e29c53cbcb1aa8af358a78f8bd6b90b3fd031fef71163784fbdce610aaf35d5c87a0642d03909ee7b1fe244af81cbd6629cd70a2649629b4bc42a727b84dc8e067b226588b1819eeb30f27b94b49ea2eb56875c3d0342c819d62be5a9521e3e6072f10b3fc9b5e8eb59bdd1e10f30cb37589f30c4face26f709cb5e2e13e64bad2789be48fa46878893e64e43d270c9a2c7dd7011234895e23d4a23ec97589da94af132eb59c2d472509b23c91bbd5e1623ca431f7581ad33031464ae431d12f818a5a8a9f968af27e4313256898a592852a8e4245d2f13e97c4c1cd331fa2bad66226f93ac92a8a23cb241a1c4e6aa928ef2027595b1f44e8b290ef44cf6226ef51aad87110c3868f90a7578a726e5e909630d9b93f17a5391ef9958eb23290bfe3e2f4b12324864aff6b8af242a514a4652557be44be3290bfdde23290a0686a5ca53ac8687d26ca727c27d4627d0b0da2be6271b1034d9ae1f24bc4c4bca37cb5d6227f0b14e77c0c8991942893c4d0345e4af95787cc744953721eef7cabd8e45c4654a9c9134ae8a24ad7476170f09fa2bdc95a4a90892a655e4949292521f2fc2d152189c0c4962e879ee21f1381cb566e9))
(br 134
(br 156
(k 9 17 0x10321e818ff9ba6c156f3619731f0f36489ebcd7a40cf362b5c14ec32e62213579ae51a1727b1eea36485cbcd7a28cc515e404f73cc57a8d865cc4426af35ca342e5e6c91ee8d8c3136b979af6b6891ee748f7316560ff033fc5cbcdae3ce3e3fc9591189c04898c930cb9196bda298af7b48ff1ae30cd78dbcc888b19a8cb5e8c317a65ae4fef7ada5c89a52172b12f6b2196b11aea344e6a15f138888edac1ae8d1aeb174d65118184fcd48fa1e27c753e88d2f523130cb5897a88ae5ee1727527c89ab67b08d2f5ee8f1135587d58ab44861689b2dfeb32b630cb91570324287890a1f596bcae52256c3072d73fe3e47490b5cff85c1c4ad27a291d087a4e89a8e6a919487b23c89a8cf3808899feb31febd1e6c37b83da6cc308babcba237593257a550479864dd6e3679a271d62be4839e6444ff0c974946f91966b94e45d0635d8a314b932d0f4663af39e9070b11aca343eb65660e628e98ebce3e10732e42ff062d65ae316768ebcc3d8af749e647c0e1620628e7625de69b29cb311fa5a761163dceeb6cb1466589da3ca32569dbcc9daa695ab6cb5c8859967521665c5d6661a0c4ed1e14ec379b15eea5)
(br 144
(k 7 13 0x4b8ff35cb9a5c7d0b4a45789f5997247c81c4d922530323a6b8d75c9934b839ec4442ea2264a9d86589230e292d64c95e82e8e23ae22751268391175c95724ec5e9868911f88ae48f8acb5d3b2eb254af31076488d29566e917a648bd24683b24ca1415caf4b144483b264a2168fbcc93bdd4aa30bd3268a41c5ebae4a42c83c7c3ccc9aea4e4bbdd4acb)
(br 162
(k 9 13 0x48e2274c0c75a564d88cbad9614a74c751121ec953bcc889d24dd2b1d6a779be45e91141c5e94af38c91140c29586f364907113adc6c21c539e5d6f37cb145c8b9588a5d05113c8eb7f8eb1d62f54625d631914a2f4a52c52e28cb18783a8f31128c2f8d6b175ae4528c32e52ec9798f374c7c5892710258bad9623eeb7982ad6665c9c4943ada64eeb8888d1666591f79ac44fe0611a3ac7c3ac9dd7115c8899e665a5d9224ea30a323e4e89c442e4b175bcdf30111a3ce6a23e61bcd921625e97264b2c5897a648855cbcc1bd7a1d68f43d4b25a088bbac9594a4ad411033575bce320eab324a8f83aab64eeb22e79c643accb23d1a568cb23e93bacea1d6adc7de6b914a8fa2647c5191f27ad91f44cf61133a9e68ba9596c9888b132465966a57484f85c97b2b47c949b84fa8c7b89c4459ba44bd4e9b829d0a25d1eb995bcdf2f7)
(k 9 16 0x39a970705d629861e57a568c3519620ea3d35d72f314b478bd2c4a5518b909f58bfd9674c9c4d6022b30192a0e173231465ccd491cf432dd65c94b3b0b175891ac57252d75e6234b13e4a574c3c58821cbdacc8d1e126b90b15cc8ca57982e56329838911668d2c42ae16a574c0c6291329512206bd12e75926b1206a55c82e55942ac4a58c9d27cc6c3de6a44d0f4bd0720311186f3949d2315924bd1141cf326a888855897b1915635d665786ba152558ba47ba4a62b26b22acc315e59986811d23a5668d0ab28d861eeeb35d66f91866b8ad3a4a357b2465a0e3ce32136a3649597caf4aa0f958a14599468c9622bc44e0225deead648f77ccd4fa1595e827d6661bddf242d9325236838bd798bd2cd9641d1956cd44a55a469923cc8f5eb152232c4057aa32b511095bddf242d01649621eef91ee80c451a246648df415657b250877c883ca480c44439eef946897a3697196b31968dbac97a36f912975c1d62404d730c6bcbc4d56b80b2d1b14f5061e6bc1d7a855c9030b992996f7097bdd0727661962f342c6419689b25ee3ade7111e64444dd86f37bbe54b2d))))
(br 116
(k 7 11 0x10b40c40e77194454a40c81852a3e1ef957826df255967131922268ba8ac97cabc819e649cf740eb24993944c59c9e2ea59284c89b649075588d24567130358f70764abe5ac5021f3952b15e62269384915679879330abad9df0f2363d957139cb15f22cc55a52878af11655c3e722acaf9688ba94b32bc2354aab90b160f1d)
(br 124
(k 9 13 0x81a728f272f31ae1e73d358ef518359ae991aea389ccc9792b3bc8f232d779a362648507b47966b92b22548da8d1ec317252901157334a52ad78389c9c4509aef30f246cf34aa3c3fd6644d4a9911b77a2683a72a38e8f322683a37471d7290a35091f331464788f79bdc7994646e8e11f1b9489180a662cc27d47137bce4818f78b880b0e0e4044055e61c1d1e40d1741d66267076bcb64abd10f5284ca95e63cd079a8d74ad132271b2324be56f305295f2b3fa3687c1e3a4ad0141c3dc4c446273d11b3ce2e8390746e272527a8b92f77887cbe0e1fcab2227b1863ea66271d9c8eb06f5994f13166538f629e5e1664fbfca5898939ef1915e949ee80c0d1f251373bd0e2cdee2647b89c449b89923e56296af295de474c91333914e9f89c6c57a26296792543d933130afa5a271b8e8af44e0210b1387c1c21cf7529073bd5610e7ba94ac90f9e9eec311743d0aeb53bce8ac5)
(k 9 15 0x970f251c9d030c989cb4619721932d83a54838a365879264c9758a33cccb9390781d144c9923d8af30e46206c38383f90748d5e4fb25d62e4c317257986839d69925a93a0e49d4b28b6775b251e2e496b245c9b428d724d87b23d87230cb5c9fe61c1c0ee35d2d322bb5952d92eb8f8ab2c457a656725107949721d6cb1d6f31d66bc1c505661d6c948d9683ae50a3241ae89a0729488b0aeb291033dd0573074a8f341c7599683a8c5d4aac860e958e84d9732312224f5b5795b5cacc3fd667585c9ee89cb52109727e3eebb092344c24566ff0ffadae672cb08fae490b5e7e2e4d79185cc7dd6f3049197134b8b9a58af192d73acb94282e59697908658d62bd67133fc3d90a47b5c5883db5d0e51ae673079a90711ec33fc4c992eb0b341d5e41d862cd076b8b335d1f19635d321acd747d932175d641467bce68228e521af2341c65bac258bab32543de729091481a4f19aca448c9924a9471d0909971f4d87b07b6bc1d5e26ccb41c758de3acff1f518f720628c2ea7359879ef2341d1e1966b196b111ef728d66b992af444e6a4c83fd66484f714f5775a6435c35c8ceb1feb34c9eca59ee3dd661ee9915ec975a3e4a51415e21d3e7b96c4c11a4cace8a44e5af7888ad1aeab1ae5694f2312aa5853c7deeeb7994508da2bad2128a2162611b4575848af4c990cd4439293252a4e541444236ae22caba7ca41ed5ec924688a66272d1d644ca5a26eba283f8c9569331396929324a89169990c760ec5))))))
(br 144
(br 54
(br 118
(k 8 12 0xeb35d56a129435c529eb1b1aeaf2063fe4a43cd78da6d7a20285d2c579ff0321e4dd5f111ea40e6e29e8fa5dff2f59a648f8a71627186877aac6bc362247cef35d0d9290f44cef32441586d78da8c47d2b82a062cd1f296d77f88329681a9c718691f4dc52a9c9894b130a5256b2b4abad78d91312b82b5ca5a369592b44cd74cbd4434d247d3729d1335d32a588889a17312cc89a3e59c3c93cac4dd0d9382aed30b43696d792adc868c97fa464ad4a3fdd624a3fd33310914ca956e4dc64c6c40536ff5e87a8914ca4b315594f21b2f1d6529231f122ff59b2c4894a40d1b21a0d728c36bea561885cfc39a1aa55790f40c29607374a421695cfd42106509d53b52c356e1eb291ea57a0685a1e7311a52c3566e9)
(k 9 14 0x4f50b03ac760e2ade61464cae426ca35c88955d664abd064acc64abc46e7aa574b14445e63a4f353875296ab25cff276278e627f114bbce3e41ccb3245cc9443957113a49d874adcb99fbce16192cb173251971122264ba42e6764fe22f37b852b242c4a538c1d8b0d0732ad86126b7262cb7f91b156f341c7fb2c4c65683a3e4a5ae2acff92add2a1665394b57880bfcd755c1d8a112b723655bcccb0895592f0708d244799965ba25561569126dff255e82f4b17988faad462c5966909321aa7314ba2c4e23fe4b19528ff236559077fb0c6195e46c8fbfc8faadaeb70ff20253a3eab6188fb0c915b8ab3fd668d23e1ae65c6e163fdeea523e65a5232c4bc1d1f162d78d8d73dc6bc7c25e0f017faf533050af0978f94eab22294a84538af29ce623e7735ca74ba64749320ea79ba49ea654e264e97ba9586234558a74065220f017fa647ba956621a46d0749ca44c92a3a49953886cac6b22282c6c4464e2552eab44c7c22e2644e766592943656f75b88fa641ae0241c8da0e99948f712ea788a344c92e2dc9932d117ba9572113050e3291565094a44c4441e528888dc454ae9628f312eb73143ae4a65bdc5c99628c97839e612e358feb920eff4cc057af5))
(br 72
(br 118
(k 8 13 0xaf2ac35d5e5e91b62bac3bd1318aa78da5c29d8a63a9444d1fa58ff8188fa17392174b40d8e40c4b9d6ff97acc8f91f638a7868ef44c2563e77a266121a978d90b35d0132431d4a75c9e4a08f95c7ab1d1ab3166405258faf431d66a59ca8c9ba568f8ab6b91f2968db5cf62f493956951ae899067b2768297a495395597e62256834b81ef0d95a0c1cd56a7125308ab4364e9cb5d4a414ff1ff031017a91f5654b3910b9c91342e963fe072559adc3fd4a1323e8974acc4ac9564ca956e10b98aac7a8f57594b0d246529d6ff5e90d3fc89a167f9947fbd427d1f859fea559b2c55a462bcc312a3aadc1d56ec9315120faaf21681aacf643426475a292a2bd8b034b862a64ab2169345d4a43c6294b0342c7b8c587846932c581cb4157258189f85c5d66e9)
(k 9 16 0x10b20e798749968716e659d2ab0839fbce163a43aadccb2b2f37bc34559862e5e630e0e0896ba0e5d5b8b725e838a75b9017facc3bd1f3d8a714e778a724c998fbccb74b92f2dd660beab2cca714e9783ae51a14f1f31c35c8fc35121cd4eb710d41e1640deeb352c14225565ba3a0975b8f759a64fa10725e52b7252415ee2acff80acc939014c923196eb41c4994e32cd6971ee2dd4eb394ae51a1671f10d59bdd4af523a24e1a64894a354e25cc95990516638c354a10720e3adeb1b8ea9c3fdea25ec73fe0ab34c896b2446ca429626858c9264539672983c75d2c51e6296ab25e0e1c58a2072d20e79bae1629459adc4b94af332c565e665badee1ed1b2ac5c956f30b74bc1c8f8f313144addae598ab2e60f0b25626e3e49566f723625e0ec5828899f4f341c5ca1a25e0eeb1fe8d8b325e0ec520a2dccb3e886a8c87a1acb75bddea1ea23eb392a8c7a8b392adc20b598687f4366e1569f6b90d2acb956496bae3ef30f5918ff12e3fae5d6cb1462bc977f83dabca32c29c932975c89725a82a24414be7f0f54ba727f959273353fcbe6b55c1e02bd))
(k 9 17 0x4c4a5a5685c1e3a20253b0c405feb712e988ff83ac42c5017facc3d8cb3ce6232cb74452e2dc8092ecb5982de167f9de8f8feab0e25ba9c5ba5e0eb946c1488a0a202b34c90514f1d4a841e0263aac3fe02b3059c0596406b21d6ab24cf729e22b946bd47a88d8289513955a363a2ac23aab46962718684dce63fd6655c7446cb32ae3af511a2563fd1f6bc6d2e12eab838c711d97a0eff59c15321eaab2641f55ec90ab265ea1ccb32bc52d1a4caae0f1d74b143fceb8f8eb1d725858b325c79badee628b70ab799fe5cc7c8d90b2c5e62256ed7262cb0997f9723fd962e64ab30c58e9e6265ae2652f07828ac91375aacb307f5592f0712e4cb144e54665bddeabd1963d4ff7791b6b90d3fca3c6e261af1b156531867a8956ba8c7f8559fe8dc15aeb71de21a8d8b77fd2dae7b1325b8d73be363bcd73d622435d2979f9254e40e7251ff391f5624e57acb0c930cd792adc6297a414f51de6bbfd2e9910b5b90355ba66211b4cb1451932af0cb2668a1af1b62ac45184fbd4ff65af64605397af58d88da9c26cd762aacaf92a64255135ea8c1568a2724cbfc4067227d014cd14fa434ff5eb2dd6ed)))
(br 72
(br 150
(br 118
(k 8 14 0x85c6487bd42acc7ad8ab2f6171f3bc5ec044dd135791f465135991f0ef7cc6494c4d472f13e5787310e3adee82b1d6655877a3e4e48559b1d4628c4e64654dd70f1274c57a5593b1467bcc5670b15e558873dd6703085da54a989032068959c151f251f289a0a23cc35284adae2663f0544d56047be52b373bc6b8d64cc4d5e21682c7cef17b1351c6c8190142c80b5c87a16b35190b06147cac80a171f1014a4f987a16d74a91f1eab37b8ab46c994a60a4a43d9ae3bc6c35d1259aae26b711e42d013e5463e50b528f744d6e3bd0114b0b44d563dc9f4049291f519ef0b1021ad1f55c4d66cb25681a268290540c77a0635cef4de2ef9578469ec658cb89a5c224978286b819331adf2955590324b0f44c9920a818572ae2687a347aa0a2be064dd2989b1566e9)
(br 98
(k 8 12 0x3cc579594654a79a1c94c4c23425e2e79a94b8ab28caf55af70f77989486b23d7b0757889c1d6623440af4992530704d9668123d7af756c048990e44c89c1d66f513e47d2b23e7ad254a2821a6b24c692a592894abc94ace0e2241af1b31e92a579863a9447d1397a0eb34c847d2d2715347a3640ca525cb363a6421e8fd3cf74790322699638978dd244b96683ca55b0526a4c84bc1e3a204c323cc725e0a12983a0441d030512989a0683b255e47494a347a9078ea644a6267ba064a60ec908d2586b40c1566e9)
(k 9 14 0x1073d420707868ef2b68dc1e0aad0e91d2f3868b916e5cc1c20f41558b72ccf364a25ea0839df2956b0c17c55b5d5ab72369fa6214b2faad1b0bf2b83ae42ad6e16e955c8a4adc23e92b35288da7c9b24a83acc8d9e683aad7a8982c7c44d7a41cf332c79a8d13528b315e55a545ca0e6594132512a314a139a0aacc944c4dea2dc6b9ec7991e639134ca94949295b8af2ad730704cc1d6e4c43f8de578ad2fc1d729315641c3db5d2b23d4a11f07598955c8b92628f10d6bc6c4f956f31564a55f075ea260b0b10f49497a4b197c8b31d28d11332d2e59ca492a5230844c9b2ccc2a316675ab4aebd079a26ad358b72f51e08979add0628d254bc47984895984e63e979ac23d666165a961a2e42264ab30b35c886af41848947adde72b0c379c7e0a25e65b250514a3a426ae989a1d924c90b44e524960ab3065a1a8998c996489cc4e524ae0ab77abdc05d949f2b710e32d07408ab46ae4235723dd6e59a65ea13246ae4f91863e56ef31562ac955b9662645d0ba9523573078285ccd43185c8d307558a379c7448cb341d0243465a0e6b2cd1b292645c92e5989918659ca495a16b983c155a44c929e69b1f2cb24ab3226495ee11f35d57074a89b2bcab4ec55c9c93adc55bcc5c89755c1e0a8920e3cd074a89b32c3cd3647d96eb7b8d71aef30b96bc1e0a32c2b57255c1e267f0cb41e5214707478cb5c8ab24ea3928af12956bdc2bd1f7591f3be4ea3102a08a332cb99a8a7c1e5313428f93cc478874751355c1d2a167270f955bcc14fa4984a3a5d5707829ad7b01)))
(br 156
(br 118
(k 9 14 0x2bca723e47e167fab4cb03db155a5bc0c35d03929ea1aeb72b4c52be1a1970d7cc6c538c759875c3c2948559c2d1e04fc35d6bd2cd96870b34c9963d61e236f515a528b375c7c1ad5a5986b528af2b44cacdd7197f856bbe062bca7206ad0b3aa9ea29cf2b71f252a4ecb86cbc35cef9283ae4a3ae3ef587816675a3e4a8cd6c59d3c939ea8e8b375c7e1622e8fa5c8909b8f9ae56df24493b59c3c2ce1e2f63eeb8091f42c4487a90b5b5994a56df30f0ab2f6b63e5971b11f5998632c3cc7d7aeb86a8c0af7cc6e1a2bc436b2a52b629d8a65c6e161927b0af64a24338ab85acc29d8a42d66a511b868b395be61e4a4579662175920c46a9cb352c94598619675952c3606e90f995a3e7a83ad1e2cd8e7fc2c5998e619fe2ccff75c3c59875acd8f17928c349c4d6a6eb15a32d4a1f443932eb59bfe322cca52522cccb8bab425ca517aeb5688fbd4ff3ad66571175688745d4a831d63acac9d6bd14b1756b161af7)
(k 9 14 0xad1072cd1a3dc3ca355b0110fac87fa14ad0ab35b2e262cc57a3eeb518ad11f2b91ea31d67facdeebd063acdd223e62967292655a3fc8f44c4f8ff23d5e558eb518cb314918a327dd71f0ff919f28f1d67facdef015ec942ae265e894c1c8f8f31d616a50a57985294e57c6e0ec574c744a4839d70b3dd019a8eb3fc9ac2c2cceb8bbdd0104ba4e06838972cdef2946875c1c7594689c2c3ad960d665cd62649d4701050a6d1226d134b9f222735515662b4a375bdd7a3cc51a3675c1c8ba365060e8ea260eb17325d2324659d35120e89acc2c5999621cb70f31971742d445ba2506f75282b51a648205d6af5e9e415e53cd44694a5ed660e1d6a779a1c129809d68d20675af4a556c4c3ad4a1d6a714ea57983ae2e8d29480a26b889723eb2bd56bdd8b0d055c4d3244df26490b3e43de1689ca494c051a2e444ca352d045291b83b242e502a087564c2c296821667d1d592f70b32366a529073cd92c50f7498751e6659468d75ca61a28ce91d71f0a344cb34c874946b72acb34694a44ce93ac2c26ca549889acdd6a70a78d8b383859c3d0797899898a52342ce762bcb331b25d2c58e92f44c15e51bae96146eb89c2c2060e8d88143d0d9787b26626c511f5185b95e51a6e2cd7228c6b55d0627010479ff25599963fe1e1f494bae262528d14f47d2e1ed06022cc75a8cc586bdd7af5))
(k 9 16 0xa574c3446c49cbeb756898bcd1b41d730523e77a0e6591b7a89591b8f9de83c155b291ea264e914b1d1035b849ca5728d23681ab60a3d50514ae90f351a0a74c3e1aa7117167295e90f10f92af5ea12b56c7c15a5ecae3209325d72ad2f63ef382829c935854a5eb2c52bcc8cab44695a0ad8bb2c4adf28cbcce9528f315d7b510f319679be47cba54a3e57a4d0f332d925ca3217acb172f37c8658d649a95d27586bdc23f2741e0a4947d172495668d7a859a342e4f346c3459a071d24e83c155b011133dd66798ad2271d8388d23683af5ea2f4818f37bd647bc6421e819eea779b261a2b443e0f1d74b145a4ad28e1a10ac9226999891f04c95a8d81cac59c4e5217b1310f95a26b70b78992b86a142ce562ce26997c83d90e51a1422659ca42ce268bbe50a4ed4b4ace6f71139894a435137cc9c95992598f92634b3c8aca3d0e0d6b34c4f98982ce52ad7bc0e4a4350123e4a53110a92be62610a92be61af7658cb40d0d0994be627928c32e528694a98c4c958712b7298f90d89c141c49919677c94f232cef519250ee659463890b0d1426710a4c9f626f98d8648b793be47c8f9408b32b652f71376199216e57be64e49d2b4bc64cedef0d15a528c38dc148f8b32965624aaf25256e4a12e56b3428f993c3c8292b44e521f2af2dcab1865ba94b790f3bace4a20a2deb2a525697acd2386c0dd2ed)))
(br 66
(br 150
(br 118
(k 8 14 0x23ccb20a89c6c61880c7dd643d01080bacd698b2626a3236113349927ca5446cfa8988332ce6997a9863e4bd414a321689a36996badc8b8e9878eb10b4a9d2831f27a92a9b9b862c95112061ee1ee91927ac6dde2f485cdc7ac6dae46c7a91b44d6d2311b64bae26af11e216c735844487ba5368d1d29f628af2dc27dd6cb20230a8d7a3d51310b75cdc4d8f7758872bcd6811ea758e94485bc7caf359cc5788fbddd6c74cacc8591f6191f1199790188acc31d3e47e02cb7582cd3f371924fc6e2645d010995bc2c4f88982c6daeb10b38892b47d375b90b6589c92b4dd1388acc598b34fb2d024ec43d0b59a1c4961e4e498c9616bd0b4c951144c151e16e8996223e0b2b1de26e3e47c3c415135ea7c589ea82b5e36262a7c94f547c589ee2660b2b22e82a7c95a3e3d6b62ce4a77c3d8ea5)
(br 98
(k 7 11 0x89a6c3ce2283b0c4b8874f90341d86b10adc4463c4c64a27034dacc889625959212e49c460eaf13e5787ba26810d294a355a20eaf0d275a267bab49f5e8f320e79b5c6ba5c22291d5de69f58c346ba26192eb13713568f722283c4d6620ebd5784fc444bc1c5160eaf35c4a48d83bad630111a41d924a53220e89ca55ef5)
(br 122
(k 8 12 0x1e682a24f70c9858c980abc1e680ca47ba169490780b2441e02f94a9051e61af0d82c2c226b210665a273b9cbdd4a27a44c2cf706b32c8383a27291061f5966b92935c0532b709cc7d3211e6127264a9485a0a44e5280a65ee4ed0526512b3026aa383b2443d07a0a6425ec98991b3ae0f294163e14649c141130f82a942cd0699016a8e521ac49d04b3ca532c98590d0c30f2162ce1e42d0d1130f52d04658cb89859a6616c91932921f057b939127074d483be48d10e51887a8d9610ea383b248f9661fcef1670f658938382ea8ceb1fc2ccbb419ca648f9663e4b36585b9fc47a3e9383c1602b9)
(br 130
(k 9 13 0x13e599594c536bd0599868faca9446c51967078783dc1daeb921a236b983894ab48da0e197314a55a41daeb98fa4c2bcc715e934c8af94835d3e41d5ebd0b741caf8690732d1ea5449311ae28d5b0720e6ba9465a0e6ba4c83931878abc1dae895cc2c16e6596663a642ce1a89095ace1af95290d1e71f6184c5968fab444852b2cc30f1f2294b32244caaf313e5972b5cbdc41cad2dcb3898b76b82668b075795b3e4b31127c967254448fa66859665191329695d8c8742cfe32d4b4ad0b49c1d730120e59a1e31d321670f27dd23a474b1cfa44c0972ba2c1d5e0e9569e71f05bc35e645a37070e93e61a31e668fcad86434869255992521e3cd0f3de770d6590d83be54a3a479a02f91694489774c6dae43531263110809ad2e20d4b13089296371f15b5a54a20cad43e624050f7cb2c3f9268689724e3e09724cbf1f8d825a8cb1a9e9321d964c617070c7958a38086f2949da16a387acc35a36858932d895c445291f4bc6c8fa3685c1cfe46d0156d1f42e1e52c25ced1b51b5d72b1)
(k 9 13 0x15e75b2428c6b64962b92328d91b958b96584be1eb9598c31473e966b9838f341c83ae5ae1672525658c65ee35d530b16b91f7590789cdc7586b2ce27291133acd6589133dd6e2268fa5c588d6b30b387a3eeb518953dc6babc8fa6c8fa8cb39291f2248fa266b10f3782ce1e8f9bd46b111f75a267f6586b8fe75a542b4ff130d74b966b12261bc9a9fdd6a383ae602bd2528089b2bc15b79a6deec31ee45d26b94090b0c33acb988bdd010f7618f75cca51a0a383b0c79b5c25c9f8cbac0ff17759653ac8bc1d463dd074bae5622768335c4f917419176b89f43d96f91ae27d96f328225e2e2c5e71f16643a2e051a26b2b70cb13e83acac5e70b032e2e2c6773941841adc9cacd3e1125cc944ed0739276cb8789ccec44cd6419365995946597175685ba3c9b186830b18c9f2cb79bdd4a0af1fd4a4f85ca52eb51c2c438cb89837c4c8fbac89abc43d7247dd63ae267f51c04a28d704b83ae4fe3cd071e71f75875bcc65a36f94f894a72eb21e80ae46190f40572f951ac4599362b5861969b0b34ee02a32b57223c9b12b4e55a799ac3cccb7c98461a254a0fa5cdd4529019aab456c943b95b4dbcc26c978f84d9fe1ecb75bdd7b0d)))))
(br 118
(k 9 16 0xad886c3d66405de42c8d8d6ef9392306b81acc779178091b9291b86be68aaf21a14f3f48e064450f15b4de370d7cb0c48e165a4a386a362dcbd27a8146d0d87b5c8da96439ee2f46ba656e3bd5e1ae6591e4dc8c86a3e9711f4b9ac869238fbdd5a3bc9192f1f236d71f2cb5884665e42d630f08795545289193ebdd66ff086a2ead21a276c78bb15ee192ad2ccef8190d40d860fe99c2dae21b45126b384d944b1265ef257fcc443d661d48da1ea70e987acd8a46caf1ee51a1e4b91b7cadc7f9533fe1eb34cbd47a863cad1f23663bd62223447a3647cb363c2c51566478afba6362cd8f0315347a3610e8f2cd8f0f06b966515890b7bbfe4a1ee20c7d87cad1f15b2d95f1b13b21eb221d27252068d881c951ba0887ba4f728d0651074946762cd0e2ce2e8d8693d3a443962ff16665a6e86931638c77fbde32a511b2167ba36996288bcdc995790f42cc51ea7f898a328fa05461fe88c7c1f6a71918f257b892c5d0f3fc9bc2d0e99598c32568f91f868a322e85a1c859fe6b9289bcf49e8d6ff117a990654d32f78cacd4a0758fbfc505265282967b19409247fb24809966399247d86196754f9e480a8c87a2e2ccc78886296426d8a4f9e61a2a6a545e32f75691f11b98be45195e4f8b3878a5858f77fc9451c047b8f28d89b10ea50f29f65893b2c3cc7d470d5e8958998fc4446cc74de162cc4cb2dff191966b853c3e5632e4626e7f8b3a9a66320554b94e5332ca38fc044ad0e8b85393e79568d70faafc7d4629e3627cbaa8a529248ba36f965c3562eb)
(br 122
(k 9 15 0x18af91ee62b24448b78098a992167ba94888889d6167b98a2e6022dc6198a5c8c52e5d6a710744dd6b394a3446cb9878993ce1644c62c3c7984cadcb32bca3b8c2d922a67fc3df21465b90b57966c90a72dcb32d8a72bc1ad32b73f842d132cd6eb9284c951889b25d65d14e598a73f8b351885acc53ae5d68d948a343ceb1923fd42126c95c9147521653859c2cf75090b166f764a94758a121eaf628a511b4c9e6a7619293fd6643c49bac499e44d9465989b23cb375b25725d1861326b3dd0f28d6e073206a67fc3ca9a52eb59843a94b31fd0f1663cc7553bad728d88cf413d4a54e8d0e9639d6755988da1e4452975a9d860eb113e4859ef295b825ceb7b875bcd4e3cd268113641c9ebad26750f74d90f252eb53a357221ef944428eb6758eb83c7c9d9e70b2824aee29d89d9d71f4bebef7528a7252598eb53974285d6499d43adf243ceb59a358b0d)
(k 9 14 0xb994a34b1324a51fe8d88f2ce52a391b1aeff23e6644c8f2cdee3acd73fc0d6b34c887a1c599d6f74d8b30d63fbad46b90d7a989b146af13651bae5244c4f91959bdcb17f875a5c9b2b63acfe8ca8d733580af451592588b11668d9287596259a34408eb46962ad2f602133131d66b8d7226eb5389b3ad668d13e44d36bd1d63ad0235e2228b2b3ae1e206273d7cb1430cb9949293dc5cc066a3dc5cc043dceb9ea031110761863a5d075cca51a30ceb1013de6a3ae234504d913539271175ae4ea3fc1ef170973b5ca5c6bacc619730728a27ca79a89f2589f3e935248710fea324c7fa5d72eb58844506f31061970f1e665bad42f910f12b88a0de63cc8bc3df2a71d643c5c962eb7984d47545cf358bae0f1f0eba090e40ceb9d817341a5ab2eb8b9e70b21644c3ae829acaee22dca0ae6762dcc32e5e6232a0ae44ad3eb30a337b2e2e1729b22ea705b1ec6bad9d71f29647dd6b326aa09f2cbafbdd4a43c4f94aeb0fe3fd291731f758ff1d71f4f9354a4f315e3ebe546b10ff4f94a27dd615e3fbad470b0d6578b63f865ac61e49cff47c8990e9b16243a7dd644c599f32711f3591f3fbad470112e3fd66448619370f515f21c48112489759721fe28d72b31722891a9b1f252b2c5989727e3e25c8f9fd96ebafbdd7a15e56a044453657986751ae6194e59a3430cd74b9662bcd73dc6bbcd1283ac44052e3dd3e40cf74daf44f94e11abd4d9ae2c5860752f6b71b57be44083aa9c937c847936f729cb34a48d966f9468acab4504ba235029b5e93524d1b26a47c89acc1c2b33d2354ef358bad8b0d))))
(k 0 0 0x0))))))))
(br 99
(br 118
(br 138
(br 101
(k 8 12 0x36a4d36b71123fd1d3088f9dee92330b3fd22ab041536ab2ccea1feb71477facd0a1ef5324e930fb74946ab1fe8ca16b348a640f74bdd67fa65663ec28ce97dc7449d3e3ee9e1f6e95f9def5166ff55a744ad1f7b8954166641449d198fccc7f91b77a4c8c91d77a8d562a285a3c9b0852753210a4c966332b09d4cc744650a4653a9f5f9053dc7ba0a7fc2c3ae5621d3b2ad231959a94759fe217392771926a8cbac545d2f59592313b3b1324a93aeb12a428e94ebd50622e82c9c5b843a2ee993a16f509991bfc3e66a2664e274a9a1632eb4fac427dd6414f728d362728ca2d4a24641966ff11958baca09f20ae99a1d058ca950a123439294e4faff1514c8f78cbad3a49c950997f89921df32f28c5b8ca8cbdd22ad)
(br 116
(k 9 15 0xf526c8ebbc1eb1f4d91d77aac25a9d2dc3aa5aa97aa46b329e5f91b77855cdc25ec92764a9b1361ec7d55a36ef09ba7a6f3b57c0c2dd4633ca9116b72aa96aac3252a53ddea316e67ace3a10646dde992b447d6e40d1b55a544e877dbd1b918953bd471d4d9371375693a64ccc4d9665192a2dc3d8ba9d418954dc83568851069d22e916482fa44ad0fa4095a839ccec418a4b2448d554727155939660b73bd474f16e265de54d56671d5782c44ab25472715e236ab4e92a9b12ab7051d06b19687ba668328aa5eafb15e40c57bed663bc55cac36a0c23d92419de855892b3ec7db24779f6af23a136fb206ef48aac818833247528e9ba45f6b74a82367dabcfa22cea8f1de599929b26e9524e40cfb318fe4fcaf22dde20c7bcc4a8d3d368519e3bd0e1de4311e7d8fb3dd06cf9b966915680bf4f81a56b329e3d6561ea5f8fa6c516564b54581bbc4d906568a4c14fa244f525b1d4a91d4147aa3a513abed52c3)
(br 141
(k 8 12 0x1eeeb14a759453d51d1eec957a4c1935f58a0ac31ea4a8af2a430ca28cab5ee82a6c0f754a4dd6254b1415860958ec0c7a8f54aa0ac34dcac2c5263d4a5245563e493a9488a76f55187ca8c18df2b14158624c7ba0a15a64bfcf54ab0c989eaa34dc7c2b4a9759034d8892b49ba6d8649c99bfc56b0e0a18d2315aab10547b0d621628b2ad232630308f2dd222dca0aa4ea0feb723d9216e549ec7f23d5ac34a85496e7d11654ab42a35b555227a9c493a32988f58fa5546fb0b74d81449981a6c932ad2a48c9315aab5887aabc939ea9124ead47546ef)
(br 136
(k 8 13 0x95bac418bf3dd6647d46fb24a4add68ec0c81a564e44de8e95a65f6829033acf52aa2cdeb2b08f2cbed3b6d11f4ad8647c4eafdd727206162f530c8ec0e562547b8a38ea9428d2a7bbd44a912c3266af7dadc1ef374d8af7d89d5997e4ac7abecb309d44afd0e1f69bce45f8b34e96e3ed4689559314ac5563afb4cc2c529625260a9185913aa7b0c95c744c94b3181851aacaaa64296954d8992ad4b3113f49946f5858ad10328d4b3112a19d4a5153a56b0c5f84ed1d471d7dbbc759378582be8a8ec0c7ac2dde2cd273acaaa5b1d0b1aabd6561dec31eeeb8f84499cad1ee831064cd5f450872fe8a48d334aedaeb0c320ca2f52aa12aaf2768296c75f6a9)
(k 9 16 0x13a9b0d68fa1667acc5998622ce29bbec7f8cf3ed86ef166216b33edfe1f68b10b45a15d61de8b1de852327d8ab3edde9d61ac41ee6e8f8eb7d9194da0626e9b619190ff3ae163899454b25664ac95bac619d6fb41bdc3be06858419de912944894a8b266af7d9031feb314a57bec22dde81a562bdf6c35891f126819672b0b37aa7661bedeeb7021deb0b598c38f9191123eadc19cfaa9099a76b72a54a4d84ee165ba94ad57934192a97a9c4579ea837d8a78994dc74859f6af1318191f7db0cf577a8c265fe4c44dbdc64906f59586b3bc3bd9f231297a8a982854c155b2b6189bacc8310659adc3de6e9b1525b8b761864ab4b74dcac2725bb0e5698bbe061522a5ef2b47c7ba3e3de32b30f7599390838cbde5626cb3166f93de3ead75cbc1325f93127264bd51e9313149a469b192272f577a8e164ac95adc8f192bf1feef15a4c8bf6482dca32fc6b64abc579eead9d83dd5b4f2fdfe2dc5bb24ad98a6e0647c2b4979ef3781a6c7f9f21ed06162f935a4623c2cab606ef07aac51e86cad861ee869569b07c9932f3dd5e8f09f528af136a54cafc85a0626e9640c54ccf4dbe65e2931911e8fa6c8ca0cc37bab5d617e43d46a521e2feaa4c65a991467bab41ad2148881a8c81a650a0c32f28d5ac92764bdd625eeb7fc644ec61a4cf781adc2ac5897e8f28d4a5249dc655a2b47564890abc7b97eeb276ff17e519ef314cc2d6725)))))
(br 144
(br 101
(k 8 13 0x16ef50514144acff4288548a656e1f5051fe48a55564e47d027cbe837fa15633109958c8c3fd014292a2028b1ea834e89921c42ce4978857fc0526203353d43089993a7493863a1a32854fbac202eb49883404eb4c9223d442cfa2ac9948bfc7fbad3ab313b21c7fa16992b226d33059588cc153e21d170d299c1496a66020ab44c04eb10e28d7f2311a8ca16405feb34e88b90e4c9172728746acc389013fd0b4491f24aef3fe324caad22a5)
(br 116
(k 8 12 0x11f3bc989fe77aac4744ad56ff4a84d9070d1de3bd2395bfd52c3061aa64612b276ef4dadc4a9474c8ef48aae63031fe2ad863fcc30c354bd51211d4a922b711d2452aab9884fa5499274912663d4c39faa48fa66b74b87baa6462549d12a4ebd4c32444653a0a71d4a89162abc2544aa6e3a61aa59efb1867f89b24d8a40caf12b7b926ff4c87da06495fe75092a6e0645df6c911a3ed031f6ff4cb152219e4ad2685145818fb28b2b7f8fb8e9d44adfec5256f5548af11a919f695a4aff0a90be8d95bd53ab3)
(br 91
(k 8 11 0x206ef0c53d672fb1de5183163a7fbbe1646c86a0a4350523eef54cad873f10b628c32066292a9b928fb26d3218b3927264c942ac3aa6cbe994884abec4aebe4ca6c81d5c15e062660a28e9b85bbd0b310ab20ac38f90521681d5c518ff81a653628c3991d51c2c55937030ea4ae0ac377943137031413aa0ac320222522a37da944adea47d861332b24b537f87fc0c7fc2eae1d4852567db0c4285f4693b2ad12a508395bd5521867f9c47a98a83207370ba82c043de56276ff859314ecff81c9522b3)
(br 81
(k 7 12 0xc324624b0d10154d0d4b0f186cf19eaf0b1294a97a9364c498a96163250124b1b61c7c528a585a46bf0714044ed37258190149616b32464e4296926b49467d0c9ccc60640d0f8d829686991233185bbc2551f3bd228e9923d452c76222c49fa349d1221df2357994618ef57a1454bd45493e2449f3892380a9672fb)
(k 9 14 0x29abc13e64abdf68b05794aff77a4c127055299e3244f9925f26e75758931f6cf1f6c957a6c07f9b92aaf7d87da1acf21e3a99e82a9536c323a0794d8fb40ddeaf2060c3679d6f5a1a1620ddeab0f5a1a16b34e8ef3ec216752961a19f037784ab3df71d20a528834ab0c5fa568f8957dbac50c9fbbd865987f3dd1f7d84a8f741d0dd6f554881accfb49c4e52b4d862b3ca912eb14184698a54cad66f50a799efb434419def59c91f3be1e19ea519ea1acc4d96641aa656c309cbec4f92a41bd6862563e9284d91ab32c48691b4beda5655d5b5eaa995bad0b110a55f89fa86a577847646a94d8bf14a858f68dbbc869014ad8a5784acb6434a2a952a6e0615f1d095579232462471d67aa5371b7d87dabc819f6a509b2466214a9d19e4da4607250af3fdf6244a57788199e7919ea94dc6d562722b27980aac2232b50d528310b40e862869f405398f92243440448c950b435791f4ac47dfe809ef2f23e86c6d529b13f4cd1f4aebea189b9529b0c59c9621dc9b5498c4892e2bd0a193455494e36fb11f316023ed1f2072b8892714386a7429a1495c0e4abf75901101528f74d90127480a14a97fcac404f6234cf9586711a91215370316354e328186f18d531227780bac1d49d8e8fb47c54cadd71118a4d8ff9588fcc4a9bfe1647cf7276a3865a1c2dd642caf2023dd0395bad3a13b7fc2c7fa765593685c0ca8a5651deeeb48c956699)))))
(br 84
(k 9 14 0x4e44b5eae92231f33e56b31232cccf5692b9789b3bc9f9666796f2b9c8ef47c9999e9ca5b2b88b0c598f5475462022963e778b347cef7aa8e724ad2309552aac8fa8cb388c2c1d2466a24650d9cbfc11b0d74bd65620d2326d86232ff27288bd616435190c52961a7ace4e92726189fce5eb117dbdc436522b63a23aa596894a3b2b13695a5a33c26d33238ec0433e030d978fb4ac45e8a14aa393c051d095a8a853156628d4a2ccfb1872b67c367219eb91f62c656a521b1d28626c629ee9e2874123a7b778808cf5cd3d1d7d9052952316647b3e572d0bf5299e15f2f4b5661372f49d238689b2ac5299e919edde1fd3348c3c90ecf7dd16223ec2be22958c396acca283a9874586c8dd303045d627ba0aa54791d4a50b778ff05f122529c60a4a844abc17d12f53fdd2fb12a5891d3fdd2ef558f513b529ea5cc7c8fbec7abbd4619ead20a750a31475b9f9ee1dc978f8952233725282cfcfe26ef715b0523a951354de0a25e8a8eba59efb6187a9feab0e97fb0c648a30eae961a5c8888cce52d7b8a2cac9f8282b9ee77a3f0f51a9430dee1d31d11d4a9ee475d2c37d82ecd53723e95a6e4fa1b4582b3c77a5e7b8fb3bdd3234dc6c23eff8e84a9075d8c83cc8c91c65454e6020ee4d92b1d43426c831ed2a7bc648c92b47d5986826e1b4b3c93518b0d7bce44e5fe2ce323244c99f1947e032f5691f3d42c6167bc6450426e934786326e934dce5ef0d0c38c96214c6321a7b30deefb8d8bf23e951622157e50d2b010f625636214a513a9599bec0953dccdf68fbdc4ac8fa4bd4428772ccaf2c4f7528af05f20d1af71674287da14ea797ace450dea49e022825897e1ecf3018f8525018fa1c99a3ebf7dd1622eb)
(br 78
(br 156
(k 9 13 0x13649d3b2b68f14a9b1eaef51c2c8f8ff748b108d7aba656276a385acc7791f3be460f71f4cccf95b0c588ad4bce94d891ae4a51fe52ac5963fcf52c47795e1257cd0dfe07d26e86f97aba5562e47723c74a6ccb07cbfd62ef4993747cfb0f5435372f05156d31be51eb161861be4f50f92961e67a6c7a8a53d452c95f31f1867a972fb11f3d4fb13f0d52b2c4d9723e55e1f2ab7abbd471b1361d28d26d0b59859c952b3ec559865cbbd9e2172b3ec4d92551bbe461664dc043a68a28d4afb1434796628c57ba537257cc0c26cb30be41bed5e20c9b32c8ca061d49995824533258591942d96b37f83ee22196b386d142cccb28c8d868ff8ca946793646d0b0a29b519034ad0b5987f946a51feb365c957220c8cacc8183fe4b4347c2f99f0d8da6c86a3288911a2bed8628c0ea9352b2c7dabc296367db0c4d865cad1143d1a85acdeaf7)
(br 150
(k 8 12 0x42c7a9871b1563a566445870f2228590b14380a4b1120249622cb758fb1de8fc2cf98dd2c8791b42cfb5787cc6c519670f7a895c4492a868da570f619191f695c450b24a6592b1674388c05d685196889113a61e186fb8da5c11eeb30e4a30c7ca56eb88861be48fc2c55986fb8d90b1df1b0ab7c94a4c93efb518fb12f246bf2c602eb658cb3edd3271327787cbecef8d8f93ac7594a1ed233ac93b3d732b08952a4650dd653d437cc04518f6294958f6b9918b967bbe222fc9b1df2325677b3c4da86f909ba18a1a56b94797eeb10f2451a1ef2b2453685ace4a1257cabdd303)
(k 9 13 0x10d25c86c9c465fe80cbc20cbf2b485a1a8f93c948082fcb18cbfc29633010875696220d7f0d93b2c49e328e895ace5e13647c2c47b0c42d6251ace4a1fe7aacdd30f09bbe50b0b9499863e4cf51c351e3d5251ff191eae91d30d4d827d4b0b0b17594aff658e90f57489abad626330c8e8913e64ea37dc6c46c8dbece9aa8759372f13219e954bd5b2b19e8dbee3a4a51b3a61a264bf18642d37230e92e68242cca30c74bfd1d46acc18625e8d5ca3e561468d59b3c2ad065f8bf5983cd64579665ccbc4cafd1e52d2f56bae4b03095ac44da46e95992f1de9390b254458612b30e4b0f1f665c34619964a4a1c8df7117b88ec040f2ad47e032f1667f85691f2747e0252c4797f271f28586c9486893c342c5724c9253cc7e02cb23e23f2f1f7234d87f1ec494c6791f2404f2850f540455c94f248df261a191f28650d06bf10132b2e4f1175891c4455be48fa6e778b965cbc7ca221268f2acc386996b113626ccb3192b32d2615a9b61bdc49df21f3254d9968f8b9172f97d8f977a8c518cf4d9621feef1f24ba6d563ecef57ba6364a43be3a3e43249956bae0286cbc1eefb3be5215ab986c6c3be4648e1ae91230eb278689b286f9286eb808eb2529ba6c7c99e75d0df60f2cf1f674c8ddf111323bc749ee9b919431d2a1a6df223cef67886a1c4d91e7921abf758ff3ac2657e58891519ee8d146749ee9b59c960745)))
(br 72
(br 156
(k 9 15 0x12531449536af07522e3aa7d72cb10d3a903928fb40d8ab71564b9d640c3d8c6eb62ab440ceb598c315eeb478c3167031270ff2b47e1a3ee2e47cb3858b3286628ce3cc7e96eb5691f2b59687067cad6616e3e55a52b2e360cb14a998cbfc1e63f01758b321b3721b2b16e56bbe072f08ba3ccb0cb559331f3be1623c1dd25ad8619ea717cc7c2349b7cb2e1a127aaa8a6518657a14f522ea57d8c323e77c6c2951e10ef523a7ad6d660f5296bb5b8f8f577c2e1e1f25299f4325a57acc91a8a2bd0a52bec91a6267bbe06a30c533df6778c3569371feef558ab0cf95ace1e48cf943459c9459b1606e90495324c50d659d536519251470d4fc31462cec3c9d53632c85a6c929b533313e56e1d68f1d681a6c919196785330dd6fb578851254c9945196ec914621b4510b9883dd0dfe3fd0b75c95328d086bad32c5599191461ed6641a345ba3232c9b20c3d8eb41acd1b250cb3e44cbac43932b39284cace8a650cf28c0fcd6b319e8346a14263033d99e0bf31599191330d75b155a1dc75a3c45e1a30e32fb02664aeb388ad6296e464f928d1733d1ab30ff858ff8c885a2eb3468869ccb35bb2d4af7)
(k 9 14 0x59b3e572f08733d864ad6651c944954319f2b59ba4928e916e929d34b959863a5f60f95c89956899235662354b0d65bdc568af519ee2ccef0cf544f759cac3250a4c4f92cd324c52356a6e5e2ac9b1372f166a311e779361469b59abcf79292509b91c35d30324a2b662196997c881cdcef1f2cb978f909b618f9295974b0f94dc0dee4dc15ab961c7c5c856b3e52fb828cf14a67a3c82a1b1f09fca486be4e21ad72fb099869f2cb3bd4626efb192ef1034daac2f8ab9b9dead74c6c8591d52e0643d0342dee404c323e80bac4d96648ddf039788baccf76587dca4f924f1914b85a0a414c581d84194f5415722ac7d9dea349d034a9747c92e2aca342cf914b05938ef819c47b9f681851d54ca828cb5289b62a641369330c7d9dea35b93726efb3bd5e858d90f4145c90b5b92b59bdc42ccb30d6e3ad5e2327cbdc7bbad668520a80a174b156759963ae8623f0b5190561c9c1d74347a5628cac932ab77864cc4eb3e5362dc7ca34c511f0b59c0e4a2cc12eab8dbed0515619f2b59c3c4955e3bd56234c559c0dd32d))
(br 66
(k 9 15 0xf521e24ca38da0621e9b192859f6a37a881b2586b71867590b7a874bd4eb6289791f42d7e4adeeeb4cacc8793e1864fa25231f6cf13e80bad2a4dc80d0ce9202bf3bc44602fb21e80acd32af2167d90b236fb1127cb2c42e1eb37a92b3248f9662ce570f618479f71b23280b2c7d895958a2d0e031175ac441616495d67d90565892a2359222990eb7bc66561f2f514659987190c32ceb230e33253be1e1eab324f03093a86877c8bf4be32eb80a947a87ba6d8a4bcf707fbde629b4c9313d43ddea75b140ea5f7b84c64af77f862a332f2328598af775a65661d69327c6790b3ad1b3abd43e87d7d8859d64999e790aea31f65166e92bdd3628cf74650b59a655e25e41c0c1e58a144cf41bdc4f8b34383cc0c979d31b20659bdd36ff0837d87bc8c8db3d363e4cf519033dd66af13643d033dcbe3d9033dd660e277a8c81a1e1d2578da6df22369b21a8d67b0c4f89f2bd1f33d3646426cf301979010629e5374b2021647986a175943862acc8308367a6c41a7deeeb568658f759a6432cb34c9f4658f759a1c216a3778a322e837dabc8c9458692b11f1b929030a1be51f1b3ecc640c77c3d0ec31f6434f94787ddb443c048ba0e2223e5f27c4593e259863150e124c68f568b311a8c98a834c84cc0446879236ea1e48d9ac351965bad6223e80a32eb257030858a28c94dd68195e14433a5a9b035d7cb28d59a1c81880a3dd6618c37d8eb27685c3d664642991749c6d96b108c94392ab6362168f1123da6c85ace1ea309bbd43a8c32c83ae3e8dd7ca30d0c32ccee51c96823d53b1867f1ea61a6c659329dadc4ad17928877ac2e5a24a3febeb330c2cd0ef94691b32cfb3ac7f87132d2575a1c495d717126998cbdd4b39)
(k 8 12 0xb732c7a8cb759c5391961954646ccb82ae43bd5e75880abc97bacaa82a648793181a223a66a21e64b0ceb12b4d93e0e69b85895a6e06b992888a1e32d3eb98289b13ecb2acb1192a37aa3457986445d6146b9246af15667b0c55bae4e1567b15e55a2485a2274c8ccf11155bace632d11196889d2ab2367d986b74b841a645596e7d8cf77c442add64459f010bf5196ec981a54265d62067da02eb1f681ba5561f681ba55e40cfb21681a6d6ec5)))))))
(br 138
(br 86
(br 130
(k 9 14 0x5bca51940467aa43bd62678c54ac5b1226b16e53d8a8b598cf18a3f92d5459e5d4dc4c3152b598f74dc0c2126b8fa061de8b19e3fa6e264fc3fabc8b95b0c4b6062cc49cda30952c39586d184588fe9915e61aa4152f733ca99867f9b8a9d163e2a667097dc44678439573319e21e668328c67acdf60feaf1de7d88758c260619cb722c0ba7f48aac67a8c1533543a6c2dd22588315029126d9eb38991910b350ce8493345bbca78ef45adc958ba3ed2b888750f9489766acf0fb4ad6e3ed2b256555517dcdc8e3ed2b1519ac4cb0a6a22e92a89273eeab372e9fd86e90cf2c5464658633d3623a9b136c39589b08f938cf4da8c3f91ec38f8c307f61a5451a4e49caf27e9b849337f9c4518f710a2544a976aa7f61cddf61464582fb3c7f4d9740d6712a5460fe67cdd369f89c6c2147f4f9664d47f42c4faa496a3645adc4c966ff16e42d3e58c24fa4443dd32ff1fe85438a9a2675256284ab266267f4d8599d421677a8d0e2dcef45ac454cd644df28512e4588b8988b519854acb)
(br 116
(k 9 15 0x19e55c6c4593655c4c28c9b8d96647cef1172311d9bc6d8622ca310e9b15134965187353ea14518a3578ab204c94d840a6cfa9d0ab3f8c32ac9b67a4626f91662a415e67cad06132af458c52a50eb327633cb794840b3e6a9b8993747c88c6c4e5f2116b719e9b9488b26c549d43f937290814db3e6b1361bdc618af1dec31563bd19a396f13948629365bc4df21523f9dec31df0988859abcc3075898fe9b64c0c3e98614713093975224d987472261d5872307f6192216d3757ade5218b3b1861fd23271224ed37a886295351dde5b9f4919cc4df22669babc2e89b3ac241fd6e1fddec388927145948cf9da4e5b8833fabc5191e2ddee264953fb0c4c50633e269b648a32a6831f3131133faac20d5e106818484d8b348a0626cf08b28cfa84ac43e4fe29ef91f250a059e1424b51b47a14a358854a84eac319e5787f619134d89b30b266a244af26f130409334b9682bd092ecdeaac312d1669948b1426caf4194753d4b6188359b3c969422aa9948899578ab4da7420c4cb0cfe4eb263afb)
(br 124
(k 9 14 0x40cc318aeb49c1fd4a3eceb30cda4ec444d9de9d8fb7f87f3144d9b49175ce43fb2c928cf05d8199e9b19e83246359371f7588740c80a6e8fbad66132439fd972f24e3ec4bcfa2ad23271df091f68f9df1d4e826e373710930c9b8dc7c4251d8dbbd9ea31f622d96106fb2ac41b2cb33e8779f653d1e551de8d9f5861394d50a4bd3a7d25e8f9015991b7d996557583251ec32cc2ce4f171667d9962cccb75a1c7d8fb5196665ced4a56d25186758c33ad1e59cdccb146619233ad6665c7c5ba224de3621d96fb23621d96555f6ef84ac48f84bc9dc969e9b818ff1367fc0d662cc81a369b6193b6589b1239ba0cc326e47d194965eb375bdc458a53282de524be6b7f50992232629de8b28297a6c5899e1f5561967d4c94a710ab3f9062bc6297cb79fd160becf0a5509fd37371061ac7545b243394614a4d99ca39c9196584d996a53265e87368c92a2b11666591b4bd36750ae359513a91b9a9a49c85bce6ca27c8733c8dac66a7d2022cd4264951466764ec3fce48cb2c5786ba8cbd0ea5428c51de4d96d3e8ef3147f26e3a670ab77a8c758ce28f273bc9b1065d518ef26e132507f619d615645a6ab128c3fd566b3e8c90fa812ad371b067a0dd61de87518af1627d59875204c94dcbd3a1ee872ac46d8655a74619414c8c332d0e559fc51cce9c8eb26e5e1429b8db3d2313)
(br 132
(k 9 15 0xef3ec7dbdc53d66969431304db3e271b226778eb67cbc518adacc91beccb7b88cd1c4d89b3f89b28d9f6753c9bc6e261d687267171d6cf97a941d6618ca020fdf642dde3bc8c94261898c344c59a26eb97875becef8d851a1c9da2c156318e4fa43a7596b11ee4d96640d1b42dde26ef77d897cb4a1898cb5552d2362ea85621f63eccb30ddeb1196778c332e5e26c41beccb7b92f1fcaf106ef89a84eb2909d33d4625b010eb50c7e5f1d1f6555de42c77937030a54595218ccf26e9fa668796bec7da3eebb39033ad1f206ef9792342d1f26e32833953375093753e5afb7bc444bcf71ee7b18dd66187bb0c97bad0615d47bac47b0e3e28c19f237587f53e072f4d90310367cbc81a1647d2f75ac422e4621c8f75a16f75988730c3f91e9abaca3043ca66e21ce24a506f71471b0759529528ece51d4f47c3396d54cddef117d90b087598b7419373b067a5ea9438459d55e33d37291064588322e8e28ecea789f33e3697cd626c9)
(k 9 14 0x3fc81cbc275fe4e51b7dc4cf71468995b4dccb28cc344dee3de320ff0344ca32725193989bee82a505191b7da95359c92f26aeb196ff11642859a2c8736a9632b12622de2627653c9189ce5f616f3130c508cb9a94f5bc4dee162b33ecab83ace56e22e5f130b14e93b52deecb7fca410b45ac56622e262cc41c4c89b0dee10eb30fe9b15e4da0e0620641946af30d134c44791636a947ba4e98a271b7db243edfe75848b3cab898ff3acc358830c44d228d2f0f6438fb2ccea1952d34c455224e4e5d71109b166659d6819765e89c74628fb32cfe3ed2a40d4f3fd272062ebae5e5888b2752f18a316a67dce627414c87fce422cff3ae732f2260fb3958889ce489cbd4b410619d6f719e33d47130cf7ba26a52c67222654dd6871d6cf97cd6321d72b25652dd68f09b3ddd71f11f75a563adeeb31524de8a28c9ba9f4b3de6afb1273fd66619d725021e3e6b07f95a3d862268f9ac3f9528f7583f8d72b0d70323eeb44d362c475a2656e4e4d6da44cf7a29d421d174d9ac52d5e44d36cf59cbd9301)))))
(br 78
(br 116
(k 8 14 0x1193bc3ee32779f42ad3ba3a7248d0f091f6af0cb2cd5297bd4091408bf3bd2ba2c0c1664ed46910efa2ce502fb5787513233d0249a44499663dcfb40abc57a1e51df6102a3a8ddeab24e8c9de2ac931f683578ef3eac6261571316655bec59956752261f665d1e4eb17aca421f033ed5e13f48df7551337dabc919f63aa6e1246c93b2c26e8e4a537aa8b395bedeb11077a8c9ba3303272fb578832aca39534bd4733926af1569b166558b349a4421e4fc649cbbd461478ca8c9b24d5e1df39559f6262ac24d6655c4c93a722ce8efb7abe47d8fb28d278993626c4dc4c8c8358c63dced134dc0c14594a771949d0644d36fb57b2424e363bcab2cc67946628ab77c4df20eacb256b30ea409265498b137a8af28c1d566cf0b34895e99166316660d68151aac57b25f71d)
(br 101
(k 8 13 0x5910e4da25eaab11349d0b5987aa3a935489cc4c3bca3afdea4e5252928ec4dff290bf4d90943c4556750bf2a4a3bee26282a9758ab2cc2ccbf4890b3ed05fe21c7d0ab93a45112265f9471d80a644be460ea9b8987523d2620289a6c424d61ea84a3a6b9d932a32124ca4d7e2173925f092a43d8eb3b0d71721e80a6566167210a0a228749afc808fb9ca3a21693bd501a0c4c3e90ea355a947f92928b19759394a41064fd055294bac5488394a72ff3e9195283e9399ac4c89a46ff23224c7f20d52eb80846ce292a229f40444cfb9a9de1fd1942cef438872668f52ce6120efa390b126ef95ca480c24051a398d1e3f9262225f4eceb41aa5eab1)
(br 136
(k 8 13 0x48d033ac528a5758eb8ec7ca293918737b6a3afb11d8d851d471d7dbbc4764615664a6cef17e778ef4ad5e4ad371d81851ccc1368f5f89b51c7499bfdf64aca594b47946fb1464ad1f27156479469b0953daa425f4f5150e558834cbbd8623ef9047cadf68fb2420d7e598b12cd1f2714a2bd9255a6cb691fa28834c91f12a7bbecf64745f47aa5d701064c8d362ccbf8591b3ae3e28c51c2c4b443ce5559bc0dde28e64bdca3a664dd477ba3c4d8c3948c6558ef43a8df70910647c7797f0b498a927254bbd863ec629532b42d66136931f6832567d9524a4892a5dec325685accf612b75ccc8312b21c7585a4c42d262fd2f52962b30b177b0d1e11d4d91d77c6cfb19e439565fc2d46f5)
(k 9 15 0x11f057d6df2205663e433cfab1294e23e5571315648855a055e2ad4a2448730cc6fb10191a064062657c1f56252965f71916614af57d84ed5e559ac67ace270b1f26190344cfb648cf11f3ee2e67b0d4a9b2267a889c266a2ae3a4c850c4cfb226ab7c85b4fb130a13391341c2562ef25631626778ff40449e028f3bd8623eada570120cbf759192069d9fe8991387d044edff290eb49e2643e32f91d644ceba991306f2ebae4f015989911e4d90177b0c809df031f2778b3132bf147949ea51df2ef45a76204c927667a95371351cbc559de30c43626ab419033ac62aaeab5f887a17414a493c0427689d1e321d72f93be566424f5166eb1dec31867595e991865f875bdc75926bf59be44bc84afdd661b2440c49c6b42586c93e65e18a85a32b37b90b2069b2024edf2b35fa947a92b4260610b93a76a559891a2d4b1eb2b61ac51e42c85bbcf50af59a6444cef5798620e123bd0b7aac477885bd501a0a942fc1ed5e1ad7e9b81b2440e7651e261931393864c0c52993134d9230ab9cc4ddef951c9409b3ab0e525054a24cc3589921f677835a4c64a6e26af06b8988b7d9deb17c88b11d7caac4b916175567b962fb22658bbc55893a270d49afd321eab112b588b131bac2fd922fc5fc0d4a9b14a23abf4d8f7256b17588ebd50d3e55e932127a92a4e484b24325f31f4ac324c6fb58b0d1e26a5894a8e992465277cabc272ab7cc7c4647152857be5093d5623d4c38fa3c3e53e4894a13eab8988f6186b4642bf397c9c55efb0f9529320e29d94789be53e44e3a1ad2744c8cabca564afc2271d5287d97e811ed929b09b0937cabe725253914252c244da9255e26f98ebbd471b))))
(br 98
(k 8 12 0x82c6c43df2254a10cea52460ab709b06924d2a54abc24e19e26b340a460ae91363e5d63dd661f64e626f907ba6e0624567055b844d3ef91fe4ac4fa6627058d88995f033ec1134fac5f73516257956f91277d8914c60643c54891578a95588b46d3f5d89c15d27d13244d4a9a8b77a848c4c2bcb748bec7dbd42a459a45f735748a52073188826d331346c2a663110499a55e25c93588931f55240d131f64c6562de26b348ba60b2d1f240c47ac4f98d8fb16655a94819667d8db291f621626f95b875906b1136b7136808eb41acc20d368daa442d668991b7591b7d8b794a45330d20a2ccab0953daa62220ab312d9787dc6e0aa94c826d42632ad052724ca456e2a42a626ab0f941626b3057d55562acaf4a82c2999695eb7488ab06f48e92b0a369954bedd31d)
(br 82
(br 134
(k 8 12 0xc326f0304ba0c4c20661abd2d3de82fb13b819378588b4245ba16af2168b95b9dbddf609b64cec42c855786b1ef1f36d053589a8c3a9014c88b67901959014ad862764cacc59adc809929b818cf4ecb70b64d89b45a66272f04ca6d0b226b712c4493644e16a3a0881c2d9216f2324eeb16f137cc944dd3623d860e29ba3c9b3ed4618651bec3ad264eca9519863247557a3d6226d03136a32822f9374db0dee40c4ca4a931254f92564a8d7e13ef926e214499c68e2fd224fd04c989c6c3de1e494a980828def0f10a54c0442952752b9192165b8f78c92d46c49bdd53410a13aa325bbe4da3dc7ca4d32cb)
(br 142
(k 8 13 0x1131f67aaa47a95267a6c5988b2cc9b678136cf91a0701112414cf4dc4c40d138288b6788b4cbbd472f202848849f25d8293228c7cc4c156f589946fb9cadc5f881987059584dccf61c14bf17ea37d8559494499ea377855bec1deab4499ea319e7da66271b122424a90b322e4e9917e82a270b3a8fb1de5b8ab93a44559847da768b8999ec7355aa40739daa50b8b93255a8d121ea82c2c8291b5591b4cbbc4c9397a89528e1212a5992746d1e5d82aa526cb103778bf28df633d210ef3ee12950cb216fb3bd5667a8cc226ccb09961bbc648859d4ab84a544989b116ef67a8cda26cb323d210cf47912a30ab4489b2cceabf202989098f8cf478751867f7da555311)
(k 9 14 0x51c82cac6196643c8cb2546213050ea87be59644d2b46487be5332f137828214997ccdc65bd68e4dd49958919ee8f12651afd931b0284eb477cc9424d337a96623e9b216cb216ef19677a3ea9878a49964aa0aa9958a91531f2cc6789554bed93110a997854b2e6a2645989961946a91167bb2c4ac9f548f744c9f8cc6e0a46c19701aacbd397c82271982cac95a270f1093e4a99b9ea26ea4c165616ea3146a9119829f2854fc6c2367baa60a2dcef7ca12cbae9f435889bd4f97b96223c81a6c81acc9a93b3590158bec9a94f9d8679573580855d05eb135188084cc05dec31df0323e2fc9b2ce02eb0cf26e1e3d59233cb71164da6603139788997e47967092160ab5bce62613293bae0341044d3650616857a89123e12c91d62adde5f92330d03206a34d8c324eeb4789dc64b71d72759be64a4eca4c144f99247cfb2fdd69d84dc5c7797eab7abe6361669101f353439c4da3e4829650a2ad23012728088515301a086b21cbf3dcfb276a37ca244e5ea49cef1573580880aa60a3adf29313e4e5191ea9dbe50a22c80a1cda0fa42c1552b1658808f977d54759f32517e30df63dccf2fc4d8e2c959934808eb9c8ef29efb7c9926d166225f69390f98aa4659927794f13753e669f7dc26232d)))
(k 9 16 0xa93e42fcfe858f728d6e1ef1154b2421689abc89adc26cb78995b44d2585acc4bd1b49aa59242c648fb7ca52b7044cb351b268216727545f216689b26525d58cb418689a856e16727236b77c895851a0d97292364a56ef911b4eea244d2b94ba5630d077be47c8ef8d90b3be731d5187511b948fb15e8dc4ca39cc741dea38d846e3b292ae26f95b85bbe444d6f1d748142e93ac75522a495a26b328c4fc6c4f89f308f942952cb1f66587da76615b952e9589f4256ab2e8ab126b72a4ea08f3ee22a914661add923a4fa3a4b12365494642c35c4cc35b9d2c9968c30c98da8c899861269d9571330cbab716e2255654b2c449921d450aad53110c31924ee5b135b952e98e909206618c344d461ff194259643d332f256175231b1f64052b618ef47c99bedfe93a13110c35b8c36787da0cc332d620d3131968349ba41332b6194743e263dc4cd3f096589f07f849fe61bec52484cd53f13126618949fc9333e272b8d83bc9b8183fc25f62bd1b89d1d0f7488791926656c3116849464cc4c7b851a7e12cb05d4889349c2eb0c65c4e561964cc4c42a4c9d96ea34fc6c236af4268e1262c5171330c30cfe44cc367926af95a1ee9ae9f433d018989310f4c953134259613f138d92b49c54cc47dc26220b184bec3ec9b3be130309f30c9333d5e5b9275895233d232b19f0f74cb467926152fb8d861a267523f090fe4991f3ee1230c7f24d525d5b8ab2dc47e1254a4d962370b2a45b861bed527f15e4d9968d91b54a4d322bc89adc5491305d5ee6ea5bed6ec315e55986cf15e44c89abcda46d529374c760a95)))))
(br 122
(br 78
(br 136
(k 9 14 0x197331627bacc428f63aa1e7ba94428f73d9e73f0cf4cde64cd961366291343d1ab32261d5f6cf7b9294cc4f93779cfc3ed3744e66f98dd14898ea22769528a39f89bccc55c7df2166ab156871972f26646e3e6794385a8e1e5dcb31297dcfc1edf6cf7bce41eccb1d5563cd62196f71521f6f33f8592a479a25573317e3b952629de3ccff77529133cc2acba288ab3a8f34ad2f46ca489bdd1f598b3129a19dec30f65998621d46fb14349c95bbe5250e66f39f852d3650ca355c4c14a9b0b93dbbd861063db15672b1de3be56f315e4393655986154c3338599445cd0cf679bed9f2123e5a4f74cd9633c9ca8ccb89889ccd2947e362534723e25ca999a7c7bce5f62ac51cfc32cea55acc51b3e1624ecf0fb9f99f292869ba4e49e7f0b1459b8659568730e86a7ccde70912b3a91e4bd2b4cd9621c97a3ef73d8a3d0499a3e26d9e236532b0f74cdf62e4a98f9ec45e667ba52cb2562bf2b50e662867f2fe5228f1367bce4240497a268f9d41e5023ceca13679266f92e4eb43080d24f21d5727ccd47c88327c94a66f35ca342cc46ae50a2fcb1478468eab965c9c4291e17c8d1d5963ed1f3daa68a20c50d139aa4a8f865a5c3daa6669f226a1bce12eb)
(br 116
(k 7 13 0xb38984ba72ab8d8ab1ee93accea12e9c99eab2721e695c34ff44e42b346ca411a629accb26e720ab89a6ccb87a7e11aab21ec5598fb44c236270f67c74435e625b0f49d660f392a5b0f4259eb116647467cbd360cf1d55849d9e62acde63cc45d26af09f5195179ac44a51fa592e43cff05f26d1b1f9caae36f9)
(br 121
(k 8 14 0x42cb967ce45492f59854bac44e4275a4eb34985fbad572910f406b246c59c767217eeb949133acbf24ab317e49d672984a048994b4bc67c4e1e226cf908ef2fc3ae270b051ce566cf8485cb3c59a66858b967ce63a28f0d0b367c4c25e271b17e2fe1a4bccf152bf89bac438f6478ef55867c4c419de3bcd647cbd7223ca35997f0994a3421aeba089321b471734105da18cf7795359908679d671167258490d212b305d84b3c45d965052b2e94724c5d86bae52b126a96a3a33c779f73308d3be5eb919680a66a9909012271b22622cc542d6665c3e724950133c9692d929b44b525ac8438d6cb0f635bbcfb24abf9acce12a521a4de2e09f3889f42d16262a262c342fe522ad8b138d86792f62acc96bbc2a2cf9a8c59cc4e1e4b493c9492a2693b3c2e8bf36889ce52741ca450d1e7d8b177cce12f9)
(k 9 13 0x8bbdc87b0c59c2c3e4a580a12eb05898dd6256eb498a53e49490f7cac58626c5898c3ae527ca4c2e3399a8fb44e5210f47ac5137cb0d0b1b2028787c99f0f8990143c2cca514aab0ab4266acf87a3b1308f3bc9b19eb3878a52c52784c2e4a21eab4fccf033cd616b31861071330d9e2769499f1321e67c2d668d0ab1568d8986788d55c4e1ef913b136cf2ae262adf606f59b3cab85a96722533f234b126e8997e47e7e4262e43d1d2168fce556a5226778ab9c86326a1df359caae3e3ed1f2a31d11f3bd573994be636a327225e54bac97accab94887a12ab24e85acd0225ceb1397bacd1d1134b8ff28a97bdd6644cb32a4bf75ca51a51480cb47fc8509172978b942e4b0f09f898a3a0c5cd0495ca61a8489a92d97c4e02eb58890aa5391ee89c2485d051d25a26b0980880cb509046ace1f397bdc421254c05d72f22e2731b2168bc252643c8717e84c5d463dc8d21f0b59d6c878a91ff398985fc2616152bf1470f99aad4acb))))
(br 150
(br 66
(k 9 15 0x4d4c9414f92730b054d654a8284d56675c4d0b64bdc649e62cdd2cf1058d879a0a938590b4140d71342d92b30cb4391b32e2e8291346d92a57b885b24899e6a567d442a4a316e64acceb7b8b71d6af226b3216659d63e636b90c341566a949864abcb967ca48da1e47c619670f1d628c9b2cceb8f8af2cca30d6b77b8a326d9f13035a8d6e598f744c94a6e89ab6a357c2d9222e79c2c519e6cf2724ac9f186599970fac917a090b64bdd4a890cf5c8b794844d6e65ae4a9829f216f1342ceb3cd9232c75a26859968726acf197053cd4b01094acd1ac50c344d0b3ed6e30c64c4c519670b9290b0eb86a2e831d67ca7c3ae2685c042e54a4c51251ca1bdd0b599f30f658518a365c3c3eed27593b1970b988fb32df29f2868f97e89a56c98d893262a889359aa4498b710b44ed25d44d0443d6e6290d44d0f5490f3ae175912b5061680b24899f6a1a361270b4351375ca43ee3632e1ef97982ce570d0b333d93130f332512226f34b8c91f6f37cc6c899137993b4ad6665c3dd2b1)
(k 9 13 0x216b724e4bb2c938e2f33a47991214679c9479ba5628d129448f332ceb0f374a5d629505b9e62dca39cca51a3cd053252a4e501529b41e63ddd23dc44c2d46b3196b9468389d3351d31d1ee1ed263cce9678f380c141ec8925ccf51b252a216732827cc9c5064e7c9c492842d1e59b254649c55a4f0f6590b41438a4af979a35620714e482ba5568d12679ac58a791e65990b3dd6e47480c14ab25282adc519e63ecab74b3c216a35c8f35bb252a3dc79946cf2c216e51b26730b216325ee67d4432ce9599562cd47294686596ef733c17ef364a730b139326164e5ee3cd9f511463cd66216ef3cc77b2d5628c7344d0b3dd6e891665196e42c449f2ab65909414a4c74f979c054a05fd253952bcc4750559ba47b9d23a60ab762a443160a255621f5924c521528c518a30cc54bac497a3679b2430e5e2c63620ab16590179a94e20c33cd2ac9234405e6a51514054a42d2946a4c295e6c510b5b8c328c9f8d9962ccaca95e6b1b0844ca38ec2c2cd96f705ba8d1206d19d6f1349889a16b37bca49491328e1620c8f2cc7d7bb2428d1244d1d0fe21ea344d661680889bcd8a0a39dd6465cd5eea59c93524c3eccb44bdd0510f4a8899f665a24fa22f2b166224b365c3d1a20c9f25c46ace6a08f46a5cb382ac5d2a9))
(br 132
(k 8 13 0xb77b9d47bc1418675c7e22c91398d889ce479a0b250899fde6273133ac4616216a325f110ef79c959e1971123f390b7a394342e1f257ba94828f33e493a1705b08b10b165a37352e88988fc4e16678cb7ba94679eec99c849d9eb1749f4509f20fb7badc67bcd921d6679c467ba5621c47bce49da5e33cf79cd743de726d52c342c62217ea514ab12cde62cdd23ed0b5b899c2c7d9d63ad3f85c447dba467a16f33988796f1346c7792989bcca7a264fe3e99c44e94b9291e68d8f77d9494fcb38587b75c447da3ee9548fb19e7d9113cdd7330a1bce52888eb2ce4b0b08f998e9679133ed1194a5c44d9e858558f75b8cf0d647a4d466d94ce411eeb888f774aa6da2c433d0f898f72271f0cf89ca6728da8c8f9ee44cfb94adc2266d2c65244d9ef319e58ba61a8d)
(br 144
(k 9 15 0x21e893144293b898cb87bdd01196799522dccb0a39dc6ca3a02f342ac4659e60cb7baa54a3cd67051ee4a4f703ca6d72cf0b37b8fb3cd9f05428b73cc3adee2cc50d36b967c4444d6e2dd522847badc899e675a4d0b293a8a9186598b3166cb87867bed1332d3e25650df62534375c442ce567dadc75b2d060fe2e56e54d1c45ca5e6855883ecea33cb31f6599d50b111f6599622ce5248add8a3148dc7c1d48788a0af7244829e68f91125705678a123665c15ee8552c344a895296020ab3d947113a4a567859adc488ab24d52e962c7423acf558f733d724748eaad8a222f3588f7113414b9799d2cf3143152e7599e33ca3126b732c33caae959ca5224aceb46c75b2c7596e5191174c7c28c95a367dadc75b2e22b1252519296584fe72fb3ac3ad0687b2e2244c59beccb2367d9971174bdd523bc77ca4988b918551529133ec94a0b2b599354a4b6c45d6f71354152959972cf256798772cc7ba0d5225d72b116e444e959b150a8d)
(k 9 14 0x1e6cf08d32e5211b2962c6c1965b8cf51889a156729468c986bdc3154a324fa3acf7059bde530b12b44d9e62c3d1a0c913555be63675c7c75c2c2cd924a51a16f414d54af711a52b161a42c749e6c5113519e6cf22614aa385852c4d8b1b25e42cc533ccb89bae3a3dd0b3143a8757b98b1121689859c4c59c2dee8dca419e2ddee750eab9888cf236c57c851c6ccf07dade22f71377bc2d9246c87a26cf14689c2c42d1144d4242d92f752d7433d7262875b3c8d96644cf35bb15f22ccb71ee3c8cf3ac75a369357ae4445d6222f759888bdd6ea13a82ce52f719e1667599f297bae47b966c546851c6c57c2ccf0ea448b330c3fc4d4246bdd4b0d42ce43dc42c2c85ce59282821d4a44c953ac2c75c0419275296722944a906659d662f78883dc74ac4c9878559e71b2c479b26173121e3cccb85a0335414fa1d288ac50b2162c53988bac10acb858859493347e221d7111139cca6db1b0a324e362ce52748659f675c4672f7468b13144d511448f32fd05112a3858799973158879c458b1b2168f9399a8cb5882c4bf9fbce5207b3ac7c89c2c47e8ab188bac64a2246ccb41442885658599968d74cd446ca6a215faec44428eb1ee223ae528d2769aa22a511e1d56e29546c99cbde1a21e8dcc50114a23675a54eb113a410565c2cc58d9d7510eb899133ae3e23cf344c3bd1a52a8e1662ce63aa9)))))
(br 130
(br 132
(k 9 14 0x5b9262dd113a5632d1ee46cf3498e91f674bcd633f0a92dcea0eaa97b90323e98aa5267b0f30f37dba65a9705d12647cb151a7e36658cf2930b3dde624e4fe3f110b342e8e87859b3c1fe6e9dbdca38bf9dc2de7253682a5962cc92b2e1e1c51144c85c95e6b196854b2c27e9dbbc9dbede64ed4924d96184599d64b0b23646c1851e48c95462cc85bbcfb79b3e3aa51e640c81ace4a1f24b966f3898929d35b44c1f25d4893f1b8f91f0a93d8fb44c1cdde89a4d4a1c566f316e3d8f3122930a3a76f35f9854a1d567258590302dc7ba3cc53f7dc44073a3ace1681c94216294d63dc957e49566f37b85b9d2b306d9284fdf6b3888b374a0c888a32ce4a74c3c4a4a7a8f1329ea3a669fbee2242d5d16630c7336db64a4b4970bf3ece74774bcd623bd0344c1763e7da271b236858b3818245670b13e48c4c8ec0d4725166389133ecb91f6a92e84094ab10a5518a53690348ace4af31334dcc2598f346c1dd57130ab50aa23abed5251d0f102f358ba59e8d1033d889bcc44de72740d4a29454acc21de65989b659b4ea30cf31861848f9d4f63ed66a91254d937599317dc0dee30c7dc0c11f4781acc4f88f0d68d51879a276f45984418a54588720cb38192d939b4359d27da3e3bc74c4c4b622fba7a5d621def3099ba5571311d9b8f399bec5188f8d91f44cb38584fc4d1b55c9c46cab898837d8a3222fba7a5ca7a262adde7dc0ca89517d929778ef51843bed862263907b16c728d59889c451b1f64a636546265d4d83ed0ec32cc8da269b3aaa59ead)
(br 144
(k 9 16 0x7524c61cb480c748582c50af37b87996e7f24cb1968f38ecc458a5c256fb8891f519e63bcf38eb3c5c842dde935484d9723ecef2fcb9798b924d970b25640d0b928b72e4a96592b2fccb79bdc20d9679ac6621863cd72b14b92b47c16e993a8b9799970b1f6858852a525959e6f712f4c96e43c852a5962572f256b73cd8616e9799679a1572b15984db0c92a36a3122618a92cc599de935cbcd9e8d08eaa44da0697cc47da5c40dfe24f0b40d22888f712219d370397acd324c440d36972624ba444953613d030ea1651b2548acd6ec511b8f9197b99e8096e4350120349465e63ec5594649afc7ba1642d26b3236819f64bd66c54c833e6f1b3cccb1e701256545e63ccc246cf332d268090d58c64619e62cc9b49846cf35fc2cea1e70d80a648599e42dee3dde6434c22370b126f73a92b32c95bdc196f37ba8f5f25679ccd623cc599f64fe1679c352d80ae50a1361ec9b77c0c6191f404f759cac7d93347e5711033d370d9b89b958f77d82e5870d8fc6c2c5013dd7e1d4b1256cf24e95c04f75983fc050b166cf7d880974476160bb1d809cddef313623b5125b014988d11a9358b2d52a5)
(br 84
(k 9 14 0x2cd1132d0b0e955911619e665889bcd113a56630cb344489bcca892f4465acb52ac459a222cdd212d77a94b379b1405d56a6e261672b8885592f4b537137491379b3c4ae62598799dc832a296a547488f46a5ca3acc889514b50d25b2b79a95622a2a52ce1610d52bcce90525dea57983d93731888b31373174cb58a3bd2b1de2cd2d95bcc2bd5a44cfb28f2b96c459f0312b4054a4ac4ad194053152b2e5e15b0313152b2c2032d61a62fb8889692a65cc433cb395ae4c379bdc8f9361871f4996226c7fa3a93628b1136c54b84fd44869d44dccb86a3f0b11fa8bdc3b88f5184364e8f4983ea1ea324d96b108f9ec9723a96a1a99559134d93747d1349b154a1729323aa30b949cad1f094caca890da2ab5864ae3a9b1564d9452c47511a4295b2915b5161bec235563a526518e91d49695ac54a44285d27d5b514dc4d9f1b)
(k 9 14 0x86a963f1b1670125689877ab606799d24745591a5291c3a63a46a7c1c94a5448f9f72923ab636cf04ae32f31f71b468850ea991e6464b74ca961a19f1b256184cf8cbcc9491b8cc0d5af7059c2cf733d721f423e1e445e6c32e56213149c2c2de62f715e5c92f01236798b94062224eaf74b3d2a16661859a3606f70c340dee809fc5992e3dc59c0d276188f9f6975cac430c9b7b8951868d2789b4b92b2271b93895a268d42c88bbe06cf5685b89733d5633c43a5d5a0d645cbcf359c4c8d9d226487ba5662cc4bc4c98c0d6e236972630356a6c67abd8a11a11ac30b346c0d5a3e54af716e2dd2a40c3e58681bdd5a2fd1347d01529fc9483ce16bf1e6b34054a9308f8da4a2cde6748f72369715659c9c958b3899f64a5df0356b3c798e95788dbec45852a2e4ef313703568fb26252bcc5289b98c0d6e44c40c8d3c91340d332514f9392b81bcc95889a4e06e959b15220fb47e5230df2ad1f259ae423ef9a8a9501262528a523ef91723cea3317ba027f065ae6627491f7c879a96a2244f394a029306b8991b7d9d252898be4e909b989d24c5f24d1f3010b393a261a58729569251667d937112531b5cb3c4c8ad748e92cc74b3cfa5788da570f0992267dca4f95bbcc33cb39487f235d27c96ead618cb1f665be48d9f69713544586cf2cd722dc2dd8665ab498c3d011668f99632eaef952ac50b2d))))
(br 134
(br 98
(k 9 15 0x2025892b97acc264a94d84d8a59ca5ead09159ade0215a5bce5f31304da64a55b895acd2f2dca08932ce1689c45ff21042c4d371b24a7f867c94e61527c99f11098c4552991116794a7cab4444f942ade2614b3116e24a7b4cbfc888ad4e54a28f217fc2c4d90e21c9109b42917114c88b152875684450a9b22d6f1359bdc296724e429672f75b814f67ab65b13041cadfe53e268ec86222bc9b19e51d37231ee67ab619e9ba3c4e36fb0a92742de2698a6caf113469135b9132fd3291948234cf89ab44692144c89acd22b70b34d9524e89b17f2317e3cacd22998e83592d898ff4c5ee07554a657e9b0755988327489a4d9eaf888465322653a26552133139cc745b859a4533591395152d549454e53b1152c0c5995e2454a1132fd3aab0aa8e87bd1d2b283013fd0a17ca54e8499e4bf242ff48acd321527523454a64ab2c4a517f2324c6782ac8b5f9f3471265fc7533138d84ea64f90f989c6c08343a653a4d4a54665a0418ff138ea655343048cd43cd651a23aa9245320b325a35f20b323c96855891352ce55aeb116559522c4a9152b37b88d26446a1eb3166879132fe371d4895917e7bc648eab33925e7b88cc0d7e0ab24ce2f92653989a7443896acd6246d7e2768f2fc3dacdee2ce26a952867ac52b0f97b8a5a1c52bdd5223449a728515f959450bb519baa5628f272969174ae7e10a54cfc1dd323e51a79a585487996a3d622568ba3deeb327267c4c10a992965a0de992ac3b956a54e8a2ac4a525223c83b487ba8aa8cdcee9954afdd6f3)
(br 82
(br 123
(br 84
(k 8 13 0x9dcb44ed2f4ccc43b96647ce432c7113a999084ea665a1e697d743cd132d1e665a7428ccb5883dbcc79b2d3a6d9c93923628ccb9ccec2fccb90a32f311e599364ecf365cbf0b591f689a761f6c32cd6e256b326e5e30ca324c1d4a29b8d88f274405328ba4c599267565d044b519658c3256b326c3aa76cb97895a2646597310771ed661cc7b5f92f65c849da26258f665cb5e765089996f39889fbcc2fa26c990897a369d0ea649b465a275d1011d4db859c87dd3c79997310cf3b90e26cff1396c4489875a269309b42b0e363ec61a771b0ae43c4d464ec519275f6595107b5989365d7de735)
(k 9 16 0x1d7250eacb3cce64ed2f818a3276cb0fb519e624c8b26d975f1464951eaf3085750356d0c96bcc658b332de681cbc75a269d93b0b796e872f7993b81c949d9f63cc5bc4c5bb2df224cc9234479fc6595a9b2deb33936c2479996196930f9799ae5a0d6c30f3359d6b30d649b2e72495211f2147133ec8cb2c8cbcedf4508d42cc93e4db3930875a17252dc5fbcc9c932cb3984bd0e9d8bf2cde64b0b36491a7b15a0e359799ae069112b599862269330c258b6358f6b37990b465961e7252868cc844d92511364c451a4463345308898ff65a4c4ee3645d3b7da162349b89a8c8990b4648d65bcc1ec6ba18514da163ce32244f346acc28df6116f359936c39c9253cc2cd3279ddc47966cf81a74264b90f346be450d1b489354ade719a289d99e43cf35ca3433c4fd7cf31e699aca844ed5f44972244509d533410914c8978bf95d65e7199084893e890ad589321468ba449f44d644bd1b5061e50511808c328d5ab92868da5e88c6475893658eb59986f91322c48916e99ac85f9349d2c6322b6a18eb46acc49962cb7cbce5a1f67f1325cc2c4cadc1365b9d4b240ceb3eccb0eab330ebe26c7f2dd325b2162075f265365b8fe30e6a113acc2c79adc89cd4df2d1e6af9324d4df1921688a6a22457ceab3136c30ea44ade82505358c944599e61fcb7358fb398ad1cc17ceab31132b8bec34da84a88f3588b91d7114d4599e6f9afa367285))
(br 128
(k 8 13 0x9932cf31e6a924b0f02fd7251d064b030b19582149945cbe2624a889e6b924e990998992b79a22a9758a08ad4963b5112f54abc7994192a224455249c5f9fc88aa53264a7607450a34e843962b330e560ab4ca74af22e2644c85a224ad2f44e829d06ba095632abe06282859b4a915e850af42ac44595f1375ce432d629789b4bcada6b3989854b242a497a6e9e4be274114f919394288f10e5f2dd53118189913279be47c8f326626264cb3cd7e911132fe2265916929f28575cb45493f22c4ca744c8a33cccb4e996b21742a93a998e8cf4942cc2aa6d5299089a6552f364c84799964d5465890328c3aa3a92a6af326aa1b2cb72890324a3ece254a8c89ab42fd133f91d54bcca1a4e4d53954b2cca1967989156a7335968a926c679c49aa26818fb0c29ba1ab426e07253cd9309)
(k 9 15 0xeb46c9cbed031f709042ab56623435c0c84a72fb5187ca14a965cec32d3a32cb34284251ec33f9034256e30cb332d527528a43ea2232852a65a10f968bf8da568512e498959ad1a22c6b3fa7490895a3693aca22a9af9195448ccb45b8879dc5f468ff390fe3baa44b92645846c4cff0936bcc245961b55a8e913090c444668a90b2d3aeb2467584bd271d65c25fe089a45d612661a2675264918d844d571b4ece48d86597e9175cb465943968ab1568d0cb28eba6127673227279282ad471b3accb1965bc4e73097cc7c4dd7e16339159599628997ef37587fc4423d2279d644e8b357a8c1d51e59ac49692d889378d951222496b32d79afe060f7112dc0caff3d94665a1c2cd6e519973b13a3a889add390bfacc94cb48aac549034499224a8999693488c92a43acff11713a0a14ea15732dfeab17e24567034ea6410abfa385490a4e8febf073214be5ccfd324fe3af390c2c44d5a4244ad0b50e43110c3588264859cd1e271b7d8518c395a3c88a36fb0ad23d62192999092551854cae5eb325e4b686264ad46ca3a38a31471da8c4e060b195ce412b58c6c95c0d1e7d895a170359a741471b3ad1e7d843cad0f59aa415b8c9b5662c5f7090378ee9d11a85a143790e42cfb3baa5672104ccb51b428b34ea121267710e84a1eb354c4de6cf)))
(br 78
(br 58
(k 9 15 0x202bf21e4be364bdef4119644de632cf375895acceb7bca4929296588eaa5e64947fb2c7fba448a3a5cbce1e44ceb4d51d0bf44e6af98d83ad235cd045fa271d123226eb928b930c5fbade63fc59a45d32981d44899137989b30c3ec4df212b28eadc4d6651d5b65bfc46e26f91728e9358991367bce1e40474a26173473ff0b2942c89b3e0619eb9024e267facd220ff46acc26d67415cc94598ff30c599e665c4cfa11a61acd23357bce42cc5495450c935994150c2cd1a49d1dd667ae481966286a975a3a216919d651d9f035c9ee2248c24d72cf0a3aab4388a36eb10ba0850d0b81ae6222bc7ba3ac33fd2797acd3240cab12933e268e92948acdd228294acc918ab5999f13085a6682206b98887f132bf94bac808b967a171d79c84192c37985cace067c91b0fef332dd63ae3e23af340c798998ec84485f6758b981c44978eb214889269989be446e2679ba59e12f899970f2230324a8ea6a7c91f2aab4c9e22eb80879be42cd7275c441271b7c8af2b474acc4699eb988a6c25e8da4cff7c841b3cf91ed92166af16665ae4599f267a6ceb88d0c33d9218689c6df3357bd144952379923659d22b492bcd921ee3891f45286938f7478a1bdde7257c83cd9f2f3a63a247032aaad0fe3ad391d703a182c4e256a0caaacd52f316650d2691b2e5232c8d99633de72f0ab2cccf389965455b131132cc9787ba1b0d5a106a918675acde665bde6b09)
(br 66
(k 9 14 0x4f88367abc59867a0c9f57952eb0cf419e6c307967ae4899d6598ad618c31353e90fa2b3c5d5794519e80a1e7997572f9155505fe0ee59c2e222bcc30a9a0a52eb15e618b32a5d7590ee3f87bc647f41ae4ba1662cd527d02aa0ccb13b90a8af354bac33cf72a506c32bc1270325ecf3dd061ef1979ae6ca990cf578a96188ccb5d632c2cd1346c548f78cb2cf32fbac75abc7fb0e8a49d0b07facccf978ff15294bad9640dd225a54c4c54a32eb79d943fd66679d646d522267dce51b7ccd4fa42c20e32318fe5d2323eccb3acc6679033ad5a1ee90c65e76521e4b5d7355cac46594632dfe2cd3627c24329659433dc2c5f22c53254d1e2283222948a92a9113e68af37587f9ef0f1fe50dee831354449a87b3ae8f29b69354468af361893090bad03948eb3e5ee67a0c1ed861ef2f599970f085c0d0f252f7598b320c93678f7545f225c8185f7bacc49906cf22294bae562532f223213dbcd728d)
(br 146
(k 9 13 0x44c67bcc236f9a1b0c5587bcac7ca45661663dae5e61ec67bccf761a347bc2c46a1e172f342e422c51332c588c99a91af3848f908f59a35d6156f93248ec2c7c91322679c250e2add63e4eb0eb3ccf6ab08f75accaa8dae98487843e3a9130c42e42b9798b947df244cf31222655e264931e68d5cacc0f6b379b0dee1fcab2522e52979a34f90fe949ee5663e2ac932ce169975d2c8990b325462e5e63dd861eec323a2c5865cbce7e3fc7fc2c23c835cac49492132ce97f929213357ba35664a489987351356183da343d906c95cbcd9e0488ad4dd0c79947357bc4c5788f618ab4dc6df339186172b1265660cb469624cacdfe17311265d628e30e3f1b0c32cd5a2fd1eeb7cc9c26c7f8b9245268d9489926c8d7b89095aff85894a6d0b9183fe528d0fe5f913948bf85a65d64ed131514183dae56621c2e91ab92c51f2b10e20cb1264c9578418f71124cc95cd0d9f03)
(k 9 15 0x206c3242ff242eb0acbcd867f9d6242992a4fa3cd6584ac467a0240d867f88ccb42ac85d71110b9ca4233e12c904cbad7e74aa22fce9848799330b074a0d5ecf90c743de222add21fe75a231949c1272f91e41c459e44481c65ef651d6818cf54a4e8cc75321361f681a0d5e5cc44e922643a3e7b88326d9ead07b9ec8b7d97e3dd06990ee40d0619e7b4d867a0c7793a8d9211e41a3e3e5ee990b97bc451a44467b2480be45899288c647591e65857b3d927c9fc3ad9e465ee4b52349df2265110a989a06e91fe619d6ad0a975b2c848a97592d4bd2b61bcd6247cf70fb57b3d936511e30d4615ecf64880c9c8f91367aa5331d065bfe3e186f367939272f91d7117ba34cb4511b5187b9d7610f9a5975e61d6b16583acf23aca3236759ecc3458883dd923ac97c9df21138da5f27849f4424f7418c93d9855a196b13fc89a36fb16661867a3572f3112146af44cc36783eac4489868d59bdc478618872ae267d568a0923135188d30cab79be67233ceb25e3ae2230ccf23eab8d83daccbf1ef4b07189a5de6f91d6618f9518a9658a8a125d798eb88a34798870fb131e661bdd5a52c3bc9d46c92a919162a924667b243d91b3cd1e30d2751be48c879b0d521232cc4bd0d5a79bac8d9e6c37ccb430c913cdf351061c7df24042adf31f87846acc65bfcaf14679b0def392366587ba3465ac4e228d011f679996f79c844d9ec91666787f6190eb156c24cb35))))
(k 9 15 0x1030898eb799fc64c0eca3ae6af71f2648eb9a875be4c935c0424ec93e6023287c993019ab3c40d0e5c93575ac43a875808750c33d85f2531330cff599d68d16e5451a1872d234fe3abe5ee3a4b9061973397bca41d64dbdceb111f628c9b89875619d64d48d96be59e19f3521c459961f566ff146b9047be43a51ecf8d8fb7bb0c2e6b2888f723285a2dfe0f9479f447ae66aeb1d24f9394a4e9438cb2ca7c8634ba8d722ccf908d8db3c369f267a8d860b93fa336519e32d3e47d5f33cb947cd43c9f25ca35d72d58a14819137583fbe4998088ca72610f64b56729264234d62dc8d42844cc33fc9443cd672f97ba442069b21d133a843932eb25e2b6b389945818515327915e0f2cb4fc4dd675808888419964dcc47f91332e62b3949d41ecb318675a0d1a1eceb3f9313ac0d35146acceb357b90144428c9b80b2426d922cca8a52c33ad1b3515e75851a35866512946a1410f35618f71ec3de6a88a1d66237133a4f74d9d59ea90ea3ecf326a6b07b25e6a756488d08d308eac911a07f1e6bb433abe46491a3a8f3192116f346acc89bacc23ac3db24235667554cd5ee25f0112fa2a4a8d1d440cab2914649e4af908f20de623c8d11e43aa56621d463ed134db24948f246cf30a34f90e651e67d9ed921e461966a9065619363ed1326ceb2a98529468f33dc2a66ee92a274c4ceb356788b1f65598651b3c22c8f9abac1d5065ca5c3aa4a1fe7511e4b90e659a9e43a87143916106754b9b56309))))
(br 98
(k 9 17 0x528a9275d6f30ff5988b14a1227967a6cab8992312b8c9feb33cc294cf4d939598b322de7137b8a914a23d633975ab41ee4c94a913ad5a49d111fe99132eb1033ce323ad32a54ec94889117d82c55311819112c44ca44819e6a5938b3122cf2dcf31e656ac4273295052f59848ca59e1e6a1aae97acc48a2c9b91a642bd669188567c444c88b79a96260851e4ab9cab49c95623f235685fa44ab94a641e6ca2061552f652ca85569e6b113279a95d72d19e264ad49566265231514ca953a17f113cd2f15a79d455212f3cadc54c44898cf3cab41e59e4be46999684e8b30aa91a8aa997a645152da187f2bc96b3e260ba9d5144ccb65ead099568b32b5222aca5246994e8898995fd74898995fd4552f37589b17eeb256758551e646b30794cade431d226758af0b343936578fb13ae83ec4c81889a35d72556889c445584f956ad89c6c3e85597f137590f464a88b39cc4d4af31035783dde7135289b3acaf1363cdd68d0819851e4c8bf79a968b2515a798af2061335175ace5e46ceb1033ad66990f22bc9b9cab62624e993cd1b0f314a99a8c0d7f1d4ebe45792254811a9b7cc4c46a44a97b8245668d908908b348a343e5037f90f11b0308d81a456620711206f957a764a444af4ac8890f2bc88b3d671304588759bdd1189bcc88a4e236cf2cd393ce26fb25244caf88c0e5a0cf2bdf691136578f93bd569d0ab7f891a6ca3853adaadf6a91f2152272f94ec4d564e4ff5988b1669179c3c11b135583acad6615ecf7dc863ae9)
(br 142
(br 82
(k 9 15 0x22f2d24a7d8a3778ab1ac77a8e2628e3e9d1e6658cb2fc93a8df628ccb02e9ec6bb0bcdde0ef11a6b79a3ccb1e6659dea31035199679956bf928cb1397da8c778a1c45f63be4275197171f6778a4839adccba1bbe421121dd3aef51877a4aa326e54a4ecb5faac4fdde0eb3732c93bec9d9559fbbd2a3ec9fbbd463bc4e913374957ef38584993335b2c56996eb0ab2dc918e6cb448cb49a5449ca91cc9d24d96bf1561de5145c659de92922ab4493b2ac55ce49d957274ea8e3e23c3cd16ef1d69b206799ac359f7211e626cada06b392a3e40c9b9119fc2c44c6ddea367c241964cc4c93afc17f274c99644cbf79d445183fa645fbcc4d84cacc8f5f89b51c96a3034e87992397a644cd2f88d144a9321dc47c8c2fd32cb2265fbcea2eb548970b35fc9c4c85f3e622545e7031962b59e0d656d2456c6456be5e628cbf4ca447992f4c87b23c4797cb788aa65a2dc5cbcc1deab5b8ab6589d2a5e65d11350c79beccb3b966246674fc67926650fe67cb44d8ee59b25523bc48d52b31523f94377bcc3bceecb4ea6642247272dca18ef97893bbd2a1f677c9d465fbcc818779fe48aad6e50c55aa48b95727658ef266969cca925b2725e4cd7e1df33a78ef1875b3ae8775799745587d9ade63cc32e4e819747599632de6819ae5e3cccf51ab4798f30f336a8c919e6bf3990b12a51bce4e1df331474381c961301)
(k 9 14 0x1e69544ceb24675966a5a267511f758c924675b0cf3b38ab0f39196681325463bc75c7c919d6c9978ff3ec79c3d09749133a47d9de2ae262ae3f3524e81a5e1568da8ca3c4d039cc95f29d13524b39489130f33ae5e5181864dd1c918dce6273522681c953a3e4559474d8a961bec2cde70f748b311b1f0f64d986ef186599362068f26dd725034acde68f84da0c8d9290326e92aab1b1370b77a8c4dc46becca4e8f326c1de6149d1e4db0ceae984b3c3252e4bc959385669627e4e4b9e444d3ec9a289f4bc79a54154f219ec9358c94aa5e5a0f34fd1423e599d68b2f079a7e8b1307b6788f4c992955484bd2333d2a3ac4cace4b5107f1e66b7596723cfb0eb3d9574367cb41e4ea3589d2a43fb25d6254992444bcf659946a90b328d52c967d16062461527575b0c24a9b819d6c913623c9b75b3c6799233cca92a8c918ab1d4c94b8f375a561301))
(k 9 16 0x14aff3ad032448187b8d826e271b48b3c13652d0cb789859a35fe1fccf28650a3244d1b2948bdc4d9862a913489723fc8bb0c8c937137b9333de0675a74818d62459e2768549d032e423e0623d0ac358826d86f749c93baca1a667bc0d3b2d2465299e30d1e30e3e3fc85867a1e57275991110635996b913959bfc5993650d1f2ce72c37b86b06b619362e4cfa2a4e8f19e4a5ee2952f93ace0622252992953dc204c9296326581853a9f14a6499e9ba19ac3253a678f37ba163dccf4465612764a744b5724c992952224e616790cf96cbc52a22f7a1a3c4392d9784cc65eeb30c9a28853dc55932799c8c914a93be65b1f75c048d9e62ce2675865bbceb8f852b2cc30da52bcc919e6b35884e9ecc311ab332c234eaeb7b8eb47c3f91b131ee91accef67913226ab16252b2c5892342deeb308d488f744d4af312f44ca4bde6a3dccf2270b888cf44d92eb0ea5888fa02a33dcf6404b13dd660aca8cb346a44af2267ba6d9e136f719e7ba346788d7b8f744e1711325d632cb33cc89946559133ade70b1e675b3c4da2651966116b31ede6f752d74c24047ca74cf13347df2808f9216a567a8c75899a3ef94e8509663e4db6d1f252a459f130cb3accf294234ea42d9eb39a8b333c8d94861a7432cfe4d91a757cbdc42cab32cb3438a19de46d9e59a745b9de6d618ff0b3439b54ab19c843ac444de621665bcd623ce02a523e46cadb0cf32ad62f90ff58a164d55980acc4895646d8620235c7cef518ab20c6b8993b42d66cf9389d4044d9670b166cf19e50e1642c3aa6def111624e93b1433aa6deef928636a461ee9b44d437c89dbbd9e1ef372173b0af859ef4359ca60709))))))))
(br 117
(br 78
(br 132
(br 146
(br 94
(k 8 15 0x1dd471318686c1c42a8628c8586afc679434357e4fb2c27d96518f742acc3c94247d9235de64752f3fc8fa5e9ba66c96587ba8c43e963dcd6cb1466590aa58f30d10a27de6d79a8af30cbf077559ae5f89f40d4ef323e8789f20cc942a06a30874291f43cff324e6cba19fc6b881a9cf629c20e1abf13e5fb5c83acc20d7e59d0d0a19e831061cd033591d32542bf206a704fc7ce6b351a34879926b9230e633cafa5a2a910ba919ee166963988342c3c469234d4a30120648c4540d431d2ce50d7e2859e8fb25460d797c04f70c64dd3f51e1a509aecf7987ba53434b486a3ea19444bd9e4bcff2fc2c9fe8618e3ec921e798bf8ea85969b1ae1670f33c9f106359473389b42afde60ce3bafc81a6c398734facc5fa3e6b19e4dd7e27e3e411438784faccbfa3bdd470b)
(k 9 15 0x166658b3799ac42cf3598b3398cf81a8c559962cc6b7994346459aac47a3ecf09bb3bcce6216b350c7999e8f81afc4a50f35d1e43d9630cbf2cde61f252ae4286f94f90226d4a23cf31aea346afc42d2642d4a0aa8f46accc21eecf0f394879a1e8f9a8cb14a8fa1b0c23646a88f91ae79a3479a96863cc4cece8f1e74335e6abf21e8fa16b339859c441d5861e66b93ebf2cd1a52d0c948bf2ce230b08f6795e32c8f29d8608f46c04f35f9ae27c632346511aa759cd50af5079afe3a14628c8f5fa3652146234cf5fc747b94b5fa7e2fca3a3ca53617f3b1eef30c32ad4632c31956a35fc74ac8f37bbe4a585fa8d562ccbf3fd1b29a182351ebf1463fd1b41d7e7b9cc404cf51a267b9575fa148e92923d5e83d2e6b0d06ba5479a587b1e50a32c30d03038e8cf18655d0c32865cccf73ccd4679670b88814ef333e6a8540df226cd70c644ceaaf22651b3c319ae6789b30ccf11331abe4635d3e33d190fe4fd0c67cd5968520e47986679ae2bc91b3d3626c87a0e8f9fd974b13342d5e67c0d92ad1ae2ccea1475fc2e227c81fd966b8d732c8326d9ead25e4ec8998e328590322691d9d36af05290f232269198d3648cb396735cee3223ca385afd9315))
(br 86
(k 8 11 0x194f91963a92da58ff29c679e50a46df225c7f19667d5c8cbfd63351460c33c9d4678a365b268a1f647b0c7db3c4b9926b031abcc364854b0cea79192a39a8fb1fc3f8d6a72068f09f25e3ecb08f32cc68bb252b1d1077d92f5991b297074bc61a063a26a97c1d1f8892f0fb9ab0df226d2f2171111e839f641d2f598458c67f2ce83a7d9632d133ec97b5d9f35589132a227e6b0723e7da0ec326e89b3c8ca26839178db5c25c7f27d528c93747d2f475361fc83a7ccf9ab2d9315)
(br 136
(k 8 13 0xab17ecf41c2ad462acff29d7f1f27a51e4632cbf998c90a1196599d67aa98f83a993332c32f1933583c542e59e2bd660631d55e5f99e8515e7b27e85a2e91d550628721226a1a3f3d19633cbfa3ccc8387b898bf8d91320e5399659d6e2f354f9210b3167437b99f2f1968390b3de873503a91b2f5991b4bd973d07b29e7b1f8789aa873319e5f57f2911743d9643d664850b46cb3ccd7e17e6b284b353cf5e6f5)
(br 66
(k 9 16 0x2865489dc3e32cb41c9194390a5a8cbcc9d923a1a0e19f237984fd378b891d95e62fcb332e7665acac4f92862aa4ed7e8d2aa7543e0e09dafeaaa91862048d5fd0de7290ff8093e3de1e19f2345c5899f0fab8bf4f444d3e878a36bb3e3633c53b0c3aa2687acc29e76bf7988797f2983cd446e7a2362fcb335e0e8d3288da5f3d4b54a27af30f361967437c849c1c17e8d1d60f4708d83997010ba30cea30cb30e650afd1af394861966750b3288ba1445990665a027931ac41e8b328a9423d865f894c1d668d045afc83acd1a4044be0233e1ecb13e6bc6ca39ae80a1f075899433d7221ecb20d867b21e45d0f0bf91a2f577990f3cc9f35e362948d83a9e6af50b16b857a6d1964844d7e9f35c2fd2a2fe6e89b2636202a523246c91a5f019aac44f529549534ee3223c9f33d2f2aebf9ab25963252917e9da523a96d809ae30caf2fd933583c54869e64b60e4368a40489a3e8ab2445e3e86b2c8aa7b1b28a27ea3c365a9ebcd3623f454a45f90fb28c920c5fbcc94c1c9d992cb3f8c943c8fa1ecb3cd372da1a1643c7db24acc04ad90f8689ec065e3244bcff44cff011ee192969fe030fa1b2c2269f43e1a325f626e736bc6cb7a6e9186b13f432cc27d1a3fb5e262fc44d9e5f98c4f8a744d9e4ed7e8d22e7f86bcc5997e4f929868434a22ca0c80a2aa33f841c345fb24f32530f2b30131c1e6abd)
(k 9 14 0x474f51069a91f4da331521a7a86bbd51d3989b17e9517aa78a89a857cd51d9ec345fbd44de5e12ac99ec551f1b2524845fca61a2fc9d956a58e84ed3764d462a4345ed2c5f9cc86aa46193b276a35fc566b072024eccf8e93d12958d544ee32a523a50e1e1d4791fd53358690f4a40ff0f9aa52737a88ccec4bd37a895345e7ac9474aaca48e91941d2f80cd62acb079acccb3587340d4641c8ca0eb3bcca91e683c0d7e2c47ca3b450b1aa9d45887510f4793eb1658cf30c7ba2687acde62c60f351625193b20243dee67cd49d99f1d65a0e1ac61c04cf26af70971fc8facac5e6a586823d862a43e5354f9ae735fc6c17e90aad179a897162a994c1c6b9721ac58a3c35a9d8627c91d2ca913d4b54a2672346e6a0c63ba3481949f2735fbcc12f619d6524bc5fa5f35529431e6879cc43cf3478ff4b07f23c9f32aa562cb7a8a52cc6bac428dae1ae812c44d5469f5fc6c4094a2026bcd5624a5355fc1c26abf52823cbf9dc04839138da7d62cb8a9c4406064051f4a60e2ccd77991347c80a3e9b6586510142de641d1f5191f65a5425f076199618707166f332cd61524ece7072ce83bcc1dd52cb5f859a349b42c858cb8f9cd46a58e8b310794afc2ccbf469f228ccb3cd7b4523a4ed1d839231179ec752d79896a6ca965a961a46c96c1c4d952cb1529ea5af30f3969422cc7991ea5952bf46ca48d899a348bcf45994b5fca5e6f90735188da5f3d2b3217992f2527f65af5ea106bd17a52afc5291d4057a9b11e23a8127d7e26d7b1b25e9497b0719e5eb2e2b61)))))
(br 122
(br 136
(br 138
(k 7 10 0x1e596b1236524a3ca646bf1462c49347acc65851c7d5511d3e91e266ab495f9672714b54d33133475f94749d2959c2c3ed2b418833d8a71f6834c8af2648f598830ea4f53e8513e8f28aa39274ce92995f83a9e423c7f22c834cafc4cd1e5153e3f93d3cac596a9)
(k 9 16 0x2945997e7517e2fca232cd42c56627c655fa3c619ecac8b312748d2f32afe929903a994517b875266995f87f19562cb12f4a566265293e57e25c94a5eb30e6bf5c90f15e5f99f2322f290973ed725f83aa528559cbc3e4588ea2fd1ab99791794d7d360f239a643193eb108f6197e5585599e794fbb45c9565f84f98c4fa0d5e750e627c51252b10e6753284fae4f67f0755c95658a6c11e879cc975c9864bc32c7d6623e99bcd7e8da1843c59c0692790be926022fde72910197be445ccf328ea33ca22c4bf4691733c8d1d4f2b99a91f44ca0b2c4795550596b906597c9f23d1ab311a0f2995548faab0132955a0afe4e32c8facc879e6c32545387b41a1c658b30fe4cd3ecb32ac48093e7989f404f3468f31169f246834c8cb264ea1d44188b65a349953afd53450975c89fa8e9f25d661e69fa8ea5994a75f92b1667b92b67a532f19651cf35f8f3599411473a9e45fa5e8d5c81d4f246ae4b395d7d364cd47053a358659a24a38bf2cde7291294cccf1e699c7c79234e62352eb99a82653e95a0c9b13ecb12b41936af0af3592b41895b3d96c31473ce5251cf33c932bf0ab4d87727c9746acc3f8bf132af33d0a136cf27c31932678ea7f398a54b84bacc9f13e79afd1ab9a18832e479a1e45a561e53e14a46a5c95a4c67a669f5cb2c1974746865a352e4facc599168e8b94a6aa2655547682bf93853afc2ccaf9583ca354e850fb50d2b4194e29c97bdd661474ccf74185f45994a75fa6429c83619ec4ad2e2c4fe286f78784694a50d32833cd7e4f5334fb2d5321))
(br 101
(k 9 16 0x79a02bf10146ace6a202bf768714943fa1e86d443cd0f39891166f343e964b90d43e4f2102ce8f4193c557a49d15127454fe76c8491a4e76c0489a2e9389f9092d4d61e1cd27808ed8ad2426e4225679c350143ce648490c050b59589e414e47a354a24a43c9f90a356644d0f21f010ed4f883a7cd67d96721038a7e4e4dc557a89059bb64210f1fe832d23b0112e51cfe2ccbf76c86864b51d17a8e9db150bf8ec04919e64bd6228cb32fe3a2024fafddb211eea3851d3eb11472962abf388bd28eb13fd064e9919e3f88394389a1a8a9fc86a2acf5e9173dc49c8f25d1b2f5985461a8aa3c49e1a26e2626e2acf236515214ad0a2c279c4e9644d0d93a2a7f58830c4c8dd4412d620e6712151a4cc8428e6389d2c8991380c9c1d5621634748d3608ba3ac64f155fca476876cd525a09358090745c93986524d495a0e49e2eed17e4f8f74c89f589077683fac61f4114a9a80c67fafc4dda1fced4cc048086797e8d11793a652329968a521eb13b42ea270125a95c348385fc9e1a12ecf2fc7f89ca411acf2fca3ace7f898b38387f2948d87c96a212f2f13e9a9419393651c87a0f353faf41c5274190a4ac9f28e9a98cfeb10fe4352922687d064e992268388525eb233d2f17a679fe6a2fd2f12e499fe528d90ae43dc32afc0fe5fa16428d9a823d4a469154cafe3a115435064f879d1d593fc845752180cd56230c7ba6489a348a825cad153fac4454419956248d3220c61a2c7346afe52a9)
(br 121
(k 9 16 0xbd2e66b1f132c586827e27358091349449d3f0108d9e8ab2ccbf6299f0d7c90112e548b12fce7071665f99e91c4e53450795997e2fc85acd3224e99588892660221689afc85a4eb110a146894353221480a27272eace52051c7cd647b0c5063e2661abf22e8791f86acdf32d0a91865fbe63a9484baf61a1465f90258ca4468f228cbf24e798e851c762e4d47b27e2646d1f86be6c22acb9046a3d4614a73434d6c30d621af95187cc74a5c34f2bd2522e496be52986ac496a6a9493e2528ec1ce6bf388a588ed2c559ccf3592e45f96621a8da1e89cd51d4b4c22fc2566b619625f9fce625eb393be4236bf3990d44e962ce4f292e88d2cc39b0cbd073618791ad7a8917f29093d057a4a51ab992d44469410fe21a6bd2c7338d657a227412861c45d4dd6562059a9e6a1fd4ac314b5664a2546b3883fd2d272eaf51229c1751ab311abf123388ba24d2324ac65217e619661aebd2acc3398679aebd2cd2f4317a2531340567274c8bd0c32fe867105e9625559c9c0ba3d5057a528bf25d629b13297a6a2cccf0e6a5afe528d5c9290bf2cd2942a345fa9438ac447c6f5983790c99db4a75fa655321)
(br 131
(k 9 15 0x25662c3423e792e66b0105f91d0a4b88728c4cac4bf39ca4999357682ac99599ce164ec5a51b5f42c1cd331d09dd857335808b30a3c2eb2af847acc5cafe96731da589123153218ca52657285162598792c5721669962a5e822cc5c90d5796658a5e532d24a28c61962719489514a4693f43d0161972a323e928798e86394afc94ac4e611d39946bf162408c64691eb314a46962b9a584a5628f14a5c886ac586714bd4425c5793f3347e828ea521624c94abf12ebd3f8184975ea243f917588975eae42e8733892e42ca66a28f350855f96759186890bd45eb29aae4474e64ba64388b32fce630cbf428b34bca51a22455c74a50b3a592e44af442ca45383baacb329ce624ca54ba658b21162a49532c6522c4bd0418cebf558fe991ae20c27d32a35f92d59d24434b354d7f298582f4a5448a72fc89acd33410ba2bcb3978b3898995fca58b150429323da96420b395c55da1630110a3dc866a2fc5f9c4998e861afc5f90a750bf42a34379261866f24ce2166619bc9342ac430d0e5890d5fa6652a9)
(k 9 15 0x172949875516661c74d744cad8c22cccf938f94850b0f11f5f9665890e08d89d1446c845fc9e5249c5cc857b01186948d714abf13652acc43d012ea46bd7cc5444e8a43c62c0430cb3a198a9717244d7e51c89ca444c04f759c9e5a47451b5c2bcbf918c32ce3f010a36b9470ee95bdd670f908bf0b095626b3166a917e4a489d0566c58aa642acbf2ce3e898d72ce1e35cb92ac8a91f89afc2fc5f9562a154b0a36027bace4e106bf2cc25aed5052959c561633c2e49b8f883858a58aafc8a8f243d1542dee4550b5facc47d15808ed4d429499809db4387b0d1e14193c4c76aa30b0995f92759c551d1278ab5c0c6475322357ab39383195694932bf1513291abd13223cde3c9515151ab30c6c38f876cb6170111a2962e49d0b4c88f94e599e442d66995e986294a1a3e59af485a65730f51c9424d5e13e735f84550f5897ef91f68aca5862b2a52c44ad4eed0bf8a8c395ca4087d0d1eb161be50a2ac2ae2af90ba46ca47d97e53a2a47ca787b0c4fa1eb917e8ea1e4f91d43c5fa7e42ae89f2171d43ce61dc94a3abf9382fd3ef94a62abd5192d4548584fafe2b1d0ed868bf968519474fafcc58abe4958919682bcbefb23ca709145afe2b2917e35cbfa18ab0e6a7628a715644d16bf54c85331b)))))
(br 118
(br 101
(k 9 16 0x17eff41c525fe83c94319365cc3459a562fd9223a2fd93137d8bf7f93583ca45ca5e9493615b2f3de86494ad93c444bd298993311141d1f5fa272911a4b8ff2faf92f3fc2c4ca4692b6489f4acf31f25313a1825f1f44d924905fa16262b2858f9e66a13247d92ad0c627cea978995187589ae48f89986a22b10a9a26634c84c90e658884cc351f92afe4f010cf2fd9288849d33494a4b3c4445d3e8e95355523197d859a971109f59a5335293198391916289c9c22327588529ac7f89d7c4d4ee445253f85e9fd0a2e4b34b8aaaeab4a6ab92f64f2f04cd156226b6128a995c93510b192349759a4b1f23e898732166a8c955252525534c9952593afe032d25e2fcc9898bf8e929868b11632f8c94b25c2cd2e9f10d5c9fc4cd2b39863a5afe0e1665fc750d010caabf2c64f190e60c321afe4f257f94b4343f92e5197f1d17e25e5f19097a5e8a25e979ac4c4357a24a51c344f8ee4cc4d7226a92a7d2f569355544ca950d12b86c957f2780d4459a1a488cf17e67c36562fd921358fa7c5989f24e995fc744f87f27d624657ec97d8991671923e8cc6c93aa6b3a8e64c95fe50c588b16492f50d274cd1427d7e598ff5887fac50e3257b3511249cb324ebf4ca947f9598fc96032109bd84b17d8c9264bf2c60e257494a431aa6ff4d8ad09f2f682890632fcbd4f895c1cad3cd245e97e59ca489a3e2b60e2f4bf2b5f6c99a90d2b4c94ac2b4c64953eff0c92c4c65ea52fb9389f3249a8b39b8b3978b311eb19d95491a669da5e95838d053ea519e538cf2655a4dd3b4bd1f59a463315)
(br 131
(k 9 14 0x4cc5fa5f552062ce5e5fca494c34619664bd4b5189499303206995f849974c3206bf3a8ab2320de7194b0c5fb252a132619aca31524cafd4b1d0878991b868619e459986a915e5f8a330d5ac98e8aca8d13172bf94cd4558635797e1756611ec32cc30e369fa8cbf3981cc9328daeb9146bf17223532b3a58b92525c93264afc10f2f61899ca57e8d81c9486823c951d434735f82fd331d0651ee5f1108ea02a32fce729a184c97311042c4ca35988728d861847308e39c0d7f29468a4c740e6c33c9730110b299a8b327c619e494a224291156a1c888b320e1ab109928e61a1652888998ea1abf54d1428d7228d8650d3b599115889d919559c57e2e45ca8c4990b518c6af2ac318e6264bd2ac5ea7cb3a6a6351afc2fca34497218c734cace9610b599871119301167290f6abc650a30c35acc388b34cd442acaf2e4c33d90a17258b0cb338cd48ba7626693194b8aaca43292361166252655fa4a2bc92afcff5117a599560ff1d5fd0e072d09328c83579494a4c906320cba86a657e21e631861c5565ea248e8712b4f3490b38992b35d7f2902a6a32393f4956b266a13e79267111ae1328b0994593e8313ea35f8a326e96a656749089947495797ec9858af0ad20e5ec314137a2620d62b30e644506106a51066baac9f3889ad043a993294288b1926320d32bf548a993eaf26a51916a9a5ec32660aa5198c47947536488b6b8a9ccd3ebf13554e5e9b8bf15a6ba1eb19dace3315)
(br 136
(k 9 14 0x9981d0e5a26ca9a287b14750d06478f72d13626dee1f68f9d4f34567ae48089fd0d4e21e67a9c8aa3e5621c486568ca9c8f8f8af23c854842165e9fd145687f4192f2faa496a7f197db0c95852bde5e113a1913858aed0e326511950d3e47cae5a2268694395a1454932a509952c96424351347c87a3e2267ddb4f797a6c80a0627e2643dee194a78fd0ca9a292b49495aa50b8aacc4854547c94c9492a530d3ee8e25494db45055250e53039584da5254d160205517eaa529d447d0d4968e2870395c8424a89c2d2724b43329271074395cb489a0640e865484590d4196f594c66593d148f92795c55320e73305c9f32b17325a1cb4928fb47c93cae931513e50d271f686aa63a47cadc9e03454790b49d19434859668992149e1b47067c8d1fa1a324548aa66164950d5c55593a7c898195f23cd0c3e64a86c9e8a436428ac745550b328a08cb27a2c0546bf)
(br 141
(k 7 12 0x7d91d495157c89f3edae0fb498c7374942a53e24a9abe4c71357b241f29f3b94e4d8324c69b579ae2bc90b5ca74c8a74351f11513f457cc4c64bed46bd024df72f44c498ad4dbdd9e23286a26630a97da26935792535d46b925628c50d3531ac5f21fe86cfd2b5386497c18d6297a3df6c3)
(br 146
(k 9 15 0xd713eb90fe85972a72ac2e4d66b90353abc22727455035591540d6710a81d0c5164ea1c3493b5d06bf29617e3f81903978730ef0324297a36862149da5f158c85fc55212864868ef785acc40cf7678c95785451a49c0d15129a2a2af759885cb48092b48c99286f90e6419e61b451533fc3caa30d398ff1494fc2ca8c3507270923ca1a9687914a67ae4abac237a66a30307cd15924f87ccacd7246a9a669f52c557e3fd0f21422c63173011f2a8c357f2717f1517e25e5fca4b9a8c0d868f02ce96f740cacc06860d6439eec3938324b385d2c6795661c9c30ccf5c84da26af33d9303a89190f993a32c32a226e8ac98aab417f2745c3249fa1a4f13a28d74b4514c22cd0a099a2acc5cb5e970f061d66425668b1f0a2c7d0d5f8b96bc9e0224f0d0ad42a4f1328650e8a42c3dee1534357f271275f9672d0a52f49f265665f8bf64c861642c1331d9f8a2c754193901216c9b3afc14259cbea25150d93c4c4d8a72e4bf17a9b2091e324b9968992cd0115e5fb26424a4c903cafe3a879cd0da2d0e0652d2f05fc0d929b0a0c7cbf35df32725e9d9ef19192265661674727cc95fc2e2aa3)
(k 8 14 0x4351d03d86141cd5ee30d2b191552a46199f278c864a563b5111f1931d2d30d80d147c9272145f9671521e47d92f78c92710b452a6a3a825868b1508510b45948c98a8b325267afe3b03898d728b351458b8d7324851934589ca445d932117e2fd924a5871d24e42c65f60c6fb1666bc3d1f14aaa843d72bd9aa8a611ae2f57f2714aaa890a2761a2c0c5865a44cbf2ce8a85808b9172cf2267d9522e48f8cabc28df615541c65fe4b490a244b6ab2380880a57210a5958654ae0289c760644d198aafc43cee5152d486065152d28a25ea31d1ee5b5012a923214685d3dc2ec747bc8515548a92ba96a14555fe56e1e7bc5632b34c86490e67c4c87847a2c04079618c364c068a19f031f3133ec64c06a31d13f678997f84ad9f357b955a8c642cd1f167137c8cf132b3166f7166ff8cc555b2f))))))
(br 134
(br 136
(k 9 15 0x998ea52bf0bf46879ae4ba851415f8bf24ecb3e849d964cafe3a25293bdc79afd727511995a7ea083fcae7aa512e3ca4a464ca0995793eb32323c94752c7f4cafd0a41cb3106bf0995992b44c4ae7ea3a0d7e85496b22c417e992c6ca8514694a3258879bdc41b3df3353e84799ec30f741abcb4a3228df21070b40532bf2a82e9174693267c9411e5797e63588c32fd1a2ccaf2fd321621e4bb2b67a1572172599868f11959a7c41966af21655851e168340532256f979afc799191fe56cf52cb414e49ca1c0d06995f8f30be995987f6584facc46afc20c46bcd7e29c83619fc264cf418bf79c0c2866327ea3a8699286cf4188d79ae50a01e74750d07554cafc3c9524747d4cacc9e879236ca1fc2657e67c0eaab93a857a645f8af2fd325507f40d327992d67ae64a30c5fa645faa467ae4a38bf859470b9419474367c0c3cc7b5485fc2d1f4caad4b2125a32cbf9184facccb2fe4e3fc3cd7291a32a79e82e65b130ff598ff6581adfe264cb28ccb730f9264cb135fc9e024b5254d42fd3e79c6c79a4a9ac5c09356bfd963fc9f23d661d432a657f277b892a3432c9ca186593a6430eb63ccad1e6bf2cd4e2fc4bab49f0e64bbcd97190755990e1d5620eacb404f35faa44f863266022943da35e62ccbf166a73aae63e1ec5cb2c17f27a3a0c618752657f1d17e2fcb97b85fc6d1317f277ca7c899138193549deead0b132cbf918a19e4f92e4a98989a92e790bf3aaa5198fbcd9f45)
(br 121
(k 9 15 0x21cf7246bf4c87d58d04878853167f290bf2f4b99a9132fc7517e8fac5520b342af47b913559133dd662a57e99628a5504548b995cd44c9531d809231665fd047950c4ad865997f350b12e59e27a7ba7c8f43d662568f2657e8d166358ab438ab21eb33c97ec57c85897ecf14a2cd4611a29d4a852657e0ca95d654158c7c538e2589f20f2619c4ad8ecf49592ba08599c45fa14ad9abde33451665f885c94c51e57a58892c2c1dd665597ec54c9358081665fced4b5917e50def358c88d17e62aac2451a24532b307d42ac65219e6b8cf214974daf44194347b0c3c9627b93d11ef78b8851ef43878264fa52ab28525e3eb313251ca3d0e4abf7ccb4a08b12fe522f4992462e9234cafe3a17eb917e5cca45fc7491891ac632206b994881afe3b653a8a32fcb285c9d682b12f4264a989839a6546152995fc74918bf398b10e24cc4d2ef9a2889accbd2e4bf17a1757e5c9cc1f28d0f98e9e4b9ba95b4b0795997a5688d5ca5c46aa66a2f428d7e136b30ba51afcf22fc795ed642f4e656606990795e91ab92b2519665c87f07f9b87f2367f035fca64a2cca70e68185f35c24d1eb323aa7a59e452d4e1755654a1c538c233d531311a1555915646c74ba0ba8eaa4246522046f48e3b034cafd8a153354755905fc74ca96a64162711751a96be45196209b90c9596e06bf4cc654b5103baa5665f84292f195c85cc64a97b85f0b328cdebf13e5f88537ae61621654972850b942a3461849b5d725f9d6520bf549d442d6648d7e998e941233651364f89325d4142ae56222437891a3a469911a51e162174748e82b91251227fa18b94dd657a26c41aa5191330b24a152a1d1c9fc2eaa2a50b3289b42e5a10a4ba1667cee335915227f0b4cc754b21)
(br 131
(k 9 15 0x2ae9681c94c51d45f8b951a942fc494a539a8e3e52cbf62a649a97252ac42a6562641e4bf9aae45988761aa63e15a4c8b35e9e4bf62d144c9721733550e3e2e46b9cc5f9722cdae858582b556599e4bf62cb44d49aa457a295122fcc517e51c2d321625fa9553150d76285292d43e6b1f4554642c4cd046bcd4a8c757e2830f26f5126a85cb45147d29676a0a6b1558c6458a160a952aac54a66b20ea32d0e55a9462a16bd14314aa98f841aa5198a85594e59c3c539669135d8a0e6911669f20cd785a66821565e9c49fa6e43d4e990ab548a94cc2e3b210c54c91d35d0f0df03519590eab958862925acc0d7e2c45995b51c3c2e562971465f90f4298b03968bd28e2a4fab128e4ad473e8bd28e9948afe2a15262cac2be0618a992a6853fcdc6b8c554cfc2151a10a8d1745c9d552132b0c745e9329162d1c5797e2850a2451d629553ad0e4329)
(br 101
(k 8 13 0x2f44ad2d47cf71fe48c54fe9923e136a5515257bae4529132fd3258899295157baa43f8b1296b22f454925454fe99a08998ec8423446d166a4ad2758848d0b2d4944ed4a5ed6452a4b410a5c951a968631d68b355c852d0451682b15495124291d6414ba8c94fe48d53411521fe42484a5a8abf93c7533010bf3aa4a26f571236111f2fe0287a165a2c4751f44c97a918a887a8ca8a5a8aac6b6127272142465b3512b2468f150757d8859093596d0c3fe2b253fca44f9275f99e43c4a64ebf2a24d68ab110f21c8aa7d625fd5dfe4a4958b1264a587d0456831afccf9594387cd5ef19)
(k 9 15 0x4641aca38cc7481a5a62a3a992b21f63233d72b10b99391d62843b0c5cb3c4f9865599f3596be48e93bac8c30f759c2c39a2ac5a08ab2bc57b5c40e1662a9c8990b7bacc9492937859906f9938631aca2a2a2360693a0d8abfab89b8b96bc0d131730b1561fe67a0cd753b14f60eeab2bca2986899ee50642a71414a559515eeb31294850a2d2f99390b1ff2981afc418835f91d15993a0627c77a5a45662cd5e79a191d2e4991ee3de4e8abe55a2e44cabc8e9f24cacc61a1c5c8935784cd054559bdc8e8b9529322068a972a522a99a08a1d5d371ff1594893c04f747c9592b1872780d1426e463149b52c55f2bf4785297b41081afcc35288d11a55afc7baf4f3592163dc40d7f0ba08a8a951d0bf2f6a290d6602990a2505323dc90ad2a0a5a28c057ab9049cfe3a6ba1e2462b290a0c7e862f47ba3e919391d1274fbdc5997f01a28a292252c9e2af951c949aa3a1527d2e4a50993f95e5fb144dd5e5897e51e2715a08a52f499056d7c87a5656b3e6b190bd26c8f319265181d49f429cc4fa8d7e2fcfb61d05ee11d53b3d151519a88fa2895a3c9b8aac42c4b9479434d8a357986f72a28a86362a6a0fb4726b5112b27d0a51d159e26b51455571311d27ce622b2b6191d23b2513f155184594747232147473f98b154cafdf31b)))))
(br 124
(br 138
(k 9 15 0x41afc0ba3de5769203411e58a0aa5d3de32b30bd5f8bd598bd2fc338deb38f81759eb1132b319e4cafc2d75137992528912ea46bd898d7192af19252932bf0f74cace32a311d6492b126a988326cbb136791311d64a8c67a2e936b9170572aac47b8ba9959ab46499e246a9afcb333d1e15ec951847b0c29546bf146478794f8a323d2228cff5285fa5e9917e8f1324fa8caab39384789151abc4dd2b47b0c35d464ad23256ad9bca9a6d1ebf1274dcce3dc9ba7695afd1e2654629495a665eb38c891a762bcb397da45ed145994e19d7e464439330117e43b5c2fcc2c947a958b2512f599f605898d675f33e562acbf30c31956b38f88f061a3eb6bf494618b1598a9a3d7f2b18613ea35f852e3a6359c7e4e4ac4ad5ec910f2b62e4bc8f3a956b32a64be4651afd37110a71ee9b9b8bd3dc4dac449abcc39589b2c4ab13ea3256c38f94951c136cfa389f32692b17d826d922b58aaf1355689b958c926aada987dd1d3ecf89864a564f9cc8e85195b0c628c52ae2618a8b4ad8699092af499459138e91346525648a3c7d194fa8d7f1b)
(k 8 14 0xa58d913226a579cd43252a1367944d8a23246accbf06725c2e97c5559b142f54aa30990bacf62ab65e2fcfb0ad62c4e3620289cd423ea311a8c9756640d7ea51865994e2cca7358c3226ab0beb30e6a73c829e57035fb15e71d1862ad460959ce02f32657e25e17e67a35f629626993cc798b39388540c91c4e87255e85f8e6918b3202a77b8bf3dc599871717e7bc041857e8bb24578d65f8af30cf31d47c94978995fa26495ef1b11e26d135584647939a54878858ccf442c4cf75386b21e47bdd660c31324653a02928998cc0d7ef362d14598f347d4623e9926e8fbcd7e0d747d9e1fc8f40d869522242857c654333e0611f59a4420d9e61ae64f255688523afb47c21ea580a3e9922e80a3ef309b8f9f71b22e81c957b2d))
(br 138
(k 9 14 0x294b12f42fe7626d7ac91195892b08f95a3ec364ab4464d64790623d1f4ad8654c35b0c8328c891278ea832311951a82595f94159a642445f966a38c9192a6c54c8995e84ad4a8f11e4dabcd718a09b91aa661a951e4ec4dc8d1f2a72751afd9325151978af2fca39d84cb24a90ba398995985f9cea6c50bfb38bf44ea62954719a0881264c9314a98e95721cbd0715297a89162a913b5184bca35997e81166b1a9c645b50a30d5ac99ac1c5481c6831917e2fe76a952879276a914b192764ed528ccd56215a9114a244c62b4ff27122244c7191233e94aa9146548a3123b0afe4f1d4c83fa3a52a242467fc741fd2252d064e995e89b15b3526a2c935359f65508f10e47906bf8c84ca3d5223d1f4da951d24e9aa5e25ebf4c95a23ead23ebf92d1592cb030cfe224a331d24f22fcc31d4839f65f99687186578a35f98d9223e47b0c1eea5a655a58b2c0a3318eac9a294a5255547d2b22e3abf0794c89923a7931ace4e2244ad495891f559e42467524697a6a8757d7e57b253618659bdc870b32d85b41ac420ceabf1ee32d62196752ac41a657e6515652532264755ce8a264758e9e47d90626cfb23d5e2648f65841a954514555506cb106991168f5fb255311)
(br 98
(k 8 12 0x9912d919ee20c8f61b2454845a43235f90349d4b51521598b3968c9193350f24ecc3649331d56cbc3991a5288fa26a9326a22ccab294c9192bd908ab12f4ae0639a645495a4cd143c88d388a72acba22c734cc863a4a4c92322c3039499247099558a53257e7396c1c2a4c9a88c91cc2963264bde8a0e7450b32ea260c356a04618e691a64f240ca948c735fd463a1eec31197bacc89aac8ca5264932bf96bcc28b1d236b247411ebf8ea340e6bf21d1e4bca8a8abf79a963217e471cc8d94840d672f16655d2cbf1565994f21296909cc5457f2317e50566f74c821c7956b0c23cc2bf08540c8e0f28f91abd9325)
(k 9 15 0x1d68a5cc442cccb93a0688a644d881d0d07358439466347893a3d1f618a321c7f9ac4fc7d96c913220719224a923c358ba4485d54bcc24f512ea2642d279095299598266a28f20e79c8420f193a9214c899225e66b61835a432711ea90d690b0d963ccab186890de6195e990af4cb25462a28932499151448714b492d46324ed927324a494ab5195112fa8a243bc8d3211f2b2763aa7d972711216489479252ad462775125745225e60862ac9d0b1fd33030756591179923106cb4caa57e0754f9e4a92642e8ea49d038c9322645d54b0c2068a54825e27454cb2c35946928472267da7e8a18c99618359474565b255b1d052d85923fc28eaaa54c852a65e617eff658cb071aa9e665a244bd4665b241cd03359ae24e858d70a26b3fd554a9990846ae4c911225f0f44d7264b2c11b1f44d7264bcc8381c6b26125c8532cf3449073cc194fecb5c851c1c2157ef305142b2d93219a842ca493a6ab913689a3e1ad1f5fb2417523aa87f23b2752a64214124993263b550e2a5a18a32cc85858972166b0715517e3fa953209b52afd92f32520fe87ca4a399291ae50a43d1d1c48fa6d4a4a442b241fcca1cc97b090ab99ab2e5a21626c5fc2d27a0ae432c93afc4d86b85a4ea35cb2447eb2658518ff5fc741c4ca4bd2346d653211f5fbcc5fb2c40e821fccaa35c835e0679afc5fa8c7f8a3878a38fb2d93510f30fecb0e681a4e318fe46a64368659fcca46ae6b21370316735a3ebf25e3fb2c3f936d764c864abd))))))))
(br 84
(br 118
(br 141
(k 8 12 0x319268f9b87d2b62644c3e95a47bed9e44c730f2909624aa6c4d49513f15839eaa36bb244c8b12721fe42994d8528c93aa2c23d62632267b21a4366e2c60e214ad7d8ad89a4d5e2267b22690a4c730553c89b9087b26c8f8cbdd9e4e423daeb120e8ca548f91d7d84f6bc849a9331355b1421e3ed133ac44f6514f54bcf715649a3288a551e27c3db3c232fb434ea28b1167a4d5a2941dc8f879076baad46b91fe0e2b10eea3838a32bc4887133e5697095249727f15a5191c49893254f624d0a5f0f64294628d5a777d93f23e83ca4cf1ee751292427533d0a56cad4ec3)
(br 131
(k 9 14 0x4644a8ea38830ce22ccbb2f2feaa3144ab2443cba8d9aca430c5d0955197e7394871265fe4fc5fced3555c744de321c4ad958c528c628eabf94c345788eb1556222ab053cad1f59c3418685316523d4a521435cf2c50f54690ac386d650e0f649a3cb91162648d479260aa57a3cff43acc5cb0e5e0af47a948ccd4618d7628af52c35621571d0fb291865890d5684d29d1a5506f30e1a8518686a3aa506f18c57469726490f32586f551ce43c89921cb144d8a23cad126b95790f1072f4351108d8fc048892b47e1aad10a4c95b1322211b2b47e02b1099378c62948d80853ced0656a8d662223890f4295a97a1c8fa1a8890ab10ab8e853c3e52a361846c7c238e7292570d07b97885073a39d6531114a46a1a4fc757f45058a5c31a3ca09498c8ff64a1c4292f4c946479bc0dea3418a52b50e2b51f5111958a2654d4724e5e8b598a34bd8620c7b28c8f2931913e8692f4dd1f41097a1c8323cab5106b90656c8344d3e7da08990a31cd3e7d13275a4886a66a2791ae4192b11355ccd3e35d2a515414284cd565521a558fa39d1c42b0cea8b5f9291261ed7e539062a72f598c32cc76ff03a906bf3daac4dc835f88321c631ec31d4c9397a3d5f15)
(k 9 15 0x27e4755ea893547d1314623cf31da2c047b83aa7cc31f67bb3d72069418f6f77fc64564a33de32a0a8a1d46188f26d9ec5a8c3433c8f628755c8ff618ff15e67895a3f4b5656661c350e127531355987561bfcb90c39a98b0d11f23eb37f91f157b823286cfc55c7df611d3d63f0d53b0c43d1f9483d4a537cfc9f88d5389ad0def0f0c62b8de1be7e29def1f8690b1167bc3d1720250def1f47acc2b66a7a9230f6436831f0867bc654ab951ce426cd7579035f9012568ac0d66256b37b8b35189b3ec4982a869aec651543acc4e63a8aa32c304d9233d90c4665648e3a8098c5458a2ba0d7e0552be8b2114a62c651d13906fa8a73538cc5566997f8a2b3c4991f6195e33d371911f6191f4654aa35c859c3c7d8fb8184a98a997fc7457aa22be7208726672b37f8c92722c61eb333def19116578a34b88723eb117e23f3959a649ca8a81946cf2a88704cc651f9c91fa2acc3cb3d5b011033de568f8b304ca5c8359bde331547cbc50d275f9278083cc063e2cc9987b9fafdf60f52ba344c8575141ece6f546afc404834a9015190f1ea7da0d0ac39484747585875256852f86b8ea56a1c56bde3e2655eb31ea42885948a567b0c25680a147a8b320d323d9d67e20c8528e4e28e8d1d43da943d94e6ba568590857a7f2349e8abf86897849cbd5e4e5eeb3101294809ae953d6662668fa57498a8a52349f20d01a2afd1e27eb30d717410cfa9f998750aa8b939579fafc6188b12b3f5fa8c1f67aa02bf9983d49545afe4e1498a9e63e8f14728f1314399a7f0b0ea255019fc7d7e7b5593f0af4fe327da5458caf3d9d43a966f73d421f3f3dd4a08f558ea7928deb3908f5f93f51867ab48d0f6f50fb47cf6753cd157311)))
(br 122
(br 70
(k 9 14 0xa714ebf14e41e028f16241e0223d291954ea30a71268094f07618538f27bacd1e2524a5ee1bd4eb30de3fa0253b0d4619279252a321e0ff2986bdd97391099e8931728da9cf74f45983ca9d724857e7508f599095fc066a0ea46e7b0928b016481bd66435062fcb3478619af1b53c245f8571954f215881ce0e1948f79ac41dca73ce1224cb183858927073ce1ac30849be0e246367983fc2592bf0bf458b12fe36257594e5eecb94a141873953a0227ea73dc7b90d91b0c539437b901a2afe521bc5397f230acd1e42808cb48e53455890164a646196651894b0cb332d262ccbf0fecb5893f23f1b27f0d0753d9e6b9539477b805f8594f3f0f31f0eaf786acc29e361fcf747e1a55b0c23d565388f7b8f32acf2b99c83fb0c43acc58afc30e365ca9c5f94e94956a30a7618a75f9ec4190f5c94e8f848b328c51b2c59c7c41d1f619664fd7f0118621e8fa1c5f23d6610747324f31063f91e655f88f19596b117e598419e6c32ccbf3288bcf43ac7e1a478790f6bf5ca9e8b11)
(k 9 15 0x8a9091470b9c8bf8db244c8ea42c57a37153dd4a23d1b64c441299ca15923254a10ab126aa50af35c1d47b94afd0a2bcbf47b263624c1cd1b42ac428a940eb099487d936852563645d1b23cdac9658c9294528eacb05c9d4f20e70917f1b64a1443ca16195632cea4a51b0af49a3d922e51b236c9529b6233d11b528479463cc6c9491e4d4f2cb588bf2ac47956b111b0d74050f43a3cab589e4a1888731ec515628f1364f8f62bcbf47c6c43d1344488c6c87a2623e2e54e37095888b25c8f7bb2d924c48d8ca8482766542c6c32b2d63351621e63cccab147826c9f264eabf1e6c308f28ccb32ac6362cc3fafc23ccab155c4432e122fccb163098d815e87116f3589ee8f1ee32d631b88b26ba7d0854997e186872fde63dcbf6586295e899464557e7b9953209aa4dae3ac1c4ca52f314779a6a32c84bce527d24241c839d484bce5220e29d478dc266a85588f7264aa898996baa2ac4949324fcf335d3558a1423e57a1566658f728a991eecb1063d841d1cf353a157e758884ec8fbce423dc51a370b9cd6428d133de733506546e3e13f5995f3985832c85397bc454b0d055afc7117ecb3a8ae857d2e2a954c8cb2fc8a9c44fd4949a64202c3518990e686a367f5fd554a2fc7d11b619969511b4c91b4aa4d922fc484e21e4a51262bcf647b26730717eaea72f32260fb2ace5153c84591e8dc8d0d5fa658b1d))
(br 134
(br 98
(k 8 15 0x67c4c89a3a2cd1da1a648994a588d70aba09fc8eb3cbf4c88b23c30e829917e33d1ea57bc6c0733aa9d1d4c8ad30cd70b3a08d7aca95294382eaaca71c45589149ca43b83c9dd56122949d41e4ef1d59875245290f31d53a648e8579c682a59091d29451d2b4766e53a657e1867104cd1682099a2d068e296727506f1cc8b53c3c1c4e61214ad29579c526d758c1c35e7e8997e24c5599f132fe3a1fc8f2a2a2afc44cbf8d82e9fc8f1bcbf958bf9190f44c9fafe536910f4388facdee4a51d3dd1b05d9dd45455f9dc515515f8a8afe52cf4c9391455f9ef1952887252a09fc174a5a8a8a8f1866b9665397e5652910a2ed051e4b0a7459394798411723988a72728f26c53a2eb24fc8b94b3d62f3)
(k 9 17 0x11fb2a7aa711fa2c04516267519689c5421c1871b84cf54e2ce1629689acca2879c4ea2cb808750eb432a2f330ccb7b849c4c53b0c4053926f51899467bb2d9f3514661926858cb8099e08d89946cf2a824d67133ac7414e80a350a9a8438879ea9c8fa4f01132cfa284f596679674521c15f0147ccfa2c4c98a6af73ac4447cd75c90b47c87847cec9aa8285a1d17419aeb11418cbdd666188f1622c59e238cf3dceec31eeb91723dccf518cf07ba6e82754283de82754cafe36242599729317e2cc59a8cbfa0c545646ba3251d45150759fc856620d214557f0b26e3894710a8d28d06b18391f146d713649b3c8e95105590cfe164863e1951911f357bacc8099e107357bb0c90a3240480a6e9fc2c23d32cf8e833e12859aafc20e428c8908cf9cd5420e429c9949d90b19acac5e6132b1afc93a2a45c90bcd0946e3e93041a2e768b97e24c8b086a3a0d3e2a284a0c84a375f45cf347ac49085fc744f8b147926f3a88758d847ac5162769cd642feae32cd51d84b3cac86f15c839aa8211f25c8f8ad043aa2e79cd4d225645cb10de759cd048aa73358cbdd9646c58abc9cbdc9098667851ae467b0c5ca02bf9f889b3c91a5701578419e7217bd9c10142c28c7d0eb32fe7e2c4bf8d880afc832cd5e2fc9cb2c47ebab37b9d479821e573980913858cb7b8cb67a2e22a5))
(k 9 13 0x42c8f88d12a7561a9c147373291ecf1091e683a963265e51d158612a51b3cb34782cc46932c3a29e40c71f3ed86957fc0420e95619665f93717eab51827cdcff24d962fe1611f518714dd1ebf1462248f5fb2d9e0aabf13b4bd9f09132799070b323d7ef384cdc8899648532ff0bf849374fe4227ebf79a22ab0ab839e633d9633c751468b888478aa45b2d334580a948d8c965a224442fe361ccff6591119e45ccf659751ec99e823d92a319ecb0cb5f93b2ad46fb137aa89364c1e3a4d511132658f7889944ecbf33cc99789dbfc324ba3259e8f659551fec988cf423d9e08f5f994c94c855a8e0e2bc64a2e2219e8f3fd971d8083cb2c7f865a4c32b3cd2506031d049932cb1267bacdff1109792e4bd0eb37f8f70f749acc4ae5ecf478619967f12f49b3c4989b35c3ab2cfe44d9f1b0fe2cc4e56665dc4eaff0874990167a3e12c956c541de0e8a87b9f6ba1665d226439ee21cf74789acbe2ac95691308f678cf6487fd45150c37f8ff90a2b234ccbc649861c48f175563fcab0993cd14529924c8bb213bc1c9fa968993f5f87914abf2265faaea22544c9e4bfa2bce3ac5))))
(br 72
(br 118
(br 156
(br 81
(k 8 13 0x2371f0f98db3c50e4ac914a6490b08187a0e6323285a6483a4b17a988fa4ac925e8fa1e8d9484290b32a644c917266168ca944ca1e07e2bbde3e4fa361ab30778f9192360e21b1f14afb14b07388ab33ca5808cf6594ec321a858d62ac3b8d638cd50b8392511f9aca50d5988fa0f2920f1b13e8fc35964052522e8dc7d0d4daf47da02858451566195423d56ad2f66a11eab0aebd9290b1670724f0d0ee35c7deab9)
(k 9 15 0x29caf2ac18a5c9ed5e11729ae5570715e679254555629d864dd0d62ab43fd7a4948ba1a9b5c831c555acb0b32bcc58ba1612583c7d0f18aa70c583abe5226a19616b3216af186ad0b32be0e85b151e09a9c57b0720230cb392ab55620eab15a42899328ad2651ab3032cd55ac31860cb1f23d6641d1757b142ccca15a4c995163cb2e1a2bcb315e5588d4dc264ca4ed2546c3567070b3858af0af32acc3291ac3869fe2cd56ad1669b86523479869fecba5a1c7a99611e2f5fec35283ee3647972cf12e49b2c5e88f6788acdd0ec3568418629e5373711740d36628c98cbec3fd532e66a2e6320d6810d68f62c1d5e232991f6838b98cabc15d328f080c7d07949035c91f0ea2bd33197f9ac3fd1a1f71743d8a06b15cca32c99aaa7eff8ca1d672f0d726efb578c35389f0e6079a99cc938da9cab14e24ac94dabc3fd16434ff9f832d4ca196d5e2349b994ff97acd321febd039c7df647e1a7facd972108bbed5e53841992af08745d4ab347813f434d9f6af22a2e44dd0b538c91950ca1a0c8599487a2e51dfe85a364ab34c89b50cc522f0d3ec8bc648aa32cf14e8f9f6c322e1f287264ca4948b9330d4687f90287117869fea9a6632b35688699ea52f44ae4a50c933d61ab92320ee43bfc9a9fe1a20c998aab4434ff9a89ac3443bfd1a2871f15b4ad4343932ff8cacd96f7))
(k 9 14 0x2324dabc7aa3240d0162903214f52e90f7bacc5e98640566202b330d1e4647d89589a3ebd08d7a9434650ab39484c994953d572a315e1ef37598899eeb35c91355857a6c85accab23e6b97ab95183156661a1461c9c5c9670347c945e95e558fb618fb978c31f6af7b85ca3c2e5f31f35cfb5184c94154d0aaf2ae271b095126a35c9291253197ab92958610a62ca442c6c30d0a81a3c4aae55e40440c85979032868551a272929624e5e89cdc89946b9598b908f518714652a89966972a2a1c0c599255cd2d5707092a8c9499252a04735e88fa14479c48f93e8d04bcbcf7a9a6f195992725c4f9326524f251ee89bd447d924d8f94fa5572cb09b578652a2316baff5991f5181e4e6a7136af2062361a42d5154dfeb31513aaac61956a3928255f6c31f68f93589a4abd07726d7a126a762a641f61cdae9f28d7a126c513589a4ac9578951dca1a56a761a16362947d8e612e4dc7c9f1fe1a26a9f7faf44ddf63988cc7e1a4d5197facd9721085abcab26c434cf4da8d7a11f2726f1961851d5f133dca313264c2c9dc656613651af4265366b8d7194358c9239ae8189abc47b0c0bd51b2464a653611c4c9745685d4cbfc56a8251aa6f78cace5e1ef374942a6854dc4c2be261571328df63dc55c4c8999ea34d9aebd09b95af7255f63dd4ec38d80b32ad13415e913948af113428e2b364cd427ca3a0889947412656611eb364c2cb393ea99534bd864ec1c6a72f011d02af27ea71359c660e25683c6433e32a5142434a39a90d938a33989f7faf427c8f648ff47c47cbe32b307f7c91f33e3218c990c64c99f1923e18d9e24c633fbe6364644c9f27f869197fab59715))
(br 122
(br 94
(k 8 13 0x32c7b98b1b15e18a9959894a4e4bbdccf5195c8d8cf7983fa1ef733d96730f380aac5992908d35a66022fcb328c37b2dee3cc4db2d9eb905593e46d255fc2c26d72cf7984d529978830e69b92b3d4626af726a45d234dcc94db3d9709089c2c204f6c5579661c5012270b55885936af2165048d80854d032f62acc2e61e85a26cf4c89f09b5cb3c42d72b3089cd53e27d1244cfeab798812e45cb3ca094a59bdd9647caf1732f129928a1b2886ace6a2b71f4bc97b2c283131eabcd6f713615c89b2c89a5e839b91f44e52cf51ce44f95e525293257e628648bf1ac9b85abc85840cbd8ab34c84d92f599255fbdc5f88fce52f0c92bcdd36cf519270a5296c9939cd9715)
(k 9 14 0x2363dd0b47814689a6cae286899ad023dd1f2d4291333c89c2cf73eabc1f30d04da169396ca5320f7478f744e532d6487b92644d014d8f724e1699049c4e5244e167bb24fa23cab0f744e730d52853a167bc344caac4c94641c90bcc4b94ea38f884bdc9397ca51ab314a292a5558a5046ca50a54d4a6b8088db2480a52997b8f31e71f15694c4c4a5e70b6788d23aa50ea46ca446846ca50a23b012ad0d93a664219e53a3467be41568da350d9aa947b8a8cdc51ca59ec984929196f913659a824bc4f9672720f0b3ea647c9533f883d0616a505d09f2cea685236a596897b3e3ac98aafc7c9920cf42cd4990af899465f99e4ab24505922fccb28c41cbe7cabcb394867ca4f90cb67b252a5d9682bceb293e44852d94a661a2ad0b1214250aa72428490f44d96cf17e55897215e64b597010f75999e33cb384b244065af90a77990719f13559073cc3dd2f2f598cf2cd9629d7f2946ae4324995289941c3ca26f3538a517e7ba26c91025291d4b593075788f2728aa5b29202234c94288ac7494cb48aa430d4cc1c4b65226453a273986bcd66c5))
(br 134
(br 98
(k 8 14 0x1e64a8d88d79a9c41cf3538a0a6b391e6838bd4d67359568a520e46d32a7908a509ca333543ab410f35569417988ad0532a77bb0c7b8ac9e63e2528728ef78788abddfe3dd1e1ee8cd0c5ea2608f94ceebd7b8650ca534650e3dd1f395691f11e1e48d8fce44c8d22b48fa1e9923cf34b1294697a5290f282a892eff4cc860e4e443c8f3cd2c9ca1f130994288d264bd29672f779acc5285ebde3623221d1d9ca048c8f721e72a50799caf55a0f6bd032cd6722ccc314a5ece6b287085948875297b2183abc9494a2f6362bc92a9452a3c948a7469295057a85838a57991b28315106329418a88396a940f31540d020d63bcb54a545fe22c6b838a579acd32bf)
(k 9 16 0x11acb08da888d51b0c4d4f9969353ccf9a891d84a4c44caf59c2ca88439e68d32c3ccfe7c8f321d1ac39abdc2174b4744794e3f89330cab93be64a21cf310e79b0c1ef5f14e3fa1e7284a345992d5caae6b0115652cf7619134c8aba4c29d4614e7f7bb0c10eff49887264fecb7cc540d6977b843bfd261948d1ef195391929c51a265064296a1271272849268d20e89a4e8cc54ac946898f9969093e51b0109f47d2d4fc35abe7223caf1132daca26157072649fbce430b1468c8ada1851a1c479471724e85a664a2647711a273197fa1c4e6328f6590b1064e4ca46cd49cc65e6f759889454559e7012828aa032119632e2e4b5272869cc64969fd325643f844d0d073579bdd8625b590ff092b211b358490b3de3210184cd5e6850f3404429467992742e5a89ac9013dc51c55f23dc559e67f84c947b9158c87514f194b483a37158588aa032d3fa657ea502cd7343838794b45455fa0ab321799071414d6264249949e4a2fe368384cc4cc31cd967f8a84b566579ac3fafc286af35ab4359394243fcb6260ff2d5fbcc8997e25b35139a891f96a342fd1696c9cd62fc2350ead27cfecb13e5790349d7e2b246d452d4263ea380852de69f10627c3c9fde644d5aab09cbce2628e9fc1c52bce42b328c8390790a2651abc3f9468d84969642c844c899a0a53158394129444cb5e6bf8589728c519acfb22a15c2bc943b92f435689f5188514a9aa7c43c9cc7e6a9779acc22a3fc9532454a1a76858c3255183a8ae4cc95352128579afc13685c5489cd44da8e721fc9b0f2ad17e1bd36a3929353ecbf22a0c651ce47a9b8dabc96a2a26e4a49c9294b4325284cd4d6137093a88d22a7f4cb2deebd))
(br 138
(k 9 14 0x10b4793732d079a8b341ccb2a655d060230c47acc8c92792afc35b2c618f74bd664957e65cdcab1962ac995fc6df32d0a333d7e2ad666487dc6d073f91b4064e85c748e94a0f73eacc83c7532c50ab9c88710ec32aca9b3e328e851aae2accfa98ab3fe831952847cfb4bd863156665d053241cfb1eeb326e839f633cff6588f3fd66a518646cff6599f1d8491f0fe92d2c8fbdc1194ccbdfe21cab2bcff032a1e6e232877fcbd26b325e5399e33cfe29c931fc26a6549b3e36232877fb2df2ad0cb4bd1b89a0e2266bab4a9c1c399fe27e6acb3f8c90ab3f9131068167ab49b864c4c324af3767a8c8f8e6cb4d8ad147130af33d5a26ecf51c96162b456b2c518ff97a4a2fc8f99ea314264c4e369b044ca3a831f4dd46bf8d8bf2ccab28e4b277c8b309b67a8c135678fe62cbd07968a3132bf0feaf166f7a089b30c67a8c51afc25e5e5facea6810cbaabfc518891fd2d83aae02bd)
(br 132
(k 9 16 0x41ccb28e3e2ad038088f32c47a8d9ec32cc207017989bbcd1b67afc6790b80859c2cf70b946b3c3fc46ae4d62951e1fe8d59c066a7c8cb11a8ca3e65a9d0b1f69b91b65b3c9a9666592e81c063aad07ba02949fe8619e65ca494c04808cb4dd297ba55362b49bbce1632c85a9480a16958e8ab0ab2fe6ef3142cb20232def4304facd462527facdee28cad67a3465896a552128c6b47cd71fe5f946b380851ce42ba522e537b39ae852ce9b9ae730a34694232ca364d459e4b4658b9798f4659cc46a15ee9b15a0feab33c9f0aba3afde62fcf723e20e6ecf51c2e4a17241e526b1567999643d13569fc9294628c35acd0a1ad5a8d0d72cc57c4d5a5191313eb335c92afde70b22665a527f830ab4519663255e859bbdc59e4a193256585cbccad6b856a931b7d8cb4a49789b7989b65ae427ca34684f9ac9b64c6e263cccb0faa309b519af250771fe964289b20cc2ad9bb3e6abd)
(k 9 15 0x2cc8d0870f2cf40ab43fcb965a0e20f292e51a1ac8732ca30a344d5615f1328d73412527f93e569722ad0e27cb37b90751a3672bd04cacca7468cf23e59aac8d2827ba94a997218a79ac9ee9956846acc41a0e7fabcab09b32d1f67a8c4d9962527fa356613559a363ef71460f344d65567f8acd548f8d6565ee8d5cc857b251565c87995e10e579861ac939e51967cd55a810733dc9354d66992766795a4dde60b32fea699a0a943cc8d25e898e69959ca58a25eb3166ad10f5997ea319e3fb2c518994d503371414d43f92a5fbcd12ab12315f0b4291f2cc5fc2e4a0d63fcbd0b0d723136358fe85c953220e41ccb89d8489947399a8ad28c47d0b358cb2bcbf3fa142fe1725a0ae45796623e89a058a43c67c4d1f28e0e3274acbd4615e59a14428b34bcd459b160e0d667a8c9aacd97295ecb4525192654a2658a2943cccf8cab449d4a628e6999b8952fcf341d5613257b16520b279aac2fcb341ccb7f956990f355852b2dfe28ccb94932bd071949074cb16431d0ff2ae3e3ccab809131fe55c045399f1d1727b87dc6cb2cdd25678b333c6199f37166ab19e8fae6032d568cf18655a024a489c6d9e287292b71b3fdef251968d92925e92ae412e9b49d2a92c6d9e45d1b0cb8dc7d257b92919e6589b2cc28cc659c7e5e92ae4ab80cb57af9))))))
(br 87
(br 66
(br 98
(k 8 11 0x83ac48393694af44a56246d92f520e41c2f5371335c8395389b2636ed23223d9294c049484a61b075884bc1d294057a4a44d55a5ec059223c3ca04bd17a24cc947c945e8f744d5a2f51364c6df3151925e8b12f61a25249ac45657b0d226878636b84d9271364bb637211f2768ed64840be440bb42268bd661abd2327cb255a2c4bd3d421d0224229eb2975e90330c9358c348688b99481498b15392f22eb147bb60e0c92f51713113649135ea6c3d47b6490d3e57a325625306b839ae478b113d44deac9508f92f4c94d98c4354225df61f2b1478751ee5892c7b53b0c0eac97a867c4df241cada6efb76a4e3739)
(br 118
(k 8 14 0x2727cac48d8419673983af44042c8f3079cab49ca4a35d138d88d91f3983b243ed138d85eca60e10f079c88dcdcfb0b149947076491b264c91932904f9ae64c6c9235cbf324ae2f49f324cb2114e21a4060ebd519862f5061ff2564ce6867f19e25a9ca04ff1ae80afd3224b410a3211ee7fa0286ce4408fb8dcb57a4e47d921808812531589cbc272a1d1502478486a6a1d15ff251f626af9486271b64a6c2f45e9e4c9a0847c949bc051146e5a24a2f499a1c351b90853d0c41cdc51c1cd713b0b28726f17528655e9254b532b324a50d254ddeac99cc2c32a529ba3649426d931b9088b18ca3146b3089ab4b13e8a352d042ce5e83831b0d5a4f86964d4e2a0c6c310e519eec92a67d93626f0d25eff59a64478c93eac44194e1bc6b59828bfca9a3c8123a967319)
(br 122
(k 8 12 0x75146c919ea51099e9231925cd0529969090eb2986ac41732d0995cc850da08f71f4849925ccf495c362254d3f21b2b949fc499f20798685d1e59eb98888ad748a8b980a532d1423cc35321728793d8993d84a5acf4049ca229492f46ebf1564a6c5c85cc451b848c906319612b13e91b4e61a41c4e51b5291b64bdccf192528b983c04808b951c5cc04abca60e3e5298dac65b352ba173114a48899e94b267a8683264a83a1b4127b114a62a2375d0c9928b94a62227cc924e373d848a50b9a0a52992c49491e9b88f928b923e0e28624eb7298db265b0b)
(k 9 15 0x511f288a373d11e8dcb49e91ec917e598a08f9a9a772541d1e4dd3b17e59cbd077f8f98dc6492a6e89c2c33c3591ec928a24d1e7face0221d010f2889f27526acf06b2cc9da468f80842e7ad767b26120f309212a50fb41e131109330ccf9a8529ef37276ff1272f46e32f926a3de3211f1930283cd497d144bcd64dbfe024f52f44c9dc649ba270b2268391e44e3625f233de6f3584b262aad0c93fe2a42c20e65519fe2c491a8d73351723fcb983828d92b9166ff92c848584e6daa341e52192a312e1fd47350832cc6b51c2ca190f97864d0e4a9b5ccb47fc56021470119e167649ad468dc4c1f4d71ae809ad6307087a7292a8d1b898329728313780a2aa3839ae22680994c9147839ee146b980a532d10343cff1954e7bc96867f0a38986b20cad1294dd4735a1a3614ea31ac830a71ad46b335e4b0b1064b60233c35c05921010d71364cd46486b44d032d569158d92d1fe2ccd7409441ae162e4d767b264a9b84af43dd0133e123c9452e4691727588867cd5197c8589ee832027b99f4319e33e867f132564999693b33c809ae99908b335c8b99e83286730b11146d4e41d1b8a9212fe161334346def19528f744c1ef5389a8c5182fd466384c9429e7284c6c848a72121fe72a394858946711467f29e2b070b34f8f74054610690a9c41a7c2b3214e562283398088394a8ce241c6194632a9c51a0c9aa8280a532d10794c84329354a65b093fd0c202bf928809ee90d04679ef2da18f78da6c8da0e3ca5241c2fe4b014a65a51d1b41e4240c35acc35a8c652829a8757f94a839cc2d7b0d))))
(br 132
(k 9 14 0x2229b42c51a0e52d1557622b11291aef92c51e4a4f95193d88a541f62a4743ece5254785997ea31ea92a5a2ce3a8f858bf0fa5fa8c3d50d40586495928f3f823d931511e55cb47da0e5991f1d0b351a0f0d38853c745f91b4951e8386140e867f1ee3dccf51867c74e3190832fcb35188bbd455a2f1d47c2cdaa511350cfe216272f514564c953681085a95399689cc2cca7d10b25b43b0896d0e4a950456267ace525859366d1ee67a2a40c3590653ce49ca4b153f93916725859e546bd0cf4063a2961a21c819d4cf2f64a19f1d2f4226bd7b8bd5389767a03350f742d7a9517a7b89aa7a40e16bd538c980c9433e8a868bd324f913c80a1703928649669b23c4f17a979a9d4f2444859ee1d526528f761892a059f350ea7f8758581e4eb01618fb20d9f1d03da3c638099e0b30c68f80cec44e167522624daecf92b244352512d4ad0c7ba2644d3e1ef4335d2b353f8679357bcb44959ec94d889cd44d90622dae22c8359c9616bd3090b444f92f483a3285b243ecfe5993741cfb2cd023ec9ac1e3a42e224d426d032d5e8ff46c8c9372f1f641ea64963623c811966ea31f69bbdc8591b2066b13649843a87d87f47cd5862266ba6a7f2270b5e8d741d3723c8387f9b91f352270b19e46d2f23cea9b649e62aad)
(br 138
(k 9 15 0x14b2514a64c1c58992272f911ec95297aa308f4354a5e8bf325da990fb4bd1b41d92ad1394453223697a72a8a65da4a8811014ae723ed01a8a657a1027faf55a9b0889334914658ce60e29459a664a2649ca94ad8692922441e82888b39ca6446d294dd462fd132cd324dd1ec97ac2c2c4648599f6729976859a646b9931b21b071323b5672504cacddb39528c956c6424b194e54a14252c95f264843672a5163292f4c9839392f4c909b6790eb68ff5e8ff27297a1d4af956b144ad0b52885bb48ca16a50fe85af423aa52f4c99c864ce512c512a2cc9343449aad4a106ff324ab5e9c60e162ed1f2285923e50758b1494a32495f2951f2389494660e24c58b0c3b65e58c1e7217e64c2c2acb37cb15199290142e22a547855bb476ac476a547c992065324e3012730d9a88b8ed43accc9858711db391db258ca94254ae27220e167d2555641d254a4859373907ace536c940af54620eed1139a9db391ee516022cc51c354a25e9dacddb1920e1d67225e9d9a6322572f123519ef371eeff80b255a6109f4c899859254449c946b12328592f1f53699768f94444d51e2471d4cbb52a4344e61aa321a1470d83cd443506598b34c8b32730d51c2d7a3248ebe4869932513917447c35628e9925ec1d8a4451d0b33a8fb314b340cd419e9b4d4c59b9fec918a7d89b3144d8879a9a462c75020fec90fec313543b151e30c9d91997acc599363f94e62cdca5bedfef90619666e3ec61993079a90744e1611e6bc94979f7134d897d4d378cbb4769f24c83fd234bb150b20e28ca744e73355ec355a79)
(k 8 11 0x9a90b51ae4990809db432730b4cbd47c9322e5112170323c9976a5483a4a147359c881d0c28d726bc2dda7caf45ea061322cd7b0d7b85e8bd9ac359e21a33d73113e4c90c9a2c746499f3580ab4448bd868894992a2024e61ab10b19cbb51e204c9083d657b0d56b1442d7a17b0d62851ac4809369918a475254e5464caf5ea17a222ab4aa8c1d6068c8d744d43859034da65da1daa12946297a2f4c57a8a5055d654ac586c1c295255e885ce519868a11398ca949521e9ca026bc95da2945c8f2bd7aa8c4957a4050b86887a5c9b7a90b25c1373797a225150da187fa6e4b0376a64db21))))
(br 81
(br 138
(br 94
(k 9 14 0x2048dc7c4e52f9ba0c9c93747e3621f2546cf2a728e1eac98d832502552965ebf11f399093d6362829d855a39e61acb2721068197844d3740b3d924a46589bc059e2957f2d15a41a84529422fc7ab3d02c9309374a44c95b1b17e4065a8107f398bf1eacf40a84da1ee84a6e86c7c64864c2484992f540cbc569925fc6ebe9b236193458f91b7d9394a4c91568d9e60e32c2b4fe87c1d2923e8991fad845a36851560e41c83154839f4f33986842ce49bb260225e64ab40ff0744cfb3913e5243fab70d4de5a205925511332c954fa5e5f83ec4d9e26f1b27225f3756c4c5fc1cfe7913e979013257e32c4becf132364048397cdd9e4dc9cc4d0714483b24fe8584cd45f887993298991f0cf9ba0c7bacc7aa0251ca57c992bf9291f3ec0a3984e2f94f8cf1fd92bf8d8949323c8cf1fd92f54041e53294c359727125878b34f8569929b2128344d9e26294a1a1923ccc5db0728e4f8a564c957f0b)
(br 86
(k 9 14 0x3ca3f359c91f4dca9cbe3301097c4cd79ac2446e3e46c2ecbe2612f4191e5d10b359bbe42adf68387f26a202b120e8fa5eed8cd8d1e1fd4e4049ac1cfb23e47e32a7438a726a294b13e6328f11d4d60246df253b3c80a1245d4e4e5f61e49cbeca77c9fe6ec30409ac4e51930bb53e03cc7d0f43883d4d3e810634f8ed4d50e4de0f0d0c218d0a2229aa1cf28f58acc9a88ca1d2f10e7f232cf7c91f137589fc8487f4651f7ca7c4d6124d5197cb3e360cf8487f27c84b3cf33506b9aa1233e32a527233e32ed0fe4dd3b8c84fcec27cf2cf9abe61acb09f5991f6789b2cd07a9892a1c4d49343cbc4e5ae21d967f07f2c626ea6577c8654d47f196419365784b3e6e42501272fb20219c794260f530fe41e0242c31a4c9c9fe127b9250f2f9063abc24f767cdd1e09f1fd973b0d74f9091b485478fb35ca8a6acb3f98c4f8d747884b5cff1711f26ad70fecb44e1247d137cb3e36c9)
(k 9 15 0x2fc2232742d660ff1d27d7e992223e511196889e64e85ac40aa85936b313e80afd3213699216b364888acc8db5c4ca5217592cb21e41d930b58a141e4d75f84fafd321138793e41accd708f4188f49d3ecb5884661e4f885a329f5fa644bd0798a8a26e524b485a2cf759b249c90d8790b20e7ca4ecb4f9ae44c26acb8dcc5922374108f6493f538cac50aed09ea3b113e48ea648e8ba262a49549b4c9254442a9372f67b2409795d0b316489f324cf4ed1e20cd73265242d2544556ed5fa5446c1c476a1a1fc651e46d0d4f87da1b2711e9b8b89bc7c8f2330d43b2c4e4da7a86b1371f23e9ba3c899964dd067d849194e61acf588678fa2accf47c6420337479177d9fd8610a192858b9326f28a4261a05541c3493a16818ba7c769ee47d2f9b87bcb47d1626d3b50205532a7c56d1f9c953495ef0f86a1c93a8224e8fdae6a1f46d3b65e21a80c9cf7a990f8590926c2ac9cf742e2e3b43b64b0b086849c476956768f59847902cf27655a248da5e1ac7f9d9562370946454d1ec96787d1ec7f4c9b47ca22464f923688a25ae4ec3b692cf4f88925a4ee7a8f649844067621741405323b6323dd1b648832024fcd446e764d59ec984a157ea5)))
(br 132
(br 94
(k 9 16 0x12f10abf0653c89f3e90f1969f42ac46590f10b2f598855fbdc1f4b3a6e8565897a157ecf0de4f97e1ac47d2f4b93eb306192afdee4d441a1447e8a43e6aad5888e9253d6728095b3f10d4960256c7c4e525a9939496523d6361e49c9548586c3c3cd0142afd4e0a78fa26ad2264de1a8508329e72f517e106ad9b85150d41ce627350bf4dd0a0d64dd066da8c959e8d25e8f92524a855f880944a143c6f06324b2379afdee0de87cd4f5588952028510b251e68d53837a048d869868c91eb614e5029712d325023e91a7312d528a17a873929b44b50d528f34e5ea2b5399a8a132446cd64a6109ba051a928732be8126e8baa680a525796879cf441ca444d2386a6f019a8afa047323e928591ae6a5764a159e9b145408f536880a04c9428679ee94c4c9cc7c8fc749c9020f99c93744de73d59529428cf52c3464853c7c64ca672f5af88194b0d236798f34045f9968fb265e11350ca51f9cbd49b9eea2829cb28d073949eea1368f73cc96a227b1b2032d494192cb4fc7c495ee4b52580cbc434f55892d4963e495eef90ca2b52a9292580c748088d21442c94a1aca8e64ca68615b130b156d2c8d9cc3ea1a3dd0d56a5c89901869014a6873911341d5a41c67c4e729298441d5a9290d21aad4b886bdc89b3e72791e64361e32d371069ec4d9e44c92cdc92a2f0d7b91b32caf93e29e1e41c4d0758883c3cc994897c4c50d4b65c3c87c1e02859a9fc7989f13641b3c89a3ea59c9018e93950c4dde633e73139a8aec6ca1a269ba3f397a8102a759c3c59c7c404c9308f327d013250abf10354d42b389f8f8a726c839bb3e4b0b)
(k 9 14 0x478ff1761937598bf5589ba3679afc44aae164dc818ff45206bf16640d7ef32ae0209bd5d1ec323e8d88da4a8d2249e2ae06bf678b317e9f24b1d24c9ca4aa189fbcd438e897184859ac0422e79995663cd864ecf35fbdc1c65a3ce3223e79acc38b2c9e27cf31b4cab119645c8cc8d1b3cc4659739589571967993d0326a850859ac957ecf86a9430c8d538b3326161e685185ee1868f2ac558d64788f59cd442a06c980846a9c429194d502cb035d1a4795c47a0cc223c2b91f3d42b259e13b45cc2f740465b3ca281fcca615291723e91d0d1942ac4528a59e8a508718e868558be446853b0dee22ef72368ba8e32def5722e43a9d620ca3087b3f94f0f808a732c9c81ad1a31c6d0ab167cd61a196632ac1027923e8d61a9d0b11a27ccb9d92f2cde655c045391e1073724a80a3d9226e831fd96cf8eab4444508cb4b1e447a36196226158849aacbf14e79a02c30ba1fcda18d7ec94a879b0c6b986a12e42024ee52b99689b1370b4d4b30fe49ae67ac921a9e89da525d3f89f404d719e832027913e879ae809949eb266a3ccb320e16b1429351933d11f7ca6b2d23e4d65a1865fcb467a026d328852872d1b5927f1173cc9ab3e5a2c4cf64a6c1b4ca1e667a146d6485f957594d65b0b5290f3cd0111779a9c48d9e808cf35c9fc06964f5294050abf1ee4a54eb311e24a3990b01252f72469289fa165ecf5f84a6229cbdd66c90e28892e51479c44c20a7a5c44aa40453966f320c6787323d66c911f96a6a54d0d46e7ad742ac51af5))
(br 66
(br 118
(k 9 14 0x4f99e9494a405294c94521683a3d2964afc42d127c86b8c88f6486b13c654cacc1079aa86b332e8a20e8cc3cc935c6ba0c59c0480b2d1e1f223d92cb35e36b111b4f883ca61e28b25648baca602bd0619672587a026490f17b012027da5e40503a1b2652132bf0995f9669f35c4fa02cb17e618795e8809aebf2021e68ebd4cc961a30c9f35c858bd30df6c98dc8441dae3dd0746c3f9174f91b3dc7967c359646c22f1b7da0e47c8f8091f23c7f11b32a7e1acb58883879a1a3ca721a8c853c3519af86321e0ead1f665a0ec9618f54954121ea722e4591724b0f7bd1440cfb41cf564ca48b8631be3e2c4a52344951a999f8859333f43d160a7a1ab70f07318c83264ca9f7bc3483a2e8f8a9ac65a0a78cced0b458a71926d20dee8f59859c3d0342d0112529e1e85a031f25249637072be4d60e1752ea718dd0d277c85120c654c86793ecb3cc357b39)
(br 122
(k 8 11 0xf786853a3652b31294053252afc46c79ca67a50479ca61a2651ab104cbdc5067ab187858cf5e680ae41fd4a6491a404265130b14127d3264bdc2651aa75988121a99216809eea510b9eb2573390c97b99e47c6f19252a24528734a48f64bdd6629480a6529129858a0c2c83cd602c95f885a645290b4cc3c12e37accbf4cc04166898f887d05ee8588593231d05294d602c95c90f27c8f11ecf08bbe67a236f98f9073ccc994a164f08fcd459c2eb23ce524a479c7c8fc05f265252648c940464c7e6a44d0f47e4e35c87b2cfe404f385d05632d)
(k 9 16 0x2e4478c947d9659c044a51b6782e63eb123ecf9689b972f71633de524fd733517210734ca415deec91921967eb99ac849c8b1192bf23e89b3e6e25e878fe5f91350d9f6d94826e1e8fa5c939bc9aaa69091f649fc59c92c7cfe494d6bf5ccb602bd13f809ee2168fa24f7598cf6191922c839966bc6c7b8fe85a334158879ac4cf17e5cc2c7b162276bf858b32fc59c3c5fa7def419090135c27d127bacc659e6c30f38589f232f37b850d1342d07116789980afc224b9173391e7191966b91979be49e1fd0ba0ac65a3e50b11130bdc3e597011f2cf26a3c8309a47932e3219667d5c98995f245c635cac42e502888cf5285399f1114ef99e84694b3b33e021ee8fa3233e177d1f28d1f2a0a94388a79d8792e4c615c631950e3de2e67cd56339569290617ca52f71964cab226e8332df294b3c196679e6b22b50f5ca5249c2e6e243d232eb4798d0df2b1067be4b9929e65b452be49917e3fae597010b9308658a39ef435393e419e759071879e6b9589253cc92ae44964e3de87598090143d0794c8442c85917afcf4ac93f5cca54e0f9afcf489ca5ee206a71fc4c8ae3fbde022028fa824fe5247d1b7c9ef4307d2e5661fc9f659072742c27cfa4b4795ccd5620fa404f957ce2cb252266029b0923e4e2154f242d32afa9c26459968f222ef94a494a2f594d42ca94ae8367ce57b0d)))
(k 9 13 0x65bdccf0cb33e6ab18692509f868c95cb2c3ccfe47b0cab21acf80ab49a9ee4d5624d53967886bdc86b3df2bd24a2fd321113ed1465588655c9031111cd2740d7eab2162072564ae52a47c81a4e40e86172bf85c957aed17e504f90f980d2ca09f3275887cc04ed21680a4e39966c910f659f280969196f9388d740532b1468ed1ee1fe022659e54ddabf11764ae52af5080a64398caa0ac44ca544057e5390129d628d7a8bf10121a9f65ac46594e13f0d5f8bf55a3420685a22bf55a55da1e6a71e6f71e6cf2c4654948f82ce1e79c7d624e450d3565c3dee1e69cc359ef511b4953e29e1e23e7dc6d9247ccb9cbb57a264ab2522663a2651d52899132b992af488901928b30ca26d0ba0ac672272b18c90b1e6f733d014c880a6519107415cc34404c94c8b1234648cb2fe4e43c89b2501a1a64ca2fcab4a867c44859f686ce48da731917e9952886a946b89980afc80b0c2849987a02bd92bb43b52a4c8cf1fd4a29d1a234a55984abb494a34494d2a510193a657e07f7ba957247d2911b0feb987bdccf11b87bb452897195322651b015ebd4db21))))
(br 132
(k 9 13 0x7f61840447996a74ab0e3a226f3044e6af367ae47b883a86f358b0c22f357b8f75cb2e1aa508da0e41e1ab14281ef0d61a944b53d52ae435cf39689f35d073ce1ab138813c9552b0c45cab33d4ab91e6186839e68586ac4fe102648a752ae44b50d79ac5360d744d9eb11292c60e23de623f0f88886c4d9eb90ee22eb3ac51e445073cd4ec320253853bcc4066b0742acd1af50d73f886a6a8d5392f1fc2ab3c6ba0e14e793dce429cfe4bccf4d925e61ea81273352a6a11e69f12f799013cc67b26268f864a1c95b0850a1e729b65879a9c598cb3f8b332e1b4319e435e633d1f14a91c35969b22644d4e18dae09f89b3c2ce2686a9c6791386c05e607515e26cf15f43d4e4f9fd962cca7166631fe0f3542af435ccbafa862c5561ae59ac47fc04f71f611a31b2626193138db3e6a29ccf16665c063a2f4cb3245291148d622acff5e9133fc8f64a6c9dc641eeb15991341d5606358992d732c4f871678d764c4e3620eb37fcd62a3dd1f33c9b27b1910132e7b1d115a883abde86f925a19e53d151a47c7ba2b4729523a890125af7a1af46b91f3cd1b4d849a271b2771f48ea28c87face86b117a0f30f658b332e2a48c57d3e87c4e0250c2961ecb7b81ed1b131e621e26bd10a3a875226a5388753cb2d9e45c8996743113679af1b0d7319670758cd61aad)
(br 138
(k 8 12 0x30c2a97a0f7a9955da4e43d672790fa4057af762acc2ad8a3d50d3b56244ca714e855e8324f595ac458bec3d67a7ba9d871b06d3b56223c8f9f7356189b3b56711010ab176c65861322a71958bb5661e459a157a264b1294c9474bd0ab968998e9395ec0430c58932b3879af0d62c1c4654a09da5e998cbb56658494a14679da99186254e69a9424f9fc948f78da1a9b5eb2c8d8a510353a26bd868b1202c91627b8a9cd6270d1137b84bd366324c38993137cc6d9e44444e723caf43e45e9e61a2f4b1226f99cb155606649bdc299ee3dd2619e499c4c989be48f8fe2f4f2498bd2464994af99e8ed4d4937b93924e9926af989c359627c8fce48fc1c6484d8ab39588997ba3c5e8b19a8f7768f92f45ecd4ed65a0f0d276938798f93b8388fce67a465072320aeb19c95483a3e799792f25f1f7bbfd66ad)
(br 66
(br 150
(k 8 12 0x21abd2c4b91923e43e4f341c3486c057a1ac62a3c7a9350d2529fe1a62a0d6250c4da6b2f0c9a1a36f90aa4d8bd3e6362948d286bd2c55b0d3d572cf1da8084db3c7f8684dc0440441926f7242cf52c3422ef7529320ae9b67bd57214a5ebdc0ae5cd657acf0cf24e1af91f21ee234d6bd5cc055acb1da23220e1acb7b90d0f562887d1c5cc7e1b073ec23f0f41dea43cf386883d7dda8f58b0c7b92646447d65623dd1f11f235623cdef0d06b1d8cb3ce6a408f72c46b5cc057a24c5c91b01132f71e64366a434f746ac5ea46458a0458a3dda41c87a2683bd4979ee47c045897a83c358ab3)
(k 9 16 0x44c671e5630b3408ae7fbdd1b089a9e362b602c512b8099e30cb38f98a11b0133c59ac47f9621e659a34638f93567af46788fc1d66c53c8ad19ebd0e229d1ab1315161725e87cb3cbd62c4c1728f17c468e262a9d86b18d859be41c566b11722e596077a1a9c308eacb20d86a513611aa7618569728d1e69b1727f65893d7c813fc0c31fafcd566bd1f25897a29d862c4bd59b15ef0d10d10d7ba9d8631447a527ba344c91a628997bc35661933d0cf3c9ee4c94b0d25243e7a8092b4f50d7ba3572f50cf13d8db2d5a538ff5987fab441c33c7e5218b1f22e1a7facd0e4341070d67996ad18646d8aa73c88c88d31519459011ff192aacc4660e41cfb10d21b07af97ca78db0d622f47d94ec30ad8c8bd2be41ab61acb22e54c8f8889b4d4c5868628fa314992ad4e32b37bbb420e7f8675ccd57a31446ac4b306291aa761853b0d631b059ac43fa967a246b10f2b333c67b2caf92b5b6b2f746ae5ea222b332c3dd8a8cbfc1929b3157a5883fd4f2b3ed871b768539da678a732deea50ed4cacc35e4e3de8679a0e30e36b113241d1b3cd621e6b14a51a33c8f99f1b196465e6f752ae40d6b9a39fe29ccf46c7928a52bde863dced938f73cc539731b4daf43b54e049a9d3229d7b411172983b161b21))
(k 8 12 0x6788d2c4468b37b99e58cd61aad196569563eccb8d8ad32c65bdc56b3c658cf56cd61abd0c35890744488936cb5c8fb12b1117a1c52b0755bb4839da4c84ca3566067cd4ed9ca35723cd0726562f521a1177aa02c333d1e3d4cf35d321ef0120286c1d661ae2c4997a8994e5da23447ac49980c1d5632464b3c9aaac5651a4c45596667d656244ccf2cd7b0d56b1432c96a657a6283cd863cd7271272678cf5cb2c7b99e286f761a64294e2c58685592f59a648da1acb7685e8a562c1c5394a5991b5ebcc5297acb17a1fd4a4a479a1f1146ae45987bace4e2f4b92acb3a1a65ea2c42ccab8ea6429c48d9679b3d321c46b83a8758ea9cd783a658b0d0e22c43faf5e62f5960a71ee53c3d1ab91e6b18883dd01598a758a3453962bd21a8db1532f5047d8aa718aab4c84e61abd65bb4f321)))))))))
(br 123
(br 78
(br 101
(br 138
(k 9 14 0x48b24889da24592931017a8a348a644ec8c94f533986b27664c5d4645c8593d263a525192a3c2c80a324ed4574cad06a51da4c9923b4465da9932626518648678ff2976c4c88932465daff0fe14275889930949ab424e7f7a86313643cac369ea4047f47d4ce622e4a5ea272a91d292c9e77731ea5292b3993b4aec616c7f14abfa9c2d0613531a6c0cc76992635fa2e26295090372fd147f8672f8f52957f2109945d7e6d02fd147d898518490116528d1dea7f4988099256c7c3261245d4a8f13932612424da7f13b5293b849ea89b3d46b1212489ea27685d9c809eb2b292244a5b089ca02ff4266a22ea7859098cd4ce626aa70fe9717e2466a246328b11631a6e2626c6790e911399a836a1d930913976bd421c8b4d885b251e38a9546bd1325e8ed0ed67a462633c39ac4bd8490b7f875264b12f44c962a91325897a4b52b4e5db0b7a91945c549354454193a3243c7fce54785a3c93952859474d632cf52acc9c9193b68e466820753faa527466522534740453d16a58cf1fea7399a9294951f464f50758ca830d8d8bf17f27237190cf88a42a923e33c759a875939fdf6c3)
(br 122
(k 9 13 0x2368bb0cbd09911b11548889da992357223c7f26b0f44cc35ea5caf97a8b9094e487cb6e221a859ff39769393a511272a0a6c9ca22a91fe2361e244835f83bd0ce923487aa47b7125a11b7fa6d0b9cbb6d212b2671721b0f4bae484a2ebf21e24f015fa8c8da2ec3ada942728d2a62685849e730d2731117b0907586a13859789acad171394a61a84a23271464e5db0b4792928b114ac4e51a54c4c1ce730b7f8b11499caf4223354b56244532a925e1872fac9218884ba272122695ce66a8d02f4999cc952b4b4e70b87acc4a6124a52125290c4c1d4ca49cf250e4311a38e942c96a530d05986c865644513216bd2264acbd4a493a56ed868a585a22b92264a5354464e4d513468939cc2b8a533a8e16b39c850e5ec32cc9690b8494390ac48490d9ca42bd272273434357a525095894928695ce567350b12e4b3a1c461ecf)
(br 118
(k 8 13 0x3fe73252262f58622286d1572971112232d48519a38a0c352d485199587fa2e6708786887858ff8ca2e8311e5a61a145197f946bd1179289328c832361a4ad171de32b930e72a51398c93992888d0e8a47d8626b454851f8980b67511b25a1a320e72585ce451e1695c85feb3232232c324a74c9e2230c95a945297249d873914a6188bce52b5c99345868c90e9928a5a4e91172c9065a1936ad948ad88d142ce5664c8626cf)
(br 134
(k 9 13 0x99212c91134daf49a888993452133553875515355eb0c4ad924690ab90bd4784cd143ba462611eb1122bd8482f85ea361e8511e23d1b2521293a1e5152722273479d5721e65f28a750eb1f29656686212752366b0f1114d68a48891978a1d653587a9d8642428f5d94909486ca8521616c48a1273a1c9430caa3e9221d4bd84cd4505113a8a1c45320e648d0d7b457facc1472a8ad2c4bdaca6c1399aac4753f9f6262f4a3ca51123243d521547d9ccd49c92f909434e64a17a46ce66b59618908bd2365285111969214e51b255c8c91e664cec9dc947989c9fe764eeb64e6a64bd3babcd6122334724e8c91b59136619193a9e6232c32e68e232f3acaf410663508f225d398c8ad0ad40bcc8ba273984cd43ccad899191e6996183c9d5731126a3ea12272889d572c9a2b3c236cf4ec29e86ff9c92d4d6120836797f6908367a8e4e087a8e7693cb40eea39d8cf93861a9dff390c94e64e9290f277179692745e6b09ad8a1a6b0949c9093943cf3968acc85394688328d0949d92cf2821473b49e5a55d0f0779da8e721e65661f2d152c984d6c1ed4e1071722e5f1064da2d2e26d357f8a1a6d358494b4d49ab264f6997879c84a1c3c908bd42e72ff25a90a732713779887d955945e86117adbcc55cea87d0e6b098c8e911f3925c88cb44b9063292d84cd4565393a4ca1dc5fa0d93270619065f16e7243c4bbcc87a2e95ae65a9b1466181ce5759445724ecf31063bc5ccf117b39171164a348da5616679c7c49c6c88c9c9c9e71722e5fcacea46d2b4588bd0d2b87c668aa5)
(k 8 11 0x1092ce4d566cf028a9b67c4c59bfc7fa268590f4ac95a2e26d03393ce32a59284da4e8ca9450c45e869b5282951f273fd672504bb0cff59919484ada333952cd6020b34292a811e6a2d64c911628e764e63243d2f45d3659616a51867989b133879e70b5290b2170f12f4dbcd9e0f397c64a1a530b59c946781ad4ac91670119e59bcd0a56c2ce8654ccf99c6467c4e72136a521e285e6cf061c3e92b392cd612bd)))))
(br 97
(br 121
(k 8 13 0x59be44d94e59c24538fe45d3622e6b2268bace8a1acb347e5a14e59cd42cd399ac4c5f94e215034d87b59c961204dd65278f967254d602bd27296a6a2fd662273514b250b32fca78c829cbf258debd232a592d15f2c516611f3f94ea308bcd484cbcb353d2cd62cc84a721acb317e5a2ce5e28c53967458fd6cf62b6a78d828af9294bf132cd1651c7f1355067296d6c4b952146a19c87f17a3d40e4a20496be496af50a444bd3e58a4e5252431905b9b92e4fcde0e47b2fcb54b590294de4396c52a8e7218a5298503214294de8b19e52912a396d3c96a5250e5e51e4a1bd170a7accbd4a44d430ff5b9ac24888b22ce824692d2fd174bc9691b3584888a343ad05720dea533c8fa5e3224a8dd051910b2d7cd15370d)
(br 141
(k 7 14 0x1ea8698b390f645c3c0faed3150a4cb2440d2645ab43b4ad678f522aad579461da7ace42bd3276b24befb089933151330d4888b9154cc3592bf2b6a187cd0c4b878c90910eac98696d3226a0c70da2be446593155183796d5a0c543593033da9c8c9ea4661a7c89199e17cbd2e4a733e8a45cfe850fea39c867bb50d11347df276c552222c7ac5e1e206ed0a192a1a969138abe55a9b)
(k 9 14 0x599f6c50b381c54245664e52128264d15f70d21e4e5f6f521a2ce1e2ce0221a818fe3e4a1c36b73929681c04d621e80a9c43501a198a8caccf644cbf045647015facd172515e2b6af9c89cd6c7f8f84351564d6d4e22d015f88ac953921e19f3514a7cab63fa2d179cc4c9c897c550d80c0d361dac914b0126a52903769ea18d192849b8ace5f6a318a0fe62b257e314435334353862c05661ea2cd8a8ac0462b248b90e22b013245994f394c89922a64c5d475b35891b3c528fe152f57fc4c314f54c90367acc3d53344cce435924545158a7a9238aa6602bf458294f5152c5808c564c4c2bccf89a0c648c9ad862a1ac99fa06a705498aaf80a1e2731343d9eb33d84e6268343c9183fc06067b10345602a34d8b927e7f166cf2322cd3f7a97c76a2a8b87f4e59e33c7f28b2f3d5322bc59b3cf68326a2668a133456287b26aa38ac044854514aa31ee1a1eca38ab25f711115539252bd6626a8c98a465db23227152260ff4ba1be4b335891909a1a9c8698a3147f358f94e467c44bf130c589c0c9a92340e325498a1257c9da4954588c4d9eb33d8369f21fe628ff153e4d63b421e879a9db15272f92fc4cb345867c94948b39ac051124a28e2af93b43b5093e49aa527cce5114587f33e2f13097c365221e222732576851c95f3034d93525233e6a252cf97c3428e6a2a6a7c4d3794c5433e8a0876493345628cf8ac442e6222874594923107152cc8aa32cf9cbb5f6ad)))
(br 89
(br 121
(k 8 13 0x23ccf4dc249285b1954a22e2449b296274514b2d7c9352e4a51199ac4e0210a9b2944dcd418cda5290b5c93551d2f2066d4dc9612bd1013e4b6404f9a289ac052214a808a57cce488cb42654a0b6a57484c93e7d0f61ed3ea57cd1626c5042d325897a46c948c91aa59c84b12b7c86b88a34504258b65f3e6571908d3b85b4788d4ba6e8a24a62a6b3912543cee4bcb44b6222827ca44a0ae64a2458a43c7d09f9ca466a3d1112d8afbe511468adc7d0f33cbf17a87a5d362449c9f2a56289c8fa4d9e433ce242be66b45898750e243d0a51e4a48a3494aa42e57b1905ba187b22e32a5046a4416eb6a5a7881116ada9691296273505b6792e478f91d497c946797f352ba6e130d)
(br 116
(k 9 14 0x9b3ec948bd62812e4abd8ccac7c88aa8d454089f2b53227d7a1f71522af9489190a2be65685c349e92ba2c545051795959506172552c9c21695a64bd9089cc6495c85da121859d44850a5524416c8326e4285a56a586858ce50f02dd0cbd9ca943b672919283d9370323224b195f841c3494c96872ba2bfc4e5457f88d2f61e6792117a62cb4264ab25253152429683d9065592bb476888a52cf4090f27cad4c887a04769ed7b455784650249c54137458689b8abe44b62a19e9ba2bb5222832127249e8a506430d06546449d068a45c8cb3c32af6732528ea2a731552c4c0e64da5f1521725588938cf85c56222272d05168e87a6e4619c9f43c1cee34785c957b09296524b3c953614588b15270ff2fa6eb621f4b0a49de1e9ba1890a974704dd0e4a96c3c287415ea533989894c5454a5f1125b1728e9cc4df643d0d1daa92832717ac59591549d2b17a8ac95291257699e19c6d24b0f246a35e8a394ce616f5)
(br 136
(k 8 14 0x119136b922b2724b0907328b274682fa6490a527b5488d23c45a644c9ed8a4e45cc3c4556246c0536f51099284d919529727509ba2ab61a07b26d5f4580c0c5291a25cabc04674d9391ff011d5160cf62ce43e68b012d90118b3904fb1672234c5a59ac52a2d324241d55e40d9f4511681c8433ca53a98a3fc3a91b457ace452ced38a3252d8a9f14aa298a515eb013d9454d4a931462862a126d3d8c52dabc2d96216d9e9b5689f13e46467cd55e529ec8b15e5f99e9b51c4c26546146ed097a3cea76d157225aa2bb49a98a52a4233e8a7b0634fa8e2618c9b2a6120ce47c8ca2cbc9a87b90a7c3a932264ce514f648d1f47ce44fa8deafb14644c94bd4434f53a9b46294a76c84434f567a8e7215e3d48d479b45c94a4f881c84ea769251b5ea99a390919ea356884c944567a2669292bd61f0b)
(br 146
(k 9 16 0x4dabc43d36ed02dce5da80822c5badc04c511e9b8abfc3fd1a2930f4048788d2f602a34dbd415f5b9a8b1294cf2b6bd8c848b3c6797e57af45894a6786d0671b4a3475ea3c67ab53709272455470b739145316734b3588d31442c644698b4b3d88ca4e5fa45161ac9318a7b0f93b5329116267a6d5a0c6af0a24c8e2319274e4a546a7c9a8554263217a33c992f6b73945522529ec5fa2c5f95e0ae7b67a6d471324e8b9fe2bc8d31486a128fa584c99ef93b43dabc7c884a3d629b5684cabca549c4bd7a94c26030317a4654a21eed038d3c9657c347694586a6ca29db195c82d9231722f0102da94917cc549a85b245f30d9390d20276c3c910f98689b76d15fe13646c3d157a8ed53cf52bcaebfc404ed7f8ed5cc641f2809cdfec505a4b70dac82da4448d1df2244b0c04f5a0c9d320ed67a44949194c95724e917cabd5b2b15e234754a451af4994894a294917f9574b4aba86a3c84488da96a3c5293ea35c82c43f39a3ca3042a8d3e5262a51e431308f2f42368e999cbfdda14f06d28af672ed091458f64b53976a64a4a1e3b4ada9e1ac4ba1af49ab3d299ca8dea26acf0ad81ca4369222e26d2468e07e738782fe8e9143c9f51af6130b)
(k 8 14 0x232ed1199594f7dc34af115808fb86c9c4062a465da8185150b0d28aed95bfc18b1f8aa021fec521e22e42a99582e483246730d7dbd41494dc3dea4d4f5456024060626a52a12a2c05f6424ed0bd84c54f540c17a7b5785ec653e1193e66a7b678b122af921a7ca64cf28693a3233c9f0851e4d6202493dabe6abdadc4c294af27e1a265ea3d5dafb26a2c467a94bd8a86793f150cf89cd44fa961a76829e812366acf24ebd17a46ca5eb0b9ca8c8a845d5e2b6af1471367ce47fc644dac4859224ad0b7fa272986844d2f67cd42175716d0f9a9d40b6cf9a9154dac6124e448c9c4e66b1309933e26c518a33d361fe9940d2b97c55f223250e52233232332b2330b9cbfca2c4ddaad)))))
(br 95
(k 9 14 0x11549c2c8a852d15157c8ed25285c348b4c884a2a26df2282426b29b52a3e03032021928aa4e161170d091a3d3701818c9136670a5a2a1233dea247474062a8f7dc44869fe8982f62b477a840d7a910cf429f32b4d8f5042c4572cf3e47f9ea6790a0f95794b2b3248ca16914cc55271b1060c936a37154991505ed15f28a9411d49da6d4b2b1233e68a52a2ac9818f51ea14b15122f538a6c3b54a49c8f8aa4df6e91929a9d210b84a7c4dc064a42cfb24e494b909f3264f458dbe489b3c32519859f61f28c91a9f1177cb263632606a586852c2c5c8a589a7cc976842ce9217094fa02a5088a7e16cf7a91309127e8f0b0f585c4427df64a4993b4a585885abc8590b9da9592e922e22e8e3e4a53d48c8a51f5f3134f89556c9da8aaf2951364c6e2aa31f24860208d7cd152d2b228d932186826e2e8ca3d0124214a7ccac4188539a34294cf4790a9ba2c3572136c518af90a52d83e4fea54987f2153633cf951c36260d7254d44954b0b10a74a6a2466327e91c0e4a9b24a9a8928a1c0e5aa528e761f3174dc3612f3)
(k 9 14 0x76be515076b251e1d31323e2b0b14a23e2a28a3b6728ab249194a97915569152951e314f71114a45592e941bec7c891bd56220248a8b031f240d1f1b24a969eaa28318f71387ba57a9b04c962f52267aa3226e4aed9191b10d92c4df213589be47d91e40c85c5d06a513553935515f64d54589bb44190b5391942ce914f1b8989da7c4453941c5df715649153e48da1645ca5a1a3c7a9f28a903809352171564a9c64a02fb2127a9353d5258090345e2a40c2c923137ca6d7aa30b92b4074c262a7aac5470b084c356262895a170d5cbcd06086ae65703085a370d13f093d56242c8ca1a7ad0d7aa30a2ae61a434bd84bcd1e2f48698a8311b5ca4c4561622b0b5690316d0b58a8e2642423d62f50f52861eac53dabca29da5f50b7aae6221625294388915649daaf74812f86d159276abca29dab926b0956a0c8989aa2aad849294444e52188bd446e528c94588bb572937d8569ea46d113a4e6419153d47a8f548af5470b1da888b12f5d21dab94255afb14b17a7b749173a47b568bd1114d61a76ab456a523b48abe4e94668f2b087abd0a17b2909157d1dd2638d849672e945487a728baf547130a1848a2c4c5152d89ba48c935898a323cb7ba42b8c6a192c257a628a528a514565d2b6c264a15284cb51952ac448462ce62625f250ef1384af42f48d92895a3321b28466cabd17b59232f94468ab986bcd36cf)))))
(br 84
(br 118
(k 9 17 0x2ddf683106a311620ca385841adca37dc9c2f85f5b9d244428d9339858bf13988acc17d665453941adc64a8df6f5252568295674174a23131298991625e9cadcad0e289a8df6c3057bd5f6192af898a526e9115e67c4c29d6ef5498f519f13518ada6ea70c63b939252c97abec3250f1d52e5283acd5295062a1dd9f1361c6c26d864462630c95acdea2dce90a35f92b59c2c4d90693c0c4db0c598f65680eab3a3a772119e8acd541748528eb214a4ad88c4e1a44c1930321e8b1de26c312b6791f43ccf61a6e36570fb61886c0d0b08aca50b7aacd6e0f620df6c32468591527c59ce5f6f5889033ecb30a3c55117db0c2ce1617f27819870d7493747d271f65bbd432467a4464a8df6c38d9cc48d157d8b722ae916e20e1b39528a517ea32568b08322a912956e5fbee4e04ad3b41c556e5fbec43e1645494a1b393a6564ad4e12da1c2c5264697bec9790f9c9d32b41acdea8f25645616086a0a90c0e5689adcbf45891a7cbf4d91325241529569d27b22a4652174a6ca189b8f864a8f214542b4c98aca6271b6191526c8b1170308b87a432b1161eb2941487a4282a2e564e52185adc25f194a61e8a92307587cac56c7d246330b217159cab42830f246560ea8b272959b495c3c918c8899ec91a269b21ea3c2c5050e4f5332b90ba566ff1264d90f5990b30c4989729506fb20a416164bc7a8eb397dacd6e30c4e5f66189541536cf5687dadc4b967053d447e0a46e3221f4121f2d888b326cfb9ca9546b9)
(br 122
(br 101
(k 9 14 0x42a64949d417f1b2e43abfed2a512e2cd0a3fd4ac910f589324c48f64885a2a95a0287ac48588f8b87f8a966c9428262858ba3c8dcd442c143797e5c8bf43e364d52cb44be5a2947f972754f622484479fe8dcf52d8287fa373125654e6297a77152631107317ca54788abec53cc452a3e364c4b31329da3dff3d0a5478aca3e372d649b498a52166b19a8aba565655187cc60a43c6512b43e4305222c907b20c8b245fe22cb3276a387d6c32a5a4860a43c911b44562e9da8d932f52c344060a414ea0eb114156e2030520a754c89ca6a6512b15b8dc3eb32d202448eb05528a320a95c850f0993c91532859c860b5d2568084494b1b87cb5620c34c9fc4c9b424a1e7b116a5236948c386a5c368754889ace4ff87acd927d1669aa5246d171ff0f146488b187c366207f9ac35d226ae925e7f92b87acc415fe20a8586cc64211eb320a649633110d648b358a642ce1e9aba65a325114a48da524a5fe1d52986b0c52ae49791e2446d7f90d87ace728d)
(k 9 14 0x8f1324ac9146e5223d1b82adc5893221ae913f1b5fa6c74852ce6225c83da1a36c451b6489f28e455928b13e64c444d5118dba57e0ca47c8c6492d32c4c9688a8925f8da1a1927f479729325a2228a9fd1e25c296a63291e7f2a6488fe8b8690544572835bbec265294161a4352921b0b21e64c6d4e18d1b14a64c34b97d8992348887b45636c9088a7cc98da957ea31467488d888b744513948e94444ca53231d22652988c4dfe4a51186899c44e922291afc4a4ff4362274c4d161fee9273111fe5cc8d36444979d2889fc3293d2362294846c45722645a56e9a9d61b3925e3992f868948e71116f0d3f84fd1b2943546c97d92914a469293ace48f93589c3c3d91624c7f22ea37d87f28c98a2a8b5f93d2350d53b2636c31fe22b29242ff27220ca790c36564b49cc344e61b217d84a51a2654a3ed0b64ce54641482a527b262968c994c2c0858aca505958b941494a430d7dcbc4341d616ff648869d44ad0b3ed2242cfb369468d94ce56e1fe852525c9fe3ecb9216ffae9b442cfb41a0220d05326520f72142dfe7d0f67d8fb3692951a1e8d075908fb0f60db69859217d9d67221626297d2df66d14aa364c36221b451a1e8d26a88bfc9c8a39aa1614a36d653595c35d2b3))
(br 130
(br 86
(k 7 14 0x16918667ca44199731166618c379898b0d975124e455871b09333d6633ccb84850d26b35788b166cb25ea1bec98ab247c6796743a8c344592f7d9962cccf8488b15e3f946fb32e5a8acdc7da2b1b61994244af5b884b3c9359a3c22d6e11f8dc558622d2b5986192659c5596ff09332d2e25afb126c31f679943236c396a6c0df2d49b2d9eb9)
(k 9 16 0x2e4c34ad0119661c3c579fe61a1223e7da36c3196ff426ba6d0b13cd7e658f340d1b2e465bfd6e1e680d748dc5586236c30cb93d759e7d0f35f9096591f3ec93c6d6e236f30fb88a4f0161820d6e89202cf445732d23e2cc7fb2cf38c8b31fecb2363fcb165d06563cc5b8b7599e62c5972b4048d9016592b444cb98c54a390f3ce3e1e665c865628c7d967471672b3ce335d3e8ff10f598b37f92b5ccbc0db2b4050f4788cd5c95c3dfe465095cb2c4797232dff110fb28d3e878cb95c6e7a06d95a02cb2022cc9f40623372571b22223688bed3e878418c2cb9587dadccb44602b9968c30f6b342c51906fb14616f21818fb2432b599872f1871b0fb4193e80c445449a88b9bd65869d9512e496ad228c99a8a0e62f31e620d2b257414b493a3649e0279d44da405465049dd4459cc61e1630f15f51d2f98a76f34044c5628390b2e1aa51fe43480936ff6187f9329b21ec38d8fb30e2257493a232d1871b02657e8329e625053508ba7cb487cc5870d79b1461966166ff3d90d2e61643449906b97d92b16efb2423fe56424b97dacc87a027db0e5e16e5fa94ff2e487b0e362364048386a950925222e1a8db0c948cf4c55d42ae5e62cc3ce6e869fec318659a2c61c6c106b3848b35c986fb88821a3c7312658a1498c4480898ca50d7990143c2ce529ba1b512032d32b0c88887d4521529214ac399870f9892b4850f59bfc8892919f1944467cae664acb387880a567f43e5a2025f1fc8902fa4d0acf90ae5968d))
(br 134
(br 82
(br 101
(k 8 12 0x1ec914b93645b0c3d916b30b4c9d2b7fa1e830ee4788fced173786f67a8c4ae82444446bac998864cc41dd9288b3e4222e9dd062a425159a9a4419394acf323623e96c949890922990c94988f599b43a9e655d215896e83218f3282b48834882fc5e1e90b0d2e1e6c321eb3127598f361b244ca76679e72145830e1f1733c505621dd933b51cbc9c99250e1e4c8abcacc943e2e24c975a4379fe20d7f5728291106619670f3a92b43c54d4355ce68489322e4ec96795124250d478783b91f6326c959ccda1cc6f4d6af311655665e9ac25e719)
(k 9 14 0x11617cff959217dacc4d9f6c3087a1c8f22685b3d66113a0a6cfb618599370320264bee5ea32761069920625a9ca42837dceeb20bf518837dcec3ed8640d0b3ed0622d667511620c419fdf699a0adc136c38789317ea34f8bf30d222fc27d7ea319e43d0ac39a8b725651afc9092226e1ec3a085f2fc499468f64c6c14141c4d6e28d035f841d04909394d64f0b0cf9ca1f130da9a88326a757fa272b5991b2429b06da0ce49120d86e924e3ed134f92746c23ca398bed921070344c20d8642cfb598cf4d9b44199e5b8c9619fc479865b91367a8e7210f0b1f685d1c7da269f29e28df633e270110b5998628e26c99689b0cab316689d1c89a7c8985fa661644cc37da0c8d8731fdf64583bc4c835183ac4cf6c990c4498a5a107319792d9d90909a56d0b41cc41ec835fcec9d91317f3b968bf07b22ccab31328323e636564841a64855756932430c3baccca11e41ac4c564ce420cca44c8364c849882cc36afe175116633c419bd868b9bc6409a999b8c3388bf2ce262dcbf30d064ec8b62cb6b218689ce4ac8cfb6913aecc4a7a265b9172d8884391eb314611e329ec9b20cfebf1664d95b41b0e6af3))
(k 8 12 0xb3196598a367a34197510fb61cfcb333e524455110f59973291fe6196e1fd0f658cb888cb21ec364cc4eb6512f4992f618b32567da0ca70a13ac4d6e1fcb730c7fa1e488fe9965895cbccb59593150af33d0f3a8ff28c2ba451a1d4489fe8d11a4db3d961d4194f643d6628d9e8d6188728c5999709166af075146653da2ac364cd47f9133fd6621e3f974ff618c30cf23d3661c6c0bb314d93116698d043f9175961bcd623ec21d5ab308b56853a6636c3020d227b22d86f364898a6c2aabc2e8fec303fc4d36578349fd872d1f6599134d8c961c8622c5))
(k 7 13 0x79c654b5d2b4505fe30c61936ff8c87f845b0e6e3fd071952a233d1131e6c38889b30c26c8b79a1f1158cb479861b255a3cc93a27111e68f96c048887d1871174911232e917e67b2c51a2227c83748bf659942de124252b2030397a222327d2333d7492742428ea73b65a3c2cd6e8893b65bfc27eba32d199ec6d4a4a408b9bb0cca4251e7fc44479fe2ae7dca48f18659996ff84b255b15)))))
(br 87
(br 138
(br 125
(k 8 11 0x3244791386a9464bd4968fb29106ed132649454dc9dc354a2469da0ddaa314528d0222f0d6488ba0d3776848c4c508ea64c249bbb652ad11e54d4591864a9451ab456a6c7ac2c0faf53db166f111354465a4455a0f67f42dda4ec9aa22768ed294c564cdce62569dadc5ba443d93551cdc76a220f651ab4ed9ad1502445351933b45d1e0b74887f64bb41934f518b74892b1665fd9313a2ab652e914a899114a452b25ea24c56c4cf53c838a4c94c4c95992f53689f2b42b4a5499872714994bd4fe2a2ad15a5e94a89951525eac95185e9272b17a2f58a9f09544cb6414e24466ead1da4354a23d7a4dc94c4d5a62b268a4d52945c3b505504fb3707f618ad4994152547270c95e8eda0a53131498b92b94bd5231b)
(br 89
(k 8 13 0x808f551d6c1325ed6e32109ada3cadbfe032f1379398b1110aa2a121453fd32ed1fead1fe8494542632bd4d8ff62c9408fa2d2c489ed8a2f5370302daf6467c84399e5e9ee6a94816c575ed6c5297b1926d461ec5e9da9b1da869fe26e52ad17e86a52a392849d02f91926294a56cd456ca5d3130a52322fcf522f2747af64a3e49ac35290917cc9c4666a3260282d155a192c51f24665251449a466aad2325fa2ea574cac848bd2530d3b522878bd14a5ea1b1329ef5518a54a423ca3a8e1211e51a457ebd1477fbb64a24a94bd6224a4c93b4c513d4c99e4d62ea51268b91394ab5d30b)
(k 9 19 0x811eaa119f0d07fc657aad057949414a525868bd495feb70cf9493b4d47a99f2940ba4389ea9c899488bd5690d2b4bd17b3528f299583f9222da053f1b0e995906424f527d2b91840a7c4ae52b789852ba48da444c91e295d244d5ac9094bd65621a9914b56ca626b749c2c5f91e0e989c6e3215a41c4d6e8591b11e4199295c2c569d289b1489adc0c52b4a54091f69959fe314b7898b723e127f052b25d2277135bc84479d2569253a45e95a2f4ad64c6e322c4a52f45e95ac9628416ce832a7135bd1417ac5568c9748ed3252b5b8b72565faf51e91458c5202bd1135b97aad18a4052544cff4257a7f1fe3d894c4d6f2116e2ddda2c58a25e9296f2b4e57a256b70a282a32bd56d1420b4544d6e4947fa1b2f226b723c95a6e89c6d7a914dc0c4d8b726e9b9d83a62e8f4344951e2f4ad948c94948bce61b4f24a7a939868a7192832fdd33785864bd414a5ea2d923254e2b5373714a5e886a32a526ef564afe364eca11da5e95b292169dc34949921ad4a5681eb674d8a9d5c9aa534f192809eb6735a057a0b70f264cd57a1ad4b3b13e29435af6a70b86ce43b5295b8a512985ab592e914a7697a4f90d569352fc21632294ad9a9ad931b89a8c05b0ff17adc6d4e444e9137488ada94c564c6d7e294bd4343e58aad12d359fe86a52b7296818c5435172509b9ee8e18c8b9a8ad94ba4869ea4367248845a6b3729d5a29442bb44592653ab4c564c6e26c3)))
(br 132
(k 9 17 0x27633d174ee7245d357496f1325e9dc0c5b8c997bec20611f0b59a964a7dc146493629cbf48d432dd8622c529ece90809163da1502588654354a1163da1592a3246b71d2948e9588812e6229b8985b96264c8c8ba9464a6e4db3c6494ab385816ea18892d4354b390ae9b43daba7d8896ec97dbd42029b81810a4b44a6d0328e15d221461f0b598910fb2cd0b011f6c913e26c4a616b38784dc8c9d9234dc0e0325122244855c91e2166d1e485538f912242c8d360429ae475b26c9a9ea92c2d6739519131f23d41729fa1c96469b08580bed6e2cc26e267d88559a7dd2bd17294903478b77d9131f2954d89b59828e8674937130cf23936fb1f6184fb8089b89ace6a12d529272dd927ca521374f25b5b3a41ad4a4d89b59d0e6b1324e96945648b394c0c948adc4d439a8bd325350e241a02a597bee1a1f25e99e9b14a67c2c358869c54e44d16c314a1ad9e26df303246296cf4a4e2246cf2f5362227533c32af4a192650ca616b392850e4b0319f0b1368c83592932c9616b30a5a193788bee0aad)
(br 72
(br 150
(k 8 13 0x568bf5283e51f2b1d2bf44d1703216478c9294cf0f53b6466791b4354a6b898a52f45e8378d71b52c9c850f95e94b035fa8c22c768a1a961a749ae264351b3a57ec30bd3090a19ef5858f51eacf26486af44b9025cbb6263b44355abd48c8291b4957af981a6c4057a768a58292940505568529235ea0701978c5044adc5bb161aa513252bd48cbb6722f45ea2ea51865654a67c149cbb445dda8294a3b532f58d867b14ed74bec80a1a829da3edea14afb2030310d529da26a94c4c6494a76c2deb395188591942c8e11f0538a947689b42e1a5c84164e8947af45e9da82b164a4d529119529321848cab2c55ea530d0fb42e530512b93be55a324ed0aa4dab4206817688f64b15d2b3)
(k 9 14 0xad40447966bd0ff598a12cdf211f171194ad67015ec9444c8da26a3094a8e2685acd7af51ea42d358c90b26ea1c0c3fe16b392bb4618f5315925e8bd40c4c89376bec3b5f6c34b880c0c45df68324c898c97da8c1ad5b46d4e7db0d4a07a3caf485bb476bd48c91942d272aa940f2bd56b14859d207a812943caf55a42cadbed47351461f7353b6321da99329428559847c9d1b30c9a97a52c4df30d0599f68dbd42cdfe2cd73055e8bd192c5132628a35eacc5641fcc542e72c92074113305b485bcac599f685d0d1bbba961a20661946a72463fe069b04cc6d2e9191b67c4c749924dd239cbec435462166520685bfdd2b376c843e4cf82840b3c6794a1672992c045288cbed9e12995d0d1959c155a26c8f2cc09b67c4d4646df649566f518619f438d897cad6617261236cf7dc157a40c829135ebecc322622e6b22c16d4f1b618831ec41a2c1bce24ad1b649ac95a3777819194bc4c9928cc6ca0a6a8bab7397da948c9352f4a39c84d95a62cac3a8a58098afb978a50f2a0af64a295d2b31d2618b7898bf14ec38d9131371b5ebe61a0a1c6d4ec30a1a961a20c7ca6e4b031179292526e06b30a5242cf13242be6361927d0f993c35211f329748519ac8b1ec74acc284c22850a81a6e4b13067d0e2e46ce98985b9949bc6e4246e0a0b38bab73986beddb45))
(br 66
(br 144
(k 7 11 0x46cbf4ac8685f8dbec7d94750e16434ff0a29ff255eba6563147dbd42169f5094a27d3264bb70ab30809926b18a7b89894a0b2b20a4e61b0b5990d4151b20b0b44d3621a9b90d9c9931117a4e5da3b592e907324d134f9931b7db3c628a3095ca6267dadc4d85b98b397dc44a189f7dc6dea3eca32264e5f71126e7dc6ddb23)
(k 9 14 0x5f8a2cad13458cf21aa541c0c0c98dbe5434787ab257e3b435a947a9db230c935b3e26a30e95691b3a4c51ad923d57e48d1321b5b41b0c568cf132f58585e94f56be6063b48126486af45eae488a525cc8c88894c3cad3d5d2cf89a6c9497a172cf829d24651b3a6564652948c81cbc18acfa2c4602fb17223c7b888316267b17a8f74886a32ad3247ac065e325012b489a1751062c44e92b62644d0b7a926ae20276927465f3250c27698b1107ccacc95eba494a1a828929862243462c45d2ada284de167da7c4c94a5ec0444dd2769eac9048e8a89a04d614a5ec34e930ab5463d4749363dc4c2e64a3e5d32b42e1eb30a5598b37c8b114b252569b89b2ce4af926a8189ac4d461ff0f28d67015e8bd514b317b2516240cb35ec0489a7a46e4a22f3d2f68af9629352529ab3c889d43abe41956610b3ed42cf888c31f6cf588b330df2c510f4d8a7619135147f88b1ee270f59885d6c3cb3c49cb789be546bd14629d867d9663ed3b256859f71741835c4cfb2cc8b99e839690b3ec599875b8c8fb16ec323285acd42a5868a320c3160661a9c85a069b1364664626f1949616b32228687d314a318b4591851c36b6fb7692b2264c8837d8c92954644d1b61d6c5b932514b3a56a99b5f62dcc5618b92944fa64899f6c93b5472309b8586b18a7b26c64a8e2642d0d09f117db3c869da44c868fa969db0bab88887589a6cc50513a99276c2cda48c9acac7fc2e1e2e44dc4c49e1a89bec4ca52265db0b51acdeb39))
(k 8 14 0x13e64a64e909f216c94cbd4958cf7d8997a889c3c9f76a54618cf5184fc94a2a6ae959af4186237057da5c76a0a9b5b8ed2f4c974b149a935808c90a39ab3c3159209b28d02cf2f66ab3868cf8889518659c95f23ecf9136cf069204d662ace0aad1324152a435053a58a09b748998dc4c9cbec519332318a3a52acf7683ed327ac8c7db3c494c94c87aa7cc94d5d2b35e8ed0fb5bc144d845a37133ec4acad6ef50ff0ea64c356e74b1428a997685eadc7d936997ac8c498f6518a3418769ea991da64ba5f63a4b11d2bd2e44e4e97d9cc974db3c2f5d251905136ed1234dbd532b30599c90b64880c64435073908386b254608b9cbec4163243672835b86b29c40e36bf0ea8092740d92fb1038c897a2e4e85acd3218a7696462a1a27ac58890b3edda830fe8598ac974a94db21)))))
(br 138
(br 94
(k 8 14 0x4253626d1f23203032127aa069d823e6f0926ef5858adcd50b16e1fe169923e678914a5364d4cf5995c4361e8f8fe2dc7f359093d54e4ed0b26d9e43c85b3d668189ce404057f094091e9b9193b2762b49dc06129b818512ccbf0918c97f29091a089b2fe8e2de770d8985facd291391e5ea26f3951e128f0bf48c3617250fe438fb42884a14569f44649b378cf43904438c6324d6378fe9910e1c4fe192873c89b1370f1092965a8cab50a5786893cec2447ab259f0b399272127ac2c21438a9602295920c66b48ced1ecb10d9ba3e17ef913f1932423d963e492b3c389ad7e91938658cf4d97e912523fa32ad17e2b59727618cf1fc6797e9117e9f19e5f8bf52b26265249f0f250ce432e72a4b25eb1b)
(k 9 15 0x2ec4426c8793f0b59885a449b5f84b507290ba86d056e992c46597e59848afcb3938bf859133ed454a45fc6d6ec910642cbf12280add322dccb22665a170f19701589f46493610b59c3c9f1665f96ec97a8f519e4fa5b1313627e267d966b748817e6365b258620c599870f08dc4d3e5f885bd51359a644191b89996b13ebb43b64a26e228d90509dbb6267dca46487d9538fbb5231b5b88da0a9499eed43d0111b5b91b1967d87f74ca5dac961a541b50642d1b899134d83eb3c1931b969da20e1a21a9b36c5c3789b1f59e4ed1e8b65867c4c3fbec8cb2c4c90d8788bc36029b6188093e4eca0a162cf399dc3507132068d90f4061a9b10d41922809054ed3efb5b89da0b0b44c8d90b2dd1986a448888f6592586c047d9113a6161d27ca335f8da7c24685a766d2770d7490b8892d1329d95355d5b8bcf4224aa3fc3636c95f88b44c989397aa3289c2c3397e1f7051f6739e9114e46119673194fa76d1424efb20b0b4f97e44c1cd930b67cdc26e06445414d50545df62a687a1c54e629cb3d0585a3c26a8726acf8989aa2f397d867ce423c8b67b26170d59a9414a64a0e162633746d3642c9b21674a36c98988719e9b49c21d37030a8a1c9b4788749d3efb19e4d95343852ba64e252b110e9f1251f66ecf84c2c4d43cc2d629483a66a5894a64c2c2ba6d9f135982768b4dac433d229312f1fd162c489b3d668709da2d173790d43841c351710eb367a959621c7d843a2d962548153c6422d9622f517d9fc3f8de4388b45cae4a489a7e81a1ccf0ff1740a6d86ad))
(br 132
(br 94
(br 66
(k 8 14 0xf319689b248f881899967f19689b3cf915365859d4e265c4f99b971324f95c9849b9722b596b1087acc4ee72cf898ad7dca4276b912f5992f65d4eca1f665c9c32d6743166b794c044056633e262948ca26b333d96464fb19f13a2833e273916743948309ec30acccf19f5f11332d4a3a59e579bcd432d5a538cb589e68f85c9844fac5f7051362cd2385859bccf95444796665ac68a2cccf0b3568bf33ca72cde73d0b3569e6329842cd3e33cb356ac459c066e4ec5f9632320aa53e487a02b35c87f42c56a1f0519e4057e44d0342d668d94c947992f4d5176584d8d6cb5285fc0cf33ee7e1ac9689b2344fcd6b77559826e02f31013ccd6276511028d4dc4ca990f2b676cb678a1b2c33c7f5693e4a61f1324a9b94789bcdf30d)
(k 9 14 0x598ca47a3413e6b599353e4a5659f49184394f0f24685a3d6632c4d8d71367a042cccb19f139a859a1cc3928cf7a9e432cb94dc65a3d4a137374a42cd0e47ae64a11b01325ea6d10b5f9f64d4f59190526e5c8b935963257c86d2444797e7f52865a1c3e9022b4f28f0fa9f13e6b5984582bcde16b32fc3ce0224b0b9ba3c276811f602568f5116a564922cb67c9c3cd364de760f59c9d243e4ab3166cf859f62440f2b147acc8fa4af921e64a669d8f51672548b3d967307992d19f352e6266bad9139d8808e99a9eb2310d748a4a042ba446d9cc4c1735b8ca1a43626f34d880cbce97d9532731714a45d9f270cf8ba6c40aa67f65a5c3ecad5ca261f6b944ca9c054a1d33750d131ad2a4ed2f122a5868f33ee0a48c47be4b30b326c8f56859d1459cdde623c9b11a4dace026d094a8a6d2957e28ab323d9e9192c0c4b467cd62626b1310f7ac2d664f44064e85cb59648ce93ec9cc7cad99e91c4c9ca072523e255d27d91f6593b32e4a73a284d93b93a16a51d242d239cbd47995b0512756859c9dd335048c2c79a069b5f85fa6c5f93f0b5993965c966e44d013ecad0b37dcbc598f56789b2867f4bb2c19f139a93b32deb3917e2fe46245f2136a16785719485a3567259483eccb4b9f295286404c997897c04c9b095a42ccb26e72a51f70514a4bd6640494a8ac9b0842d66c99cbd4254d64d8915f8a5658872449f59c957240c7c94b1312ecb2727a84bd670392a3481a727a9133cd039282b4f3afcb54a9b0b38187ca2e26295f625ccf29597271254dd5b798b30d6204574db3e267dcd61a61))
(k 9 15 0x137372e5031729bbcd291f21bc8fa1d4acb11e42d039b8a521c9f23de60cb0b26c8d94acc4d91e65891a168f0accb617372172959b3c1f69f5f865c3c5fbcd861f72d1f4539f69123e7dae56e47d19232166f3929b45c90b50c79a0685ace6e8f888d1df72d16e6197e658f3818bf166733dcf54a09bace4b0b40c88bec53e5230c81afc818b129d0ab39bbcd1a26c93927859f623ccf81acc7db0c4b8cf938cf1665299e8540b2c658855292eb956c14106599970f4056220cbf32cb34f5922e47b08f58b3cba2fd29444619124bc143992ec94a85cc3c8b90ac9272428c39b887c1572187372e4bb2d5291121f0512e2de4e4a53d2767da4685d750ac90c920b3d1599ccb6a64f55d9ba94da14ab325282adc859f642d1332e1e10acb80ac4fa28a829133ee52b7088b250a4a64ebf067ce485408fb39b0c458cf898e94453985939a283ed0ac91f73994acd1af51394691310acb27d62272fb648cf0cb678cf46ca444d1af908d64d147993b678cf286b340c59a365250c42a4eb17cc9421c9b898cf12e30bccfb59853a14f933d862cc9733d973556859a1c49d927c8859ac5c21c215d2cf9a9273a49b0cf93b2e2f1310e67c0c0c959a1e5efb1d25b97e7d89fa0ccf2fcc98182b4e2650ad4d90f38cb44d52738b25973b19e0fe358ee850ee978992510b135f9131035fcec59d6d062fc5fa3421d665fc642fe76b70b72fd7b9691a45d2f4de329b36bcd4b0d))
(br 72
(br 118
(k 8 15 0x20af544c44d9e29d6e43d1f226cf61c6c20d1329d6e214a5618f528f1359c3492a2644cf929489b3d963ecc943d8647cfb44c40d371b5b9251f685bd443e5313598f925d61414f510336967255ccb45c9862e5f647c9dc5d963a4529f2cb13eb31666585695d36cf89867a3f1b3ec8bb2ce644ccb10f919f61293e51a6511a8189acc324eec3236899f659add0a3ec4bd1f86a26cb0b789ba42de3e1dc9f89c6d2e16e1ad9f1316efb12e5299ecb9388991329d6e6f23c46e26cf81d14679194354a24b1b26c529f267b2d7a2069b29c52bed6e117a2bed0b15343616f559833e4a9b14afb29c86b2d8612747d2e59c3459c946590b59bd57339)
(k 9 13 0x4a4a5129236cf9cbe45c9968f9132732992846a33390cb9391f9d8b990c945299e16e975c90f9d8799accb3ec659f71f9389aa52359291673567a0459a46b989cb602bd0b330d1a1365f9f63599e73166b95e83ece68d06b7982ccd6f346e3e185f6bd14a67966ada289b23c2b70b98a86bf21681acd01061d6de60eec3052a24611adf3278dc7c40d6e30c59ae65e30e36fb96c1441441494b268abf105a28899f7454e652b34684691b0c246d0b0b64a02bf09b406467d89c9d3352e446ca6260cf9cd4cb92732985acc237136485fc2c5f9664bc4e5246cfb82ade5a0cf89ca446cae32c91c6ce625cb35cc844d51b658cb808cb1235ca52b3252cf898b303d94b3e17395ebd4828b34145bca5326483e54eb70f61ee7e7cafc3249cca5eab346849be4b3252829270df397cb0d5a2427a9929723e4b91349d3e5facc93a0aa288f119659bd0af90cb4b9391eb2925ab926a4e5eac95993b49d3917e648df457c9857a24c6112e30af4878469850e1ad3e216799851eb30d66588c95415cde713bb0c939278c91918485c0caa1e7191f3253a51abf03f3cd0541add4b0d))
(br 66
(br 156
(k 8 16 0xa51365291b61be489867a6cc32964a22652c95f21536592d9da943e953529299ac4c659662cc59b2e5ab980af432cb3439365c87b4c465b3c3fa6af9618264388cb5b598b367838d65f221eb30fef910238932cf4d8993ec4c25eb62269b28656b2d9e515f2c3159506b621e25b2d0b59ae57a1865ecb430c1972744d06b174a349ac6459a26658cb2de024f889adcb341d054b0d0bd33d5a1f6b71f685acc8ba3233e1a56b2d4a23656a6cfb29ccb61bb4529924a4a0a94c91f64d8fb4194e995b82ec4422685a1f2d436829910b43e5a1128386a9444d0b96a7ec95c90f1732308d3250e3250f27d329488167c4c86a26fb0ed4389f4c9294348f67c2d66f5)
(k 9 16 0x58ab4749194a602bd236ed17a56840a02bd1e6878b156c3487992ed59a1c5f8ed5b823d66cf56874bcc4a51b768b333e1b0f253015ea6c4c5121e6bf32c44acd1f3eeb21f689a329f2330f76847b26020e640cf347acc87a76cb7c9512a2f31e70113e4c5e68916658aa22fcb33082fde7514c8b31e6bf106b744d6456a1e46d5b79c6415a87ced96f986a94829da44e1a3e50d658f9056df2778fc143b97e2f5370d7984da528cc3467ba44d83fc6d3165be55a2531364b0c7c8fb14189a3665c3c43a77012b61a32d0b3ec59c3d011f2ad82832ca52ce1f0d23e4ed962cca1a32cb87992f92262ddf644d662a6a53e4b365c057ab9099282b116e598cb58d642ce1629596b90cb58ba61e44c94972cb809132530b166988529670b0b35cc3e82cb0f71b196598b389ba592f5048e5313879e6648c94a602089404e6a52361373779b0e0a23689a7c61a270f11332d86c976843acccf2f45b97a9b14e658bd79b0c5993b5f99e2cc859f6834f91319ecb8789b2fcb320d137987dc1602a58685996efb059ac458c359614ec32de370f12965c05ea21f4116e4b886a3ea1c3d5752c145999641602f51e6136f38687dcfd2325eb380af57321))
(k 8 14 0xcf86ab433dd233e1abd1da19f352f61a7d0f3589da4a88123ccb33d5a9b12a43cc97690f17e35bcd7a23624e819fccf9bbe432c155ac315a5e85ec95da13e951367d996972ce0ab91665c84d96665a3433d970158874afc74acc9564bd425432d1ac32e60a2c44b99e4ca542cc2cce6cb405628d7a84dadcbf11a43cc98db0dda48c86b3c799da3ce0ac32e459a722cc5999ecb87bd57a494a52ca9489da943fae64b010fe27739588e94e59e44cb319e9db2e1e33c5c97f3b8085f89932973590fe2cd9f11798cb30cb920674afc6790eb364c341667d87865648992c5252553614e89c3cc96187d9393a61a8322659c3d4aed0b72f4e6286cb0e7013cd861dc831e7190b3798599ce029952c14294995b9725e8cb0a565c3448d7a29d6f1b07f5297ab987865c14a512394972bd80bd4db21))))))))
(br 129
(br 84
(br 118
(br 138
(k 9 17 0x97ba5061468383883958ab23df6b721a4365e1474733e0e51dd282acc839d23a656bf28253e728d9f60a8cbd0737266fb7490f1569111b9c8bf326536d83855a0cb30bf29c832cc4ca6e5e8dc343d88f20cb3458bf55c1c90a0a5f93374bec46cfb0f274aad6eefa2abc51df6958e98383a67efb41e920fab7088a1d05599365fa1441c7997a0aad0af5997e1f485126752b4bee99b93741c5b8cf4295b2b538fb10aa12221e6727d0f2ad1f695956e97784be1aad16d4e9562da672b5f63ec28aa13da74ab77c4497c1c3d9477d8ef9587b26d2b8693315f4755ba69ec316e5197e1924d987290c94ac6c1fd1b2ad8623d7f1195823e9ea311e2fd3a4cd57111471b7d8949ec8b186790fb2ad6e61a547d91633c7f55afc6491b5291b61a8e0f1d272a482c66eb717e22d664dcbe1aff15a5184c9865b9f451a844b87d458cf4c95a51acd0d9487b22c142c3282b33d9169d0b3a392d8e91da085994aae0e28efb284b090a56b0cc9145244a30fe57cde8e8e993418d80ce5f1fcaf55ccc6196655cad3b2a32f12b54557054b5d313)
(br 162
(k 9 16 0x10d3a48da22ef0b95b856a4d5e17286cbd86fb16e4c95a8d9d246c80aae2221c9949e1b1310d97a369c91b2370d7482acee478fb41adcc3047d0602bf8890d4e47d9df1b0af7d8b728dde26cfb5fc448d89ba57419091b888832fe1ae9bba9430e5650e3a50c77aac61972fb8887d95711a785fc743eca394c6c46dde2bcc32fdf711055a0cc349e22e93985f9f72747453c6c5696e74cae1b3f13646dde7d89911d3bd367dc4495ba57e21a748779f6672b6228707b889f695ca587231fe29caa44e0a4752956849bec828851054c90a4794c4c5195a15e992b48f0148c24d5a2b47521c998088b27464abe430d978ad21ab128e72162404fb44d474710e4787b57a4c578afa5916a788891830e7f4724e570d06d57a5a91c442658a24c9942941528218cea11f695a6e89d04eb2174acc3a443676a3528a35c88da8c8b8990f0ae53c7451ae437c4d6622d7e475290e9418e949bec3c90e749ec478873a4830f25f9d4e64ec8786a2d5e1f642c4488a3b7125a7da375f0712b485959f63ec855192b5fca58644d171411d34795c340f6a53165b1112b5fa2729226518959cd7f1d55c1c5f9262bd135992b1865cbecef44e3643c215867918622d6625b017da1c80afe2230c2a97210b2f61a1c2523cb0cc50ceb33d86755c4c4ad5647516bf838a5c14436568709d89acc8d8f2415114a495c350ec3568a717e295670118707186ef21a2fd568dc4d46cf)
(br 150
(k 8 16 0x9b2fc23afb459133db3c89922b30b347905296a55c8b930cb33ecef9ca8c2fc5ccac8ebbe7e415662e407fa0c157223a93a26710e69955d0d3952adc22cab26dde7da2628611e8777a267da5443a950512a53d4344d4aaba086198b4f23afb10f21eb9a79438ebbc53ccf80c4cf61869d23c24f71528a567aac23c9fadc47b3d2a82ae6571119e25648c9d1d172cf7d848946a5172cf77847512a5156428f651b3e271b07d899862c255adc488ab3ec4c2ae8248abc888a3122abb0ae4649222232baa9f6c34a8c3223371f63dae51b0bf2ce9644cbf2caad4a2bcbf226b32360974aca4f6c31868e8809ee26ab62c1c0fb93a0d0f578b343e2641462aad862ad1b26522e9)
(k 9 15 0x2b5732f22612e4f54b27749138dc1421e95a95d248c52a0b1ba0c347d8a383889ab45f98707868c34345991b67c4e0b290da5994a2cc5c96651b3d5a4ac2b53a478fb5cb3c959f7239792b3ec3159f138d85c9863ed922bc4a4dec3aaa542feaaa51562fd1394b160f1d07d245275798619ead2dd722accf12786888b3d72ad25261c1d0e749273fc7f95e61c3433e4e49e2365428b128c588b951c047dc743a4a34685992f1fd86e9236a3aac354a30c61936c92c4e9093abe1a8e9e58b3920a3a58a2dc5b97e61ba49c9138884f4ab3b44dd2ab1135b8b730cbf74bfc77a271b0a33a5860bf1320d6e5fc344e9fe282e9558b72fe3a4451b8288d9d2c31d2bf0be5f882abca1d4506b786ddd4a10b1b264889d251afc53a52c3918618c344d3a51c87b0c50abe1a21e48ba5fe85222748e94e8b721ee9558154af51e7ae97f8831d4749164e9445b94628e8374a361aa522221eab3fdd2c50ff97a23055989d14b0d0852961aa30fb4ad868993a314951f6af2955614b1d1872b86c44958c37d9de4ac559474789c6d9f21))))
(br 130
(br 86
(k 8 13 0x50c2fc34fb2a2c59f94f1762a930ba22c86a0e165384250b5ccc42be56538ff77cfc7f8fb23d5f1549adc86a7e2a30d12b9fa12a8cc54e54453cc58a0de8b1fe08897516ef3ecca7f25674a363fd3626f1b7d8446567dcdcff77a4c4ae367fa9e2ac30af19c57a445b25a5d2d248c342bd230b1225791e7fc552630c434ff369229362acc1f653abd2615e9323c546270d5991112f7d94595c341750d898937dc6d8614ec32968d8a717c96a3e564a5450eb097da4d72cf)
(k 9 15 0xb723b3f1865ba1e30cb78ea9c3cd7e1725d0b92ecc4989d2895bc2c558e653c739f8989d32d4492d4bac47fa368889923b1b444e9618ab30c9107f48974174fe589f47d889ca4899f71b2e8fb1f65f4cc756f15089974858d83bd2b94a36c32e5e62c4754553d172879e72d88b3c798b3a3888cacf31f659d1e5a0e6b72571b16687a571116695a1ee99e9451d30f1514187723c6f59d1e1a16e59bfc8f12d07f55cc61e16f477da571113617df64ad1e1fd7f1b29298a1e1665f85b9fc7d419cc1fd0687a3c3f92b43cbaab9eba62a4b4398b944c74a8a5a57c345fc6c5f8bf778ef2fcb313f7791eb98e81fd0647adcb30a320ea2bf86bcc4791555a3686ba6160a35f8fb4ad1f1b12b8aa5a4ae7a4ae1b110b99588eae5de2e61af367a946183eea23bcfb84cc44addf3f5b8f317248975661cc4ac9bccc9b95186d1d06a50a5999e6bf1e63bc19cb799afe56c31262948890943dd273a3acd6228c8b0b645adc3ccf695a36c30b61751b444f33dae42132f4445ccf4b61d2ff45acd4e1deab43439c249ba1aa510ab917f1b05ca2477a956e2aca7a8d7e4a4b943566f30b32fd4a20e12e98590d1720755ccad1342c6c77a1a4a50d21eb92ebcd9e8d11e2ccc3949152a31d7fa1a4749114a8ea267f82fa4c959fc8ea9d8626c2ec557e998d931257210ab989ff3d252a3c34578619fc6795e7b23e5687cb62213729d365293761c349ba3688899444a530e1a30cab77cb5e6157334c42ae1e30c418ab87a962b3d1662ccaf588af4992b3cd86565471e687a8e7d55cb5d2c5))
(br 134
(br 98
(k 8 14 0x19e7b64ab43799e3fa64599360c99c9fd8614a64ce55e2525463aad46c1ed5e3fc462623b07156619ae53855a94fe28ec335d9e28445936c957c4446d262ac8da6cfe2cc9b192c320ed745a66425d079a0e5d558ad1a59e26c9ca42d74c8931164c48ece536ad08ea17396ba64f3649e442888a951e20c4dc6c4d98641bcc6b86f48a1667a2c648836b888993314d896a6c835291d07564cbca8bcd867f4cafc5788b618936b85392641abcd708b83a36c3428a528b0143c4db5d1e1669b0ea878fec323683b5d321063fafca719e5fa9433d1614f2b3fb0c9caae5452d3fb5de6b1)
(br 82
(k 9 14 0x5b8eb2b25659a270f2228d8a389b5c4ed6e74a22831164d92d1f68dab339236e92722ce8b11af874acc45906599f6b7151515d3659d84ad866b9fc5ba0de747262465d24ec439263fa8c5997e996483fa8c26cb19933b978fb838a32c4bf35e3737045adc1bc7f45a8e5e35e3713a0c54325666187f5f8bf1fc8726489a5f395184cc745888b28ab12fcea2fc7d9162d9fd3255d056e09996a8ac917f1d799132d32b49c17cda10ed744cfe24c899fd472d0af4388b4fd4615c619fd7f4588c04479465784c4fe3fdd2564f358a0c959628f5b874916b72bdae2c45890f113cc939517f8911fe8345ba4a30d720dd2af59890c445585541ba49b9571b23a4d9063fbcc798aa193378da8d7f0b04cc74c98d85fc744995645d660e162d723c53d2b2daccbf7987da569310b3992b2dacc9091e23d7eab0b180a2e2213b25992b335c4457e4e48b6bc049c9568dc4d46cf)
(k 9 15 0x30d4e9932488992cf15e619d217457a657e2cd0122264b3e8a650cf5c8618d759d953210f3ccd75999f6558845afc2fcff33ce635cb65652987acc43e52c346a14948af41c41e3a88acccf18633d732f20e88a1c8e85cc449990afce9aa85999f113a45c8bf8e86bacccf90897ca612f3b28b32233d186475e62fcb388c0444cb988b3e8a750ff2bc94b0d322130728b410d774d95622659315111474c9539010a751ca4ca20224ca794a350a15e619092e526872222128794a9c13f97d15925b98643c5051143d15670116e579670b3a8c323a88acc648b9498876185b59cbc649116182d9ed67130c38ea2264a8d9e3ec4e926b3093438fec308761a9c4bd1b2f96629d6f1309333d6630c97a9d0e5187514755d266794761cbc538feb789ca441d0e12645a9c8319eb3131b28ba9b9784994f41263658987f1aecf51b262aad)))
(k 9 16 0x14e858b3679e44994e20e6567a8c7da4629c9383a5433c67bec41d6e67a3d2a2dc5b9870711eb30935c91ecfa2c042ccbf111559e6ef858ef3ec8f083aad1ebf059d260e77a8d9e0f32eacc1bc7f2eb0c888834c9e6bf0ba30cb327ebf7985f9472d13295c860e88aac8b8ab5ba0e545e62dca333e22b9156839e62ad4641cf3399070fe67a8d3223cbf19ea3186678b733d464cd7e7388d1602a512a5f8ab0f6c31866ba6461932bf88861bcc25ccf5789b33c976b8559c43fa8a9961c456226c899ec30cf69d1625fa0e2fde673648f319e5596220c8f1fd7f115281872f44c61afd329d20eab02ae66993c8f34446199e55a652a3cd11246995fcb467a464e8c9265290baab83c84598c924d9e44d5a33ca579864b3c5999ebf888ab0f64592624d56691665588b2ae9e39a6439a960f458e94514e41879d665ab105798652d5453c668a17e55a269b22e55abc569e6c396c45d2c525228e6bc1d620c33dc1d922fcb1324559170719e11ecf2da6630cbf3fbee2232451a364bdde19ebf156a383c744c65a6489bacc2ad6e951f64799e77a8cbfaac454a2847d85b926691760f1d19e6196e3a8bb1108b5389322c519fdae44d5e19e57becb8c4d3a7fb255a15e61a745188f17e9d97a0ea5033d6632ce49dadd070a0cecba8f5293ab11074eb2452859b3d324e8a508b679468f1929d0ba1744c92d2ea959e16546ab83c74599164d84a97efb9981ed3b553ec3e8953db140f69d97d15866b8678c54c94a8f16626586186995fa742fe66ab8ec46024ec6ba3296a745595e61847906157892ecf54a4253a2ccb70fec356c45d315))))
(br 138
(br 98
(k 9 14 0x48cee5b3905b85bceee32d24e72c90b76490f349132fcc925e8997ebd48ca441d9228aad41e3b01056c4e521e46b89b569b444a4637050f22a68189894cacfb157135b92b1164dc4c4a48f43e5610fa89539ca049d89ab65e2743caf42ac934194529602295ae6d094b5cda5eadc479fe24e6e0f24e974fe99ab64a3ed2b3fc1365d56c4c7d8ad899fc9b8bf4be567da27458dbe4288ba21e8982887d3e5a14a6b17455a563a5687d2b45d42882a3cab137a4905a3890a0b5520a56d253db188f1ee9ed73fc5899252d14da3247fa3aa2a1ef94ec4490847be429ca59bb2505369054887da44f912b8789b2456f0507d2146d4190787ac420c9182a944d94a488879229b4eb267609b4ecec277494e50218d3a55be490922192917dca4ae9064a4ab8795a29e8148c16263ec730cb392c443cfa4e95b110fa3693af909b1ec934eb240f647992739da968ae9)
(br 91
(k 9 13 0x8b20cdab11f644cd73ecba7f0e94183e8db45959293a5ae2432b46e3a931f66b874a0cd784855cb5228ea242aca34487d9fc174e93f90d3a4fb48aacbe20a8ecac3fbec404919ba168b089829d2ab4788da1a890444e99ba1a8932a8dae4247493b2ad05849fc9b9fe5585d86a240e67d288ba1761a4149ca1274cecdab141a9447a1a26e161948f0fb47b0c478a53261a29475415f6833f87c99313213051d28e9133a6523a592465093a60a6120a3a67211e832e8993261a6d032ca5d21f6811d27d9960a9149ab4779ae86891256021f62451e46dae8b242879093c8da41cef4acfb1f71348aac8490544d2224b0f1562ba452a9b44828e1a8321283a568f11e4ab5cfebd074d150b15a928612c5d33b4183261b210f34528a7f9211272f86a453623a569923b15628cb13a676838386929292a72791564dba4484b19cbfca4c75de10674a0f3b1d2485052229dba68b377d85d09149c3424aab50a1a2add30f28aa4a96509f71d0b0aad4248529869374a49b1293e922ab74d1c24cbe3ed0615a934db2626ed)
(br 119
(k 7 11 0x3a452c6c8ea224748eaad4a76c1c4453a7688ea75262371d4c9012228dc754aa323a76889ca47dbb55a4a44a54647bb64a4a51d28251d56ed8385092aed089425564ca941edf69091d4054687a74959f6ad88882a9451d2948bb426e8f829da4e652ad74b0c479362cf093b54648c516529cbb435e1709928519ec4e52976a12ab8394544c8ec2636bd)
(br 133
(k 7 9 0x13d28c09182c266e4dc5e9929b6bc6d110a7a8d921464e51f4f769fe2c464d3dae17a2759288d3c56a221469d2b5922ccd75ecde132514a4ddda146ad0bf51a7592416124a5052c44f60aa508b24d5a244934eb25aee9)
(br 140
(k 8 15 0x5899221b410bfacf4580a1b3b52889ced7aa324608f35cb31ad46a50914784da3c6b55546bd14527546c99d923035966a329e8f5e85e95a4ea8d933b84813b3b53e267b0d79e97e48a3c919ae898b112264af4ad05d4888f2cc5952a7676a37cc94435567da521469d272bd3242c54a64835aad7b01041d9d9e5386797a52a8d625fc36770710d52853a157a4155a2fcbd226c90a756c14da0a3975f3131264dcbb054888993782a448297aad35c29e7684850d4c2ed7e26c951c6c03dd94a55182e9ed369d648a528e3249128e64a8c5d27aa59da75f214549ab43247d87946204c9a28c948a76520da48a9449ab60ae9)
(k 9 16 0x12b3ec86c4c475f62b4bd29626a313b9b8a11465693a6b89823cc980ab6572f11e898d7b592935d13a5a57250ed4a88f35d0d5290d4acd75e8bf17e93428fb44c479750d568ad1f62157e7317f0da28c923cbf15b1313764bec6494ad751c6c23a934e90d4c884a75624348ec254a10951ab451a129d6482663abf1464ee3ac976c1c3e505499da35d2b2566b9473b52895a941da52cdd1ead6189b9f6ed28aad09bd153b51894d15f69d64ba422276ba53a22659bb5323b5622b4132952765e8dafd2646c48c940ae915164a8524244c5fc95094283da2691515d22369c9d20ae35d150992a046326e3a6264264a7b51a74359268785166f2f3a4fe1ac7f0633da7546ad6484dd137683d9ac5764cbc9589cc266e436271b212212517f87c933451569176844cf9308a34ed1415d46910fe2149d51c2593255e89d2364862244448bb4f97492a56a4cb1089ba50a24c7d9eca7a263ec7dc4cce444fb3dba44a5d20a2fb0c70d9c9450d78bd2c3787b358c62acee4aa34e925273133a41d68a44e1f2f13aa356b26da0c992a64237132367f92f1d31ba2c9592850d78da548d9d2559622268da725150992a8c1ec63488611653b2569298e8ae964a7425e74d144ad13979d30f24a808319ed3aa364ab444d4615a325471313a47993019789ea550d4ac84a8b3744e363b4ff42448a8a28e12c992af6a29b))))))
(br 132
(k 9 16 0x5d1b52316f07216b3216cf246126b78390b599d49989b52e528599f1125267be48099e42ccf4a467cbcfe0d69314a8b9989d2770142c4e90a59ca44090b428a735d3acf51b241672f1f259cf4cf928b330ccf324538b7326023ecb3679e68a48c9da53072cccf1296492627685a751b67c9546126b730d2a0ab5fc94ef2868c9dea724a2b43aa7725a285fc942fce30755c042ccea8b9570b20e464b351b3d4b1d10a41cea20e758e8a348ca39af07107419aecf58894a46838a767a8d9240449946cf0cf518cf20f55428b72969333e4a1b4eb290ca928519672580892a8d9ec9568a3992b124a4ecc9a19254bcfe2456f011468d91983b3d4b0d0b2a160219f13404ef202a59c84ac056e095294d7012267db3d5a1624e99f192dcef838a3ac5d25146b84660eb1a3a521fd9e147432caaccbcb780a14678b780a961a19ea32dd070955196e3bcb783d8423cb73c8a551ce451a8a42d2aad8e87cce4d74749d8fe7787ca468f35d6241c3e5079ca3a6b9fcef4eccc6b8ef32850c9b4e9ecb364ca4a1a964fd338e89fa0e7f2dc59a6e5e16e77a944651e35c1cb39d8b70d629d469b91c043f93b8cb3cb2ad27491e35e466794309d51cdc478c94dd3d670b92af42ddae5396285855986a33a4749de6badd122dc6bba4a74b91b494475f66baddf224a74c2c175d288cf44f6267793d74d1c5ba3633d0b92c754a4bd1b16285ba48d96e146b392c7433e365b90b74b5d7a122b31742e8c3368934b9f250d193bd4aa71d23a4da23cef5289359c2c3da1635e367db3d5b05)
(br 78
(br 118
(k 8 14 0x2acfb08dd154e5f9114a5f73f11312b1d9691d4047d957114a539a2c1c5ca5a9ca423ed06cf17e899f621a61a9c92a3abf25286bee7e4dc8da3afb44df208356bed9e12a52cb50d49443e4b132522ae4a86d1452d4655c760f5123617ea355885264ad1f2e914a556467ca8c74874d25f27f7dc9c869d292a863a66e247253a57e4e490c4451a432513b90ba5670b0e992a4246e5a4752546c7d9563dc442167da8c7b889d32d111aaa4a495d25552551ce67e3ed1b2028da7251539929114e5f6a314551a427b9191d15711157290a5a8ce93d94b3592555ce430cd652d3b3d87b11d51c8ea33a5572d83bbc7487b42e4a3a5261473921b1b44428e722c448b26a207b51b24b1a2c96464b41476d88894c4dd34509128e722147b23c4e6cea3a2c95f29b)
(br 134
(k 9 14 0xad3a51b1d27b0f656929928c974a443a5370f0990f6c980d14648a726d7a26494a16c94484053264963452532536a8c15b2928a90c44ea1ec37cec28cd67dc9c88c64928ea488889ee42245470b4c885c943793626d0b9ca4aa323221f5994a16e95eacc216a3217215162226c5ec2e36146bd325291470b92c8c3e9720eb19a292d0eb210ff5127621e851725f9d6a31994c1c44483d4420d0a92ce4fe2327b2ae1e0f31d3247dc444396319a283ad0c93222649ec1d6228514e1d566999089911941af46bac42ab251b2ac53d4f0b51b3c8385fc1e524b5450a1909762246c9ca324865248491acc1d7a48467d150723a33e8aad64b14479321ad4674992106a36781ad322ad470133ce233c5f9569906550511808d720d9f393a467a02c93f83888351b3e3227288cb5193258a23d1b0fe264c990c443f9225de42e911e445255f86520c6f59a8e16a5)
(k 9 13 0xa2a0d7a528ab88cfc44c8cd162210fa2c65d2f914a4fd23979414a5193be0e4bd1b2b3077c947324486ca44cd7949555913351d2af9266a3947838835988ccad0f325f345748bd3245287b64c4441cab88907649474a4c95657ae962cb44c907618995986b649110f6c9628c9528a5217232425facc53c4dd66468f13baaa9e18b21acc1c3be0e277595989b42e46277190b28c8fe77d64c952a8d7a444c9266256879927ba2af494894d157ab31778595944440923193258aa5748ad1aecf4053319e8092b35e66a2c649c9464e68a56945948acaf4b335e029b1d2498f23fa6617a52cac52c04c9a2b15f325192598c515b3f0a34cc8e5e4fd230bd9190b2ad4aa31264c9922fca3528bf1e4a359d164a31417eab9fd1622276a32ab19146ef314488fe2ad4751172a18ab4ee32628ab77d14628f2518bd389433bd33218391341cfb11b9591b14b2f7dc9ca8899a2945888991667b2cea323e4b1928a4a94592a6c8da0e4ccfb44d079c87b14a145268fa2b15f31d)))
(br 72
(br 118
(k 9 14 0x2271b1924c95b1d25e0b34291d1b89823c4e0e10acf2ce8729236192b715a4cc065f0d0f628d564d836c066e14e7f07b94bbd0e5987b33c21536f92cd932520ea1850c1cf9898f929462ace4a1372f4944b88352c9e1ae914a13659a64314f6359371311d40532fb979434dcef44e3623a89d0c20d462e9614aa26b712a295321ec649ad0aef1134050ac58388f2ccb908535966c911e55973010b74794f4d966f9928b324ac9035bee4e41d135ba549f95583bbc3484998689949021132964b15d32d09909b4289b4cc344d96e40532fb9789bbecef19f138d8ab3fd591669913301166c99294f434a518ab374c844866e2467cbec808b386a6c3a47983adc5999f431294760eefa28fb41c83bbd0d404779663be0e919942e50743501979d6aa4dcfb1d27f21a74c2c3a506b7528c916f2120e9b84752707869e40ef259f70794ba58a41c4d8d63d956ef166838ef42d1e3bcb3a5a1c47936225de59a8c59c844d90b5998a29cb352ba64b39)
(k 8 14 0x11b41c41d7e2766b519f21026b17e9b06f35a8eca33c1fd3635cbc558ef464d7074a8ab52c0440889ab5072265ba0ebd948c974b14648cf7c823d4a26459933459488f2cdf2ad1562e48f20eabac86b518b72ae4246435a64225561ad73413e65abd80c9446cad6785b92d83a552512555a944a56e41d2347b144a91e5c8839668123cb9a2ab6031d083995254997a47499035cb65e9c891cb64abd1325ba865664a1943f9465bd0672a580859ca4e9121324ff48e4abd1218d92192921166a314643d667210f5974a96164e4294939cc748c889dc5599caf43d885ce5215bb2444d5a0eb135b8bf1f72183ca58b0d10d9f9f226d66a28ad5391b3a408f55da50d21a47a264a35c89435198d9d2a50a5929d2b385844961948a590adca78972ce52ad102e9628a287dd16524b572ad22628aa8ab5f66bc6d9f05))
(br 144
(k 9 14 0x2dd2a28c999199eed216678cf829d233ddabd25a5ea3a4761a414ed4345ec8d075b8c9192ed74b1426433cb15196e2370b4cc148da86588a1a66020fe99106716787b28e1610b41ac56f0d52852a8c8ec1c52c948d8d79299f053a57a32433d293242ed661aa1156948a50ab529ee1b0722264907588aca0d4a20cef2960ab717a4f54ae9628c518aa51565897a4a886a0d3952a8c9c9f64e5de3bc928fb9ca0d4ab724a2dd4a2fcef26c9cbecb3338bf2ccea1674564a64629662d33910659c3d4ae9769b458992326224945b89dc95922ceb2b94a47f8d7538ff20f2912ec962ba57a16285a94119a3b5e3651cbd7f8bd5cda446cb9959f6cf828678eb1110733eb2b114e3a4a3599472375967929838cf314acc045658b0746e46bd232106b7465624ac711067f678b78083a942b32fc5bb5c28d9e82a0e16a586852c442961ab714ae914e21b111131b898a1a95de751de598b31fe835284d98ab33beee678ef91ce4749de44e521d3137f8b31329b86c3c2de52868cf32c0497a861feb374a3633e4a3147db3d23a2b25da85)
(br 66
(k 9 15 0xbd44417b37ac87522695ac4bda2be47c8a53e55a4a5333145898b45294a294ae9162294b951c057b250b93a8aca84751453a850b3cbb112b2a2ac58a21662acc94c1c87a8a4a459c2ccf51d0c5197301216679f42c4a733e1e3f9292c501106cf51d657a1fd191428cac450b3c888b7a0c04564e94188351c2d4b0d1234a451c950d9d9257f8ff0f30d5949ba7ac53e862ca494c043c87f62c34598c583c96b23ed0b083a3cfb289067f1067dadd4a3a45e9d259264b10a52f4b258d045390628ca720e862c4e9778e94d8b77d966510b7162c583966651f620c49c1c7cbed6e2370748dde4d849a2e919f337629e426cb392b268aed0f906b5cb24a580929222cf139418998085fa1c2fdae998599ea5868ad1251af4352c2c878b7295062d2749f29342daeb11066b95a24cb342d72cf828a305ccacd744a530509728e1a35c8325c8cc1dd24ac6b3ec1751e18d728335df2b111b28c7f42e1a7cb3c1932f41cb73e90d22729b694a2cc3597e89a6d7248c7dc9c2fd073f99e14b0d2330735cec1ae0e67c4d47015e9013a434c445152e20d9e22c94a4e0225d6574ac44a494d95d2c92b25c42ce0e2c67293a2729809650da3fa66a39935920e599932974af58a2bb295a4809d292d44839de9b90fa1943629432167ccde4e4de9e406267d049cdc7320e8f419134959287d6442e4a4043fce66e8da9420d133bcb326e1e2c4998094346c89ba44196648d372564d15db2d)
(k 7 11 0x990e987c14679da0b14193243d1eed92843dd2ed1f2b133e0abd0c94747c899324d7258085ec344bc159ead09980861ab59e1564796eb90ab8890b4cc75da95202768ed296bd20eb14784bac45ec3483a4a4fd0747672ed1ae8ec156e09b86b244baf505568586562ae1e25cb356c15d2c5))))))))
(br 94
(br 133
(k 8 13 0x26691a2d533bc91a6c3ca962757e29e0ab30d73987347c6c33d0644d360ffabb24479e54b44d0559ab4479ae27a30a0dde22e2650c7ac8c82a27154d9f6b72461ac835295a404ef0ae48cc294cd50542811f0f32686f526a4754a8abbe3628659d94a54d43c94364bd42de2aef9c8ef16977a948a94a51c3f93aa577a3c415028c901348811a536b392a8c3d53a16ea326cf53687d9cc9ba0c8ea6a4d6275b44885232103198ea754a09acdd0653a8c2a725408859aa6d9e2333549453a4a06151a04859a8a752913370a53690a43d128f26a27c8f92bfc3fc8192a7566e9)
(k 9 16 0x41cad202678ad8d699c06329389cbd492c05464e4854660e2966b296cf5698c7a89a88691cd701428f59c84053a67a8e4a1ac0df254088197b3d5a9b2dc1dee958a2a1d2b1a18bf23cd799886c54cf0f958886a2e7f8aa3c435924eafc9aa521ea6b23d6267a2b0714382895274858783090a4362b3756847936f564a9c23a9d4e6669488ea728f8abbd471b091274c618d0a74848b3d5a1fcef03ea4501122d78aadc58ba55610a4346b8aadc919f24362a4360249459cbd1b67ab44159ee94d8c905f98c9c9926b8386b7cccc42865216721ea4ece477a161e3e55a3d592a70ef2160e4e4857c87790b070fa42be53eb11358395a25a56c8e4e2469d13596a1aa53d67248d07193294dc9196658459ca4d72d06fad8cb0d42c041f63649c928a2acc6b9ad2c428fb1b318833f87aa0a61192854db3c26c679f47a9926b26aaba4eb34089b272809926b24e8cacd3a2727d5585bd5d278682ddf264c36371551c4c33e3623ce908306b9cd6c4e9d2ab9ac1c2cd5a749058c867ab4e92b655c1e6b1310f2751e3a48f53c6cc62fc9ba4a8f080a962e9fd0c7fba44566e3a4869d35b20b435397f1b101519434355a74c4cfe1ec8f24a4e60e6b0f635c4c5195a25b3383d0c99962e977b0c748a38d92f3a45889ac4d5328e2b1b2b8ef2c48993f518b783c545b851a468b4fe5f013591b3a40c32d2151580ade663a4a5889a163674a6d9efb))
(br 86
(k 9 16 0x7ca0a932945390735c8ba9e2ac91ae83b3c7ca0a5286794e6312780c3433df22373531c559233c1d6027c9256789ac362ac94dc4c809d23a46d779259194a67911227293262a3a4ef29449c54cf82c2c7c8ea1d4f9498f942e0a22b1d12a44e2b290938e9334a49ea97118a9d48591512f17652f949c156e4049d24ca3295290da0c2a580c3424c88a77339e91120c88a0e9343894ccd1b8984d4fe874a547156486491b4fc4c7ca3a155549d42a65e8dca60a46d1d2271564a4c4be462e6668367bec11182bed2612f82887415f6938a8fb0b713464794a4296753c9471d232a514b28cd67d81d6870d89b260209f0a140ce697350d7271277ca2a8694b829c482aa4455f252e0a9b0b6324a551a96204c94dc8c979d24452f8289113aa925e9ba5bed9e1e4a33a4ab9461233519f1d74c549a94a948a3649ff250329273723dd211f4b0ca47c9e4b0585acc19e5d839057789d89874a9c54a2b073bc1753a94a1b1348c538718384ea533943626404cf919aeb644c475354a5053a5de83a46436271520e14b0d898899d64701458b324a91a9c4a4a94987b4e87b6789499e80d9cd653c4c4ea023e52944d398abbe9613a45d0541e2a8f0c674925435137c9433a48f82a9e361f3054e4429133ac34434ea9d077c450e1df453a846ceaa92dc4e67eef498ef25282cfcff1529701093a9937a5871153379fb3df6c3)
(br 78
(k 9 14 0x619567d99f0704f3bd1761966216b345d7e8f13355966e91078da1642cab7d9172addea3107202a3918b13249ca949aa4e2db359c92792be4e989894ce4548a33f99f077d823c9b31be53d136215f6cf8dc343bd868589324a9b9f6c31136481fdf6c94987d9fd86858d90b3bc3da9617f452a67f3be3632666fb888bf253132cc0f6a90f6ef99a36c323a36922236933f8832fc41b2666fb8382adf642d671d1337dc45d21f70746c28587391397dca446dde4cd0746df642c55bedd31d11b778c321cab27df71102ce27358088cd9d3b7d8e94452577a9480ac49185093e6bc9452e6a4d9df398993f27e99c45f62fd0d3ec4fc4c55926ef8dbe4137258d89b89a024a43fc1c26c4dca67f39107117db2547150b31139ca4acf51880c5cab2267db3e0e0f655a3617e717dc1c6196692859ce65a1873935d42a30c38d8359568d8717db0e0e759490b3ecab1871b0bf5599f0705faaccf32a8c20287c5ccf6190722f13558ab8d8cf2ae1759528d7404898a326e4685c9424cc3479471b0a361a364d489a367155894b5df7071f633e16e95886ba4a05d50c4cfb9ca8c30c52cf7132acfb9a894c4ddf071134e50f61c6df22acfb27e91a4f0b13389a46858ab42c26e2685acceb471667c8408bb133bd4244cf90f64cd86a1418fb42ccf1f689a16b33ace455a1633df659a7c2ad8629cef8d8b385c3e22f5)
(br 82
(k 9 14 0x1052267a9f6cf19e46d2555921232e926e2dd561d51f2517f1b82c2c7d9662d90b3ed133f841a1546236e944474a228311b9b96641617471f6c936c54899f68d9133edf216eaabee223ec85bfc445f68f46d9242cfb22685939325f737127455f68f11136aac88861946c98b91555c6dea05d2add3331d30b08374a22fb46c558e9496168dd1c898ef23d8642d670f82cf48099e4de2a1de6b6190133d662cc828a35f925445de59cde16454cf415f622e82b0c8aa02fb10e8ba0b0b47889a172522b111353be2b072268094344cfb10143d12ef85add572d13b8099e0e97fd6c458e98bcdc929d2ef48d862fc74a9d073be3649c99a4e7f2228387f24dd2a9266b7236ef0ab5bc0474b3df617e82a3c828833ecef55adc1cc67a0d564988299e911fe479b566e911733c928679b5d3059ba360c28abbd56a385c744550145ccf0a38099eb391864ac493a730133c4e6027f19ee9156b789864a8c83a265fc543fa328ba9c61b3e3626a4d63614b51cd6731524e4d6725bc0456d3783b3df70d)
(k 9 17 0x126a32ac49bed0b10111141df685b5d260fb3bd0b44a8d0755afc1de83a4e3645458a0246e2a9b0d78aa02ab898d741c4f9aeb122228c938dc55017d88546d253a4559b4475d31585adc96888bed1b9e922a38ef41c8da9e1e80874c555b48c5f94e83c6cfb8eb0c18667a84ea7c91b42d9242e0a09b50966067ce4d64da85021ac7c99e64a6cb35cc4c64a0a888a13a4d79b91e44467b2572126649b47f20264a8e530b083588cf3e450ca6722c5ae4bc3d99f2964bec1d622204619d65214e6bcfe0a21e6ba2497588972527b455931b9e8b74d467c14f909b6798610794a2a93136cf898b745ccf85b244d4a9ad91661847a8e1627cd77dac65a33c7d9133eceb290b7899f68dbe497a0e1d28b898d730e367dac61a10b5b9d505049c6e0a888a344485add12444b74ba2a0b750c4c88bedf33d1d21f7072de5242e0a20efb7c835e1635df6b71f7073a5632d4a86ba4c26d9e85952b31f64447da26f98aa021d5292530585adc7da026783a9ec94acc3db3e16c910a22455be4cf888419fcab8388ac2c2367f8abed6e27cd743dd24148509b89a16cf51ac4faf5)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104] [102, 106, 120, 96] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
