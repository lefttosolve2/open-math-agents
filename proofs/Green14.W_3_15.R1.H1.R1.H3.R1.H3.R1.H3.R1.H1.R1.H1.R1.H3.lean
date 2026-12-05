import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000004080040000000000000000000000000
def rootB115 : Nat := 0x17f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 124
(br 141
(br 98
(br 96
(k 8 13 0x5b94548495c553955899d145f66715117214f9943cd2621eed0eea722d565242bde65696e2a7919643cf3498d30ea42a9c34d0e3abb48b3cd3e54c770ea3e8da27d0aa70ea3ebb45be6689a2d562047d09724cfa408bb4c9762a1267d1762ed26fb0754990aa709f8b93355a2c4f9769990d544f8eb44d334588f97e87aac999a69f0da4fdd687a4d4e0bb49bec4387549a9ca38fbaaa6e95a2c9b8bb8faaa999084f95f332d699a645592e5b840a4d5efb21e5b93e2b5264ca9e7305196156ad27e2624c45aac658cb45a7e662aca2a4c41526214791b556ad2ec658ff117355591f20a3fd1f43d5735499d42e8da1a68722c933a8d324c699269a9450a9f5382be6695aac8294728f55514ea937d8ab2dc51e8a2fcabaa9d46999632e8b0f08b6588f29da69f0bf3589f53aed3319)
(br 88
(k 8 14 0x31d1ecb2b625355a28998cb0c4d92e1cc77a2c61a5d321455550a4caac4794ecb10a4cb0cea0ed398ff2268f5aaac478ff3bd26cb15e7f849ad51ec333cac4d888a3c4794e8511e538ee995589b226a4a3c3e8f226552a761899a3c9b28e2d51763947398ce9311e498c63ba9d970f1110fa990ee9ba260a27353a1556444991332d93363a1499a2d969f0a76598614e9f55865a7cef13eab458fb31c22e2629d0a38aad2e06353b2c639134cd1e879feab1494c536458eb47b0cf2ad0479de9326c9f5a88f3bd1616a899297782fd25f6931495a88bcae8a9b57889a7c5a9374be264552977a4d8e21e9b1453c96a8f619154c457a268fca4a49374cea2a2c4556f3)
(br 136
(k 8 14 0x3ed5e8b89f2264cc49beeb6af7991f23ccb16432c8f99a7c7da66f343c3e9f60961cd7d5376ce5568d22e44ccb4b8a89968ba4d5a4f88f47c8fce411f6565c3c47a269f2a209f36d9672ad5582bcbf4991e44d3f491564fce42feb69ba274579ad415653a16325140e6ab2be565d899abde6fb0bba2bb4879764fa9d1a13e13f377990a32cf327d03455aae410e8f699176583ed967545d260b51455a8761847ad42d51f2b23e23e669f1970f558479945f91eb579aa4161a38bb27d0f99d16321338ad241771f43edb390ab29e72878b72fde622eb5d6c539573351d3e32c4d93ea713ebf5dd151a4fccb0672ec9f3088f2fc9f8ad2417c8f2fde626cd34f89b22c9f5dd1444d5bba861956659a681b2ce56a99)
(k 9 15 0x5153505dccd331512620aeb4cce432d5230d5e4d44cc553e2d47d987354a41756b15569291f6a2a6b0d1868f9337793f4cdf7157985695e47d56790f35789f55a347dc144dd1f1a7073ecbe658f313ed377ad6728104d8f3579334fa24ba09b29d764cd3f194d50a2ec4991f61ab41e646bed266191663abc2366ab9133459da11643cd5861d46595ead099abdf6f349aa4e23ecc315e388ab2d50b2b1a626ab96596a4d50a9f045add362d53e26cbf44cfb5793516b0d4291715e55becc338bcc2be66768ab18e998c74cde6af7d8659e6a92acaf61832d2e24d5e5599c2ad1ef31e69f5ace42fccb299051e4ab1573345832c9e5f95e937d8512ae999d6796193911e2bd27290932ec556aad40d443b51755887b2c8f8cb87aac9f5a91730c459867915b6195665ad55a2ec46b2c32d1a9b11a43d3679adc45d769f16e2d57621e9327d9623d86ad44855926494e443cf38b917498f343d86711174989b22c87a4d86ad548f32ec5b156538ce7993e5dd147989756891a76cb34d3e5dccc538ce1e51f569e6eb0ab32d5a4f86327d76b50c626c9f13ebb246a72dcc22acb729cd33b84fc8cb746c3d333117e5794e5d93e225862055630d294149f2ac829059ca24b95b89f2a43be728793e8115243d361db394fa259609354845926a955d545493a5b8cb4990f55c145794e23f2b43cb955a34e211aaf10f46aaa45aacb5097618b52aaaf4988baed3e890bb7d96a2354eb94289712eb52ac619fe8f9deb712e4d96e55c3c25d865f8bf558972154e750c3b789b3bd26256ab8f8c32fe8e670ed5599669a7c26ca71c4c63bd1651c39d8c50e8e5f4faed3321))))
(br 83
(br 143
(k 8 12 0x26ceb15a10ab13053e13e990e6b107727e6ac12564ecc64fa46aa13524d82444934893c569355649395a5ea24d40e24f48935879cea6ab0c12b4c99a919071a3a5e4251c4455213d3f8cab5d62db3f242304739ad4e1ec31124293251d225a8912b44a52290a62991825b929485314c9cea627c5e932ef17a4c9567110a4ca344c8997789aaacaaa64e27315a445326399838cd49ca2298c3c4a8289c5124cc8586bb19213c8c8b19a96e770bb4c92260bbeaa1264f1dea211964cec2d4c9b2aaa27cc413d5a2ecde5f8bb468469126321a449d436a1d9335a984d53baaa44ad04db0eb30f2b25faec3797a4649dd45353a844d64a943b267ea3)
(br 152
(k 8 12 0x3696a51cfc9f16a45d46c926a5b93554d7e11a6f3262e9110a086cb2ec56e2ea3af86491165d7d521f73f2570f8c84caec37895d7d1ec909988a7c9dabf0f69848992870894ed1a5e93264aeddf3309fadc469df17488ef10a5ba445ba6576093a8aa4b746484cd55b291321a73f0e6ef5d839912428f2b12653e30cd3514514e26d1a6b51074fd1738a8d9234c13cc6b113eab132264a257c9b3be2ebb153839451333f88add22ed)
(br 134
(k 7 10 0x51a244f97e910e21d4998887348d2228aeb0934f88f27d16244e687b2c7593587b0d634713915b2f17644c9328d5b513886598675d1c5196ec916e4ca7c75946ad5884cd149fa6f5126f4916e64ce52315)
(br 125
(k 8 13 0x1114d4ed223151823192661d4413238abd5260ce411960d15862fdd74708295658cd4588c12c6aa2bea31999845a2260ce428e6f518aab41d48ca6a6d4984ac448f095a2a66711264ab04e62b4c109ad44e2888a94658345222b510e5eccd1626e97a6a4f25e9ba2c5462b171154e6be446a24ce3221e6b3f51b2416237c6666485194e5da4ac27cdd394fe2a2fcab9aa44264a32463214661d464218cc395851d444d8ee31d7e7257c3795f19998a319651a34c32ae6abb)
(br 71
(k 8 12 0x9127d0f11569bbc4cd3e878d377c649c93e648a3cd529a4c1c51430ebf3564935879539c869a7c8ba3c4c4895a34d928b891156ad3251622c60b4d3f371564d5a62bf353b49ca924ceb24e6a715609394d6224d418e6a3bd19baa2b491de9a9598cd156215b192348511139956619d6b10d330cebaf95735a8cac4f99211654b2445ca964d44e20995bb2c5b899548991f4c64fb4c5b8ed69a6aab489090c21f59222cafade633acd427e27191321f66aed15a4c9222f47551c558216e4ad1a77c545196e549df2927627c8bbf897a666325e8b27e267790f2acc33ae571913e548519235131cd56355)
(k 9 14 0x1125d2149f8bb779160af54a4c8b1d6519768921445d9228d768da89c4548855c93351c9f28ebb4cc84388e61b53618cde0df754e48b9c59621c731a66f09f18d729b4c89b24cab0c6bb22d5a22ebb2ac55a7d0a17f3f3bc469931710e45cdea922c37996898b94d5de6351a442a4ea1b43aaa50e2a5160a9499d53228c4ce32699bca89da34cab1c449ae4eb35488459194fccd0ac10912333b4d477a33335d8d34641eca3afcd59226669c1d1309f89c668e24cd32aeef3fca4875d466b5f9583fce28d10ab91762fc9f266a3aee42990ea113999d6321ccbb1d5321d4458dabb42b042155a2accb0af3be2ea33acea4fac42ac99049ae632c14f899a7224c632ae6b6f7f8d3779374a46095b355f82897e41e2ebb1dad39fa46aa6b26a5645c469d64e345958a3d74324e3451db359b94713e64c1ec24d44166b331232911a4895b15a4895a534709143c4ae66ad326a615a60c6505a3cd48793e48a2612299306561748513e48a6499a8ec18cd148aa6a264ad589334d62226ac960d26f2092a92b4c91339c89f4a55215e39d1c9f4cc842ddd626494add4657c3b652b74d596698bf18c8b27d569115242849a7dd630d5e10a5695cab45871214993981e9cc4ce1e6551ac48c8639a921212d31a6ef4641a6771266322cea55cd6660c64395735768ef2a454b4ca3146ad0ef2dd16918ab06aa7d))))))
(br 93
(br 95
(k 7 12 0x7b21c309173ece29322231e1231df64456a8d1364f884a2e715188ba8d2ac91261dc8722d3a47c49d26fb4ab044d9de525550ba56ca4659364c46492637d0ce3518b8ab06d22d3549935559c449a6c28ce265a35f617265a356a912621167dc8c9328c558c9431237dc64e228ccb2e4711469546915172914d92d1464c54349ca5de99)
(k 9 17 0x4c45ba4464a145195e7124298a64a18998fb045a8b561a1e424b50632f93338a642dd6a9520a1c6125a89325586778f8c3051b0cee712de0e1feb531c4389e4d5fe9113555455d452247c6f3fd461866f0c343c7c96bfd8e7110e21e3e123357f95157a55f608b2d51749932913044cc9145a862663e86ac5dead22e305da4456a27c4f9850911ab52525763296a644883060a933088d8488d5a9de3e1db3513e2d63e8d34e0e26b43085242754987524317488b1468ff4cd5430a125a9331f099132c196a6aed091498914c8a324d632977824e7fa14dea3085318634ca5c42aac24e6f1325a97c8ca6b1f2329abfcc6931325185de664d511a8cfc9abfc123539ac7cc6132ed1539ac7c48864cfd475138a1c5650e338872788724dfe3cc993786d57a35f6b90935a93116b0d618afad4852653e4851757899878c32524cad48ba425a8da5e9224c9bc44922428914ca7c5a9862dc851c45ca65db0fa188c8912668a710da48ae44543696a48d45e645532af97c46449cae42af7d890b0c3b94376c3c90917919a6af242488993b68691a7e0e2449918e26632712625198e618850de89244888f2448933cd225f5a9110de2f925335b16a1b44fa6632b912184890a25864c52124498c456a485114ca563e2c48ba444d5da9085aa35620e24cbb51748d550d11741ca9a65db31079ced6a024a46a66f4cc7dde9b034ceeb50ee2648d4b927338785184ee3269a1cb74cd545b947968afa1e6afb7f876a6c37a8c48837a4546bd15348adc2d4914d894a666f51ac42aea1ca53b54cde54d6e990246635350e2e9377850cbe99088a0a37d0ea3174242649aa7291aaa6211ab9172c7a1bb44edde6991a63847276ef0a68d5cccd3ecb))
(br 118
(k 9 17 0x98a44af15ed3126648ef4393e555314c89c8e28f1225561e51d3e995e82c56a50c38a275348a3c16271266aa12677a191e2c5118fc3c58a7d560c9518612c56a8f0c951c7c5e94747cc6446570f6193927c2f4aeafc8451c448fb5f31ac44e5470fa42d7cc61f4891c57ac90e657cc62542ec4ca5939a9aaaef949133bd390a8a8a9ca6257649c57a2bf1123f5355a4447cef23e77cacce24288cae1e4f85108d3890c0da3ba4d132b843ea6635593522995b89cc7cbad0ca18912a432672bd2429a8bd2a4919cdb63e7109ca62718fd6c4f92616a5ea3d87370bd48bbd8e14707049d165e584859ac4c585029085d265624e49f88cdd5e9b15e2523989949addd64b5294444bd32a88999689994a2291162b093288abc48881b08e288b1d3647c948949518c9758f55088d0e3250e5a9aa7c779354b5331de93a191e4b5358fc3c123558c91f96a6ac95188f2ab1f26a478c14463f2b286479358fc3c96945888c19aa7d56b91365585aa64ab0ae99ac51e2dc574b8ab11eb11de7fa4c4843bd4655a056b39338a3155368c151899305feab3a825cc7979de9b1821c5195e962a32ac558b72c68e8f05ebbd364c477d0c238b13ed55462653150d6e559435442dcab369434c8992c4ab99d545e96218f435bd1d1e430b5319a606faaa8cab7f8972c450cc62f496a3779ac5a8fa7d83ba5c5b93cc7aa82c6ab17778fb0ab3683ecbd335506d3398f437fa4d221a613291aacdc5e94675d0c2f4ab6994626e9ca6b5518f311467591763d0c875b1192352da19354deaa50e726b025bbcd35e899146ef589192348ca6b555c911234d355ccc4dc4dd0e2e9318e233131732334d3218eb113563ae4c6133195ed1d3ecb)
(br 88
(k 9 13 0x205f62668f3ed5e47c8f13377bcd8e932121927111e7dc641bcafaabbe66424fb1194cade3ea304d61e7723c9f8488fa5caf23df6234ff24d32ab2263fdf64cdde4cd3721299c4c3fe66fb21218df71f266ef518fb11e779f675a2d6e1028887dc7e6a6323f0d1338c9339a93531a7d560dea31265f0710718fc6546770851e63218e6f5ba3d86ad22677a1228c8b23e97a5df60e63b8f388a4489115b08f3889f56a3cc6711619c735acac5693f15059398b5234ee3bcfa914c91722e913acb52124c867123115ac7c5a9330f07d2d6225691f4ca7d56484b515a6f12e25cb7a8e675a8799936f51a3c27ec951c7c2eb198fc3d8622f2b0ef4de2e2648916e7d5a93f26ec951c548991357532848791f4448fb135ad1d5e9b0b74c92616eff24649c5d2209b379dea322ec756949127173ec499de47cac555dead0ef28c938ba7e2a13e4796c3ba6e7317f4f9fe2329147a2c7f86743d261bc670ef0f4d92d12989a8695de444d4321943399278747ad44d9262d50f47b0c478914588f63bee8e1f628c48a4eab2f28e95a3c1468f3083c8c2328de8f2227d54a7c27cbe28c933b92b2deafd0d1f0f13b458c74988751bbe66cb)
(br 78
(k 8 12 0xc240c4c2b54743048ab69295a87170a19bd363ccad5f91ec30a330d1e2b5de146af0ad63c2447b0d361deada6ea33cc639470922240b0d7e1228f18eaf0c79c861a3c61946afa8ab49394796afdf715079984a3578f33ec2329123261479f6c72561848ca5a9947b4d722a2fb31c3fc9f266867daaca191ec356ccc1224bbed363ec8ca5a9951909146fb63831d229b24ca328e9f932f35f856cd5532c2489824d8c13cd7e7d17e99558446564461e519111d58e9b08f758c151840a6c8f63ab5871f)
(k 9 15 0x5ab25362f59632c7fabefb5ba4444ca36398630cafbed6e3ecc72d55e44ca330c5b986fb5686b3ec5b96a61a3d97510910c6b50f37da5c731f62dd6ac74d8b92342e5f6c916a414f37d8ff4c532b75185b31c8f0813fcee47a8c2d52e193534fd46152753258e9b61c7c26230a65362a4b5659175c85797e9913665aa48b8af8485fc8532b93a9172e45791e2bc40a3d6b1316e55572ef1175c85ba056a3bd32bf7981deaf998ef518a915eb75aa055a2e48ba6c2657256bbc99854d5456bbe2ecb077a8c992b62ebf48826491558731121f72b4c99c3b9327da456e2a4c31922ac8548ad58e9b091414977d838a32c115140922b55581dd52eb0e2a361ab4136852ad6a2adf610551984b508a5456aab99890922b74cae44f87dae47148848c14369d43ee7ef3265462d58ebf8f8b70b722e63abce22dcc71f663abd0211e4f95f2b16e63c7c5a95619d6e45d5e4f98f37888c748a6c23d523a93e28c9f608a92dcb522e9f3fcef48b2c304990ef40ad5e645cc14f88ba8c3ede68ba35921964d8a37795538c5ca3aa6fb48afc61a667d8911134dd1f3ed6e77a056a545921f68b93231951459c45f95e5187dadcef5aa046597e91304ba15f33545110a33aea28123246546c13aab62a93)))))))
(br 117
(br 136
(k 9 16 0xc32e495a46439233aa2e48c3acad35609234ad7235c659fc65a7c958c16ba3e66a70a73a9452d48d4c89b256cb35de62acb91e69593e87b2c28e7e27e9b2362ed70754f93f43cf246a9e7a2267db1c23df655ae4a704fa9d1e14e9f55b5c4bd5f3f8afbcd1e18e790fe650eb194fb2e66b114e6b89b29c997d8265ae264b753c347dae49e49c6bc5c86cac8b92baf81e55a4cd0ca39fbecfe22e9b099ae5328bb2c43646a74f93d49d7e50cd787aec5b9a699855b5e4e2fc87a2e2c51ecb35c23e2efb9e89b32ca7196618a769a3e571528629cbf7d858b2c4db5c4c9aebf40897adc95a9c50e469791913e5dd245d93f4393afd3a49c7dce453cad0f16e1e499d4562d7478cb638a1c3c98c5d331435d94950daf27558a3a1f2f1434f51a50d194c9434fc8c898489324191f5d2e345a1c9c1d6829e8cb2dc3aa2e9f23ea32b5cbb4939391875195847ccd3921a4348f5ad46264e55146497a7f357d895aec1073f7dab444e2e4fdf6b14d90d26656d4393aadae04ea8b5b51a861473da7e27275f89b26719256d3538bf1da5456b432662d65e1acbf16a8f93c4c4d8b23b4b5358b547a1b2b2663265e4845f50d4190d49d4656fb5cb3c649e62d4c329ea211ec309979afca7176282995f8f32b58653d853a29c3cc8f99d44898d799951add044d97e504bf5191f4b0c33b4992d4ee16260bb4a0a64b54fd0d5608326c93569325326af30652d52a26506a313246546a749c6196b39868b52728f0837d88344d172996a1068f61ab58e4fc27d329d2325764ec114f351da53cf446855d05f62ec8d4c94f21047a6d9e2357619c8f28df62056a53d45731f)
(br 121
(k 9 13 0xd74bc30e5267cac959973328e5d98a5a8b72e42657ebb13f4cb16822e45bb1462ad4588991fc8f62b0c25aa8ab586cf95894a6ac31614d8c32658b4116a6b8992d58b390ad1129b159569c68208156b0cb5a889b58cb63f0d04c96abb33d36434b13159609b31682ab09b18655b16830d155908609dcaba0ae63f0f25e04fcb61b0f4bd964bc27e9327293336b867996b511ec39592128f61272569875109e43461a74c62b69b4fd063f1528e979474bd8a4e4a3c85154a5320c74eae4bf09b5b97e11f2756c5424d325fc7c26c8b5b88b55b168210248ca4b0a929ca5212655b16827922a2c58a8b12b11e2b58f2f8a8c59c89b12240ae4b133c89102c594d456b132a225a86d463e47e2a23c4863eab2ed724344dd62a3046a0562ab6b8b52ecb108f94a2aa96589ea8249c7c58926cb1210ff155e86726e7f0ff3f58b5c2ea4ccfe3ebb4d9150b12a2a94787919ca8a628acbd0f49b2c2a33747899a5e54a4d96c713a4d996bb1324e8ad2d51ec311e304b526e8fc3526129a5a6e99a3d1f40aad8b17)
(br 101
(k 8 13 0xff372672f13397c6423e6f150628f34713258cb61a584266c2bf27c24476986b1aba3c2c51f2f8ac8c56848aa4ad29e7216e2453260ce51eaf8a3a9ced5f8b128f15172ed0b9afccd3e0549c454ce6a26088b589d458a72505518aa4499a2aad97c4c266b14ad1e48d334f8ad146ed1ae56b144cd1e4d82bb5d46b105898e5c98355488a915240ac5ae56a4e5f1722a5d94327a8122e8aa3d6216275152631271711e40a658a3044cd0c96a2eb122e48532c55c84c8f2bb1231512624d02175594f3314cb149aa629e8a327b4396ac61b0f)
(br 96
(k 8 11 0xb976cac478992ad731f09da0b5c2ae72a70ad1aea397c5c3b53e156c59c84f9da53b3c33c45b14a79caae6b1322e9a8bf97a864bdf611c5b94e499758a12b47c5c28cb11f6ad67cbea24bc61a3c2e8fb39b3c9f9989328d438fc6435cbf29cb95d8c3176b908f8ca72a79985c94efb43c93c5c29e731328a15b2fa884fae4aaab6671967913227350b74e93249a4e2acbb99c645ba8721132878ab89ce58b05)
(k 9 14 0xc593c1451c9f2ee4627cbb938c5132bb95c3418b2748529a893b1309935d761869d26cab2658a11e5c9564ccb4265366bc85db0f09989accd9efb8c9231323ed624c551629472d59f2725aa88831c4b9a0c7e1a50533898968bb33e6211f55b14bba0a645d99e1573162ad44359e47b0e1ead0ed6790f47d761da4caedae48d0f44c1870d9fc7d4e21e43cfb44c5487aec87bb42ee1a156fb8a81c6a6ed87b5c4d85a98d052ad0243515077959af0f44d32c50d391a2620a55932d387a9d6e14129ea70f23e14155a058a14e7dd459f1316e558389231f6392b15667c4c678c351c7c639374788b186794b4fe4b59efb40c543ee4e29e1e262891f7516784596a205f7270b7a0840d06a32b6290f1f72b8a8b52a240b0c30c9622551314ee20547418fc355b39087a2a8149936588832428ca5a9b2428ca4d722e48f18a23d6a315729b69887a32c50969cd36b16b91311347d065d22b232d57e2f46490f116c958b3cb90ed122cfaa83a97aed1dacf64afc7699e2928abb4fb26e38c5d62d751899252316731309b09bada658a1724ea6c4ca3cd776c3c314b126489a44c94d97e274ed6bc5489889a1e9b35d6243c9cc4c8789d6ba4d8b055b8b122a58a8c4c58a5062abf11922705628b52c2a0a662ab722e26641ac626c72261368124d322929b1273104094d4614d27518b917273131514e89154573197d820526c55ab3d5b2f)))))
(br 135
(br 101
(k 9 16 0x13144509132d3156c1111479a609f3acd519608c134d57331fe28b313393528b313c88ca3c9a926ff609433cc2e52250dfe9907fd0cee63ad431b0e5a53cc31118b849bfcab6199c9a88bdd55d988c328b17889e448cf38b92b1264f2dcff4c92b50d872d28644e6a23d724b45191e4d9272f86c243e8ef47861d0d3555b067a50d1928735232b7c443088b9bc61968ef286aa9fe12b90a9464ef478ef4f931444fe1c51911e5f398a31bc711fc38aa455926519dc548fe9f9689f0e220d5277a3c0fa5b195528c88f77a8c559027f60d1424e6284813c6f2ace62fd0e5a1846f4be32126479e50988b1e66b10ff608b93fda650cf311258ad413e61869fe2549f5ca665a4b4d32c47796e3cc1c53743a0917425630d1a6ff1322668610ab186ae67a2c4539e42c5112c90930686b921222446a44b196b1e66bb0992d66229e99242c39e931446661569dc84adcac2d6b622e8d22456e2e8198dd4ce06f48c95a4e1a7f9029912b40aac436928cac445d62204734c8a710215c639188f26ca737a648ba4e1a24d8e2664ce2e8128250d338ba4d57313c8a726679a4c54a7c16a81959311531199aac4ace62d50220499c45562236f24d7213e9ec85fe99698932829f1322654e465628f024e2e0c237d0666814f899906971fd32b913e4d52f49890d1d32ff14e1fd3249840927214d67a4d5114651799aad82c51863fd0d4ca6648d2b5d4ce246a3d241df459588f99a5eb11328c9df4107154c44f21e648d32ef16e3cd261bca34c9fe558a7bcd3363a444c96e4ce32b196877a647f9562acff4cc8499899a574951d3311698d3186ef4643e9261533327b2b88aac2664648d3b2789329c53a64c33193b4fbfd8315)
(br 121
(k 8 12 0x13a5b1867b13a2147125a98a661abb18647a1a454cf6391533cf6135133318392d77c3448962c75d9074549a89f1de831f55ab4a18932645bcf5332ad621213dc4d9e48493837926a1cf642ef5d82826f778a09bceebb2825aaae3eb911330c34d3f3b2d89d0b54f9114c5330713e4ca6260bbd764cd0744c9c94f988c11061e51e81132771829fa0c7d56c51865e8ef0b548adc778fec3a38a1a7450e4650e42b9147282a3d6e5a50c84a2f5b91c3576222a0c8d2f2b669cc58a20450e42b9434898b144e1a4bd730904853abba1b0d9e51d234bc4b68e5150d91bbe2a0c35892d17651a242756e5d9c6830d095a0ae4a0aae3e9b)
(br 93
(k 8 15 0x12b62a9cef1fed711f539ae1af23132265ae54d362754f2b5b9271de5ba248683ba74ab31e3e434ff959c44ae1a63cc47f98e5593a91568ef23ea71325393ac51fed760ce40774e932c513ad721a4e884af41be1a9991a6d6e0c34489b4c84cb5d56638994e86f2649d42573410995598f310634c8de3bd86b1568ad0ee41b144cb5c424ee3b48362aac3b65648d06082cccf69f77ae583430ab3154e13620c7fa9d82132535cb165615ac1274b913a9ba185ba9c6293353aacc716a4c8a748d46b98f8a1a64538af4ccacd305692a9395bfdaf110ed4d9332654e62888ccc3154f23186256c34d94e2658b454e83066a88ccc304c39a95916b43889db2b55876d0cd31475665a10e5593ec19aa23330ed958c128a994fc8d7216a565872b0c34256209b96a650998c8e1b07)
(k 9 14 0x608cf9c8a715ac79d9153b4cf2421f582a73d8b709d488b74542f58f1fa089d90ce47695d51562264a291586adc8ab1e832f26a848c529c84b3e43074d84268290c7c2743cb168258ab48f88fa2b415694e4848162ce49a8cf26ac590c1c54d357691f4555a1025324c8323e18e668f628975382058a9918aed29d3e22a7d1419a94141532c526aa79cb055713043ab447d5aa3778273138a99ead0ef99a9cf60c5a1a3c8329c90a66316724e4c19ac4d5613a1cd322ac711325493a26556838888725c8fa668f83b142228f9999e33cf620c2c4c14451e7f55ab45591e13ab726aa99fec19c890d4c58c3460cd60e2749a98aab27a2ad8aff88a9e5618d052644c58a5899ead09d77881486261027f2de57391533be4621b1f19e57071328b9630cf4b0812748f3fd4e57114db0c7699e539ae13d95a9d6e29cd71532e5329b14e20a98a9c7689347867abd025ca6d332b978d713e20a77a3cb953cec5b8934793a2dc82a3d4e26424d8aa75ccac0ed95a3d8a4ad3953aad8226230d319e9314d93355a9c0fa86a9e562e55608161cad36cf18612d4e0b990a62994d84cd833555b160e2ad07156d7136132b52a58a538cf3b4d704793699306923b4c3264e2c529d5607329e7ac55ccae22d3))))
(br 147
(br 121
(k 9 15 0x16b1516acf11e4eabc4eaec4793a4acfb3f88f4a4899f6524488db4f47c55164a4455028f3ed5e3bc3bd468111f1f50677a74424b53f9468f67877a75764244f8fe47c44bb11e8ba272914189c5427e822d6a31f5582c4cf84cdc58a2e20e2afb1628abbc94827cab3ed062a67c4d8ead19e33e2644d1727aa4c25de2ac3db1c1ee0a88b3c94860ccc9982890a829327e12bba190945cab20a8b83d9861288a74848d644556b1069ad62234c499ee12cf4786b28c5aaac5a92113f4182aee3e4acc72c455c7c1be1282a3ebb7dae4558b95d847aad298b8ab2962d55654499a0d17372a21163fd966e5ccac2d5565dc7e2252451e8a831071f1161069d57976558835258efb1a623c9d282b0a055e16256a2d496389930576ef8a8b52dc2965b3ed261f4fb102b527cf6af06b49b1c2d52616b1727cfe27c7f63aac40a222ad822dc88aac88a2ac758a2e26c508b8883f9528b162fb8a88b11695116ef06f1f48b3ee2a4553d84d853a116b745c4256e9515e1ad62ef4ee5225228d6228d9f09054b1517119b91f071a7abc5793e9d22a8b899a2c4cd16a926622c522e53d434dd4988ac556d7)
(k 9 14 0x11ec119f114e4102ed102cf5fb248a9152fd264559225e8b5886b16a7b67ab4a08ed132cf8883fb142d48f679da0815ad25411173562c465645418ec52bb1fa08b594d0cae85ad46ca1f48b9ac455a2669d47c4456acf1026084795a815a95316588a7d321fc5f2de4cd0a8f45b1672ab07f9fc935b8569fd560b131506ad638b13b5462b456a4c3f862c152618aad45adc64abc172ed64a8c2c29d4352620a52632b0a750d51b5e5e44c40abcc71261fd56638ab51c7c76b5c4098263841927055b881102b730556c59cbec4c837a74ab6b8c72fca8a6317063419de2d556505730513125620d23517dc3418f2d389630956886a6486a2448932a320ac5071848a3bee1aad9c85f906c535c7d9ae62ce417f198b933848bf3bc498de83828fb23e4fb14bf558fb3bc499173793e91c6451a4299c2412231d06ca2653f055cd0d822b4952e4d70ed5c83389fa1a64a34e9af230c535d5645e1a18a837f8771da835ccae22bb0cf2ed8233cbb1df2f2565d88f67c45723bc08f95aac559524ca7e27111134ad525d8899ec8f2ed3e2724fc4d56c1628adabd2f2dc28e2ac1445aed3))
(br 138
(br 121
(k 9 16 0x19e9b3ec6192b5bbbc1fd525696ed7056b3dde3ed1f23eb71de3895acf4d8fb6b85599f133ecd725ecb19e65bbe969715b10238a6e5e2e74b2535b8b8436132f1362fc7fa5c5dae0869fdae5fcfdf607d1fd7f57898a89acfb0e24a93a9b8f8ada462829b8fcfc05fa05866b9ae2e48ca0ca6274b77a8c2ac8b18a319161ecb71468177d2e5217e6b9df3d0a36b87f7d9df2d1ae4d9df298b86b9f64fd376d1164d9f6c5141ad87b21a6291e8ba5bbe4617e6bd6c0e25893f40a8cb5ada6e5e18a4dd143ed1b210734d9deb50fea296a90d2c4355a20d8a6bd5e56af17e659de09177c365a2fca7b2ca5bbe5232cb3a1a7d83896248bee7e9b09fbec3fafd3260b1646484ab16245ca0a64e2545230d8faec5581c556d711125d1e3fb2d522acbb1aeaf15e27caf15eab6b9f74919e6187f55888cacafbed5e8313e1628f45b2d8a42458b2c8b2bc30cd653d162473db0a74608bb10246abd8a3059745081569764841eeb695a055e24ccf0af2e94656a05632977ccc2673f53dae23c47d3d960993d936af282bd14f4eb0486902b577851b5c5496aef16acb978b72a4ab1f4c105791f47a28c1a7a6455ccc88b0c13665c853288ad656d32b608d62d6e5e15a7b15a8b7792d4cc24d52161a7a4d632f6581fd532d09d62ccdf62829d89ca4cada7861d2c5895a8b32e8f2911622c549629365cbe26c7)
(br 101
(k 8 13 0x47c4d1715248d2b5b92345d2b62d3d2f16116a8f43646ef21a1adfe19cbf0ad589fc7faa42b51660c662645c609db19918d71fc56afd2f0ce3f8ad35d52ff272efa5a8c949578b8bf0912c6af0d9194152d3923262d5c4f94613e51c64c5abcedfebb0be51d1e11e8b4f849b05614452e3f8a98ad17d176108bb0a3c28d1e55a7c47cbe32162791523984fa64b147a2c568992ad524fb058a1fc8ba8c51952731525690922d63291222a4a36086b9fc61a2d628f77ccc568a37f8c5999370a9a7ccdf62127f0e2931394f95a8915ab10fb2d6a20e34717a5bce45bab5169189b1c27cca868710b54cc442654e35d5251b051e0c1b78b7a7ce4304eb2f1524c899a3d8223e8e9f898b52a44cb05de3045aaa44183fc8d3b51d3e5da65fed3)
(k 9 16 0xad1febb77ccc3bea614e4a91eef61cac478a7132bf35c20d32c55dc8c5387f5692b559211de2aaad4fccca0a772351c4c11f24dfeef0ef49cad235d831646959334adde8161833cfe55ccc33d0233d36af19219e816186798a8155b1e26176578ff2acda2ac531ecfe999c4458b54cd5e811769118620c47b0e3e99b1df61868fcac2b4834c8a747c48b5d76264d769c8c4d899628629922d47f56d2d5e09194a3e9b18aab639a7130c34c9134ac4dc8d5e47c7fc8d7647d1363bed6e35c9dc7c102d347d3647d4e6b8b52f410e504eaad40b0ddf231524a4a09d4cf778578fe67cdc63c7d3617a649c49153c4c3244da6464ab464aa4e2246af038d7cfe55ab43190e55b5d0223eaf98c8b4fc8f95ac748bed461564793b51bec47cfb61aa411e7f28d865dbbc9593328ca3b4e262eca312b4ed1ed3918ab2eca38f8b726651aa5f6a7049aa4b77d89bc8c51bfda6d712b48d7648da61769915ecf24299aadf6c560ce4a08c92055a17e56d454115a5f87b21258a2d4f5715556ccd4614f3922653b24d71236badc538af2d536484a72d58a990a36b93b1332b53b05a72f05391e8fab58a47cd7132c55d91f0b78faac6289b3151e23e3ec3958b726c2055a8b89722d32c5029d1f2fd32c54eaee4635c3244ca7d364dd4e6bc8c538b547cada64f431ca727e1fd469b9c840abc58956a36bcdc61a7e1fe4f6a6670c6b75d89bd2d3f5184d94156cdc2b5473963c7c4ca2e275760fea39fc8c0ce5baad760fe53d4c26d9e5383da6cff374fc2dea647d2d5f2b0ab478d7518a71aea323d5262ccdf711)))
(br 132
(br 143
(k 7 11 0x30c47a0eab056ccd56618ab2ddf6970a58ab99ab499a96c9618ab07f03baae82ad9cd2e2614f39082cfd8655ab44fe6e5cb25f6a327255921444388a340a23394d8998aba1ab58604f5b502544e216e89a0ab45c96d56c45f6c702344ca6cce51c44559730715663addf62529cc1d110952e56b4317a25652b791888a8c5cc1c5692a5cd0c31cb9a1bbe66bb)
(k 9 14 0xa998a4c2bc5ab4d2634d9e812c4a18bf15e99b5d3a35ccb588d74c59f210bb6588133c544b751ac498962bb799a635cd3888538a735da627cd7658ef2ad29286b95dccc2e455b5e6626ccb2e5622e49b6786b1de5fd0cab2872928e4a53d4d686b95dbce430719e2bccf11ed79993f20ed726ef312f6b8c74dc9bae5e6cf1722acb9a1aec839111730732d761fc9aaaab97987115e538cb29d627f1964e94ea96bcce42fb12950c5ca52ef838a72862ee0eef6186bd2cc7286bb0d7548bb1625db5ddf336584dabc77a8c4d9fc2ad72779ae31d9608b77cf53b33055b5c558d6bf26c55ac5022ac56d5ed7296ad91abf26ccb0cbaabbd27290fe4f5295c84c9fc94a357e6595b13f94d0d361415cccc49ca5debb79c5c136af798752f58650ca1c84798f35ba870d1e66987f27e86b95d857bec7d8bb8399679cd42768f176b953b4e6641d3910258ab45789b5b84dadc4dabd62f334c69962cb05bd3d962da7f13258d554f8386f1fcbfa1aee522fc9b20e13abf17e4f8feb9a1aec09f3fd5cbba18b12e66acb0a34bc8f539116b8bb2f42f66e9f65b4ddb231864595632cc94bca73b43ccc21ac7f40877ab5632951947192ed0f390b3c32e722aaa32c55a3bc20526678cf77a8c2757e1eddeaf79ca69616e6585894649ae458b2de6143abac55b291467984e503290814dcbd5acf6384ed932f05baa5072919613f3788847b265eed0a3c464229c9b97b3da65942e62260cd46099755071444c153ce49a86599e1fd6329aaab434d1e638d35cb266713))
(br 144
(br 121
(k 8 15 0x2523ed9f2f06bcfc4cb4c6babe521f6b967cac34caf95935177437d8bb097a4cfe4fac597331614d97226cfb51a660ab428ab4c982b95dc7c5c82e5624ecf64609e9fdf6b1136cf9b865972b10b55cb3e5626cfb0ab5cccc23413d1a992d572bb8fc440579a6ab27d1b3d888d32bc5caee8e2c45cb3c55a5250d72bb5a877a6c51afc65ac51f136cf13a2d53147d434aaed861967f47ccf13a2457e4f51f4a996235355caedf615e9d1434eaec28c834e956d70ef5db2c698fb578d33bc4b93e77d0d76b999c1ca5a7e2e55e13a55b5c63b2e660c32bddf4b2ac57a6c5589b32e46b11ae4d8c765a4e523ec544e2bf09f46b2c172fb9f93fa1a6c4986095eb999a52ef5d8bf16b51a6cab12a4ccb1d0d72bb8fc5c5f8ef2fc5c946cfa587d2c45f8fb5cd2d5e15f2933d8f13)
(br 101
(k 8 15 0x2267796e44d56ed1de3bcce6bb1445dae5391352d3958cd79489f35ddaa30b92ad2e35d4628cab0fe62ae53e4bcd70ab18ab9a78c52a4b997a5c24626839fc44cfe2c4518ff11559115ca7ea206faa9ae4f9073fac65a27cef03785d4ca7c2153eab62a5c558fb828a727cab8389f899fd821fcef14e5497a62a7c1aea927d8a24482a7d62810fe35d5235d8a77ca5173316245dda20c22e269f62822e268ba449f99b1c35c9f538b53fc3f9224fc4dda2d4a929c3f9feab105409567fa7d8ad30995c9f629f1191877ccd234444f8b960d0e2e24653cef99ca4918ef34e662658a7dae60e35cc53b41169ed3e0f2320e88cadfebb)
(br 131
(k 9 13 0x62abccf19e55666a318a31428d325ab3e9626aa71fe4f95e3f87f17c9f45b1666ab13622e2620c8b18aab998c533c3154e8f9fe9714e29c4b956712258aaf95b0c14ec31af4b4b82e6971f518d70e62345141a9c55a4661b14b1840cad0661b3d5e2ac2b2a8aae56b908b106afa9aa22bcff2deabaaa9c579460e2af55b5e66fb09b618b9999336b8489ac95a66559f54e26c35a9c4dae59e2d4ab1165794e172994d91315333559d4539566089b2ac5a956591365599d332b156d762b4c5a8a3bfd325c869ae4b19a6a728a222995c9ff6b156949fec3958ff18a5386327d734f13a5c94394c5e4614e991366296e144a2a36229a94f91a74ab27e9aa46ff26a2ac3fea29a98d2e82ae5f62ac991324eb14559321869d3fdde951de69923608ef182c5428c13163e24455b066aa71fe1f65346a86698389336562a6a25a5ab3c99a3965565358284cb149aab34377ae666bb)
(k 9 13 0x4fd330d799abc7fb4c7d876962fb6b8678af34d4f139ca8c7d84a576132bb8fcac8fbee0a0d353840ca445a64ab25255abc55b1d8b3989adc19f2f47d337d8b934cc30c52e5771f0939797615e53cbd9e8f8af2eca70cf2ee86b999bee0a28628daefb1de3bc4ea547d9deb9a1aee2e23ea315e47d57391564f855cd44d556c59cccc53857b14ed18b33558ed51d5c1f54e27d8ad389b048f8d713a2e4c560c7d7625c2658aff0a7558b516a675c8a70b74ab5c4f532c57faee5620d2b04cafd3a264b55c8990a72fd329d286b9629aebb91813eed4dc8c1db3791b5c4d94e5ccada64f415f4b4d89b29c678a726d324fb15a74714e33c9908d2d5024caad8b3918a18aab9989b156c5578c52e5a72b898b929c4db3c31caf7699e2dcab0b540abc5a952c762851ccc9ecfd4f391729f8ab29e6611b6d2a2cf4cc46cf55f2b076d04cf4095615eed132c52c4cf9f86096255a8e66d70b7488a712a4595eab033a367aff033a0c716294e9d4c89550cb71265593a4cb158218c99a568faac8fa6433ad4a18ce8d5caedf711))))
(k 5 6 0x32d7676c64979962d4bb33de70d12b67832cb999aee4707))))))))
(br 100
(br 119
(br 93
(k 9 15 0xcf3fc87bc41624cced50cfe32286528484fa549b252425daa198884c5d291338c9da7f91985933246533f16a8684d8e73b8789313e539ce17314cc6c8784da873f14378cc6164a44992a53cfc49891a995324d2a1cd4f318dadc22caf9987fc650d69853ca63645d194a44266a226531b23e4a636d31e234d0946d7246d43334b91f1731767bf44352247c48c6d3643d1b435421730f0972265a4b63f0da089714944c6d0b436522844353624f4121ab15c92950a5c49c3fca542cf848b109dc361e0be4bc3c918da6c43d8e43d098d90f46e1aa198bcc4344f93653c6d224951b509174344f5339da6b1b8485acb43b522164a72556a3b53da19a61cd3b99c6e624ac2d4999d8738584ca7c9aa9e671b2764eccf4ce6b251314b61629c9999c5de213f34d32f1276a1c2469bf429da71b04cbc412b094ccc54e2137d50cce530722e85848a7c1cd3e9513944935464c2425daa10af0933b26a639993b699314d5093f498c2ce6a78d939465fe24a989314f4fa1870f42c7d47c4ce6b1744a9c47c39cc499c954e025cd666894fa55e2c1)
(br 105
(k 8 15 0x10d14284c6c4b941236bd4f8fd132b9262b54d886bcc5ac6d271f1728989884c6765b60a3e1e11ec184898a6a6b8385950f232c216d8298cecb7a0e6a95a1d45bcb68760cd6364ec9585b9da3c7e8c184cbc3066a18d31306771b8f8b8c6d0d21a46e63071413c6464ee621ae0e8f24683a625c90778a36991e298b5412a6b91a260b72b3561e4ee12264872633b8db067a13197c2491bf41b6122246d7ec6c3c6563f53612c6b26e370794a9c84826d1f0f928ff15f291225093f57c65094c6360a09ee1ea16a93124e97a3709036c6e12a760bb44889da9d82246fd3ce1a4b5253045c9335688f6096b398987e9ac7ea6e0e12e368fea1276a72d40da3fca54244d1f4dae41029b978b898481182409d676284c19a8ab8fe9b04b3d936a194ab612cf)
(k 9 14 0x1354a60e2af2978abc4499ec70ed83c3c76a6a3b489948a73b4539232983c6c678b763a4a2467531c5792e2258eb716e5798ed51171fcb557c1de21315bc8c26647258785bcc44896b071292f433a7e994884ccc61e4c56b238d887857d0e7ead084ca58e265299f84e5125c9e29987adc4ca52d51394f5328ba522128ca6499ca67e4a517266631b49c2c86a2618f5b8488bd6d3f8d88d89387ade3e2b6894a42858e5f96f3109b2bc92b1e82136b798c3c24c9b286362bc6d15e63a86522fcb731e624f4b915e5bca428652c74b91b60c261646c12e9b8784ba6e364a5092531b45adc7ea1e85a1a4961222c84a369b94abc46e5221b298490998b1d621ecfd1162c5134b89315a7b22e4e2b445a858f0967bcc86a121823dc24768c158a2e661237eac4959338492323216250ca60f2b7ea9ced5790944d8e254a7126539da11ea11e247a9c972b1352626d788f19e9da7b2467987f0ce3fac67a133233ce3e76a6e1ec3)))
(br 99
(br 77
(k 8 14 0x44c30cfd0c34fcae3ee631b3c5131f10f959f630d0f47c2533fa4a244a5354463f318daec8489cc6e1eed017b1b8fa1e89ad91f43e623ec93112a39f87d8fa754a49ca4a28e3650450ca5fa895787d05ad0e7e87a3e9716e6a89ac5d297ea245b90f2fd4645dab3178c2c9285a9728f8b8a92d6261f6b92d43f62e5484ac456a938f87e85388c7c27d1f7ec5d767691f2528bbc616eb1534456e11284a2e76a8e3616a9347c8f8a4a4dfb17758bf0714993751abe1619c8f23e2bf25526366315a5ba0c2bd12a37d9110eb1f0c2409421ec6b1fe232b11fa0a222247f8bbed86204711252f55e5192f4ec92ca45ed056e8903ed22b728e72569d6271504ddfb177584464b431252b88ba1245cdd5ea385875a5a57c941d4815688d205470989884a862bc799cab42e420cf2ad75c448fa2e4ee3288bf5f6cf)
(br 95
(k 8 13 0x3b546fb0d53f5470b17649c6c46c49c2e52f30bb8d8bb799f624c444eaa304ac2652f3859ec798ad3b5f624c9da4e0eb2736a8e160918db548d8f6468fb48a8c79a85773107ea8499ab5f6285763ec3d902143417ea230b0714692245d2645cfb3ac6d46038cc5114690b4a8adc2d22a30fead10b46d262347f5da843faa5e715088a3dee768889377ea2c7f2ed42267111257eaeced4f90b1114184ce227545bdd5aeb)
(br 86
(k 8 12 0x42c89bdc9988f89c5458931465117b85095339282fd4462a22a8f67a0c0c27f2a4fb079888fb84b3d1e2270912b3ee223ee12cf0a99d861958af7dc5506111959f73f0fb93cc43ee7f0b0fe0eafd2dd1e11eb742e262bc99a3c8ba7e7f7dc5516f3099c4488bdc99c551e454cf7d8455e72b266fb1153dd1e455174fc4d163dcfb1ee33e568f9f71109a98d627b99f130c24ad167dc5506eb2265444a4c31b8f9395053f4c44fe760aa30cfe828bc55f647cf31174252e4b5198ac4c8da665462afb5883aa5c891121d62b132623d8fd272ff2bd12fb8590b040c962a1359da0c8f84c4d9ea323675823e368907ea231f47bad6206b4390645a84899d64d5114c5f6957b8a3117131114a8eb4ad42831461fd2afb0309293ccda891d56e7e875c7c88cac95a2efb3fa3e2ac3)
(k 9 15 0x22a1ae3e858b12242c6762bca99497b1517a5789c9ae12cf89a8c2f4af85857a0c49c4e2a435112628aa3c4ba2b132227ea1211b2b8aa0d6220cbd11541abc23e2a8b10624b515e85ecd6270967bcc449ee146889e7153f4456268b08d3ce2a2145511f157ecac4551f1b58b0c479173f889b54899138ba3d2625638a6e8f22a47c45cae22831171358841bf57aeb08f15ef38a9310c320dfb1517aeb7b88f079d0479ce62aaf44841916f70a7a2caf1fde647947151aa798837e851d4632146d598a24465aa22e22eb5890908522d631122af367bec20d9e75a361fe837e93314c8330d1b1d629926618eb41bf484986424c33b906a38f8eb46c19d433f8bd41bf446d1553cbe6791549cfef30838a88344a8df6bb1767988dc7c8b92546cc3132728d90b57bed4645c85858c251789a8c7e91b8faec2d65689bcd2e08ba126b85a8c16b1f8886142546bb3cc5790b122ed2167b2367ea2546fb9f8959fabb2227ebec50a52284b53ee221f649976a184bcd9e23e4a54247d6a0f7959358fa3e2efd047a4e3e2988f1271f5ac44479e63ccb722ea096a8f49c4c1117b99e8f50bedd6b9))))
(br 94
(br 93
(k 9 12 0x41bf4c11827e92e3ccfe1fe7f5190d3b854d2b7ebfd071f1fa798fd418831dd46fb13e2653910709869fe1a67f0c63b9323acf6951a65f1332ba0e53071237e92b4c61e27f2516f2b8a88fbac8fc24958a18ba3efd13f50c1e523cc4883fcc4e30720e1a73179c3c20d324a943091120af44d04e20fe7120d4248bf61a25c2661e545fa8921f2b15efb1331f1221226321caf38c1e3610f426468fadc8fc6c33e2e266562d494a663efd2624a43fc8d6a4d52948e124d42652b298bc1de29b2463891550884ca4ff28e4a4c51f10f98cac7f9e323213255b87dc548aa32ff21285bc58247cfb1828bcac22ea18a8fb3c4ff60ccc389821063fa2ea31ed4278c8dfa2847e946426470d3fc959294d6664d49ec353191bc60e2628911936a647db048ba6a95935839358f95146495bf460cd4c7331fa3f4c7232626087ea64c17d9cc2867e1bc878ba8e36a7)
(br 105
(k 8 12 0x799fa8321a8d9fb2b11307182358994499f130837e87346cff6088b116cf47a7c75a2a3ad0b8384b3ae3e4951376892c54acc24eb0d675c7c359d71326684c1d9ea3095ca5320ff0b12b47bdd6e33d5e3ad46b913e254a10de4596a898a84a52b3fa643f95297132af16e7e982282fd46d129f85895aa71b09f8da6485a1e7f8892548f8dadddad70b58d9250fe33ce61e7e9311fb4106157c943088f46c83cc486d04e2b512f3f4f3a08f354e121844ad53479c4a1929fe2a08f92c5454e5f0927292c3c47ea695c6dda44c2a681226a18490f425332f0a389a1f25212f30f1919254263efd115123394c64a2a6a314b9aaa67f84c1d9e9b)
(k 9 16 0x5055e5c9414c4e70f27e24b153c55e24a4654195a62733c61eb715e2bde307086a2e7e4246bd048fbc61e4ac9b894c5e864fd15959cc4090d28681a09e32357bf41169f2fcaf918af13ed739c6c454978d8cf87883d5c478715ac5441e16f122a76c6c8a9417699f0f57c4c3b4a71da674d892a367eafc8d90946d824fc86cbd1b23dfaa71da3fc89bb4a78d9237badd1611f331327eafc7e891bf582a721630422582fd53a0c8a89fd044fc81a0c54cf7ea6d5efb21e8591b0ce9f8ff298391f7e93e1827ea7c9f90b4591545dfa9b67892c2c97a371504dca5db070a907fa9a8652fd5f8ed3ec8aa16d713e44d32bf226918fba993f8590b43d132a694a631b76a6d6eeb11b4d91b08b46d36b711b247412567f4dabcbf8a83f9724fd0f4dadcbf1124197e5c895ce49fa57414dabe16089c252e45a8426572af27e4592521e815790f07325d733f84a6d9ef30bf868bf758a99099f9d6b908d27e45a2e814dabc1e245e37313891b41ec250438bc5fa24a810818a892a04a175d0438a4b31142495030920ef13fafe1622a4e60e8112341d02b912227e915cadc91a620ff38903258a89ac4e1222a8110331040cfe0f2975afdda1430920ef10e250c54c110f98a2e1299fbf498c1d7f0b18222caf4fcc18a8869733f84bec11a3d88fd4d3f45e2b51388a9a2f077889908b5f9c6621bc8b1ed42116a960c6d4e12784cdd0d21e27f3784a6c4de12bf127a8919608a58a9a2f4b4da048ba8613131292128141884cfc8b0fd949e3174d8949e28d53879a4a93cc47eca44c94240c247ebc57f0b2261170b44c4c64a7ec5d3613292c2d135fbad9ea3)))
(br 134
(br 103
(k 8 15 0x4e53693a8c44507578af22dfa04a55f174d95a5fa049514e4457e8b51c2c7e81632f45bf55e0b9889fa16d5a937bbec919ee2fe4e3d8a125443e46a184c4ff2d85a660e264bf08b4ca6dfa2229551aec4a43ee7f318593f2bc8b7e83f9473f1dc9ba2c4e54255d5b35246fd849071dc3ba6244c7784a6e1ef3079c2483aed421e6a129d724c444c899aeb61dc9f54d3626c7727e770910f98a22a75684a55a814c456c456ad3)
(br 93
(k 9 13 0x3ccb54b91f41d46b90d54e4fd448d52dca31aad348a9c878d5122a323ef34b8fb30cb516a48c7c4b458c24ea7f1e70f83a6c94a221edfa4247b8390f79a84132837e8993cdf612b48dfaaf1aa1c5e65bcfd36284a4906995f8a10f6fd236d51123fd22b753a2c4c8890739da447e922d505f9594983898a2307262a08c289a1861245115243c8e65f91a6536123a4a657e2fd0728c448a0c5d22d512e3d912237394b60e525410db3d22646995c9230919a73b48adc46d2334d22d52562628acac246331ba98b74550f3f50946e469953a7c849e617e7b5193111b4263e46d4f615b91f09b3a88fa6e76b73cc8da2a8783aa9cb545de228f654b48bcf53584c1ce209b29c51afe6217f4378c6c4c5f65063e4c57ef31422dc9fa3696c2e6224685cf5e3074c92b27a26ceb2307b5fc9cf70be4d50b53891a9d3e1ed7e14e6d8fc6e221229f212a3098a463684a6c2dd0b1414c6568fb4dee147112463648cd32467184a9daa95)
(br 105
(k 8 15 0x1094ac798b92b52e3c4968ad2dcb528e721372d79d05131f1093895227695a049522438a6d6a1473924c7e9e6839fc2ecc48793b8f8a389826e767f24c26d02459d65e48dfa35c409371f79d055a1fcf30ad3fc2451926c350c543cd7235d13568505e625ceaad3e84f89f9587f9d6264548abf5aead4583cd12a303ba4e52ad13ed75ac2c0c24c4f144cec8496a44d87291166188b4b9d55af70f10b7356630f95a260a14fbf6460fa36a1c889d4424e26aa545b9aa9f8d88927307091b093578897244a9888891e26aa568275097b0a833b8f84d6e32b2824b86ad067e98cedee2833f4c47ea3615a95789d61642c2ea728dcec22e5e2b4717ed04a18a8ad12b9fadc1b6624ae7ed527283c543566250c243c9124885191e9350bf652a7)
(br 97
(k 8 13 0x2371f0286561f695c45533f7e93f23e979237ed2e1223f2b8787146488a5c45d09389118fa8c4e5421fb3f88a624463ea98da9c12f0912efda58ad3c422d4225d3628c9753bf67e15a53cac54a6e1e2b451d168f1464b92b45a6c3a8faa78dac43ccfe4b88391397a369ca054645851c6e3221e8d9173115ab11462657e22c8d9f6af56a056e20e7d85f9fde629e3731548b1106a4936811264194ea17ec548887b22d6e131889fb170b5988ad0fea79fcbdf610e57becbf13154a9e36f7)
(k 9 14 0x21245a5c5492358a5246e2aaf048d6e8b9f88b13e738d93f2a48da2c5688b7eca495a2a8382fc44a2bc44f9174191a26990fda1a3683c5d5e116bf116af0a1d3daa116bf2bcf615f4f1ae5fa2c7ba9c57ad56f2914346d5b1707f47c4b89e3fcfd6e2446d12798a2a7f12a3551b9891b8aa2d7e35cbf2a4b8943949e22e5433f6828157a65270b0a742457a26b6212b112984a9e464a54108b29d6f398a90711e44b5c3f5120e2b74a89acfd234c50754a9c225354467e425394d60f1f16a4653153850a9cacac6124c62f158d883a7e8da642667e9b129263159fa36a713944a2a838408ea50a2d0622a4a60f1707ea72899ba2d3622e94a728da254eaf13f7e853cc63627e459d48d9279894144529282889d67e993d83fc5e0e4c51b0a124682fd8aafe16a31119f84fe232357a12246a9126af16e7ea2c91a2e15f5b97a7ea38d88dadc44a8c44a0eaf588af14145d5f3f0a39cc9e1627ea32bc4fd4707051cfd164e44fc8191d055efd2328bc6e2a236505fb1504f1fe621398a9fd0620d1325ea745adc8a89529e62bf7bbec2c4fe2c6361162827f5ac5445552b1518a313622a8fb5c9b51cfc454a0c7d370f0e64b8b11f689518fb49c6c8d83bcac9b22ad79fa2d6e1299f91b8584ca128107f4ca562aa35f93f1367e87dbf41c4ad225029ba08fd1f6959fd43152224aca7a2f2927e8ad050244c50a0c9b1418ab5d170b21221283509ae22b4142536548fd28e9f87e9762a9b45ac55ef3)))))
(br 139
(br 97
(k 8 12 0x113226a1092bf53744d628f11e23e364fde223c589fe2a5da6c8a9eebf16247cf73887723c933ddfa47c75a3c7b82ec962afb3f8f71071f71b9a90f28ceb469414a5fab150828cad3fc54f75f81fd5b1511651915224fe46cf341d1f0bafd4bac536811d63ae3e23451a6e2a0fb3fab5ee252772369b5d9093dd2512e7b8e6253095191f111362ee130711f8ca6ac1136444a89c495ab6c19ac6d4e9508722dee1dcfb49875a267da4d423ec8dbdd7e1237ea0eb10ea3f5113fc55360a38acdc28e22838a17eca428c8e25c3ecb687919ee2632b262fb39c6d4ea9)
(br 93
(k 8 14 0x8dbec1facfa9867bf64679a6c2658246d42bf1e22167ec6d821b460891cd66291225aaa712520f1b132f1143839255264648dd6d54d8a4a4b1b3c42460e60b557e3c41339aa25e228636c107d1b5324d531488464da3fc8c8ca6b3344b554e47d070889dc6b8fa0e44a8c849e2a0a229915184a820d636a448d88b55729f1d63eccf3ae22798a76085fbcc21499849d6488eb265430714e3ae0e5f883baccf39c465241c545d72510a4fc5f9f6f74253223eeb51c45721368fa8651c44a1a164d50b53b045454e29d824b5321ac468eb3151c1de241cfb12e53c3c3054e3049128e0e9f1224a448cc4da21c7360afe362fc8386d5fa7c79a464491f4b89f75a6c8d839c6ea60da9f23e8920e739990746e4646d0923ec151a9daa95)
(k 9 15 0x3ec5a8c13548f58b5c8d87e9aaf722a4c5ef1b5f83f62a8f1ee5bd4f1b5787e962cf758fb07f8aa3cd779a2c7e9827d9e63f5d629cd711e2b440a25aef311b5391b20512102fd46cf760a2afb57857bf45cbdc133253f44fc45724c47eb05112e48156bad9e494fd1e2c11ee4fc6c9393111f113f5ee09198bdd158dbec8d91557bcd7e9309f4fcfd067549164fad6368789bc544a91b76ad421922398fe236713555227ed54fac5d614e85a2b1b5f89743c4ddfa1e3253f5115c88156bad9e1fb0b2372344c9f9498a9153f93f85bcc7ea3683a269f1da5894e216fd1fe0e1f6799ce2a29c79875889fa6aac646a901fe12225faf3949da3cd131e62645d7ea247ec1e162b5071f6fd679073ec11b29b6bce2a8157a6c1020c729509ae0e23640a84b97d91b22afb22a8b4788d90b78a24217412367eca49bc5512814d846d426d0e250b041e2fd3aa254e1124fcfe578fda5ca47e836c462afb1024f92a54438cc492abdda2a294a24c14541c51ea911235a7d623048f18244abc60a540e28723cda0e28723d82a953c6c1e24a5fa898f94146c3f502b58a9317693549d514a48dc541c51ea92b69f58badae27c8daa41cd5227c87071f68d8849079493598c6d4e768a1a7aa0c251928635ca5071aa7893b8d8d593cc6163f4fb10b94bcc0d68d5389f49c6e2a6d1f646c7d9fe2a3ec1d5171b539da07149a043a902788756aa2c7f85b057e1368149c848e641c26dfb09409251229515a2bd364957e819489babc8b254268e24aafca778c2c4dc60c4d1e1c4fd22cad4d911081478896095afd6bbad9ea3)))
(br 84
(br 149
(k 8 14 0x3fabc43a5276b0c3f88b20dee4a54b47c88a52f349853e52f32167b91549bed5e25c1d516f71113ccee4451547a4da623e46e529361ab4859114c90b28a132511ecf3444fe49c55f6454b53b5a64fcd31fa9712f0f22a879fd869b1da3b50b458aba1f0b2223ece26aac4ed4d8af1155bbb5a6304eb11588cdc88a1687b549f899bce2a75ca526d71ae4c8af94857bf50f46d3622caf11657c546abdc21c7b3988a982af49c6df61cc3f95f29252fd43c305263d8a291f998ed87ce52e1431541cc14c4e71b618a126687b0447a366a93560c64a2a3623f0f6acc48aa362451f267312860f2911e2848f9489127eafa3f3311eb58d8d587c45a6a7)
(k 9 15 0xfe56bec48d07858d576a6c4591f4987b23e89ab5ee35489b05dad301ee3707305da4a52646ceb2372911646cfb43a52f7568fd34c83a630f1da8fc6d36c31293cc20c9b22d5e7525279a4e164250b3ac6aa4e75a36fb588a341c7d9d6d576b5c204ea1fa569824a51eeb7b907305dabf232212c13f6464450724641e16fd94845b4c579eefb478858859b6124ee1ed36a87dc8c4e55f0715e47b04518a3918c328e0e10ec30f23aa4c1c50ea36093c9189b136d310ea310e6a946479ce0e226931a68f14669a1d8353136305a69f0fb91a620eaa360a2e36a71da0fefb57823675ca60e60bb47da4d8611161bdc69c542847d69c2c34e167590b3ad071f04c4ea94a0e17071ee3fc3f9271557bed5a22b0707ecde130b0931e67f8abecd307f8a8fd0cef320ea358b0d3622c7fbec759f69301c4d584a6de67589b28df6b111b699f675bb5ae424c3222fb25226c99a2c579164a5d683131445294ca661ee9e7da8ceb0b1290fb39c65117580fe999eceb94c4586f716e1d72983982ed5f85f9294d60f312851f0711b438b050e0eac145b5c418e626447d6f2949846e0e4c91b9d90794cc44d8971f51c2c7f90794851a6e4626e1ec51ce6b6a127239cc49cc7e36c311141e2a8784c56e839cc98b5450ca61621c98a0e4cd1f35e2263111b99cc47c4a5ae8fc46e64b0d73a9313c8fa30499398ec4c4d747e229b8db4c91a2244519088cdd4683c54e64e5fe6a89ca4c31a2c439aa3f48757cf63f5821db454cc913f532730de21ce63d93548cc6a38dbed4f3f))
(br 79
(k 9 16 0x5b8b8a8288a2a788f167c2d5e2e4732bcf144e1e8da6c44e8288a8e26e2a7b9da08758c45ae2e4ad3045cc459eeb23641dfe43c8abf488c6c2c93d4abc4838913f4eb88b55362231b1fa88a3eff07d22532f120e889fa46cfd4d85466288a4446511319b63ed553911164a08b18ca22d50fd42d1f78a828c9650db3d88a6572bb23218273182454cf56a3c54e1e246cf89a16813c6722168a9cc5061e8f3c64a216812e3191424091f413c5fa14f0f1da53c4daa8d823cc6930d54daec47d1e1ce362b44cb05e228491122c123e6d6aa9c78b3e22d3056dab130f76acada6172ed758f70a157972ed0c169a9e360d587cac78c8c91c1c3b509838c153c6d7617eeb2360a6b929e66bb1ee5d8d553b4c41daa47e660d587cada61a64db5626176d50d72fc58a3cb988a273317244daaed75876b4c83936bb18230576a78d98ebe112d707d41d625fbac0d587cac1126d9eab71b53b4c8d94e182a718295788bf11b99a9daa266d528d72bb4390b2fc4c50b1aa47bdd5a036c251343d1e1ce361126d6ab054ed317e2fca7838bf78907212bf12244a9daa122bf0a392c1cfd212d55caee7648c53c2c8392515b3985a264dcd315a60c4e1281036a9c84a2216e26ad6982b667110d356a4a76c4dd68f0af859073f57675ae495a3e4ce0e69823e67117585c94efd28cc185bc59f35)
(k 8 13 0xeb43c3c4f33fad44c89b24d5a41d155ab4c3b4fb4d8d31e2889fd321e6975a8eb222494fb4d9fc4d91ed325d5acf25276a2a888d321e4462a7f56b0c0d69988887a0e8da142e51b8891141de29923ed54d87f1fec11d65c9ff112a27f8eb94c1d1b50aec50485a1e8dcc430e1e8d9165d9d711216c14c869c7c4c64e87c2c4592e22d263f88b3ac542d4fb98bdd5a2ec4457647d2f1b3ac7591b4b9770f4dadc7b8638d90f3dd1b49839cfcf143d1b4d83ebc4889ec788f188898bc60e23f198da643ddfe3fe36b71e2465117f93539b048393185a3e7b84d522631ce36183354c446cc71f87b557625c7f28298a223fd830f0c14b860cd4e71b61898c552522a87b050713147e0ef10438eac19a91f94c6c9fa3e3c4c18993383860c653187b55a6a7))))))))
(br 96
(br 94
(br 101
(k 9 17 0x41c8cc2d0f10eff12eef084a0d76465161061bcff438ff3c4febb4c81fe1ec3083938879fdde43cf78ca651eb122a999153f90b065186751bd131b1ae7da752e21f09133ac8fe8cc5451e1e2128335c3fc3e66b110f9cbdd1ea9083ac6421deb18c9533be2a55489a2a85d0458a17194888f1067f186ef1193be467fc54a987f21c990f13a9f5df0b085d0c779fe6b22a8da3c7d34932ed9c8591fc8f1094787f135419227707d1bcc37786f8ba3e66b113a7fc543e8ff0b878789fc3c4de0df3b4d4ef0f07f1be660fa6f8d89d93bbc4e4faff5da8c7d84e5da3ebfd0e1a6ed43d2e1094e922ed25689a1ec312e52539489f4fe28e424fa1fc4acff0f61ac4259fe213274d4d33ebdc8d9159ca12ed47aac2428ca0c7f2e87b2326b91882a26849fd161df093092144c448ff0f146878ff09078c3d1b37848cb641c3ceb4c889c9d1b45d1c449061e4991de2a9526f479d60de8f24e87a0d461fa8f45884994ff33588226aa2132734e82266329d14926512ff24622c44b4e8e46cd626491a2c779a66f99a3e2a156a92744ea644ca324d612951094e9fe89858a1a249993245a744d498c8d2af104cce512ff5d818cd344c6c34d131511b34cf247cc44e9323fd1b2267f9fcd344c84236893286b236938ff434e869ccd1f0976a7c98a321fa759e28dcc447c665642ca9113359c87f15678cc43c66a3c4967d1fe918ff2b24b959238b8f709651ccc78cf66a8f878a92464d626989fc8c9fa54c6c48d13479313fc3c918f12a626eb4f887c6c4d6369593191bc4464d67da744ed23359f64d4faff5d90b26a85c6c1ce3675d4c9a9158c90f85c8c466468ba164d52f8d91b87ccdaea7)
(br 107
(k 8 14 0x33c8a99e858cf42dfa7308f2332f3fd4e5050b57ccc465214b8909fa979fa4e27ea9c24548cf40c855e832126a885a2c7324242c7b22e129d1fa33e12d5085a25171b4f88b46d6e2163da244259ed557bcc859624e890c1c67c15aa5b91b48c4e90f6aa0c7ea0a4cd5346d39859cd4eeb0895488908385a656e0ff152123f8ca8d9ff0b4f88b20a8a91985a7c4c90b45add3ad304cdde894b9254648cbbc77a25322bd2a1de9750857c850f2427e9cc8588bbf444bbeb22266b3321f2353853a24990a79ac6425ca99a699a2d421135353ce5fe08358a5c84a5448d0648c9557a64919194c8fd43d1b20b392370921e8d91b99c6512a76a82646f3d90e1bc871ed4f2322a48d33848a71c4b7909d673133379323fd16d323284899c25212e8489d7270d3a9c3cde47d0f4fd5391a0d3abb)
(br 83
(k 9 14 0x465091131ce361ce66ab3ac919f648d5e1ad0726b13999094663675b0c2a6427583cd25561de7e8eb46e6b49262a96187ed048dcd6332b0fe8f9461c44baa47f8732aa5b8da258611f89a168975ce41356a9ec2de7a76a3f1b04b3f8f61f4a143c2c98a72eb518478fe4bccc4792f13558ef44c3be963bde27b13589aac7e8530ec639a8aacd55389898a329ccd63f1b2369ca622369cc7e6aeb08f5786307d3b66a7b4b92f4e4559397892cff2b61c3c3c89aa16694e87313d368fd99a2c7f509230b72a64222673131cdd69f2424d67287884a324fe62d50996a953398587f43d562b655ccc55c3c3f4f14b88f3c55e25c479567f87cad861163f52e4ad5f3315e3993a3f5ab3f7d8355133521ea926afd0f14e63e9fc2dd68307dade4222a6b47e721071f3ee120d68f9f6651c63224731236859fe4c6461d66a2827521e3f190fa51d2332959505353089ac6ca3094a8f121e75a3620f35789e477a161feef8a9153cce491a4a7e8ef247358390b3f49994639bbe370908dd662a1ec714ec6542236485fe7d20c49612256a147e7246c5bbc4d598c2ca0923789314854150bf47f899c7d2b788399f636ef07fc54f23fc8d9ff153ec65322dc5b93583dbc37a462b2a11f4fb318630c7196191f1317ebbce71b11b9a91f3ec5b9f64248d690fb539cbfc41d0b46c85a6b0f246fd988fd4d6124c487a667d2371f09f98e36fb8cb5512bb)
(k 9 15 0xb72bd091159889d33e3284b4cc305bc2e1233c3ac2e32a32367888fa3759237358c93546c46e6af184aec47c8f9587fc54fe42c4cddf1b3fd122261a60f214e90976939454465169d21eed518858ff8a9fc47a366a9fe8924246e12ed4f88f27c3e9f69126a7f9ee3cc3ea13473fe2a7f0ff45a74699d63f89f20d521fc8343e12ed558a93bc99b4d0f1d6698d34bc7c1069734e425192b87887a3c871d6838f90f1ac43d0eef04b1ee1e8f1164ba0e669d3dc8d8831070f90877ccc77c3e12ed61883090b552e35516f33ac959de89884a3c84bc446626d54fb4c1de8722c69a1e75a0d3a4ac4ad070f78933256d347b0c89a32488838790979842e6e8341d132268f22a27616ef9ca8d9e45d1b11b266f19a9db0f10f4e95642c9ac3de28312e3f53e414ff424fe2829ace437c64ac92b093b88ca744c93537bc4ab41c7c56445ce4e256490a649189d9ac252a1867e8ab699dc7f9fe4a4249abc49087f9aaad0707236558713f64242cfd8488dd1c67c8cff08b38a4a419be32fb087b0c37c641dc970aa6f99c253a2651913237ce4379daaca6b098d84b8fe0ed47397f821e8bd66624266a6108dc266a30e729d78bbd76a1))))
(br 119
(br 118
(k 8 14 0x12719628e171509951850a65771b1fe13355538d52a48fae6161ff2b0a34cc6c8db14256a1c149987a36b95d8a943d8609da3cd546e1ea7698bb23646d729f09921e0e8a89985a0aa365ce42861e8d88d9fe82a7ca11134e89943daa15943c3e36a769887d2d2b256a16192b14382a7450c6c314a14cbfd761769927c8da8c3fd3227cbb5884cd0d470565c842e53e8784fa72b9858652863643ca16191b26e8da85a60a199c1c27d7f43132b92425c89f50c6d7612746e72a32c44e92746cb94caec4ce2e4e4a9a834393899a6b558da7d9709)
(br 106
(k 7 10 0x29c87a733347c908a19cb3c43c4d5fad7538d713e6ba746bac6661fe872663f1b1312b29ac661e2e450a628fa9e730b15e5f8147134c90545c859ef313e4cc21d422663ea34e889a8d9e4ac4fc6c2647590c1c0df33909218fc14243234c91b4fc4c48d359d84fcec872d898a7a8725c3d4ed3)
(br 130
(k 9 14 0xb147c9cb3c62a3e1172103da74b993a270967bcc1e6a367851a74cf0899d6729588f07b789b4a987a9c0b645cd53a7f9e2ad99b0c9ca320d28f6182cce5194857230c2d9129f8f84e9e25ca642a53a4ad1ec309997c7d4e2e4a724243c78c4e729f62861a3284ab4898b93c656a767b4c40909464c2164a90a32ec84908a39ca053228ca961847c3c478813c516425213f92722e90a33552830f51ccd6213378c3c6989f13eb999c858acb24e1e3172630f13284c9eb624b212430724292c3c4e96234d3e2429d23290ae5332704cae4ff90cae8e1333b50c132b990bce3e27249d194266a2c49f1749929cc390a744b91916450cde41d2b2b249cdf4331c853257484cd416d12505223fc853eb91124c91fae85ca749ca8449517b4a266af127249492aaa994e4319574fae642ff99aec1469d2e6724ccaf10e39a8c45d0f2fc4fa3ead51a0429d3224b0f418cb9989920441cd5469d05055340a8e5a1122bd029f9aae61250c4ccc4284894f9624ccac4cc7ccb26a96917988ad8fa8de30b)
(k 9 13 0x1213c479997091461133369c7c659a6c5272788b9266cb1e279a2ea384c2c15a65a3ea34eb0c30c84b4d5a4e456d0b96c2485bc546cf05b51887942c31fed33cccb8a87b0b641a1ec3087cacb644cd6d3538454b953b4d8a1724cdfe78865ce50f3cca72d8950d68121e9cbc41ae2aff0d6b93aa8e16069a87213f8f637c3c24e471ae8e8fc244aa2e23e6d2561e47e16f11338abfd76991ae5ba428485bb15162b4f314e26b090f345eb265123439e6554f18b96daf1b42d4620d0f08f57cac84a1e204f15191508f99c2516ad6191b051c3cff46e6b1924af110626b09789fe1594d666970eea38db5d7611b27491bc4b628e9996d1f0f2122124ca3cc38788aa128f2124e90932925425e29f999fc232fd919e68d88dd64f1464909e30713b5553e569e70999a2c24af13fd3226a834e8f11e2894faec87a2e1e3358d90743e46283238a9191332321287d044250f3521e195af1799917264566368785a8d96b1))))
(br 84
(br 136
(k 9 14 0xbf35c538bf51c2c4190747d5a46d4ec310b8394b539052663e46daed31374589ba0cbf858c32fc45962d78dbcc6189f30e3e4cc7b93a9911f4fbb57e106b16b8a1236d74c43a9194cc7d4eeb0d75881ede6bf08353b5d320eaad3cc7fb5d2614e832b4f361bec628bf768d72fe6629ced314a20ab4b9f43ccfefb13a62a2c5b9624f88b3aa9cca3b458b2ca71a67d85965b147d94eb98284552630d3a35c75a7d4e690eb53b54558a78793eed50c841970f3dd5617eeb3cc102d744d3ed30bf284cb559f6661ef05156a1848bf32cb109f5f88c9d5af0b0cb3cc1d626ab99b15162744e91320deea113a58b2d8646c145265893f5f1a627cd78da1623f0f35dd6870f232d0b46c6ba3eeb8c9d43ad06568cb3ad3e47c69b14eb0553cd42fd13559d63151565899b2c65a4c1fd3ac35685393e274a73152e28d33478c54cc3ccf51549b2e1e2fccb1d71f1454d55665b145f93165c55e61471b16253926fb0a4ccd3511e285ab3d53bac2de99a3d622649f53926cb6bc5c799d6106b1172f315a62972935788b24cb95b823d8a9923e2651e1aa47a4c45a743ce6e8d91ec54fccced698930fa9d0daed1f646d0f76ae41d5165f5193e88f21e834c8799fd1b106af7d8a176b15562744390623f0549841a75daa16188f0d723d264ccff1526649d0f4cc2c4c9164987f20d3e2653347ac48790fa790f8b84b9169f24e87a3cbea0a7f99b15961fec332c27c8723e66d30f6284e641bac355fa27cb9106d575dd48790f46d963fd1b6185ca4c837591b23e4fccc8fbad0f69d6c768d34389f8b8658286acc475a67193aa2d4f2b)
(br 118
(k 7 10 0xfb03acae0ab711b1270f95aac7d91f21e43e0b2b5590f2370569b147d8f234c9b8c334e571b82a9c1c46d10675558c309f8db4ca326a227358dc3d4e2ad7e30d1713e30c83aae1f3550c243fd131fe82a269f6989cbec4e44fd0e0a7721e50e0a8355861cacfb0ab24e1e4fc4c27586559aa8350887a267dda413f1b8f9397dc14959f66a8959271b3561e4fa854e3ac75a7d7f21)
(br 106
(k 7 11 0x45b4c4eaac24da6558fb4e44fd0709859eeb90f311951bec8ba428cbad6228c41946eb8fa16d7232828832628fc3c4590ed75188488b8db5df64ec98a32752430513543d0b26b1798820e7b0f9091f42e32d775889c844c92182c7c84882927218f9d423f3b46e1246d1f82a7c8c91f98a5690849d7d3b256879ac3da6a7)
(br 130
(k 9 14 0x47d171431475563713998cb7b8a11974385cd43792f49830c93acab4699f7471d62fc3ee66a71271f8dd567e133659d634c17c9f99b2d265114e13f1b3acf713f3365ac66a13a539fe6196e0af998c5539335163f1b499449915647a8a514b62ddd6b195c648fa1e212cb9385fa0428e167d9d679cde7e11ecb19653d142658aab958bf29c55887bdd334790b3dc87a66c540b2e2f3120e0ab34d8a8b898f71264eccc2a71346d16c5658cb3dd8611e7fc4c2de83cceaa27eb71b5387dc2c7d9a6c51d631636a79f841a648da9c6598643caf62861cd487a4cff53ccc34d4e7dbdc5098a4c8b77d90f53c2e573908b29d9630cb91f679afc4f8bf13779a567f27d3acb28e3ed0632d3e24cff95a9e660b91de67072fc5fbac5387fccd56106af49bec46d4ed30972655620d0f498d346c1550241cca36ccd3ecb628c31a6c52fc698ab24df6b912b61895cbd1b69a9e3f21)
(k 8 14 0x8588b45d3343d8b2d1ae2e63e22d1710744da665cb58b21186156c521e859eecb8bcc435c2fc7a28b2eaa96a167bc2479919485561f4759949f0a38dc3d4e22a90926fb21220e42f31377d9190a79fa2e658da8c4ad173288329e42266fb42e32eb6b8f30a38d9d6d70b65592d519270f2168d8ab8790f8ccac43e2a46d0fa385f1bc9f0fa3cc9f329fe6721658d732c2ae570f11b6bc243ecff0ff959f71b538653cceb0a38dbedae0ff49916710aa8924643cff1e9f443c63519334f9959721b28243074588f21f073fd2b3eaac1067d098a123ca32898d9fe7561a9c29c3e9175396d4645ca775b5c4991230d3a2acff1aea73e875a370742c55c3c8da4e759ee27c8f2aca324e1f179893327c11e5b8d87d55c3c8da1699b5e121c4892668f2744f8c341916758cb2e6ab1)))))
(br 139
(br 79
(k 9 14 0x173437ba36bf35c426168d8bf5c91326e6ab5d16f3256898445272b22313478735383f485c6d4e7312747a4daeeb1273cd1b0ea2370940c2d7e2b6eb22a58c6daea31e622c5323e226f71fe567756913116c51da7f508679da242811fd8b0719e7698a775c889bdc999137bac475b3c4c9722229abde26c5478abccc28e172713a62c6c11e5b89bdd7e3ac26aa139c6c0feb110746cbb05ac9072571b9a862d6d2b3ae23331ee75c4d4eab084a6a7f5c9053b4a4b146aa2279935267113b60e1434ce6b053b4266a122899a84a71195ae4ee464489334909950c945090e4151148ae48d8874c89898c4d5238fbf5aa955f9311da456232b2631b1118c9053b61662d4c4851b243078286f6a95741cd59a8ada56a117242b143fc7e23330fd3160e316372353aec5d8eb2131b7681d62315109446b649a66b10891dd3a5caecaaa862ae621565c955b790c9310932aecc6ed939111355888f11d4382823dd72b0cad70eb0f88cce321234cd4e5dc442333347ac5fa135a19af09089518a755cc616172971111dd7245c9c3b5329088b88c6c4453a244895caec2e5022e5199aa0a099c6465a29d452666516b68188c3d8acb)
(k 9 18 0x9d29cbb3144e89d8c8a13ca4c6787f5697e4d4915398aab19629cbb9a8a7285fa3f8a12ad8a6915a464f15391523cc5176bf17e47a9d5635cc51197d9d6a7679d430d5a44d7e6585faad4e0ad284fe425195fd6ca732d762332b2fc95a9c75b5d9e13a930d2227578caad8a17e55d1b538d22eaac8da4e17050c553865c6c5f90965a752617e39a227942556ed146038d25769d5f9424650b0bb8ca1287538911335dafc8ca8556d50fe99a161fc99a3d8641cfb5d84788f569e6ab629234d5112922ae329111ea7ab54e464fd18b1b2329d0a795a3d96b110b449196597e3ccd70ed36aed4232cbf13abb11e5d9e6ab62a64288f28c972176790a728dd65dc6447cfb5dae59e172f3216d71727887da3eb93c646bb0eb6794e87893798cf29dae22a9eded76147271768dbf48fc64eb114c8578d753a2c6b86bc8d32a32628c8af28e223cc4cd4331c450e35ca31fca74caedaa950cb5886585cc2cfb22c4c60a9abdd7e932823c479292fd8888b24c67a3e6ac3568993cc79862bcd7e4790b6b8fd1726bc85f69311ec35786199ead11f4545cc2ccf569352130b79afc1d53524c4eccd0b87b2c4d4e233dfa4251f454cf5f8448cb84ac4cf32b5d460f73bc3c999da7ba3c1470b1327f79afc32eb232c8fa48a4a3c4cb2e1e2644cc45e6c50f24d43dcb23cc469247c4eafc3bb3c3b88e7f23e12ad0f3999d68587ea4f117b884c14759f7116787e8cb879e7116290f21e93cad0976ae55681))
(br 79
(br 154
(br 118
(k 7 9 0x55c2c41cf31b142878eb46c7f91b82b2d1321156414792254e10e315570b0d2274b23fc51c6d130565875c1c5d9d655c3c32d0e55c2c3ae1e315438595531465d0e37055cce491a168992344c44c6d4e48d1308fabc9c2260b1b65887a4f131972308182c6d7234c89aac5591369c6d4309)
(br 83
(k 8 17 0x13b1915679048c6d564ac48ccd760f31f75ae48da262ec89a66ab15ad30ab5692aeb8c8911d6ad1d6953c88daac48a66bb08324e3eeb5c9d449a262b5a6318b92894232ceb34d0e0a199aec5d9968db4c4e91e5cbaebe46c488ff331d68f15a5cc7c87a663c636c51a6628ba4f4aaa1559a42328dc2dd632c1cdee87c2c28444bdcc61a58b1b126eba983c8958c5adc6cd2ab061315420a223a74915c82b24731c6d2b41d1f44aec95a0eeb13a314d23c912cb99862c6c315970f13a5c91eeb8989d08f4e89d5691b629a41d51e7908f9a51e24c8f35d1f56e368969c140fef10f23198b1b0c57891f0f6588d9ee87a14914247ba1e56636691e55610a3a8ab56c6478a25d6b113a1852a274a10cf69a547234c5da56121d636a457233c31aec48e1210f4187a268db4d12d5)
(k 9 14 0xd32ed2ad520449976691a632d022edaa89089215962155ab121e8d849d0f4197f0b5187bafc3c572cf758a11aabf5d905355a61064ad641fed72fe3683d245d91bacae46a8d3478788f2cf3ce931111335cbf5190f47cabafd762ec55e0abf35dd62748f414d569c6666610cb87a36858eb18acb196d3196b19d832e1ec542cd57988fc3c8fbcceb2323c51247d730b146659d62049d13ab985844b2cd769c945d827637195f83a93abf2ed722248f112810fe4498ab965cce0a6f04e9474cd1eb16588599e5d9657e44482c64466664cd96b1272274588eaab35e330b5684960ebb20a41daacf50885b4c5d9aaa119e2368185b5c18d6220ebb13a789a73382b2d121971b0cb8dc444666e55cf341c2c484cb99c1c4141a672ab3ce4e465338dc4d8a8b06b97f1b9999e13a5c8f727499ac55a50c4d5635c9b8bf225aa1ed72cf7981855f431e6a115e4193a28d335c8b928557131721173319ea340933102a34eafc4dd024ea36d7858508614aafd7605544ac45c93a2ec5b22c569127f58ccc41814d56752755a146814a8b3a867506d3f8ea35a057212e6b1e33135c789726f44c2d9620c47943131263a898a05125db2c3ab5da709)))
(br 144
(k 9 14 0xcb2e4ff17e5cc4c759a6a70cb848cb879febb0cb878d31727fcce26c50d3538bb5fa266591379c54559762acff495a67591379c7c799d62267fa658a3fc8cd04408594ea0c8c9338499424e659ba36265fe89132c56583f99487a36ab156eb53ac4284d22ed7232cb919e5d96253286121332ca12bf31462a1233cbb34a85162c48db5d1f1fa47da6a11a68dc2447d222eceb50ae54e51c6998b3317e6b8d35392a2eccb2ad8a2ec5d9d71f23ec55cd042acbb34e7a14ed30baab8a82eaad8aa14cc44425e6758cf508f323699a74899e6cf1fa26491a5632bb5f844dd6cf0a61bd222326d1d532bb5c88cc6c3f519958fd466661331991aec5b8997e91347e32eb21223f41237234cb4d4ed519e495761a71f33dae23699a74cf04cc9632bb5f893a33331e61fd771f5c9192644e8ff4487f9726f264d3a3aec5c8550ca7f5892724e7f34c3f9a68b4eccd962ec319271b16eeb11f8d8cb3fccc35e362648946e3ed3538458e6991335c91b4cd4ebb09953b4c408999bd1222c8334d334cb2d8b050eb157133f88344da61d6b723e1cc651566d0db1b50b4d4e2ec89bad7e1febb21e7fb4c9b94f1b09955c4d8a3fc328ab899fe2a7438289ed0e1327262d3089828998991b7fb1596ed)
(k 9 15 0x6b996b108144848c65630517669b545d99e2365db2d6234daa3c475c660a56444e8262d24a0c648cb54a0840b2e6234c933ac6d8cc146a8bb32c79c2c2055ad31a6b226ef3a48cb12abb33c2b5a6659d7058cc46666110b988eb566326a869c953119e8585b9271346d8b390da759598dc660a11b798cf478592b26941b14414f30feab2c879c2c7588323d56b13cab47590a7983f9d6cf2ecb21565d1a4daa188a2c98a9221e75d663221ecb1fa3f88b8d87f10d4987aac788855597214269acaec3a8f25643c6bb39524d2d30fd464d3439491a6792668fc64b93a8d367bae222e43f9a6465397b849c64d32728ca4636112d31ee55e671975d74126c59c8f2145593dceb8c878bac4663693449b60a3acfd2264e60ad30d34a8d317669a54419765050569a24db196aa9c2ad1b3c4879d719ac9133fc89b4cfd465aa5643fe4e698b734dee2045cade162dc8162ce45b8c540cc42dcffaea3629cbb14ed3488bb17653c6c5654ef7368b775c660a2043de4e698f762c4c5d9a6315970f0d7314a147e7249cb979c2c8f8d3272ab7ba1e2edfa11e5cbdd1f75c66821070b06d67a8487a36a711b43e7250502a4b1425542284c50fd35c7d721cc3c63f3311b39d654ebb099b16363148598a5d8fe592c64e217591634387b2c14993b15565c8c58dbcc4191e2ed42524a99cc8d9e2511435953b4c588f1679418f850bc447e327e91f3fae666eb88a6483a0a8590b26e8dc148590b415a6415d6a706998b1b8292785b2c2ecab8792d859272dd0b0918da1ec52beac8c520ee25982ae6721a71b1a70f16e1e49969bac23e3646ceb5892746ceb2cb2c879058db14878d375834ce6559b532a10b28f8cb2ee368791f18c8f9fcb775ae622ed)))
(k 9 15 0x79c44ed414c32644ca2a245daa30de49c48c665e0b241a74fe2edfeb1067aad2226a44cfb93a32ab076c4e8eb74e8911564ea0d3241448aac83909938fb266d58ca74276467d8fb46d238c9fa995dafc46c828894cbecf35788888379b3d461ab3320acf0e23fda6bb2dd3ad703faad3a1a5261e6930bf34aad762ac69cdd9e20cc32fc5f98649526bb1563ed074eb3e0a33c2367f9b64a41aed322acbf12334e2283b3daa3ed1324e69caddaa1055ccc721766b8e43e93338a74a16a87d24475588ab2267dac434e8e7515646d076aaec8db5e121fe6a95648c6bc6d13318d52acff350ea3ed564f5aa58913272fb76adc195aa58942fd0d74e8ab33d42d33487d9feb733c3fd6e3fd27052367fac512a71055b8ed0fb50c4467c1556588a12748d956b18c85796f0526e8dac5122c475a26b71114153a8daec3b97e2f867898fb44d06ab4cb142b586484f16785ca4ccf09333d5e33d732b0bb16ea7849720cf539e45d94e5796e3c59f192e656758889ea2aa121e79887adc2dde6a334e3e19669b5d4e246879f68fae42fccb3ee2a8fbfd774121e32dee1730f5d90f8f91f3ce1615f0b29ccf292a0aed150b79ea2b7d1279b8bb8d8cf2ed736507911d2642d19539195b9d6232b4c879afc5b91b34ceb3cd271f08cc7da6488eb0a09d4998fb4e1e6ba9c22de628ca76986ba8ca775b3c8c97213abf24699b5c43c7e121d491a3f19538d324c4c53d539276bc8c8fbfd32bb1765b8f30996baed5e21e4cd0f859a73121669a64499a61a71f3a88728e9910f3513243c7d771953cadaa95))))))
(br 120
(br 94
(br 101
(k 8 14 0x435ef2721b2b1434ae7a2766626b2b7bc3c4a52224eb74cc2c8c92b8692b1197b93b3387825aec9d29cc38d90f09d4ca7c51bbe175b0999e61e13e4a5df1b1323cc3d764a49490f84a043e87d4f94e7907310cd3a392746cd35ba6617312122cf392cf0f998a38fe99c3c5053d4cd3e5158939267193f43f6669f0797ec3d4e43c3fd4c69cac878978dbbc84931435324e5093ea7e1646414e4c8fa5fa7c2d093fc426ce1e6630f2124fa1f0d5dc8c61a123bc77ca53506930e6a779ae663f49f26b0f2654e213292131b12f3bd359ec3c7e9297789d424ff335892913e779463fccc4cb4c27e671b8592b236a334c43e5690929778589f66b33135a7a668492914e792666286c8d770711313f059984ca7d0f53858626839fc26e2682cbc2373549cfda383fc14fd99a7c4f8fe53c3d621e5071233cc3d76eb)
(br 93
(k 8 14 0x2dd07252fd26442dde12e4a4f6ef8d9350bf291322d51794c7c45d1b94bbdfa48d294d49c9329a87fac9c4aca124f53216aa7bf49994a5430dfa4c92b4853528c771a64266acf2e92926735485fe8326230e6a1ec99a36a32aa9994bbe0ea110983877a35fa0de4264675292419f5aa28223eb75ace51923ea0a2f2948877ce5070ef94bf5422832b23f3907f8fc8447d1bb2cc48d88383ca445cd38fa366f04fcbf0b98883839d6b71297e89f9bc7f2bc8bb3c87a7e5fa188ca134327245e52fd8f8c3424516b294c5e0f234ca6c25c8d9d691ce430e6a918ef4d54626b5938c1c1ee52fd5091b41c8f8ef3f666253318d9bc7791b95894c6e7e28f214a60eff23675adc389314356e2cb3120f29859298c9297ec8d32a7)
(k 9 15 0x5fadc4ca521163be66a19ca12d51a65c851a05234d899107475fbf494a2e2e4bf172d399c1c10746d22ab27c1fa8dca522a35f894c5c5fa2c7ea7228cd584a0536246b728d7275186132d330d2e212b728c5196e285aa4cb4c50b0e46266ab1098d91b8f84fafe664e616a30a111e30ae6664cb4c518832fe66c3838bf30c27c7199987072dc50b549088fc85295fa65d69d0fd55885bf4d54d8fd26d860d585a6c26dfac391889a469488b9332985a6c5aa1244d4242572ab1062ae1e4db0e0e133210ab30d072926cb975ac42569b69a362fc89a469b5b84a52b85a4689a6c42536d36abdc7e9096a881213234c9631de4a60e1168313aef9ca848b877ce6129b1274a509408fd465099aafd462724e5365fa8c859174db5442d1f45d3626b0b5fbf5d642c84c7cef26c48ca1848ef4ccbc47d2b8591f84b544da3e85bf44cd0910677ce54257891c2537076988343ca312343d36fd10f256d35090f256d34dc1d86cf1fa6a96e16e7eae439906999190748e263f4d52631b1394a62642cfd25c9a9fe67075589c89cccc48dab5785a0c24698b56168dc3d462563ac6c469365790f51c1c2468d88d1e6568f5889cccc8350bf4879fe996191b28e94a1628c86a72719ac1c3e9394a5424cb5448cf242d231724c8f31f4188fa56830f64cccd234fbf44caddd6a7)))
(br 99
(k 9 16 0x2ed0b5190b65cd42dd76618c344d0b51892a4f0946596b1186126a3136b7898931dea3858ff424499470b65ca43bd5a5b93626ca38590943d0b6589dc3d175db5421ecb9986aa23335443bd7665a2e564444ae22b10b18896e65ca6261fa6acac27e231313e87a12cb256949aaef858949631342c8288b85d84d0d62ad062973054a626252b522e16b718628e16fd1174263e28e16d50c5879292d4a1c2616cbada5c2b5aa444d523224652b73987b0ea8ba52fd20a25652b717e50b55262567791121e86ad23ea1adc42e864188fc2d36122ad5fb55761faa12564dab5873f20a252fd4684da25aa2ecf76180f30562c3c869052b4ab87bdd9620aad1deb7252fd11a23456a06522d47982b2c28d5a22f29488ab50843c6f65ab512d585cc4958479de44656a16191f26c45d36fd1422ed36d51de2ed36a385b3c32e0a868958b52568b65ac42d656cf8882c4ad3092908f49ae56b118f8c533c2226795ac31115c8fd58a4e568f09aa52937e82e51e930b94dd8e231f8b943094a22b5a19271f1fa88afe16284889ab1f15a22e222b5ab0b0b794897adcad82b144acb9889aa5452d13388a5e8b568932669f65ac626eb)
(br 119
(br 106
(k 7 10 0x27489262918d744a9c91ac48395e4152948d471316351889254ad26294a9d6e2362b6668b19ea35f8a71471712651a655f0b14ed310b5b8a4c144ce0f290974ca670b5690f46c8589987c8c3f91699c1d62cb)
(br 130
(k 8 13 0x2deb6a31470715e5192d13f9cca5315b840abc4c5358b93394a8e0f0b14b10757cae52678990b145c1c87a8c9f8a4a2e0ead99b0c4266647d2b4b5290c324e573956894a630b5b82c82ccccf647cda992dc5b9333133e4a13261cac4c5358bc2c469322b45fa64b2589394943fcc34ea8e6b3383aec89847d3267ae65e2ee4a14e2058b1318649a7f2f4955a1733312b618c399a9ccf0715395ac526648532bb83b4c4993e85a1e4a487ccc4ce5295c2d2e10f5da644c8bb42d12b598869b1426656bb42c0b2995d89f6283d98721187352053a28c8b58cce0ecb)
(br 88
(k 8 12 0x49d1b2374919697a1b4111b2c8cb2b4fd1aea340ca446d4642d096588daedfb350ff1271b24ab7252ad5d90f61cfc9ea6a94a26252b785894ab494a6a266ad252999fc6c99a36fd5da5c42c539ae99a1635e531b5192b266ad22e15f474ce32fd2564dc3d864350b10baea4a99c6c448ea51c7f9d9254cc3d9723095abe524a6164a453a6694c6d0b5184a656af28c9f8ad99a2d8646c7f026643594d52999a2c919594d66685899d5652a3659254846587545d47352762b68650d46618ad99ca57707020d17334ad86147073f576cf)
(k 9 14 0x30ccb34c43d09619973310f4d9a71f1254c61e2262e50e3ebb0919d5464c5761769748d651d4a1a3e47e1a899c92365c2c33d4642d5e10787b0c1a70762844a8e16af20e29d0969996b911bb0899b16729288bd0c5094f33266c33890733d0b26283853d7d1744c6d4641d0b43c83ccc83c959643d1746c69ce4a12e48da2e897eaed1b35062a154e57889519962eca709544abdfa56856a25862542b6ca6d4848dbf4a321641d1b4e4fd4591b53a456e34c69946c320e7e88d9fa7b10b1fccf07508a3272c325512af15e35d4622ca748adc85844d6e3614e84c6d0b5b99614e659e453936910a1b0cce46d46a183853936910ce3d8a1b0e0ea17eaed1a19ea32166992341d463f462c1d86af08b8599646d0b51851c4d86b715e5b899947136185bc2e7e0a334e26c3918698a399b0e0ead408a334c83099c1ccf51afc2971320e226730b5189b32ca314e9135e36b710b3382c9ec9711b42e7ab2a242554e28e17073a8d36babc2be7e246af4d8af22d8620e7f25d960f6af196974fc899fb2314f0769ab445c9fc6c51a870b16f072c90727f0b1535964a5562f1b3684ad332c93707909334250b46c17e1650e0eb711b9fa0eff4aaed3329))))
(br 79
(br 154
(k 8 13 0x33e22d332c88a7234d1b2670750aac8d8cf69850c44fd26d0785abc33d0732cfd28e1641c65ccc98a4c83a8e3624acf29c88a75d6bf1424945092b0724a495424aafc50912a73d9462549120e45c48cf65153a25aa2741f53a20f394458a910c59c9fa929258291b5c53b6aa2596bb07eb3c4263614f595250999c1d56083a3e891f5aa9b5d9113f433e2e3eb5442a228391941daad72327ea0e8d8fd478896aa9dd63ac92c6d4621282c6c448c6584fd3a8a23f509266519dc8c879098d862a2ca31fc3f98b0f99c1c539070f3113f51999bad96b123e18b330a653c44f61174959e53bad1e13314e0e5faec88c2c8f8859d60eb151858c24314b19d8ea1d489829bd96b9)
(br 136
(k 9 15 0x4946297667a2c9c97e2857658ccc2867a2ee662eceb8f8839d6cb589a413683a3ebb33cc55a8b753ae4759235d853d77239e99e1624ec9c9b9aefd34e6646cd328e34e7e2e682eb8fa6433e4e11e5a933638f82ee7e4e49928dd629da71f13232e73278584cc9c2d64eeb898b54f4499a73f2721a6a79ebae3647d0b2ec2e67b7108dcf541859414f5769916a3ad32cf91c3425ccf8fa0e8d84daee46266ab8984667f1f0b16bccdd717133658c569844c8345942c555845c2ccf578c54e4a15d92719e9b315620d367aac2859e5398ab507b50aec658c5a4ac4d20f6bb3145da4445d2e4cd9e2bb33525d6b18c87d42ca715667abc43596bb19e3f89b75875d46320d73fc1c9711ecf15a53996478a745daeeba4ac4f20d390a33474fc4cd1f69d642bc65aeeba2b53b391d74119e19eaf4d9961faa711aa12a691a6d760fa658cf4daeda73d4c867a6c628a8cce0e67aac29cf641c46cd71f08d1d67a9b4caec2747f2ed32cb07b33d6a266bb106cf4c87b53bad732b)
(k 9 15 0x227211d647e170d04dc8ceb878f73ae27250d35390d5d90d85b2c4ac9b2fd764c426ca791c3616fd24e8d909918cb49417572fd27e679d641d1b24ecb91a66422122329ea16994261b230d710986b2e460d729d6f0d42dd71b1d60839dbac9ec8e1a23eeb1972390bf40bb998ad2e5d651c5e5a4ad1b23675c5c759470b10b51a1f23869330bb32e672390c1eb215786c8c86bac65a2691c9432dd643512fda0ac490869c2e5649ceb1125bb1462cae26256d31262668e5bbae4a2830f24242c5cb16569718a43617310b1a392199bad961a662a1b3910d9c8d315ac52de928905ba16995d89b35c2dd124ca9da73f0d75ba6685bae363ac658cb5da3489a6c8d9d689adc485398d9962e490aeccb99a26c52660e651d662e26cc529cb920c2e62e4e636a386c2e0f051a64da32538cf57891a24698ff8ca644ca324ccb2cb107415224ca6d760f789a0a9b3f47fa4719588cf2ec4dac433d2358c6433d7e14eeb26c75a46cb58899a3669a46a70facb11f7fa5576999088cbac2fc9bb5aec2329923e9b5dc8e2ed5)))
(br 134
(br 88
(k 8 13 0xad12e15651c5cc3838ab28c95b0d9e20cad16a8bb5dd641c2cbad975916e5195b4913646dae41d5a65c2451851c6d8616f1b3f57642ca19471b237130bb8da56c34b814e7387aac5ba16a311b42d46cb16a8ba12bb0752b6365db0e0e30cbb679dc89889a569712195b3c95bae2219f0b13653c8c95a7e29d9eeb7e8eb26c578acb0e7e75cac979d7131d64895aa78d8ad2ec265776d244859d691a9c8885d9fcebaccae0e5bd2f41c9392724f47b7bad968b)
(k 9 16 0x8599ea310f8399630ce235d0a7e8879ee67b0e7233e12ab20e7b8ab45e1618669c1cfd67abc89a4645c2be867ec8d760b791aec1de86eb8f889a56cb11f89addee1772d15e11f969ddd6ad2568fce426ca7918af95bf4cb85a6435cad067ae656bb8b8972ecf7176cf618bb2167b9768712b83aac4acbb50b3d1619eab0ab18a679eec350a0c5a97e5b9569135cd219e41ceb55a545388b5589ca931b29248e328b5ba443ad566790733c4999eeb53ae4ea20cad19ed70d39fa464fdee1d6d767d240eab720eab458c55a9073dd86256c32d59f394088335c25e36072538ea4eaac6bafdd71f0cb13ab92fd222dc75afd0618475a755a2ac45a7eb720e75afc5f9364a916af3ac2c24eab8998649d2f65a7ef718630c93a7295bad0642c4e5455cbacea6bb3c46e4250d4123657a7f3d9194120e5799e9fcf65627f1b197231075790b9f99f2b45aed331117211f5d9a6895685da8c2ed72ad8b8cb2b54e224695a82b5078b94e790a7758a783ae55634c75c459e0eb53ae45a8d3139699454e895b846d8b39142314f756a25861471b05acc59646d86f719646d7e49d1b5bc2d320c56199ea106199f2b18630d8b39509a4314bb5095a790bb2b58649d1328c89cbc5d95e53c6d2644d0715e9fc6c7bcbd6e8911b32dee44d1b1765b95f072fe1699458a320eab34c56841ccb3fab6b2136b720eaf32e730b17e5b956698ad2d596f715a20cd72b6b232c9fc446591346da645dd6ada4844d6e8b0af4995625c56a4d96b59cb144597e42d5e5ab3d0305))
(br 139
(k 9 14 0x2d442d2344d36b114eab1ee899073f49926ad585afc3151e12f508eb4cd1eb10b17ea0ec561831622b511175ac44ce2283b0d9e46d1141c7f09b29d624c912fd1fa629365957cac41e1620a4c9aa83c2d7e20e7f075c46268f10b4ce0ebf5592910782a22c5226f708f919d63f53383ac586ad1363554e3549933d7e284bf29c3f8995f99f3326695b0c4d94f5255b5789b67c8e0ebb18a33ca9c6c678d54444e9433583ccd7613329222cf09356a0e7eb15d6d70935595a0d775a4c7599eab1d6498a367aec2edd641ceb55851aed9e75888af0fd94a22ab43c55946d708924b295192317229d13357e87128e22bb4690b0fd91aec6795e2ad5a3adae2870714e47d36fd2868da4d7729146558a7758eb678eb1d66794347e8a75067d0edaa2ca577114c8f720f0b33c569aebf073226662ae862254613667ca4468cf41ceb559e62226c4d87f53a343f48d1fd4e0ff1f0ae94b3d369991aedaa950eb29287a8d360fd4991eeb28d6a24642e0e67a1e9b57857c1ccf43c33d0757a6c889fa67a0e87b155607e99c8f2be524459ea102d50b29839fa33c5988b144dc3d8619eab19ea35f8a342c4c63642d46bf23628e0e47dd6ab14120e75c4666247117b9312244789f9fd372308b2bd8b0794b0d5a112b10b115ec583aac41d563142235151b3d6a4a42b4d54d888b3d474958badae81)
(k 9 16 0xd517e2fcd729e5e2fca735e7f1b1ae5f8b1658c518abf17e4dd8a6bcfe370517e1ae5fbae362ecc517667a6ca794234cbb34a9c4a499589762c58acb91c445d94e34dae106c32eca70b75db5e7e91bfc51e222c4a70af88b16462224cafdd71305faaca15d861957111970562850cccd36789b58850a9c998ab41542bb33c4cd9650ac4d22c42dcd3a38d3162c599c15121114d942b1065b4e8e32cbf99aec919fa285a6cf4c95351ca12c489147314a78d976b517e5891320d4251d8a679231332b5db0c314a15da274f142539961426bd946bdb5fa13250aeda6284ab29c55a1458b2d8b3394c1c538ab8f99e41ccf20f130cf2657e2dd4eeb0b753b4c53b2e8e26446d6f1f1d6cf8788dca43ad4e3ad9f110d294b543ae3e3ad1b34caf5399e996b83fd967e8898390794a34878b783883ca5fe9904d6670794883c8c91bfd32d513322cb2252a134834ad57227eeb4cc26dae2be87232471b4cc457600c369544895dc1c81928af2e5fb3514e32d075a8b5429130919febb46c1e4a0fe49b2c919fe28526bb126af040ad52e2ee0eab7e8579a68156ca450cfd5da268587f0f7558f76599eb523e3f616839263f51b41dfebb2867e90b44cd324d1267a0eaf94a6442d5e2d4a7658a72668795f075583ac1c47dd693107389962e4f68d0ea4ce5242d4323ea1c8ca1933acc1e7a995d8ab3ac2d4f61fc754a53d26d32bb67c44879fe14e55c3ccf14e1a6a74c99f23085a661e93135948ad26cab33cf31115a539194cbfd764a469a16145769911653a5c5d94f07092b4e0e20e162ee1ecf57b565695)))))))
(br 92
(br 136
(br 99
(k 8 13 0x1b5db1f14347e120ea7b498ed51c2c5f9172d63e1ec9395aec2d6565fbcc244c625d7642d333d8671ed06314bb7986320ca30a6f358bec495ee51e1227f0985899c7c5a89b29cad76176a12270912b47ad5e62867f21c958ce484fda191e050d467e4d667213f5e68312b2991e3dc90a0475a1a6c2d64212e4ec26667b7db3c1ee99a7ca8a3e262ec47a4ccf9589b23c4d91e938f8f712b4db3c50a4c23d620a89e6568f49c5ca61d44daec9d2dc47d3f4192e0c73347ac4489421d50614d2e1d5364cd2b478a894d333db3df611eb3b2c3593319e4994d1f2b25623e66fb0753d8c6588670c691136755b99e18c93b3d3f4328aa0c7dda3b4bb07b7687b5da7c23cf623d3ecf0f3898cf03cd7d5149dda8f958672568f8fa4d6aeb)
(br 79
(k 9 17 0x2d5174d45d9e72b076a3e7ba36849ad571303162e5f21e362ec9d3b44ca2ec593b2c3b50921c3aa8c51a661647d2b42c4ac9131885cac914d97f4311b1ce3e5fccc8f84d9b686d512e5fa8c5096a143335391942d7e7b5d884c2d1f10b4dabcbf17e0dab5122998faede73f1e65d8bb998f30c5559973305ad0e5647c5451b437983ba3457ac70599aee423b49accccb23ef387c1c6587ecad0d5d88597709176b50ea5da9cedb88f7216af28c4d9fa4f4a1316424861abb242cb4c8438a3398d610e398fe995383f922d508d368fe48a6536bb18a46dda0f33d5da66cb8b847d6e4d996b115ec50c58b8c55a88fbf4369223aa6c48b149ea428d4caede7230af1fc3f88f2dc9cf789887cad3513284a6e1650c9096a1ec7f299272b07b5f91748429cd60f330769e5aa41cbf1429b4cc8d76484ad8a626c4da86430912150a6424f2b3d854687215dad5e6cf2660f328cef1f11b071aa47cce9b32d7644c9b0f28f678bf2ae938b732ebe2dc478b2cb3a82cadccb8287b0f28f67cac8993d515365163e5191e65c5dda2344fe57812869f9331ee99c669223d0d21a276bb1fa0a442330d3a88d76ce45899e1ac5d9624ed0c58a86662844ea363f214c849e1a8f87b95aec8f85f23e56cf5a95b44c46ebeabcac5b8f76703fc85324acf6a12568f236485358989320e564fd2b16e3d91f3d91c341f883a0c935695d2730d4853247c7d4eeb)
(br 84
(k 8 13 0x4993a62beca72367b8ab5a94f0d1363cd5621e9365c5c558c5658c509362b2d6a23eab7694f2b14e16e25d4e9328e162dcbf7982667ecacad0f6f349abdf611a4351f6a96ea769cfc768af3a94e3cc53b4ccb4687bbec699f6a75bc8c6289b34cfb5384d9a67da9ced8484da9ced87c1c5589d075a4a72f77d88f9dc40a3d6a28624e56b77684891eb722e7d85b93e5647a1e8f90d47cea930f64992b41a354eeb)
(k 9 14 0x62bcd36af28c4ad8a8f9f683aac0f787b152ecb20e7d8b13b4f7478b52b4f38f8a324c97162769ee8f65bac7e9ee3dc7bc4d3625713558879515695195a4c545494fd2295a6dd6cf0f7659d62c5461972746ceb19675bdccf2991b27eeb048a5e3620c7ebcd5ec542c0a89ed2f219f93f27e24ea32b75b3c33e5ef77d90b27e122978db149f8f3579d6cf19e505d64fc9ca82eb48bdd323dc2fe7e75a4c34caf79b140beaf34c4992eeb79b3d6a1eecb1623ad26bb1d6cf2367b9075d99e27e9333dd6530f39fa3632ccf7b8a0c2ccf0759cbdca0a329d75a647b895cfd07256cf698519a73f8d889afccf0b712293adcfc34c8355926505194cc7c67cadd6a725232cd348976b53bc3411abb1565b996ed958bb094a3ef35da3411b1f5d9333ed1f76aae2e13651c2c4993af30ed57bec3cd1a1ee90bec9b4c8831e68d4b85a9dcbf3daee7e3eca3075468ed4ca6c4d94679afc8487ba6ca34c8f77dadc76b2c3ec33997171fa90cac7b4687f0477dabc5f9ec958a19097c95a12514caee4643c8f94284819caf3692e8d90aee0e1da4c9fc24d6a8f132bf047bdcea16b1f22e8f49aac4c9f676adc4acfb16b1f498bf5583fa3f1712e3fcad1a1fd32bb75875bec3f5e6b5132285f63cc3f4d2bb5ac842a248bddf615a930854895a9b759434cc4d9d44d8fe991f6935dc5c7d93615eab2ee4e16abb2469b8785a9ec569323daec5aa4c8b9da7d9329b75cad9e95))))
(br 144
(br 103
(k 8 12 0x44d1710f69cbc48d762470d2331f1638fc5dd63bd1f69846cd46392e57922bd7dbf452d5e2bd5625641abdf629c929329b2ada609f58984b513e9913599bbc5a9a67d8ef99c1577070af5588fa0f3309b4c846a653f235d91313f2516b50e1a89a6448d3689c5c7e8975e93ea77590710f4ac9440c2426d7a77a6420e9177a9da6d50bb5095e4f84ebbcde2bc82a6abb838b29aa9aa3426e3e4d6262ecd383a8434d364ad8e14d3f059290f44c698ef5d8af8994787a344b9761029b579a6a14c90713e6989faecd377c156a0f71341cbf0f649976ef22626a9ba7ebd27e4615ea197a6e1211a9527e4c9fa2648d27e831059fa6d5ebd1339ab1df6f3)
(br 117
(k 8 12 0xcb21f2f0bd27e3ef317662a3f3904fb2d625d8d38fb545d8cb4985897afd176d54f91f197051aa65c4c5f93f0737ccc5e865a7e0a35417ef328d3abd8f90f41c83b544cd3f055dc9479879c7d5613f075d89d136499334fac42353ebb10f49b1597171622c57631cbf2acbb998bf2ec9323683a82ab18eb12f45ea8e3efb0b71063fb2d3e43c7ea870d41d7632cab1dd8a32cab2ec5dafc2323fb2d3a41d769f999050d33f97f1341c2fe8679c346597717948a0d1c50502c50ee931475053ebb13e5dafc26d7ad38fa644a5328291b4fc1d522d36a882adc8d21a4148f9d5a6d554851ce446b550f20e835e846d07999418fa64839138db543f8b19eadd3ea7)
(k 9 15 0x3f4d513b1ab3377a56d31295bc4c99bec4ad1345e5213e34d1b05354424d377a657620a8d095c150f7793e9962b2c266994e887b2c4a51a4a532ef3ed7644c0bb2984a2e42666ef3ed62f31624a5de5f89143d4e1b63e28495c34176128b9323bc959dea1c16669d05bc150d9591b28dde1de8ba5d36b124a21e7328c974c97f1f7991b4349584ca75df33132c51aa4c9e64b84ca25460d6995bc7c3f499778b75490543c36c35aaa76984ca0b2523e5f9de4265223e9f8291f3bd622fc5fa54ef4cc6c4157e4144a6128d2c4878999a60a1269586a65de1b42349b4f92a998fbcc53884d0d0d47d2a2fd2b20b430db1f4fb557610611b9aa0a9151858b1c82abde7331fa8d9253f539519e71f20a2c5464c9e6bb7dcfc8ba12106cb1a665bbd3232c5ebee66132244a96a90f5ea8c5ebec548752a5aad3538fb21e4b8a3bcd5e9b1367794e3be5299a8c133474cd3e27d0f4ccfe1329f51b2d623ecd30998796e2652e4cc994fb2d8a3f479884d1e863f4a143484d0e529903f9070d15f434cb544cd96588a72fc42682cb4c83f91a994f5336aa7d77231e67d84b06f5e9329b6984cd464cda6bd07b699294d9bc5ebec7991f698837d93365a653a3ec51c7d9fd5e9b2367da8c47de6848af999332983fa7d324cdf6ab266869f6cb5885a86725c39a7d328992b1329f999337daac51c9f8da1e264ab0fe9f99b2c4cb4d8a0a9434a18da8c1aa4ca7c978daacac84a5230d6a8b72564db5552d317afb538d54142847dcd51a0bfa1a1a50c8cff4c884a2ea7a47432130d1331f6aa5448cfe7e891a6679a366a244489323acb43ce3ea1994a18998fa35aa18a9acce0a9f1433cd332670521253ca51a3cd1712e3b8ff3358882d1c4ce52ff4cbbd7707)))
(br 132
(br 88
(k 8 14 0xf332c4d97665a7c2b691a8cf32ee1a146f3146cb0f386aedde2ec51b2c79996ef1761463fd6d97350f35dc353e42cf31e6bb3ec6592624ca0a047d907353b5475b6387e92379a6c4fb2d7a891e626c83252f31de1a2dc3f61b1f4f84faac55bcd7a3cc7e9294d63649d2979aedde15b1b0ef51c2c41bec2ea6a3be364d5fabb127a088f3be52f363a5c2b47f43ca31965d9e67786865977354f879a6ccb0a1c6d339a93594aedde21e1fe8e79a6c9490f9aaaccb5ec1c638d53f45ebec7bc4c41e270f4d90d2269f558639defd13e77c1d764a4859fa49536bd3bc23e4a94b1de6cf)
(k 9 17 0x638baed14e5192a1e651cfd075489aaeccb3cd3ed51e628cfb112f39f8d51064f936f367af4289da1f679b3c8fa36ed6391f33c519965dbb5de3ec699355d9e614552d527e8390b32d1b63bb6a2711de639133cd5e4b831cd686bce7e415291a6898f83d93579abc79996c7032ce5de4166aa30af28e2e1969f2be6b511de3ee6a971aa2fcfb9a8f394896c1424d5a31c9779ca6c21e729044bce6b5526a3cc2b5468394828d5b2996d0c4e546fbb8cfc1969f9a9394d57b23858d332c971f73f13669c8dee12321f075798e9b11f8d88fc6e7e46e0e2fe46a320eab083bbe7248d3ecb7687f3dd0f31c31e4a7e9ab0b22686a2eab092a6d8efb0aaa6c935684d926ad9a9aa1fa6aa6d7a13507f9cca536ad77b4c18f2f828ef9483ed5e4d93e3ed8f354a6a248d25056b1e0a27d1b3508f63ca6e2f367a048598e5d869a041df0b18f1f40a8e723ec86b4e5e4345ec7cbb6a91709f8ba1f4318efb658579df291964d9355dc5de63ecbb10b4cd3e87b2c43e1a7db5493a52f31e68998e17699779c45e9da7985d926ef4c88fc35176a847cbb4c9daef31ce23dcfb085c3d471f40d6d2e23f0b1aafb11749cd616e77ca61a31df6f39f80a3435da2e990a2d522e811aa42d4612a44b55767990b3b5969f07ba1eb70817bb5536216815188f26da623c99a7d0f659e6bd91d042acd33ce4a41c698c779b3d239c89712579b3e0a2f467a345399e5d9fa2ec468975eb3de6510f3a8869c1c31ea2f367a066a27e91cbc4e976f3a0869af4c71a6ef246678fd41e6a34e1a9f98e830c746845e46954caec31cef5d897498d30daef2aec767bce5213e5dc6c21f354d935559355dc1ddaa1))
(br 140
(br 117
(k 8 13 0x11b53a2f0511fa89518b91fa0b544e682991da28daa16eed488bb17699354ed50a549990d8fa462862e495174ce0a46d2532e6a16ef7197331124353a992664363ed5a08a0a669929c5adaa7ec5c5ad0648923538cb8b8d5a0c34658999e5ab355885253292a73051aa92c5c32d22355633576a7c1ef714a4a1828fb10d3eea250a9daa272a32dcd576aa48b8917d837a344953a9f24a50596931f6b7828cb15a13f0565ccc24d96256937ec5c3991e32cfd41bed6220c9127cb11627db2c2732b49a167dadddac7)
(k 9 16 0xa9435a61f70d45d76d52f4699765b89926d961de86a64d5226659a6bd87d045ba3646c9f236b78286394628e36b711b4fb2dda2dc7db2c1bd6ed35ea4447d0d778af21ecb1aa4caec9aa1aa34f8fb1fabb13ecb1357d9daa36384fb2d7ab110d17717a887baf47bc1445d97291f665bb5223f4d5508c72f4d51f6fd5889ca64659da3150d4c9ab0f10d225aa3bd323bc65b1dda71117949173ecf70c77d94f1b8285b8fb65a257a47cbd434c54c8a32dc4cc6c7db2dda911fa6a877aed32a11322ee2e7da5e43daa4ccfb7e895a6a9f146bd1357db1cef8dac6b69706d2663e1630f998a93bd1f7689920c5056e730a931c4cc3d6e6a877ccc63bb636931363b6726a8bd272992ab331de1ae3eed8da8e163dc930da999faaf17aa31062445692218d12b151b1df63b48293231d62ad0ed95858b1df72518e9489f31e0a494fb588ef4c84cbbddb1b146a09620c31f2830d3ed2a23e612c53ed55d853adc51a36778b754c148586f8f976504a1142ef14287aa54ed506b2848dc7dde9911f378914caf5a73f1da132ef6984e5daa37d929314778914fbb4b16590d5d826a9f65bb4147354f851a7d7a3b4a177c2d0d0ed548589da915ebee362651724a1b4914c9da8b9769f2a44c87da456e26da6bd7b85d8bd48ca42ed3e5eac5fb23076a44ab17a63bedee6989f09cc4d22879f669af47d9a72f4c848c142270f4d95613563d0d76b15682f4ef69977270bb58c3daa1de43646bb17ad3057ac4915ebedfacf))
(br 117
(k 8 14 0x81244a11765bc1c5459e5451e50c4c658b723e50b554e1972b5a8b7226d576aa44149112277a1848c4eaa136559472520a83bb4a79a90709b28c99a1943392265586f5189799f2520eed4d9255fa46a642c1fcbf29d43071365393951c7e7e25c3b4fe3b52ecb33c4c9dab729e56bd0935a8cb11e23d272b828fd2dcf38594909365ccc498de14d3624d43250a4bcd26b589b1c5882accf9c9fa8114248a656a3dc96a6425a997bb2ca1b546a932f304ae7e8f9dd2614e915b91f0df6d40ce6830d26e8fa0e32d2f46eaa0a149bf4929aacf0f724d1ecb958d51518fbf4cb0ff075d80fd40a3ea2cb07ea4d1ec7077a88a8a04b11029347aade717)
(k 9 15 0x10b44c99c1c19e819c8916aa0e2056b0d0de12219e819cc4c48a47074cbbc7985195665af479996c71e6272a33ccd626476a8cf33dbbe260834fd32bd1e665b1e1628cbb0ab08f6792f49b4d5a5d996b586808157d0d5a85a8cab286bb089893a8a452e2ee46cb0ab89996f38bc9c4aa2632e2e19669cad1317665d0e1a4343561ad30bba19aa5bc2e7e1a70d08113743569ab0b2561229b34d1e2ac8ba6c86b4d5a4ad0d2f5ab136792b256d317a1aaa11374395c2c56c5e46f714248d4e1a665a056a266cb17a77a66314a795b4c8f942869debb8387b9a657a043096b5115e5da842ed42538358d328cee65a056b0d1ee508a76a8b540aa429d42265223dcaf34e56bd19e2056ac78589b2ac24ca385996ad1563dd972b1de6598a0af40d451224c8108157c8d62f314248d0d4d5624353516297256a1a670728699b3ea2bb8bbf41225ea9ced9a8ed638a712654ad47fbb6562447fccc89bb5de1e65a8c565bf62e1464d9de2bca3359252d517a8a041d4ed548ed5b9173bdaa0de9b5ea444d4817786f6397ab1448bf26ca32ec1de56539dec50b57ea0b1f122959334951779849b1c955da867e14e5f95365af465977170a376a2eef91853abccb17a19cc52c4a7958af2b62eab0c59996a122a953b4c142bd3be7256a8c48a3e2654225a50a64b177aee0f1b))))))
(br 88
(br 132
(br 103
(k 8 13 0xd71467ebbc9a89d8972977c1c47d07418c75694e2aa832b4bb77b0c07f56c5d3626d1626d7a35c4d89b4f81fdaa9b5ec1d77230c75693331e2231c9aa9c8b97a9b7e835d36bd31daa20c9b29c2055aef51c2c5690f27c4ce2e52dde4f91563ab546444a721a445354f9254458ead55851ab45688f4fbdc5ea1b0f4dc4c5d8d72b4d541c9b95a4fd4efd868d711f2541c47976fd11620d366b976d55e84b91ead63bec3546aa2d366b89b13651cdc2629bc8492cfd36d55e9294dd133f4564ba44d0f40889c8487cb68e9483195b9f8a15e8ee45d665e117474fcfd91a6e1a20c9dc4c98a4292bec49d064ed0b899254b5f6ad6385d9162ed374714982856d565281099cdc99b1e4a08b509372f909211428194d65def3)
(br 75
(k 9 17 0x90bccbb0c3799770d17679b1c2ed7a2ecf30fe51c857ebee1a30cf31e6fb63a0c4591722d8628d11222f363c4c05d258a097516c779907135319264a53551c6c12e4298a52f35dbbc3cd761d586186710c338bf4d520c899870f0d59fbcc44de7174092f23c91a2655c86cfde6af4582bcab434e2fd35457a0c41a22236c32ad0d38861c44cb0f22e51d865255e444af9fbcd52176a309ac3cbb2ec1c2ebcc3cd124090d41bf4292af798750fe895db557a10787c4c22636bb27e175764a56ef377a6c55889aad3e0f33b9c45da0c87aae8a96f13869291358da524d4f386aedde47c9a935434e249d4f4fd1f41bec8591b28294d0d7650de6ef26a94a664a43bde61be87414d6b64b5498ac4d8ead23641cd57d9e61471b3ccee28c4dd247da0c7d8778d923868fb28cab9a879a6e7e71548f326423691d25363cd0b3ed06d55e90b14951c6d3e0b52529accd7613359267350812eca5471b09b94a164a49ed6636f377b5c2f50d5587eaf4a96183f5f70d355060fda5b0cd52ac26d7a132c3549df1b8795a42c2f65efb0a377c6daea7)
(br 68
(k 9 16 0x226659f68320ebb0a122665ca4fe57bcc2bccb79976136f303fa6de656b0c0afad8d71b5182be36a34db5c2d5264d8828ca1c56ad72b66ac3d46cb40c5c242a3658a33cc939333f8fd518999fc2a8fe7ea8ea6cb4084ce6acb47865a0447cd5218d9230a34cd96ed0a365a0449d1b0aa3fccd965dcd5aa9f1461ae5d9e7219485191707478bb28c5b9ae28c6bbceb3491760ed31a854735196499464f9ae35de619577218d8cb0798a69f26d96619fc2b4f36192765a2c8598626d1b79abc55d4b56de632d0b266ada16f39b8cb24b0ba986ba346ba846bad636a340bbc32c99a2ef39b865c3cf319619546d78d8fb3cc7da9cb284f9d66a94b2dfa1f60fb9f99546d721e43c51b5e2ecb6aaa443d364f5e61aa9b05253d33c6d36f36b826e370f11b87a648dbcd863f50709b7e8ef4cc6c3f4196467f4db557623c4c4e63fb5c3f8919fd36bb0e64f53647839a9dab0f24a2668b478548ff336aa7d96bd15b48c8ba46652d5ae3544fa1e56a8e2620c45ab45a8fe2a71b5789fc6d074bd46d77d845a6c1073f22e919fc8dbbd46d71de3edae2373f0af230fe2bd6c45d1d36af7988309b29e370f14645ab44594651e1e578fef361820d073bab4354de578f341cfe41d163f4d54fa6c8db5c4ed358d83fcc52979bbd770d0bb518bb3edfa3bd0d1fa92a048988b4194177975e63ec3ed133bde68b21a9aaec5d8ef4591ec322a3beb647d133bca0bec8fa2677c2d0208f3342e6aa35689f2f4a90ef43d464988da168708642cd73b0d54d6aa3ea87274fd6c22e9aa830f12f3ba4ef3499353b4879de76a0d4654d3328c3183d154d7274fcc596c7)
(br 131
(k 9 13 0x32cc346c418fe1fd36bb23e94a6a5a8caa30af4d856c6cf351986266a36583bc6d0d1066594246d3b4dca576ef15e6188db5d4628d561570f1fca30c6af4d89994643d367f65aa446d8626b0f5599621e45de6ab32cfe2ac7da2691a8e79a6d5e3b5353cd460fecb1063e867468653fa6c418fea15daf46183faad4e15733156af113778abc8e1a4a64355418518fe99cd49aa52ef0fe3cc355a2dca31ac579fc77ccde62bc559aa48e1a7f21a4ebbd768b0bd8785ec3c27c54994a16bc6d4628c8b79826cce9f17a4fc3c1c4a18bbcd561def31de539370f1162668b77ab58622c509231dcaf4daf4196366a9429f13b86a5226e36ef5d86f0c33cd3345946ef032a8e362ac6522e669f0ef999fc5e9de869139a9353be670f6590c2bdf643caf558bd5d8830fe4fa1eab30d4e0f345abc459354f97aab17a3f4ef45b0c435064d52977aed4230c458676b86722d3f1b13a4d55629ce63ccff0f09f43e2651e461df4779abc3f9164f86aa0d7a4351b4a5debb4d87ea7c4587f4fccc21b599ea6b0f091a6cfe4ec7f2749b77891c34d54faed9651)
(k 8 13 0x1133ec5d8fe4a51b3cc90b555e9b09b378d52750d3fb2c65906a716e3554e0e257bf4990d757b55360e2329fd96a90bb6b86a841aed326f1e64c9aa7f1e64c822d53a3d05aaaf4d91b3554e26c8322c356627f65af45d8b721a991213ded2a9b553605ed4c3ec85356accd969f2361371b4f9763bcc708b4d9af0d5b8ef1de3bd0d41b5c9f87f8690d46dde9b798418fea90febd1264bd06c721a63a7c8d8f363838aa666ef6588da6ca71e68d8a30ab38bcd02d70a34fb2c5399646c5593623d969fc45aea914e479ae07f41b5de62927d65af48995935d9613e45d2f6ba8e3614b51a36d732de70d0f38983cd07135691b15a79c4d1e15a7f20c2929f939f44bd3b4cde68f65b1c8985ec2e4a4cd9632c49aec556be35e66a4a8e36035a06962d636a324e31e66cb262a08e292a8446e6697a52102c743682ad79bbc8715)))))
(br 140
(br 117
(k 9 15 0x13f27efd4bc97b2c434cf4d88f5387e96f3de1a8f65a4432e5e3dd1e1153de6e8f86ab45b8ed3dd1e32e5e44448d3655d4ed567cac5591e23d0f4d89fa447e96f2b2226ac3d4e1aa6f13548849c5d3395a3c4ca226ac3d9628cb7266768ed5196e659c485a524bd1b76a6416f47cce924bd4319733a88a32dc20e1a39a9e7f1108f8b9f61e48f22483768cb9995115344c6c3992641cfd4ed56baa435506898a4a3c8f888cce56831118b847cce6b13568fd2b48684ae1b1167890d0d569904cc7d7667b5443d23a49413b65689add364fd332647683ca3e674911f9f9aa836b88ba3e95a470d266ab21ab72469592b99a3c47a56fd15216f3f399134cd16d52264152647ca9cace71b538a0c541e51b3565646e6a8bbb424d13af9219389d086d58bccd969f222222bb7d8889ccc324c9f478932669f898999f6d511f868a8c355d95c45062dc41bf58a23c8f90e4591efb1334f89998d1f13222458a49e51ec308f50df65765e3ec7dd0d2f9a8fb44c246bb1f2668f99f2b88a0d5a1224195b2f13304576a4e5621c6348a3c20b2745dda41489dbc20e235f99a7d96c7)
(br 103
(k 7 12 0x2457a2ad3ef708b7db1c4d9f643d3e7790f48411ef74da457a3ec9988b4ae4287b0e5e990ab4f8bb778a1aac41935a1aec19d06438a1a5e834e91ec363ab44597622c2ae269f0fb4193347b1dee186c787c445d84daee421aebb87b545d8ef1df2361814f3f45c344784dcfcbb6aaf456b1df6fd1de3bd862ee461aabd27c56b1c9ac3e263bc53c3e16a3)
(br 75
(k 8 15 0x43d762ad3e44cfb63ab426c3fcc79091587cad864cc53a5628daf217dcbc284d75d8c74ae2613e5b176917b92b14f0b87c4447c9b1335eb5d763bca78593328c56b1df6d50c72470d1164c97aa12469b266ef5d88f1365dc8c428ba5e854916836288f435362a54f2b618579eeab17a4fd52d527e4ad2f7bc345d95a41b1df6fd1761c4c5618bd0ad559769918aed18ac38f845656c34785e8a92f63e3f656c34d8c30e2bb25663922c513f51dfa519229b13f3fd8ead7d8fb2acbb152a36b82b4c5559872b0fb56b1c3b65715898bb1768b13b5da64146a19fbb5de30c56a2cef1fa519326aaf41330f6181ce7ea36baa54f1b)
(br 68
(k 9 14 0x6aaa46a8f743e2621e7eabe369b024f0d7ea428b5b9252dc999266bc6cfd57bec95a6616f21579ee16c538670509de7e8b2be57218d8bd2a49b46e1ec304fa4248bb4c31fa8a95d4557a738d82f6b71b0a754b561e031d4d1ebd7b849bfc44c5ec8cb68f13e7eb5493931a98ef2f5fa4d4bd48a431b1fa399fe44d1ef7252979de4f8752447ea7d1e27c4fbf5ab3345b2c5e9fa16e7d8af91bf61a3ecef17a4593ecb282fd7f87d9968b0994d9969f09f26596bd1fa4893549a66ef8d88b2f43f53365a7daabb2168d8ff3549121aad4590d13f48a426522665a3c7e90b87b544867e24521a4c6dde0b6d711e4cc836a896a6690bb4cacb4f90f35cfd0ea29ccad554a8c6191e7e861c3c9aaed4642cfb6a85bbed8a23c83106bb11b9a9fea311b4591e4d546c3568a0a666f2521bc9f23e765ea2ced2669dbec8da6645ced4ceaa27c4f9266fa18999bced22d8a28df75b09f24d1645cfb1ab3337890a14d576cc596c7)
(k 9 14 0x879defd2b42b58e1ccc74ce1f2b1aa88929445fa2b4d73be66bb0a95b98e0a95598f11126d587c2c2f57645829dfb0d7b8fd3548f63bec3ed264d90d27cef5d873434436229aa7d562ec8b14ea915a47b1d871b08b31e6618efb0889e58e24d1733938c727c99bbc57622515219ad7d2f8d886a2c7e88f48aa4c77b84cd1c5498ef712641c2c54aba778d58bcce1ecb0bd579163dc8da427eabd362dc4ad5efd3dd1b61894921a384f89f5ed1e4e2b42f4d57ea7e668b6589b32c2653665a7c7e9aa0e3213f596bd5d8af1aebb15d1230d45b2c9795a5bbdc2f48b1969f3bcb626c4daeccb48c6c618d7186a71f6998d96e2edaa46c4faed3365c84578af1de8b0ef459ee9b6184fa3e9b5d8a3a668b27d96fd28c8c7d8ab13343ea6ed227214f8c342c4dabc61a2c85a8c85aedde2767da3ca4ab58e0af39a6ca713331df643d868f17642e1ea35e8bd31c4195a3dd0f4d8c795b0e5e11ea915224cfb30e1a23d7a7796c5396e2ad1e56a446b97a869494cddea30c347847d655ac78d8ef256ab1065693615b3377aec2a54e2f4c78f891ca6560b794cac5195f2377b0c9f89b29c8f5e8c79d8bd31e82fb7e8ff24e7bade5065e146832ec751fa51ab5ff0d21e4cd1b768992764221f4186a7c8d9ee8793394aa41bc7547854a2c27ca29d19d062645195987a0c7b84ccac868f2c95320c8721e86aa63b6568f08f419768b38af446cce24c4ea0d761c47520d4648d1b2533345bbc1226f4792543c76cad33266fb41841a455a4ed3327622c8fa3bec22d3b411764bd06ed38b1d9715)))))
(br 148
(br 119
(k 9 14 0x45ab445a0af32ec8bb2c6796e6a99630ccf2bc9b1870d0899f99f05798c31471332b61861cade68b2569b266cb25632e66bb83c841325b9468b8985195e2b5171316e51c2c85aee4a050cccad85a8c5192b13256ccd16c325628cad99aee0e28ea599c31e4a28e2e61a669d12791a668b6594b12e4357679186186c72ee8e1f49930e96206669d12661830d426b5184b8fe49a85762ec92a8291a8d373f08385976265254dabc31d8a485420ba5bd5c91cfd3648c4d9759e13631d425d0f2ad40a2de71520e11e33a2c45abe4613f91a2d5a22a102a183abc0a26723cb78a95783a2e5641d17266639e495a668b65844af422a83b0c9395a668b13350abd76103250cb5488b40d3c1028b61845d3d8e51d5753d5f2b1262bd15409332be471729631cf257857d04c39fc35e6fd1422058e5b89fbcc79a2526494d71ae55d3f79abd362b44b8a144bccd75181e55a3f4bd20f215090720e98c5d365d0f250921147351bc938b8a135e66895d841d1a3caecd72864550751931455262b4d791c5c83a5617d766bccd971b)
(br 99
(k 8 13 0x26689c45d68f3547583397d86fd11f7e91f92aec7e93722a7ecac7ec351e45626f325615695b3c51c562630cd575895a27212271549de6097455872b0a7c54a7c4656f311f61badfa83286999254cc92c7d7642d4611545a3de619e8aa368f6188a8fd95b0c95a2a15195bf61af3418a322e971eecf045956814364e8596f1589ab43f44b916ad558b7106fd758cf22a50d3775a3c4ae2286a0c8a88575c4de6c5117a787bc5d1e42c8b8ff85d6d12244a7a4a99a0c548a9628834ccb28f08b4e85922f0d48ab4569fa42cc53f451bfcb211afd549f43796e2a52624b497fa262a22a86a26446667f0933e9072f1132570da09553cd2b9989322223526f38ba3dd6cb)
(br 84
(k 8 12 0x8b47906f30834788dcac834c8839d68f79aac41c837e84fd1b959dc4ae7e75a0d32c3047c6e56798899fc41e3675a3cf38b91b3f4f35792b1ee9928c1fe7ef361a6c6a87ba7eb78589fc2d1b51845a7e910e72b75875a0c445d63a96f2b61a9c354ff8d91746dfa49c86a2e4351795bdc23e571b98851d3d339192b24e4adef4f0f390a5733049a3e5679c5e2a0aa9bd464bcff3312b7fc6e0e0b1c1e428b9bc4ad8622d2b999fc3ce264ae664449109bdbeb2aaaa2f38ba3dd6cb0d5858a32d42be573345de62d4a713217d6aab25e7fa7e5a9078b94ea38d83fccc85a228aa2f271fe83a6623e2f1b65895a7eb52228399695a7f3319648d3248daa23c9b15f54d5147b2c9ea921cc9328e7ea788c5dd6d7)
(br 94
(k 8 13 0x1d699a8c8a83fcce0e75aac22d324187592e3ac41c1ccf2b7eb0c495461071f7e84c9fa831fb2583aec7b844d6a8f8d917758929fa6a9332b57889bdc44ca9c8d231767828e0f153dc4cc6c25e56fd6191523f1b28c759437ba36d52368ba56264838fbf49298646e47075da6c51895b0ca33adfa227476a8a335448d8695bf44fd2b7e88b6abad06a708a9254ccb583c6d5649c92c6c83a4e8db55761370746c1f4835d9564d91b53b55d6d71279188f12b45d1e5908ba3e4e7d0ce8b8fa5f8a87eaec7e835c876f3fccc35dff1b838732ec8b1fc6ba9c23e367ba6d1212344e825be667f146505174dcbdd6cb)
(k 9 16 0x41c2dd8630de73f12e5d895b0e7efd10b519565d9972718665a7e26cc32ed9ef715e44cf32dd0b3f5461e715196f7196fd0cb7ebae8228c57855bad8af335c75b2d6a25679a5c7eabc2dcad12efd958a34dcfcf71073cd8a65bad861d644d0b222839fb2351a6c46c47bacfd618fd2847ba367ea3d561faaf46cf73ad372b1073ad56224c322a839d6ab628c328c444612e946af4dbcc26dee519562aca1a269b22641e164da8d9ead0455e6af46d563cc83c6d460ba526228f0ba88a8dd6d7056bde6228e0e1cca3448d70c53f551799116ba3dd6cb8ba0432d2628a9f922591972720ec50a2c1ccb2cbf64610791823cf746ceb3cdb6229b05f2228f65c9c3ccb524622c5a48fd20e89bcc889fa2460e11eab2bde6c519e6194622683abde69b156ad0de47b2d0211ea71aacb0cf6a9968d9d62bdfb2b0fd4d996bb11332dee8d923225fa29efd83ab66a12313246cb21695a2665bdc49e260ad51c2e0e16ef728d276584d97ca7a0d1332de7151e693883a4f553cc88a4e5b9273cd8b7f478f3678315870729e7eeb04d97e5626c759765f8385795b0b3ac3ad6e67bce6e27f2b3ac5467e83b0c30cbb50d3d0613f55e5656c2c9fbad4e246ff65bf61a3f44ade7071867986195efd959353f60e8318620cf357c4c2dd1b95895b0cab838af2de26c51e62ec4451b4ca5ec31e6af33e5648c5b8af8bbcc2659ec38381d5326aabe269b1fa5b875a36b71d6fd44a9c1fa5fa79fe435133cc889fb4f4bc5dbfe2a29ebb25e3fcce0e20e9128299bcc3e98b2f75b2e428b)))))
(br 136
(br 84
(k 9 14 0x20ef31e6c70479962a1dc8f4b895c84959e73343e0eab107389e625d0f3cc834cb0c2d495c54768915aa5e367b9314ae1e43c8bcc5357595d3b4899e717216499e6fb57846cce4b8ff2b13f4b8fef30be256714bc3d869b12b898998584bcadf62568dc3d86133472630f0c38da1a1d5ab2b75a9c8d9ee49e8e46e5646d3e31c6713e45d2b5598e791aaf72668babb1b87887a6517919331e72145c9b89f8d88323d8f2b24221eab9591b31d0f8b97e2a13e484ff331494f6564ce6b0f838c726648d5f26505a393331d0d95933799fc4ce564ac45e933379a3c237315391747c3c4c8655383ccf62e23c831f43e8f347996669f75b2c16b0f5586ac3c5aa1e99c6c87c8d962ac55a2ecb0fe2433323655997173288ba7ea4c6c8da8d6a438a82bd5665ccd0f8386a9564cc2c27e715abcc90bec2d53616b4911aa751c6d2e2047d14999a3c5390649ca4ccd1e194b538d4422e8f22ecb9e82addb274ce92791364789aa6c9aa3ce227c8f65851a1c9927b175388f11e3e94e9f16f478731f53eb5a4c6c16b491c5360f2d5418a307939c6cd553cfdd6d7)
(br 76
(k 8 12 0x1f6979fc85270d74bc6c4b93167bdca28a123ccb2369bae9153dd1b08f65c9c23d9667956c5a4862a162d52f1b0cba4c9c9892e67bf49f99eeb8692f1fcaf33c41c97bad6e3ae4ecb08361883245965599ec50abac8ab33cce25ceb2accf418af33de60bf2b3ed075da86428b1fa75a0a196515d68f27432e631b2ac759567f9318dcaeba1d63dd1e559158da6c1d6d732d5632d1f2716a55b143155623c4b99eab93a368a9331969d14e6bc6dd72ba49233dc44ccba4c9c1fa792d66244cd74bc6c49e9216a612167e9e662514fda0bae1a2d4ff18a732746594e46ceb4d91b62aac5d8d72eceb39899c1ccf0aaeb55a86429f)
(br 164
(k 9 14 0x12719ef71af1b0ab156ad0cf55b5ccb8ba043ae6a5b85ac55071069791eeb6591533d8a8b14620cb77595653851c6c434fe5ba4e9fa36eb6b9074545691e418911fccaeb658cb12b79997151e6cf62a7c8b9861169793e47bad9608b799f6cf62b1c33d366593532cb6a6a9b8b89d13324299cad133ad567d4f8c522a27dd6cb6389726c87b2cca196f71964d899b2e1f071565d9da27f1b3ddf63148f26cf74851661a5c1e68b4d8c787847bedeecf2269588ba7dae25e8b25699a7d9645c54e2e9f19e8b4dbae0a2bcc50fe7f8becb057c8cf74d9ae43cf728c2fa2d97170559e71565b1d1a59047b0d5a11e5f3ad962bc4bc6c33d5af71e665c3c354ad679ae65bad361d64897679a6c47b2c157153dcbe4b88f30ccb75ab51622c6326c970fb44d2e44d9ef71766b8b522d9727093b2ccf45bae1a1e61273eb548f75b5c1172720e899fd5606bc9d567d22ca775ab44d61e51cbb4cd231566bc564e2563ce667f0f3998558b9db2775b2c799ee246cb3ce1e456362373122f231aa8dcadd69b4f8ab2ec8b30c45a5c23d86cf25607f47a2e26eb11a5693e1267f23c1fe6649dda9f75b2d8e79)
(k 9 13 0xeb46c0fe45a84b20eba8a8441ccf558ad61b1487a3675b5c839d6cb40c5c7d8eb8f8eb11e41c56569b996c724615a6b94e978d9ee08b41c8c2dc7fa8cadd70d11b4f996538cf25c4b99e7726641b1c759f64dde62acbb3eceba19fd43210ab0fe7ea849b28a8f32cb23dc95b3e6a045aae62928ab2b455a3cd71133ae8a9b1d699b2e2e590ab33e1619ef78990765889906ab1138ba6c89a3c1f6668bb2ca775cd53e11e4b99e759644acfb44d2e44d2b67cd4af9273ae6644cc33ec89bae6aad0eda1a2e20e6a4ac8b8fbafcd5d6cb6395316b1b1966790b55c3ceb08f32c9b1e6fd2c8bb24698c6cf332c7587e975e6659653e35c3acfd55986ad21e6b88f974eb7990756a6c8389b75b2d03172164b8f76788375885ccc8325c999f661b3ceb5689f26295bad96c713685a6231d2e4c4cf7b885a3665a7c67a46ad12e2bd3665bcdfa1766b9e68b99f2321629dfb312869f8711fea32b75c36b279))))
(br 84
(k 9 14 0x25645b0c45aac33bf4869fe25c778d83bc6d569904fc1e362661e3ccd5265d643ca323646e469927e8dbf41fc97a3bcd863ec7dbf483a4699246d50fb9f899a3bcd5e9b0831f5462d4fb7983fe671b0ed75adc4cdf67587da67353fd570722e1fd337dbcce221af320efb1564dc6c4367e20d3a26c7d8dbad323ac9b6ab5c15e99958997d8c308357beceb838af7e88b21e6ba8c30ca326c989d6938784b90ea36b9c40ea3e9cc594fb23aa8738291a998d80e71b6bbadaaa721e8d9fa49d1725b0f46c3560b332f887906519165723645a9c93a1e7f10d4587ea7e360fe993561f4709f8bcce4621f473fd2310613a7d4c9fa0fe49907511f699a74419e68b38d949984ca761f598a93d1239e87319e8f0f15348c4fcd67a22cc3a3c6c27cd75186f0de34a7d162ac8b274ff338389f43c26c82a4ce2414a7123176ad448393379846c1d053565e434d54fa2c6b906878fb10679a1ec33f8991f53e9d1ae3789b24ca7878449bc7d4fc6dd6cb)
(br 76
(k 9 14 0x1e70f46c879478dc1c2dde63cd873f33c5186712e836193f46d763ad4e3ac46ce293aedae0e29d11b1b658670799ae5dd661a48dab3f0732edf6898d59192321a1f5ab4779abc4bc6f20e44abcd7a3833d646f8f848baddb1b4daf4237255d91b3ad271fd56236f32aca490d41d06eb6b85bbad4e6287f1e6af24650dd64f51f33de67317633ced75b54579d6ab2461849196c738691f79c6d3628c8295649dfe7f07f879463fcd55d9d72d03150b4786c6c5b851454eb93a75969f186958f37da0e2acaf89841cac5dbec619563393e418aba3977077e9371d633de70719efb2464dd1341e8e76c6c41d5e51d499fa5e48d9f0d19ed54d90d246839237f92341e3628e5927dd6b710d4544fbad3a6a88ac8dff2765861997071d667895c1d8665c34618cb9793f1b1f68da0eab62a2c518a34d9965d91314227e9b28476f3458f348d5e116c31ae83aec48d16cb7f90733c67851e46af4d89b6bbcc415073f94648d0745b2daa2ec86a1e0fe711f62a2667f83b2d3a1e7591ae8ba5e76cc5070a73b46bccd463b53365c8e36ef)
(br 68
(k 8 15 0x13731cff4349ba1a7fc1c4d98a778ef6bc6c89a1ea3a467fa5e83a362eca73ec8b46e76b707fa0e7f2369b5e8c735d0f8bb2c3fd0f46d9626de63cd1b18f0f23633d463ecc32d5e70dac83b9d6d718e3ae5eb709b29e1e5d8778eea36bc6c759861d6a7236c38797626daf070c718f433161e5d8ff14e51c6daecb057bec51ad5ae15ebd0cf2bc7f86a2d36f3c49c4839e63163646dde41c839e70d18a77c6cff458839e70d16e7798b1b3fd3e3cc8db14cb63a145d8bb518acb1d1b798fb1224fc6d4e2bcb728d3721e9f85383c6d3641d3720eff0799f7518ab1c2ecafaa69f13f4783c6d97251e645d8e32dfe14e41d97358d89f99e57a2c8388b65bfc77996959f68bb1ed20c757883b3d16fb0a77588db1d969f2469d98e32e36bb0778cf9ba2caf86a3665bceb2fd)
(k 9 13 0x1331564f9464bc1c3ad3e4b883a7cef519168326613e8b2669d8a88b1ae87a8cafa5e87a4c9f1164fa0dd61fcbb51c778ff330ca1fcef99a8ca387f99a7e0ecb11635c9fb090a35c8322ce2a71f6778713be369290d4541170d3ece2929fc86a2aef798f33ac559d70f6a871355251465d8fb3fd0c43d865dcd42668b618f346d76ef83a8425ceb5b9e6519aa1aa5ba7479a5c20cb7758759f5e69f2667d8eb3ea8dae48cb507db3e47654144ed2fb2a0a204c322c89c959ea32be76a762ec75d1e0ab70efa386567961496ca51e0af31d620a8ba39da22d9ed54d91713f0522e79c8c4588d4e89dc94f321c5445d235d8ab1571b1e6bba392f1fc5188730d3aef99c1c4d98e0a382cbd1626676b553eeb6589f1d6931de839d6a31de8396e43505798bb3adaa8308da8dde46c8b3ad6ea71164e87d2184f93a5f919052dc6aa0aef838bd58444d07414fed50c74993a3cc82cbd167175b2cd349))))))))
(br 84
(br 136
(br 98
(k 9 17 0xed44c414b54091510f23479333b5133db4c42d161a663ce48aab7495a91b22e2e23c31e568322c5fa562fe9234cc7419ee66f309d1e68b43cc7a787518ef313a4c50263c166648d5b29c45cce2ecb1167d9e63b4a7236fb14e14413d393a9ec28ab5f620de73f1167dc555e26c89ad4ed638a71364794eb53b5a645d0513d8ba6ab49447d94e459d48791723631e1eb54091b3acc479a2e2896b1565a4c1e71541c4fa5c87bdd023a9071ec204f69f04395a3c828cb3aa5c23c9d87907579ee227051d52f4f26283a2b173e9312564ade71526707133839a4839d516266ad9d44aefb1512b57917077d84ac65c3cd74b87b4f86bb2c21b4d1541d1e815a90776aac484237653dcfe52a8a620839f91b959edda454831ee2ae1e0b6ad1ed3a8711b3d8fb4ad178aa4c3390679a2cd212ecb23e2569193350abcd3156f73d9968309fad49aa867232e1e12eb5086a19599c22d6a21e458ce451b542ad0ca5a841abd0f50bcd02c309d998d39b8b2b0cd39f8d34fe5218669cfe8a4ad3f989490cb938fd244758d87dbf4917bc341569f34ceb458c8c334c486b2043eb72b8da1a7122665966721866990f6596490a7295a1f4ba4a5c2c93e9cc1c43d96799a7318287ba3615ac334e7e1dc8da6c4f9af219b92165d8430cbe30cd39b834d1e911a6d765cc44d8d3478bf44c699eecb3d92e15ac32ac90b2cbf4907b8d724636976588da2c4b99cf36188f134f304347d2ed7559c56a99)
(br 83
(k 8 12 0x1fe5113a9f2626b89d8b8f786a644b87b24c97828879eca2d51221a55a11eeb0791b51ed34f86ba8c489aecb0eb34dae8f46ad465843506eb4c89fbad5a32c20a7b3289932d3a39bad3ebf06ba64938589909f9c4ea959ae1455a937d847a4c8d15a42c4dc6dae9969abc1ce7e3ddf62627343ca5bdd9613f859f624637392370f08b8db5d4646c8da97212968fa1f2b048cacda2444f23e9f398752348da44be4ac4891b1b6bcfda646c4a68f2328e51e2691a1f211295188b698991d4e64a5238695d9891b0e7236bcfc9f83f876a44e73f43e972b75adc82850a1aaf26c1ec999fbec21a8fa667eeb07b2652e57a1e47d0f6990d75cad061a675c644ec148f9fa82a3269a648f9fe4e8eb869455ac3)
(br 118
(k 7 12 0x5738a3c4892a1a648c7c69a1f2b38aac879133ee42af10f95b0c47c47cacfb8a91f11e3d8e34323e4f9272b75b1c2ac55c3c9f5793f0839fc3c27f1b3ad0f3dcad86a121627f23286a4c9dd62167dc54639ec20d325b8ab27f2907ba0e86c73dbae8ebf16a8589fa051516e57c6df6257155588f13647ad44ae2ab76989528c8f1c49fafc11ed324e5622c7f1cc939faddd6d7)
(br 78
(k 8 14 0xaf31c9b11e4d96e5f98ef317e5791563bec50b4c2da428789f99841a358ecb08f6584188347841a7d96c71e6bf998b72fdf6eb17e4cd96454508eb071e6bf32d561d6bf0653a8f782b2d6e7d1264cd3e3ec49cfe909d6cb5b883adc659d69f1d6ad5fa2c3ad2657899a3d1f6988ca0a711f44cd3e27e1e3f8934ad0d4b93375ab59613eab13ecb0f765a0c8393f8abcc4595a4cd3e455064fde6eb5fa6421e7b2f833bcc43e6a34d0f3ad339084bccd0f3ae562667b944eb9f9ed0631ceb0eb8397c455022570f31ca231c7f75a0d5a1ed0707f3d8c71fd5a814d850d1f75a64458fe1fc99a2c8375ab44ce2a0ff3f75bcd7e4551b12e454ff330fef712e4bd2b3f88b20d7eeb0999332ca5ecea1c3d96c3)
(br 73
(k 8 13 0x8598630e1a8347c7b95efb0f320d8e3ec3da0d86a1109859f64258e6991b3dc639a71f61a6cd710b10729638836185ac2cfb10647840ad4bed31a62892940b0d5a23ed311f6987f7ba1ec307b61a16c74d92b21287c2cfb6b91b13e31e1f0b1226391709e3db1e1e43c87922513f88321e7b478b51873521f172fbdd97311a64362634e3e2bdf6226c725287895ca506c3509ae53c849af0f26a45e621232f86bdc989063289156ca5969711e18ea11ee8f898b77d85462e8f10d3ecfe8790f47bdd966b91715a8992ab510622e8156b0e3eeb0c35087fab5f613e69cad1e2d5091d679c5cc313f0a32b57bed362668ba56f3266fb2127daddae2ac4fc5c46b1cfb2568bb5c229323ed1746a3d9715)
(k 9 16 0x34c8b20c3ed06af31c7d9093ed5e9b1a6399064584f92aab12a73073a9a6c38a2c8357b5c2bd07458eb1165195d75cfd327d8ab35c28e7e63bce66bf1fe8797e4cc86a65094f84fc24fb63b2c47c83c242b67b2ad7e6bccc5593f4dc5c5795663cade6758f309f45ccd09658cb197311371f61899a2c91a66af26f17156136812ad5f2b079a057e578ad61cfc8f8c39b861abe5621caf99b1df62551325663b2c197272bc4c64e87cac5fcfd3248c5f9af273ad175d15e5f9ae07d5593e7965ccc4c58e578bf2be7e2a72b17e63cfe2afb26226cbf9f8a19159ba269b32d8f09859fc6598e5b826516bf32c9b15e266cb4696e1367599729618bf4ca0e8e15e7b0f641916b709b40b0c3d8cb2fd1630cd32bd362fd0d418eb34d1e9956875a3c9b0c798b2e1e2b4479064cc995fbac41517408d34ca6d3e30c6196a1174db0d5a811174d99632d16d5186759157d894cccfb65a34558fb26286a0d7e45cfb2bc992ac41a1ec34d9152bb311f73518648c35965112344d369f3f87da2c31df68334c7da2650e4644c89c5c9a91f9c88398bed8e9b11555855944999edf62667d933471321574999a7dd6bf1368a84cafdd643d2e18f0912e9a88363bed170bf99a2ca269b2ceaf7))))))
(br 144
(br 106
(k 7 11 0xf346e7e284d775ca41a655abcc75093624683bcceb6b891c2517107418e33365a7444d3643d13509aeed136459061d699a7c91916d7659132532320e87b2c86a3e47e6291895c7e0ed32628690f6bbad6e0ea41b4d5ea7)
(br 118
(k 7 10 0x31d0f35c44d4347e1e6bc6c8f91f3ed4e6bce435d2314e6ba2a29c53a6e46d31366b97eeb978c529c51b5c4d8a326dae35cfb53c8c2acd729d8aeb8da6444cfb1134fbad7e44c8fb4c699471b236eb3ed4e1471b45487badaeb7)
(k 9 15 0x619363cd7e6b9c4fd10f3ccd738a727eb2c285865fc7c35c9ca1ec33892d65b1428cc38f97e3ed9617ea332d4e8d0c718669c1c69bcd361e67ea6c7e8fb5b9e6d718e27dfecb15645c7e9e6c34d891bf44cd0638a26f35f8f36b87f9866722d967f8a8999337d9334591f619c48f8f61871f17f3338bcc5fadc12375a0d7e990993ed0645cfb388fb0fe4fb5e66cb4e899c8c99cd42bdf6619d6712364ccf64346bc6dd661bf43fd861af1b75a6475adc3ad063fd0923f1b87a8c4ea368a89d46c91bad334f88dcc4eb4544ea373312e3fc8daecb53af43bde62657e3bc5f8fe4fc1ceb658cb41c7f8eb32cfb4ea647f9078d9074ece54e112f313630d1253c1c46c30d3a69c1d4e998f87f881559c44c4eb499074ce72cb0d3409074e907558598d91b41dfe34d1b2b3078f8eb21e4b87f839d6cb20e7fa36d3a3a658b050a3b0d3a6288db0ceb538699d648a9cd751852d1b619d6bf23675b5c41da635e3675a9d6e1fc9309d314d783ccc75b0ca7658c34cc83a662fc9b32d869d24de628cd30f35798a51ccc5b8d39b8c589ad469889205e6518f3057418833bde69d24d4262b0c8aa0e3156a3ac9195f83c6d8613a628ff0720f0599b2c30d460ead33ad6e35d96a79c8ab0c529e468d8c529cb71426299e56c31862fc6ba8cb7458c52fcd728e959aea78dbac778d79591226ca115ed749bcc0ff3f8ce8d8a93383a12314d78db2dfa30c559d62bde6bf16a9b0c3869fecb0f32aceb5f8f335c759fe25c7f91a0d969d083659363ad2a9311b3ad561d4836183bc6d07698830d34b8de9120ed765b1430c62a0ed320eeb4185fc6c62b4d2232ceb6ba9d3329)))
(br 132
(br 152
(k 8 14 0xf729c7e8fd7ba04418834986ba4dde538c72dcea10677996f335c4d4ef79a344d94e6b996757e86b93630e6e30cd331d0624d9681569233cc32eab1718616f6579cfc14f4724d865bbbd3329081285e65c4fd44863a6c799365f8996bcdc7993f54dfa831e6ef12e4f891944813f8aebf512cb858d70b7246cb28ce435e52fd2164f9ae9953af442e722fca74c885a9d6e1a681216c75684095663c2c26c9ca4d8ef70c756ca59605fcfcef948bf3bccb63c2de70510b3cc3dbed8e0409271f858a3c7df6c74d90b6b831cfe112c745e1f0b11787bdd9641435d0f65af4415559490f28add4ed5)
(k 9 18 0x20d8f3f82ab4658cb638833eca71e67db5e7e32e0ed50f747cab19663a4c4ccc756cfe0a23f0d21679cfd070993cd5e1fd6f231264fd075796e32c65bcc7d9373f63d45aa30cbf12e8aa0e8dbbc8db1c5397e41d1f5116a3561669956d7769c46b8d78da4620a9ba269b2fc2b4d544a46cb15a6591291bec3551291b5e6a2fc91b2cd5246fb15a4d5966aa265a15a65cd43ec7b569966acb5237b92325b072fc8da46d77686b95b4fd0756a26521c4ad089a36ef479f63bc44a35af398a88f26c1f63ce168d2d5ae2d596891966ba0e216f33d8d776a0a7123e3ed0b6b90765b5442e6a9496a8285aa4c6b9f6891f67b9f91f4a60e8aab6a24a49b1dabf0a38f886ca5963b477ca5ae4a494b5e7e9717a4353f94851b5ddb230bf32e662fcd776c1c5198e27cf35f8716b95b15b0a04499127b8c30e230cf6f3186ad4e91b31c63a74fd4689a8c39f98e77bcc44cef49a8c24d0677bf422586ad18e1fe0e11563ce5462bc3bd5e7f28c9f885bbe2ac779861a0cd73cdfa8d94894bccad094bce722055b3f828d73cc538ab14ec334e0e4544d4c785a245598663a75e651ce49a8ef2168335e52fd5e8d70c338c6c9f9ae38c1ddaa1))
(k 9 17 0x9ca8ccb1862acc3658859eebf35ccb1ee8da9c8d9d6c35b8c316e2dd9661cc55a2acc34ec6587793665a4d865116e917e88d9aea30eb53986b712229ec2cb15616ea7758a745d9624d86fd468f73147ea36a70eb5f9a63dd966f1ee3dd1b53adc34ceb419ae196699855a3aa4c6991b3acff237235f8ad14e8d0ff629d59624c65bdc699ee8d9d6a75ba4533290f73887bafd6e2529b7e99632c992853a3ecb71338a9719cb2c63996fd4490f147391ee87b2c4c8a3508a308998c3c7db5ce31b2460d78dd652998942fd53af44e869ab5262658a18b316587d9a631d86ad21631df6b709c9326d4cc1851ac798b2dee2b4cb4a475274c5122a70519c8999455a890ad26d262853a1f6ad448c32658a1b4a30d35ba454f3f8d81a586ad15b350e229cc59c8f7274c54c9bc2663631672568a9ce456d45969309fafcaba7ea785853cfd394adeeb775c1449a2e4c4a11f632cfba88eb3ed429d998ab34c8bbac16e28a258efb8f8eb23647cd775d44388c24ce524c887b2cb73a8d321ecb2dc7db1d133121e7591249a86164fcaf23e6b9f68686b9f73328e7e5087d946bd14685a52b798c6c42ccb112d398c3c5bbad4ed51a6758d33aec254475d84c70ff6198f39518488d338af4c748c63bac1c4a129d7a63a8c27ec548a66360c714663d862a21e6bb4d1b17e41c2e7e4acd7759c446d153ac859d64ae3646e3f3f5388dbbd3f3adae915b875d4487a85aaed))))
(br 132
(br 80
(br 94
(k 9 13 0x23636c344c3f977431f61fd5643d861fc87b0d773518623694ccc94b0d76ef08da52ef5d89b4a45dcd59ed31567b8d71aebf85a5250d7634c31cd344c2c7d98647da62fe46f70c73091247d2341cef94aeccefd18e878a71163f8879fe0f13558c70fd46d4e67b5df620f533bcc708b9998e8dce45393a76c3d8622a7f10f27e4a899de890b59cb3c77bb5a68f0cf29dae116cf35d3633cef266832370f6190746c879064f8cf3b5375322a67826e6287c6ddaef699233f5430cf3be670726294a0e41e470d09f4a8fd539291125d3b5df1b5da6467a46858564d2cf698d31df0b20e9d216839decf338a720e9d13644e1a63b3c67a0e4d53d8dbb61e1de7d20c42d1b779ec3f54347cef948836383ea9c26e5276bbe369723e7791f3be4acf0fe4a5de252ef76a4643cef33c7f9ac1d76a30ef619a63bd8e2270d136ef3f8814d463a261618e5f98c28cc792a34929fc28e4aef0c74bc2c2fd46494fe4958e5653977c553a13592c1c31d124e5254e9595062aef5d89092577a7497a470d22677b1c89a624cc4ecfc22d02c7929254de4305125147374d90d4dda64bc2ec7f9998f2577d640fe5187d63c4e721fd37176519163f8fac792cd59ef3)
(br 99
(k 8 12 0x3dc9d15a890878679cc4d462a313569e6cf08db0d1e20d4645444b0c0feab26e2626e16cf5682fe7e9325c8908b1addf1522677b3de72918647844d0b67ce54628d762b65da245db3c5f8bf2eddf1579879c2cf7146619e65da242ed4679b3e6a8d0ab798ad7b8a346c98a52f3498932752e1764e61689a8c09f254bd579a8d222e9aaac9b42cfb40ab44d626495217d893aeddef367c147b92624e7e4b88fa6f1b42c55bec8da16235f6f38a90b2669a91e4dde6fb1e6a789ba3c4d9f11)
(k 9 14 0x19e89888b3da679a051b216798a78dafc83aec3b60e24a83cccd344d9eab0f36192917e7b4994e2ac29e3655c3c8db5dda236ed20e20f293da340ff299191b1439193f1fe0f293da65762acc3088b3df68db5c1f66bad59ef32467986b9333f8d87e933292669193a34d571183aed162bc7e83db3e22d316af31da53c6c83aec222bb8391367aad3f210fd46d7e44d3623667ab47694ed75188dc54cf15a6bc1d563dc89136cf2268b43d8617f112342fe6b0b081256231503f9b489518c3458c32fcaf8989d17e934aca5e62fc8db5d0715b8da0ea72467e9e68d92e444ed4d60e955dc5c4bd073cd9e34cc31a628c9b1fcd313669b3e26ad0899fd7e275861fd5e24da61fc2fd4657a6c9bb4d9ef3948f7233153cc798fd91aec137135684ac8d7615e5da6c5dbf5e7294cc3442cbb4485da8c69cbc86bce2a2eccf176891763da0e20ebb67a74618f32fe16146bf67a066a44c6bb4d0b0fef3226455a6272a38588aa049d225e68d11b4983da3451a743f93f51a4c11340d2c9b51b3de6bf08999e721124cd4b34d9e815682b6a340a7420546cf79b0c1fe0e1fde653c3da4dfa1fc67a0f35255461af211bc9087b4aa4d32bb94833d5a4e467ab5470b09d99a5228d9ec314628d3abb21627ebf216af949295d892a429d17e5dca59ef3828d330c619295dc1c132d727d5e1ec83a8c8ba529310a9f15d98a42995dc6ddaef)))
(br 144
(k 8 15 0x9f20ebf09f3bd5e32d7ad71060bf9fa4c5b95e89798ab16ecb0b72ade665a4daf29043d461fd8669a25365f84da3655b4daf1f00d546d3f3750d5f234d97e48d9625e91b4c2bda6558d35ac6c2671746e6291b2daeed0d344e1e46cd33ed5e23649d1d863bc7daf5060a29507f25d2365af5ae32cd34fa9c35ccb878a735cef8d879c343ed1f29cef35e7f1b4488dbbc8d91b5ea9c1c4ef4e9aa9488dbb662cb4b8bf17ea7b2c3551b1aa836b8fd5390f65af446d4e3b5969f2ca46dda1fb4f50e522870d46d12262a1c6c94c34aeacad528a564617e4dd1c4b5aa274d599c8c539965a91628ea1c8cb74a9df2913355899a869594c460ebb17a5a9567d9332f4ef5d8ab13e6b8ef79a8c276464f8f377aed7e3bcbd27d4e2fc44af443c9f899f64bd3f51de6af25247c716aaed36cf)
(br 119
(k 8 14 0x5a91b5dbb4236b51972d7686996e112f342d5e1e66199669ab4fe32c85a0ca58bfadbcd472d948cb3b45b9863cd7e4dc541fd5a1ae56ca4ed42d5e415467b0b565a5c568ed5ab3ec2810f31e6bb868b51aea3216af40840ca52e3cc8fa52519e70b9f820547131030b040ab5a72f08f99a16cb0b74a955409174bc5695f2715e7f4ccb54794b25b174be1af38ad0410579a8d7e3cccb236d329c76902a35e8659ae8933c9312f6990b45d96196519a6d78dbb56a3cc1cd4687c2c948659cc931aea376c6d6e22e85a662baf44996e950e694846a8cb576c6c1e70fa08f394c357731)
(k 9 16 0x10619e5db55361f6831aa8daed4e3cdaf3f13e5d8bb538bb659236bd4c1f65da9c9b9f8fba485da9c824a8f332cd53f5122c91b20e9199f531773f6b98441a1e454cf7988933d3f19f492663f8cf5ad849f87d9969d42e47416ba04308cf408cf24e91aedaa13f158d90b176768a353c6c5d99e2edae46c8dc2d4e731e66b9368114e29c6f5db567e29c51a0c699969f1f6216731fd9642c3689b0a2cb5abb5a6d70cb19653c6ce633c6796528c8c448a26f6aaeea7310a1d56523cc57947071da7ba16cb96853a3e6b8d51ae28d0f65a06b689196970cb79c543f58626de6465291e7156592909b27e86d55dc8e8235c4994628de6bf23646d36c31054091b3cd2676aac6b97e4d93e26d7a4aaec85a9c3de86176ed8c8933dc6bbb44faee4e176bf27c6ac3e16cb988d744c26d5e4a5155fbcc4544db3d5ac312e3dd365044fc564ecb1436594e8399e27c93bce2a3cc45597271db4398aac659235391622aab4aaee231725a4b59e8a85bd545f9133cd5e678ad32cf33f8cb19e830cf4dbcd472d1ae79996b5948b51277b99e8f8bb91b5491851a6cb7798f30f667ab48a99e9b8982fe47273dd9729b0891a9c7d9e6cf28e50d27b2aec799ee0a1d96465128f195db54658a19fabb918fd2dde72998828caf044936af49c5de62bc9789ca42873187aec131a1c3d9620df689bdc89c7c2727b8af25c7f22ca3abade262fc9f2bc28c7fabadde71515e518a38f82bc5fa8c7d9fde6b78a856cfb22536f316aa589b87d0c21e514d94e4a57efd5dc8e830d))))
(br 136
(br 76
(br 134
(k 9 16 0x19ea31469d18a8b18a1365fc8d16bb107143235d8fb26d9eaf12b22d0619e9b2dde633c45b15f62467db149550d773f0913cd463cc53b0c0d75abcd8a6784dadc91afe168b19e2fe16a39f8a727e4fe5213e9b2fca71d6470b21627e757db3d5e23e53a7c26ca72fe46af25617d4f0a22fafe468b5dbf431457946cf8991307b5f8b55b95e9328e1645c27d2e1aeb545b142727f2fcf25ac2d9635c8312a4fc6b97e8b41c2c4192a1edaf2317e7f89748c7914591a753ecb5dc9c858fb2329b35d762eca330d4e186c5232bb17f0b3d87eaec2d95b7e9225ab142ed4e4dca74f88b28d7f0b98832cbf45b145f9192d53f0b14e6b8a15787b22d7e13abf0f2cb29d3ebb91865c2c65aeca70ea489ae23d1632cd730cee35d1332d3ec54bc6c4d97e50d764bdf64bc3fab4b50912d59632d1e30cbb5f93f1b16e2fcb72ee8625e8da7e918c8ad2ec5f9d5fafb0bb09120e7eb72f8fe50c8308ca45264197d7e1cd3f0b988a742c29e6230e5efb062aae4e948a1316731311e2dcad2d461d6e5ecb4b8569774317e8309cab65efb24e9cc4d9ef71412fe1627c44ccb93ab5ee35c39a7c9fa454e24e790e649cf29f5d8a5927a3cc47ba434104fbdd6e5dce448ca4c9d7e27f4113ef75b855a7d776526853b0c8f9ee11e49ab49fb5d9eb512724e8fcfd9e49c419e73f8584f907277bafc7b90b49e7e14e7f12a539cd3ebb3089f865c9deeb71274fd9e46541859eebf27e4fd453c93f23ef712a53936794faecea47c5390b117195fcfd2b1965257f274e89f92249d3f6b9274fd76b520e8f8bf29e7ec30bb35ca79fc5e52eb)
(br 139
(k 9 14 0x2bc79a8c569e6c315e7ba6ccb0f335d6aeb13632c9bbdaec32ccf35d6a33d5e3accf5d9cc22aaf6199619661ad5d68f176538a72ec5f988ed16d4daec4da9e462bc6197f7b8a8b530ca775c6c47a1e46cbe23caf15e5123624d5e5f8aa0e47c8f7593d4552921e6b9435dbb47567aac579da679ee33c735d89f88fa293648d76f78c91315e8f2fc2755a5d97e47b2c949497699ed79385d95afb17667a6cbf19e8f1764cd9ed77e8488c3798f36bad43dccb2fc9741e8a8aab43f883afd3abb10723c5f33c6290aad8a8b0cb2adae2accb87a3615ac332dee2bc4551eab0cf57956d72fc4e9da7bb2e4e2b42ad9ed77e91b3dc43cfe7baac459eead10f769ee43d9e2b4f38aabd361866599ead10f0fe45bcca2ab58622cf725d96b523646cadc3d2e83887b0d136790f1163fbce2aab62a0420e8fa369b29d761aeeb28c57a6ccb408eb32d1e2fc4cd5a1030f25d8acb11546c92a93275f927314629f5961d7193154ebb4e8a129c5f94f3314699b2c1ef271da7ba6cc5988bf102c50cb4dd1a5926e2b1b3ac938cf7b9d71317e5d87f8a9072931562bcd569f)
(br 144
(k 9 12 0x1fccf19eab1263eccb3acfeb729c2ad9e5b875c7d231567fcad7667079a8d7e19ef3136d75a8f33ad6e284d7286733fd773f073539435d82fe86bb918ed29dd71b1e635e364d9f635cfb50d763b4a191b7d8a1a848d945aebb9182ae86bb838bb20ef3176799572b12b55bee2a1872b3ecbb26c27a56ab67abc3cd5e659235f8af33c5b976cb2365dafcd62ecbf1da4fd7667a6c6797efd7d8eb0bf75bb446e7e34e0ebb16acf6b8ab2fc930d36bbb435cbf2ae4e69b3c7d91b3fe5649e9e33cff83aed421866999e488d346daeb520e4badc6b90753cbe3f9075faec8a85f838fb67aad8a8b1a64ccd35d8d30cf4dabc4d8eb53adcc514241d1f46d3653aece616aed0d35096a5fb3c659a6c5408bb0bb34ceb5ba9c49d965d8919daa3a86b72868d75afc1a6a76592b50ca0d1576c54e8c523e5da6662c1c83a3e26cc52a669a86564ad1f79c5434e26cf13a5dbad569f)
(k 8 14 0x1febb156cf1865b9565392357833c7c91ca4ff5dbf415f0733d567fc3c23d5e5266e30c6196e8b0fe26d0b9f99ebb186859e6af9487911f5d99c8b0754dabd571511e2eca5a7eb70ce6b99e1373f5dad652eb16e579da53849eca6d5d8c32acb73b4a702fc7d56bb988c327eb71ae5bbb4658e6a7758c32aca716ab71598faec5096a28abe2b1b115698a7758cb0838ab4ceb4090718a6993349d971517656bad3a3cd3319e65c9caf246679395262ad39b87698b3133c98bf44f541525599987f47cbb33e8669aa70f2729e9394dc62a34b24f53950862d3c939a7539885926cf3a4c55563150732ca98a741e66bb7f8cb35ca1043a4b1418ad726ca7698c579cfc32d8a26ccb5d8bb2be7315639b4d4f3109caddda53bacac869d667a0a153d7e723cc9b09b53a34b5a4c56369f))))
(br 99
(k 9 13 0xc529e929f6bb1769f24c545435db0c9c85dc64c224c2b586f711abb948ab11abb3cd8b311264e98a1069327d769723e106c395890aac2f8c541a0479853d56f32f91f29e1e667afcad068d7d861a1c7d986ab9b879c954f4dc5d88f49956618a8a9e8379cae5246c61cdc5d956799872b0c320e562ac3ddfac39cbecd31511a2fcb54f98630c9290689a7cc21069f2fc8a916ab3f8bf17eab30d3a47c8f88f89ad52620c3ec7dccd7e1065330e3eab24c42a7c9291f8b9861fc677da3576eb25644e4e4ac7dcd5aa26e8f9f7334aeb24ad37226b510644c8b20d022266710a5350d56fb1f60e62612ba1a7495d44e2454a8a2b2b44d36c39c8eb30c95bcc28d769310a4ad1661aac858ad89913798f3484eb95a06523ed130fb5688b55895a72eb2570f619745788b55b56320b5759871f1e73717679887c65872b1565a8f761c4c999ee4ce2a9089d454c59cbecd2cf)
(br 79
(k 8 13 0x3acbb23e9091b23e56d317e5d98af311e5593530a2a24c75a9c47b3c869febb08b5d94eab2e8bf2ac9ab3daa23cd5768eb22af32567b8bb878b51b6361772b1771775a6c6792b559e70b23e8d8bb0ed23d0e6791579ad656d3ac9e4679761072433744e664ad3534aac44cf33fabcbb45881434678cf798931e6c533da7370933acd367c4d6a34c3db14bb53ce4758eb2bcbb308ab17675c5dda2ac3b5a7371568344c19ed34786d3da9d8b19)
(k 9 14 0xcf23629ccf2ae1e75b0c798cf6190733d56af2367f88d9fe51498ff468932367693f3fd865451a7b9499e19c8521e679ed56bb17e2357623629dd6bf2bc8d8cf57aac79b0c13383cd4fd3486746aee522ec5a9fc958bb83b4c2bcab8a94e41c7fcac7d90755d3d7620eab62853a74839f695aacd50c3629a73767ce448e9e2ec5da0c5d9d6a78385d99eaf1fa950856190733d56830f642a9e5624633c7b19e56c3186d33ce6e15e5f9872314e629a7073ae272945c8435cbb0c32ae2af3628f330c930571fcb23de6aab3c879a34629a46187f5593744c5797d1a590f3499562ec6b8beaf469b42ed4e3ce6e89c844ad86898c32ecaf79cd65244cfd15648d76f73ae320f346abc79afc799153dccf57aac29e1e79b0c5183b4ee6b9b46bbaccf498eb33c93a32ed55855c643f91f35d0733ca51abb4a846dae79afc6791ac3156618c32bd367908b8d9eec5186558fd578559153dd8630d9f51568eb6b861a745fa4c57915a8b15e72940c5c5d8fb3cceb2ed9e22cbb2331b3dc8cbad862fcab19e25c25e72d362862ce5eec31394a5264a449dd67955aec2b4bb5f919618f32ec5dce59e4a4c517653c1c5fbac3ae8e4865649d2b9cb3d568b2e8b51e6bf08b3ad6a5f95acf127678a775aac14e9722dfa1e6cf14efd69845b163629c4e6324fda6cf7587b3acad7bb0cd220e8b116ad0ab45abdaa314cf19e791868595167bac41bdc6197e4e85abccd367c84485162b47ebce2e3cd6a10679c8587290cf0fb67a2d561e6cf5a84596a7db3d5e1fa75bdc2b4c64395679b14579a67b9d6cf61ce5030d))))
(br 106
(k 7 11 0x42d46893ac75b3c2a2792747da2d9eab21622699a2d1b28cf628e4667afc7798e34d4e4841a67b77c3dda12a26d8e20c7b90c4c8790f4fb4d9eaf1164b94631cd34483edaf331f66f23687a9d3a28c87b4d9ebd)
(k 9 15 0xef31c2eddf1b08dafcc3236bb778bb4545da24cf63a8c29d7e579861d67da56c72471748446e2aef5dbf42ec5dccccf0c767c3d461f6bf2bcab1f63da6244a46bb18ec318e8f1764ea52176ef3d8c32ecc744a8e37351d60daaf15f371762ee42ff15e5dc351227cbb13e5dc344d97e22c9b618ff5dbbe2a3f47ea7c4fc842edfa878ad22dd70d62867aec4ac5c2ee2a2ee367ebbc939ee5d946758c33aca0aedfb0d94a6418ecf5190d31df618e833bc9f99f255d8bb2665d99ea39081170b06d41becc356c34496169f0ab266cf30d5ac77b9210bf30c7da72cf1867d9169356c349f31dd60995d9870d31c0be995d893132bb15a26576c386899932bb4f8a324cc363cfc2fc7bb0e1a4f86115661a74c524d8eeb8dc14618af4c8bb0af2acbb4cc848797e618a72fccf2c2995da547f9215591e9f17e48d1342d5e454cf5dbbe4a2bc4ca46bb21e57891bec4ccad76951561ae89c855e29c53a65769f1324f828e7e8d2649f5dbbe36ed24e3eccf638c3878cf2acfb7b84dc5489b3da61a661a249d186a73b47dc8c3ec3698f25b89613bd5376ab3158d8d71ee35e369b2667b86729e3646e1ec304b9372f12f1b4487f9372f13f1b7688f67b4c949610da677f89b35cef091cfdf61b489a9a9e36bb4c8ed133151a64553a67a44283154e84ec4d0b48d3567ce444d0b5386194f1514ecf4e89b27f2546ddb0f0fb3be2a67a463fd239c89aa46fb47c4fd0fad8978fa9c86a72ef8daed462ac95b4cc308b0da9969a24236d77d98651a9ca087799e521128ad0499ca4de455297f8ff5048914f2991aedfabd)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 122] [104, 116] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
