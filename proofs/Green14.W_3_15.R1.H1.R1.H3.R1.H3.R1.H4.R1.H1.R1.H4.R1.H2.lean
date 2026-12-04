import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2`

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

def rootR117 : Nat := 0x2000000000000000000000000200200000000000000000000000000
def rootB117 : Nat := 0x1ffd40000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 106, 102, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 118
(br 98
(br 99
(br 128
(br 88
(k 6 11 0x46cf32bc9188715242a65e6bf12d5997e91a36132bf799f73f1e63797f270f35f92d7d84664e9365bfca3a461ec93858498934cb2c90c6dff1f)
(br 76
(k 7 12 0x9b29c539369311d48d9e7f9dccb1fa858cb409531f0f6859f2549668713623a85bf49ca154e1fe85598f347c5546c19f3779a37195490b12b47bcc47c6c8dc7d6a9509b29d265e8b39687b0793bc2e3e166ff65c8432d1e2466942e7e166697fc140f71f4ddfa4b64a23eb57f84294e215535725b2523e5ebf6461848510a5eaa5e6bf)
(k 7 11 0xaf0f332d2260ad423cff6080d30547cade6a912220a915685fab4f354af446d661fcaf9b8c12a4792563eab15e7e8f33e50246c1eb2b53bcc4085ece60a2048f9ee42ad4884ad1f4890a20b2b47d26a714e4daac1a53647ab5823eca58c146e43371e64297a13f82c6c82a3af349cac1ee424ac7d52cf)))
(br 96
(br 143
(k 6 9 0x994dbfc2fd0b4bd1e265367b0908f2ad4d92153b3c29c8e9dd324248dacd1a3f50d15b210ff92bdd36ab10b3399629441aa65e29ca52a64232c9788d8bcad6293)
(k 7 12 0x20b2f1225295aff11e5997e24449e56a533d4e15a79aacee26c26deeab12b46d665f94eb14284dcdc4fde64159f2b498f749d233cd1713656bfd970d0cb378a4a6dfe0a5a4a6c9da36a767bec8292f4dd524fd4e4848dc24479e70d0874797f0b529375590926e938a595c359ef5))
(br 120
(k 7 12 0x5889cc2c22672b18f858cbc6793b58a0c58cae32fd17e12535a447d91a792255e1ff194348b9fa1fa84a0e5f1f5883f441cbd2e4dc7cfb5e829c9b3c8a758c7d56ad162294b19b9174dd0b2c54e25e9da5457a6e7fa957e15258cad17067a3d52568cf5397e29c21e56bf58cde1af323e47d2f3fd7a15b1f24695a4e8fc34978917fc6562cb)
(br 124
(k 6 9 0x26f1d4941eb2f2c5219b9f71b1372049bac63afd084a2f39529020f78ea43194c90d0fd8ec6562cb)
(br 88
(br 140
(k 7 12 0x11f10ab323a95afc3ec9dc7e7295c6c5384bd064bc2453a463e3ed0aad0358bf3729c3da563a2fd1f29cce14e4bc7d5a47d17276ff10a25e3e5788fcad272f41bf45392d2bc855fbcc29e2e45e3e2d456aba1e67309978af1e648a1c46d2f49ea2244f39da4dfecb)
(k 6 9 0x2168da5e798fab48b89c9e63efd08fc5cff7d8919fe7986b2c5e8a726ebf7992b2b596106bf46c224ce0f7474ed06fd1554c88329d221cc7b2f52e2cc8329d1aad0f649b2e3f09))
(br 132
(br 72
(k 6 9 0x1377acbd1f23ecf0b39792f8fa648690d5797a33dea4e4f78fab4132871c4f59587f14ecf25a33dea8f9bbcc8fa5e282a5264c247c56cbd2e1ec8745d1f021e335d5297b2f17a4351f52bde72cb)
(k 7 10 0x33cff2fc49cbccb17e59897ace7625eb365984658ad97c847b92a2d65e2fcf71661e4bd5755b2f9893b0f6fd276a3c6c5995b2f90c7c90a3223e998d890cec90c7c2fd2f9ba565063ebd090cde3223e568fb3d5a09925e9ba3cc35107ba3ea23de830d17e1267197bd5e6a9))
(k 7 9 0x4152533d228f08dbec97bfea23ec49c14f748a642fe167f87ba4417d3653a059ead12f4799e2ba9caa28f9b89933d4e11f510ffa8a657ef32163fe369791b7d87b4bd0b8f8ff2171f0fb5792f4b936bd05ebed2e2454e2bc86af51f4db3d5b21)))))))
(br 95
(br 121
(br 134
(k 7 12 0x874048cac412a85588878859b9dc428637bcad430903de6695a6f5d26f518c967266f743d2b0a12c50b37848873fd1f12b539252150e1e484a84ef3780aa45393729c95a1d52284eec11521dc5ea772b9b8a70a15e9de3ef1)
(k 7 11 0x2c5fb1911d5a9fb010b1053b0ce6a19bc244254a58bc48f8813c6320af2b9ec8f26e8f98c59dfe5163e133095166e778080d31f4759f019f823e6e78c248ea3e13643d5d3f67c0656a9054cde0209b2869254c05e2bd))
(br 126
(k 7 11 0x1624dd32a1142f108fb0d42589fe405e20f197a1c9791ec395a5442c8fbfd323fd62b31377fa4695821c8f5099f370b197bc626f91212c4a115b1318697cae12285f20ad4ae5f13788a11095090b48d33373c602bd)
(br 96
(br 103
(k 7 10 0x569a6921ed290a54195a809a69a474216130f10a469270d27750c042128f3bab6af0d2424263e4a6262b51d8683ac749da6e95a7e692a63d889a3f3f34d342b92747cf60f7372473f10547cacd21dd4b8ed5e02a914e11f0154843d1647aa4ee23ab57a88b21a8d23c3fe1e8992b86a1d42f9)
(k 7 9 0x4bd1f29c8090142a3ea92524ac8f21d5210ea106321e5ef57ca943e5018788488f80aa480a2692be6462cc82a12a914244d097abe65e202f9166405528f2427ca0616292fb153250ee5488559c05fe99))
(br 146
(k 6 10 0xff2b5424cc8433d1e7f847d04a17c89bb0c9b91ecf132ff11f06947a859e61d160228eff0a147cea6783da2d7aad26642a9089be65e20cad7f882aa50d618a30f986a842146980aa59ef1)
(k 7 10 0x33d42f911e475190ae8ec7dfea9113a3bc410ea13d5f243c5ea3eff90929162a8c644150f7ac85522f4f517a549671f47450a927a831bfe330f2a29491f12aa147cae12990cf549454dcff1029b91f7faa642132b319e4caa495899284739b9febd848fb2a44ad1384af5e2ad)))))
(br 103
(br 124
(k 7 11 0x1eb392331b093a42f560a370f20297854a6c1e636a74c8c97e8809ea9b236a760860c744656a830fd8cb248dc051f371365385acbc4d94f1b4c8f1236b52a51e11ea9040c367a90a9d832b202978a723697aa443a36b54c83baa49b236a760bec579219293f14f2b28a9ba7f7310aaf1464daf6362ac4d88fb9a841568193a5ef560881102af09b64af5fb13)
(br 84
(br 137
(k 5 7 0x3dc041ed5647c944dd4731a5623b019fc6c45d2b94850a3e132f)
(br 125
(k 6 10 0x14e814344dd174994ec10e6474c329886cdcf73dc948c856c8519409e32f22e5789b9ec9ba4ca9861a3b219babcee20285438af28e4067e476436547d4e23f2112f4dd1f90ab52f1b)
(br 143
(k 6 8 0x46e3246e42ff1e660851bcde290c3414ea39c92b1473b94f218d83a95c8f97c2446c4d9ee420eef34a8634fd4701)
(k 7 12 0x12743c252c14861e93c345391e0f29794e47c242851ef7568f17991b136484f78eb046088f7b88da6e42ad03b936f1ac88ea6deef38691952c23a778dc86033711b21282a1a8ebcd2646c8690545bcd86264ad15a79c3418305aba3679c053608124e1aad21ac11424050549c6c057474f34b8095986a0af35384ee6ea4cbcf74147b95b0d1193486982c051f2b))))
(br 94
(k 7 10 0x569e6f514256cac909461fa8328d2250c7c569374c8ad7e89b51c50a1c978dc4c429055694628d32146439374b9e70950c0479842a6c3f60289a5d5a47c7e90afb0ad89a5c205fa4050a9b0f644d0a915792f46cff2371351b247da0205d8bbec1dd5e4dc7dfa21aa12bc9ba6de659d1711764a6d46f1)
(br 134
(k 7 10 0x404f35a91f0adaccdc26e7742bce12a102b28553cac42c06362731f518429653ca3ea779bc45295623c9b4847bd248288f7bce55a54c829a54e14a90cdca9829672798e89cc14d2a7458848d23c87349ab4909ee4863eab093206a64863a34a9ceec1)
(k 7 12 0x3052b3ec20b3949d82a71132367f9e31f518772acaf12f5794ef17e82448580a9c7999224e8f1271b80ad4405e6f195a5456a12042bed137eabc8fa26ab226a316a9087da4c9ca6dfaad648a712f7d8fb4a9564e54efd12f7ea8de23c44bdfa26c90a0aa77d8b5a5e9b89a058317)))))
(br 123
(br 71
(k 7 12 0x8f89142cff26e8fcbd32559411322ad0349285e6a9023b374ad42f38687f9355265e995983d5332f29286bcd530924a7fa1647d5643d0523e89a57095489c87756aae1ac112b47d1312b979e719549191eb0b25e65a3eff11f7eaad66c9087aacc93b88784dd92fd8c90f32626ab42864a1c608c97eaad4226e64bfd96f9)
(br 83
(k 6 9 0x2ae7e99681048ac5970d19632ce63f4cb4089db04cb86a1c8c88fb048fac61af303ba8c8fbce1a2b4f3549f2c31f22c55a14256c6458c7dfa23f0d798474f33bc34f92cd82ab)
(br 75
(k 6 10 0x15622f0d51c7c2652b509377a9f61670906359bfe3f2f0b32866e1f259cddfe899197d88b96719162559174bc775e8ab59c245e88baacff59b263efd11917b0997a2ecb)
(k 7 12 0x85a1eb3226811090f34d996214cb59c665e25eb3304f387cdc3ee72609964accb79c343b90f59a26ab0f34d842c65664345889bb25671965bfc2947f922508991faa17caf43ce6e52d497f884bce1ab14d8424c95ec7c849824291f9cc354613797a1c8fbfd66077609f29b2cd567f))))
(br 127
(br 101
(k 7 10 0xc112f5abe4b32123f5f2276f91f3175884d9231907745d4648522b3125a38ee4666e1fa4250b3d4de2ef964abc4057a4942d59319237017c8f946477079c26cf231e73749e1a07ea0632b1119a58853ee8e26ca364be62e162849e28321a848b18ca444de423c64a4de32c9091266428c9218dc056687)
(br 125
(k 6 10 0x3c464a3f213e443c642a6323e5194ba640bd265529790ab4548853c4a951824c7b90aa48bbc55f2503bd1c54a641e325465923e6028543856bc456c84f9096d4e43014bc6cc1)
(br 143
(k 7 10 0x19c4050949d528f033d9d362130d47890c6cfd4b93c2f4ce4351e2f50d15b214b98c519e628c8c9e2f34d890a128cac52f1717a5485ebf69615278bccfd4a917202849e2bd18284c3546186fd15a32464bc5faaf909dc112a323cae17a4ca8cee4b458c2456c847889915657cc6ad90c6c4c8a34859258bf52eb3)
(k 7 12 0x7ea5c90a5e1f2937eabc3e5fa79a02304f386a6c97a023f5017c93d86a3c3b8af26423d5278c94fd1fa2464a854385790f27ac942a1c6493b4c9deb60859792e9915ead2163f67a3265e8f9b89bb061a21c147673ba6e10bb093b8cd9d3743c9490c6e02b3))))
(br 87
(br 139
(br 101
(k 6 7 0x3f42730d48c2440be49087ea1d22495f23f51f1f3133ed02c904ace61a1f7392267db247da1af926e53c6502b1)
(br 121
(k 4 5 0x5090d58c64106817eb244bcb17e8a3a0e16f1)
(k 7 13 0x192585f278bec509123ed1940881232b12845891f44d92894b858c7cfb9c91f44c64a72fb788c92c4b31e258c7d13139788f11268164bed0afd0122572ad92fd4263e8982bb247c9931b7d89cac423f3984a461a0fd488bd4850b2ce721224491ab36490b3f68f1f10e488b19c96d5252564bec92a5f1378a8c102938c90d8491b0fd9ba3e1ac837da26816491f44c5291a63102868a38f92f7da4de2ad)))
(br 143
(k 7 11 0x2ac147509dd5651de2a332c8ca021e6b19ca4227685ce458bcde228ccb3cd2a20242de6f110948942c33bc342b94e3b89d85785c6c64cbd1e14d2b9ec1f72197a4c3bb0d5a29c619dde6a915a7e8fd09397ab66ea392f3ccc62427eb2486c243cd624a947011e6f1b38579f843523090a3859e6c91e64a50d32547011fa2b4fd28e1642de6f13baf408f2b9d59228d7ab3)
(k 6 10 0x119a6a8cf30b384a42ad1629b9f611e8759ce443909237015e879a3650c2491c0479ac61a2033926e89c6df2850b3438ee4dd1320325479e6324c324d5aa9)))
(br 83
(br 143
(br 84
(k 6 10 0x28d1707980a4246e330b23280bcc1366f60a36434959cde6b113f07946d32519de164250b1e2a38b8f110d3c4eea31178cac5e69312a589215693f4a49fa530d518a32c5e6c3)
(br 89
(k 5 5 0x304b13c43f562525194cc2c4c88cbf562272aaa6582ab)
(k 7 10 0xf2ad1e2f30f14889161a8c5191b3ca2e798799e556c11e22c490963198d8936588587955ce529608a2a72f123213c3fcae72b17985a93148485ce4f2c124242cfb3f6723ccfd8cac43c982465214e4b17e9e6f18ba0416319798b52143ce57019c9012c458c5dfa232b1186a332c999091b2723bc343f5394992928f1b61cac284b155c5e123f4b10a38ba4c4e4b17eaac2c5fa4e61a2731785bcde295)))
(br 135
(br 96
(k 7 10 0x40c84a4a530d0933d50251c81abbe49582061aab3b90d22c86a0526236992ac55a2c55acc3c8799090d4ae0a817ace47c87ca1e1a0f30d102f949846df2ab89901236f923679c356285256236873cdea2156228cf32b67da571b23d26a9)
(k 7 12 0x10148461aa440ac494848d6cb130e1aa31424052124c51b0d53250a18485693309122498a124cf54cc84e61092c4f25a84ca052293021d33217cbd67214309404f92127c93b8cac50a1217a88558a1c4ad0ec3121ad9f695a2e9354c6c45e3256ca12a44dd3b8cac61af3))
(k 6 9 0x3cc799fa8544cfb0f9408f91630986b2c1e6b10872c50ac1162f1a48ab3cd427f10da483e519429e3578982c61aa346df73f)))
(k 0 0 0x0))))))))
(br 101
(br 100
(br 127
(br 124
(k 7 12 0x12b372424e6631708998c6d151172f53e2f53645c309e248accb72f5123f43f51b43a15155089f08778acc8a9e2b74ac94276b1486370115e245154a86b162f74544f4f750962fd428872c4a3162953dd6b19)
(br 139
(k 7 9 0xb52cc52d6b4ee32b10874894223e92a364215c2b4af1f1f69ba3f1940abc27b53359537badc2b92d0de2ddce8e54d4b8c93d52c8a8c12c4ad9cd1df615b39254518b6b12320be418c6ad9c858a14959ed2e3e9f)
(k 7 11 0x2532f26f15021d0af79bc64214c11fdef1f0569a48fa7e2a23693c04a38599396f25a9af450855568af24e9f8f84fc7d27808ad13bb3a8e93c044c53b198291f13ead05b93ebd4489f56cc44f88fa7d3b198a84e9374bd2756adc5baf44dc4551b474396eb30f1978f18f8ad47e4e9f9284dd2f59a1ca38ad2c51f93a7c3f9273c64a274918cadd2b21)))
(br 123
(k 6 10 0x11744c7f17a455664c4b125cb716eb38c8ad46498a7a8c89d5bc5df72f16228d7a59856af4b34bc7c5b8b77c82a71997add668f)
(br 91
(k 7 12 0x1e3217d89d484bd80a0a9f0b52c531828958484f92afb9088ca42fb599091e295c4c78a3627642fb5e9130f54896a455422328aa3d2b4d12b2ce3611f09454f189a1c3c626bd7ccbc4995a09093d2682827a4df32f2bc9ea4a9f3292f398af131829317da7d3b17)
(k 7 11 0x3ec5895a3f633050895996223f0923efd56d147c9fa26256a7a9351df71b059304b122a4ce4ead988b18c856c65fa0c144cc51923e8c8318ef2798ab5f69d080d1c9aa424ba653e3f490ab4215f2a104f8af3d40840ab6131f0854f94256bec245fa4f9f3252522a6b3284a98aefb16b3747d0241452df69f4ec662eaf))))
(br 88
(br 99
(br 140
(k 7 12 0xa5a62f326610b39a99094d5330a53c9223ed0b39b7c5c9d9534edf622f0d9babc3ce6e21c9f93afca9a6ead88526aad989375984ec1446efef9aacbc7d83dd161226b49ce6a68da464c5412b73993931166a517f55262aadfe5e1ec8315a570912b5162544c9226f13a5741d6c86823bcc9126283bfa4e76ff1fe3fc8ba7cbe1fe83059579ec245fe29489255fa84a4e771f)
(br 128
(k 6 11 0x153049d4e731b0fb4284b3ede29189cbedff1f08910545ab5fe4e4428fa792725a55952539429943290a8913a4e50a4d43ea63053cab53e0da20d3a3c90d42a7d7f27)
(br 134
(k 7 11 0xff1ff1f22e8da6e27e4e2763ce674913ef908513ec18b89dbfd178fce6c2650f10938bce49cc26be45c9f8fcac919fe23eff4f89dbfc4a94e43cdde6bf24213f2747de20ff49d164fb044153a3cc8493bc69222e9f23e9388b1ee76ff9c852a2c9524612ad)
(k 7 10 0x2593f093ec20c7b7f89cbf478917aac253e1394fc7c88d55f6ad222112938b8bf13ead7f84ed12930f29f7e81b49f8a8a75aa245fa54256aaad848bf12a4891110b174553e8911f20a3cc5d3e7fab5f731))))
(br 127
(br 134
(k 7 10 0x49d3ec12468bbe5190874888badd5a26b174fc24909174ee3248d3b7cd8426e7b9847ba6e799089f60921456322424851945ced2310e8b87f45cde12f323e578ad2cc429223fa556e4653749c7991948c5d0e11fa5893a9c5ca9c9d3f39)
(br 140
(k 7 11 0x21cf39b8912964e8b26e3dcb74c90ef912a4885a94a81256727991f5781ad0e95276a9a2d6f171059795b9da6e157359ee9143acc5b9354384ccc4911e6a59392347c509f68fd2c4f4215f73949d4e2e9f)
(k 7 12 0x17ebd12b172cc243274c890c9d7a4242b6734b8ba7c8b8a4c55e22fc831399ea445f90547d1749e929ea7c106a9c5d3e4c53d5bab6424551b0aaa266210a4ace67b177cbec20ab34390520ab35b8b393e8791827e8f211479c90af98d8b327e3e4849c8f30ad9cc16429aa7e4f01)))
(br 123
(k 7 9 0x1110b78992f3cd178fc84979e68b84ac75f645d2b16ead89d2423ea715a3cd2a7f2fd021667f1e6bf4ecc42847c967372de5e5fc644e62e0df173ce3e474ad15b1f15ab707918e3ef33f88b2b52b12a3191912b0995bcd7f0d)
(br 95
(k 7 11 0x9d4fa56849f210f2b12af978c4c4f919242ad475e2fb1e63c52a19d7a43429de619e8ef12753f1f1194a97a1e695a54bd848319153c657137c9232dc278c609539a9c7f95bce1b372023c52a4057a088cee028710145ade1a4148c8ad1948380a7422b497da322f53580bc448e928cc353f27)
(br 91
(k 7 9 0x10510a4ec0478c84889114e6bea6a0b0d09ca461a4650d5793d51c5683cc16625bd338ca744e52245516195092569cc650b0d4fc5c9582629f4ec648dcae0a0b58d93b171128c89d3c55b217d91b3c45150a8a84fa848ea55e31323678c65f32f)
(br 87
(k 6 10 0x1e70d101a3a7c3e52a5091109f23b3d40c263e2549f7d89ba044aa76324648abe44893d4f93379c2414e87408828f2489f4854f91510eb5232910c6854ace61b17)
(br 83
(k 7 11 0xfb03c90b2b9c83292b3948c3442a4e4e5f6426322a7314f636116c124e09e93a96728a9e4254659ca44196724adf2065afcf6128ca161a9f095a55261197e9451be12811230d8b83c94b39272909fb17042ce47f86a55e645cf346c454488ff3979c34a3a429a89379bc53f1f)
(k 7 12 0x1050aefb24e2b50a3f4428f221543098fd1498a7b1b2622aaa4c447da0b315688297c49df62cd4a4aa0b518ca749aa4e9c84267a9a8799cd55192b911464f92570922a60919429221c47d0ae653cce52620b390e256871254adaa91522a79215420e243d9ccb091423c879244afa14caf90da4890a4ec66662333926610242d5e7a9cc263f0d))))))))
(br 96
(br 79
(br 139
(br 134
(k 7 9 0x13315a55d5342cc4214ad3cd245394b9583c90ea599be4508ca10f3d5284acca50c4d0b090a55386515fa2a14514ca38a945295b4b3c8296a52ba3e6507947cae1c526ad51852a142b4a5999262b4a5539e42b526539a60b39)
(k 7 10 0x23e0aa817d893a35352145553b05988a58c79c8a3a3bec51d3b052728292790bfe4a891fea1079929fe08334c9d338286924a82a248d94b63927a29e6222248fa4b4b1f72790840a8c409e44864a8fbfc34a4b059c8aac7e12ad))
(br 127
(k 6 9 0x14990c9d1b17e8d890a241a55b3982c9421456cd43fc16ce4e5218d9051390ee9982c864f011352b8fe15c5e97e56d2482ce64f0d056a8cbd484ce2fca5c864e26c3ca24ad2fd8f1f)
(k 7 11 0x78a1c4144e6ab117ab1c1eb35828264699aa74f18084e94f49868908595f9214ad493cbd41e64a0d2428f3397ac143ca42132653d43cab60a4457f0115b0d63c9c1e6f133a4e23701132f107978a1b2313986bcd4e2b501435210ea0d2752660242646bf4bd8f1f)))
(br 99
(k 7 10 0x1ea9310e434f5405269b10617eff17f1f80a643e8ff92a02b31e623c445128bc7d26a712f109979ed36ad04dbfcbf7c8bf3fcfb47d5a23d1f13623f3922d5aff0b2569e6bf8687ba3cbf12b8892b84cbdeaa5)
(k 7 14 0x3ccb307ca961a24e3f172625688723c45c5063f2b5395a3ba4e1a0a197c9423d4a8bc35f20f597a1d660b37aa572f23e47e5e435e67f5ebdc1395eab61a0f792a02f920a7bc351e0a17caf4b30a15e9667cc049c8b3ced27809e70d43bfc15b233fc5392b7bbce1a4bc80bfc21e6e15c95a1e5e4950d7fa95f2bf)))
(br 94
(br 120
(k 7 10 0xfb2430102b8d6ad1dcf30d1f63ed42242fb56cbc4343c9474ac7d3e091c34f29f0919e53f1f4bd5ac70ad89856a02b70864068e9f938aaab4958952aa3aa853e56c4e5e1114b9114c89750bcc888309ecc797899a3a7e3ebf15a4f6362b4c724e6384899c3493263a3a7e3e54c4e9425193647d7e6907f919218d831d1d358fa7e02ff)
(br 124
(k 7 11 0x99ce5230d1124893e4249f2369197adc257139483ac4e6ebf092a1a9f8b88aa7c91122f597b1c25648cbcbf92a1af701e68e8327e4228efd28f15509215553946d221232d484a3c6c13e43d1d43157d89f2124c6729186890c6e02ff)
(br 128
(k 7 9 0x82a1482a749089d82b1c2644356aa1438a12642268234a756e0e23b90644a753ebf13e48c5fa7d8f1f1392428926463c26a649c51ce482c849ac24d241521214a3ce4214ff2321290a731f20a50896a7305485324e49948c9d3eff)
(k 7 10 0x79a4e97adc7993e27e5e93afc5f90d488488b73ccbd5a2670d79bdc5f87a9eebf47cf60fead2dcc71ea958c756afe5e0972dc2cc9dea9d1477da3ec74fa648f89f4bc4b8f31f5686383cb1d3f1f9883ce6ebf3ddea1174b8ff4f98f1f09f8b87f7b91731ca0a7e3e54c9f7fc343992f6392f7bbd5222dc95afc9f15a79849cae2e2fdee2b4f327dff0d1267f92e5f8974fc7d4309))))
(br 124
(k 7 12 0x10eaf0fd918a75bafc3d4992b90e11ef52548908f31a56a126223dea46e32915b823d22f563cbc4792b18e4ad1f2f8c92b2de1af70918681cd42b7979194355f1711b9892f13752d0252d431d10e5b98ea592f4dd4b7ba46324e4a12967ba461a4652346e02ff)
(br 128
(k 4 5 0x24e5bbfcb31fe49d6e2fc8ebfc5fc7d32c7)
(k 7 12 0xb725ef73fc7facc4adee10ef724dfe3dcff5bc347f94e3fd6e3cc40c755f170af2fc934088759879926f72de1a11957c5c5688f45cf74bd1f8cb1d3311059903198b8f563821e2eaf10eff3dcc78689cb1d2612b1731c8b9ee7fc356e16f2b0875796f1715e5f94e3fd0e3fd263cd1d5bc35422dcf70873ddfeb308ebfd6e1031947d5f170bf256a9cbe624bd664bd1e15b118fb1d3309)))))))
(br 95
(br 96
(br 122
(br 79
(br 147
(k 7 11 0x216c7262556230d10b44d1e7d95f5348999f578688f216c70a733eaf0d3c91321b570874e90d678c73ac44b349092c153a47d256392f90901075a296442a848691e1e4b34988aa4a491e203354853a990a13a88f3ed3a42d8e33e1af9)
(k 7 11 0x1472473f2131f24a97923b4840cbdf24bd1f849230c788a272f2131fae9843ee5e8f9cc4c51f639019a898a1f0d3c9354c899bdc2230b63a1b3f4bc59a1b0fa49352470d84a1429cf7918c74366614218f477dc9489c8c7da1a50c867e4452155447a863e09d89a1c47adc8fb1e5ea9))
(br 103
(k 6 9 0x24e9d0f323b3f3dd0f11727a48ad43cf384c344dc4c88f509474ecfe2687887a0447a648e88b87a748693a47a864ef9)
(k 7 11 0x79c247b909484ae79888cfd0ea91534dcea51cc651c51cc70f43be443887859e6c71255554942447c044ec855210e7bc2d662429aa46a90a92b90f2f29247887a02874ec9ca3901438479525721e17377ca640e7274e88ea5e2928587a75664bc495494e8594792508539c9e033f11621c82a2d3b215489d26426447a764f01132479274ec3df2293271533b24f0f3ce1ab7)))
(br 134
(br 121
(k 7 10 0xee63ced3f0ffa593320a52ced522144f93f43c04a791d9c20d9e2128514ea17bcac21d3a4694a29c53835a9d6ea931d0a508a90d2a72844e96542adcef3726ea484294b494a54e14e85295523b8a0bdcaba7f010e6a714e3bd253f1f)
(br 136
(k 7 12 0x10b2024ac21692a2c064e872162a74507ea710689882c0552a4ccc10a7b43c2e4e42e3e5c463415ee9f0c64cd3e1f2a70fa2cc741cc459a4774e9451163bd250b0115f31a0a9f93adc9584ec14a52c91d1421a553012269f428348f6ab9de3e11d548a94fccdee4ac569ed1d256f9292524a52ca3e5154942a7e4ecf)
(br 171
(br 79
(k 6 12 0x1a4811126321ccf2667b8a7a690e48d2767a849392744ed214e67c9de23fc91c3c398aa34a0a43c9c95b3e0249ca6a4713a491319f2b84a1442a124d5014259f1f)
(k 7 12 0x43c21cd221d0a10a439f2592b54b2314a8789bc255a26c8780bfc44d3b2c83e64ea73de56266ff1424689d9a4774e8631424e94e771494e94e8b42c9e0220aa929284a528587adc2944de12852c829e127c96656204a92147715215c871dca742c243b942f98783e50ea11428d0875092b22d4e4d51d07b21d4246a0b291a55285809370ae7b29253a0453a02474a7849dd5acf))
(k 7 11 0x43c5a95acf1239f93593a7c918f799a7e2b64e49e1e850b17ca124287cb3d0616e85808a533d5b3b0ad528479a43b9ed9e0f242c0491a67094fc7c4050e5288512942c056e085a4c9ccf29d3ea110b4195a1421ec69569dc8095aa913a4692750be59e43c0d29d2a6033b21480a1ea15b8cf194ad11234a1431927438f967a8467c7d3f25))))
(br 128
(br 79
(br 143
(k 6 9 0x125092a66c279a747990b4783d9d423552cf3cce74513553692484338ee93cd5324d5e6ff19e7990a474ea928aca92759abc419c7b4c88311e7312530a227d9eceac7)
(k 7 11 0x2cf23479e2246859f6851f63ce571163cfc48d2b2229d5481a69a82d4c55e6a92a5a9d42c3c878851a646242fb99bfc508f913b351f244d1d55535a49a444e624d434d251e8508f8e9f2a1ab8a2a3c23e567ca74aa8850fe621a52b47b1e2327))
(br 99
(k 5 8 0xf32a4b32228f91291a7454966850ee4451f30a4e42ad44c9111fc8321d3a21c5f24688a2d0ab1)
(br 124
(k 6 8 0x132194b74e92d55d1a690b54953a67832a4b232d53277054c9d1e0cab74ec44438877f82c99443ad56e24e8f28a8ebfd9ea1)
(k 7 10 0x4dd2709921e1611faba24772c492a42877f9054948d1d43fc96c3e92855bacc21cba23e4610643a743feae79a156224e8f116439d48291f7888f9587323ef123e7e8511e2b892a3d213b90e8d67834c950511d2a8d2889428d1e6a4873888a2a1c73509d4111414e72743e5624a9d0aa34a3c89bc4739fa156ea9))))
(br 125
(k 7 11 0x44d0f484678b35b8851553f1116e8e92f4148290b114fcc454889295fe11e539eea96784e90f4487d4cacc224ea87aa47fa5e93be56e3e45290b4928e87a0a274a3bc4a3b1e22894fc9443dfe0eaa9067a394ef96784bd0f3facc4bd278e893d261ef95b91f2227ca3c2968e47c52d1e22f13fd3ea112126290c7c8792b4968e97c453e2a4398a754c859ead)
(br 80
(k 6 9 0x27c27d0a3aadc5155227de33f09f7e89f1523fcbccf8489f78cac4ec84678f14f9273c49bc76ba0eb292744fbc68ef9)
(k 7 14 0x23e1d622a90855bacc4251e4451f20a8578a7c42c42add662aa9aa0a9d3c455e0a854fcc44ad355253e549277c85bacc111b79852720a8544a7c85a0aa91473ebe53a4145256eb33e65210ea92dc1674795a927ca7de3250b347c4c6228f87bace929d292549ee4464e8f2228f893cbd47a4bc53e4451f23c47aa59ead))))))
(br 88
(br 121
(br 134
(k 7 11 0x10733020e42f79da66ff43c14a4aaa6433f0a12f450612857bcac0a99dc45064a852bc452c8452c540f242c449dbc6924ee03454b93d0a941ceca2a432b27d4f1f12a5b909254ba1422557b092742854a4abc55a514278c651657093c50b37)
(k 7 10 0x11f1428fa7c7894b4edfe4eca19b84f18c9f8fa547b8953f66e25d3747de32b2562b73b7f92b07b4b906428892548357d9e5e42c5292a4bcb4a4a5a7ea166ec723e13eff08d4ac7e42046aa4af1f9f812f1d4252aa128a78c7e564c49f8859b97c2f64221647670a9b3c458f01))
(br 126
(k 7 12 0x4842dd42f90b74bdf213f1d4a87d2567a4855af112f2de626392f78bec164ad30c43cbc1665656adca996f97a3e9f4e84f9f221d1f4acbde226ef97f842d5c9fa6e27e3f233fc56a6e95ab68fcbd8f1921691878a54b342c6397b239b84fa747da16f12161cc4299c7b4fb1e3f01)
(br 136
(br 134
(k 6 10 0x30c0a9a2c9d0f01123aba7c528348f3451514fc153a1862923f4fc9de2ad0f10bd85a768393893bc55a8e893ad6027b13b8e8ad0a953cac44cc682a7c292a9a2c064eb7)
(k 7 10 0x9f47442ab450899242f74155a9d12b0795294942a7d4225e266429f12e25d3ebd2cd5af110f3d8a39ec78cbd3e1f2a13c56e4552125ef156bec5aa0a41443d6eb34ac5bbe53a0fb4ace2b52b58e4ac4bd2b438ad20e76a578c645496a1275abe41ce4e8faa68a28a9f43c16485438652b53f272562a4f993add3a12747e8a9d24ea2aa42691fa2a5a8521642cf6133311ae4e1327b8fad58f01))
(br 91
(k 7 11 0x13af9142f125a3fe42475e2fb12e56899968952cc9f508a4acd2b42c6413af9508ad78850be456bc5f643c1f5160634aa153e22d5a9d15af18c83c54242c4c2853a5492d4ad0b0f808ad2569387f87a843c50956a1e80a161b4d)
(k 7 10 0xa1274455424ebe47cbc44b50f485fe78bec4595559842d253e1525993e7d4e91d4ac42a7c3390e957891d23f2b20a42cff3c65a57a3f5563c64598575e8a1212bd789f610a4ad2e952cc7f93a265e29f21242825d4b098fb1e32ad)))))
(br 94
(br 128
(br 126
(k 6 10 0x4c50b2658e78cfc264a19187b2dc4cb3e26112292613c533310b54c9430985cdc4f8cf27cce2164fb1cf679867ca41ee167999f372161ed3ec74c80c69734cdd295092919e85898d1d354fa65e31f)
(k 7 11 0x12b091e242a647a90aa909942844adc24e9f9094b13f27a8a653a20a509a450bd5532504b53e992dd3a10d3090d22e4e94a842628726cf61cc93a756e8911f23f274e95394830cc58e995a82855593a3ef554c443c42d5124c89f55444c3552c79f878d65092132342e6e0972a51227e669bc8418e124fc8dfe2643b9379faa44ccb44c8892652e54c842eaa1564d2485354c93554bc63ef3))
(br 120
(k 7 12 0x3f42932f47e8e4be5615538cbd5b111fa262aaa0c50cae5e5b8a39ecfd2dc4f4994a8b72aa4c5fa10e4bd55325b985432f4f89b95593c2c0be614ad2e0f24ca7caf2f2424854993850d265eb756c4c1e43c8d7275686783d9e4a94fc7c42e2628c3c94654cf642a7ca2aaaada4c9e224ac2b454a1657372b24a9572760d2631dc9f99a5e92174779bc7de70d)
(br 124
(k 7 11 0x50c4cf5084a8449d6a4ecc6264c48793f217aa648a88354890c4c7ac5533250859254c6269d3fd0d4f8a10b2fb09d50bd44350950d361eb704fd166250898a4a9d31df62a42de8e49e1e9d31dea49d2b86c449882d5452ccc45ba853afd)
(br 132
(k 6 9 0x2dc952564fcc44bcb795a849787f50902ad0b7142ad2524c4a19ba665e15a5261e814a4c78889931c2a4a191cdde6f515a8793b4cc254ef234aca087750cdde70d)
(br 136
(br 84
(k 7 11 0x2b5292743d96e21f455086190e4f96e9d13ec7928a2a04c756bec2ba5e5264e8f88fab48fc3cf340883948f32dd3a20caa9f68fa7c5265e25f4920d3ead3cd8ef52461ee3e1463dd248393899bdca4c9c8fa4f5556a5620cf70834b95f90c7de70d)
(k 7 10 0x94bf49587b0e6b73cd12b51464ad0f5b9e69d04bdf673a28f543d2b9492b3ccf54e85ba16ad0b53d96e9f3ce1a792564f95a153879ec52cce4b9258795b2f13128f2563a7df627c40c5494ad42930b419e620c328b2874fa75ea99))
(k 6 8 0x15b0d10f7acbc1f53e5194743c7fa1a9f5b85bbfc15cfa47ceb0d13ec756c941433787856a2447d2e63a0c41c9492cde1af3))))))
(br 124
(br 126
(k 5 6 0x4c4475319ba843fc4c96f2b44835cbc9bbfd4319)
(k 7 11 0x262953d4939194550d9587326e434261ea126213269132af8c8b723a5261efb09d23d6e2628f4cc4d4227c50b3c0e68f21d42b722a8e88123d4298a65eb2f0a2cbd315088313aa2a86260c32dea70f14b4090f49c4d44d1ea18c92308f2062641cbc5091ea598f277a92b23af723a95c9e1a25608f85a658f3f2570f16e549022cf454c867a8c9f26427e8aa1436962629963c9e0311))
(br 128
(k 7 12 0x812cc448898f84f9e42dcee8993c3423f2326293a3f0b4cb1c0cf86cfd2731e3a2533f31dea21f2913e1cd9e61c7c35a3e5551f398cf47842a1e1a09a9f63c9e8aa91428f83d90ea126e9fa061a3fd1f4f937061d9c9fa2c7c2166e8fc348f8572866f2b26e5b90f3f5484ae233f15e2bd114dd1e9963bcc61a3e4f90b5989192d4c5378589f0f70b8fa658efd)
(br 136
(br 84
(k 7 11 0x56a3c95a1e5151d23b3d5092f4acc756bec9f9ee13e2fbdca70714f96e8fa990f16f2b3ce5210baaa7cf32244185f4fab58f1925e49d1f0a7a29e6811e72907313471a4a268f9f897a3e9f63bd442c7ac8e9253a2629e3e3cc9d85f50c75ee27c5691283257130a14f84791242adccf56d264f0d)
(k 6 9 0x812b429cf342502a110e4f89d25689a044f94585d2532b304fa3a7989f3cce256d2632c716e8989f538a78f8cf226ad2669f3cdee4acad10a0ea43c2e925654989a7e4f0d))
(k 7 11 0x1eb5111f3d51e7f98e71204568ff31d612050a8f82dc8747d448131deb2f09bbd6a223cff0a54ddeac7388851ee53c7cf540bcc1fefd5992f1865ba5efd0957ebce5626ead43d2b16e439373193e3de56f386a840ae99978991e68125ef563879a0440c4e6a26e63c648ca3e4dde6a916e679297e9e6a195887a84428f540831cdc18def2b50bce1b09)))))))
(br 122
(br 96
(br 83
(br 143
(k 7 13 0x1410f704f49a8e825a8ab33cf339093a0c2479941425390f2f3559094e59e4e5867712155acc2bf39869014262644509435ee127434f2f390a7c8693b27711425ee5049c85388a367990b1c858909e5e60f30b242f349851d5480a427961888a72909e53ea9)
(br 135
(br 84
(k 6 9 0x9924c44cfa36a1c4393d44cfa570f282a0430cb7288a4a150e4e60a79c344ad263dd134156e21d054fa3c445214391110d9fc860a9d)
(k 7 10 0x54d1e888a9a228f84cac27e569aa9246e12b311b48e270d12bba89ac6d0e10d5054591d5c9ac6e26f926a8689f3ce4251c1e6ae89a4251a05f3271265b9e6559f6040c16a68f1ee90bed3e46c409f4439468f24251bedf233cb71123cd1b3caac8b2a6938f38ea3624ccf30e56812367d83cd7e569f86820b5347a369f0ca47adc90a8e8daad6739))
(br 103
(k 6 10 0x22231e124fcc78293986cac1e70d9bc8c9f93f4f93710b3f7cc4c8283ce6247c15134f8792431113934c158e4ad211498e92b44d3f1120a639164152b4fce61a4dd112570d2564ad024fc4df327)
(k 7 10 0x22e730d21a404509d67e47aa4428de44d1ef909982a7c9f84fc9c4fa373f9084e53e4e5871b42c1e66f23d26558369e441aa53f2782b1c2ccc7af8834752b2a4b331d1e23b4911d4ad6eb3186c711d88aa485a0a2dd6642d8e24cc32de1b399f91348c50a267d842c453986c9c4e5578288f91cad3ef7))))
(br 89
(k 7 11 0x4e42271ba39dc51e722ad0d46c85a3d0a8711b24a8723686c140ca899cc86b6274429fe5651e2620a8f12182a165261e9d0892144297eb71b11e2a442d750910af98dc4e5eb723e2de5ec725627626484ab90f9c882ce49b2ba991f121a3c4d56495132a72b5b84fd3e89c75258588723e4165617d023ec95c151e4452121f494ea7c6385f4e92b47ade5ef7)
(br 77
(k 7 14 0x829e644c79c7eae770fb47e3655d1c91a5e46e8e95a1c55c416af0f04ae0a89ab5024e91355d1cee28e97c4d0e11384a42476730d226f91099782ba96422950e3e52f89af66ecf08f5494733c8fa6f234bd7a48c5eb3cee21e97a1c9325e86b3e5620a5a97b45054c8626ab2570d4fbdc828cf9b83db3c67cdd2b7b8a3aac90b3e3e257094445e99e88c7e5ec7)
(br 86
(br 99
(k 5 9 0x13f82a1af34fcac4bd3f1f0496a693c14834fbec888cf84867cae0a1f682a7c95b3dee8f)
(k 7 11 0x8f9f68312b4799c9090612f2bc4cbe44d1f2710595a2623e7d8f321157132a8be771135e8a9478436564450d495f62ae26770e64ea1a8322654e568f4fbdc47a6e2b8fb44d2b7b899a6f1323c8292b7ba4cee0fb408f7868773dd2f9ba4d7a484414ee4ea1a24f0521a84bdd1f2b21a19cf72f8853b8f7202a4c9d1f1321a3de629094711ef79cbed3ecf))
(k 7 11 0x770f33b90f0d2ac8990e8f24222688a757a23d370eefb13729b2747957137c890a267726e8722629b137cc9e1acf095a4ca32ad7a44d2b23d523ecab23e89877abc344461a8f4fbdc8686b7c8cf43c19ef943a5e7ba3e560be3e51f2f1f290c3c878f993a6f0d7d88f2228483d93f471574190af42767e9793e1ee85cfd1ea90fe9b9560eecf1fd3a1ad1ef90f993835d7e568ec3626b7)))))
(br 100
(br 89
(k 7 11 0x46c202578dc2c2cf0b47c8dd1c519dd3e46d0f0f23e21c8f2b65ec71564fe1611e870a6932612451e9f97bdc4ac94c4dee49492a26ab20248a3c21d5244d424955b44d22214a980c6e1e1445688b23c36a1d5211b29a098456d138d82162a84cae52a1105948238852fd6e3663a1246c8f89a465eb7)
(br 86
(br 99
(k 6 10 0x80adccf47a541e667a3e132f12f22acf47bdc4fa6211ef333e028a8f710647cbe132b12f9ca2a8083c8cf47cbe131f19e7b89f33c9cbde2a49d3f33c13f3f9cc6e0afb)
(k 7 11 0x8547b3c47adc415027da1221e20b2767915425ee8f19e899097b9274047ba060b4522682c6e569f12f9ba3613f2b3c820c7967cbcf71ee67cac9ac4d1f84af43b8ae07740a031f05797cdd5e27ca8ac24dd619ca3dee3ec44d4280a3d6ea9))
(k 7 12 0xbd27c3cca35e8f33b88f28f1b4fc3c3e5560f34bd3309146915eb3c5490526f2f8db1c3cd5e7b847c4d6e0f742a1223c1ac8f42c542448547c252a1cc8f54ade5633c7d93f89add7a06721e370f33c4552a33e5e0cf4294d8aa128f9588aa3df610b1508567a3cab89addf2a1)))
(br 94
(br 80
(k 7 11 0x1113cc79aad0d1214f4ef1b1378484fbec9795625cf661879434ab4fc7c568ab4fc4e22f72268a84bc7d1315b378489d9280f2779bc25e642448a7e95ca45ac3425c4bbed133d83c90e836189744ca37ca7622cf13e67a1e2132f24284c3d6625ea924f014a4274a9a289f8abe48d8cf88c8433e569ba5f098992f25e46d4d87be44961e257290be9d97c45f6b7)
(br 89
(k 6 8 0x992130b10b27d2227d5a09d3ba7c88a36874cc3c5690b27d32f721e8091510597a1f0912187a029d4c81667284c3c46df284cbd22b7)
(br 77
(k 7 11 0x2531f4dc33d5b131376787d878cf27c90b1e3f0125e87946f90fb47e36272770f327cae3bc7d3757844d0f47e12489dc19613376789793f117ba6420a9f21e1e25f1f25ead639112421ee229f13e63cbdeea9)
(k 7 10 0x236912267da3e3ed1f5793e790cf95a3e89c046389919e9119e79958cf59d0d8984355e63a44638ee31d06798fc2479a1697888a0247e427711388bdd3e2267710d484f31f57886c4c4be42fb5b897abc47e5e9723e7da7d8ea9))))
(br 124
(k 7 13 0x9921d424bd662648da8446e8e97acd3e2569ba271b10f1111342c574f9272f478444a92850e89843a851342c6ca353c3c2ce5ec702ab4551c4c8f97843a5efb08123c779fa8e93c4c49d4608093f4542c9e26a788b3c978cf12a97a3e5643c4acbc43e9a97cddf642c3bd1c979ac4bd374fcf63b848cfd1ecf89895c3c5354248a54a327e9b8892849193c4d4eb7)
(br 128
(k 7 11 0x44c8fa9c4f66e23e26b7082a228dc3d3e2844fe36951429f0994a93d44d0554a3c21d430f5b840ab51111d4a52af367cac4f8ab4444fc6e1eb315a85847cae2223c27c8147cac27e56a77993713f95c163619e8da563ec7)
(br 136
(k 7 10 0x23d3e63cac4d91e0ee43c3c439314f92fa4bdd669911329e3621c9f598fb29d1319e53c7c44d6e67c9c6196e44d9e47d274fbde1aa125643c47e1a9f106898b3a4a3dee23c47bec47897a3d5b135b851a1679c7c2b4913de7e87adc21d05879ee8fa7d4e09f9fbec29e7e97cac619564f90653c7d8ea9)
(k 7 12 0x43e3643de646cf34fa9c5847da575147bdc4893e97882a5e9f5684fa9de6c70fb388fb1328f4889f1a4948d29153adc5496e1530f1667d94e89a7e3633c13e997b89923d9e13a47a556f2f3cc0854aade5f1b9590f10f1b0a78f93787bce1aa10f74bc54cdd1f638c733cb709f1328f7b88f6798e1428f5bcbc4bd8e1228f29ca15bc6c29c8f6399ef39590f2dc87c6c87bce1b09)))))))
(br 125
(br 86
(br 100
(br 99
(k 7 10 0xf6ff0fe47adc47519484f647b3c4060a20d0109d9ee7e8bc945b880d959f3790abc4c492c85fe25445c3dcde429b67890c6c829274cccf90c953ebd0fe26c9f339474ec4ec3cd3642ff3d91e2c47fc86371f)
(br 91
(k 6 8 0x1012a480a5423d52a113a2a46947cec78858bfc9d0953fbc677170d63b89321e1e5fe779d89d1263baa54224c7722e97a7d5f21202929fa4c62a1531b0f245bfe423fcaf4bde2bd)
(br 103
(k 6 9 0xef3711e909525ebdc204ce3bc5c272a923f213b93147e2e1ec575ea6c405214e4ee0571de6f215e844af48da5e9ca32818babc8f91f2f68e1068993b1f8b93920c8aa3250a3dee9f)
(k 7 10 0x6191ef7041c15ee4841de42ff3dd175091b3c4808c125e579885790bfd7a4e52546c97bdcff0578988acc5214e8a5ce5fe4e52f14697c95e3178fa7c27f257f8772cc7f92f49af66e4941de4a1e32f8fa7c408a99092578a4e2eaf))))
(br 96
(br 103
(k 7 12 0xb3c35011025ea1b3118f210c72f64a8293b86925808a2a7cbd22e7bc34c7888a28f697d2e42891112c888a3e7390911277216391b2369f11b98a429b1064db1d7b5927a4164a26c8fa2e92a5e9f23e9da9e421ec9318e3ba7ca727e639ee8f88aa49fa7629d0d4088ba363dd1786c441e6431f4f87b91d3ba7c485058da9c495ee8f5488f2431f21aaa898c154e2570580c458f39)
(k 7 12 0x8ba04b30937ba3c86952204a92c46908188c3c78c7e2e23ea961a9c4ad213a91143493c8492a1abd879052851f03bc9e6290af5fe41497c8482ce44c5254868a29d31a9a1b117b89ec8492cc53912590931495e23c5259cc7c9ea1a5166211b9cd54a2a373d4c54e4bca2cc6262d2792750d2a4f192c462e9f0fe47c8f6184daf5fe2575540531494f725620e621e46792c5c41af4404ea3dd2192c7d3ec7))
(br 94
(br 120
(k 6 8 0x3587eb723e97abc93a5e8b8838fa7c6391f4852f578ff4bd6e515212671523e2bcc53e9911786a2a9091713f1f888b74865ea9)
(k 7 11 0x791fe9713ec728a43e6a82a5e0ee8babc3bb3ca5adc5b8cf4d8834fb1e4aa916e20d2e5884f95e63c54fd1fa9144813ec792c841948fb1eaafd2aa98a4a20d2563c553225c57a047bc34a292b5161aaaa4ac754c449aa4a33e0a28282c6c578776796e63c955223ec7090da5124d4954cb3dfb01))
(br 88
(k 6 8 0x256428683facd422730d1fe3fa544e4feb39d84e92f78c5d212264e4f18bc3622b716e215fe30c7fa767b1867fc6e3e0995bc5c4e5318ba7c20ca74fcfc9dc7e22c7)
(k 7 11 0x3fd1b11e5bcbc7f8cf8da5f1f16e67a5f3b1273dd174f99e2a50d5ba845989f8b857c5d0216e4f99f170cf27e66f78691731d3245cf70899dd3ecf2dc46d3e5b99ea719e7b8915ba3c4d93e27d0633d4ec754c447f8a96798e5095e8f833cc38fb1dfa3fd0f236af21e49e1b3b095678c76193f1f9c895c3c4ad5229e1acf11f4f99e82b1e2301)))))
(br 80
(br 96
(br 91
(k 7 11 0x1ec279ac54a3c788f91ef172a4f19290d3e56a3c54b610ff1943b8fe9d9292724288aa4f124e549e3253a85ea2e86a4f313e56a23d4a5919e3dc95cbe224749f4f4a393a27de3258b9fe4752b86d2c7b91b2cca99587722278a7e2e22697d249789f89c942e93e7891f3d7c8ff45c5392935c9d0f3de1a85)
(k 7 13 0x598a947bdc7f8ff3b90d25e90bfe4e21a77121499fe495e26724aa48fe8fa62495e32f24b1b8b892a931123c4cd1788c35ee9f1e24f8a54d878c5cce1d48509f898d72510d9ea26b53b85e9532513a47c444dd2b4d91e4453f0d7bb3c43e2e2370f13d8dd1c789313c4ce48637174f88d9531f1530f6190d4847899c89a3c1e42153e772d92628e9fbe4a935c6d9ea7))
(br 100
(k 7 11 0x2a454d147b93321146455664793e6789f2a451c5d5f250af3389d19e7fa2f152a446552958cf2bdf28ba150f1b042a4af926252e4abd4e9294644067a8cc6c3586b21c899dd3a5148547c95522a49d1272768a6523224effa68a98da54a595224c871dc8bd2d274ec96424648cc6c4c50b258aadc2be2e2f44fc5d6e1d421cb78ba32852568cc55eefd)
(br 94
(k 7 11 0x4888ad161f112020f992d1d46ff0997fa5c435ee3fc4c56b1b3c53209333bc4f77ea7c13e5ad1cee4fd0f236137254e9e3474390d4b8812750d7b8794548089f88ad4f14cb3c46e7a8690f8889d2443bad60216a911fe7ba5e9fb08679fe9109378a7c67cae9643d1b49421e9d9289752c442d636929fb010ea4abc4b2b7)
(br 90
(br 136
(k 7 10 0x8f0cf51e0253c6c4bcf74facc539ee21c4f68a8109f4393f48a3d9e23d6ea911e51429e7e9dc6495a5f498793f23d1316f4b1615150e23d6f2f67be424d4e5799e4ad312a56e4f53112b4c53d33a5e8127b1b4fc5c2a50e15980a1d0a4ae2e2669f2669dc75ef0d)
(k 7 10 0x9583bc361f190ff4f88ccb5224b5294351987be416e96c3d1d4c5f22bc4f90e9924e7ba3c7ca564e9fe47ade332f10f4ae324644fa8a96cc5f228e9f13d51d3e51c54d161eb710e7cbfc4c93d5493f2575914e4395e4fcf50acf80c6c47c97bdc5796e24d3f178ca02fd))
(k 6 9 0xa712a871e25290f8a842a1c18e922ca027f5989d9332f43c8d93a789fa594a91522e5f22b0d3fc538852fbc53eb7)))))
(br 89
(br 91
(br 94
(k 5 9 0x11b43c609132f202444c13287ca232f2030f4e9e3472361f4899795c1129f60992f7)
(br 100
(k 6 8 0x264a91151e263ce68e1e2b128c4c67245de2953f8c723dee851217fa1e43e8e2242252b9ca54ff3b)
(br 96
(k 7 10 0xff2730f1217fa1e405251630d34cec4e9221373fbfd0f80851ce4fa21e7d0a3929a5132d13e13f177b9258793d0d28997c442930f89898a5a4e61a89589254050d8287f21a9f4bc3e4ca86c3e7a27a92a250d11e32d25ee85)
(k 6 9 0x8cc3c90cbc43e1a465fe78ce45292a0fa4aa2c524f14a9fcb72d0659ca2a4f65a4f489435e2236ff23696c3e023fc96a728dc3c7bcbe3285086912910c62725b3fa7e2e46e5e46e1f11))))
(br 127
(k 7 10 0x4bdf251c43c6e02b5043d1e023c446d25a3be54646c2b90f2508725e37014caf451d0e4789f21c5723f1b0b5484af2f4c89da5e871259dc5c2f4ae0654297b25438ef4751b240a3416021dd0592d1ca4847cca44a8e4b174f91f193052c58ec1)
(br 79
(k 7 11 0x1173dc28e2e97be451e368891b8fc0424b174bdf228c8558880c6cfd4488ba5ef924b11404f14caf4a388dd1e3e4948d9e2bd03fa05fa28de3491fa3f411a89255472578c7e2e20a90a332f1538cbf5eec90a724a80d1e1e13a78a8c21505988f192a24494a7226220fe40912a3a4c362e51488c14a48a4a3d13251129cc35eec1)
(k 6 8 0x43c324bd17b117bcbc7c8af4c8fd46d623dcaf5e897a8cfd10a8fb1c2e8578c82ba64a344abd9213258b1c58a9d8317))))
(br 96
(br 134
(k 6 9 0x1053dd0f26ecf10f619274dca9c3d6e67858a4cb728e2f4912b1f31b679ee256b733c9892b52d6e4ad3d8da7e2f110a323c51c3d266789ccc50519e879dc474aa82aa56f3b)
(br 128
(k 6 9 0xcf0f16796282a429f13e47d865b83acf5134850567aa430c619d4b52262de7a858788d9d4b521e89a159ef923e0eb1f6188d834c167f1147d9ec7)
(k 7 11 0x11716e678c36388ec5ccf11eb730d5245ccf7c8cf43c3c9e31728e8bc7d3e2dccf31c5b99e61aa48b91367be4fb2520a33c4f96e67cae22222759088dac48da7e2e27c33e22c71ee82905588854153f1798893152b720acf105378ea63b0ca3a2251d32678f146e2e82a7e4a89)))
(k 7 11 0x13e49c6ca30639f287a163621b3f51b0c8b878c5cfe127271e210b112d888c34f149c5d3e4448c8a988c6ca69274dc42ce6929dc361eb721a3e487a3f01498b18b9171f227e3e50acf80d944059f1f8d867c05fa45c47a1a7c8898ba4c4061e8f8549c62e9f18e4488923df227f0d2248f54b3e2246c8ba1eb12366783bce61e86c049b89cac692f91ee12b52e1a9f8b9194f4b187c456eb5)))))
(br 128
(br 89
(br 127
(k 7 11 0x12e91aa9475ac7c9b89baf6421e3212c63ead09cc867617b3d232b14866eb721e48490d9e7e2724156f219d9219b8a38fb04908a32de724144c9f32d4291f05b9aca3a28a32de42a923ef1648a923ea30872de770560c940c92c50a870b142adc5b8b53c50abd9e9290eea9ce60a25caf1053b90e5b92ebd908a298e31cada3c863f1b)
(br 135
(k 7 12 0x11b444c111b23d0f0b09142885888772368560aac4fc5163e8dd5e1620a519dc60a9ea6243394945a98256d144093b572724ea8c899218f87744c90c7d5b1ba3a7c2c4e6308ab21a55ce4829ccb14892520a7320ab14e83a9214352b82ce58257d49075254d253542a4c851329288c1488ac5522f458a8a8dcb52518264ca48c92a10b43d267a4656337162254b1414fe2c54f2b1374a69a25b5f8dc4d0ab7)
(k 6 11 0xb14467eb711e5784e6328508960cb464abd119fc2c185392b8a314646d254c95d922b49915aa35e94e63858b044a88546d62c755816a5ea8eae3054f0b24a2c4a3a2925788ad4ad218dd1d3f1f)))
(br 83
(br 96
(br 143
(k 6 10 0x28d4b296ab30c859e61e2851d59e484a349929554796188558aa449986678859e6422ac9358b1c8692b338a1296799082a4b73f4d6261e2852d5629f)
(br 135
(k 6 10 0x27c256f93e93b869dc959352c5162a70d28ef93b88f44d3f270a9a3e562c52b4f450a364f6af137c8f927cb113f052af1386a142c513aa87d44c2be9dc6d0b0d1134295a8f3c8855090d23e0aa9)
(k 7 12 0x42a2c3792b47aa42bf0d82a269f11e1e67912688c153e20a2470588a7c939f8c32ac939bb1c9ea1a2a64613f54cf636152ad286422a4f914252d6a215273289f2a51e10a9f78a1d21296434c7428c75491b2bf0d9391b435e27903493e8511ea915a27d0a34c36ae272c70699fc34a988c165610a3bbe44fe22a90247114296c42c6e7e93a7e26cf)))
(br 90
(br 143
(k 6 10 0x33c49a72f30ad1dcf2154775191b3cd2a28cf358c347989ca3488c759ea915667962c710d19d132c62244cb18d8b17e895ac5e69f)
(k 7 12 0x46c8ea3c17d134ad2a444ef0d12a3789547be40a18d8b18897e7e4f482cad1347aa482a269f126038ce623053cd3e2ac79ac66ec72467e8c77990d31c31d0af98d90d21ab727a51529828855093d415271b06b5491b4251d4350a47542f321a3e6722247cce50a11e9147553119589f2bcfd05150b277c92710247cfd531189b3c11e9321a15f39c350a3bade563e50d09cd7d272b8d82153e49a3e230f))
(k 6 9 0x12b03c50a9527288aa67e21b0544d3e44ca29422bf052764e6be8586cae1eb71e648c939f879a148dabe6e13e429e45690b1b0ab42c442553255bf63ec7)))
(br 143
(br 99
(k 6 11 0x515252922a50d9c8817ead44fb043c826cf66193f25a3a6a12e6b85c841cc9b5583caac64a3d8626c8f4f9211595ace45aa469aa3afd67a5427d06b1)
(br 79
(k 6 11 0x23688c9c9717a33cff19e3fcf15ea8cf393878af4c94ba0c3fc90aac8996257a3a6c3c4ada8d1393a3c3c4c13264215643535679e6c121aa5ad4f23049a92192b2454ad5460c2b53252a77)
(k 7 12 0x772a43ba544a8635ea5c3b88d9e63bc859215c48952a08a3649e263057859867f9413c4c95192a775eabc15e4d9464715c8f26a97548af26c9aa5c4bc4c31a8d7a23c11ea96493f46d395a91c47a5667192974a85e93f4de1b130a92bc979ba960734baa4ba30cf3211922b3395aa54eecf)))
(br 137
(k 6 10 0x2928f4351b4fc3c4a9528697a2a4bd09f23ebf0d8888f87adc11b3bd1c9749d3e1431b2924fe228f54893c444f8eec186898bf450a631b21254c357acf)
(br 149
(k 7 11 0x9f1522a60a3cc854aa3c264b110579ade7e2dcc34793f26c8f4fb1c25479415233b8950a930527054790d23d6f0f09f4085ec84954163625d8e1e53f43e1a1028689f63bcd06237474dcc7192639e536192792049f16a649233caa423a855aa54272a4a8a69548c12a4114c942d5d1193c151ecf)
(k 7 9 0xbd1feaf12a4945792f215eb3cc705ad7b217f8bd21a3044c6cabd909dd9e2ac8db3d8e9b0b723acf3b8524eecf3589d86335adc5a91d23b652474935b3d522ceb733c54c34618a4c2c214af85d656e67b1d2a8f))))))
(br 96
(k 7 10 0x8dc3c639ef0b0914388723ec70913288742a9d63171222463e47d8e26e8f47dee424f91133911ef787aac4dd0e18f3b47c7bcdd22162c723d5aff0a9a154e7f8a5c4d2b7b8445474b2635714e3deaf2b8b885a9cf7272849094e547178fa7c2167e2969cc949cc148ba7e4adee7fa1522225133fd170fe7bcad3e495051059d97b3911b589ee8992982a161eb7)
(br 91
(k 6 10 0x87a1487a74a11397c93784a441fd22f11fe464ad879214243e4fe9d3c54243c7ccac4649bc261f1b1197b93b7fa1e4ee565266f3942889bdc4e49f95c5e22b1)
(k 7 10 0x47d2b0ab42e7e8fc6c1428708747a441f30f42aac45df247d429f8d91723ef788ad48b9ee23e9f13e7cc3e3643cff078a129f8fc5c47e72f751af403c63e6363ac62e1620beb18fb1d5612e63ac5fe2d4f12122567f1f5e2212f742ac53ead)))))))))
(br 100
(br 122
(br 119
(br 103
(k 7 11 0x2d42857b0904aa44f120a89a155644c48d1d47c056b250b58284aad60244d2b4be12ad12580855c4df204d47a7c5297a9b18e5588cad5254251ead82b041e32f8f8979ef199191d89bf426d8e213131eea15589918ea15e8fd1e24bdfa9907b8fa56132bd17aa108f9aa7aa597c257249444e3e958b931d4597c255a27c930f94bd26b90c7978f78e9273dd3e7ca3d6b11)
(br 123
(br 136
(k 7 12 0x8f59aac3f5562e4ab246fd2a6ba8b17a2e50a23c276a51f51f5d548ab60859a3c89a3eab2e5fa9923e15352d668717256a4c47a7c5088759af65f0911e31ca2a5e8f49897a76614f88923d56b518e558ab4a54224c979fd72c3)
(k 7 11 0x1139ca02ad202cb0a9498314a19cd05565a8ab61c1c284ad498a9a768f4f863ab4a16189cb1556fd15a27cab2028f608569729727c314a6ab14144d568f7ec8c8c8c52cec2989090619cc650156855ad4c38385488f5aa4c84847ad6632f6592748c978b325e8fa689f13e8f56c658305))
(br 98
(k 6 8 0x8dc050f25e25dfb130b5838fd978972ae271d16a8490965be4b0a62849390c39cbc55a252a9126b542425e46f165855ad49c95278b0e0f05)
(br 128
(k 7 12 0x2bcc30a94d92f23156598fd445722cc91b2d521264fc45232ad6a0fa4c96a61c444d91e4bc8e967921e8d90f46c2d64f4b8883c57a5491b5aa6c3c55e5ab2e468716a46de22a51b21e8db05f209f609522ade3251325ac6e4695054e1e93a3d6a23d522a4559669528ead78847d74c3035a3e4624e4eb5888b92a428e56c9646f112749ad59611f0f065a1de247c8c5588f4fc9d823c493aac99b0e0f05)
(k 7 13 0xa1549e2950bd50bf441e12618a909b32ca1849554caf65f11132479969392530e0f0514704cae52e0a126d7b0930cb563cbe224e4978b3bc64b131e2fd0795595d78851c7d5593e97bc64a0ce4bcbd3215da0aad6a1dcc761c45131f)))))
(br 99
(br 123
(k 7 11 0x889ac85889a57514459e8f1f644d078585ebf48989da3c7f7dadc679862f4c280b063a4bc9f2acc31870723efb44e22a111567a0e22c9f23e2627ccf3ee0a4145469a61039a3d82cf2264590747d864dd1333df7391073eea230c9a23e2b3108f4f91f6199f018e92f23c559871f0cf99c4c99a3e89bee22ad2225592b09545a132f5b93f4be16b3)
(br 103
(br 125
(k 6 8 0xad3da6c3e56e7e8a188a1c8ea544fe228e85bd1df3131364cd2b5691117ac124a1eca8a3e229cab67f05)
(k 7 10 0x475152132f14a2126b508791cc92a5e5324a6b56c2c15a8f8285696b114542b456a3e5f0979cac42d115a92527210a8f92c2d2a06b23e229ac94499114191eb515a13641ab42e4ba8faec265f1f111568f9063479424d985822223e5428525a9114742847ab4c23e4fac19287ccdc7cd1c50850a0d5a304ad4d836a94ad47cbe122228f08fa0d3e42c9fc75110fb2f47ab56b13))
(br 128
(k 7 11 0x156b32e44dad48582d60e95a3de6ad13659a1c4963e30e0e46d254a4b32364764b1f1825a9e296c1e162125496a8f1872b14b47a7f0779a542dcc33ce5654d3f1e685ccc1e28f56b0c4fd2d47926b583c1493a6e15eb727e8e2549722c9f0b73aa3e1713)
(br 133
(k 7 11 0x2b4498ea798f30da789d56e9505c9b5e72f01c44baf55a5c9ae5e30430e52424c33aa3d2b1f0ab3e96a23d1f5c85317a509ae5e29292a3c2d4ad47ae60a0de1bd1f252922728f9fb0cb54ac1c55835ab52e45856a7eb74786f22d2915a22d6e4faf4ab44c4c1bd2a29329979258289525e6f097bf4de5bca4ab4482e65e304fd22c6f89d048fc2452e0e8f8969fb4997c94eab3)
(k 7 14 0x42479882cfd1e1fa5b4fd84a3e5f2b20a2129b24a4aa865f070c344e22284fd056d7426cc25aaf4f6618bd26c2d5fa5eae5271197c7c1870720ef34aa26142951fc1d449af40895ea6cf6619763e1acbd8387f0e25c93647a4e571111e186a183bcc9b8bd89be65f15)))))
(br 124
(br 103
(k 7 10 0xb723c1dc9779897479095bae44567a97a6611f0b08f50c564a23d6a2849ea3c23d43151370f84cdc6085ca14913064a304bd3149792f9ba849288f97ae6125ac4c2e6226088a9154089bc557222b3747a856efb)
(k 7 11 0x2156624d1e23c89a848999659a1c59af65e1565ec4c0febd97ace1644c8f15f42ace02b70f32acb919737579372049bb0d1e172fb0feb316a428fe49a3d6e2dc2375b4f96eb385847ad459c44c132c478a96594159ade0226f39137478874050b1b3cc79b2d8b0f))
(br 94
(br 103
(k 7 12 0x1154245789a8799ea2d3f51c2c45497c264687a6c849054543cc41cbd5b0940a524447996f1512f56897a5de65bc25724bcc178cac8a9fa848b545539405099b9099492504bc465e99425723f4c125e4da64a378c7c849332d44bd3650c250213699125a4a8cb7948fd1fa488774cabc07bb3ab6124452f4ca5c84add73132128a8f19795a6085c95e4dca5fa137293c47bae622137948932448b97ae56efb)
(br 123
(k 7 11 0xb94b9564fc7c4b9564f86b5bc4c858b94b929212b95b88f9dd570712925eb95bbec526224f92747d564448487e922b988cbc3f9571d1f684ca56e2ad2720f2f27f2985acc1fd0f4991d4a56e20e9b8fb94c74152b77d81cea68759c465ecb)
(br 91
(k 7 12 0x32c152cb1968da13534ae5efb12fa9909958b59fc1c0af4c9acb90fea9a860e21f117d90f06f0ff0935cbd9621e839fd6715226659664151332cb387878d04b51524b95e3fcac878ff531e25acfe0f0125e5067e3c478ae457d4c1ad325acfe0e24b0743c505fa46d832f16145cfd670b)
(k 7 14 0x454f12168a92f7e91542de34123e3f4f197ccc55849cae5e79c248a91f8d91f55a7c2a60215a79c258a25eb33ed2b4de2a1fa44e23470244fd4498a773d93f230fa4c911264b59fc2c888b97884c95a9395cbc3c946f38f91d16a78c146289b316a6ab2223151540884a4d7223e8aa4cc578cbc62909257155cbcc50502789721f58a59c2e0eaf))))
(br 89
(br 133
(br 123
(k 6 9 0x424994fd6d0713f1303f4c13eaae8227d6a2dd0f29697a3c9f4cd242dd29a096a1736707347adc44a7d333f)
(k 7 11 0x133670ab929328904c95c51e4a28f130b9494af2f4ccd63eaf07955875a492f4c92f4fc37a92b50794c89f98275379574114b55e724bdfa146571bd2fa4c951e075a0a4a85081a096aa32655f0712a4f8a09fe0e24b0587842a652912305132244c192a82759790712a59d335d0a344c839ad321025ca8d133ad067eb7))
(k 7 12 0x107089d048fd1ca38ff491093fd4e0eab1471fe1e1563f8a3c947f82c3e021e2898fa7c54c51c461e4265e13f0511e3f8829464a953255067f0714682c3e02b7047bee324ae12149b5a3c3f6932908f26997538894508f7d93224e8f889091f68982d4d3e27e47c9ca9cbc3ec99a9c7411efb9796b9fa57050fb97a569fca56e23b0f49c83a268fcd556f7))
(br 84
(br 123
(k 6 9 0x7d9374a5873f09f40889aa69f2dc424fb348fb39a4d1ead095cbd2e1013bc1d5642cab41c838994266e95cbd1ec511147495cbd1e4a56ecb)
(k 7 11 0x2dc2267757ab432d6e32c569e48757861ab44790b578af15a5aade7f0735c048e8975689b32caf24e43a6e8f8784bd294051f2b3ec82b2d6e4742055e4051ead32c9e8cb469055688f32cb58ecac8e8fb252c35085ac2c20a8ea3d6b0156cfe0e9312b11d97937405e685a3e0e25ead3cc478ee43c3c9ca5210182b0e561b485202ad9a8c38ec1d5ec5))
(br 79
(k 7 10 0x2655e55c7c55982cf0ab23dee0793eaac4cd2593a3d9e1034710244d1ef77d9132368122655c89c9d9e3edee8f1eeab8fab4cb19647a4e879050c12d60b0f8092f2563e05f40ab41154063a3050182d4d5a8f7b8ad3c420b270b6f756a3d9f2b)
(k 6 9 0x9325d870708f49bdc5a880bcd721f69b0f38092eb916a8f56b3c11e9311e7d8fb425427f8a8b523a858083ee5f292e45aa1282a3a8f7b8b922a8f1722151f2511eb50f78ca1e8abed9eb7))))))))
(br 128
(br 98
(br 119
(k 7 13 0x54b0cb314b4147fc84eeab24e2acaf2a4ee24ccf10eaf2a6568f242484a93c60aad10e4b8ca212979584bac55b1b0b10549e34795a1e1613bd1e4f05498af121b0a5c579625aa1e4621c274ee43abc49cee8f7fb2c055cdce64ac5599f374bc844ed56f78e83dceeab2bc871ee8f24299a829791bf424e96bdc51e1321558ab23caf618f116a96aac57a5ac3828186a190c7490c948da66a5cb5ff07)
(br 103
(k 7 10 0x9fc4c9bbec1ad264b8a9214994d8b547cac4a851ad5f226c4da8c26d46855e848536992b44dd36a310ba5a3e95a3d532510b9a8b57c90926d7a2c4bd8f8ad2a4b50eeaf20a9b95bcc25c4ca8c4b8a325e6ead1139f84cc7489a43239ba6d7afd)
(br 87
(k 7 10 0x196799e4b113f1dd46bd12e47946b302754642af4a9929970f077658f326e7da8d7a22a90c94cb7c887090ab490a347cad54725092a8e8e4152121e76cb59bfc90a16213350c3828c38e91c4d5e6cb5494113a28d0a54c94519fe79c257b07)
(br 123
(k 6 8 0x13b5e93b4792759bfc8f8b33f91e1dd8630e0b0703baf447acd5612ebd91bf447c95c54fe13b47ccb9aaa48abe51ef3)
(k 7 10 0x11f57d535591f619218585ab0c42e3ea911f1419fcb616b347c1c1567712ea18389b1430723c975485191f25092ad50ecb7c84d8a3c95f6a32a7070f913284d4d46cb13354e0e975e90703aad4ae37a8c83c144860e9725a4297a25a85132bd8d92d2a6bd83883d1d3b0b5a9c9c909539391a9965a1d66ff)))))
(br 86
(br 130
(br 125
(k 6 10 0xff112360858d91ec79fb3c63863c967e16f3b90bfc4468a31e42ef0b795bdc4796e4d52113b4e98e51dff2546d3f27)
(br 89
(k 5 8 0x10b1537fa164fad431d564fd4747447d4dfe3c56e214f149d3f25)
(br 71
(k 7 11 0x33c4ce7ec712542c92bcc308d6b71329296a939f92d2664967ef312d11d358e6b59fadc9aa92c363c1c41cf749849aa56e47454c959e12549c3c2fa4acf3dd3e24d071270f61cac444516229f4756a999332972d127273c5862a434b048ebc44acb64aef)
(k 7 12 0x3dc95a4acf3fc63869999322bd6a256af61c1c4f89f2dd6a6190f33e260b15b93f0f1215b93eff658ff1fc63ad4c383cc41e73f639ee1533ba369f2de1e678c743ccf8985bc3c49642ff21e7fa7d96196af10a549e2bd1494b5fe2f431a7f2d3f9652d55ec7839335ac49e8a30e5b111564cdfe24d87070bd96a4228e7b0fe3baacc324c9f78c95de7d))))
(br 142
(br 103
(k 7 11 0x1ac77bdc9517a6391b95a3e10b1b77c240f747cac47c7d3e47c95a2688a3d5225495a268fa3d8e27c931ee8f77ad44fc4dd1f2b5483f4859baf4a95186b0731a50a8f16a549454fd0b1f4ac948d9475b9ee24aa916e57af4ef9b89ac7c1de8f2b07b5796e47cdd8efb)
(br 119
(k 7 10 0x276fb2364edf69ac847da3e2653b2f4fe236fb27661a3d2695055b1c33aae93a7d0a32c85255e228455c252eb111e0739dd149723d262774528ea9a764ee8afd23d3e5347da3e50a658611f3b91eb513b47bf42848fadc1d56f7)
(br 99
(k 7 12 0x61cac559ff0715e7fbec4ae8a2be55d256a92c7c479f62ae3e3fcc32f4d62f4fe952562367f2be6e49cff7d8509fcc34260f211324fd6e55847c7d3f1313e30c4fd1eb70838f899a5661479f69fa691f4443fa847f9dd322cd561f68b27d7af71fe618fb41d6e4f83ecfeb71f69fa690713745acc83c7d56b1)
(k 7 12 0x1131665ea8c1268f4aa4258adc8491b42cc3578ab30d1e23c9fa42a91093facc42a12bd5bc1c9295e5ba0e4f4b1599534fc459f692a8c27c8f98cfe955e8b33ec93b2c61a130790bfc166ab8f88f9f683a54b316624e6e55af4fe32c8a96a5596eb37f87f96ea916e1a556b34787744c15b9aaacff3b93b3fd071f1533bbec7f91347d56b313b9aa56153330e6990beb59fa3d3ef7))))
(br 146
(br 74
(k 6 9 0x33c43ccf47cacef19e4f8c327d8f1f16e6392b23d1f67bcc19ec7478c759a0e24e9f11ec78fc2c51d45639070d2b33ee7e23f450ff09778f11667dcecbd09f5968ea6c7e42ff)
(br 81
(k 6 9 0x49aa40ae46c85fe2467f9847fa157aaf041984859b952cf09097aff59849e7ea3bfdf648ca390b48c8faba4f351477fc863e9f)
(k 7 12 0x2f40fab72bd522a57aff07dcfc8f54b3c47956778af638425df4b49d3e1acfb18c5b9d448d0b3cd8e42c83bcd5e3bd1f4fd2d527905e9d51623f1523ef13f88fb1c8fa7d3a26c5ba2d5251c5796554cfcd617d4fcec27e77650455f659a7d5e51d968fd34f23fcaf15e54b3c3e8d650b1de62bc3ba4e9f31c52d8f070af3aace1721)))
(br 138
(k 7 13 0xcb23d1f46c7b8c78fbf47d8fb2c4f78f90f46e5633c23e1e83cf4a33dd523dc7b962b720e8f9627baad661467bae57a3ecf763c441ad0908f67c9c2346947bde5623d2b11ec7838999872108d4c96a61cae3ef31321169f11641e127dd4d7a266fb24e99c1c3dd86aec7d8e47d071f63ee763ed1f99d3642ff)
(br 126
(k 7 10 0x12b47c83831e833f899079092d187218fc2c679ee4adde525458fc444dd1f6384591e61bddde1df414283dd1e8fb1c7bbbd6b2325642e4209f23d8f0b11e7db3e2608f9bb1c89bdcef9184f986f704fc8cf37b89f51d745656a31df6850b93bc9f99a5e3f35)
(k 7 12 0xc7099c1d1f79c8423e4fb1e66c10f390a4689c242270918ec1212559a93f19f1307d1ae6684bdca34288790b2cdfe8b21618dfe79c252a0ff59a8c31e1631d9f13027cfa4ed2354d1eef31e2279bdc8d88f27ccf858771cc67a15fe47c8f79a556b2d))))))
(br 94
(br 101
(k 7 12 0x1091e25cbcc47d2679bdc89884a5e0e414f73f9133dc4ec161eb709d8291b87a7c4152e15254d6af71525a9e3054993349493becf14f893c451b182789254e96b2343bbc276a33f8a11152772590a3415d324952d4f531519375324a8abe50e52492a0a7bcec5083fd4d3b3d5b832a8c24f3b13a309534792c8421eb621cff3d1253ecee262c1449253fc153eff)
(br 89
(br 91
(k 6 8 0x87a0e6f21622b377fc243f9eefd1fe8292af1212132871fe93a8e4a828ff3c52ac11fe87a4e1fcf795843d72a327cee1dc6b1bc2564a849fe0e4b4690faab1cc1862a7eae51285)
(k 7 9 0x43c88a36ef1de449e29f11b778b516ac13f5ee10a871fc42a129783aac28d5e4fc2c7b82350f3d8d9154142be432520b1b4c85ac445a85ca127742c954610e954744850f25113056084b51542c944f6a70909e95d5343ad60eff))
(br 92
(br 126
(k 5 7 0x33c678f342e3e6b10b5796e26c9767c4c4d8ee83a8c949374ae2af7)
(k 7 12 0xd6b720ea30c70d6b7132cf899132dd077b91f41d46850c73bc998d90b83a5451878c2e0e31ccf79cd477a36838889e68396f33264fb4e899c1de3051530994db1d2b8d895c7de61ef1f1eefb888994448fbccff83c544d8d6518a38a85ba550523e83a8c2dd2a51c542bd470942851c7c51cdd070f685a4282b1c45521838ff7dadd3b25))
(k 7 12 0xc7089638c17fa7c8a95218f2560b3c27443b1e4a3fcc78aadc678b588a0e6090746c2d65b11246fd0aed6483d2cc221283d2d0a20f4b54c950e2a448cf7110ff31e4a359f6c10852a64a27f1d5ac1e0a246fd0c293a1242507a5c94f75090904f92f1d9ec6c4756b070ff3c51b4fb052aef))))
(br 90
(br 101
(k 6 10 0x3ebdc1f61e3dd1eb72cc11f055b843e768f7b810f47519ef2d1254b5465890e7bcedfef909d11e185274ec8d0e24ef72c4f91ef1d111a2a8e41d3349ea7054988ec14b11479294796a1dfeef)
(br 89
(k 7 9 0x2228dbbc41488a1dde4451f6384392747c45eeab023cfaab88a7c558b91f4ea4f8839bc8f639250a32bc7d3731c4cc1d5f0b0f996a0a10e850ae85a3c2ba16a39e82bcae43a8c21d1e2550a51cf50544896847d6e4e8fc45eeff)
(br 92
(k 6 10 0xcf077519ee57889a3caf67be410a2ad1ef7093a3d870588861c160e3dc19e6b9e9ef117ebbcae94b1254795e88c1457a23154e91b2271118624c428e6a5a3e17079689b44c49bddfac7)
(k 7 10 0x2132d4748f8d64149d93b93c75262472d47caba7e24e4f1d67a3c4f88f27dfe23c9f82847b0c4ea7e4ac125a21439867cf50a4ca4e3b1b18655847c75270713e46d5646df227c83a3eab8892d10e63c4496c6c4450efd9191d12b2d7f8aba3cc113f1125a24d2d8ec1e0a9b))))
(br 126
(k 7 9 0x32ccf09765a7c4dd6e4953525c9191f9ac5492a265888fa64fb7ba1572c716e20e285eeab226839eeb74291f26a8fbde2206f44cfc4498f1f1322be4a0fa37d04a5c950b0785acc47d7212eb18e858a4c9f23ec388878a6c9713678abc61ae64630c559631d0b94b98692c8d3a48d072cc91ae491956599235ccf48ea123e96648d72f70b3156a18e88dbee2226a7d91ac50aef)
(br 130
(br 78
(k 7 10 0x8f11e48cf711162578a9c955661c1c2c4ab4db041870708530e56b74a8f711e899f6b77c8f32dcc316f13222fb10b30e5b07638c308f61c1ddeb90b3addfe1ee8f20e28e777fabc3e88f95add521f52112b3ea4b0f24aff4f83ecee9f12e4edfe5dd0e24a999f4fb4fabc499333ec8b3dae443a4e0fa870fa9f999277dac5decb)
(k 6 9 0x3c446cb79592530c92a160f2d0c11e32596895add1b0c743cff96c9492c1d0ab31e210af155849a3d52145a6a152d60861cb60eef))
(k 6 10 0x8f2bcc7043a15f21ee7f23d8eb716e2dc2de9aff23ef34a82551eff3dc4aa267daddf22dc46e3e83bfc92c8c839ef1111e3dc8f83bcd8eb90b77f841de67fabc3dd1eb75491147d0f3fd3ecb)))))))
(br 126
(br 98
(br 119
(br 75
(br 139
(k 7 11 0x5848322697a843b8a6af1217cae43c5261e341474c6ad0d629ac40819c94d624ac9d2e4f197c7c2e4ce274a4ae4ab2992b65bdc32e96909074ae5e41d2b47d632904510255d04f9236338a6b1578672b456ce5261ad2f10242557413e4409f2b142881103413e5973d)
(k 7 13 0x4ac2865224c771fea190a64484ff2430520f293d82727b24d5af14865e15e49943214a56246d137c8b1485618eccc2c521042bfcfb3d8da263fcab20eb144cf78ed0489a368f92b47e76214a12f41ccb995a7a9397890ab4b167850c1c4866e14341838859e974509cdff09))
(br 120
(k 6 9 0x15e33d1e4999c9ea1c15e8791c4c928cb9582be7a2964a8791a270512f9281dd272161857c8490c95ff0716621c588b18f877a3a449d578872529d558ad20e559622c55b3910a33a252717)
(br 66
(k 7 12 0x873dc30c938b90794894a2e7ccf4f7b0a04a496645c94a1d1357a440576727ca92778ebdd56077a4bdd86a1142569662468b90e9144d5e41d3d44c41e3a8b91391bdd57411020a18ba06724f43fe826d8488ba24578cb43cac7d98649cf461c1e524ac8ba4df2b1)
(br 57
(k 6 9 0x95a46156871dcf790c1492890bfe6e4f65e077abb0e57090ce3e47cddd0f1b2522861247682142ab24e4307)
(br 48
(k 6 8 0x10e47d1ec307ba1e2e21dfeb311646c50c1cfe14d0e47d231ec5324a90c1cee1f361284899237bd051eab)
(k 7 11 0x43acc21c993c890c1cfeab282489428f15e2be522ccaf121284b18ba4d720c357a4461a851e20e7ba27410793b90749c84b10fe45a85573915620465d04a147893156a114265a2c2528724d6224e42af252504b122e94a5ea184893286426d2d6ba102ab17241d1f19656c5d0241c65c5d62930ab408ab2e642991175585c95665c5d16242c357a86724f))))))
(br 124
(k 7 11 0xa393b4dd4790859a1c42830a94a143c5e7aff25619ca39b885205964acb332c918a197a3dee16a578ab47d6cf72765792f2c4f742acc4f62e9d9170877bad66ecb7f847ae4b52bcb167c6455837a1437a5d72216a3a14f1518ab25c282a155a3dee13a4bd3745d2e26d02af0854daf59f13)
(br 94
(br 131
(k 7 10 0xab097c84a5c25fe8721245e8224b2110245d13418a882d4d2f42c24ce240837ae523179c84a5412e8a50be930a691126b99cc5c94a82fb78abc4bcff15590c2e66a08ab3fe1226697c849b9972916f3f82fd84a18ea16204f12e65f39242978be2ae2665d062e97)
(k 7 11 0x1224290b78a8c4bd0e174892b95125e8949bec2464a7d85ccbc48a8e2e25eb984826d732f3ede224c8bc2e431f121a98a322a7889b12f4d9744ca252f218fbfc55966425174ba264bdf6f724225f171dd2615b21242774b9090ca56c5d4612e8ba8c3da5f214d91728c408ad9086b8ba5c909514862e9b898a52b49b8931272f8babc8e937948538b88b95c8797a6df6cf))
(br 89
(br 127
(k 6 8 0x10f174dc8ba764ec42cbece4ec4389757cbeb615e32e435b19642bde6f1927a9b892bc67e2bc9bb2e430727622ea33de920912babcafab69da5e431f)
(k 7 12 0x2d46f0852945ca5ce22e4a514a1bd13151125ca5e4244c63094ce4ae874891f32c43a149b21619d2f32e3e974088715d1347d0b78c5c9783fa14cb162a5c7c10222ce5224b88125eb93c4de09140cbd0eaf8b85cc7c8f12eaf85c1c47e3a978b92ae2e41e16f7))
(k 7 14 0x3eccb33c899f616a58bed9e197073dc8395741e3e44d1f13650997075c84dc7c47d0a50926299370758a5c978ab20c9b8f834a5e937d842a6c9789b3c19e6e19c4dcbc26e5e4649b58bce3e19c24e6f1b13d49838cf442d24d6419372f7d8429ac78a0c9b899395042a36d4f6833744cb90b1498ee359c60e2de5088f9bd373916a37a149765abd0317)))))
(br 119
(br 123
(br 92
(k 7 10 0x12f8cb3c4f51935b0c42acc284eeab0be1324450b2f23e9e9538c99cd64443ec5d9693111499233e55644c91a5e7cc6491a5f1167a3c284b133a5e13b176592324697c4484881284598a6b18b897c24978a71788d150a4f48ccbccb23d4a19f334ad2316610af92c4a665c5c49cbe0a97)
(br 86
(k 7 10 0x13730c748ba0b390cb52a0b2125a9a83ee8b3b2bf358fc4428b1740860c5e129092309327cfa9d041ced3e48d9e8f0da14e3e5991eab88cf490863c860a0eaa1157218b827d6a61c7c63cbc10a4ba768b1788d2454d566792f8887d12f1f284446ba8f9182ae9254e7ab52944999e2c53e32d2f458b8909f42a6774993efb2cc6092f88a3e0b19)
(k 7 12 0x4f9561974b10a25d97538bacc5a8ab27c65a94292889632f439564bd3e8559c645157a45c8ea2eab428ab30d4510e4f88ea5291a2e7723d5617c7d1863ed156285129a588f9f88f2ac47b1e822468b9b4f9a2a9632a1)))
(br 103
(br 86
(k 7 11 0x44d054f489c7c8ea0afb13d22f393c91327b174660a81047c1612c107da15364f91e45d094b91748c8b92e63cbe0a273131559ca971f1474f91e2648f6391f4bcbc3d87d26b092953f3d3cc443f8ee4bc7b3993e498695552e13c4d93e7926a52a5e3e13f4f6229b24df72102bc7d364451f22e7da153e09c94e2e84c7d2eb1)
(k 7 11 0x1a49291e20b253eaac8cac448982bd2222963227488a951e29435b1c7709935c5d261dc3b9f43ba3d5645d2d1231f1e29d1177889988a2618efb82af4458ae252fb22d8ea50be1173d415133b889a6494bed8e45c45cfb88cbc63a2f132ba153617b1f1f48f8931dd3a5ecd505242a487d8c9265ea945891b45e921372f2c63e4cc7cd5499d262622c2c4d6204b129c5c58a73099ea152eb9))
(br 88
(br 86
(k 7 11 0xff30cea55a0b4714265c1c444a1a385992655c467a22455ce63f1723e55ccb07d7899e8e2853b1f60ce853c6ab4728a529619ac7c19e0a3fd4a1fe672945f42cf62e9f222509568fb1c429262424e9fea199890a72ff0b93c4ce18c42aaca7174263e97)
(br 92
(k 7 10 0x4a465c5c41c6749a2e45de248c8f927174bcd412365cd5e24152e9d08fc8529b68939e88b24d8e47c930f6a14ba942ce2e83855927093ec3e8a61ad271757895c451f18729638948ff8fc2424e2222c6dab9395988b55cb328652167192252f8fc5c449422991748c94a251935ccd2e85)
(k 7 10 0x2947f956b509742acc27c4f5296a27c9495d0a13e8578b2c5a93a578594a62225e3e12e41a0e9488ba7e3e855988fa7aff2d42b89323e9f38a149d65c6425cc7528610fa61c7c30d03334284e92e7518e45cc34ce3283a16aaa1)))
(br 78
(k 7 11 0x4648723c56a7c5c94223c8715a9f8cdbc50a140932cab4b39963e8b2b9909194854297092c744783bd24fb055692144c2166b170ee126594b91f055cbc4578af47878abc8f3ed12187111868f18e4862efb5c8c34844292f2f50ca42b53e13f4b484ee14988a5292d2d2163861a84638c7618448ee4fd5c4fcbe2f11428b915a5cbec15d5e5591d56c945c92f27d5b17788ff25e65c5d2f1f)
(k 7 10 0x1254a4f146427e5e27df65ac44486665aa4aff1962bca2a5d1a15af10f2cb4f89727e5f1711e113177d9562f4cb5292f46c52a5f1723c8bbed72186a524abd07f31c9752c85422d4c30ce65c5c5085eae45ca5c5ab1e2278cbc22f555c8b932d4a1971756c863e93)))))
(br 101
(br 123
(k 5 7 0x59a0e7f079c65f28f1e620446ae62f1f05abe42d50eb347ca9c5e32ff)
(br 143
(k 6 10 0x2d4852742d4859ea32b1172972f44b9feb328e4b93d0af217f889232b109e99d7da59119d856a7b7148d3b58bfc448898c94b10ab11e47d56a762e9f)
(k 7 10 0x1664e8b90fb9ea328158abc4482b9f6ad10b195887d4944f4ad8abec309f7194ea7c0a194af56e0b521562af8bc1c22e9dd9d37042a85f33d2ce15f4713e9d8b8bd2745e9fe6f218a87c967372742d5f2598a99ad298bac6320a19eac421c7fa9821c7f9ed4d62b31258aaf60eff)))
(br 125
(br 92
(k 7 11 0x41cf71059792f25ef759817c9d226527bcbd7ab71ee61b1c8a889274b18f8b14a51525e4be528aaf52622482a429d1424595eb163897a4b29126102ad234893fc556e0b0a8e3e16685a49fc3f88ca930597addef1716e24c9b05f49a2e2e2b49091a2b65f170bef70938babc1e29d329114489356adc16b9794e2e9b5e89d1154eabc5293a589179ba2c88a3c47e42486521ee220f73f82a6d8ecf)
(br 86
(k 7 10 0x1070b197adc243378a858a22c38fb1c9d97a4660a2744fa3cc788bdc4f53e31c41a4a9f1534ee4a9babe2a102931064db1c24af19789d14af151a7e3e27cc713e63a0c4d4a2ce53f137bc5c82a7a47d619c9458c9473dc9da3e2751b88c5d3e23622aaf9bc8497897d5637115e91f304b14850517a9da3f171064853551d3f89c458ecf)
(k 7 11 0x8ba9414a7f8b8146f14fc5e3e89063c7e32b123e8882153e8fc5c54d0b2f8cbdc5ba0e2c58e04bcfe4facd0a4557b497b85eadc8fb1c2532f598734557a63bde221252165eb7102af09f31d4ab10c74fc7c589495b8c727a81579254f4b14fc542dd0a31c9f5284096e8513ea59e8b70fe4393e5ba14bda4bde2ea1)))
(br 131
(br 89
(br 133
(k 7 12 0x2145a9dc294deaf16a2be2e08d3f95f172d44865e99aa84491f25e559d52f172d44b91e578ab3ba6692ad156295554c83f957558ba843de9210a6f0853795e8922a8286f4294a7f8b96ab90a3244a13fa5e2643fa858e071486a6ab9bd5e15f352ae97d251f25)
(k 7 12 0x12e97c5c9791f0deaf8b92f1378ca5f537f85688d5c92f2351d50c5c2955e5e9424bd537fc94ff151090389125c9fe7a4f6af1702aa5cb98bc7d0a1537fc247f93d3f8978fc5d42b1050c7556525054bd6ef7))
(br 92
(k 7 11 0x7d292a112e25e2a5ac7c85a5e242972bc933dcfa3dc4bd86545714be4b0b4782c62b1714961a2e24e4b0b5092f16a4cc2c24c9aac50624d37178fb1c455e226a8ac5c52e43258f87b9fc99a2f1513a3fc9542bd)
(k 7 12 0xd649943491498a8f18fabc1866b57835c5ca4c75422c4a4bfc359064dc5e3e25c61956a11494852547cf27723c5a98692925828978b9ae164bc61d25eec708bc85123fca4c5c7fc944d8b735a662a50492c7c51a847884be82b73087fa5caf4c9ae16265eebd)))
(k 7 11 0x216bd25e5583595c6f858429257895d3a2148158c5c598929ad7a057a24ee4bcaf35c2c57966b18badc4e88fc5d6212e6b27e8f9dc8f85b1c12f178f87cc2d1ef70af25c9bb386b5b88312f4183490b1735a5c929329b29292a1288a3d8e1dcb70594bece8b8593b897c5cd697212928534be2e9b5e89e8ee9711142a6c244854d842c5d2e6b15e1dd2e7d16a88a3df2cf))))))
(br 130
(br 119
(br 98
(br 101
(k 6 11 0x95a2f090b0ad6728108bc256613a930ee439ee93a3d6a2127b24c3dd1e949fe6f54cc424cff5a8ff84ac44995e24c9d5c8a909721e5e9d948a3abdff21037aa4b12b666848af0de49aa449ab64af1)
(k 7 11 0xff33cc325a9c92b4be1293d845a953311334f50e938af3bbc4618909dd564ac5c96b612c29887924566bd97a642a623ab5b0a04b19c8ff9091730d0910949cbc3b95e45d272578ab415661cc65a0c35797a91055c5cc3578ab5eaa45595e23d26b59c8ab1565ca4c4968eaf908559261263dd1d5f2516299c5c2c4a92b52657b0de307))
(br 103
(k 7 13 0x24e3a951f49d2ac49a5ab507d5496221cc727c7b5e94912eb109d4992e25cc74dcbc4e89d2d65e8f1ed73110894e8439fe4e98f255e92d098a74f14faf52ac11118b8852764a84890c5cb52aa4467b09093848612a49d90c94b22a4b12aa9e93d25e9d2a68a96a4a13a9f5a84bc4d2f4ae13113e8b542484b044987d4f92b84a4b11478bd24a8ba562ab4597c45f6ad)
(br 123
(br 86
(k 6 10 0x4842128f4fd844089f23d82306120a58bcb44992e2753e27d1f2f48e233d117429521f442ce49184f9e62f45888cb18e7d22eb390d244995630cab6388baad2e182ab24d1e134a523d3f19)
(k 7 12 0x27cab88a240fa4fcbd1788c644454a276622cc60a3cb522e9d8cb2c9c8b52059622eb330c84a7d8224c9db0455d2d61c1c21d6623d6a27562cb9889f2ac83a4c2750e3051e16a8110e9d8bb2e329508f49807f61a768a9cd249787761a648f888ab30e0e2425a91107f97c853a58a4d96b9))
(br 88
(k 7 12 0x2cc31c9712e7b4eae41c5264289ca162e255865ac1c599122629d1574fcf52ac10958e8f12e478973473e83e88784a14a93043ea12f11823fcb984a947fad67a0fb4a8fa9f24e42893cc52a4ce32874eb2c3c64e84a2e11184a73173f93924d094b9213c5392429c86778a7c8ba5e9598e0fb3d4fc249cbee8e524970fb149789f53e851724e841eaaa491de29312624ef14fb2e66ad)
(k 7 11 0x32d0720e20ec78eaa44760eab19683884a42b9978cb8e8c741d86a509cd1e4a97a0e4a9093ed072132f5c8b92a596bd18210ec16583ecf6af2acc3448cb49465986c14a83dc444865e993ec88a0ec35c84c4f147c9430e622bcb9908b978c1c1dd270eea925e4230c2cae44b8ee0ef254f9f5e2ad0b99883dae64202ca7cfaad0f6b978b2c21c9f658cb4484c64eb513661996a94a86956b06669d)))))
(br 101
(br 123
(k 6 10 0x59cbd3325e5bad4484fe09d8b97a4a5668709d2e62eb79792f47bec5993a2e44e972c5252b34b82cd0ab92756e08b7c82e6bab5426562dd672f47814a8723d672f0b3a9c5dff19)
(br 98
(k 6 9 0x78837aa643339785ccbe2f0707892990aa4f38384652e810814bae49d8babc3ed255e85e8a52656658a1e422044566258a1e2eff)
(br 88
(k 7 13 0x9ea55191093edfe4f4ad15a9d09c93945663475684ea4e7afb1fe4ec662e9f0fb8babc21e957c8ad2629d2e62e16a4ecbcff2d65c9fe4ea67178c8f94845cac327242ff13d49a8f177dadc59a2e5789d2568ba556f07)
(k 7 10 0x8e87da572f5eadc54897add7b071722dd162f56a41cb7928b714990bfdf6257271195789098255e63194fc5c2dcfe0f6a957c1e669d12f5b822498a753f1727a4c55a22f1148427e2f3144bfdf64852709d90bfe3225c95a2eb703dab55e0f649ab4955baa41732f45d2e5244ecc43dae56ebd043bfea62d65e3face0f15))))
(br 125
(br 98
(k 5 9 0x13251af43b97af733c13b51485154e490ab62e45454ce42764a5cc860eaf)
(br 86
(k 7 12 0xaf27c90adc4855e27e22c711107f20e229f2be2e2228f186af839332f5310a9cc62f112629395599a77217fc5422b118b87f45c49c856e2227f2229f63ac45b92118f3b18f113f8b747890a0c3b895c251f3b2f43889d26a8f31d07114fbdc172f7958f79089fb1c9cc5c92c855e09f63b0451e4a4f55197c242de5e92c857a0ee9b0e29323c1729397af423dee46e2e9f0fe4193e1ed3624b3f47b1e22cf)
(k 7 11 0x11b4453f1723651e22ff41c41d2a7f22210eff1293fadc41d2ac742ac45ba5e4be225ebdc678b718e5bb3c4656e83a22f73e84799e5ba54678855ba2c428ff2569490799adccf5788f19e850f647a62aac5622c74e88ac1cc712624e7b4bd3ab71094856ef709318e7b888930f69d5bb3d7ab9)))
(br 131
(br 98
(k 7 13 0x5596a7712f1722e3fcf19296ab30b5216a947a4c4d8e2484f112242de317122b5599132529c9c4136ff2ac3ce7e97aa68f276a2908ad0d29d28e5d78c9552af0952e6424c44bbc43f95f679982e52339085d857242cbf2115a389312e84bc2e72f18b82e523390a957c864abd)
(br 89
(k 6 13 0x4bc578952e4ff17034d4d2f57ad42ad6af716a08f9296e3ace498c54f14292f22e23d6b3f9681756e929fd7a22444ad55f0b0ea5b85690b51d721727f3fe7a8596a22b1)
(br 92
(k 7 12 0xb50b73e82c62e2c49d61a5c4ad26b798822b314eb0d1e9504c9fc78a4cb110b30d1ea513149ad65a0ff0b2c4f7568930b19695e3c5214b5270b3dcfa4b4b144442e5a8acc44ccf73e933454f798c853ac722a1327f788266167f0de4ca4c429324b90b1ed6e9d988578be93272909e27f3dcfabd)
(k 7 12 0x770216930b2c4be931498aa163eabc4b8b50eec35b8c347a5418646cf12fa4d6e0b788a749296a93478930c323847c94ba9d57aa45b8b78b8af4c8b7242af0be1f4fe1f55ef1859eebd0af3498290a2216e8b9fc928d641bfe625884b9064d91f3311e99262b5095359062933147b0e2a17c359fc35abc928b535949619250c278d24f68f858a492f3d9115ba3deec7))))
(k 7 11 0xa92d4934795acf22eaf1fe57acc217175790b6384fe5a45d5a2bd7b0b0b34295eb1035cbd8e25e6b5e88f2bd257c8778ba756e2dc2bc775696f1716a4ebe44d96e16b2d2229d4783ba5c97a6c5251197a3d5ac710a2149d2455e44484ab52e13a775baf59e08ba8d7acf19e3c4ad8babd8b13)))))
(br 120
(br 98
(br 131
(br 139
(k 7 11 0x16658cb4bd17a42cb130c5ec250a5445c92a4dc98d4cbebd8a82151a215627f112ff162214714ac7c4a9615557b2f96a5c4997a2944bacca3aacad96bbc2f546428a8cdc5b502898a85ccd48991351af481087599028996890d1c224de43aa651c37c7c519fd1ab30872eaa64aaf)
(k 6 10 0x2bd532516527a98c56a6bd12d3b97a5782be7afb658a3b2c21c9154abe4b211538490918733968b32ac43b2c90abe4aef057cf535548ab5993325aaf5ec2c27f254d5524257af3))
(br 119
(k 6 9 0x45c49626f90fe49424a8f9390e1f52f3d8dbfc7fa5e494588adaa6857fcf63615325047aa4959ebfd9646d2545d5b09)
(k 7 13 0x3b86f59a130b0b34254679885ab62611a3b97aa32b5f7170234919092a87598a32cca90fa9e94746abc237474dd66877c89ec948d99692c845054679c5e3e01dc857cd1ca99292f5ea8c5e83e44f4fe958ad1d66cb22a2cca913b51c5e4aaf7dbfc928774e616146bd8488babc9b9158ba6df6cf)))
(br 86
(br 138
(br 131
(k 7 10 0x4ac4bd3224d6e3cd1e4ad5ea914954dfe85acc8493224d6e24d5e2a7092ce5ba62993faf45888f2bde623caf85858c9c47cbd90ccc7d9334b7f85e98447a6447b0e5ec7131978935b9334bc58c7d8e524978a559c444a855d2d8f1f24caca920ae97d6423a96aabd3f92f1fc59a255f17)
(k 6 10 0x9f2b679ade43257fb2c638c788865a224dd2718f3b1414ed8e4fc7e4b217f82c6227f222444feb70fe4192a9884492628cff111471f92a7c95a6e1063f9743fa3e9f92abe2efb))
(k 7 13 0x5050920f1707d2643ac5e0f0b057c5c2de428ba7425f1f8b9175b91f63ac5f627b0923e9d1178f84acf4559559dc7e1245c4ee8e8b9fcc77dac5df1d1fe2a60e0eeff7788b88bbed2659abc27642485f654489a42a58a55184797a249d8ba7c276ff13f177d9174be0ec721251d2f888931129f13f2f8b8950b3ac6794f87b57c852f2429d7fbbe3f25))
(k 7 12 0x898934abbc22e7fa264a07f8b8897fc960e18e67bec598b323d8f07046d2acf2227c9118baddf683a757227c4f9255ba544aae5971519e599962131512f7da0e09f7da75fecb060c5cfb4e8fb4267aef4a841e5aef2dc265fe4444cde68b88babd3b079ac7c5b95e1f49912b17049d9e5e6389957cd60f0b2124bd3d88897c45f6cf0b7898cf7d82f95e5ba744bc8e65a4c4c49a32e7a2652a7f83c5572bd)))
(br 98
(br 101
(k 7 10 0x22a9e95c9ea2ab923206fa2aa5219ea0479c3c152f345e32f71474993d2368725625c879ecbe12127333dd250af4084b927095c88154cf62eef10a3dd528b91d5a884cbd2112f2548f84cf5de26eaf22a877d854d149ec242951a18c8750c540f2a52be2a54c864aff)
(br 121
(k 3 5 0x25650a3caf26ecf)
(k 7 11 0x1423b92a5755259bfc898ff4bd3b4c4a184bbc578126b18babc50962cf7d85592e495094c536cf898970978eac425d9f137788acbc2572f84bbc558a167c4d1f1b085aea2e6194d4756a33e3642ca2a2a27642af0a927542cf928f711d42bfc4296aaf5982ad425ebdc5a925425424957acf246a388942525679254e62eaf8983f8a945509a3c949792f24b377f93913a9ccf49285724e6f158babdf6a3)))
(br 119
(k 6 10 0x11765ac4f724a609622e4c123a92a228f678b90a9cb6328f3048ca3acb7bad42272560898a269b0859e92f1ee4a509731112a1133da5e8dc9536c167859cf4c10a52ce7a5cb2deebd)
(br 101
(k 6 12 0x2dc7dbfc4652d5bad45e8af15f258b85ba3cb98784492b3d14221c2cd0e27e2eaf222b509b1e642bd44c9443843ac56b197fc545b91e3fc79a3c978b37f92f11d9b92d21e5eff25af347ad632f7)
(br 125
(k 7 11 0x3fc5cadc50ac488a3a2dc9515d2a43ba756e60c944250a244852756eb95eb3c2c50a11b7fa2e895787fa26225b8ff2dd7a0b14e97a8cc6c2c53a5e843bfd179ec4423d8e10b3d2f45191e9d7f8bd67c944f50a4669a888850d6c7928c75eadd421fe67c6c8bc4424258cae9a9292b8884e92a895eadd7315)
(k 6 8 0x42cf711ecf03babe167b99ebd18e5b99e0b74ea3ccf5094d0b7a6a4a9d578a311233d2f35add7b15))))))))))
(br 98
(br 124
(br 121
(br 95
(br 122
(k 6 8 0x3066a132a99890d91c3c4568e2d4a913a634390f46509456ce63cbc205864c894a46a184863a1c53a0440a656a204a513a8ea65822f443b0c5a90991a655337)
(k 7 12 0x1432b43c7884565687508b15784ca4aa163cbc29cc31fa993b95d3c44c8a752bf5433716a9298e33c8729e1e083496e73b0cf5097b2b7b92b294102c153986770a5928a57e8c324af114efd27b092e982a105d1e254a8e1261af66f0d1320accdd474fe4a4fe3aa15a81dd9ea726a8ea658217a2372567cfc264ee30d4220d7b371425e8bd91bdd523de2b01))
(br 101
(k 6 8 0x10f0d58abc1833d4144da32b153c3c8b8a529a8e8a6d6e2b191154254af597b1c5284ad627f4d90f53895c544dd522056b1d1fa4be2a2335154a951ef7)
(br 149
(k 7 11 0x435425e88553bdc436ce0aeb14d87892ac33b8409e2954f48cac54eaf17221ac122a815a89d0f24e8cea1619471e287578f11e284986a109942526a90a93c61aa3abcee1ea4fd3749cf750ad44367e4366e93aa51e51d3721af71524554278c95094d81e6af0d23a86d6486cf43d62b4723a564b18a8f582c9d4ecf)
(br 155
(br 103
(k 7 11 0x4951b4744795917354bdcee2b27ba3d12564f74d91d9ec342054e1824ca9ca93b85d21a21ca723ebab530486bc54213ab92a43058e2784095d50b1d1eb529aaca7aa749c644257213284b054652d2f2b2a31424760240a3d6a5645090260cf54ef5)
(k 7 12 0x86cfd0f13617a9b869fc48c81285568f05acfd40a167a23dee4f42c56a5482a5635d1ee9890258d150a2ac21d0a812949ea4d83191863051d9ebd61ea71324656253824d3a1732f3ddfb1914214b7ea86327aa951ec7))
(k 3 4 0x266f70a3cc5eb0f)))))
(br 101
(br 94
(k 7 11 0x23b0d43e2e97bdc3dcfe23a9b44c54bd65ec708b9bd4640498c5c47501919ed2e14a3998f152561962efd16250a570912b50bc50e47484cad1b43c4ae2a87d1c476120a13f92f2b8acbc284b1454f212b84a852e4286f28a7754c5d26ef131404f151850c94fe4ed2f25e9b6381864a4edf71522e7d9212864b474050eff)
(br 88
(br 127
(k 6 8 0x4748ed1cf728e1124d95e6e1be2eaf132225195790122f1949b1c8aa2e45dfa1fb173ee8e4552346e0287)
(k 7 11 0x8123a95c344a4529370d8b9472322765f86c5d270f04d90d13681539bc21b3940a1e2eaf0818b886c5d2f43bdc23287579ee0fb44a32af8b88ec665ec7045b1e468b88acbc95d1cc749832c5c909e24f4fd8b8534cb3722f3d8ad1c97a36918499947ea7a818bce5010938b90945cca4090978cad0eef))
(k 7 12 0x10eaf1097a939899138ecbc2568f4665ef718e23ac70f22570d60a9cde22a7e95cc72a421d8ea113d14e4bcad197ea055f170658b87ec8c609527ec5c57c568e424fd24226e1ea6517b0aa63a12f1722a7e9828712e25d529395bbc102a78b845cf260a9d270f2121df3745e2a1fa9ec5cfb2362862b25a388f8784f542af11ec10c18caa63aff)))
(br 126
(br 119
(br 149
(k 7 10 0x10ea710ea10f12050eaf09943829c8d2e57af42362fcce47a1d420ce8722e525414ca5d7a25c8bbc55ea508296357848f14568e0f18293d20ab93c562678b82c6135797a4c10aa7ab8b90b18bbc42fd4258893828812c441526f18bd5cce454abc151ec3)
(br 142
(k 5 7 0x2c44092f2e6f744d426524240942770972bd6230d42bf)
(k 7 11 0x48c9e8a192c244481d8ef73518a624c859ec5c33d8e294bd78c4c14699284ee899230a64354951c5c48d565199f1344889bc448d5eb19e867c4c58861a84ca52457cf50229c579462c54f474a5e31733ce44565e2845794321434b1a5e99c55fe2f4b129429d9e51994132c324cce519dc518bd33c939ca245287fa149358cf62e0a39ca2457cf45ecbc5eb3e2683)))
(br 137
(k 7 11 0x31c8ebdc638639bd4eb118e18f475f843b1c3194743afd4a31c4788f8ebdd56a10a76390d106b928e2e4bc78d1c4785fd1d0ec70819c947175291755abc2be2f9bc7f7b88926d8e1463dbdca3c2c46c9d31cc228e8b78cbd7ebd23aa390248497a6e63a3a31e72112b931e8eb124226e72815784bae4c713739474106af448c7415365fd1d7acf)
(k 6 9 0x17e156f745c49899ad847aadeeff097a4d8258b3e6f1d05895197abe2e295ef2b0acb3e6e143257b85799f378b82c53d46d5f173de570d)))
(br 96
(br 103
(br 122
(k 7 11 0x10f21f371139993314789d766f1d1365391f2b0932048b87886a3e5631e3b2721e8e822e7a51e0aa711d43516bf3be4e20b2795d5c899324090f49c4cc4d5651831e271d4354243440c4d2b1f623e271d5ace44e84eafc9331d42275462bb1918e478c749c756b2f)
(br 73
(k 6 9 0x87c6445e7a46c8da6e021467d2374d43c4794697c76333722e4153a8e91b1058dc960246c8f86cac5489e97d1b8b93720b1b3b87fc74a133878c5c9093f82c6d4efb)
(k 7 11 0xfb3bd2b14e459528e8a711ea986afc21e8eafd3a4248b23d523bd563ec8bbbc86a04566e71b5382657eb5132264964e4de43502a71193bdeeaba49dc3bc47c4d56405251630d2b32b257130ea3bd472893940a7622eefabcf54e264ff205368518e5593a9e8ab8e83da724e67b6b2e85c98f4d17e7523489a745ce273d0a726d8f1da39010a2c96030d1367d884a4b375fc75fea1)))
(br 85
(k 7 11 0x3dc8d92746e1a49d1b7ac3c49dee0f7aba371924e8dbd61e203274edfeb308dc058e12347c05ee1ee8f10e7b9213de4b017f89ec3410af74791b53c64f587cdc3dcfe4788f246a755e1e31c47bdd0f50891c3deb13117414ee7aa7a434ab88f55d0b3d2424e67af58792746c43a0a7b85391f2746d0b6112386a364144ebdc436768d9ff73929dc93a468dbd602ef)
(k 7 11 0x12b379eea708386afc11f1d63887c354e18c7b27a86a1d7ea11367d98e43d4e9310e8d88f434819c8a7778a3905424df2f42c42d134251ba390987a1d7e2375d22686ce51d63bd44f50d4382ce3a99638ab9bc8da1d4e10d20495c6e1ea731d26b1)))
(br 141
(br 76
(br 128
(k 6 10 0x4fc8f0857ac3c51e161ea3bad4958ee5d6192191afc455212fcf591bbc5f8bd909274dc2fd7b478a87da5c9b10aa72fc2a6427724e3acf0c71ddf62c515485de455232d57eff)
(k 7 12 0x44cf511363850bed9e22690c95152f45ebd5df390bd30d7e14f1725e937788522a46a8425af490a4d9f2b1219b8a77da26275de829094c41528729e8f217ac3c5398e1ddfe2c449c859e2f431cf25aa857e2fdea1625e8c750b3e2625c8f17a532cc49cacf519f131fe67afc25c7fb0a561ed7e49ac41e4555095556d267ac85df1d))
(br 66
(br 88
(k 7 9 0xc72122fb3c4dd175798e19e7fc044be571d4bbec7facc25e3a9ca024482996b1d406c222e2ae5367a5c9395bbc42ccf878cf8e91d80877c74679df01b08a2c3e3245c43559359861594ad7d4725b3e56a7)
(k 7 12 0x3ecef26250c3c5e8a767c041f6af8b98e26f1d12a1e54f2b2564ad6a1dd2b53c0421b2b21b39475424d50d789394fc9ccde02fb67d6428d6a2bdf63ed7b2f053bbd5643cb9ce51d10f51d124fc8ea8ec74d92528f0929e57810ce102a787cc429cb5ac853d3502a3c059f13))
(br 81
(br 128
(k 6 9 0x7d2d4c30ef8aaf43fcbf61893a8e9bc544790eb567a844b859c9d378a877a4caf5aac42859e588b14987f9de971fe77a1d7aa9)
(k 7 11 0x44c4d97f25186498fb5784dcdc5097b13678872bc8ba4c434f51deb6ab126cf0ee7aaf5df391ea1de975e8ef498cf3bc4dabc77a4d621f7173fc9ba26cf18667afc7f96249917558b54245aafd9eef50c747a8a11c4508e26d848770eeb51623b97a509211eb0938858ad69b5d308fb3d43d446abc772c4a3a84c3090c250962b59c88f1425e9ea8717a770a77da4d530f))
(k 6 10 0x33e6f0d44c84a2667bbc899de670bf6188a90d40a8482a5e9367cac2a4c3186b5408ab30c499fecf50c741eb511c431a861244d5661c3c77a0a898a107fafe4aa912644cbf50ad59e20b2b2fd8701))))
(br 146
(br 76
(br 94
(k 6 9 0x1fc8aa12908b326e02ff1f61fd2f3fd36c70a97d842a0c9bc0536cf12f499664249d51bbc1861218e7fa0d018a883404ff12326e0241b1d5212152a0c91c053abf)
(k 7 11 0x3fccf0f755bbc6789d77a9c4755284afc4749ca43017784ae429d232a9202b5678b52769277044e7284bbe623bc3de3a8ab3e028518e23cfb7f9211195496b01679212249791e4ecadde931fe5f863ad59e1568546831cff5fc2433d1e638bf7fad63aa1))
(br 81
(k 7 11 0xaf1febd1193fd4278b3c578ef0baff5e8a13c59e24284bfc5794eb914e424a57799e5fbc4eb470ab284f1578ab0a155a3dee22ef11430d1ee3c67aab2f5de214b52a4f109b9b9de52d3f51e26a167ce49d8bf5ea623bcbf22ec32ac8ba26cf0a9a2a12ff50c748c9de3bcaf1fe8c94b5fa85861f64dbfc1fe7754bbc4e9fe22d52bf5e836cdc9b1febf13611e5d508a7499192fc9bc2cff348bf5eaa59f01)
(k 7 9 0xff30c2271950b3c63850aadee48cc377889a859f3914249878942ef618f111542526a167cac05fcdcf784bfc849262fdfecf50c744edee778779fe22b3749d7ea16188a91d2fd2b5aa843fe6e26f192fe4e9d8a5a0a9395aa59f01)))
(br 151
(br 76
(k 7 11 0xfb23aef16633e2633df6425152c31d77a149589723acf7d84191f1d22490a128acadde9303fdf6973bcc71133bd8e47ad43c96abf8ea846391d23aa942431eab155f83999e5fc75f642445c939c89bd8450d26131d083b081726720ec29395c55debd10910e26e5cd552e49c55de42452887d04ba91c5487a46a923a21e1e9d2d57e284812744eae44266290877c2526bd08ba392640ad59ef5)
(k 7 9 0x475de931e23c6263c5f6af17e77bd459a263fdf64755723aa123a93779133ed5eb1137878b58e8848835acddea2144eabcf5899570bf8ea845aa4c4556af577b3c4266e17278abc84b3c849e2bf898f11399ec5c8e8a13c67309778f1485470935797f0f0af3bd267fc75f6bd))
(br 119
(k 7 12 0x1432345c24e2ebd16250a025e93d474bd17a7f22e779bb0c4a66e0de43d4e4e0f5b5c9d9e2f4284af5897a5d1622c57a6f0e25882f90eb132a4e2f0d2121eaa189850c9c3ac8d868f10d93a26918b10eebd4a62ef10f71dea68983d59f6b23a202b586d4e4e21c7f17af79187721b290a7150b1ab8ee5797a49cf62eab)
(k 7 9 0x4a4f17d86f24cc3868f12ac78bec7da269bc355f172267d8c345e1a4f450926654347d9eac353c3c87a462aca1156bd8990b2acc345e1af707ac9e1a08922e9b2e9270d21e56616f59b9374fd4721a558c76b424579425ec5e26cf)))))))))
(br 120
(br 121
(br 94
(k 7 10 0x1013b897962fd14658c362f1f13f8fa5661a1226c5c90b4a9dc8f91f96a2a5f8bc1c868c30c39bc365626e3ecf21a2c467899cfccf3bc3656435961334aaac35a823ea2e4dd2f84a4c4ccfe25ab14167e1731597a2e0ec71868aa0e5942a603418f91f136528df3326ec3868a3c553541c505359bc3612bf)
(br 99
(k 7 11 0xa92bc42d0246a0aa7085a52950ff999259fc160eab11a978fd2b30d9b8fd42c9bc354e21243a84af3fc8594f37053c2e6f0d5f88f22c5c94e49c84a4a8d35a4c9797ea122e4be4a53abe0ea51965f915958ff1965fcb48bbf63203f97e67d665629e473725717868a6c541ae2f2d26e1fe6622c1ae9a9395c360eb1)
(br 134
(k 7 12 0x4a9595287ea729ba575915a958f34158a9c3f8a507f9ba82b18f8a52c45294158c7d5f1725632cfe294a0ac63e0ab2e66a8d414499428fa951e2c42c62e2c6831f22e2950592cfc4698629a7f21d632b57c1c9b84dd864ad3747d4e815888594f37256286668f94d92c1d4abf06930e0a5892b30d255f858a6aa78f8b929c30d4e810c3aca9422cc312b42a9e9a30c4ad0aa7acac66ecf)
(k 7 10 0x15f0512f5f92f84a0a15e82a528d83a9428e43c257e23e67ca467c154eb1024e4b07828a529ab108aabe0e30d9f059584955f0715e5f892c7caf83a94538855f90757b0c97a6e186818092f42e3ecf9aaa42c55e2164a51a9509585a94969fab12164690b52894bf562a78f8b10b18fa9c40894c2ca510b9cac294a34b14aabe0f17))))
(br 103
(br 126
(k 7 10 0x11f8b8c745df6af0ef4888fbbe02a722e3ed1f0c38bbbe8e31d0d1f642c419372f8fc5e72a520248d178684190b177d90d14ec71195393656507178f91722f3b27a44c7ddeb10a3919498bc1445a2e4057e1064dc5e3e25cbf246c312e51c5dde2e486d6480ca5f6bd)
(br 96
(k 7 10 0x29e171f45c8ba0aef2327a92d5890b1df099a8ef829d414aef84a0a29e1629c4aa9486a16a34148f9f61a434a961ab18ba0c2c62e07acd65ea515229d8eb1848b1868529632d1334254a53bd60b2b0a34692b494a78287797e4dd37093ec86a9d6301)
(k 7 11 0x212809ff351de7fa03290a977a57051018690177886c16563bc4be56810a97d9de27a46bee5680ca47da0295848d4f018683590129a5c91a9ddeb112b8690977a0221294a450122e757daf50b1b20a4154e42d1621292c7d0154854c7e2e1168295947e2f398684e6128ba6cbf106137398bc7d7a45d0946c2254a9489382c947a88fa34bd45e12868bd224f582ce5dea3)))
(br 127
(br 94
(k 7 11 0x51e12ef3ec849290ee28d7f477d9df1b22e2531730ddefd0a3a2a84a1cc77db2c2e6421de9acf6124dc953bccb948163557dca49ec2482857b0e5271212cb48c1c5f8fb51851d3751b0c9ac260e21c2c65a9ac259701105778ef3c9173ec24293578835fb0d521632d41612ad)
(br 88
(k 7 10 0x3ec9ebbc2a4ef9ec1c4a5defd1de232c7212ef6584f652ef7ea0c778fb47cef8d83be528518e31cb342cb60e094c25df3d1074658f2d659172cc2e6421973d94bbdfa91085599de1362fe133518f2d608b30fbb0bbc9694249b1d961664252977a3463cb60f01042a5d662424167a8920b4916682c25de2929714183aad8ead)
(br 82
(k 7 11 0xfb3bc77afc495de2a69a5e5fb071de01a4aeb39da8e4a17e44bbdfa830fb1671f12996bbe3612a82bbc778ef2fe8e2fe3ea392877884d852a504e292cb463a4a8c9534d839172328facc14c892fe92ef7ea4423e8c87911e5792abd663ed1f07b57c958e1074964249a0a89126495153ca0b491499692582c25dead)
(k 7 9 0xc13f490a2e2529529c1c929fa83bbc4163607777a3505928812428d28e4b68299c160f01242425de22f070933ea12ef82ab483856bec3aa0a4155f070a39aa0abf54880a8c84ab42be0e40547350ab2be0e7e87ea0e7551ca44054615e917e93315e918383fabc54a129356c15dec3))))
(br 130
(br 97
(k 7 11 0x22ea70bd93afc2bd12568af4884797f2d0bf90bd51620256bd448a0224d5aaf5492f202af1012b55222d22bf5ec1c5794e0bd9cc9d171262f6732f5192317a07748ce52f49c9c4be67175683b94f23272a4c5dfa11f5b1625494a4ad5e6b12b7aa9c7a97b3308ba5f6324a808af2c673533593924eadad8a52c4b914e579c43bab48f95a4e0eef)
(br 85
(k 7 10 0x15a938ad89b1c2b627171175e92545d4717b0117a53ab67e15b3f47885c5c8b8533ad1c4968f0157c1c91a2e83829b043ba8c89a2e92c1e8e4952728f078092544ca3a4a53c9c92c8c1fc77a3c5d5aef)
(br 94
(k 7 9 0x4bd96c7056c4e5ebf12245e7245c424f645d272f5692f48d9610f1348ca48939cc5dfaef10e2b5262b66f24d0b2f82a57f0b12256cbd1632c4889356cbc4592e15256a2d7f0b99838a1a910b32bca34892f2bcef33ce477ab62f07)
(k 7 9 0xaf049cad8256996c724e97afc85a2e5f8a942ca713933c5d5e65835b1c32d8e7d0be65a2c4ad0d6095aa71393395b1749c1c41c8bbf55e27b2f0930720e95bf44252e4254ead49899a1251a1c18e11e8e8b95a4e84a4d96ef))))
(br 133
(br 94
(k 7 9 0x4f15a8b273352722df39aac5c254b98bc7c47d5a0812faac9312256a5e8b83b1c06b56c5e2628c54ab43b9fa24d5b1707756c263e25a90ce45ca521dc3a9ac2e5265f9cc5c9f9213b9214fd1735b0e0eaf07ad25095691f2127ad1c30e9284ab440a8f018d8a528e8b30dfa10d203355490194a2c4382f8d6a926b2945b0e0ebf)
(br 88
(k 7 12 0x809017e87b56a5ec714e22efd89abc2b4fd638a327a86b04ad3f54f1f15649893172488eb2d3782a50d3a840ce473434be8553856c5c45926c797817d2f1721a2ae5f252fd0df0d8ba9e3e2449527a86aa42523a9bcd624d4ec70a32f87519ca335c5d5f0721a22c639019aa1a85838b3202c72b30d7e83790e4b51701608a690786a2cb331d5abf)
(k 5 8 0x29c28cad54a1abf17e26eaf8b93f294aca820eeafa6a44ad86886a45012b55307)))
(br 94
(br 131
(k 7 12 0x5d3f5352535515e26caf44cef2e4ea31caf388cf2b1de8fa8e252859a91f86a445088b2bc24d5e559365ca145565225e3ea33a861926af1663f51f0de2fca55e850379ac9351d1f57a8d2225e8fa54ef2e42963e12b6394cb4948b18fbf4cf390499643cc2449aa68223e5f0792fb1c61abc49bbeb2ad)
(k 7 10 0x9395bbc8f9f626e89a3f39869470ee1de1b3977a8c779f62bc24e72ef86ab4958b951e262570d455297d8b11272f8f856a8f133ed1f63886aaa4b68e56d6428cd215b153cd042c52e44e8e24c58a8e3f392724bcb195ca5defd))
(k 7 9 0x7e8ef2b0a386a9c12b7e95a8157bec214ad5383a92256aa42f96321b595b4d64e5194354e8157c1ca387dca6722127929486ac55a2533955c5694643cb494925535354b68eaf8390d2e54921a959579cac452a922aeb195ca5faef)))))))
(br 128
(br 103
(br 94
(br 126
(k 6 10 0x3ed0920461a131b4a451cef1294bc7d861364dd1b4bca5f61234bab4a9a6e12b10911f6955791b47cf310b234dae4564a324e6e51c938d91f7991b16251c7e5285851bbcbf11d54cb19ba6e4699)
(br 121
(k 6 8 0x42484884c75ee9b136589471f1095895249861a555e4148aa1a0af099bbdd372b1322644967e9b54820e76ff0fe3bcde12bf)
(k 7 11 0x42d051ea4261aa31ee3fcc750863a6cbf5482fe1234a442fdfe63a644153641526a95693747c918918de6954c345089b12242afd3226cbf54bfd47250bf568ef518a3509724144d90ebf548bf61882a3aa90a98ea52857d85897f1d17e0a69758a1477a8e124842ea46bf2462fcfb0ee9194cb491c543f92628e9bbecef398909dcef91c75331b)))
(br 119
(br 130
(k 4 5 0x24e91ab454c9434834c8deac1)
(k 7 12 0x23ca30bf4298f1b13226547351fa47d465253b8dac43065a4de2a21299132c19a962ff1ea212992a64a0bf9ba568fa34559472d435822347dcb63629c28e3e29ca32fe369923eb17eca423d3f5a84dd0abf849274fc23e7650bdd521645aa545695257d374fd3b4cc84538a325c8550875548773fc35c8d32bf0975092342ac63614e690938d85917e9526f2191a6442ac5fb1d))
(br 99
(br 88
(k 6 11 0x609228b15eb528f0979cac7ea37130b5425071f1fa1fe8528e9ba5e36fb2727986b8d8ad23b2bab9473ccfd57847656853cd42106c1232fd46e3ea7)
(br 76
(k 7 12 0x54cff156928ad4791f4dd4f0b12144e5a29690cdc4aa431f7eca423f253cc8fa270b3ea5a2263cc7c42cf27b9dd5b351f610a47cfb39a9c2851e3bad416b1f3edfa2a4b52864a4ade74b4a89bbf424d4e48cef1b90847cac3ccee47cddee23c25b2347bf4a3c6e271d)
(k 7 10 0x42c2baa785bcc29de6485fb29025e12ad12b5aa12f3508a71f67942582126c12271b14ef354879a84a90a7898fb7bb04d31d16a495522a434a9de6102af0fb40a455a2b44ac8e8d32753bd41278ea9cb511d1a54ea995a4d8305)))
(br 84
(br 142
(k 7 10 0x5191ea73dc539622657e829ee3de135726e28c8f9fa564fc9f9a44dd2747a657e4fe0a2770d1235097f3f4adef251470ef37908bf1dc49a9e7e29c4ca5c829dc82a4e571b1ee9b8bf0f73ba666a47c9b2fe7e252a724c49a3d051374d87747bde56f3)
(k 7 11 0x8cc94ff42c8590b23ec37990b1138f9192334b232f73b9f44945f9eef33bab53335085a3e929769a86ca404dc7cfac19a88f8da47cfac146cf3a6891c6c3ed16c11362573753bce1ab10c3568569e60d32547cad260c395ab55f05))
(br 134
(k 7 9 0x494f30f3236799de131d11a82ae445849d2695828a12e44d97e8b0ab212ad399059c9dd1ac111f7e85fad4a779a041f653a163626dfa29de629c53853ce56af316afd3052a0aba9d0ac1246fd01e50aa795bcd16b1)
(k 7 11 0x28c9c91d93b04474b19bbf48d8af2845f94e99518ff14e7311f4b536b96088fc2c9ba3f292362c4999bc75fa14e1331d5aa3c468a78e88d5cb048285aa1447a84af0b142d1c608995aa4e3b1b12653846a9cb522ac34088aa9c2663ab54787ba6f5d1874d5cbce5695))))))
(br 121
(br 99
(br 88
(k 5 8 0x57cac2866e57a9c7fb2c4b4969524c8af5ac767f070874a94210e950fd43a856a2854e12d32bf)
(k 7 12 0x3c92a549251531d9fc1c539964ac8e8851ccb596cfe0e196ad1ee50996a73f88ed2d050ae8eb2dfe24eb52a48e9faa111d9389521e6e7bd24127275acb414e5a9530593b2d1e122ad20a8eaa47ea3a850855acb44b50ea15fa641bcaf9591524b394260e1533f2bccb27254c1e0a13f839968b7b81ee7eaf424a10f64ad06a92657ebd))
(br 94
(k 7 10 0x83a8cab1169586926486ce67e9b13909c9de82b9172952c63e424147255cce60eaf14248842cb4435ee9bbf4d2475355049bbf44a936b11463fa861227446d464e9840af373fd1b51a14839ef154c8571464198c41cac494ae37cfc7f86130c998d815c6f9fa4499a8937849dd52bf)
(br 134
(k 6 10 0xc30b3ab32b58a9c5487728450a0440aa66e1cc142a73990a10aa754cdd62bf0b1438c33bbfc0ef1d9b8a09de3e0a95fcdc2a4ef1f6184ad167f29c95afd62f7)
(br 84
(k 7 10 0x20e8f14e156619ddef1f20e23e65a651eff099a2b0583abc28c873193747c4766e4ebdcee4cd3747c9b9515163e7761afc47dee1328f83882a3b072c55e20c870f547941414eead1232b8f73bc74b15fcfc53865a3dee1eea2d04829a43dcef1d5f91f20eaf081508778f95ebf6181e4855390ebf2bd632b)
(k 5 7 0x8fa9c5aafc47d4e29d07578968875a88fbf54e735fac4538770ef1f14739a857e08f9cc1d5ec3)))))
(br 97
(br 119
(br 130
(k 6 10 0x15b2a5265e90d3bc9c8689147ab49383ba4e8f2b69623c34ab6722972d13abd4c94d24f5355d4b54c944e4bda984557254d34949733922a16a54a4cbd9cd4e5612657bfe6707)
(k 7 12 0x339467b97e99a3c244cc9c51deea9246ab891d6521a384cc8d337bbf454ce615e792662a1dc3b95f21548a12643c933152a65651422b41153455097b5393c1c49c4cc84ee133215685eaa4995f857c842f62b33054cd71d50a5a5ec9e0eff))
(br 94
(k 7 12 0x28e3eaf3dc4b9462bd5aff11f0a6a8e7790aa6ff4b9152a53912e41672415532120b2b57c1c4a5461fea35089d4c88b1fe9907f9dc6f26e5748916a354826529488ad284998491f23b37549dc94cae3612e4cc85090ff4cc54a387b28c4e8ca8b9aa5615b353dd15a9aa60e4a5073dca3c2dfabf)
(br 84
(k 6 9 0xa711b53c7cff0ee8dafc0ff4ca3a778f8ff11f3a8d30d0993bc6d7ea30798f9214155e0ee994157ead20a3d4af8e8ff11d5fbd44cd5b3bc7c56abe6a2bc57c165707)
(k 7 10 0x2bc7ea36bf11e57c1c8782d4b947a4caf83c145397e7e84a4ef1f1293a9424cafd461dc930738e9fea1272af8390f41c829fa0818e88194a860ebf45c848284a64aa15f847cff5091f3fd22770d24a542bf5187fc243de0b39569fb0d))))
(br 94
(br 127
(k 7 12 0x2844193649aa42fc3ba5285849421dc9b5c8378ae20cd2bf54a8c1ee42a1d6621c85a467b9dd4618f534d848a8c832a69b246875fa644153225b218f82c6929092da9a5ca38b1428774ca1df67792949442c249921248d32875fc6c549460639dbdcfe2a5052c47ba6d8e49d2925a9089b8aa644c94258c250ecb22a96a66484484b9a9c5482aa64a48535137929219ad4c9ad2e1307)
(k 7 10 0x11b32c878af838994e51527231e4a83aa5de930a377a360a99cbbd9631cbf3bc7797e9d18e579967797ea992c8c495de1169290f3bea6a983aac2b4214b94e51707109559271f639371219287784c7c283393e85c9532192c1d5e41d25252fd20e1465721e4aa918e25c63a1e362372396854a052390892a525d18e43c8dfa991478d83dcdc2650e3f4f74763c257f0b))
(br 88
(br 127
(k 7 10 0x4650ab309dc2566bf096afd0e49b1c08cd8676875989d9214550e2664f61778a12641325ac9ec29363b2c4fd5210a9689965a1d662cc54d2efb10e46526cb12d438fb2d4993dafd8e2fcad093639092652f1d77c6c8484ba7f1d5486f2650959832d32ad24224ea62667f1d24e1334b5ccb58e1972141465c544853224d6a84c75df07)
(k 7 12 0x6986b0477b2d1b14e6397e7795e10eef65c8c2cdee87a0e305de15277c1d5eab032e56a787845c84a931e0e24ead10d9398ecb115a3c1dde930a923256c3c7e9412b61a548465827ea0e6f59c7d4e153075784b5030715259c6c8d9fb0d5f856a2c37acca712d285162142151649cb4df0701ad0a6f0fa5a9ec4e442ad4d69383abc21a878d83dcddfa2bc969be0ebf04cafcf649c7d8f0b))
(br 130
(k 7 10 0x236939ee8793b3051b7facc63c4c25a77a3a464b4f593927569214b4a99288d2ba1dcad929a428e6992cb44e64693bd582ef16a6089fa423fd8e77a643056677ae65a304a931d2128eef7a8a3aa55f07)
(k 7 11 0x11d2344858e2cdee99077c76431b0609724a4b98f9de1a23c7ba6d524a490936996388ca3d211320adb1c7d1ef75982664277132ad77c9454852d5ea99a91947d1d26a8ea558e52dde4a48d10b39a644dd4b84c764307)))))))
(br 122
(br 121
(br 99
(k 6 9 0x26e5f996a5126408a752a84296324dd0712b32d4b1997a0ab90cf8e853b3e0a25ecb21a4163aa725e5fc654ac10a52fe6e2360e2f4358afd465683848d257e2a261244c165a965f09)
(k 7 12 0x13719e1de3e87a9c67a1e4ad354a4a583c248aaa28495e4a50f47d4e26f294159eb923a8290f529095f822d4ea514f0567b048491f43c87b0d4e21d055792926a8109d23e9b83bc7d3787c6423d5b099aa641830d84a957ea905cc1c9bb3c8da1a9bafe12bd))
(br 103
(br 96
(k 7 10 0x1de4e429e72c785a94434efa9a5e4e45294ec785cd40f234a2e1a42c3a8a752c4c29672fb63c749c853cc48ea57191f695853a951644cfb216a740ce61a4248695621a6953ce5de4844ac95d367e4764e22cb597c64a3c24558912054e0d23ed1340a6c40a3d5a213133ec85a3aa752ce58f05)
(k 6 11 0x4752f1057790563851a44a15e856bbc0e62bcdc285de95ca532bd11382b1e5e1de48ca41df2948af5fb09109779094857a294bd03caf4819c83cce6423bcbd48ca5fab9))
(br 97
(k 7 10 0x4342fd7a77943090f741e1a3dd7a25e83c85deb90a79f8a7878a78f9de2bc8ea0aa75688f9057dbdcaf3bc4388ea42994bafe5e10587a9c56a1e2663abf8d8518a5204753895a2fca74cc740eb39093296727126429d26ad90c160ea9)
(k 7 9 0x5c9530f1215c952ef13251ca3c85730720e24286a9e1e22691ce491853ce64ead21211e4cd4e7251d27a0c3ddec119683883ca51b31e5e1de83a449790f658ab4be0f2118f0b5c8cb10f1b0f75c98f2f21e8f92931ca3c6cfd5fc2e12bd))))
(br 88
(br 140
(br 99
(k 6 10 0xa74bcbf32caf20e65a4c539f69695e12ea71324ba0e3ecf25e9d88394b8f9669520c52d26cb8e88327641a5d5aff0cf9b94e3fd9648d2b12b2f25a50cdd7ef3)
(k 7 13 0x30c5395e21d7ef30cb829ff210a733c085b3d355915939a554f1f3dde621cad10ef37fc3423b37678cf12eff0935792eb91e6ab4a865bfc23f39339396586b42abc568ad42827893338932fbce3e27af357a9c5789b56b3c9740c5c1968725dfeb3))
(br 148
(br 119
(k 7 10 0x20e9ec5d0517a8f93c41d3d8ba1498c54b0841d46bd3c9075082f5129e9e59e4f60b3917e4fc51d2625dfe19ca3215875b20a61d4e0f1d12e498aba15654e523618c748cc318e3892f51d5733a4c4394749b2e0b2b)
(br 131
(k 7 11 0x86c2d17166ff20a5e825eda2167a758bd1cb1946a984aabc28502a7618b0c860a31c1bd4f3f0a730c6f2f88ba04c735abc4bc7e17392164dd2f5e898b1cbd9f92f4fca3de5614de423ec3ee8ea9d8453893579534bcde2f1d12625e938291f12aaf09721c6f10a734aafc285054aa9d872b)
(k 7 14 0x7fcdc9b867a8ccb8bce45397e31cff14ecf18ebf9bbcc27aaf8bcac63824e6e95af62e22f3d0c721b2d9ca8e8ecdd9efb09592b79a9e1a19e5fa570917ec309767bed7a29cff59883284798ce658b5284b93ed2a5ece441a14418794db3c26d025a83fa0542a70bd3c94226e3a143613ed23a3a56978b884a2e95ae4fb08941b3d8f1f)))
(br 132
(br 134
(k 5 8 0x13923e67cb6b217a7f2bcefa0c5ca0863d055aff1235f99e7b8c77f89b9fe2ef3)
(k 7 10 0x41cbf33c83c5c828aac1dfe46cf3416561727fc7c7fc1e2e9505f91d4bc7dfeb319e33c55c5e2645d318f8aca8317262ff83af42b4a3c1456c2c56b3e263fe0e12e41b3c56c2c41bfc284835e92b4ac763ec709e95aabac8a3a7a56aae8230c2fe6ecf8e89e89724e56b922695b1e0a5053d2ab1b47c9ea6e47e8e9d8a132e964bc84574979bc75feef))
(br 144
(br 92
(k 6 10 0x2f4f25085ec4c9eaab1f41889a3e83d3489a3e83af523170898fa0f0b20e43507b2bfc24df63dc4989365bbe5632caf15f4bd169328e4bcce61cac17d2657a460f05)
(k 7 11 0xef29cc33ec6397a3fd9649d2c9d8ef4995e26e26f1d97bed7a9720e15a83af62e12e25d5a5faf59e47e17591f6488aac5d9e12628f1341d5f5985832e0e77d05fe15e65c1cfb82a2441cef558bf11f5eb3cef8d824e5683a630520e8fc2c48d5acf63818f1d509555ec1d1f7fa642be0e0af838792863eab31e2e17a8f9e59e19e31d5f1310d2acc757c1c63c7e1620eab1f648c939589383b1e0b39))
(k 6 9 0x1e63fd6624ccb1331f638ff1970577a1a434538bd6798f0b3fc898f731e562469177c1463bcd7331)))))
(br 96
(k 7 10 0xcb2fd174346597e41d1f0c3252b536c70bf28d2256bbc839de3bd5a04cbde3e83b1e3a3dd173fd1318e49c1c448ee4855aef82aac53850a957e196ff29c2052953c7e2e4bc5094abf63831ca718ebf94a961af307390a3224c47d8e77c251952845ddf4721af394863bec4c477a5bbc938284a5194ac5c48ca59b93b7da265252f44c5394a958fb1e3acf)
(br 92
(br 94
(k 7 13 0x83c141372f8f8a17783ca0b53484a130e0f170ef1df2f4998603f92ea197ca62f2b10b8b828527176388589b97c7c8492f90bec4b898cbd3713678286124bd0b30e431f435fe831fe618b3186a377861a1707186498df173bc186772cc37a6e3e77a0eff4b86f42482949546121ee429720e8583ca4c41e5e6f8bce55e0ee899f6af12f4c8f69b67a4495865b1e62f3)
(k 7 12 0x14e47e2ef308b96b1f25efb9c8fb1f7173bd2279b3c4ac8f8383cc5d4e1175099c9177b0c10747d2e4654f1712b94bbd861372110648c648f88fa558e778fb47e4329678c779a6429e2e779fe0818b98e24e43396784661af733ca712f5094e23d96c779a947da0e9592b77895c1cef19e9590625ec779c650233c77b0d2230cb331c61bbe620937d9decf07777b0e4305))
(br 132
(br 76
(br 94
(k 7 12 0x22645e0e77d041ff37568ad44c848d8ef39a44639fe46c732a2ff4892f42cff90c9495839bbcc7a091d5044d90b3cd7e77c6c20c962fc67a6d4ac73fcc23bc39c6c7b9deff48d245f87744d9e7798e3cc5f8f282ab5ff31021d2f177790b3cd7e3cd8e073a4a0e77c75fea1)
(k 7 13 0x33c67c5c1174ae3ea723cbf619e6146bf45dfe9510747dfeb30bf47d077f87ba3ca72fde63ed1f44d3111d5395b2167b1c8b85251f8baac1ce8e9cca58603bcde431d26329678a3c853115651ca4aa81dd5675242a1a38498ef2156d0490937a08aac8542137559dc90a5e73a4c75feef))
(br 80
(k 7 11 0x1fe9563a4277c747f9073fd2a3fdde4ac90bbe3ac32524a642868a78b829ce647c75de0978bc74568978eb1c15a5fd250da08971494bc84bf8ebbdfe45d0d1371ef2b2fe3ac779a9430c65a4e2e47c799fdee47c799272f63855987177789718f0b282f35f87f21c6597e475de730fe5f94743d2c2a707a38ef8ea5dfebd)
(br 94
(k 7 12 0x136cf2fc5050aaf10b2ce3e839de970ef2feba5050a224cb48c94a42a8a92494bc6c2cca37797e079ac947395781fcefa995c7b30d414b8a0afcf779c3430cf35f88fab59e47495c15de7326ea58ad28c569667311da4a1a839de973c8a4a5c5f95a25d474b969494c60aff)
(k 6 9 0x4aabc8ba9cb31feef12a28dde598d31d22e7f83992eff77c140d31d1ff0577b3c3fe1a3ce5612eaf29ccb8b8cf458af10ecb59905474398cb3092eff073b087349b3ddea5))))
(k 7 9 0x4aa648163c7425e2e4a9160953c9031d63a945f9ee3de3a97853a961a29caf8b83de3a7f8875fa645f8f72fe3a2fe5ea563bcc908f78692f3de3a20e8fc35fe23e97102998474ee9520e3eaf129474a54a84292f1f0ceaf40a9e2ec3)))))))))
(br 120
(br 94
(br 128
(br 127
(br 130
(k 6 11 0x91b2c2476728e91a7677659de5f8cb2cc9da62bf13943ac4839fed69911b4f9de1733983ccc5c8ad7793346d7ec3)
(br 138
(k 6 9 0xad2cc99afc2a499938ad212bf48e9acb056d256232c84ace7a2ee93cf5de27cef1724cd4d7f1b06b2c59647c164a147d3f335fbcc998ad2e4419331ad16bf618ef2674d263534d61307)
(k 7 12 0x1076191b7dae5090c3509214c91b2dccb5ca5230446d7f4d4e45f9972916e65ae4eb550bf2e6662a71b7d88f98d2984a147d85fc6d074c8fb41d7247e12426ca3047dc6c84c1e52951962b4f32dc84b2e7a0ef9e8ad9b9d477a1546284b32b44267acb5889926e32e527513d8d899a9a157e23679a649ba7b094ac748f884acd827991f23efb425962fcb90a32657ec34260f35)))
(br 103
(k 7 10 0x4f9469923e4ac28e531f48c94a471b77a6c1598ea663648d822dc4dd478ec6df647cb72468eb05eaa12168284dd37237e96e4849b0b18488361cac9ac7de6b913f85894a14c3252fb14794a2a2dca3a7e3a998d88fa64132b78da3f291860bb3747d330b7e92d28f154744de1619c7725c9f8fcd445656555359bb0c9bc25e6bf)
(br 121
(k 7 10 0x27d3f09f2e6560fab165b1c5cc7c1726f1054d5327f2be42196959fcaf8a8a0c55358fc1c4c8b2c6c4cc745553561c366e26a990b92666ac3041b0e571583891274a92e4309355cccc5065a8e93b51e2a1dc4eae49f9aa663ebf)
(br 130
(k 7 11 0x113304b715a24d961acb332d6e1669fa5699256c305b9646b4cb2d7f2719630cc109f24cfa1629f24d32cb93827e6661ce646ef15e4cdde15a59d1d335585ca2c7f27e4cabc152874585d4cafe164fc65835a64ad2cc3fae67f411965fccd6e1deb905d4e8a92449935afd8707)
(k 7 10 0x3bc9ba4ebf16616eb915e2f8b735ab58e1eab313284ab41eb393f55ac78f85c9428b2dc4a5ea9a8759f9fc9a9eb1f06b2cd3261abe0e27e854244366e4263f1b132174b72528b0ba999b9214d63efd093bd5294587aa6a5d4c849e6a8b61c1d7f0b)))))
(br 103
(br 119
(br 80
(k 6 10 0x1397ac7cc321afb12f3fd11aa8bf223558e8979fc97afe2a14b958aace52997c45ea9922e848c3137174263a2fe2a4e61a425eaa30a38ba2284a1a21261c45eac1)
(k 7 10 0x2128aa0b67236f92227e89f6091751c34608c1849114cbd43e6367a828c7da12858ec6e1abf21a7c931435fa20a86a7d821367ca8c6093951c362e3e486b04fd7d8f922a9f3d532952128a8fb424f922a998d93d1ea95cbc1629995922971f63d8914ca6e220993ed174da45fab9))
(br 125
(k 7 11 0x8ebf41ee3f114bc51e36132f58888fa5ef5435fa12b4723a4acbd6ebf23611b4be629ea1b1d5b9173d49ec748ea2f0d60897bd447d2f4567a47c4ccbdea9f43622a11174bd6e2442152f2b8d89b245fa1631747c4d89da74f54bcbc7aa44978b14bcca16f2f7a89722d7f470a8a8f3597cae22b9)
(k 7 11 0xfb113b9e71f1fa8d9e69b0778d89b14d41a5c9ec243b92ec379cac27d0a49c5c8f7338893747dfa5b8b730c2e52f1f29a84895d344b8ee8561cdde6bf2160ee5cc4488a12c19589cc4420e2299095c4507090af25e971dc4bd2e834cae63e0a34be13372224c9114a6131f4d884a227e84467e45933551329f97c2c27d3213e99888997ec7d7ef5)))
(br 88
(br 134
(k 7 10 0x4d4a34463eb312b3ce2eaf057bcd7247cfb56848d5b334dd1f65b1c15a4ad73173f8f315956973178f85c95b170fef31730b6390b12637c5c8bbcd5f0720a12646d3f337c88528c4fb2c84ab63a17256c9d8623627d9656cce4630449ab425c7f56c546095a4d53951c7e2eef2220a2c9e233347d3e3f51b223076188727c3dc449bbf488972ad1521ed222e55b078589588144667070c347eb240cdde6bf)
(br 92
(br 119
(k 7 12 0x107a3c5c1ac7f4ac8b9461ad265999c519d68e3ee3f1128a4443f8de999558fc5e7246d1128f171558ba571f9abf48ba4e91a5632c4bce6660fec31267d0fa61cad1348c9c95b279ec1488a0e0fd33c8c49b2e560aac5e9a3fe6e7f0ff9ba5d5b15)
(k 7 12 0x3ccff1fec7041bf62e32d8e3e50b5fc4c2fcc7888889fa8aabe2e2235512ead14788a3665cd456c55fefb059943173f8c318c930ce419e6a1222fb9793926a828f32b62b494f5fe28f153fd0b3cc515fb178f8a11071f0cb99a168b14247d969363820e161d68e799f4859e68489a97e2f1f26a8abed5e4142b72b1174788b0c41916ff08322d86117473dc2c909330c72b8abcd7f07))
(br 86
(br 119
(k 7 12 0x514554a151c09b2aceb1124eab1f8bce499933aa89cc5e3e47c4e5873d7f8797d84f92e7584c7417e2e285861431d1f42863b614ca124249193f1726effa4c5445c913f91730c3fa66aa22a994e484cf48ba47493e96705)
(k 7 11 0x25e8fb1c9eaaa22a8ed553d22a8fc5d3e2229f0cbaabfd8efb1328488ac445d106938b8f342d178f89e974524f7111492fa4e5e21353048d4d179c933551058b91584d25fe4548bd648fc44186834c88b2acc39cbfc859fe8291f3fe2b4963c1c799fe515051114fcbc49c84cbd3f0b898aca5c911f4859fe8b116c32167f91532e22991e67fc260e1474bd3f112aa9ebfdf6bf))
(k 7 11 0xef0ff65a0e0929c8ff488ff42b2cc177c24424f9659824260efb1fe41cf35f8bf10b07305f631c7c9e6bf0c721c9f7dbfd97491134ad8e23a9731c65a7df6212cb1fe7da5c22af365b1e0e097a7e229904fc2d114cbf4859ff07095c450e24ea3a3f114f9fecb03da5c7f2931583bcd7e45d1119628e2e618499fe654cc747fa2e10707619174dc7fafd074c90712ba3a22919fecba4c55dea1))))
(br 78
(br 92
(k 7 11 0x222ef1fe85a22bf22a2fe6a9ec1c88bd47f8fb22683a1b175784cc7c15d330b13183b0d7e830cb9989930cfe41c4c92f41e2f1f5784cc2cc35f8839274bdeb4120f172267da1a41e0b335ba447792f2224ce0aef1f683abd2647c49bbc83a5e4362aaf8b882a224160ebf61cac25d7e2671f41417cf24a96e5789998d2b5f8bf65c560e47cb712b47e2eaf1861372ba0c7710a3ba5cb799afe1af3)
(br 122
(k 6 10 0xbf16e65a0e618b34c8cb196ef17f0799c1409f5faa51616e4fafc97c1c4fc7df63bcbf6185bc1cef13eb318647d3ebf4cc4413e995985ba2c4dd46c31165b8b721c774888b41898cbd1f4fa657f0b)
(k 7 12 0x3e667171f615e4fc2c28d073cc7e2eb31decb26630c445967988b5bccd521967996f333ec20e0e519e6c32cafc1e6659134356ebf0c17cbbe6627cb741c4350722afd306b27c90794bbe2e47d2926a27e2a47652ff11d4550d8dbe5f69512f7986592efb7f90711d7fbed6e21c972524351f14683ca6aa8ac5c4550efb22ac37782456e79ccc475fe51c3bc756efb1e651b0d7ea1)))
(br 73
(br 101
(k 7 12 0x3fe0e264fb425dea118e5b84ca12a977bd463850bcc4c9425c8b7568ad828b931de72f8384fa0e4849f56bedfe49c8292b7cd1c4c9553e8997a87d2e4ad8292b4f5f32f056cde122b5f6ff77c5495897a5dde1e53e212a12e58e0f32b7982a67a56a129f31dff1f)
(br 119
(br 138
(k 7 9 0x4f48f1b3f43fe124cc1c30c9997895c45ea11197cac4b98e8383a848384bcbc6b95ae445e22173057ea0e0e242ae4a11f47a85920eaa9997a6c5662e24f110c233c5c61a2e5f5185c9327f1329797841d2fb3964839f60aad)
(k 7 10 0x6b869f6a325a84cbc2e54997bf48e9468d8a31554da648eab65e45c5e65e997ebfc3ec997e972568b927297ab5462b4b99e897a6497a7b097ac444c93d3f50728c994a828e2e888c383d549787751c744ad3197bf44ae122730761bd54329))
(br 125
(k 6 10 0x4ae5e106971dd1d7f91d5b8b71fa88c7d3ea1057c7e222bc20d5e4ac562e14616e999092b157fab48ba5e4bd157f84beab170ad7fa2e95c555e2b56eb9)
(br 122
(k 6 9 0x265722e6162131163c7c1f4999787f1865f20d420bb15569728288f9ac9c97c830be41ae457ab61707)
(k 7 14 0x12b22e63c7c265e6485097f8af3f44ac362e414415172f8af35c341c4414fa59a09166186b262aac162f3921aa90af3592a2be0a998582faa441a642fadc61a1254932af8a87f26aff12f30eb65f25e8b91757a0c594fd4d5fe4cca0c35e61dcc726616217358bc7c799063ccbe45c8bab48bbcc8e45c57a3ef386c557307)))))
(br 133
(br 95
(k 7 11 0xa3bf42235548cbc4bd3f48adc3da5e4bd6ead172294a1998b91655549886b90d4ef2ad4cc1c4c91127e99c1c2ebf484add223f4b728e5ba663a0f27b11661a0499986b9293091334c60e9fa655af51e65692215a5b9e73741e6661c343f542459113e85c9f48b172c383894a847d1fa63a2c979fa4a60ec37a9071731f1e6569173724e2dcf39b854a0c8b83ccc22d274fe0e2b4f39bb0e1a75)
(br 131
(k 7 11 0xfa091869294a943398bacc2648b2868e20a7a9e49517522b90fa45840c362e1dc30b1c20eee44ede8b0f530d0482aab179c8a6c5d411567d18e8b5c883090de56e6b4cab425c22c8e869e43e94a4cc8b30deb3904b97caf86aa55a22e45adc8babd7275)
(k 6 9 0x25e0d6ad4bcfeb70b745d5a22e773aabc22e7f22eaf898ad31d178f81dd3e1e55b1759c3406b97adc6096e5c87f25e6b56b1e265990926484b1e3ef5)))
(br 122
(k 5 8 0xbf2561432b13250cbdde0f61de794fc244fa663e2a72f4ac65cce0f11)
(br 131
(k 7 8 0x13250bfc4a8ff45d4222d171fe8b9d573470a12cc86ae62f2b1565b8ab2de222a654e62992a7097f8472b24ca625d2824b52bacc362ead0f2849325088b9e486a930924298a655a264a6a8e97a8596f3)
(k 7 10 0x9f3cc84bfc639725f8b90a197afdf3130bf798b90b75cab62f0d1474a9720994a9431d2224ca7d36284c35f8a122f1b1731117213f1726542fd17250b2e5648d2f23e95a4697c449bb0ca48b99e897c2425e5e9930e6eff12f8f899186b9aa9598690513ea3a4c5d5aef)))))))))
(br 92
(br 130
(br 103
(k 7 10 0x44c9c31e4ef512786afc3ccc123d520af46c952a23dea3e48d30c2c5e6c70a560a22a723614aa7608c347c9c6094d88c5e1b2b22e2ac952949d96853c8d0d7a92345dfa21253a2e7525e9ea445293a294fa13ac347cae22ef)
(br 128
(k 7 13 0x1e6b10ad89adc61844ccb47c34495663d54f3f5b81969d9092586add7f2716e2de7e5f8f32acb74a81ea8d535419fadcc3548b130c4b447ab67eb7638a39eaab037a34378ff2d9fadd670705b9329d2b44592657c1ccb90858986ad638b11219dadd66ff20e197217f863b2e4648c53c9c90c1d562b491b0423d2690c1d86ef)
(br 133
(k 7 11 0xad0ad53c9d1724ebf05bc9d665fbd42fcaf589560ee22deac70ef1727f0d11e5f95e435ea21b2745cee9106b63a1a0fe579ac579de2ead5bc4c5f8fa2928f9c93f23caf868b330d062bc9311e57aacc30fe2a4959891e1fd6656e1ab7488c30ee57c843f8be57c5c23d864c48f5bb1c558bf23c776185d14e5f0bf5b5b87f2be2f0d5688ab1ca495f210af9fc35e707)
(br 138
(k 7 11 0x5bcbc958a72c9474ae92274539f49316ecb909331625b95f174a92b11a4ebcc61ab5522dcc308f61cac2354e2927d49bcd8e3fd2b59c1c32d073ea7a4bccbaa84985965ac44454e41c9919d26444a52751ec395849d241f43d9662265845cfe591f526b124693aac9ea5648d2ba4b0d5aef)
(br 88
(k 7 12 0x5bbe4b316e2be8f170ad5bb1c28f215693a29cfa4cd17117579f52a4b47d638a71fe5bd1d6707085839fa29293568936594d2576d11195a0e4ad968d20e9d22629c65a4e56fd12b14e49d24fa11ccbaaab68e1fc970fa538a761cac97c4d2712e53c8e7aef17e49d2b839237786595ac716e3fc1c22d6ebf1174295a65bbe670d)
(k 7 11 0x5fa94116bf23e0e41ddec303ba4486ab6262632145c3b9e70d83adc48dde2cc4e64f0d3e56e13f0df2b54c1c2347591bbd862dc15a5fade4e15ab78bc34f51566196e498ab30cfa31d1e2ac548eec308badade1b070ad4e491a2efd0eb0761bbe66a7))))))
(br 122
(k 7 10 0xb343456a949910d3a8c724e839f63ed8ead8a81d626c714f0d85c448698e27e9788f95c1c1214ccae2aef88b0c4aa1a13252bf5de14ac78592b3ec24e8b3aa570d0a728efb4ad4ac714e4c89993a462765e2124ccbcc395bbe22cf)
(br 126
(br 124
(k 6 10 0xcf8bc3415eb18bc4c53845eab1328e14e859ebbd6222f138588da2eef67a4424c58a2ac3779151155791577ac62f2b19619f3745e1af3)
(br 136
(k 6 10 0x11733c679fe048ac59efb44e2e8b1feb31f68991f868c333c7d91f86ac50a3cd4a30c992268aa3ea521a7da3eb156b1c8a94a26a9cc5d624ac53cf445e5715618b105d9a84f66ab142a459eef)
(br 88
(k 7 11 0x10147c19e3eef1f631e0e1fdde10a48bec33c7d9f170ad8b820e2e9531cb383883a548facc90a6ac7808a6c1d1f14e5fb3c8392224d1f56c5e1b0b2320fa8f967358393911747d233577bfc12f1f45d2a25e8bc658e19f3747c8fc5e1af3)
(k 6 9 0x29e3ef314e45ddec308ba0c9b8a78fbce1a7d90177b3c7f907406163ecef67877b0c4aaaa7790b80b3c8fbce6a991de11786ab61620cad7f886a0d9e19e5f8978fc35e6a5))))
(br 134
(br 82
(k 7 10 0x11111641d8f0b1164ab3c23d8667cac618bf41e1620e60a9e2e18247c459e830c72fd1f8890720ec723cbf85ab46386f10b4aa3e0e1354460f331069f863c666f0b5f8588b129cc3aca425fcdd9e12ecf24abf29e3ef3)
(br 88
(k 7 10 0x41ccb2dc6596e83a142dccf45eaa33e571117e45bcc8599e8b917839963e5175b8bf31c4bb3cb712e5796f1779a54498a727e8b893839fd1f29abf858c712a42afd1f798c70539fc93afd16b717e17f0b47d8e77a1622ad)
(k 7 14 0x89c5d0726e83a2ec312b8d982cf11583a7a47e4220e67a566af311e47d4e13383bcc5f8358f28997f3313f90a269ea354e41cbf0759f97ea785ab56e1ac5fc2c5f9de9d6183ac843ccd20eef33aafd9f110bf6196e2fde6494c127ef30c19593779a559ef9)))
(br 138
(br 86
(k 7 10 0x12122ea9186c73bc908ff2fd8e7792a991fe4a889a0f0b23eff3cd8e141a4a3e25526ff77a943ccff3ec65a2e423ed1f8b8859e65269a8525e7fb2d8e29224ccba0bfddeb1090bfdf64bc2fcfa3fdf7218387dadd52186fb1f66b14abf099a77217dac58e4bc90aac4be42b122e56d2b45b0ddf11)
(k 7 13 0xcb1df3d111779f2bf15e5b987071fe8b9863ed11679f2830af4c8f91df11618f91f71167cac41d630123e838cb47d072fc83c449512f29b3351e0e8b90883ac511958a312eb12562e7cbcc7c925225f62ab11779111f288d55255f85397e77d260e44c2fdf3250977f99f112167f8ff8bc1d063bc22ddf1117e22f1b1264be2f1177be488b3e5631cff47c889354ad1e0bf63d35422fc958fc1de6a5))
(k 5 7 0x202c74c94aff11f83a024c94af30a95b8a945c83bccc353a3f11))))))
(br 122
(br 103
(k 7 12 0x22282c9c2664ebf1322ae47a54bf53c7c4a812580a652b1d4443693a4ac154f2b1394ad4e5289f20ca72fe2207da9632bf8e8a704593f394ad4f2782c34254a5538a52852f03cc7cfb52a563a1f6a129e2224e95a9e0ac721a254a3808a313ea728e1d49f53c8c4ea1a5f89f53c9c4f54f2b8881b49d22622a710d53c9c4a8891e53953c8e0aef)
(k 6 10 0x11f07053c8e02ef04fc9d3f8289294e59cfe0218f1341c9920a8ea1aa713e8ea1abf08ea9c9993ace16b711110d53c160e4042955a8390553c2d8e4ac4cd2b0ea99a032353c15dec3))
(br 86
(k 7 13 0x414cb0a78fc348f8a782c0483907202ef7f847898c5d0d53c1cef82aac3cd3e3cd4e0a75fc3616a51f6295110a763c160e44499a030577b0c8b94e5f84292b1932c32dfefb10a4ac058e1df1132c891de6391f8bc65fa31cef0fe5393e27ca55fc2c41c13f11a2a3a52c7d4e41c4fb2d8e4242963e9ba9d7ef386877861bbc88afc77a1aa7a2a2443501638b3435df394260ab1)
(br 130
(k 7 11 0x7cadc4a888ac5670713e41d62cb09eb0c9f5399e19e8d067a7e629d44884996b107c93f2542b3d2aef0a75896e4f9960f35b93ea713e27d6e79ccd0b5f8c30a72aeb132e669f7792b2222a50b27056d0b2745d3eef67c343bd963fc86add6610d5bafc6596707166ff16261bbd3a2dc5399e5b9dc6790d2cca75b8893bca7589328519e83a4d2b01)
(br 126
(k 7 12 0x9f31cf920250bbc4fa02b30ef31d62cb10d8888b91177d54ea41c30e62ef0bf679e63bdf30d187019a89f1dec311d5fb3c51c9f778cf5fbe64a9d2022fe3a1331f11f4cafc8fb2de60758f9f71d2fc3bbbd9e17e53ca4434fb5f87f9e6bf29e3e5b24c29e3e7fb2d620ee42d42bf0cf3b942ef32df2951864650d67853c646910e61a85de33cf91f47c99f250f38fa5442d1f4f93347de70d0f353a857ea5)
(br 134
(br 82
(k 6 8 0xcf0b116311678a72c458b3d3eef21623a85a0c47d4e29e4e9f6790b14d4766e4d441c460f331064f93526b4953c7de6bf)
(k 7 11 0x5fc441a57f1d1dec319629c9badd7ef3053bcc4f8a4a7cf334c4434c757ecf08eadd666589ac2c88a3acf3cd7eb10b35b94e679de5fbe45383cd4e816782fd02b733e3a29c43a3abf08eaa50acf11d5f90747d96f35888b89f59adc53a16bf0b129d3eef02ea857e22e9f77b3df295))
(k 6 8 0x24d2b192264a8a727c53a562e7c867c658ea10f933e4a2c4a726f0b33c9f92b4a93e63c7c7ca8632bf))))))))
(br 122
(br 94
(br 103
(br 92
(br 91
(k 6 9 0x20b2520a50c2421ea192a123e525080a84fe2248d4bc24d713097c5435c85322864a08d9b9ac43d374bcfea184afc4a66e3e5051f34d446564a47ec444ad2ea5a0a87c84488894ad2e45c265efb)
(br 121
(k 6 9 0x435014248687713c974dc848884b9ae2a12e3ba84639374bd2e6b848c34261b2b21a8889b2be4a15e4bc853214795c847761c7c1dd3a4d884c8d2f22230c9990c7d2ebf)
(br 126
(k 6 8 0x11347c48c8c4191f48ca44263e7d93744e47211de0d6aaa66260ee5552e9930e3e27ea39ec11697aacbdf7111de5fa168989326c4cabc4861261a5e3f01)
(k 7 12 0x1133ec3ed229b12725cf24e522a118625e977da742fd1348a42809154247b9fd4212b3e5431506712995a5d430901ac834bcac9184a1f21978912123ed3a651214e923551094552ea188a644ca2a889051f661c44414d68f882a5df72f90891a5e8d07da5e22791124952f30c1612ad))))
(br 80
(br 99
(k 7 9 0x448fb30cf244c77cbe13110f9202b542626445f6b72120f3111393cc2656f326e3e509979312bb1124a44e66f9227093090112f10ec344c4485a26f9a585a91711226f99392f4750b2232b12f88bbc88a1697c7cb5a5e5bc4e72c1)
(br 78
(k 6 10 0x22644e4a7dadc90a2af321e859279090f16f131df277cb0421d6a7d87b2dd124ad0b1de7b9485ad2c4ccc28aa1c899f6b70bf3bd6a45c9c7da5df21de1de7b41a1c8fa5d8711)
(k 7 12 0x3e64b0110179c8426602485f2c114648ca5608919dde7091015a897406132910b4a4f35a890ca47d92b3bd867912b94ad62215b374444bbcc4dc4b96f2997a2279cac5ba035312e4e5460ada2cbd2b88bbe12811f68a8b70b79c8a32de4f115a84e66eb714d9bbce12425311de7cc9c5bce5830d)))
(br 96
(k 7 10 0x4fc1482ce5013e43ec61a127dc3447c8fb0d067db1d3e4dc88a12fb49ab480a221f6127c90d23a91cdc7db1c3ee3a91bded24049f0994fc444fbe4575099bbccca485013e4732750d0f97db1eaa13b4755c978594ea1a8721af7099a4b3942656426267db1e0a9b)
(br 124
(k 5 8 0x798f328d224dd329b2520b598adc87bed3a4850125e9392f5a8915bca49892f7da7532bf)
(br 128
(k 6 12 0x105638fd94c94b514628c51ca57e56c243f4f34d861a133731d5a89047de7211e70923b152aa0ca92a132342cd62bc978fbf48e9253cd7eb59b9091de4fd235f8a38fbf493ad65299)
(k 7 10 0x791f6779cc9b0b52465225c7d8fe712628fa0c4f92e774eafc309153c8569e737107294d9152468acdd295f8fb3bc242972dce73725e416725b913414444d72f4bb1c146f39b87b12ea39482270597ab58e9b1232d65e1dde6398ef94afd2309))))))
(br 128
(br 95
(br 84
(k 7 10 0x50a3f11050a3f1123ef39988aa428d111998b721ca6a19291f46d0726ef3619d43cd064588b3cd965b8388ee41d54439065913f1f4ca74495539389fad5098d899c1d8626f5d30d0923e9ba7f2523692a12699185bc951b24a31d6b2718f1f41c46eba21d0718f115acfe161339ac7c8492390cdc9989120c8d92863c75255acfde66b)
(br 92
(k 6 10 0x46cb730c4dd1f35bcc18de70908b0fe99494c32ddf22771f79c545b9864d490a6b3724b3f798948999a9849785bf47ea160ba20e4a611bc418ee99799252644dd2742cd68b5b841a643fa8d869d)
(br 76
(k 7 9 0x799291e71b7e90b84a5c8dc548d8a18491b7e8f346e2a7f22a42c7ea1290bce6e2468fa16fd949370b543c2cf30875aadc7ea2a98a3e48d427f8d9841dc92a0c8da4a98a1cc21dc8321c4190f4b2aea5a66977e8f352c9196e4953f271864dd1f79a5e420b730cd638c4491a4e92a36f93ce2a9d)
(k 7 10 0x2821fa59998cb2dcf33f56a09723f4b85bf49f8a5c2dfab594893c943ccd6b57c91b31c2ce6b9bbce1291061bce4222239cfd2113f8594151d4b25d86fd9492518e4ec544391127f2535ad5f213763bce12a1))))
(br 119
(br 130
(k 6 10 0x1111972520e65ad42ae1e918ab31e4a1f455a52891272aea694a4c32e46619ad522acc75ace41bd3643865967274f98648d275598ec1)
(k 7 13 0x51a847baa42455613ec109f7b89f5190ea99286089d8a915304a94d966236fd30542871361fd262cca14393ef74c8f728cab27c46d325048389b3399753448a354a1d6a1397b92b43a8451ae587111820ce3dc4460c6c8db2d0e236b5236c14a92710e2ce9bc5492b04fe30c6f35c8d46f9))
(br 143
(k 6 9 0x48451a229f1230f70b89929424991e64fe16b95190b27e9cbcd2aaf0932acc327e22f714730e2222615f47a5a5616c7)
(br 135
(k 7 9 0x7741c9b2a62d636b313e54d6e46d9654e0ea33dc2368724ab759d670b05a9de3613659c6d5e44c4e913a0acc5a972cb5bbe483a2616f1341d7241cf74d84ea7c5493ab76585ba44c10b7489825aa245b8b793a756705)
(k 7 11 0x7d2d4898c1599bc8989d658378774ca75669f20a4fde61421fd2af342e6e6582826b9fadc6095a49d6f0b89b1c27ccb1233f854aacc74fc4e220fecb24eb382bdc142f36383ccc3252d56e0b55056e172b79fc149fbccde4545596e90983050b782a269f98226430cfdfb0b2429592e63850b1e7ef33f81532535957053cc8d8c363ab4b91024cacd5f07)))))
(br 123
(br 136
(br 92
(k 6 10 0xbf2cc4d897a663e0d72f25e997790f4bd967da4c45aac274fe488a11acb34c8bf434b34591332c2a70797accbf8490f21f2f7dadc878c72fc8f9fd5ac3)
(br 80
(k 7 11 0x266bf25efb0fb498fb4f9871f0b74e8b328cb741ea630cb727e1b5b09d54a524cc9485f54cbdf65853d0fe1fe1a4e9575b838559fcc721a5598e9f8f9c43c93a47d561862dd529d123299f84dcbcbf41c4f96efb63c940f6bf0b7639fe8e488b72ad5a1ec3fa7eb72ae3a2acc74fc4cae9478a88ad054515686ce4fa0899ee8f2909327e3e92ab72f8489327d6a4a53256c8e9ad86ef)
(br 84
(k 6 9 0x55c7463cbc434f69f09f3ec4fb0e1a27d8ead035a1a7b8584ec3c43516ad6184ed9c4a6a6fb1f70d5b822d6e9d4fafc43d2f49894d1d3b43ca9cbd6ecb)
(k 7 11 0x18e4fa6cb332c948ef55d2c44ccb25eef4085bab58e61196779569725e4f8b32fc9a2771f4bdde1df2f659cc3c9f627d365999616a8ac3c3cab41fd964557e3bc3bd0f2f59d4d0217e4bd66919490f0fb47c961fc77879221c4774fafc2456e4facd3a99156498fb2253e31c97a4c8723e77aac489322ad0d44a7d362aca9a162654597a1c4893a4cadc489324e92744a7d6610e63cbd96c1))))
(k 7 10 0x56c1c41e1a6392f28f074d9255f89498eb718f2f65c14839665f84fe73072fd220b759a4495861c1e1a5989125ead7dc860ab912b1332718e4953665aa60a41c4f89fa860e2652559c2c9285ba04c73593330e1a16e44a6567059cb0443d2f59850923255f82ccfb97a47490ef558ad24497b058e25f215cc945b9de4f8c13ec6093e1cd6eb397cae0b09))
(br 133
(br 95
(k 7 13 0x5b9fa9115b938c72760e94883c544560e9483b92241ad44ba4e9fa4a75322a622ecf15186fd0971dd324589761a757228e79d9c63c9486a2c4f91622d6e1ad2323e9f4ca75531110f8a9251531124af33a93749c1665e928775989f576629904c9dc8b4f915293114c61eb72624de4af34ebe415ab9b38ad9726187a3e0c2b915a79a043092e912866e3cc574c28aab58f09)
(k 7 11 0x27c2b4d72f5b85cadc474fe4fb0415544a2e224be12ad63c4c2a5090774ca12b957849b0430d5260a12ad186b963c7c43435b1d5223f0d31c63cfd421fc25f394592f49b1d822828f8b750ce454889d06724be2b115cc1c265f2266122758217284c7d5e264b93060e49443d3a991392465e87ae42465e2761ef905f1129f9393997a1ec12ce87c256eb3))
(br 138
(br 124
(k 7 11 0x32c8dafc659424c9e613e993cd3a13a9f5b879afccb0aaa253e5bc4d8f2f1e63ec27d3ab35b8a30714fadd7f2709b889e66584ccbd113cd5e1332f13b113cd7e13ab3112cb13abf5bc3c9289f555321372e65e9932e821272f2e41fe464bd26a35084ba8f2328f274ac46cc72750e2753e49cbe22ef)
(br 136
(br 92
(k 6 10 0x30d2b1fc61a572f12b8f8a31667d9e60eaf0d60eb2f43d660fea18390f7dadc30e3e23e6b97b1c12e939784bcbd3231d86ef0c379822e474743cb730cfebf)
(br 80
(k 7 9 0x4ec1c7d87f4945f83adcada4a2dcf34eafc41c61a0e95cbd0647cbf20e95cbe4ac708755897256879188389d3da1cbfa3895a1c95c1cc761939099438994b9cc4b897499413fa0461a741c52661b1e5eef)
(k 7 9 0x31c9f21c639de7b28c5791b4b8fb5b92f63ab44f96e4bd8ecb16e38afc658b393859a761e24aaf25e3e13659a0459a760e46ca4a043ccd63cc9f38883b0c9f41a757e4ad270873fc8cc31292750e2757f470ce4ad39556528d94b4ecbdde99)))
(k 6 9 0x2b4bf15b070978f8a1839074d90f31d96495335f92f43cbf063cbcbf50c1c15d7e30c9917b31933414bc7d7231c5fa5e95c1e12f3)))
(br 143
(br 136
(br 68
(k 7 9 0x18677156505e66189977a5c5c8779187b5584b9532179827ae45ca0e2e6ce7b97986af1092d68e504b5558b92125aa6ca08a1308ef5aa4e5e20cad61b1c4b9133bcae8687b30d564e85f19c418bead28e0ba6197a6d8e9f)
(k 7 9 0x12f27cef0c109ea997b1c8493225c6b28d52ad13e1454bcbdde0e241987211824ccc338cbd8ea112e51d5e2a2a0cbd8e25df60494bbf497a4532106c761ae4308c75a897618fb2d44bb0e5225c9b186bf5483b92e25d861dd3ebf4c879a5c638834bb0d729d))
(k 5 9 0x9cb1c60827297a0c343095249d3e2a57f0f0972fd5230c1124e9e52f415cc1e42f3))
(br 148
(k 7 11 0x41c41e42b9113978bf3be364748d9139781de8ebf93a456ef905bafe4e28e95ade0e7784cd552b1552860e779ec2a7474adf6b7979073bcbf61c440a3a56b997bec1f7114265ecb5b8cb63843573051472e55e1f6b928450b0e7e554c718ecb2e49592e63a865f11839110b92a60a88ce488bf4132a195c25de93)
(k 7 9 0xf312577c14236bf12f63b2c618b948c1e0a21a65b1c2e60a86afc939722bc65afd530779c843cd8e21ac177be43cc50c4cfb08960a5ecb6392f1fc5cabe0e0d64ed069930c7d898c9d329f05495cc383bcd7f11))))))))
(br 96
(br 103
(br 124
(br 78
(k 7 10 0x9fc350b2b12d4bd7e9bc2c51e0a8888eade5efb11d16f259fa6e4765e1f492a3afb0ea475212ea868f1326a3ee5e29cfb42c3c284a39b82f92f43a8ea189882cad1e51dde44c43a8495a3b0d2224ae0a8f53889d1c319170f14286c757f27)
(br 62
(k 6 9 0x4dcb749d46bf26c4056e10e4996f3d869135585bc650b4bc4056f1363a848ca1a11940a1b275193710286c9d7e42d1d0819ccac4dc8185a1e2061b279e8ab1028f27e4e502a313735ade26a7)
(br 90
(k 7 11 0x44d2f0f393a6e97c6420b2780c9443d378ca4a958f315195a3ca193893c647dd44bb4d09323cab5c82ec054242d0f21e23ca180c9d7f2d17e7d91350965227514051f1d12a4e5271424e52b333085c9275fa0439a7293a56a30d)
(k 7 12 0x732e64a42c53c9d13bc9ac49e5620aa78ea1689a3c5b8ba42d134751e1b46197572a11725394b4e56efb27e9ba663996b16efb4ce720818793ea793c344d8fb226ab21e89a0a9e90f968f386a6d724345d226ab256266267dadd4241451e4b1321e92a4e4ad27828a3a7f2549c5d89d34409724790b26efb28f1392889a3ca193cf4bca7a08f4fcf64f0d10f3ee7a3ee0a89c754e85))))
(br 136
(br 99
(br 86
(k 6 10 0x23d4f2710226e5e14f4b2975590c7c20a79a9cd29789b25e834f8f34bd872b16b4d94e4f852c74b5a7ca5c2d1e15530a6c554c22056a8f97c4cb2a6644e8e11f337b91313e3dc863efb)
(k 7 10 0x4963a4951324a459353ea515d4863a5347b9090ea8989d74da3dc3688e9a6bb134853a2662d6731386a844bd361364793475528c312b61a1445c9d3ab90da47dfa1f7498e875204792764207929a69939659f89da3cae0a52c4fd1ca3a4f6b04e6966b85a3e26a7))
(br 134
(k 7 12 0x1131f627e26772dc204fb4ad134184aea281568ad2253527244a153ea72326196a1a45ca7228e32812728ca7d4f1f2462764ed064fa9e3eef2762b51d2153999bdc95850c4cbf4f8bf4585fa0c28c2fa3d02ad27d6a11640a0c415394ad02ad226ab91347a7d4f27)
(k 7 11 0x3ec93a7422c995f91353849e26a7485560e71f0e6fb2745f893c4d1e17f198fcd68a9f13f9186913ba4a7e4e11ea751cf728f1347c27d4e27d5b27558a1102ad0a727d6a27d3a23d2f0f31f569cc30e464263e2b65e8516a29ca13e89f4e84093eb50d223d3ea756c9e8a47d2b4bc93a2c25f5d369fa4ea6455ad493847c8c9cc7c8095b272bb2b34a9c978569cd3927285919471dca795b0d72ef)))
(br 130
(br 119
(k 7 11 0x84972a523284ab49d172569194e86744c9cc9c9cccc4e97263cbece5914e5191925f09529ac5392a25a815a8979653b3113a4960214e7514e8116b2d22692ab6720ea52d749d27e9c88193a66ad8c852cbc56cac99a5f1384a3c8c82053e56cce730d)
(br 134
(k 6 9 0xfb24ea724e894843ed2b9f91d4ae4f1923a87849ab48327e4e2dca510f539877911e7bcce562d427e4e9fa9e264fdf739)
(k 7 12 0x26684afc23e1223d4f130b529cfb4f87dab4aba9ea616a9f0f74050a93ab4255ee4745396a4e64aad93d4d1e204691ee93c653a23cfb30d732b24e173275f8a727435ae6564ad3f1364f89d5bcbdf721034cc64e40449d5a3cd2f5cc853908fa9a7e54d1d9388f97c6456c265629b3911e80a733f23b4716a9c8ad84cbe264ac9cd1c9ccfdf6c7)))
(br 142
(k 7 11 0xa9c66ba4cc051e4653a951ee9383de32a52666a47ca3c4d564847b94e93c653a9f15d29af78c844cf74f917331eefb9c9492263de667dce4d30d0959e60247d139c88f937869f61f47989ce41ee8f9ba560d639a563e11e7d8991f7dc654a4dc86850ce62733226b524289a9c28f139cbecd2c7)
(br 154
(k 7 9 0x42d0f0c3569e52121689887a9d2d86ce414f0b9ca1e23f3315ac3216a779c64538a73e8ef4dd1321618de71956c24898b923f0b13e63c4c89c36720c387bcc2fde629e730b8c90d27c89b1cef84a9443d130c3539730142d2a0da7ea9c8f12111f1353a753e405de99)
(k 6 8 0x1134644797301139898f728c851b447a5602ef08f849de26efd4e64227d098690f424959398fc35e61e71908f9b93f11f4d89a3f3927e44d1f9cc3616a5))))))
(br 124
(br 128
(br 119
(k 6 8 0x12714e91a3d1b11e9d20a9e8fa21d3a48cfe48c90c6ca9a7b2753aac33911478a129c96a728f91829cfb392a61ec3)
(k 7 11 0x10aa71bc1329d59a7c9e84ed753d8991d1329d82a3c2ea4629c5991e9d4f85391d929329d0e6b506b5a84598c2ec1487077a4a653b275bafc8996e2267f23cbf9b8b323cab09d5fa7e4ec709d4f96e02fd6f2d5164e9d5a91b2744289927b054e9133eadc82aad4e2568f26a95a9d870f))
(br 133
(k 7 11 0x97a7b0f3ccc713e16e5593ea163c4c4bd6e09b5b274b787acc44e7e4fc4360a22c8389a7e4e4f48cace9ecde1ea709d4b66e13f24ac743907470ae43c3c97863a1e6ef35284ec9c2a5274ec3cf35b8639d49fa1e54a7446cc73a8b3435674ec9d3ebf)
(k 7 12 0x44c6193eef13e61956799278284b19ca12ae2621c4793a86a7c23c9d82a1ac37785593e1394fa468eade1a11e474f34e93f23d0a23cfb52ade0b2710e05b91a3d3e4152b6189cc8c9cc9d56ef0b7474a2c8d0a2222a72ba6adca6aaec3548b7282ab1565bd364e13e5b88ea1586fb2bf099c8b3c8d2779c3e7aa7)))
(br 121
(br 99
(k 6 10 0x14b0720e65830a7d7f0520e6597f110a53f9054f8474d6a55fa9c11649cfd2f8393f13784a957f0b1374fd272a6424a97e4ad072fe2213365a7c61c1c5fcfe0b01)
(k 7 12 0x12112b4854b0d24230ca586c3c1dc951e58611961a565620428e22c312aa58684e9faa0a642a622c312aa590c7c4060e21b0711d2961b0f53adc5388ea050b04a93d4ea58689ba7f0b13aa52321f51d53a021dd214fd3a9954afc21aa78784ca42879319fa1a9d29d7e484950994eafc4a84e5013ca32951453f4e6bf9a89cc7423b3d9ca9457e7220d7f118687ecd4a524e399531190a9e3e9f))
(br 97
(br 130
(k 7 10 0x31c2e642fb1318589f48c98939869f73f7b8952a44a9530187a9c9f89d63901479014344051ec756933139afa1f2b1394a8792e456ce58e27afb4c490a72a88d30d54cfd4f0709d2e452a3e5691907035c96564e60ea79993314e2d4ad29d1f2b0a5a3d4f238086b13b3113999c35eeef)
(br 136
(k 7 12 0xfb2dc8097247d1f071f6838ab8fb1c4f98e31e0e27cc72b463ae5f6f7043cfdee2ae3e15af707d275331f0834c90f0f5489ecac90c7c8690d999f68fbdd3e23ef72ad8ea725621e1e31c0f2ad27d564c8569e51e51a9e3e47d234ac8fd2e02156ad23e14e46a710d1529d438b94ca85eeef)
(k 7 12 0x8ccfd4e13d53c7d3f350f752c345c91f2ac839398f9d54ac714a8693e2422755275202995b8f70f711f0b9ca02756390713ef708f858a9809eec7568484ea3dd3e534ab1073ee727512b01639e43de1a23ef763c644047dbdc90a73071427dc3d1f3aaa44f8f743d1f5490f90a654f1d)))
(br 91
(br 133
(br 89
(k 7 12 0x12f43d3f23251d0fa4d04a08535ee9f43cda27e1a23d0d21e81202993e94149487a048793e47a653a4bc2ba8f939414647d274fd97d2452513466bb3f3ac4493a5e232a713b4125a369314ea667e27f3986c144e89fc148cd744e9193ed0502284a0d251927e45aa4ea5ac5fa3c1d6b73f0759fc4cd20df5b13f43c8f2fe5a8cd25331d)
(k 6 9 0x1054741d51923b31406ba9907588a0a0eaa18ea9c8e835a844be2282a3a8f899114750583b1c20b3f2548b53893a9d3e2d482afc4ed059f85b44d274fa9e3b0d))
(br 130
(k 7 10 0x10d4749fa1a4fc28c355284a7c2cc8f1522cd329d31d3e2a441d1b9fa663b0120e08f95cbdf64348ecfd2b1f686a7d4e13e9d09f4ec850d5f80b31d2664b3f08f8e95b4fc9d2b09d23df623c9d4ccbd66f7)
(k 7 11 0x2951d13f909d495a421427554c3c44c1d4994eafd520a3132bfaec9c93a1e7d13e2fea68ea156644d8f010a14251304fc953abf29cfb54853c7444d3b53a7e1a44cfb6384868f1302c9f498a168292cfc4fa3aa08bfa389911ea7a9c9cad9537dcbd66f7)))
(k 6 10 0x434f28ca9c598a3aa6b34354f0f18e8690f11f2759bdc6391e2cc4354f5387c1c14f0f1479296a4c85323d4f27127a9c1e024ec5990127d4e29d2556c9c24aad47c8deeef))))))
(br 103
(br 124
(br 121
(k 6 8 0x13a5a847cbe122128d27643372221429d9086b254b58a8a12428289797a361286cac848b59f9370734ec861e4244ca7447ad65ebf)
(k 7 11 0x10f44d1945509584424ba5aa84509f7211370ce8ad1df605d50d1e261092ea842fd0593c051f2520210b01938bf878914252f4962622b2512f42c26564ac44d23372570f121425222161f2f7dadc3bcfb9789794d2aa50cf68f098991317f4d4356a51c5a8977dcbd212fd3b11))
(br 136
(br 119
(k 7 12 0x5aab4990a520475539194ca125aa3c95885272908f2ad5393948532272675a9a4273134c913849ec5287528495a9482ab6122744792ead4c8a10ce56a4c4c92256a3d6b2f25e40447ab646294a1274930a142a9c2b672848798aa3e56c3)
(k 7 12 0x7d9b4fd0bf4aeaa508977da744288510b3f3b84288553cfdf629cf749d1614f3f3dd8629d1f49cf7102ad3cd6b0d04293aa72d4d248447cfd86978b530c61c841069d2b58609d418832b539244d75d5acbe3e275092d60b70b47a9c5392f2951eb589811ead99a568f9a4a3a3e7b11e95b0df6c7))
(br 130
(k 7 11 0x4a539424ef0859c8f35a856cbcef84a042ddf60b72055a4ec6509638b5425de910b54782055b2b44d8e77c044cd6b539864fdf627efb928bf3bcfb9792b08b97bed6e13abf13a2444bab4d686cade721)
(br 148
(k 7 10 0x22b2b46b1c8a9099089144c50c25de9922a7d9093ee4244c9bbed8e86adc47d212427bc350623eef488ef085255de63c7e02fd02366f099092b0b53f4a785a1290cdd8e1099e97e90cdc25d865ac7e1af3)
(k 7 9 0x454fd4241862a849fb0142c7e847bf602ef1de8693911ec785897b1d0d798f315a79b1cef8492f0d686bf4868c79790d61bce42a51212432f4c877c0444d8f0b12284a432f56921217017e84088f63c244658f010459646b9b8c38fc85e735)))))
(br 97
(br 124
(k 5 9 0x1e73705091f01929018d90b79afc7d84c9fc22d6e9d5f88517e909b442aa54f0f10191a56ef)
(br 136
(k 7 10 0x1071155690f4eafc10a214eef3538852d49d8391f7bc348389d8f87ba1efb5b87bab45688d79c7c79c3d4e15af715a1ac8346a9c4692e2dd074588d41a757ea91053ec416532b9f90797890d1c23e572f8fb1c5a91a2665e3dc29eb71f568fd27b1511b3913951c7e0214e7bc8c4794f1f8786b18e83a4c13b4b80a2a8f21e50a9e56ef)
(br 130
(k 6 9 0x4a491bbc21539838fb4ac4e61b07639074ad0f77d047784ba760e16e5fcbcef13b0794883cfd2f20f0f21b397bc844ae1e23e0e41ddf01)
(k 7 10 0x53c7c9487526602bf2533f07ea9e3e7ba0e23f3927f0794c3480a5227280a3c4bd1f1f25e56a03073ab1c4850d21a47e429d23e0e13f86a564a643075b828d031f43c11b218fa1ea95384fe5211aa72744091f46c066aa9133a6a824666a4fe530d5f81014ac2d1f3725290c1c20f0b47cbd8ef3))))
(br 91
(br 124
(k 7 13 0x2124153a1acb38acbc25efb29c8d852e0afb44e5e93a765217f2d26f0985a4409d5fc2e6e23c4151ea793bcc4269a485e6424a713abf2ce16132959f71117e44d0a4ad34f38ac3c9284161f3d06f264ba1669982cb50a20a89a145fa4aa946847a2c468b32ea9c23cbf938af9bc945f81de6ebf359132fd1e23d0f59a653b01)
(br 130
(k 7 11 0x4e4a942496941868fb29d1a28f2f1673f4352b12b51e0e41d2b16695bee5f214eca4256b34350a4ad3a20e95a3c57656fb109429114853ab397823e132b12788c343592b599f64ec53cfe1b2146bdc468429528d599272833f638264a759a149d053a1566495528d958495668d90c041ac4b4ad2768307638914044893b41212a0a1e4b5224ed25665061b0b)
(br 136
(br 134
(k 4 5 0x12b838ad7ba9c4edeefb)
(k 7 12 0x1235fa5e6b21f550a9bde5efb2027b88913a8f11e35a3447a2e4a4fd5513aa12267ba3c47a354e0d68d25f2b8490f12b4ecbc54e5ef77daa44290f07597a1f1525e9fa1f0b1220eb2f87bdcda0891fd4b2f7e93f25e6b21e43d4f2124a51c3f8be9143e42f746895a4e7bd7c9395d7bcfc3a9164ccbc3b9217bc3d3ab315a0d67b9d53a1fa5691b2f3de122024fe171325e2b51ef7459f6c7))
(k 6 10 0x48a1e40494a5b419facc84913a08852a42cd2a7ba26912270194b1c9487ba263dd1348ce6830d14a46a162430da090d2bc85a1a4360f3f107908a786afe52f3))))
(br 121
(k 7 10 0x23d1a11aaf9093347e1b0704851a82c3c3b84ba36431f869f2a70af29cbf9084551a25c9b9dc4050b9ba3d3abf7ca648695288a122752e12e9d5f90717e90c7d0f22c4dd7ef9538cb29c13b3342e0a20f3345483c2e5e8f05464a99a3d3a53afd8ea5)
(k 7 10 0x2a6a3acd0d53c3c59bdc21f530a73fd1d66216af43e1b072022924ca12ad7b901202a708f2664e91bdc3b8b353d1e2216a94a032725a90d1e0eef2161964cd1d2b978445070b5f87b24c445272b77888c2ca78788891b80bbc88c3d56f9)))))))
(br 124
(br 94
(br 119
(br 128
(br 96
(k 7 10 0x2d6228da1c3287d5aa8c951f69990a30d334a9231472d2d699ce56b0d24e30d398789b18ecb91c1448cff33d464351b4f8439ee3fd46774ad4248c43a7d9621d3d59947087508fa21c6f35a1b233fd3725)
(br 101
(k 6 10 0x49424cff86a14aa9479294713e2e47f51c8c51bfd0b2d2668291b92891c15259caa42e68e12eb9136c79182729943c8dff1512648d0d46d0e12543cedfeb5)
(k 7 12 0x43c86c9c4dc8c638f72fe3a3dc7b9f62a22aff28ea58bfa9c9c4c8612a5155f94213a874dc8d47252469682cc51d565a993ed0a2473f49c518ab488b342cb64a1fe991277f99c2864621aa193a8d6a2e418f551f53626d425cc8c5fc9d2b8ac4443499a729bc55622e450972650ff509727726e7f93767a6d46494929332d23a96946b52829bc557f1b)))
(br 138
(br 80
(k 7 10 0x12f1fe63972126c75a9866724a6189183cb0e4f4909da3c96227b12e26cce46c27e4b2f398975c85f9fd2f12624d365f99d8e9919e2e43fa757ea31fe0bfa3a568710eff25e4bd4795a4ce62fc49cad721233fe720c325a3a1ca392597a4d8ecb)
(k 7 12 0x4fb2c2e5fa519971728a348599e54b2509365bec2964a2bc935ca641529b2fce228cbf32e1a0e663a0c9f10d4fc6c294d65988da7e1afd0b3a393e9eb2d1228d0f5cd044a8cb43c8d9fa65cad720b999bf449d3f1b1591275527e2e2669f91b2e1ab114a5f9663fcab3e8338f665a5f474ac45d2f599233d8ff65cf5122473d1179e81fcfb3d91a4f0f1261f4fb4bcad7311))
(br 103
(br 80
(k 6 10 0x21cf74ec941fe7f8492f12543c6d6a991098689d9288dbfc9d5f9250c34953a548675a92f24b3784c74caa3117aa91312c63c44ff92a1ac1)
(k 7 11 0x3288dcb48942a0b3109f54837a8d2227c911f583250f62a4b18d9464dd3327d830d09696b1b28a5ac44fd9885aa6427e6227622a90fa9192888a8e1abf0b5928915192d13e5a93a48c9458c363613635a4427e37311630d7e820d395189d46d3f251464fc35829523610a4ecb622525311174dd55fab9))
(br 123
(br 134
(k 6 8 0x61a2e910918bc4426d22c109b286728889b609ec87a6e139a9b0e4e0a12ccca1acef538ba8c4984e5229724c48a1e2ecb)
(k 7 11 0x12d049a8656fd0cb829fa1395183298e93658b588c7445d264be22fd50d241522cd7248c5d9629442ae6222cd833d0c727d3648c4ec5cbf12324c7b4da2448d8295359131569144431cab4db04fa13f2f1634389d4fc5d6651c24c878b92f51e13290c133996888339972b849cc26cf651d1d51a7452e261dd46ab1113392f2228765b1d4325))
(br 88
(k 7 11 0x1969508332ca35aa844a53932e625cc141334bcad7218623aff31d6a4ad1384d1c32d0e26d3e2e4954bcce62fd22e2730965891609fa1124dbf44db0443848c5d36cb99c3421a7f90d8bce5665c9394242a4858bd162203e92a4fa162f391458baa423aff9b90e27e2f0965893a748b91148d0e49d234fc35833d)
(k 7 9 0x1051532f262950aaa46364adfab90fd425722e444cc48298e71548869733d084c95125ccbd22cb0a922e87a8f093284b98f1d23a9ca571708731e4b0997a84929258d841cc452e4a61a84ab9868b843a850530a45fa434b32548694792a858246c4f9314292efd086a7d2a50b06669d))))))
(br 101
(br 123
(k 7 10 0x10f5cadc1e6454ff370b982cae5e142f35f92f1463e94750cec9c9222443fa863b377fc943f85bcad7e2dd2987892cedff0109b99848c74f38b82dd424dcccfe1094bbcd7e3cd172de1e45c2acec21e48c26522fcb58e91d92cddff0d)
(br 128
(k 7 10 0x14710a7da0a86a7c89849aa48d9475ca660a1fd7eb71218a97e5551527298ad44b68efb2ae2fe8f258d83fcb53d454b54964610b2d4951522b2122ab1115a3892aa4b52bafc30485928992862a2cf1149449c35155aa1e76ff)
(br 88
(k 6 10 0x15c828ca93454959054d8cb3386c5ca389ec550e1299ba464e62e8786bfc438fba390d9bafc455314f89da5a98bfc98a7df62fe1ac7)
(k 7 12 0x18f2f21b0f155979099b88ba7b37869471219b8549231da5addf6ff25e21a95ade1e25ec74340f2b750cf5fe0fb2512f5f9fe87ae42465bcdd7e24b2f2fd8e878a3a7a4dc95fea13f8554f397b1c9bafc9da6e4867214a598c750a1cbfa3888943474fbfc2dc2853ec797a1f1317e10e5fd1c17f25a3a7dfe87bed1315))))
(br 125
(br 95
(br 103
(k 6 10 0xb94bcbc8d9734725a4ed2b8a88aa5b478da5e2364391533d1e4a9904452f2b0b58085b48a5a95c6e8e25a8ad1e1e1ec8b25e5eb7)
(k 7 13 0x67a394780c9c93bfc49dfe25c9d22a1125ad255596ac40f643c9e2a49c9796c068f1b09725b4758cbc1ae4e494c34568e187272374724e8dbfe02a312da389dbfe2a22b0f125089a3cb6764b636ff80c447fa1e23b2f49d0f24e87c553a28f0f09d22a5ad868e13b4792c9e02b7))
(br 92
(k 7 10 0x1110858dc050d13baaa371511b49892cddfe23692a4c4ad27158babc80917162ff8889b8db1c8788ba5e57226c719e4a22e9b90523a4c8b98e9b0ca44e2a12a82a444b66f0142a5e3622b171164db1ca292d42a2a9788b3c4be568784165f2b43d3a43e2a24a82a44548af25e5f4984860a8a9ad2f2b6794703ecde2b6114767cac496424952a82a2602b7)
(br 80
(k 7 11 0x8da7c8aa0213b254549351888c0493202994b8c14fbfc3fe0246d621fe4fc0582c727a0c743ad44b98f15449014991d0778e94d4f602ff43d3ab707725d3a8692d296b518e10e63d2d6b2512563c553226c9f0a39949d3d89f26e36771fe671254db1d824dd2f18e5318e6b0ca7b0652fa4c4363a4a92b8aa5c18e2453a8992a1a254a2abb1323a2764b4b5a9dd6ecf)
(k 6 9 0xaf22e2751ba3a7c4e893a6e3068ea346e024ed2f51c2ba5c979478da1d62ff1fe4289f43cff8a88087744c9caf93d7fa5e5703bc053e87d1d3ab7))))
(br 95
(br 128
(br 146
(k 7 12 0x991849b9fe5b8a32de4e690d6185275196eb90ff2de6e1467996f0d9fa44237473dc5bcdcff3084eadce609f4ea8c4eade4f2106d4754249c57662614c846e7f5d2362de7e731e74b1325bc9d22b524e264b7137aa9426d1464c96e615cc541ee93a6e7fa366b4c8c72769fbdc63d1c2bcdde63dc32973270ff3b88ad1cff2bcdd46434a3a4e9f9acf310d9f90d939bd6ea9)
(k 7 12 0x954548a9861121ec7348add6a153552d406fad92b275acb449d670518e59937aac55331b25a49d2b0c626aaa9907b50b0e2a2b72d099284cb1d146244895bc356b11082a64b59f92b7b850cb48ea648ead66ef3))
(br 134
(k 7 10 0x24f0b0a92d64ecf3dc2466efd18e8790b054c25252eb3e6e24b372832b7bbcc4de2a49c489e7378583ce633724ea1678a94ec79cdc92c9deea313a43d121e70b13a3cd52cf98854c94b5889251ee4ad9f09112b55092526e93c2c89a4e95bdd22b7)
(k 7 12 0x4e9257b91109da3c96161ef2567a8c445627b91167818c63a4e6f5889f85cbe0a123aa83fae5432f8a813a9f97c5463a4f0b13ef707d2845cd568ecf92a6422b2f598b526e27c27d325a9668f0b0b59b89d2e68ecf9889f25f1513f0b13ef750bf421f15449ee2a43ea648da445aa859e43c33e4a915c905112b513e8ec944c8614749192acc23a775aa853ab7)))
(br 89
(k 7 11 0x2bc48837c561eb711b28c8aa169f8b91b3061e1fa60ac4a37f89f048cddfe4fbf4123377f93ec121e24a75245fe56d3ea37b887c544fc2c8789f95bdd6f0d10b18288885913a39de369f878a3a7dee3048921a28f252653a9f22695bdc44a0a8a93913944a149bc56830f5b8a326eb72d67b92a8e93b49d674de2a991154dd467bad47b8455473b27b27b38c1057578f742d0ea310ab79bc95ff01)
(k 7 11 0x3f4f30917ea3633de69b1ee23717162f35791b12e26c977bbcd9e274cf5bcac96a2a33c6395e4859e7fa6e4a3dcaf115798af454a922a992164acf12a908a982ade570110f5192e1bd2f638162fdaac5d5e28e7744448bf435a64424998da22554917ea5c84883245154c83dd54aaa45fa4948b9335588a6d9e1fcaf12ecf09bd362b0112280901879094050f20a91679dd6f13))))))
(br 134
(br 101
(k 7 12 0x12340cf44d848a067b174aa9c2523cc919e8466ae9cc142575737cf53f171173cc8bce67b0f5390f21c21e6e9dbfc53c5c5fbcdeea51233cd7e12b49a464a5e6a78789f09f99c8dde17e9ba6695bcdee4dd3b18f292528ca6e91a1dfe3fc3de7248bbc49b1c4f5220ae2fa4c9e9be1ea709695c4190e650c216c6f388cb33528a724c21cb6244df334aa7e2eb1)
(br 95
(br 103
(k 6 10 0x772844d505539f627e4a9d08d9cd4e1bcf3549253ed429513e50a769b850a233f4ed37574c24ed373985193a4f9a43d93e43a864eb5)
(k 7 11 0x34942b514295122409422852aa702b9dc929a43b86534a9e024fc524d32785893c4493a3a47525b988f95cedee9d050ad6022d4a17b91128450a554e24af726e7310f3cd42a90b5496221aca73b86321d43274eadc419e616e79ca54e8592b1e71113b4f9e6a17ba945287bbcd6a16a7bced2b1fe9b937aecb4b6b1))
(br 119
(k 7 11 0x10f27c439864153e30caba1ea5948ab27c11f2388a967aa70b329d0ab11862153948852a32ab30d178792711f3b4fbdc4692a29d0a142959c8408aba166b3308d9cd2b3b49d3ecf0b310ea7429270a73dd1e8dced234f849d1b53a7426e223dd0a29ceeb5558a12d450a55864dc5a92b2746d9f01)
(br 89
(k 6 11 0xf70df1743c43bfc26ef77f8f787aac09ea162e7b9fc7bbfd2211f273fe020438fe855891955ca153a54162899ef4942a761eb713b5384aa9e4e2144292aa78b95f43cff8092745e1616b274adee9f)
(br 92
(k 7 10 0x404c704acad263cc8792799cad3a0858987782a74958ee9580adc51842adcab89895c9d172770f82a9c9381de1eab3ce6e8983cd4249ade56f7125214b516e5acadee214a1257118988d093cad269d27a4d92d11e22d6e53d5e5685828b707f1ed6ea11067d88395a4c0f349aa6567710a4dd1749a6d2acf)
(k 7 11 0xba126c34acf4214775b822d0a3badeae2d4cf88c4cafa0a1e69f2ddee2369f2dcc3878a124cb567cac49d3e63824e7fcce3a87a744a90f9ec056e16f130ee0d6855ba559e12987b0d170a1af93d2732987852a233d8badc828814143e90ab15a89b28412d6e7723a934ab3d4efb))))))
(br 126
(k 7 10 0xb7284b1050bce6ea704f932a1918a195bdc8db3c4dd47678cf8890b16e31d3ef750855a9cf7222cf5cc4c09ea84954fc5d4e22e7fc656208bbfe4a3fc8f8ca95eecb0b96783ea9cb9348cf3dc7b8b567ae62211ef70913e91e2325cad45c91b39a56aacf3b88cac59630c61a52a71865153e07527831cac9f30c941968727e571952bdd42ef)
(br 130
(br 128
(k 7 13 0x11311a8f5bae44756231c91a3d3e4753d11f2b5b92b67a9c67836a3d4e33df69314e11ea77b847a362cc2d5257ba3cfb4ea7cb15f829c9d47a7c5991eab77cec5b9f62dd0f5987306b5b892a74d3275f92b43c31e4b2377cb431d623dd1acb)
(k 7 12 0x53b2c29cc333cb142891a2eb165bbc9692614f1765bec22ea733df64a44f95655d4b3d0ab2cc8f42bdc96b3c4f8c333c9f10aa538a75de11ef765c9445d4e6797e14d08f4fd5d4e7b93a85778ef45c79bdd971905ba3e2630c55986a727af733dde29c9328e4ae5acf7d879bdd96b9))
(br 90
(br 146
(br 128
(k 6 9 0x43b1c3ecb332d46ff14e2553a0eaa1618a755bbc4752a1dea151b3c1fe91d74ea3bcb3888b38ebdc9390b18f479685b13a4d9d86d0eb1d5092d2856e4751111b2d11da5a859ebf)
(k 7 10 0xfb226ef04ea7ddea70b96394e32dfe2dca75fca451c9f5fc2c4ec5b93f1116e0eb1d4fa857e2fcff6584fa3c61b1cab22e286229d77bdc28e75538a114e51ca3d349d50c4c2869642a55f6111899f442a542669a444ffb28874e88723ca33aa85de1f6951324693ab90753b8d27d1224f89d8e84391f4b3aa857ecf))
(br 142
(k 7 10 0x13a2759ea114e678a72526393a5fb3d42fb0954cd3a5894e29697a859e07d679dc3cdee154ff2759ea15f8a72c4529264abdd971918e7f91b67889aac4de4eb727c2233f89a6ecf538ff598ff658b733c9516e1cd9e7732c274735b92767a857f01)
(k 7 11 0x19ea4a842fd9eb91725253a5888b9598d97ea117eb967bec5b98e31d967797e1e6bf4cd3a588f38594b2e427d2a50bbc2d87dcad0f3b879a574b49d42bf67c646583599f1146dde232959f6cf236ef4a82dcef33cfa5c985463ec7d5891146c85a375d1fe1df234ae2251d378d9cc4f8cf479663b8b7172cf50c9d7f01)))
(k 6 7 0x18f257ba842d90a498aebdd43192aa508a711e3fd42f7928c722eb129c5f9fe3fd1ef78cb2c589422c57e49c9ea330f0cb9ec5d4efb))))))
(br 57
(br 128
(k 7 10 0x5e93e29cad63c7c30e3e7b8b529616b4b95a46c377c442f66e254b115a5e962c78f847d62c783c2c9b97e099ae846afe132b7b8264b14aa9c2c5111333553a7e3ef317e14e951630d31e6e2549bc75117d8234ee951622554e4d57e9f111568ad588474ee992c52ac78f8990a74aca43a89917e9f21d6b117786186b4d6127dab57acf)
(br 119
(k 7 11 0x51d2b156bd0958b88baf450a8ec394a7426b1f1432941421cca829422854a56c4586a71661434720a4d53d27622ad618b3285054345250d8bc2486c457af70b94ca0a13ab98897a4191714e41573091125cc468e414828a788c644ee230d232954f88fa133541482af4a58798f829ceb3d8d93f4f6460f29f9d89f21252df69b1ee8f97c455acf)
(br 125
(k 7 10 0x4fbdc53c5cc723e222a125492ab5ee27d8ebd13e6384bd5a9f7b91f23f1141429692889294863f1753b0c8b847d175397311aa84457317a39212fc3b97e8ca563a464a38bd97a2f05137638a524e2e4de431d21a4858e29cb98bc455acf)
(br 101
(k 6 9 0xbf47c4794286a3e4950d26f197bbfc83a2e0f786afd1708ca554f1f7991f16663cc48b93b63c6431de70d7fac4163178f92947dfe424256f384a2f0d11d7fc95eebd)
(k 7 10 0xf72231f14e7badc14ef38f8a129d2a3cca763a944ae220a74fbce3eb133c47de647cf36396e12a47d4af37b847e22ad0a59b8a78fbcd9e0f75ec5d0b0b15693eff5988fbfc5892b7b858a9e3ef31234f91156827d4f1f79b3d7f0d23a2c44792b23d729382858afc2c63ead7f8a12e45598658ab61707)))))
(br 48
(br 165
(br 94
(k 7 10 0x42e0eb31ee5b89f638c767bec11749c7d8e1098bc7d3e18e113094fc7dfecb15a8689f2c51f136cf988ff2c455a1af713756b3e124944d9432b94bbc09b559667f0be4d9669f7b8ad32d8e3ecc34d4b57789b2b59f01)
(br 119
(k 7 9 0x2b488863c652965ac44f83892a9f2128cab562ff0ee46458bfd298f9052948ba3e404f72fab6223fd2916a52c4542c31fe58895948892e4ad404d212b1940480cd44aca5053b8b513b194049a92fa4ab622cf)
(br 99
(k 7 10 0xf320e8fc2c7d9971d197051964ac33d6a82cc5f642c8914b4986c444155a958fb32e3a14abf32de60cb8ebfe3e2228ebed9f190a57984652ab114af3658b723ec333df60a55fbce1b2916a4c88ea22256531f618932e48f94eb52b59f01)
(k 6 10 0xa72fcb730c5fbcc41d7230ca714e5cadc56b3df6232ff65c5c2228fa74ff5f9177d84ec5c2963eff65a7c45cf76188f2fc619dc9f7f84fb2c9584fb2e2ea71ee588f752afde70d0aac456eb3))))
(br 183
(br 128
(k 6 8 0x2cc1ef358fb0c9484abbe76cf09ac7d3e4dd8ef302fe3f354f93123f35135568b75acfd8e0878dad4c377c448fa22918b741c91a0e8723a95ac8cf8984ac744aca52515a59cd5eebd)
(br 121
(k 5 8 0x11713e32d8f1918e5389f31c8b8b18fa9c8fbdd9613334a7c8d2c49f8879b8a799a957f0d)
(br 86
(k 7 12 0x3dc41c7bbbe0aab20a1f686a7c7db1cef888ff1df058484a927058cac445df631e0e47c91c45dec30fe1dd173dd3e52485cc48f89b7ba170963af47da1a5e9494ec7daf61243498bec5266aef8888b98e77c4632cf)
(k 7 13 0x1f66594994a545f9114a5dea12163bd7a41c8bbbd862fcfb22e4fd3b88bbd9e8312a5097a638ff2dc839eebd59c7444c7ba7afb3bd4209b2fe92a586809d88b3e268fafc0bd50ad62282bec47dfecb044cd4b588865cce0aef9888f9eeb319e7bbbcbf1255087bc950544af41c4658689b2fd3d50a943fd967d8ff7791d5563e9584955475051fe2862282a3ab50cb82a3a950cb829fe8ea96329f))))
(br 128
(k 7 10 0x18f110f70994ab1e3e77b0c4a89f7b89f5f85abdc4fa544cafd8ef32229a85fa7cef4684cb1c26622ef5a827cc32e5328e9dc8fa4d2acf12911b43c45de10bb3a5491a162563a9ac4d8e4451d14259aac2563a92a6ac71f6509668fca5eebd)
(br 119
(k 6 9 0x63c7cf74a47b92594c5c5ca520837ba847bab622c32128c823d4b2b949730508ca7cad58bfc12b294191b2230d4f9354644be929ac455acf)
(k 7 13 0xff09f7fa0a5e9e6f733c7f9e667a0a33e26b90c7888ff33ca118f118c8f333e3e1334fbfc29622cf16208794a854af386afc7b8b717a86bdc8f9eec7888a7058a0d5a4a52a5c94ec32f62e31cb9829192b4b90a588c344a63e476762b622c72f59efb0948938fb1c8fbdd7a162bf1334fc5c4ad7ef7094a554e4653f1f7988b93b6389bc957af721a8cac5fecb)))))
(br 165
(br 39
(br 103
(k 6 9 0x88ab44fafc2e52a25446502ad15ab98b827c9b88ab58e26d7afb1124444aca494c944a96a5ecc555418fb47c414ee5ea3f094641ed2f4dc455aef)
(br 88
(k 6 9 0x11741c8389f8bb2cef0ef5e8ef5a8c73e8ff24cbd1de799fecb4acc44462e45e0e47d1177888b1df647cef2ac839deff84ab43be223ed2631c6393e4abfd971922214b113ce3213eff3ce123ce530d)
(k 7 11 0x1fecb17a2e4958bbec4f849b1c5684c5971144a7d7a61c7c45d6e1297dc5c88bbc889471f61865c5de6a720e11d59a1ab726ef35fc2c32dfe0b38ea8445df686c456e0c75094e4151156becef6185397f0d32de60eb1d1f69513e8ec950d1f61127f84ab57af7)))
(br 51
(k 7 12 0xad19eb932c5397e588bf5b858c1dfe3ecbf22eb967a547d88fbfd969f162b30b9224b18f856c1e1622e8fbed9e41489196b1044ad6631112a32d4a26911448cb58c65ee1428f962cb19efb9485fbccc314e56b3e02c7056bdccf7d863c7c24c9f8fbfd9623ec733e02bd09f252f74057a404a7619314642f6628092b292322b622c713e4655aff588a72b48f14e56b1c53ae456bfc80ca59eef)
(br 81
(k 6 8 0x598ff33d7a41cff869012c4cf29dde47ccf19f191f677ca62f6f1262fd07858b33bd622c48fb0d4e3bd9e2f45eb3e033f)
(br 72
(br 123
(k 6 9 0xcb27c5bacc285861731167bbc4951a5ac345099695095a4a4a2ae021ff094a61abd13e8b8b7598f32342cc9f5ac445a92ab186850b0c3b8b988b3dde252ef4043fe1294c357a43)
(k 7 11 0x42d010cb4396eb123e47e2e77a9c8b97a77b3c41e16808bf2dd622e4bf3bd9e1730b4148fb3d4f3f55c41e163be021de9f196bf2dd62414f35390122e3da5e47bbd9e23ea72dd07196ff1fe435e6bf33c27d6253894c7c4dc5d9eefab90c499072fe163be0222e9f17e872dd6245d0b22ef34154e0a77dc5c9f2f453bbd9e1f))
(br 60
(br 99
(k 6 9 0x1311867f8c388c7c2e61a83c2c2b5de445194c5f6cf20a44905589494c62220a8ea5632f711792a568e8a5435e72912b01)
(k 7 10 0xff3bcbf2162c62e9f162b72022f5f677b3c30ccf4aa9d5724a2ce6a32cef2e60a19688cd48cc155a27cef5289923b0120b1914a5b8c353ca52a5ebdc32d3e5b8b72c57e13eb17788b986ef67877c14f31decf5389f20aef20ab318682a4aad13e32ca177a94476329486f23a774091e263055ca5494af5ee43))
(br 99
(k 7 11 0x217411f65ac4433c8912ab198a6412ab198d64226223cd117ba1667d2422622b904d2248899649ac429596f37b8f32b59f1926245e4a2f4b730e5632ca18e85fc35e72909942d7a29cbf79847c7d8629c5eab59f01)
(br 123
(k 7 10 0x9f0b97d9971716eb3156285864459eef16e6188d79894a54b558c34a492992a1a33e02bd13e172fb32e2e0f394a35110cb4aac61a2c4b75984fbeccb435015e8ac4fa2e5e8b72ad66252bd142c333dde4045fbce1a404f34ad7243)
(k 7 14 0x80847d1144cc45396b01ac90b404809decfa490133e3221abf3be522fcb733ca75ccfd5708fa9d072dc27d96ff1febf1624154eef04ac7d1777b3eae4312641cbf858ef8088ba7c32d7e872dd6242cf31df055389f0b92b5f7172f453bbd9e1f))))))))
(br 119
(k 6 8 0x2ac56af4c304c92b1f61a9c5e986f728e958425198fbfd5ab123e8897a4bd3b18f47418b14d4bd0fa3a8b544c455acf)
(k 7 12 0xff18e53c7c2dcbd3ccda33929424fef733c8f88fbccc353853bcdee1e71f0ad88c4d9eb91e67f99e508b331c9fc643cc45b3e7f0d88858bfc4fbcc1dd2a4fb3e3ebf08b94727def115b8c73dc5697253c5d8631c31d4256bdd7a23aa70892554e9f0c78e841a7c9b24e22ad67bec27e2e31c27c9553bce3e22ebd2564663ef37b8f347c9287552bdc56929869378cac5fecb)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [105] [104, 106, 102, 107] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
