import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080800000000000000000000000000
def rootB115 : Nat := 0x7f750000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 96
(br 126
(br 94
(br 93
(br 127
(k 8 11 0x45b0c59c2ca3c0c14f45c96073b04590f3b59853a1ca3a9e8b20a898183a52f1c5428b61da4449253d50e264890a198ca492be430e97094a9094c60a166970734a9fc476524d6164953599a2c4a93a54a1c81a66897498459881ab50e224338fea1186ad8291d23af91124598623e734ccc4b0873a4c252a8d1168fa1242484ba65a2849516689105508674acac99bd64212a7332c8d98684cd5059893312a56cb485a126720a4a9fc4a8995990956a1e4a2cc37a8e4bc84e91328fa1ca3c163353)
(br 141
(k 7 13 0x873a4458fea11d221cca22d42a71ea1d2849ea454a23298c4eb0d2a1dc618e94a6867b2564a61e8b509741c4a741453ba4a614e4652e46d649a9eaa90e99aa0b4311a4ba0453952653191914ee933cef81a2447c458a54bba4a621d052a4a129cc6cb10e54832a74af11a3a4caa944882a244c912655384cd4e4c8e956509579952a49495414e920a9ac7cef16e2252b53cbd4273)
(k 9 15 0x4d54948525032a65094a8cb569352129541513312064961e8f84ac248b49616e9125194a59095126692852c7e5f654384bd95d22b5511328982c6445d35809032068bcce323e4969df094a82246581d3c50d0659a6661c7c46484bd5064492acf90884c94a191f9dc660a2430b4ac93c0c8f8968f98ca0d9e2771977ccdd224210941c1c849871f4ad2441df20e69584c9421e6a186cf26a9dc7e42f527624b2f24b3bac8958e861cbc2265e6b2543ba2e8190361a1e6b011032869d93e424cd0343881d0d3b82c64858419dcef99925232929be06e9b787dcbc92a32cf1865bc3c4b521466062558697135414f54489a8c3aca12654aa1c2ea6a3a5194087acacdeb308fa569215244a1335808a0c25d2103095847c8978cf3384d3e4a47d2524ae922f217a90f47c29509678de8fc84aa9599294b2f2120672c8aaaacccdee928e8f8df058ca0ea69d14e1322dd3b2532912568ba455019089aa2a892324c884987014953a495195399444996ad43832a5c4646592a7451e4a9aa85d2274990ca195321954e3eca1a9e328914e15932c953ae90a5caceb12737d0ce654d4b0f63b8ff6f16e4266a673ac3b88d3786f17cef3d8ff4332a842348165ab60a24a56b3c418e6af22eef0ef409863bce74b22e4c832d656645c50a64a7399871f26224b4b50eb24968e21699aa6835bc2422ca70e6c3988a7b0d2243d014950784cd52b29)))
(br 97
(k 8 13 0x2944abd465ab4206e9528a9196a10cb99a96819d23594b3ed2ab594c047a92e26280d4d1b12f294a84b88b4ac6c8da028c91946dd28f528e90e274a2d5240c65c6c3fa3d5acf12b81839cac51ce6fb21ecb9494b262b4caca1a96cb7f85b15a7aa56329fc2849590935564cb7aa5c509314a89090ea116194a565611ea1266324d52f1532b4fd177a9ce36a724229681ca60a2529aa1c1cd0394c147d8ff9588306f3fe668b83c854213345a567d8a78dcbc529254554321127a191f12ea79fc163208b9a9748c88b83c84566668191743d0729f039aa1e0220c41a5c67a2c8a9ac4665ea091f43d1b9aa1c22a54a2e661f695a9ca120d2e29e37217a81de87cccfba78655265622c9783ca44ae4af924a26645a5e0e47d25237357ac252a9d)
(br 89
(k 8 12 0x2d425e0e95464879d61ae072525616b5981ba44661e959257592b0b64956f3b1ee06a709d65882a969d8783d4954e94f2b1099395310329a5b2d2e28495212891094a94f29127212734aa75d71f08bc0e527f929206ff539193cc92a2f2b24a8cc0d3b151d616aa5c0c2551a4bc955a91f39bae5243d3b4d49f9354bbcc839352b29a9ce3e93bac2253e4a9d3034ec049888942457ba4a4a129d0eb8f90552e1e3a55f299a83a4e69f2621ed3b0f5b87594b4bc7c929ea19e6222c9774c3c908a774abd022424c54374c0dff0b)
(br 101
(k 8 14 0x133848a3ccdd27303a68e3a63621e66735a8de27516a1116105202e993a2d06a51ea42ccf26a7a89d52ccdd2a913a426362431b276662a70109d79a36cf11e226362a4874eccd160c6cf212486029d75a7c47ccf8d9091d2989213a692b58588fa17093ec8f91f9391f33e36b5a19432167d917274188cc145a917212034b79867c850b12a74a3c909474d54256885a5485ba56b2910e47c8cb3e4242c52b3dd31b0a50cb011165abd47a96a89286424a47ac252a28294a3a6122c4a6b242e8eb5295d29d99a5c51d59a48cf9aa5623e8d88fcadd673a188fbade627d1708bd650e23e734a887c5dd2613ec2d92e3d5173989511790a12f50f2e9117909d31945b3e66a7)
(k 9 14 0x7f8835bcc519121416324cdd29d24a0835ba26622529acdca7c953174c2c4789f4e89f15e953a5122168f0e942d1eaf35c044a602406424d529748e90ad226622b64a8cca4485254666e94c06d21057cc9454865226b33124ae90cb0130a9c949f24a84ca52952a6949598da266211283ca6022366523721237058cb3c46d9e236a720a8ba36cf42c12b3f1254c4e24ac6d9f5339833e3615e895bc8429cc72f0de84a56664dc9d12a35c0427f05b0a96a720e29c23759539c63280931405124a52acf8189f19d3f13a4050b5bc9c4853a94a4e42484a5484c8666970949ae021d48985894c64f52254e4a4379cc496524ce3284a059eaf20294901274a70a74093acf14e2bd9e6f90813fa1ca632a709493b3f8cb3e0b0341bec1164bc85ea1ec8b4d4909ac22eb24d6129580853c0c3ed0697067cce76a3a0a8b8c88587ac851967a2c459064aa745089ac2cacc052a7320642c4492b0145adc33d162032146606a79b8509124552a9f1093ed12af25e52519b789f40c9dbbeb2a71492562a4c616232af0c6525192b89f2f5384d513312b282c659e8b8dbcc3cc7a9ce160accc4e69567905243011272a642f520a8912741851e4af91e70939a553a24b210952b64a7ab3c2565301579330f63d5124ac2c1ccd640d2b015b83f98430bcc4fe4a9b8af33e530308d9eb215491b11d4859f37798cf4fc57cdc5bca6068b101328408cb21415127aa0c679055089f929426672526a4fe53012428f9598d88fcfd0394cc4ca20aa1252959585a92b4909594a43012428f895416524863731449092672116b9995952ca5a5667c85e73726651e431b7a9cd4eeb)))))
(br 124
(br 101
(k 9 13 0xe999a34c309f99a8c11d565e29f999334ad86ad20e12aeb8b9fe255054cc19d2a74d2e1e4cc3c6570f8a8970f13a9e68bccc78a530f1e259a56256952b62eeb8fa4c494ca1293c4831f9e91f3ad0f958959270f25227de33356847dd7373fd4aa7087ba5524cc711f452e2e87ba5462669ea8ceb032d2d46297254f5d71743c0b949ccd521233351c1d2a0b949c3c24e2eeb08724e524cc8bcdca5ca502a3099ae63e9756b3c45c40c152645c499671f3fd0e0ff1f1724ce530f3fc22e662062ecf4a859c1d194ac5190f3bd1f4accc23a9594895415731709524cb31fe875694247cff51c951a20b1f1071720a43837a4c8321e2eb93fd4abb23e20c47cff95a4d7647c28295d2d27177582830595a4e1e2b445a9c475421a51d54840a1d5a2a5729307f9b959788975ca7c2ec8ca5d0221d1e45cf32228c976875ca9666c5)
(br 117
(k 9 14 0x2ecc515acf19e7327c2b59e2fc53946cf398a1b3d3f030a324e7a11b3d3993f1718a2745fb1453ae60609fb0a5452d5794c963a2e44f5e2a78889e98a5d1cc4e9e69f8bcac82839c94244b95b8b949c140f3529ad3f334e89e99494a7a7513f94c144f835a6f039ea954e17e9d2343797e17e6f469cd7628c9f20ab924a54d032a71729e0a9d127b293ead6789914e81266b70b9909374fe0a97a4c4195e22d6e11633d070353820572af14ecf499741ad052fd6e24d5224d422921f66e5cadd322b33f4ad4e7362c6413ca72fd064ac539ad2649566204a524c2949ef12e49d5182949d908ad43aec204a59ea42a712643acc31532bf14aa3b28b927428c9329e3245d72a50a30ee9384955126599473d8ba5420d4e5d91729d26c52e93514b5197f250a32ce4a2ccbf5ca344cde221c99848499549ea062e9514ec5398952b429d4b1911a3cd175290945d2ab914e254bf4f5e651bc53f1f)
(br 93
(br 149
(k 9 14 0x1868b1ec932ae871163d92624d7e5b492a92a543bc44990e4e87b24c87529254689362bfc27a9930cf6103054993313a4694b3d43ae46294a948c50bf3a941494a71950ea57f89331443a95721ac7716e8b0b750943b0972749fe7b06f7486f1dd7e9323e879fe874ed946285bada65948b3099599ecb71424ab0c1648ba52711dd7e93186498c552a1d3a2fc9521c4a97e43a95e214a62c8430d5a1d54ae90f6bf1263da5452e5e2ccf6877f8b330c6302962e775f92a930a23191943e52484bf255327b07b81966318ad4989d25586875cd3c788a57f93d4e8a0a669d7489102ac5d264f5869d16e5b51d49ca4b6a3a52bc48f852a3a679988d94bfd2a15394831a1dfe991fea513a275424a5173888b2652a936288729c3194a41527170c540895484fe5248bcf44aca50e9907b20a7f9e861117414fe43cf52a4149aa1d3ac35c9748c9d217e82a4d4220a935c82fe4a7117e4960aa126a929172660ab9468931de5388724d729962830a84525258e9728d0ba7f82f89e7b50b0c92ada47e3a4f54b1271f5ca652a73)
(k 9 14 0x468c54c824c833aa941bd0741a75d24644652531ab45699c619070743841b3c18e4aff08d33bbd46284b907521ccae91322950ec51163a52643d1f3fd0ead041c1d0e28483a0dd221cef1dd469db285ca944cb14ad0de20c8b61a743ba1e0c7257f845986ad1863b8c6b983a1c408ff438a14e88752ba44590e3b88b1dd263bd0695a78711fe77a84b90a78c828bbd424d57233dd29d13241d0ec51fe45c4f51a4cc25de2047519e43a34998f8a1102832127fa360e9539853172628952e67a650314a532ae67b1712a628cf30d727712a294955c92162909314294fe4091ab99ebbc4553a3fd4ae90a5508678cf8ba75294a9216286298c749dd175cc1cbb3326651c62cce321ff33928ad24af12daac94a9d1324094a46ae67a50c8ea4299c1c4894e458996293b0bf37c9c678df334ec647fa4e106a59d856b3cbfa1c96ca22a6286f52c843a8ff8a94a8724ebf07fa942649e9d9083fd729d1fea52b50e4a81bd3b2727b435fc9414b194949aae50e1731d4a8951864cae643071fe5c92a254379d53a2a6495fe750de8752ba69e414a52434322e8e899ae642254c594c1cbb03))
(br 121
(k 8 11 0x3dcf4cf93c251126694c5427494b1517170a39984eb0cf61664fa5c53a8e771f12f19e629414f53b2709f33e4f370ea1e27d8a8a7c553a29c538fa9d5293762ccd160ca3ea8c51ab4a705b4f8b327d2e45453c151647ccf27d469d15e2b28b4fb144cd3e6290353a9677190ad255e21425692b290a55089f568af1cc9f4abc425652b94989ebc4b94cca7c0d4e4546193f1d10594a6ab90f18a9158188bae64f3d20699c653a2bc938bf818733c482ae55e9314a254ef4e94e14af15793d27b054fa2d8b2b)
(k 9 15 0x25e5245e2a811154155a3e8af27d2af112916caf4aae41331f9387492a82a4e1e9d02ea54b987a9c5c877a752a28d5a13a5295a7f1de8f865119779453aa33587fa4ccf0ff928ef8c91927a954960e9d458ad1720f18aa1ce91163fc155a1fc2e552734aa4c8787fa52954ba9c8a8ad22a9aa84b9438a129493c9515908475153f8ea43a2e5d23a43a2e734a90f454b0c7d3d82a7656c3286929252b42fcb1abce6959584a6972513d2fc45ab6973720a2365208db8a0b4f47cae2a1729315752d265bc94c320a1bc914aa2e5d0bf9284a972c3959cc8b9370df3b8c93f0938bd2c0a26b4fcee4a08d35a2c82a4a9327ac395c54958ad2dd1623252d3d569726b087928875c8971cd2b2b618a52776f1d29ea330f0ad92bfc464b625a7d47334e9252324fd3392a2c56a7a1466514b3d2b64a296333b0b990a0a204b9294283613aa5282db53b9ecad4e1ac1f67a8b082a7516102454b2a39dc6420a9d45816d3a930b661ab4468fa4a95aa3a58568952b53ea39dc959e05696c4c9ae4b4b17e15e7d29cea2aea5c949ea9e522fd3228e8ea9ea782cac23a9f26ea59d88109d9ec1427d4a6b1264fab4b5afe4a4a5210af294d7258383e94b3d13e57c8451d4f49c144a526bf95a2d8b03)))))
(br 82
(br 129
(br 79
(k 8 16 0x42c5cc048094ef304f4e8379accf7d813e42b91d64cd3b4dde71953a0c1845cad4d61d22d4fb809ac566023ee321ad73334e88316c6b67a8c14690ced173cd054199e45d4e2328f08f26ea7ac996020ca4dd070b29dd21954229d5a46432c844dd178cc158a8b1052d85b518c5153010bf414de56541414b262c6482ba53a2232b495193a5057f892a326b4ade246482c951702d9646b9ea9c67a2e82bed7293)
(br 90
(k 5 8 0x33d2ec31727482c8e99a9de0267a8c274a790942274991e60203aa3cd7012749ea9dd28b)
(br 46
(k 8 13 0x4c4e917f010af45b1445a9c1de8b538bf4c44a8875f9df3d27621e8282ba5764454913d45cc445c659e27a90a6233e328b62c6c46dd24c43ec659e17f114c58a12a2557f1d1d33580bc41273108b3aba61612b31256e95d9494662a13282a4d8aff1490ca4c8b359808a91944991629ceb3ec8b4196429d494f5161334941b1632117aca826f22ca774a748c931464c2465494e87b232830ee936283dd942fe3b3103da563a0eecf3be435929e45cf11868daccd60246d1722e8cbcc2c92b050ee548cf24ca779c4410ebb33cfa28c938b89333d8653cd67ab9)
(k 9 14 0x4d541242a094174cac4066a17e9d3a501ac8ad2fd15a0c943d9061767b2569320e834a895a9c95aed0e0c33acd44ed05d24cccf40546115959f693266835fd24266822e449573598091b127370bb4c986b98889d29c5c93abb142a0a0a9374cf45190e5f8a321cbfa089d31532405522ec9290649afc4457680a8c21c83968cb215c92505d94e874588b29e7629d0b3c4eb350ea116bb24ca717e9d90a4b4174d943ee021d28b858c540482ba449946505771924a90a5a8c9194860aa0d4d3a14e830ae23d4e8b1053a55e256859b57e93035a3c578093aa39b854a4c23e025399ec32768e9590f6931ae02a324a8b86b20e768e8598893b1071733c87a5a879aaed72233153150b03dc8656928a0cec992828798a32505d2bb7f84963a15c3692a6b809174945492b3b67a8c1dcd695b0c15c8ca3a6b29e02629174751967a2c7486722c7722287bb901106bf3a4de10ebf203593a66abb7884ec947897f010bb33d0151883176775f8bf28c67d4ca0a744a90e5197eff2cd245399e85976788cf42d3d4a90b4f54224cbb22d8a990cf1febb9898a21c679e232a8cbf80aa46192625441afc989314064a8890f9aa1d76485011112c9254ee6abb51ae4618a34e94e2825128485a2b054985c9fe78cd4789fe4953b415dba4634f))))
(br 119
(k 8 13 0x11150474c5c8b8b99aa748b8e99a84acf4ad46622cf28222b37275062b2479730127546fb0f6222c533d162966b061acc054640422eb3194e8a35c8a4a7aa71494c51999919297498a95946455d4f119ea2c98a924e88b1ad9ea38dbcc23c6b2967b3ecfe2322562b331ec4ebed464acf313578c04cf1e27a8accce028ca7516c31193a44191f011e6c513779a36cf0cf74a6e316364eccd161f68313af31013149d90830b3c9d8c85cc04e99aa83334b9172e499a0a4066a9d111938acc5e6606574cd5118db3d46cb0414e995a2d8628333419335184c972a325650636e9b2874ccc8304ccacd62e52a22d2b74b0c5c887cd666a3a7882b149da6b013a443d179990522ae995bc495a66ff12e99898a6a90a7a7f6193351ae4484e92987aa7a7d2e5471b2e83a4812e52f3308bc85053a53a830a0a2f33339533ba8d96bb)
(br 84
(k 9 14 0x8c98a8092aeb18a1353ebc60218a67c6cf14abcc2026293b33459172fd218590b3149d2427f7d8a0afc80a7dd683095a55e25ca1623c4bae5f62e4255e25cd1dd69304fa2f1b1e649bee2a1168bbc4b93ac5cbee023c48bbac3a51e3e91945ce222d2b1b67a8ca08b91e2f5404a98ee45ba66612a74a4e562e5018b83b90ea30957f8711dd729320e85a422e4818ba0e9e0f145ccc1fc774aa0245c875ca8c7892b06795bfd2a45d72932eaec4591b5d8b94054622c45c5d2b0cf45c6dd2256971f6a32022559e8b1165c9064aaee9e1d278b3cbb26b0113d5d93d67895aedfe951260ff175d87da5c45d767da4d9eb92eb0c5d88b49901202cf51867c2c99c7c30c9ba2d9f1b74893126951761d526e99588b24c4991e951ea4f63280a8c22c47a8d9e4e926e98b82e51b9da5c8b0f330d2e4193345a7441916bb22e9312625ca3408933b86546c9545b3e42cb)
(br 79
(k 8 13 0x3a4b91731708db164208b1fe4e19eb92752f214188ca7493890c152eb949bec485170c567d2490c66660a6cf3144851999a744d467c8666b915919f2199c6d2ecb1216588ca2eb9172464b94ec9c5c9338bbc506202416329d1210f33d8b93d82ae44a8d682bc526eb13d8d82b4c5405173724218a8b98c6c80bc6b218a8b18a42ca7314f71b08b8bbc69213a5388da9e0b2113d459d7178c890b2c6b2d427642fb27a29e424ac93c066aeb5cbcc7d865b3d02256367f88a9643ee4f193a53a1f7015c8eb46c8aa02692368f8f380ae48dba66a10632e3e52465c64b999a74809d23ed727f0ee479e25ca4c9ea928c8812748f6592511ee98db3e2ea3)
(k 9 15 0x88d24993a4658a9a22993a576ff0995dbc42644c99c4c90e8298576b902ec6e225c8a7454c578bcc25d4e3a62a1117fa643fcea4560ae92224f60ab95db0c419266185ca4ccf51851bfc4994661ae57618651c6c518bb45586ff1465d89328c4caee66405f64445dc0586b92e857926fb172a330c12651a64e97f87da0ca330d72bba788d8c55cc7c5dbfc618a39ba362ec61a5d72cf658cf2ecc50a20be3f9e67d34a3274865a5c20e16bba9a7420b27455f620267c9de73718a4dd1967853cfc5198665b3e961969d12f79a9cc527a628c3748cb8cb3d2e19ec35dc6c8a92b30c4a911a49d3335dbfd17210fb3ac19572bb41857ba4fb3ac5d9d6f11d65dae52607f5caed862e4e91494f5014c832c05725d1017d8b95dd3d4646c8f146e914620d76b9658c3074c6c5abad9ea324a4c8a3a4972bb0c54794e09da67193a4ce4651ecf5185ca32831538ca8d76cb408a5c9461d25011771913365ba48c893b2c33e66c374a3c75a160e947c05864cc93a0acf6588cc14815dd4c232eb67a16999013a69632ce98acdc7a8798b3599e8c53d4b532e920c367d2cbb90832d9ea309e9749eb2d9ec374c6c8a8e96787aa32cf315d620d335d8cf12ba49494add31523217692292cf74ccca4a6b01619191870179bc51717)))))
(br 130
(br 74
(br 132
(k 6 8 0x11722f1b1d690893b2cfb77ca43be863be8e1277dbbe7abb0874e8ea49d3e4982fd32a330e371f24a2be4e8791b15e54dd7254f85fc94266a7319089b893a0a6ae94f62f0b)
(k 9 15 0x42d114743a9de42c8d81885d4d033111b8f8c5908c54f5e223cf10b53ee4232cfb778a7316068198d644e9fe4091d78a2211b8fc46b222cfb29c2cd1a7317681bfc29ceaf110f53aa63ad2740d53aca0662890f39e88dbcd8a8f9251038d8bb7f8a72ece6c590892a7abb47de20e64585fc0dd679b147987395c7c17f5381c2c4ac49c7de22972b40dfebb98a6432dde1871d9593740cef1967d92b7592b818bb8f87595f2b14f0379db415e83a4c274bab74596a1272b53d858a1965d9f6ef40c2cd035a94e24d863bdf624d32186499772b27e87bbc30de624cdf03b69567a4fc618c35a82ed275723b4b6593f18649d5c30c938ed2ce72b3bc18a6f1ae16539352046f678a733d0b13f8ea4ce703928bb24ca730c75cfc12653accc39f849accc38789fa9dd629cfb30d772b08b29d6652ccb3ed4616cb35dbbc4ad267d94e24c990ca40a9cfb448fb0c3a59f6a32cc8584c99489a595795a9ce619ef131485a656b0398ca447c87a3eef45d96040a6aa330d9f178d824e2ab30938ab0c458ff4a586bb958958a5c762e9309f1be4e87ace162568dca45392695a63150a720e630b81ba432cc36785ba6aacb0e3e4953585849c942573d4caec40e4acf12545ca245eb31f78887b3c81b147985997699176c395c7c49e562d439a66070b988959873d11230e7acf1e6c50cb3cd1b9e81ce56bb4ca2e1773d61c7e220cb67ad45da644c986265e649d963cc4ca8cc38d895a769930d771f06f2d4a1beeb23ecc540839da439d65330b90849966819cc29687a4e56cb0939589323ebb9e91f4491f17649cac81c94e6256f342e9e991965184ca2566b5146498b724d2b3bcde12e57946ef4ade6fb16e378976792b40d265db0e52b9))
(br 98
(k 8 12 0x25caf29cb715346d769904a65f4b4fd377d853d3e16930af418a745840aed323c45d9968c9728149c5c12eb99091b24e8dc644fd27418894993f49c935cc85f625c7d92eb9658994644993d57ae5e69f09098c909cd3224e831214caedf624e9727d9649caf79bbc57919538af13aa73d84951948abc4664a52c41d0e5222e62a7408831128b0f65d906a10fb3d9169d1161d729564b927f1940a9d6e04ec64b97da0c9897e26f21445314491113b5926e53a2e818ca2d3e20c465314853e6b12590a630b1de242fb419d6a711b275164ad194f45ca2502bb4c9190a12b49f929bc274f10739fca64a2fcaf9ba2c44519409254e850d5e8152c6f949374fc90a329f5cbec9487f9725d8c9194895a098a42b995a32792329740a9c2ca420f241adc25e32a740a652703)
(br 86
(k 8 13 0x92a62b922e47ddf0912ba0a62e909359893b2ddf2913d495de2cc9ebbc8b618f11fe78acc348ea44c0d26274931d2849d425d9616c7f25d261271740d46694f9645d92981853d3c4eb2d863c45d9e2b313174a5303498749447fcc5090a34793a694f9b42ed864c422d6b2914ee917667ae60619ef32eccb0a3678cf5a894a7596c3778bb23e8a976ff2756611e7fcc429e0629e16e9222b90f346d9e0d26d2be17094fcd447c7f51833a8d760c675996a314628d76ef2322d65298c0d9e15e32cbe8b4248c9d25c85b448bb52d2765c5c6785b2f94e1853d5c9d20be5c96d13034983beb28495e7591542d16f310b458fb5792b75a4c75acc8d909197176791b3ee2aa32327490b5cc0d3e81)
(k 9 16 0xeb6788308b74a4e162e576af19e464e91d24ee328940a8c4dc4999f25081679771908b49ba55e19e8c9c4e91324ddf68951849436bee529306f749170b2ed4242ccf2ed730307dabca38a9036783ed46890da4266aa115eb95dbbc658e909374c5c46e32fb8a884a248d9264dd031911765ba4659d64c5f6b96793540c81ae42e66b090579733545d2681ba6169f0a325e3e4a4e91324c6128985881ba481bfc74a4af115e32d294252eb9498ef32c22c7f9be324ca12a11de8ba128909dca53dae9024966ab95dacc94ab21e67dbbe121f659ca44f56677c25420bf1dca78194f1cd67291de3ad0b4f9670920653ccb9a8ef1d685ace12a1929554b432ceb40d3e59c9459a0630ddf3d059cf5868b8b32069f92cd44953d599de2169f3be6b091358184987361cd567290bb2dcc3265de30caaa656610392c2ca58999392f1f4fc857227aa8c5c9e899a8c0c2aeeb46c7dcfce62d67dbbc32d2b8face4e2a317276ef5d8acca4acd1d3d12351819b48ba065990325d4e2071d0eb8bc25128112e3cccb166c39391b25d2740d9e4ed2b0a79dc0c9dbee2a16f3b0ca44a44a3c24b95dc863232c2054614e8165c5c22e84a8d96ef08bc5492aee5624f2b85acc42e2e2964f6b2b324abb378859766910b92a45161595b9033d53c0dd29d081a7ca32ccc34e94e3aca330d032059e42c65bbc22d4e33d47032cc4dca7818459f665a3c9d196f177899599291df5916731425033d4488fa17091672907322cb385a654211a4cacc6589f519862349aa427b05b4b86b4ca25671f040bae7aa70eb4f89d225670b057a060632dde4f49ebad3ecf5c84e95f0b29c4f91529e06a30a377b2c4e94e2749aa3616b330dd2b5))))
(br 136
(br 74
(br 121
(k 8 14 0xa32a445947270aca7e170317e2d53e40d4e3ed467327a0f6bf1d63ae073d5a8931d45aa643ee6284a35123ad964cca312645abe9e564a78bb311d63aede55d2e566073d328234fa4ad234914e5994731408eb2070b2c699beca3acea78af2feaf2b39ca41fd461d48fa34e6252475134923ef5908f54a4c516e8917e7a8654498a990ee195125f9150ca897a976b212e27cc550857a64cf4597444a344584b2aaae9047d5184ca8caf16355d47329423ca9ce6759ec6c5262a5b67a27d8a0faacd243e9333d8fbc41d69f9a9de27e063ec4bad45794639a65122571727efb1464ad5e7d15e39a65260aaa2642fb0813989f25cf6b512ec315e2534f2253d39a659e2dc2d93d39a7c41abd8ab9)
(k 9 16 0x89031c769315097d2656c51f68599ef54f44588b29c5cbecc63ed3e0e6538fe9f24e2e1f48b29c80b0d0e1eb214b481cc4289e34923678cf59e5d067cc5522371d5b69225681c758a22e4f53e610c2fb0f1aea7a7d0895b99e8b7a9d40a250cae920ca899890b1865dc6e7a4dc1ee06b980839bec5fa7b031212fe5696a7abb62890ccccf42d010f12ecf5ea990a72e90e3a8a24f9868b91b3c59e234750eb53a1c3c5eb17075bd5e24c636cf4491d1264399e33d87311fef55482c72b3ecf4818918593d75c044991a53844a356a20587319489eaec286529333d01202126bb95c5c42ceb8083d8e6eb67ad44a443d1b3d5d8bb8088167b0d73351f632ceb252fb0995193d61c6d4e46c989eb3313598ca48b82894243d865d21e778c6399d477a36373d5d89327c3aa532126eb385c2493a1e12739cad8629c990a14c9cc8b8a78ba5112739a8532931635450f5ca52c3099235724ac7ac5de3335d890c9d0f12693a1f2b095a1ccf45d729b9e333658932cc499025c899234e6bb1670f8585089946aec29d093a89f1d59e1dc731ac554ea555de7b4ca8c5550e256bb4c99ec38d84994659a3439a8459ad4266aa1d4aaa65471b0aaa4e2e67824e577516695d5532b916a1d54e4c9498bbc5d71f))
(br 98
(k 8 13 0x539728fc844fd332431b4589726613e679cd5f372e42a4c6242cf39c6cb2fb10e46ca923620d52999091b20417502938b8a107320e5e4ad1b50e429977aec45cef438931729f14e47d528190b2c2e8ea4dd3227c4f9ac5487d96aef448b27511622d3e3ec7fa85265d17626e9e965f62dc5d93e5699908b708b99e690d2489d5169f1f63e916931760d7372ae9bc6d16995fc0c5393e16a45a7e0627e8b14127e8ba2c3bd17594fc6d0e40c4caa57ef3)
(k 9 15 0x10649abc5399ea309bb3d4646d4e508bb1fea790a2c2ee5613d4caec4f532a38d853c6de6ef075c7de242dfeb308da8cea14737798cb20586438a717ebb4caa45197e1f4bb07d599df1f8c8f34bc81afe0216647d527d16677c267a0a32fe6f011fe8d875a7c959d6b311b51aa4cb1faa88593345c77c267a891464267a5fa845d90b24cbb9e8932ed7eb91179b8459868bcf419516bf9492f2fd73019a8a488798a7a475315fa85012067985667a80a62a91e69f998b346c51b2cbb8b851aa42a4ef8dbcdf6898aa349797e33cbf818a37783e916bf1de3bd76759672fa482c91f549f67a21c40b3c425762fc77a8c32d53376792f1e2425023ad1b54cf63e75aa8cf23e3fcb95d82a4ef519871b3ad9f2f08d154479fe75a48a940e6e5cafc4689f09f40a9ccf3282eccb28e36a9197290659771b77c24eb3d9a830cbb43aa49f0ff3c5264ccbf0a95263678cf53e751124f44391f5197f491967fa6f3154a345250e3c451a35123cc872367da8d3e818a8ef11e9f19e3eceb33e5e2a423d4645a7d7e752668aa5e3c51b1131533c679e546817aab461832e7a89112f52e54614e67d253d099cdd9ef512979c0479a12508f329ccf7ac851628c8b1721134945c2c4495a3ed72cf09ea256e1733d40a9c17e42e7b2917f3745c060614e46d9f03053cf636f312ecb19ec31490fb46cf35ba262a1331b32e3e2e6021494494956c6d9ea377880c0c27b1b53a02205495693526f2106953a2d422429eb3d72f319e1e33d53a0217ecf2029e9ad72eb19e1498db3d5a80972a34f812eb9959963c5d71f04cbae522066b5cc043a84f97e6b468893d5012e5330b17275a9d66b5)))
(br 142
(br 74
(br 76
(k 8 12 0x11b10249c5c51e6217f4b4965224cbb22c7b80c0c5da3e24c49bce532b0fb3ae2e4a657370bb419015254120359399262ee564ac8d9722edff3117e5cc06070b11b9588bbac95aede23cceb3c602f50ff256f18f8b9206ff85896a974906f52e0643ceb14f0323ebb2ecc525948b52247317ef120683ae602b32023ac959e649ceb40c959f67337d24839125aa9e3cc6f142eb39c06521f72b3d50b0decf11639b1439a12bb8d90346c6299e1cd0349bed0b18a85cac24d7e41aed724ad1b40c28572bb42dff21)
(br 70
(k 8 14 0x1e70b454cf1fe1fd4f32c2fcea679e6738aaa47d9338d9fe892165d93540d9eb917645e3e1528b2d66292bc48f91785c2445d12619172cccb0ad8db0e2a4d428e2ecb30d9e1618ba4c8b8eab385ba4679f6224bf798bf75854bac7d987171530347877225e21670b12e57bcc5acfc599865dc5c39aae3dc0d730108b799d661879d3cc32d525101799d73f5983f18c449768110645996599bc52ec29345428e362ce1665ba62e404678b341ce6186cf5a90115a5796efb449be0611759a2499a070b23ebb0de79a961424596e8ad2e924cd0326661a9e8bd2ec2748731d6cb92a4e5729)
(k 9 18 0xf3485d6a70fea3216af2fc7da17412068f0a2a09522cd472b612485174add29d10b40e9242c2faedd242e12ff098d05521772b74bc445d034ade21668b28caf2ee9e4ad961d73f45c8397f03053a82a7b1525b494b7dcace729081bfe92748f1578a3cc50107dc547aa0e3cc2e83494242ce16e939a7c538de8d9e2243373c9712245128e499e6921e475afc9d09a9ce631b262f15493542c46e2ecb11b9aaedd2cf176418859f72113a7fa532b4987da37215191b2532b14994c85e63ac9d3fd6652480a92989494c682a92427f9e289292a585729cfb1bd132981adc95a0640d2b284839ea80aa5094e833e42a9424679768aba63623f4923f091768fba5fe1772b11b83854d1e567314b95b2e52c315e256af2cca32067d98c2bc8f28e82749e3172d8859f6af3c895ba45192b3ed095797440d4619d76256bb40d5f4f0ce3fb2ca217c7f256af798959d71f31515166455473b0539f721a4839c2dd2849d43ad2b999493a62a1e2eb8f849d1b39ba50985c5c8492b4253185a2a8fbcd3e3eceb1d6455f6a32ec4a47949cac519d6b31492e475a2676224b594c0c3ed12485ea1723ca4e56f35b8e927495c7c2d4909e69274c5474883c24c63a5034aca28baec5d85dc1c5a54e59cace648487c5c4bcad9610392a929d5aca58681)))
(br 70
(k 8 14 0xad1269f0ad4062aa91729286f25c5ca7e02b302eabd26619015d87520315548b5127251d71f0f34ae63150972bde64d5d701092ae656bb59cbc8495a425120449431b98a031515a80cd5522035510325176678eb8f93ca48a980c562e21e79c543ad131f0d62b8b78fc04bb59907524449064d47dc5467ad4e3314644989d998ff5d93567c94578897893a4d51f0181a8c5d93a8d8fb22c8da8c425019abad3e33d150ff45c2c2757667c64a4a2a5a93f50c49d2c52d264e9ccb592ca48594b9497222d154ec06060eb2ed03278da4ace729094cae06ff232456021c64a9d5984de3298a027526280c5552bf1524f850d5e4fc5e1607d4ce6aa908aa4d524f8cf23c9f51c5d9628c46cea8aaa58621e49c9501093c5e5715075458af43e2e92c2d66e9)
(br 76
(k 8 11 0xa316654afc5197f0125620d4617224c773ec0c3acbb42cfab327d7f250bb40552216ff5983ae02b3102a32162a67e46e2ebf1166794123759998f33acbb80c853af508b30ca38b8a119ef50b73993b012e64233d2524301818b91131f24a5cc2c24e81afd2137c0566b50b71dc818184794e9354829de675976a99791b27c5daa4117293fe1622c9320d3b035f88b2365b85bccd062969ba2d26fb16e5389354bac20d524051b45aeca486797f49948cf2fca78d89f5c92b7fc0e42c5)
(k 9 14 0x2745696b0318a22a7ac853a0eea30aabf2524a57ead09d5fb160619e3eceb2565d97b15529313a5a95231429d16b581adc479121fea33a62a28c8b5a87322d8a16ab90cb9992629de6f512645ccf45afce90717a95a3d515448b92b4a22e56aa34ea7c2fce917e74bc526126ad1469d618af33cb70a75b986b517e7a9d29d90844a9ca12b4405121e2935682cc653aa31194e89d5b878ab42b6929d49afc5392e202b716f1b3fd12509494053b218185bca4216972ed0349bfc84a4222cbb5f9194252925721618592856e2830b17693cacb774a756625c8da2c74a744b8ad4587ac853ac31fe3d45f9f4a14eadc5252125690d55421ff2162890a5ea73fcf240cff518ff22e2b6569d74a4d52166ad1353c499bfd5a1648091f4cd5b094653aa3216808fb3ac75cac6293b038c885a3c85c6c81bfc3895a9da4885a2d52bf0c58d9fe20f0916454bd53b211968da16e94f9d4538799669f568936283ca4cc31725794e3c89d61c5c75a2a5d9192b4b594ace5e2e430cf31264ebee2af513a2a43ed52510ff539e526051498b999bec54b2c5ac0d3ec59083c5ea2528f8cb29e671740e329d1f679a2e8198647d154f89d11765a4c9f288f2ad1121f4ad292f54e90353ad54630c8aa8c95a2e42ca2455861670b4fab442cbb32e422ee561277ac2d6642c938ba75d281))))
(br 148
(br 70
(br 74
(k 9 16 0x43c7da364ccfb4491b43d96ef1122ccc35d9272b1f63996a44c0c28d1228d9e4d5764ace949c5c9288dbbc498a5aece717b08a32cd17196498af2a59e8b12632d9ec39a93330c6595a3ad5f17186ef1269e96e24d5f032ccde2cc65c9517236c38fd64799d67d88d9cd8642c3ce174f0cf32e36c39a8f31ccb7116cb10b459d687a4c9a9261f645aa49939aec43d261cd76c395879906cb21ec32dc39986bb079cce2a879618da8dde33c1be662ddf68911530cfb5491b3ed46738191f0ff45c2c4ae1e8a92743cbb85d3c42ce665c94c3598cb30c30d9f03043c7d12b35acc43b90b4557e1865d9dcbf8f85995e9317ea5aee561f6959ff750cb30cb324cdf1511b30f338a93346eaf35839070732d59e26b4f236859cd764f21e859ec32c735d9272b9e90b096bb2d4678fb3ad262b2af2ce165a57628cb3a59cc59b2e4a40ca7c2c5666b0716a599327b8087718681c1dd27d0cb30cfe16ef332c47d0f5aa2eb3448f33accb10f46cfe3992ec3679072570b43c579272bce61cd2b75c5c4491739c0d264acef10652ce649c5d1f2569290b41d0fa78630e633a4e2e53d87355dae49ea4a2165d9273d4062e3ec53e4abb77885cc52521675c066b09)
(k 9 15 0x1b41fe7da492b2031f42eba3fd8640612b30a48daa33a56e464e97fbbc5f9fe3bd0184aa4378c32b5263a439996a3408398737da8c53c73a5b0c46c3fcce3fccd46bb0ff266a5a0546cb7785ca1c5793a49afc388faa5a8c5194233c935f857a2c81b0824d7ea12bcde284b7102a3a59ce0642ceb2ec5f93b50cdf0310e519095fd2c52e164ad774f1033ad3a4ad7640c57d5d4b859cca5a1ecb59c94519427495a26ea4974579427381823c8c9f48951915de21c85a0679a96bf071929193e9121bc9374915662bc959e6a5accad07d928819def38c95a40cef3ed1744a8ca59462260661822697034ac57c2d66e940830ddf490ad459867d9033787da76cf1debb3ec640e665a8cbf508cb1465fbed123eccb56cc553151725690b4256622461ae4a11865d85db2d16ad0835d8ad404b961aa48087325d121734f424a9196ad5dacd0e20e7353c115de5999e499f4928fa20665a2ca932c04659074f6067796645465a026554a846797633c3fbbcb30ff338c33faa596ad0ef406663bd018493d23679a0f158ba254646c4ec2c8b88d9d6739285d093509cd17031467585ca85764c440d0b32c0516a910ba794f176891ce2e176739290b84acd7e116af112a330ccb19e44822e3699a8d96266a361bbc858a32fcaf1752628d130308920657a4e2e22c97112af85acdd3350ad27a89518c31c47d2b51630c678d61accf3e95a8b0ad27a8951a06061469d1033ad122fce94e95c8492b40e2a6b06b1034b4b8cb5193575c7c758e62fd16578891ace94bc2d66b5))
(br 76
(k 9 15 0x1de819035c8b328c1f4de418cabba78b916536994e725084adcea4247da8c85abc8fa12bb1868597725a78eb1764f23e3fcca4511f42525a39d4e614f310fb42d2b49976b912b5c9443cd4b8099423685976b9b68bb42dff2d0eb1fe8b2567349883296735da848fa5645d0b0e65ccac96c7e922ecf32570322e84bec47d2647d6f0b9e822e065dc3c1fe5fd060695c2e6242c22d6e5d87351994a780dd4ba9515245846552939bc49d2df6093a2c735bc8517126b28a739aa5d60e71b45cef0eb5397ea9798a90ba2432b1e73d464e6a712a3c9063985d2552145adc17417616b745afe06048bed07406428b17f0311f9793316937c0e42ef0ba1f483438835faa419c831ce3e955db14518c540416e91628f33ec5f96f0b80c85160e6eb16ef31f68da2ea319ec34a835afca1262890b71bd7ec518a92a025c8b9909dc628c328d72811165192b798de958181ec6b5ca7447cd6254df012b27fc2d66b5)
(br 64
(k 9 15 0xeea338c9416e438b7519f64a4ac8728e2b1902de07193e92b4662a0b332ceef14664ae926a8a85da1c29633e66ef928659aa8d96ad0b63ba0e2cca79587dd7d9e4ace94ccfb29d095b82daccc325c59926af1e67da8c83a2e30dde15e9330e568fa129aaee9e29caf2e4256a712ea3256b361d0429caf498af679e4578ee2ecb383bc4e645cfb42498a134116e650a31bc95a365d9d6a798bc51210f5d9463f9445994e7914e28dde29c18d22a38bb3c2b4fe2cd2e5f423efb173bd3551b0d969508192165aa52e22e831e246552eb12b033cd5e1cc8bbac8dbcc398bb0332d4e4f481a2ef14647886585d759771740e32832428190e970fa19e4f55f037d85d32e2e5108b6595e48465c5c9e9f65ccac95a322ec0d4e79498798de95232288733cd0337a747783297606a75bb147987da5d962554622ccb24a659d6a38b8eb26244a0e8b26254d3b52e4aa3818c51469513a5392a1f68951c0d6e2541f54628d5a40c5254b81a2f7d23645d97354ab3c3893d5252a0ff1740d491467156a7586b5)
(k 9 14 0x65ab462c8453836abca7448bf508e9142a32fd3a4d48b14e6d56c0c2ed7e749094bd212fc458dee94eacc2969ed3ccb1fe65a8d5a09ea9cf243cc58aa907353ccb207471964ad76e93e837d04792848f2062fc6f29d1221f2b65bc43ee7e42c37976a929e56146bf819ce622bd4115b2d29e6594439a861295032996a34592159846d428754845a56ff4d424d3545952cb56840e62fb0ffa5d8484a36819262866b3d1770726a499fe262a7262a9a39232b095c568e4adfe4b4a120e95ba66b4f2368791b3be8e45d0f4992b7f92d19427a8450ba66acb4a83fc714053a2755a8b1213a66a7facd6ac30c3748b5808a7629211f6a129c50874d94ee3a5169d1460fa44d252129290a9d16b5818a7242a1176619461f5169d778a1116e95987d5483a682969427d11653906379e25088b29ccb311df09065488ef799f61954e42c832ccde84a244ad7622cbb4ad86455f6256932ce161167d9de95c55e684d3d2ab7))))
(br 154
(br 70
(k 9 13 0x2ec85976a110b4fab46791b858f326e65ab4958a82557627b072b59f1b61aa46591b22b035190b59a245990b33d6a21e8db3d86b90a3146bb508237078aa544a843aec398c6cf3ecf461cc55211547d6a2ee2f4916647d4731448c31e627d9643ceb59c7c45dd61524fc6d0f658a961b3c46d0f9990f61895928958baed72f1051a2c9f8a8af1de19516a30ca9fac899c551721e8fa2a28c9d4de2f594490f47d1755c21c47a6ea33e8c398c555240c2d52a5f881a7cb392c2c598eb9797f1f0b330d2a2ed0f0f07f1ce16658bf17e915dc5d73010ca5c95a8389d1de3bd078bae4ff5d8cf137a5c051779917758255e72708759c9517858c328d0b1de15e5fc1e2ebb1869888b2ec4495aa3778a31469f92b3e370927628d176598626624e2ecb26678b0c24e6f0319622d332b23fc5d4661c6e2a22c45c5c2e62ecb08b1464595c938bc0e0212a7549477a2492a129f0a345845aa636c30a38b861aa445a4a4ee2e61a8e36cb6788d93e7512e5493ecb10323c204e6b98ba4c0eb2581a4e8bace16e9)
(k 8 16 0x22ef17aa74b5146ad13a3e95a28cb329c4fab485881946ad67ad45193a13aa33e8832cdea1fc8ba4c45d1b8197665b3cf54abc4b349029cb52a8fb49788cf29c8d8cf8bbc5ea2b4a490f46de256a9c81877c6d0351ad6628906521d5a3c5217aaa44a84fa9cc332861b3d6a194c314e32cc367ad642b922e0b545bcc8bb0e364f45ac944b8caf51e661893a2ef5a08a3288eb12a56b0d6a9d9990f3fc4a95ac35d8f53cd171e63aa4a7aa7e16071928a37aa74438b632ab4a9a667591b798ad6188bbac4bc6d46b567c245195242d17216cf0cf47d4630c7d425767506f45ca77aa12891e3154a87505181a4c67aec2eccf32b0c890cf8d8b38591581a7d5ae9))
(k 8 14 0xff3c51b1f7214f47faed0b040e8ebb4cc892561462a57e7d8184f97f332ee4365103538b35d8bb54996321075da168310b599195d9bc85afc166bb909964a216b305faecb2266a340c5c28e663fcb35dc85ea9d16640cb33bd125081ed429f1128b26e7face16b51ea46cfb849373c50946c9b9e21fc6b1cc35a8c8b8d9767a21e8bbc43d642ff46c43d17789fe8dd2c7f93d1cc898dc25760fb253d493a5654d1b2a6ff81cc47ac26169512a4595222c4ea5c730a94ec645bc6df6117191de4f4b745c6de645c95a324c4835faa5d645c5491940d4c2fe4277c6c9595277bfd76c5)))))))))
(br 122
(br 141
(br 94
(k 9 14 0x31a9c54ccc8aa165789723e7f2bc4be12ef5384ac541d3374f5494fc2c908fe4cc4d6df3d4f93510b9ea6b5722b2f51d5ea745bcc4e88590b84a54e65b95e1165304d67b0941516f30a12dd3584a0a47e167353bac8793e43cef4b89d27c77a5cac9fe2a266319fc3fe924ca66730c64cd093fa7d6216a3fd327327c425de978593321e7f94c4d445a1ea99ea2a632a620b35b7a5e7f9cd4ecb2b254a3e2a49723e999528723d3a2668f9cc8f08fa492a97588849cc82a1e971572b33f398ac98d2f1911f3fce61249f96c7fc843cc3d2ea9538951d29e8654166a45cff416a2a710f9a9514853582c7c5aa42485fe82882d0c32cd612b12a3153fb0c3fd2398a3212e3cd249911643aa443d87390a39cd2348a1e2450f9ac26962165b9de9911643aa43fa664761f3913343c4a944a19ac267a20e6d1094655e1dc7325ddf330a1849fc3be66a88a9a56779e6724d6322673584c3eb2091264c7250a192d0c3fb0c0ff5392892a450f9ca6b0912229cdb1982892bfc92abc29d0e3fd166d0952249aa2d5e1164bcd5ff331351ff3f1ff2b99832cd5056194912a4594335848a1987050a930bfeba7f212564bb98e661dd3f91831a1c8ba9c3dd24cd170a744b0c254b112aa512aa13fd0c29dd214e5098e122544e9c41b4c6a161cd49fa764edfe99821c73a9a9e3e29c6594f050c661bfe8f1913253a46424e6b70378c6a744853a64fe5747330d33458a743aa642bb)
(br 119
(k 8 11 0xf328c8c89765899d65764648baed1551a9418c84a7cfe0a51327d2b4fe4bccc2562e25e6a635d92116f2f149464eaff2428b8971948aad613592661e27d87a124f62f3551ac41d4a1a6546859212c4cb242bb075272998fa8cfa3cc438ea8aa8d5a264b5294b114a0f27898c734caec538c50512d479aba9d16f313252853962651e4f102aac41eeb6a7328f2993e844c54449153c4fab1102588baa75aa8e7b11)
(br 139
(k 8 13 0x10b09da490b5452ab1088cf55285a9c222a94d54e4cd8a858c52643fa9c226924e8e98598a44535135316df3d53a7de68b21e42ca51332d854c44e6b14788b4fb2c8ea6a538aed0ca928632cd42d4fe9391111e65a95533d588a544488c9c5887f52aa62aa3051ac439902a79a89d0b651ac487a9d52032cf66a4d51129481a8a9c0b6959e92d2233d54aa214e5b9aac40fa4ac467a446a3153fb0c4a952878953f8951162a4df1d445321f49d0653f87f21254afce69558861a2c3892a65aa54abb)
(k 9 15 0x4d454519799115ba9c52838a758629d6ebb20a4ec875285fccd32c50e9828bb1625dc9d322c441562266aec4532bb318b77983f8bb5bc75350bb5b8f326451414ff111623fd055d9053fba58605188a0ac31464e8c3588a50e6990998ea0ac31c451d325898d77431762ed6214a5d9632d2848fc1587352221fd628f8894243f94645a6576b790a54888c582858c450575996273050eb9e8a723f192dc4dca7459575ace6c5acc45e61d69e8b78ea9c51996b10a358a3a47e0a9d20a22282a2d96c590839c2c45a129d0e21c612b109d1d50539a9c26f0b458e94443693962c154e12b3d2b422c45dbe7aa71169d84bcc92a129984594c9e98d4ecb08b4253a4950958a8e6a9f0a330e2a30d3a32d8a25a7f22c3f9173b13f91a1d764243f946909099e9f4849766588761a744cdf695cb484829e46146ffaec84fa32c91aec10e7d25642c34ed956212a51a9c2664243aec8c92f2c656176871d651ac4f3a48bb4cd1f909f45188aa1d86ad14e7d885618c3146205867d438a70734a94e43aeccb0fa53a8ca9a6629d468b3a88b2ec52a8c659762eca7519f4539766d4ccf6224cca73cc4caec9997653a8c22ae93a8a74c9e6c30e9998bb4c8979d27526586444e979cac1d4a52645bd473a8a3a54a74cb0d762658a314a72564cbfe67218e8568874e9213a5e68b32ca30a310ebb32e66a5196518cb2ed3a13343aec18d4ecb10e9da8cfab117658850c848fba4b13a89d44416cfa4eac50e79b0e6aa9))))
(br 120
(k 9 15 0x16f1120435a642da1e0fb3b51ac48f887a653a4984cc3caba1f114154e16c3e94e24ca72dc3d632b0a93bc1525b5399f0fa59432228c8a59aa2c43e2e1d23fc5d16a90448ee43a8d623594113a52cd516ef99888b3c3fa5c16311549df33088a1cb199a2a14eef09329e22a99ec3e56c30b14748e9079ec44475117fa1e47e0f3526a8e92a1532d5044ecd60e0fe5fd7623170ff4a89510f456829aa8d4a4651549562ef9995d163350a38c932b322225420cde3ea1d4a2549d25a9e90712a41cee6a7d5892d27b3f4caa64641c8cacc3a66a8e841d0f9a9f5620fa9ea1c264873eac622a914a8887f25c895888b2249930e0aef20a889110ff05498749529352874984749527d5882ec1511222a921e82a22ef4ca5656bb10f49d6241c1630133d465dc8d2713e2a60f3307d2756214e4eac5530f9a8839febb4cd27067a56224f5320a759cf60a18c9327aa914e49acd630f95867a8c87a64999338a93584812540a8c959ed044ccc34ecd61eb10b187c44938b11867f2ee1f0577b2c267358385d98c9382839899499fc67962638884a9629ec45050a791a3e88a0a163338382c59f2384cd53e4248fa1e83a13350a514e4ccfe031d1320b5a0c7324e7f1f4ad4e47e120994a90e5faec3eac4a799c45524942a4b72c67a80c3c8891d416032709954c7d6623acf13567c949ac246798b0514a829522669d9a89362c1c67a3e17653a1c9523254ac6664ad1f2333356c462eeb)
(br 127
(k 8 12 0x2a58652d217da5c1525ea2df622cef61ccc9d97a7c858a3b213e499af5f642c4854954cce22bb1199184457691a767dcfd522c5112742a64699c764252ca0ccdde30ccb52c18e6efb0bb77ccc2aea4ab49d8c87d54cedf2a314e959334ad8624c59935548a1cb5f223ca71fc8b5ec044ee424edf24ed7b15658264deb3061a74a9986bda8cac3e62a4d496be49aaf603230a4aa547335d849ba51108726526a90a665916bd0971575d9bd6212e45af51d74ace170f)
(br 155
(k 9 15 0x133266af266a9888a923b219c92729648833d028348c9390abc47ccdf2fb19e33dde1f2ef1f2cf2f4fe2a4ef1169f2f64ecb0ef32c3e5de8b99b0c1de8b8ba463bc77a46f9659114e51703e94a56cfe22a907f2a4ea8b89f0ca509fc4795ab131be5f6a318624e16162a9126f97d8bd17a7ca7cef6585b89ac2d3ef309d162f94149ea0a734fbec5e9261d53ecb938cb2022f4f944666f32425ba4efb0f34f89abcd7a2f6670b45890824e7ab1454cf7c885a0d7afb579231279ea02505111def999bcc49e6a9ea2a505113e666cb1115494193941153111624ebe6660eaf98abed470920233c4e5f6c524e9d828529624c880a64fb82c8482a6b094a885a64a518a4659e85c149aa16951059090b415354f612818b88c84646539a7612b108b93ab184cd4132a780c75520bf0cf3dc764e27ea74ce4624abf132a329e3f012428c8b113258a8c4596262adc3f91e93040a8e4acf93824d9f217dc149293391a3f0909d2c51f2a2cf8c85393b214753d54890b2d8b177c901039c5de67f2022ae65c8cf384aa42af0920b3967c2c828632a61280840a0e16af12320a979ce0285add7aeb)
(br 78
(br 169
(k 8 13 0x42c4999ecb1f626a5ec9449c9d967f22e659194cdf649e168b1169192326a77ccc266664153567c9d96a310519f35106bd858953e4bd9187cc8d4619f2390854ac4679def910620cef338ef65af666bb2564589987caa5393f92c464a999a2d861052dd16b38582a54a5897a618b30debd2a5328310530d074311649adc3e4ef418ef1f4eea35dc3c2a4b19a925829234957a28692c3c518b3428b1264e654c1c3794e50d12203273153305909214d44bc4a9674390a2eb122e496170511648d76287234bc27e17253990b59af61242d17217412028599f3505f9cd3e26a7324d5240566b110b33d1645d2742d3e4050b59c16324bd430b797a47091f62649348e029989349d9f1916692c5c19c771326f5986149cbb51c3df2eb)
(br 183
(k 9 15 0x3bc83877a83338bb2c77a2e589172969dc863a0ff590b7449532124277ce5195e9274cca587d29e76a314f1463fcf64e53c629df3d99a2df2f308cbcca345c1468b528b75ed0499c76421e72712679ccc3ce4e9d89f1fe2ea37cbec939170b18cbbe670b1de3bd162428bd2c97a2e0ef9edae4e3e44a90635cd4ef99a2de61055053579c9ca09415e9de22e2e3bd1719e5ea2e6b336592f2825e9f333097c8562828831cc8b5e899a4df3277d8a49259ac9c8b865ac66a27c8b5ecce1624e90bec778ef10ebd4d5230b17e2a562254a99a86f33cef7c89ab3c6f0c39abbd7b335dc243e4ef5185e9528b08b2ed399abbd8648461af45ea434122a0eeb18c91977867a0477916a590cec565062334199c5c4952d4e5de50e43050cfa1851a94bd2c6664cd2633c8bccd87356588b9de50d495da0c9304f4b8b12648324c74a2cce163491633537ace170f01fc9f2de7ebd8e8a52c43791653af5059a93f02c53f0b99a1f3510e519355893f82c5e3210b5ec9497a7b17286978bd928cf41c858a79ebce2f3584917059c26831f1333ced22dc9350853cf54382c7428d1fa196e45c56d4659a870593c9447d4650e1e40525073a1d264e2c667197c92713b67c5c5b8b723ea39da67250cb4988b3ed4647c809bd672f296998549fc6f49c1c5196e1fca52dc873e87f1dc831cd3209539a7c829474c97a2de82b337d0c144d63289f152572867f4187f3e87f33d165388b16e54acc47e865551950e669f37bce42eb)
(k 9 13 0xfb1def30cb77c8d0b24274c5d41242a48b33be327488bacb3354ac43ed234ce42121549d3271d3338bc74778aba43235d8bb3cc8cbee7e4664e52477ce4a91f71999af445d7630c43a2ea30b72a5864853337aee460a5a8f214588b3fc9c22d41938c322e7e49cefa5a8c146ef3591927aef45ccde649c9fc8445cf393a8c1acb17995f51ccdf6f929232cbb42e2e47c97c8485c8c799f73f083799236592342d672709f458837d87f22d861fd2145cef65ccc858914864633c6f3be66bb5e8908cb20e4ef324e90bec92a5a50d278bc2e0a147154843be7b2724efb24e5185ba8d215dc8c518d63bd16116ef6186b28df649c43aa4ef5dccdf30909959891cfc4cc9d7a17a58cd51d549270b12ae9f99cd482cfc58840cfe0b178c885c5d050b79190b92af612212b71094168e14e694245ba6696732328493282a142f62e2f67ebb08ea660250ca3a660b2711d4d60e84845d06b13294e20d7aa99085ec9c27e4e5126a92c7c9da869f8bb1629f99933276575e6575330193c6427a4ee02ada2cada02993ec4f88b33c9f2654659c964f052468fc248ea928c87f314a99e92792c5df2eb)))
(k 9 14 0x51916c3054a2f3d2b4bd99b2c6795e2f45eaa666fb0bd49c933f9334588ba4c24b4b4a9d282acd5f0b14e28e3e22d861325496e8b1328b93982a4e170f0bf8ca0a22e93913054659e2fd0585853c6453c158a445094650b3e9172c446526c522e49493c65f2cf1262729327d670b568a32c45296228d4e7f21e848909f30f53adc908a724e2ec522f0b08b28ccb3290f45c3ec454ea99e88ba1ea733c2730f59c2d7aeb0ef9988e97a7cc5c5e93328df3236591d3bcbd8593345c296a3938cf2f666f97d845cef45ccc8090133e463bc51952588ef2a67b1722e2a47f91af666cb054ccea61533349df2fb0938b83fa4ecb5ec2e122f43f94f3d4048b12a4b5530b8790712756c2c8388cccd2785aa44ce3a5690b4ce32416131719e999019190512a27d0a528fb0193833e4f3d4ce2ef919e838931ce169386514458c655213d88ac4c533e564f52d25aa5163412169ec142a67b118b9170cb58ccc8bb3c3e92343e5b0124629e1e3162f3d7cd4dd68f))))))
(br 120
(br 130
(br 119
(k 8 15 0x771733d11a4e9324f56a890994485ca644e440cf6b6a3c253a274ad539eca3a2c3589d4f489a98654f45a91a89162ad2585691a8913d84a4a9d13a56a9cf74b13a2c4a5a9e7a2c55a47c45c9c358a73d9174b44acc4694a55d0f11a5b58cc61724e9428d39aec8a8899e86b0f67f93a1e45898c543fd1329a588a9fc4e95a53c3c5693a67a2c4693abb95b0c10f1f51851c7c5095a4e9332b5d86d15a619fc50cc32ce7ab511a4e8b156a8e4e28cad2129d1664ea644f4b5496868d0fec387b2c618c35898a1d230ca39eac45ab14d611644d09a5c949e8894e95b291872b53845c9d2b6782dcac4ae530f0ad94846db5099ec957703)
(br 124
(k 8 13 0x8b0bb8ea643cc65c4cfe5ba9c296b70f645c9e27090a52de3a29c49a3f0908b29cfe5ba7424cbb45a128d9ea8428c75b3c28d66bb468bb1fc41e96a316eeb4e88f8eb67a349d38813ea3a5a4f13176cb0b753895a4e525d86d28d9f0313f539175d92767bad2b2524a25b2b11a3ad3b256782ed4a4ea8d0f8f8a31d6cf2124caec30cfe5ba743acbb14e1237837aed328d9eae440ca347d2647c53a2e4e587131e67585b5272b5d90911f84a4d962570f61d0cfe22b1713d89c244983fa3e37d0d77254691504993e458c62cd1b138487f61cf428d632593ab422e268b94b4ac8b9288ba4a9340d7629c49e268b7988faec53c3d965051727229e7b1304ecf4ad086bf89c95d6c5)
(k 9 16 0x4a90946ba4b913b2511f495461fc74a4a84a8e36cb2361732583bac3a62a40474963276133d9393d8d8a728c235d25cad63ef3053916c58da4e0ff2714ec5899274988b22a4551f8dcd42b53d5ac9c2e56a0d35916b1545b15e616a92b3dd62648b29c4fa4e8799e5398c46d4e730fe2824c9fc8b87a4c2869946846a2ca7264c60fe87a2c8fa1e9949aec314b12eca7398c516acf132bb3195d0c55ca532549bac2bcfe15e7f4c87f5386d15d4555e7f4581fd3e538cf4b9ec67a2d6a07b22d9eb518aa775bcd2b2b0b57982dd272524b07127277587590f8f8c349526265255da342d63e4985ac7d3a58c9e56212b1109879d69329cb521e758b9187011872538a749290f5c96243d120f35ac9ca3212eb35865c3ceb4989c97325425768d9aacc0934a902e946a0241c4dd4374a4acf8d9274ad660fe2734b808b513574a959e8b61850d2a569fc255252e6568d0834695b254b949b157609546cc41951b2526a11b31a8b3c5390620d76224a70b956656a094f5b49b15d71703bc956e0e3253a4d61139ec249588b9ea84e92563bc944954243dd29d16e3b8b744889c2525758af95a544951a95ab526226568934252b3d0d62b52725106a392b49927186848a392a34d6e9588ad2569e93b35075a26522243d9162da543da1e9f92575a767ab75385d2249889ea5422c819e8ee9d92adc2870f98929287092529ca8494a12ad2e64a8d5d85a845ad52a53cf4186b59eae44756a4752a2245aa04b916a9546cc42764e26a9d3883bca509126b946c959e28e2e48b67ad410288d667a21e9394a9c53a2f3116a4ac49ab40b66d49cf54e2d51115e87ce517130a527a699c84693b3d5c8bb24c539424ecf424cda4eafcad94c958b03)))
(br 98
(br 154
(k 8 14 0x88ad42359e52a545aa66102b567afc5391143d174a853cad175889989d92cad7e9308b999172362d8d7332d42033343a2d3e222808878ca2d1b12b4ac0d4e081a2a7116e5622e0e955791b126af127035fbcc45d524ad19528f91ac49ac445e5624e0e95578a911b4aac481a957e16319119589f49d16224e1f3d53bac2d59e2a52629c9f358ff2671111a2053149c3c49c1d2a13f331deb52227ca9d0e2d4a71a454887aa4f9538f9499f562cb0579f52a4cc4ec0d7e1fe87916a94389d8b85ca541f48bae52aaf06f35a4a45a2e43a751a127171f222e939590324e0e951f224e064ce2ebf2665c9232568ca0f337c85f8ee6f22c919067d54a1d4abb)
(k 9 16 0x11341d0f20e87ca4879771112394a224a5d71720287a2221e8d295115dbbc292ad8891315b4b126bf256b194c0c2c54b94889ccd162c445a7ca7116ad658a510ead16d4a90e8d22e48d3343a757610229eba2949356c5c8c93947ca3abccb568a55fc4dd6f911752856c8d337c85b5599994aad8892944452666408792252b17266ef1269195999be51a43cb112b1111a2349f58bbc2c51a0fa5d0c645a355af965899a2c4ce522542fcfa2b5174988cac2967f4991145c5c57893c4d2b3f8cb4ac4bd171999be5e715077b2d6232cbb19693126a9196ef94858849c3c9296a9594cae0e4acef0cf998b1879decb2360e69f9993f13f3345bce220fa53d652508b09d759be4a55c459770f1194ebac499d44ad2624dd6b15387b0de79a2d6b29053a4c7b16a8b9b853a4cbb0c63a99e79a2cb7118183d8cf959f41d656a709f2dccf999074461e8b02dabcfa99903538899a48cd645794e7d14e29e2a2b6233345bcc1e66786d43c4477843d653f1513f130b643a5c83897a1e268b998a0a4c5396e1ecb26624c8d2d8539453a22c879bca743aec33e662764a1e759539418784e984499f42bd265ba2c949e643887a4ceaa789badf33d1172dc5da068ba365222c46ab49999679a7c3cd5e5ca544593e498bb43aa62207f4993ecb3ac45d26256939989375c0d6225644517332661112be56938b883ccd1145bcc48d33549de4ce0640d338baec8b95981bad4b2d))
(br 138
(br 90
(k 7 10 0xb111af30e94a84aa0274cd5e69f1358391b149839d280a2de60fead0892b4fe4687f74a2d871707d2b68213a469114d67a56c2636112a31466b4ac4265e74a5689a2d860e99aa341f48951ac596ef1314f5273bd023a474a74579462766b4ba251ab3)
(br 86
(k 9 12 0x9313345bcc999263f891ca51143b0c43d0243c8794727588bb222a32469dc3d1a43e7eb32662668d948b329417649d656d46ca61e1e4890a7255e67f49c5d9667987f0fe8761aa6232b14b3f933459662570f14b3a552564e9459fd8616622d2a8d11a88aa5765651d29443ea28d24b2711b41e5247e3a88aa547170ff2a487a128116661946292a5b2cfe4cca35da365221ec3087ac889a0612103098da8c4f85951b2c4cd46bb588c32ed4a08f9d67a1274de1275a4c6c65c8e22ef276298933e91629e4621214d4b254f8b124c49c3c1f562a359887a349327a9291f54a3211a52a8ddf3310e2cd1a53c8d76117332564ae230f1de9189d21e5655d27899fc898a93be46a3618899fc46c3c3f93e4ccbb4691349aa42ac64918849d48799bbd9619645ccc6594b4cca4c9e5652d27899fc94a5e9183ecf64e29e3e2767d8ca8de6f9)
(k 9 16 0x22c43a767d07d8ca4af91164f919779358bc6c2a492a2e959588d1de7d25e7490e8b22e779d24adf29508d41841a2d2a22ca322e8321cfaa99988b8cf95a5421c833eaa646bb1d23bcfa0e93e9d4cf0f2519d3173e5161468b8a325c8b679f552c31013a5162851923ae94f846a5b4909991651cd60ee94a81fd16830a38b87f45a5445d4633c809fd167d54899cac22cfea108b99c65f2f325679a2630e36202465f3235d874a2c5488928516c3041d16cf5493e77b2c45a564ad197c8cf2fe2e33c1625b902957ccf5debb1f28088cbe5173bd863bd960e9404ff9fa56a9232f945c41986ef5d96e664042129f80cd52b2031714e50be4267014fa5610999ac5decb1122b2ef80b0cfe20e27a9aa332f41d073311a5b88354c8c2c49354848d06b177b2c7c9134f5de41d2352ccb44c97a7b2b54b0c89892a36569da2eb3879290a58c91945849e028cbcd1b8493b3cd67350f320f1b3f92540459902e91028946c5c9285b93f135f8239f632f90e92b23ec65621423a99ccb05980a7a8cb0d2311984c6e6a48c7499489466524f5197cbbd469d)))
(br 142
(k 9 14 0x11740cf91f23cccb22e7ca8e669d08b7999648d1340c9ebcdd6a711e0a93accd163f9033e5462a451be54e275255db0c4652945c45dd25fa1442529819093a62e9540828d1992ca44aa4b170d6287294f52af37c879a544cdff2b0e94a5e6758eb87c5c95a2644cf32ed3a266f332e3e4f52754499a7b1975be412b2b50c94c4ce24f5d624b272a44cd7e89c653b033aa4c1ac7ca8ccb9291340cf332d2a27c659d69322ea309375946b38f80e2a37c967251168b91784a4a955da347591722f033cceb3888997e518bf28cfb191e6226a96190327d46b93a53a4945ca651726651bcc2fc4fa4ca77cbae3e23335232ff126126b954cac9592b48d338ca4a2e5194cbe492a324ad19495f31724a8c92a0df335fc0d764644662f0f1335c8549c6620e2bf9289a9c4594da4f952bf8cc0d9e3ac53d16f32321733379845bcd3313374946c354cd414e8b7984cdd28b61977171464a8a32ed521474f49451d0cee2669f2669aa8e3227699933575fc0e02a519e75884c05e64f4ff95853c04eb202a319e80b0e2e21e8d11a49c991728d8fa74a722e27e6b12e579468946c056644c2fd6f2517e4a895116bf15aa3928b789ccc1124acf56ea712a9ea6228c45afe4acf1464a835a3572146358cfa19ecee0d651a3499448a549cb75fc0606b5)
(k 9 14 0x67962808b140477b3e062222066acf1dea51de619033bd46b13e867a0467a6477986146ef65ac41decf4c8c332c51c0d63652061f5de7514e077a8e1281678a3032d1b43bbd467d58cd67a254848c32cd721667774cd43a47d61851bbd96b10959490913eb99ab3d1a22e81d043f828ce274acd1a2fc81254519dc8b5bca41a60e81841cd252a8c61996b19c8389a65228c4f9668d5c84cc5f9ae075f08d59ca4759de2fe06cf84cd53a22e819debb044c75cf607193bd4e0b6752948fa128d23246a1d77110ff425de0ef51a9c3be129d4093932d262cd0332c2ccef5191f247094aaed1b2917628cbb8b89311abb11aa359895b0c505174a636a313e2530951b2c254fe23546bb7788f29c234d6b32564a4b6932764985b18d4e4642951e8d35a8c5183bafc6f498951293ea1252c650ebb81ac4758a3464cb948eb2067593ea308b1fc77a1e661fc99bbd46c34e84a626a31973313d8cc0c8cbad4e1decb18649c0c93851e128bbbe961f4a59d8ef23596a3588a31ff330ce57c0c818751233f94643a36128bd0c49875234875c94b19276296560a34689d58c2666ef5dbe55b25)))))
(br 116
(br 138
(br 78
(k 9 13 0x1e72b053a2ca379c5c33e164f5e6ef27628c79a2e8b9988b23277a8e37031e61764b546439e7231762dd1951cee061470310b819de870999770b77b3c5190346e124ad03146ef9996af31e6518a3598b3858ef65877a8e3717acac42eca34a92145d1642d6622c95a54b3798678b346c2dde4648c9deb112a254ea1bcbf0c21f5471940adc8b90b5a86f45887acca3122bf40a36072911359a2e1471783845aa445a672b09322e661028d51c5c998b750c85e71d08d5a87f226255e75743c59ad6561474e547131070b25e9596a22e7e1223fa2cb59391f49d46f37788d4f45b2450f28c96a6f0927aa70a322c7b11a6bafad60621eb340c41e36a38bc1445891bbd5a4ee322422968b48c9c29d1791a8c8b94f0f598b322c29d6613f3b51852ced171911745aa482ade0645c81a9ca787f2dc97bbe7a53e568ca2c56877a2e7a2de564aca7a2e333379867a53330cf99a2c8ca9d76f9)
(k 9 14 0x14b82bbc99be4829050fe8b8b846c0505778939fca34cdf2c31173be024ae0a246a34cdf2cb1173bc8b82c2c2c451be477a17055693512b9aad495c150b46c0c186b10ef22d86a580851cec08bab94681568618a949d5c4995aa35287b11eb513b35926a321622d275746cd6062341fc8b9ea2ec332c3a8659f50e4753b32e2ea311645d6622e9322c4991653a8e0622c44d174593548e4e7f0ef9ca46a361ab5f20b34588b2445295a7f618c32cd6b2716a4ad172ce16af04695af989a8c3089322c45a942951eb59e92d2b5461866b1170b10228d1e9346c0e0b3711341d864ae3a15f5728c33de62ce174f1de59a06c34683e996b11e614657a260630e0e8d0fe40d6e46a2c2065742d1ab35a881b0cbb08d9aa2c28cb59aacc48d464992b6197630d660fa46a4d16f90b54166a4164e3cd032cc83a06c34685b1ec8b2edde22cbb2cc9385a5453a4e12667cacbb8c88b14645bccc3116b326630c8b35927034680fa5ba5a8cb314681b0c29d228b206bb7788b94b23606932ccbb05797e9346a2e168156ca44d5175188b61827cea235173509f45c2de6027cfe8d9aa2cbb0759aa8dde232a321635a3428d3f61ca45d88f27cef51ac606061c1d2a818a322c44a0e9527e6a8d1076193e22e4d4faa377ac56a13d465172925667aef45bcc1353fc5d4613545b3d1761c1c5897614e8b30c54d64b59e91a1acbb51c0d4a212a311a5a9872b03fa2d8626b374750751c5c46853a8c53a16b557c0e0b1b))
(br 130
(k 9 15 0x45c2d496a7aa377c7c17a2e4659169d77b3e4ef32961475b32c30ca377d2d9e3bc275dea304ea8ddf278fc4c8e88ccd4ef13d49c5d5e23eef5d8831cc6723c2fd1a2353d15e3f916ad4f845cdc8f5ecd422e629ec5e4f0b27215b9cca5de1265a94f4b40449cad662a6ef2e449967255d846c05431ff2b08d5cbe43d89d2357294bbd961028b92927b5377a0c13a952a642a062e93116378929399ed4d024a51d4f5252b32b4e849a349d5cace170f0a73689bc2ccf4586d65856ac484b3d4622c8e93ecb0c6bb07f679355db0e5628cc307f0fe8b618ad25445a948120e294ad4f4db3551b3c39c2e2e2125aa7caf29c4ac53cdd9e8b23a1169f01be329e9cea6a736b2c24a539b6a61432542436a7ea7a1aec25d6214a8b2322da5d9e21c6d5d8a89cc11ea19a9b54e11ea514b1d3fb0d7b1b1723bd3a8b89da76322b436af422c2bd16bd294db198d841cec95a4ca724e8c9ac18d4f1b03696d2b8992b8c85a94e6d8dd1d621bc4ed6e35a2c1ad1a5bad428e4a1dd6a26a28dfe6b61ac42351256a1e5755743e569315a8785ba2ca343cb59d8ad50c36c6636a79492728695a7a5385ecac4ecf64b0f15e1fe6d2bcc71b1fe29c94bbd5a1fe5b14e6d5e8ef11610757244df252b2a74253b195d89f2b49d21ebd11a27a594e9311653556848a7423e4a599168d2d6ba55c94c3cb55e90449893568b924b29878b322d6aaf13e4590245c15e934092b0922d1a25292a450f4e844a7b0f5ea0c929312325fc942949f47a2c294a72fc5fa764abba99572b33913d13abf928938bd444ac4ad4f4ea2c932fe4a15e9322d778cd766e22c92aee361ccab891aea2c286efaba1ea71595797eb5949b61703)
(br 142
(k 7 13 0xbb30cff22f0b19e25485cd5e609d99bcd1b1170b8b813f1b6797685cd4b321630ca38dc5ceb09085bfd668b8b32edf30f0cb2ec4cd2af34e90b30cf39b899b0ccb07f20f354fe465a666bb7f9292166592329f335dbfe1e48d09054a2d9ec313f6190b18576ff053cd67a09f26ecf45cd616f38daf4275f217b0b7f85eaec618c35dc1cf309ea6e8b79c2e36a5)
(br 94
(k 9 15 0xff404f91334e89d5dc0c4e9666589d13b335dc3c8190f7c81f64213abb99c0c988bb3ec3c32dfe40cbb32c2ee66819e6ef4ec26ca750b18190740e3607f58b0c84a02cb4785d8bb59c3c5d88399c0c81976659df094e8cb162c32664e8ef4baedfe8510337a62176b13e861996b11971f404bb84a542dd3a16665a761240c65ca602b5055e328b798486a699aec2eca790b0dfe038a2e6661aee0e0758c95e8b1165aacc61ac41a47d4c5124dd2915f1b9e83aa6694a2c8daba4dd1b90cf632a7077a5cfa6186d0bf33458752528dcf54e2528d94f83abc53a62ff90aec45a1630cca25c5da8477a9caf9491729e98c2d07116c347c060622c938ef99b2c90aec12f197792724ecb47c2c6190b39827c7f8092767bcc4fc2d16578359170113e55d662336955d170b81cdc22d866588b858a4a0f2308b18d4283ccd76ff0ea5789f6784b8fe75538950ea8f33c0f5193a836cf542a76189712e7503a9ce1667a859615255d3f319e73d0af3fd4f0b050cdca779b3d161528b0ad4b92a4cd4e7512e45875908fea15dc6e13350e65d90b27ca730ca987f95aedfe09d8593342cb36584ec2c4eca576ef14e29d0b5992b257232cd535dbfe1e21e2055f0b14ec313a237357790f7fb2c1952a3fd4242cb708399bbd3abb848c314a6b16e21e5aca5669d09f59ac44e86b2a69ba0d3e5786d2d5290e645bfc9d59c2c14a40a365ba2e321dec326a5ac8146e325ba2e7aa713d46c45bfd4a4ad2a1fe8da2c835086f21c508de8b037cf632a70a51be32834eaee0725)
(k 7 10 0x5983aa768f2e607012022dc22e6635a3607291964ed1b24e9a9ac5bb0e06b11354690142d4a3bc8db0c21e8f212a377b2d622dc4f95e518519ae0216628c8b5fa76528d13d5386b4d60211e6b4ae16a511e1ae7a14a6b3b8a32568f61ac60725)))))
(br 124
(br 138
(br 127
(k 8 12 0x17651c0525177190c33ee9eb097e28c1f6a39dcb632751198197665a1c5d9462eca330e02405255f84fe4b0315745c4c5d96651cec9fbee329d186658952844a9428d5d9f62ec659767d91b01284a620643e268b32c494a79daecfb8caf47d996444fb2667da3576c508b819195d881acccb23240d3392aed1a40e222ec58a96899fd337d87dce489cd452ccb898637daa465845d2e2609198eab3f52df60b1298c6fb0c6bb99bbc9b88b32e26919f609f58c94a79dc6546ad)
(br 148
(k 9 14 0xfb1167da842cc2cd623297eb73be4a2eca32cc99a1e519f42ed6610382a27574bc4ceae4be9ef345a46329d1135b87d778779f74f0bb77cad421429125e589f632bd0bd778236ae79cae9217ab713395bbe4a951762dcbb348bb2baaf17657db51a4ac5896f2511a67d5c5bbec8994f236562bca727666f3162cb3e90315e55666f344c0cba5a4d33b09e6fb8eb1449606959f64ade6266bb1de95b0cfb2ae998cf0915f92a9357bce9e1672b40c4254149c4c89cbc488fe5991915e3fcac3fbed2616d95a267da4d1644c77bed1951bccba0c581c94498935d96661cac52d2655d0f5990f6190f1df4b4ed471322648a663bc5491a4cdde38a0454a4d46fb9c8a31173325643d3389cd4518ef99a1e576585f9fc2fcafaba1eb308d87b2c1c4cb494de53aec8794b44cfec312758d3f7d97623d0f1f665bbd621fca9296ef61a8e46ad)
(br 155
(k 8 14 0x15a5eabc9584ec041ee7a9507b4acac1ae66ad3f92713a45d4a56ccc3292a5693947c4d16c324e4aca5ac73d126ad15a914855e1de27c63459268f17ab799bec8c98a77867b14a3a46ef3fb2c2dc914e84ebee024cd5a415176289dc649db14b79288d2dcad07d90b16221aca70632dd1ec324c9aa961aca79da2eaf0307dc251d9e884c4d033ed1a10132d847793e47832dde7545c873e8549de7545d054acf4bf11345a7619597195287d1053bcb6952845296e2545ba2c41a7e024d4286125d48c4fa94b79e99489a46bf113459259dc653a116ef48c9dc0c3e9862aea79d90930ca73d8499fc49cbc3f9269f4e5171311a49d1e24d5e5452523a8295111b5f31ce4fe08f46a4e9311a0c733329fd3e27488a2e82933319fddefb07f2b8cf464ef99b2d5aa3)
(k 9 15 0x197230a7458b7130cf1254695a9330c6788d069538faad4996e57030ad9384a95ac39593932e2632e467f11d9585b568bd2b45b459f62f4ad6188722ec51de8caf5973308b9f54a52d0322ecb24e99bed1a19e4393f1348ca3a4693a66fb56a8c9285fa2d0f04cd163fcf4ca1753956b0c4be7a8c93b1172f2e88cc9456a2d3e19482ab672a38993318b3d2764f6670126617e53cd4b328e77190c58b88d314b3232a39dc96060a330cb327c4f8653fa2e263153377cf49994645cfe1de3fb0c4fa8c2dc899fe7a0b735cce9e8b3297f01077cf5134bd162cc62a4248a2c53a8e761ae671979913127330a19e95aa313b8188f2dc9399828d7d3b45d472513d51a7e4643f8ef27d473d9385392a77cf51999bcdf624e9324ec307dcae7e5042e96222d2b3d93bcc4651652e4e24a2cd2f3797ebb9181bcbf5dc8e0605b5992661d2c5047f9389397a2e262468196622de74f4948e8653fb0e57572263ccb32268b30e9629d2512a16f5f47542c39587996f4b1e73f7d89fbec3494a2958a8ecac95a028c97f235dc845b919678ad464b74585e9628f126b77d89e962fb0959595a8ca4c18aa72de7a27d5a21e328b798ef065465de6b0ca2548750a332b1525b83fc4cef569138ca2d8629e45e3e232832559e7799c2557ab722e2328377cbd77330fa414919452a1671f3ed4213e5ba5422c9fa38cf27ca5938fb295237796f2512a1fcef458fb1f7334fc04ca3cc24d171324afb5f8194a1899f67f09f13e8b8989f7dc9c1ed4b899f691845a8666ef568798a589a2c91aec99a7efb8ca8ec29d))))
(br 98
(br 117
(k 9 15 0x13953c3c53903b4aba9cc4c48eba2a4a129e731703ea4ca122ea59c84eadc5ca9c5c93a43a96872105095256a2c819e6a79b86f45c8b29d3a2bcb724c79a9cfa4848710e8b9e69d2068b90379cdd4a2bcb704ecccd68f0de3ea4c368d640a9d73192321e6af2fe263cc4591343a96820bb32c044e8fa5286b5cc645788b65c4e6633d0323e95840d0e7a47d5b0f10e5756250e431920679a731353cd45094a5f91340c4c90e2bc89a9e325fd74fa2267d22691a544a902a70b724e6ea10b94dcea4395d0cb43a062ea59e85ca8443a944e626af4691722e770cf89cac5d84cadcd719226264cf81afd3a10ea510e932264e62e8f19e9d56c941272917f375088ccdd4a0b9aea84a5049cdd42232a883d90649a3e7337529b67a3ec23e731724b6d13781849cde4e3ec990659ba2e262bcbb24e2f5d4682951649a0445d259ca3d5a24c611065b8b749c9c24d6e5f88314a8b53c0c3ed2b498bf43d06bb05d94f592e632734ec149192b50e068b9012672b388992dc959163b9529308b9f6935488b9f64aa4d5e2656e552965fa262a4b644e435d948a9142b72bc908b715293294819ca9c4be432b099adcaf29ebb1911e2731341526ad08baeafe6e1dd192b4414ee264950ee95c1526bb08b8c8993cc92c1656257053badc254f63989fc149f9ae3256a9c41833eaf0345afd3b1d)
(k 9 17 0x951074e8a756a1c4ec14b6a4248e5248c29e476d106a54e88ba9e9310f3320f235ccf499c741f66a1525694e6915490a727d9e8938e84ca0c8f14a4691d4f5329723a4ad130ee50657630bb219ea4d7229d1d7fb2c5384dc9d8ccec4849d538ee090b3d4e5bcf4cafb4191909d9ea0b2526b1309927a7d90a2e485331ec8996e3a19e1f67a33d5a33cabca57e5b2267b92d2c9ea3a4f51d1218ed3cfa4f44ea431d4c9134144a64287cf439a660b94a6af692d9293fe431d538ff23a13e57ae5379e9d49905bb4c144e85b5cb3c52ed20e6bfabca64b2b0bf948a9c944ec1492a0f293685799f250cf4ec76665749d13b0525220f6da9cf419f435c85fd0d4b94c7642fb49867afc99a53130fa4ec845291a4083ec851311a3eafeba23267c84bf4e8bf56c941575494e5bca4b609f3589f2fd261194fced4f570f388cce6e14b1906b8cccc9ca0f0f4e85796e7d04f9966e277194ea96433d032a33375291a16d379e89ba955a2fc6924243e7a92829e9f578ca953b050e22d90f48490d765217f194144f56182a325b2273320f0f4853b1d45852c84bf13a099aba757e2948ca7643251727f93a117575f9430bfa1bec7f9732b1f68bc1e431d05b14e37d5d0f4865217c359bd0f06faba42bf4e890a65733d0fb496524ad1906f2feae90c953a2bd0f5cc157703))
(br 130
(br 117
(k 9 13 0xa8a4f1716e93a86fb094d2e270905b9271394884ca47319e2dd4e8f0b784a767aa1176047ce6a31723afb6792b2123ed096793953cdc848fb4259e53a3c93a767aad1374fd6e17e9d5d84fd7aa72753513ab7948bd1428d2b48ea7440d3a40d5b3512a4f88f5084794d5a11c5f9cc5f95a9f4ec9d9f25046c944f96ea79e896a4c579768d1265ba76524b493889c24a79aab4226938e69faf93d41a749aa2e7d89f92a359eb904e82ccdf275caec9b93713e9d9fa9e7a2ec9fa4ca8845a3c5cafeae47491166b9938bf29cb99fa765227b274fd5113f8191793ab42af43819431173d9392513eb90e611e06a7116539f6839fa759f1911a1953a27d398991327217a772fc5b996bb2709fa875d93c6532538cf2fc651464f94a8f11ab91665f8b3166bf2395350ce652d5b233434fa764a47424e7f194dc46c4c4a97a2de6e2dca32949f4797217e8b0e6196c277286196c29f4ec9df701)
(k 9 14 0x51c7c33c4e95a5ccf64ef304ea8d2f9e8ef32e5226acf24b1f17a3bc5d32d5b290b63f95e1428d2b447cba9c93e9d51cf6960459755b2919e5888fa8c8b4ec94368fe2b415aef1dc9f3da7546275173d93c4c4f4a5ab5464f55e1164994629ccf24ce7251464996267d2c3bcb7928a39eaee5e1de578ef51ca62602bd26a394ab44ec9428e522c66e15a509fc568932dd42a34ecf64efb1762f429e72599866592b5d91349ab65214e84c4ca5a56c32eccb166426262564255977a748f61996ad11e4253aa19e8619968f09eb0e269d808ad40484cf45389d29e56b30abcf6964a4aba0f3d95b0c1078fa522872d9e97656bb1de528a1a4d5a45d1acb5cc3c2dd42568b75c861cd4b79287da8c918c82fd47250fb39a84b91099292523b2b17e51bed421dd729d11d928bf7d8abc76569511a4d64a494c39594315f397dab52642428df6ad1353592b55d26519351227da569312ab794c94a38d6959f7195886d256ad12b286ad949c427f259e93f43e56b717a5686d13aa31169dd5e7a2bd3f94c654e464508a74955a2422fdf7434952b2905ba567a4fc46afe4a14f3f2fe329d12b4f451c964e4951a2344e90a4691e32b95d9134744788d4ea8445c93c24c3899f6ad13549d1e2565dc9d3a0e3434d6532525292a422b49d9a8bb4ae4e24b093ed1ab9091479292e51a2a294a442d92948ae55a5640e32bab9471d045996baa8a4451e42b94ec659f03))
(br 94
(k 8 14 0x10f0eb8f9dc176c387cac2edfe94a1f070cb3bc4e976c3879078189d2ec7f49cef176b784cf445e6e2470f40e52212bb7fab413b335d8bb61996106cf2ec798e241ac45da96071914fa18b32ecf38c9298391f758bb32cef0ca529434ab0e1f010a139850bae6e43d1e4e90f40c56aedfe0bb7fab43acd701429034045dbfc8ca754a0b70319640ce61774f5bca41cdd7371763f90107b1866f48d433d938f32932d2856e9d2060e631a3576ff4ac743bc588654ec9d8616e8b1deaf7d8ef65846a54a1286779949d0ef99bfd7606b808c358847b0d9e5dc9c404b33599e0ca35a74ff5da345389d3584f9ac99a74a733d162744fac4a75986b274b111ea733d8610e58871244a590a74ff5dc645dade0627a80adc84865246955bca4a384f9ae4e2266b5ba75d725)
(k 9 16 0x32c7f972bb116c3125575338c91917e53c066eeb0bf8c8a70be5faec61aa572232bb7fc0c9b8c332c80a8c61aed7220c9314e5caec8c8bac32fc1d69f8ca8d3b172a28fa0216eb9909019b880cb45f946878bf75c653a9905fc05723acb909f359465f9d7014ebcc758619970f26eeb2268c8b99ec0d4e1f68d30c518935fa7b034244ccc64cceaff5d9030939bbac79a66126cb30e1e12b511c424cea4296e06b96782970f6592b50d4b43eca931f63ecba1870747e1e25a931768d84a565243c35a141d6935490f938c31874996a54508a261a762073379893206a32eceb0a350b0d9f352265f867a673551881976a30f645c4e1e45cf327ccf75c653a1628fa52678cf046ca5f73f9c8468eb1f19691ca42793e469decfa5a8c28df64e54b13a77a2d8610e67a1467bbd97331f63ecea67c9c4bd4349df6287299188b14e3289528c8b146ef7f8ef4e9d44a8ef3fd46195626308151b3c9a91a235fe8799aec6188b96d2623c935187d8b931c654e06f2aa7428d864990e46ae57650d1918654d5f27cff51ac427d1616c8b6189f51a745c86f4e8a37faee6615749c643fd26226a5a4c38ac66a146931febb46ce45894e5d851ac451a9c55d7ebb8cc8e521ecb92967d99ca794b9a96c95a9623c9d2463223e4ec30a1afd2620f354654343aec3591e10ebb2325b135b79ed3a14b9aa873994a8d9f0307f0878188799c654e45c31a2e234eab95d88745c8b91c4ce3293a7d3a4441d49d8988f13eb927607351760c7651729f81c645d8814dc3da75462728f2e49d4993f2767bae4aad)))))
(k 8 14 0x9f3bca91054766e233054ea2c3f95e23a88a0b4f41d1926a8e8ef82d8516f31de2c55245cef14a82a7ca94e9fecb12a54933778a97faec549168b896ca410e4aae443a754a46cd5055d92925a2c66aa90a590a0a58bbd970f1f64c94e3ec995f873838509332914a4ca7516274119479f5635d17e8c89329cbf9f92929e431d54bac5f96215d49ac4fa2529509ba975d94afc57526b146806f46d757f294e89d4462a2fc49ac44994a24d627d16222e2622caf091aec6411657ca6ba695fa34116695f913054a0c775dafd4a9d9a88f2265f88f2e54f2fd4a58cd45c96222e264dd7f110b7998af2ddf633cb75a89092ab72ed325b449a45625b44c9f65a916915fca65a1329516a54932bf2325483bc85324545a9164cd5d7e9d22616b074a90790849d2cb5132275165ad5d7f2907b4a9078989f1dd0790ae63b03))))))
(br 120
(br 98
(br 93
(br 91
(k 7 11 0x4442d6870529443cf2ed0a5839078da2c20b0f7587698c82b0e3612b1191c349d887a9529998485571113d3d54f298dbbc9d88911295888eb22cc329c2c8b5495369513383c86522370d14a75c9487a433182c0c61a06998792249785d3b642a10ba4cdfa869434cdda953184695a4ec94878a7496073d1424cd3a4abf487a0eed949430958f93d8793d7fccd5643ceb40e0af9)
(br 101
(k 6 9 0x414ff43c47e0a46dfe8798c1be5e2d63e4161f0d1fe10f31a9cf243d16f9125455055093a4bbbc4161e15a549bc3e61e8ba08ad1f241642a12764a1f2ff769214bc7cc7c4a9f30f21e8abbe6693)
(br 86
(k 8 13 0x9cc14da44a4c44a0e52ccc888898290552b0c12661c1e2a2952f41e4a20e75912877e86311275a4e0a810888a5a0a24912f8871e4e224a53cac61c6d162631b092c15d69321e8db0c525194892f528794bc29d4a87acc8d030d2662e9153f5071ea41d0e7561886a5a4cca79e82ecae2a8393d91a1e2210e435270776aa44690288907444a55f8c3252a72568dc34879438bcc4989d652c960b03040c99c551b292b2a53c84e5424e502204912c94322ac33c8294a74321e8ba4c4b53f88a1e8ab0d132b1290f7259f94b0382bbc4be9277a4a112ab24c48d8687b691f105a1882bbd263bd872b23e88a3225e5d8accc5398723ac88d1265f2fc4d95244853a34f25b11a434939797e7112643d334594e41d230a79ec3d8687989051168917e40e0a43a04868878a8c382887929e54af9)
(br 126
(k 9 15 0x83b0c3ae2e81a0e9311b77a2e8189548461cbe5608bb6c8449c5c4ac0e0e811263bc97cad034b8999272b8ac4454a428bbb423e889db439589d43cff99837cac3fcb995a072513a41d173320eed0af4093377c5d2661be4484a097261c348897f033b92121d0212699a82894a93b25b1725699a5b110a4cae5aed2769990f9587f21e37415488323e90a4a752661de56ab0de3f92f2fd0649c5c95a8699a1df2a523e5c95245876aa439a56562be2e0ed39cac4a9ff337c8459749522f110de4585c9de5d8bbe483a563ae2eed22e1da524f92ea72a122476ae65681c152620e82843ae5f29d02ec44ed0ea45cbaf99088322e0aa110745845df3212e9153e50743aa586276a9236772368b13383a3ef903a956439c5f254843aa5724acac9d844cae0aef090a4ab9186a92e861906819c85311150666831495053377a4d13171174ee425fa0b035299c3e5d618c8b4348894aef8d8f923e951f2445de4bd0552d0c444ea2fcef25652254ef2e60a9321a7c91113b0577b0e56256c3444f90a7cee42a50ff958a58dc16067b)
(k 8 15 0x955ad8cb19f2ff25a4992d61bbc3be8627f0d61c6c294af868af7cc8c4364211aa7242a12d67a1ff2b2c73f82c0c9296a58d592e5da2d495a2e421e4769865f49444a547684b94ac33bae61a494294a15f8fe91bb41729d90b0df21425a8f94a53b3d29f21818a52524ce23150b52a5022a54b3524a495158ba062bdf245c870f9308fa4595e5aa566a8d0938a82fe0729266f99285aa66ab24c20642c39aa748891a908bf8188ba9424e2f294a861a94559871154cb491a064942bdd71749891cbd870d0932d4ab9487f2fe2e14ab98686d43c4accca5a1e1e666a112661a465552599a95f244491a5f0d0ff2fe568bcb499887619273554bb4e307)))))
(br 117
(br 84
(k 8 14 0xbf86a14a188f116bf9991749c1c14e67a970d438cf5fbcc43ccf2eb2c4f49a92671838712965f9751579827a8b2ea4d9617465a4c46c8b4391e24cab26c7525e90c04ba48596817eca419e33ca795a3289c548b92b44d1653c35e621f3d1e70d21acf658a70cb8cccc40a3eab28232d2f4592b27f1f53a4c204934489b232932ea1b177ebe445e1a4f45a94f0d4282ecf45061a2ac939ea160e0fa5d085176830d7995d1264794f3d09aa3d6a1d4cf3cd1b53c3596b108b86829927354360e5751705d45a2f151358bc35e608f94e2f0d48483a0224e1b417ea9442913159678710c69544d56858695a0e329085438e33513549c360e22e4ae37290939788b46d3f4397f1927e8c85d8b8738dc85faed)
(br 124
(k 8 13 0x89c350550d2f04f4a68d3c97224d5acb0cf558cf818539e63efd0ee5397e11749ae440a9c5fa945fa2e29d178faadfa254868718faac8ca564aa264ae0a40c8f067d6502859ea9c2964abf798899e6810fa935688b1e65c879a2e2a4cdfb19434378fe4151e3cc94c0d135fc956e9d22e45d191271397851e2620b1397a2ced5b849ab45694a5bc8c5bc0c42a965b8a122e8156c4e4a26e9592b97a4c29e324fe4a8bc0dfa22b2525f1914e494a3a9e570d1264e54e2969cd1e4a0b638a734745c4c8a9394fc56d2e4a4fd3986c5de6af)
(br 129
(k 7 13 0xbf11b07095538a4a055e5fbcc5a840d2d5e5f846abcb58384aabcbf7984092aaf22e5a91953b3dfa15e2053b251399e848903217e89d92a2c7ea7aa717e4e52529e7a7ead56f290f38691945dfa17f0715e4957ef39aa945a95a2d5178391922f2d16b0d79ac445e7244cb529d6e29de629d177e83d95aaf0f6a72941029b2b52b57a4c3ba565fb3c94ade4b05)
(k 9 15 0x9141cfd0cb41e7a41dfa157079aa0455883aac53a4dfa6596f0511b7e99620a87a26915bbb4225fa5ba944a54e92a024a525838538a73aca5fa1732582889adccb05798e36fd7684f54e4f56a9ab2c5c8cb94c94ed1295a9299292976c1cfd0b12bcb5318e615f2519eb519e57a9de624aaf49c1656950b14d91b3cc79bf54e20e175e6ab4e88f3cd135a892a3c41526ad3cc3588d49c1c498829da93a9833a0c97a4d9efd5782be569346cf308324e0a2d5da2d652fd044abd27074a88f113529da44c448b29382ab44cc8f5589cc4ca991a9357c1c2ad0233c83a4e0a19e53aac5695e937684651e8315a29a4d4afd1024687ed654af345c5c0b992883a4e2e9d829171732516e9125d4a0cba9c156a1e45594a5cc6c46d12b516e917685aae48ba9424e0e2dcf35a94e1e457a0eb992c14659e65656a41cf38bac4578796587324e0e48c2acf2448972bd7263162738dbb52a294972747e9e6af14a4155a5253a4d4489493491320c933ccf30557c943cd56494fd0c71b12707272a0a6af357c5c7ea724e5e622f1b3cc8bce56215a790795690ab1a0839c6c4eb2c4ebce6a15a95c951b256f322e95a7e8d92e256f357ce60aa723623e72a0847c6d0712e4eb2c23c8fa1d56f39a9070ada4c6d250246922b6b33f8da56f312e3cc87c4d4e57ce60ab50912bd5a29cb505598d0a970c689abe3615e938389cac4ad2d596ed40820e65855cfde6872fd0335045cf359799413ce26a516e929962fc7158c9fa4e0e2accf19e738d8a3c6e26ed03da4c3d91f1314951e2725569135b8732a69ba8f138d8ad15b3915a7965856d4c9fa1e54d2b57a4e0e27ea3cac678cf9f8af33e8f1b79c15170d))))
(br 129
(br 69
(k 9 15 0x139434f31e64062efd19e45c2fd02cf8d867a747127a52c860e0a952a55e735147568f315e56c1d26224b55b84ec1c13b078986d13b075f89d67c9416ab733e3633e4a799134960f3d0a913a6b9e883b3e42fd4085ac6c4f63692adc9899ef3099cb6262d67b0746ca47ea1a2245ba54bf9f82fca8c4e663ce7b6b15999913a3cae0e44d2145cf35290d41c5acac1532d95c842855e224695a89554cf446d2b54afd9f11121839e612a89c1c958a93a853cad9f113ce7a2b53d48425513998b790a764a2543cccf4e92b4dd5e54cf417552528a5338af3d96f211865b92667afdfaf914a678f94c49128ea514a7cc955a12b67a3c89890abc67ad6567b8885299e8f14724c53e22a7959edfa13e3d911129b6a055b3f1faa3a948685ad1e56cf8d8cf43433ce23e47192a1aaf06b5653e2b32b67ad5e624a6d4c43ca944b54752a628914b92be56f05)
(k 9 15 0x5fa74af1f2829114156a16a1f27f256cf92c155e0fe9d0f2af539ec9aa2214f1189a0a274a71137c95f250f94955a7e9e6122af83c5e964a53515a294f94e9f42fe6a949114d47c99e3d89537ca55f251fa79a224f4fd7c99e19e7b4b88f3cc409ed5ea795a4c495278291151e2644c90894c96267b1230bf92be53a6ba5849aa441cf31ec8d949073cd3519e17f5794c9494bf5f233cf91f267ca60a9d04b479053d8b944e0e44429c7190ca429e53057ea5e5613a7f142589054ea3c19e7b828679ed0254a9c27a7ea9cb1ac65212995cfe0a62c88a5282cad9e978db0c7ca22469624d60248d0707d90be41f6528294a296908fe4994a6f1f5f29d928a9274579525691a245632924a7ec062e1257c856cdc7cc960a2dc971fd029d07f7983fbce6e3f602a96186b16e1ad1b291374967a4ac443fc1427a9295986c8d074793d087255bac56a414af1fa9d15e7e9e4256223cdf28503cca43cbe67a588793e42c4da40ca60aad1235884aca5054eadd4e9b))
(br 101
(br 75
(k 8 12 0xc386cd477ca44352a1170d90a2711282224ef4355a3bc9f5c9860cf77d0c86c4cc35ac1423f05958ab908b52b44fae61aed07ec84ef9492111a27d565c830d3a5d54c1e6a20f2b485da12b2b27a76a5a33d17218889ec1c77c5447e221c48783a275115a4ad079e9077e8451748d8a9e42a60e2bf3d89a2df33309e9fa9548455bbe5213acf13b2115646a566a27a2ac45cf4bb2111a55a56220a99e8a92893d3ab0c1e5133aa4c3c89ed0d5154972cf12a0fb639090d24e26ab7c8778a77cd0c55c4c4e9161e54e9330e0b0f0b52e4c30cf908b530e0e30e1a819a89e9ea7ec847a9217e8eaa91faef9485494e4356acf21e538f523f5944d6a43d1f99aac19e5d548cf86b0e221cc558cf40c844e56a3c9730d27cc38285599e4fcac409564fc848c8ad2acf24884aaac9f5cc35db1b)
(k 9 15 0x43d2112387bbc8790f6191621ecf53cd4538c321e45a9e6a8d12b3be2a13eb96788faacb729c53b3d1330e363bc4998707224cf126b987c1426cab878ed48c5b87f9cd570733e3649c538b14d85c9127355c3c23d624548941d0e3fc33c3d5667c6e5627489a460734ea04b19c9730f08114497a2b592a61deb2cf398b119f5914e4d96233eb26911ab93fc6e1a09d55c9c2751e55c3c225625b89aa227355c6dde21a690c33491b15242099a75032194c1c44d0561a2421a819aa0a46c40c3d4e4d51118679a37053b542cf45ad467887a2c619169199e46d3383c84ba20f3522683a1f3d10790bf48993d8793d8389ec1dfa759484cc8b67c8418667a6c8f24e1e998ab2d44db0e364544ce421871b4ce7acf4597420e44ad55627b0f46c22d273367a56224f48a9e4226889d4cf9e867c1dfa8b13329d264f51303fa6c939e9e5860ff2b52d3324c99a763f696cf45c3df22232d0c396a1b271213d430ec69992b4cccf119ea1b0f24683a2a21e88aae6620e869dc3fcce48cfe9b22a86a3d6a095bfcce33cfe9b6190d4541ce1acf53c6d62a9))
(br 121
(br 87
(k 8 15 0x45494a972514a8385d126718a87167c144551a4fd579ea5b110a4c454afd095095224b92dcf6220ff072b2cf29238913158290141c4ee0e4565633e37059aa7c80a56257119690107145c1e6a22252cadfaa90bf80a0e26ca5297079285f8a95895b4ac465a52c163112353645a444689b58ad62a20511222a57ec5c4ad02162590932460a5889b2fe926914a790f667a0eb99289326c52bf4236967f8b8959ec58a6ca92554e2c455a54564bf3da056a23689c443891258c71838acc6d9f0512b44cb646d2fb1a95170d0f64ad4e24c49e268b27e4f4ad93c944ad133ed5cb649ca5c5c9fa2f0d0458793dd2e4b0724a4953d88a2e2972529e2a55c4ad2e1a14e9ec351582cac1c69611749d5795a4cb6494a718c92a7cf60ad9292b86a2a9ed2d17133f89296345c34b1c65172768ba0a4f633271163eaae93cadfaf9)
(k 9 13 0x26a829055aa7c61a0a5b91941556f90fd55aa48b8c37c89f5a88ba4cc354814b594ec5c2b32b8abe4455112d8c395aa6667f10520a9f95a2e20a3fa9c9ab0e1a2ac5f99e8ba541599e9a4b98895911f8a99e3fcd60a9f09f288a0a6b6d5f9052565fa048a99eb1ac869224b13fc356a4ad35067b0e568bcb433d0219ebf8891730d4afd0735a92f2fccf222529627f61c35531b0cf7e8a79a90746529468838a78a99e44cac349130d8290522686d649a886d6523192254a1fb2b41c97a570d45c8aa0a4f6321b47f89c9c566568ba0e33d2f0a7accf633337c9012570512b9ec4444c3440a0a4ae520acc153f2b0719ac34d244d1315105446729491111b354f667072028383391b49cfa20469acc16562b31b86b3d6a4348ca5610f0d9ac541fd339ac1c4fc958a8954ce0f1122229d1944e2a2567f8692f21b4b7ebe496a1a0f93fc550d2e92d27f0d8887f51c88ccdfaa502ea94f98a92d889113e5fa12b2b111296b31b86b3d528b))
(br 97
(k 9 14 0x494fd41c5b9fa56c9c29cb923e565696e2ae0f0f0fd2b5f214afd2b64e16e5b2ae1eef16e2de4e252ad2dd2b26c33cceab878cf0ad3fc5e36811070cf266bf83aae6a2ac3dbf4839dead1deb72365216e811a489528ad22a52bf50744c2fcd2528fe2aca567c6e0a24f253f487c1c828ad2fe4a41e1f1315a23dfa5b91383ccdf28b05b8d87f46d1e1132c6528f5589d1570f0e62c4ff1b8681cd1ea1274ab7791733d13414243079a907768cf1eca182964508fd0fa9e9fb070cf41dfa4795b1740ca43f494c1d3a4d8fd1fb07509a4839075f9110fead87167c6e0a414ed21b1189a2516b51fa4cd138393f43c38b3e361fb0f09fb3e232344c2b33f43d561ec224b9ada3e0a46452d64892c4a8ae59f1b8692327a7690e10d5ca15632b44c24e1e156b999c1c5583ca0aa710e82ae656fd7ca5c2573d878cf17e97ccd13458ff17e5599f0d14eb121a4555621a9ec8d154390d67c447f8ab86829e7aacc359eed8d89b1db1b15b998f93b6268b10f4b84866a978d87312d4d6669755846d9e4ecd487a370d2232d2668d9114b626ed459c60e43d171064e90e1079f9f477242714baac33ca597867db55b83a2c2ea2a7689ea1c45c85f21fc41e42970ed83a2ce222c88877ccc937c8f941dda730978890776ad4505177c9da10f4da1e225d33cac1c5fe1c5022fc4ba2a67a1c4b88b26d9e5d889651c54a465210f225cba43caddb1b7e85b26c7e9da50df2959294f5367f07f4d82d936811362ec449fbb50f1b10f21e759788a912818d93344d3d17e899d60e2670722a5d8884ad299f8874a66707768fd267077ca2d5aa9)
(k 9 14 0x13d3f54e2c56a977790f3f51720e889117ead44fccf7ea0eed54883bb490876b3dfa8b0cf45ad43f48567abc53847e42fd173055a898972710fd98c85da97023d62ef0ed445055c912955a8909fb172427aa7a255fab513647bb55343319411deb53b547088ab254c556b1f1112c62a4ba9c47e424d44d53d5ac440f35942bb61a445decf0b550467bb61a88876c356e08bb6c844ec944a4a9b6ad4414b52a4e2ed8387516b1123e67c144f92b54854c7ccf90bb5fb5323e539292b305444ed908879fb0720e889fab519e1c60eed5492913d5ac45df4339826a3f68288cf55995a548384abb4a57ec8412121ca410e0f354094a9d1fa17311173359e917588255125cbf417d02589730790ad42766a969da2c5172b29ecd51e2c496a7b1119eada0eed42894cfd1727a5fd6c0fa52c457f2b23e9e8ed296422957e537eaa666256b52a423dda83883aa56a1f2ad19d3b0f23617f073e66614ab74942a54b1b2427cc1e1e8b1337c824e0aef43487a66f99c90d256ed4b48b0f99ea5b33888909f33383854d1c82c3c88911969db2113e87a3f0d0a5a0a520b5adc3622ef8da5c2965b7c82d68f0d216364842d512ef3e56e2d25b48490be6222d5171da3b61ef909ed2d272183abe26ab)))))))
(br 90
(br 93
(br 129
(k 9 14 0x84a8c990b122d0988852ba433d3aa39accc212a33a66a1d24ca76830101f50951a066a11ab914234903098885bcfc43c1ccf588552e488c25333d03d9464ee0e56a36be12a509ec848bf1dd3aa3162e99a8e927e28d9f3d132bf222ada187109b919d683a756f2908dcae8e2b53128698ba4a18af9ec99958b33ad362657e2cd5b2594898ba49f88b4fc7b95c444ea12102ad286991ecb79fc944d4b79f8a367c6e7b0524646dde173111578da8ce99a852a6b250a0a6a9fa949974c8e0227eb720a38838b3d461c52b74cd4efa3c342e4959e8ef1372509b9ec6c4d89b318f7434c894932425034328650cefa3c14bf0892a4b94689fd0cef4ccf55a1dc4d6aea38cfa19df1b1478d8cf99c25464c52512b011424a8a7254ef40512225373d1d69884d8f6959fd0d6f1d1298b84a93d3ecac4ce42b717e879214ce6a2dc99d254794c1d1651d2b20274ccc52880a7a6f4cacceb1322fe6a94c1c83a1a2af3b1463dd0c51cce4acf4e89acc49ac1c2fcff988bf83ca483852cadff4726a9d9250bca566292ca686a38a3a8c999eb3e36fd)
(br 119
(k 9 13 0x1014150916698c3c58e3e8788b59ceca0a6a19efd8b925879258483f5128d08b2a4897e844a754674a949296e659d2b18a8ad15a7e96e6590197a2c61844c54cf51a741465b9333d448994b8a367c263b330974c897748c322230e0ae902fc5586ad0977e88b25e0a999791123a28e8982844c467a187055688aa7b0574cfc3a6668b2982c5ea0f54ccfccf9ea2b1109fa54b92267a4fcc34555a455d3051334ba62528549422a536c38abf4ce43d1141488845cc49782a64b1454cf65caca0a6a9789974867c34f55882c52a4c8b9469093f512453d67a2ac991564ccf474c5488932cf3984b9333d1326793d31a54e91eab1a189927a4f6124f5fb2f0cf7ec84409094d51a3fc8b4ca543f54ae91eab19989ec451d07719ceb350ea1733d4c93d55a5c204895591a4351d4ccc450532558fd3d666a52ae0c76355d4b3a849696671fe2e25d571527a3f50d44b3d471b)
(br 89
(k 9 14 0x4d59f0706740888a550e4c90513b3b0df4b46c7c4c90d4d51a20499236870f0875fa2e10ea310d8e93d9489ac1ccb2b66292a343792543a661e26a870de43cec5198c19d0e19c8751a94888871be2e4e53b2b34186a663eeb088887769c60e10f352a59608738c1c5485f90e71448a8a1d72fd0a28290d4550ee95287fa1e254275730583a227b12a445294388b82ab46790e3fd0f82b2d1a1252230d438435da88a1c7fa1e8b4a8871be0a8d0e22fcff4a8ff1ff3d5464a9b1119491176a3a32e1aa910598a724e5317687497c444ce43d16951ff259491f3fd0f9e85ca1c879fe953a4458a54c50e3dafea2fd4ccac3b50e658549074266a670e254a1d461da33a430719e4393654a8c27e8786ba54a49490c744f501202ed2230d11156c950e9b13d27aed22283c350ea94c9074fca5892ab450e7b119f94341e12871258784cc943dc467e50d0784a545393552d0f84a8d1b23)
(br 84
(k 9 14 0x4048bc6c9eadc4052b5891acb26a2551a4d67b0729283a5627f092128d8cf659f67b11058c879a9f5620ab21cfb3d88ba421e224ad0727b1146ab48b8ad27b119f88dc5d3f2372127e46e42ff98923186ad32e5626448e42b711a90b2e031d11d445155688b96e26d332f80895c4425657290e2a48a34a95b15252446573d10e2fca321c55a54e33583bb44f56220e8d07f46a64838a346ab6522b411721998991d2a595d74349321972b46cf6220cb4696e2467f4ca544cafc8da2ea38ebd426b338fa0e19f338b861d2c52a2e0c394a1e0e0a52fe924a8be878ad8e56115b192f41d872b22a98a1e8b9174843a47161cd60f3345848972cf294438ef0714647d154a4e2224949c50f313a4a4a3e4766247d9e4d52983c846797e4a5eb1709521e5210f35187293b60e4bcbf8a88d448e92e54b2b8dbf445c18d471f758cb1969908b979975310f16da0cfe0ec39584ca623b59e4d446962894c4cf31d4c4c8995887143b0c2fccf398cf4390f3b87718cadc5cfea38d88d0e98488d264e92c6367f14a5889f9fd329b0a8c3cee1dc6345ca5c24fea314a14b512a2ed83887a6d463b55a1da954ca1e470d)
(br 134
(k 8 16 0x1c4cb3a48ba643f65e5f8fd12b3567c6c07f17ea299162b71db31132cf8d92b758979972b256eb1325c9d212aed9884151aad222992dd121faad3a47ea652e67c6cc7530774e84e63a9287754e6b0f2224d48d18d031f75844b3c18c26489296829a9feb64be6226a6567d4c8797e254896795356cff1721e56d622243fae54a5b9de36a31254bcfd8790f1373f8388921c97ba45685f44a042c49aba67e28ce91c4fd2de5e679de36c319674932224810f656996870cb4451a9511d445125ca8cb115a2228722eac9fd2a9907f589321c54ae9a8858b2c469362c4b992a8c4392a43c849fc44b3d4671202a8962e99a844877295d33b1211c512749d45187f4aa656f23)
(k 9 13 0x99a89fc9b0749113b60e7126a4c68650c678f9fefd559071fe88bd43f94346c147fc748793d83bb450cbe1db43839d6fd4c9cc2c67e19d438f8989d7511338899dfa2873f829334fdfe32c65ca4993a4979968b8784fcff0522282a5efd0fd4150288a6a565db0f2c658e6aa88892e51a262fd1db514cbfc82b3e36630ed91888cd49b246b70ab95bf6c641ce90c64da6447646b79f90720eab26c7f90767bf491add3a24676a644c8994d91d3b4e25190f19f0531d0d350ff4163e1db0f4168683adc132ed98899838813b4771638f98d9efd8d883bf467c6c879352dc67bf637531077e8994d4b719ea3a5efd8db0c22a98bf4b77f8712dc94a6afd83ccd172108194a224cd2319ec39a81570915667d24e6957688db3c33d5646a543ae4a8092f958559ce0e8119ec30a54048928502156cf4a99dfa4c420f297ebd461c9441e67011433f60292a0497a36a18496228d2871d19efd2624c60e4c656ed3984451b253b646954c8416362365e1b42563a7aa0a89a198c226221fa8724a7f40b0d5a22a829153adfaad07f1da71a4c1c474ed38cc494871a88cf2fe36284ad234838ee5f9c53b250fe2fcc39a9337e88941e870126a318fe225fa2867e93ccf55844bf49b1fd325b51520e7ac6c98a02415154763e878ff0946a554717))))))
(br 103
(br 101
(k 9 14 0x116f31d60ce3fd0e368798c03bd0cabbf63673558879ccf32668dbf52e13a7690746dfa812654616480a244063a76c9c22636fd45c8420e95469015883ecf62243d09147014ac87a03218e845a3443d074583ecf5318da8c51907458818dc85faa9046cd60e1026726b099188893d80a2ca325705938991224c9354e8a94597413b35399354453b45a544d4cea308d45826a548d1ea3ba7489a1c161eb31512124255335918a30b0c254723939354ec4b9472387854656f312a23d632323e22e4e18ca991a8dd609d9aa1c29c97a9c1439a5441484cd60e0719ac24caa312a254fe0b35946ac42ad2ab912a589464ae4e99073469322343e9d49ec741d4cb115192b1dc47c4484cd562a98dc3448d464266616228dfa8ea224ae0a67051c8e1a4ae0a9d23a82a228b13d9aa3b099382067b354741473d8e89ea0451ac66b0d098a05125c89528e3afd04ad0dfa8687d2e51d565099ec4636ef)
(br 121
(k 9 16 0x1291d68188d0b3274b2810a11c51733048d2d1a4a53b0315eb983827cb35ca3441e969e89d5f83ea8d3d13abf4f8bf59a0613351d6424eb9ec4422e56599074a893c452992884cd60212b2b41c4ec8b3ae6b0154c5422a8fcd4fa5b51a49d494848389f2ce3f355c91f48602051d6e6a9f24eb340c2e68e5b6532b92844a2c88ab242484a842b25d3dae66a9f2564d52b93acc888509733550d2792c0e7b0509540e5614f0326aa1103445124ca567a1664a95212b3d82cac9ec0d721099aa7c8488b9f92b93acc51893a86994a9355fc0e4a10975916a915259cfc45c841128b9da862fe7f0380c744fca35488d93575ae53e598236b99aa7cb31025c9293291b5fc0e4a1133b153151d625e7f1f1725494b9089f2cc952fe7e14f45ced3f81c7602fd1625f88b448a512b9c91f28e38c6c89a8c151a4ac91a56eb2a31b27e8d916a5257111519d89722e7f1d5491b1172f0eb8f9371723acf637117e9052545790951acc28cea52a2c469865992513e751664aa34f6b911b5191628d1a116224bf8da8ceaa92023e891a5eaf46c51ce4b22b2a8a8c809f446d46979c55246c8dc44829c48dbf497ce5124bc75c8c9e8714497f1b84a066b0d)
(br 117
(k 8 14 0x45d0d28693c0c13d4fcd4a984831cae0a08d39844a54b13187354a161b1b2027a8f5405038e91717f03928b12fd2586a645ca4a2fe1a7a8f54348692a435124f50d5ccd4c6112953b49ac34e211f3d2470d54c44848416628914993bd62e4d43eac42166a9ca22891324e51210940a0a9ca22899a9c444a4a1033d3d48ba26728d86849e1a894454321293a87258188ecc484c0412b3d76a3a4dc87081449c66a0cb1b4f6230d54a8c2c85fc6d724053f47c399460e651cd6631b54839893a36890658daa5473509ea72a38f88b93c461a1ea630994a90d3b90d448957a9cc9291247511103297aa8e2e1125fc052504ea8cbf93c3606fd)
(br 97
(k 8 15 0x50c88a52fd7a90754aac8b92f22efd77a0e8b1095189295277a8e972308b43e4a1fc9721e939de8b8889a95226aa89c4a987a2e0f2b1de28e4a1adfa4450552cf62242673552d464cc944f64b110814a49992a1a80bf5074584ea3c3dc445489d9ac1e570324a7e84a57f251fb2120b2b458c5c9417e51ca5fb070449733d51e6b2b818519da890ed45946a11077eae55207f4792e117ada6e8f1ec7145a244e93287132bf12e1dd3226e7f47ac40ca8147822b499aa04fa3895b2b67144a8c438e24c822e6e6551aa61b1b)
(br 89
(k 7 13 0x107212939074950d234a99d91d2033d3d52541e96a307b22caf888a93b47691a54a2c46abe0f2b09dc34ef4487b2872908b5fa8e4a49c7b4ae220849733d2125cd2e6a8d046cf66b0d8389f96c83927b5a2c41d3d5c9124f502829018ea52889ec12144a0f010b93d89d40cf66a8e855e4b0794cedfb03)
(k 9 14 0x2657e0e34f4ad4b82a3c86a7a9589ecacf711080dccf6fd105958fd988bf92844c149586882a8e81112939fa7b14244952851fa77a667b1b0a92425f9c66a14a892a4a9a8f297ec1c20f09588e23f52a116848a77ecc421c769c51707548a1254890c7432a40ed98a2d121a492a7a992a49e98d2afd908277358a9fb490898e9db310a5aa6addb60f258b91d0b19aa2244cf49e9494751144bf5de13d3e97e6917e9cab24e559829648387d9e97e76c245382ca34633e93d77ac48397e9905b0e24a9ae2e1c4a7254c61355398c7f45888d255321288a3b3d77a242993b2a337b9ab651ca3ab7230ca38cec76a6b531d8650fa53cf4bf22e475de892d86914a889949a9db152a6a745aa61a10749444bf6766b20e435127b21a4e52992840c94b6495073da741de9ac96970920a45dfa2fd3d4164a4953d8887787d0e2a19ac9494a3a8ba1efda58102594a66b250348fb29838ca44bf417e9ecd64a838894a5fa6b9da2c50cfd988a1afe4a2261a2af2943494bf60e089264a94a94f0d24f251254266b07111476aeef9ec6e06a308923a88ae6422867122441d3d39ae4448855c8acd4ce30d8290d588ef19c2925cd0e0b2b1524ad4390cf499a86428ed45a244c8a91353bdfa82d0d121357ea1b73111909df439e88bca5354c4a950e0e734a8548e30d20e8b91d7782a66b071df3d869f44a4992a60e9508ecc5528b8951168b9c49a863abaa61a4d51d77a2546ab))))))
(br 101
(k 9 16 0x1cc87a364ca6cab8fa2487a743fcae2ae3e2e4993fbb44461e43cf346a9c41e3626c738792341c87c54fe0e631a3c87a6dd6b114e76883912b13385bbf4879235ba9c5ba0eb105b932ff98bb6361fe87a571541c43d36b10feb74e90107f26e2a8909ac1d0282a74146ff44bb44554e41d3a4451d20305262ed44adc83882c1e021ff3176a6517211461fa74cd51d1fa28e3e8123a948ab23e8dba454ccea39aa351208d9ac043a96e28d1b22d1b153f88b08798d2a3cca3236e99aa354e0ab4a8fb3d404e94848d9119e9d32b20e8a88d4f62244491a0f3d90bd562a91312474934a1222691a355248ceb16e2b49ac1c9c8714ccad029d8f8e98a88d264424659ea04939d62643fc161e7703aa0a4ca3c7f9381fd330587a2e020a947a8c4251b3189aaa27751c3c1fe3684893c243fa571b54c5426aa98d91b3f854a127f51c1c2a54e47d3625488a6aa947bad62084cc5158989942646a311548cfe48d155187f47d2e45c9c56d473b845c9cb713359978978f88a8774ba3ca993b98a2a839fedf1b09ba571348c51c9d1e4ac638fbaddb0d1fe11212e992353b27053d442fa751aeb8f89911b1f0fd409321026725c1ecbe992363e9d13da192e28c8b46a9e1eb30548a33120636889098e843ca3a489716e6798d8c9ec260a11a4cacd2321e848b725d238eccd3a21c8daac84851c6d23889d43a66a4582ae6a88a26364ea3461c162a4250d2122248b1125ca751b3506b28e4e2748b25c4ea8c48d2e4592351a66671d08b2764e87c160249d0f27b0923688bd48da1e24b0f445ea28c518749f5593fc6e1b2310f91a661fe3612374a749ac24318849d4ce1ea633f90f1b51c5562ef)
(br 97
(br 118
(k 7 12 0x8dcc488c4c8d9497ea850110942a220977ecac4d9170750821e56fd28d721152523a90f07459153fcad5a2dd073f602a912e87acc83a46117274462628c519c487a6c56d131dd1258adca9146570ee1c445a24a2ac97227e87549fe370d)
(k 9 16 0x1564d8e94b91b45d46a921eb32228d8a544505268a92f88eaa4b789a2c425462dcad27a56c15161172b88884a8c82a2dd2ef0b27a886a8d7e44917568bf22ead1d24d95a9115a4ae22295d289458ad225092124450545ba5de4ac5191174a2628d133a51228d5a45d7f1b11228cf33a4fa134ef44c29681236365f56a2c3d5318b9119f91195a6e2571177a6d527f0f548d07519131fb070fd8dbd44488dcd60f17458a4bf5132930709b3d8bf5ba46256571ae0f258187ec14819ac45afd662b443946224ad3fc5c524fa5690d2b52220a1a652fd5085bab5128b1e62532b7eacc4155a929faef8a92515a25e83a86a3292fd7a92581a040b756c4e3a2b428653077e91d14a83cd64a4bd0713220e81292a58bbf5ea8b0b62e4f5494fd358890ad84932265131d29516ef99a741233b8ff1fd5223cbf0fd49515409fe2e275df4b51823cbf3bd466b15b8b9de7f9387f8787f0fe0fe9d5fa8c87aac55aa42744c88ea2612a335bbe6626c1368d9a8468eb3586a3b0923a48cb3a58594da76060ff271173f87f54a1e0e982c364f130fe26327b5852da4749fb31a5c0c20e52bf68220efd9487e9d3150fd4094a46c1e6a4f4f5146bf2847eaa477a629913279a263b3345c042ac8f20ea39288d7a89ba26e90e92de7f3d2468394a236848b79f8fe6d4dc96064443ce2f011124d93f3eba410e55c45124451a3a4a33ebd552051c9d133d09d918872ac9b9fc949991191bd43a4fe24a9d25e226670951c55de4ad2343c0d6b73f92e3cd561fd373f08f928b723e724ca7411548e96a33595648d370908f8a9152b89712e8fad85f2fc31a3e8e26f232263cc992fd1c17d12479375b11217e2fa1553153fc6e1ab1))
(br 95
(k 9 14 0x23a41d254e9da29452bb62e4561a14a294b727e0e9d0a98b93f158da8c26d6e13b45ade0e22e6620f2516e2544ac960f3d588173354ea94749fa5b899132fd83a2c266624d60e435254754a9b80c0c2c409544cfca58f89ec35622c443562a927e2b1b07f22507948a580c0d3621a4f90d5bc1c1029d4fc5440e4a8f8a98a85ba04a90d69f80a9546f3132408998191d3f51f23e3cd1d3f602a544891146810f33f512225d2a50d645a653a44ddab314a2ccfd2830d0f328e1aa58f92520a4156f3d1e69a8752649fbce071d11f49d324942667f1f79c34819524f8b92a54a13f8ec0d0d4cbf60212520b072025cbcce3353f492a1a40c7ec35125ca94496529990586adc13345c960624f253f56647e1a994e85cc1c41e7ea9111132fd8f8152879fc7e0eb309b11639aa60e132286925ca7c4cacdfb2b12b13b54c7e0f0d7689f10a47aa4b711195a064ae1a8fa6d62eb)
(k 9 13 0x1ec54a94f314a2961a82c6c2961aeb26a4fceb888a54d48d91375c461a8e91b254ef82aac234994b8671fa7b8790d3f47b0fd33a954614a46c444ca22fd75acc0e33514afd4f83ce6a4d5fa82a7dd641490a06869de992367593e7789f4744fbf4ef99a954620e79c1475946a51e63da3428cd643ca33d9d69959a7427dd61d60de438af79a147b9ea34a55981fb2b879d6b30222733acf636ef55a9c49cfd4f8f34143be4640cf6990ee0fe9d4f9de3f479c7552a5518f31fa4151d3bcfd35a643ccb640caf3d8971e63ce3b0335a340ce8927546a55990d08fa5caf9a88ba3f35475fa54bcd562830d0fd13ef3358a352cd49a92786c15d70104c5073aa7c83c5c3187126a754f88727d530d8d9314ad0728c8b88f98e56951fa4d53d838a38faa44c905318712a5470d0af8b893c6e1a46d0754c4d560e2a305726b1f55a54518a323d56a90889fa6b4a873828711dc7b8984363683a3f3551a7dd648c919d63ac8f8f70f95c44958ae0f70f28ceb8fc1c4f63e4148fbac14e7319d564d4f70f95bf566ed))))))
(br 92
(br 118
(br 89
(k 8 12 0x10744419e56fd0f616e7603dd260afd95a744ec87cae0e10f82cadfa65a5c11a7b89abc3fd0520b0f9590f21e58c8e222bccf10f0f0da489fe2969155d9e13a2a9ee1f2b838ff056cf7054ec3dfa11a8cc1c7fcaca58cfabc8d96bb0fd8f85496f4b27692c3e2618c9f13b252548c952a591a8c8c89fc165612b3f2be4a24a95a5a9f2be26495070ce24a9d2be0afd1394d53ea38b84ccac4a946234b782c961e0a54abf49292e4ea644692a2c495489254d53acb125255323f5354f92d52a8e3eeb)
(br 84
(k 8 11 0x4352d52cec4a92341cea4354b1b2262b452bf65610e43546751357eb3e36c30a57e90751893a671141e2628c47d46952948389ac1d467508f4ab3e36ab2464354a33c52656a57e9330934acad2356895cf451cb4868439c4a396a948d83ea1d46106ab24c46cc33aa1ce33583aec44d6e21b1b5185b9262da571108dc3433cab8fc449e95cf52a11e5b88fced471908fb18b611f97a575538c454a2ac24d3a13ebf38c1c2ae36fd2128da8e6aeb)
(br 124
(k 9 13 0x21e2664e7b21f3b2862656e16e9d2be4b4b22212b6512b095192557aac839fa44d07928fd4b907444fd13b252663fe96772266351b0c21e6a4a92514b3b8c610f334f9944f90931844d2347e9627c6d99c24fe7511f7ea5546cb1265b93558925898659fa9f2ac2ae26b74a889b2c2ad4a545274ac448fbf52e2232325f1311991a27255787b1d445dfa2556e49d0931914928bf13584a5aa89dc84a7cea5448fcb54a715189acbc8cbf45f9461472786849cbd4b296a38b92789c953aeb099aa88ca57113f54a3f66a24695a2e871333f1fe8b89fa0e0e9d928519d4871434987f51c5c50d5a296230f0b152899c664a28c43a344399e9d9ac1c4cd4b92827697258ba1efd3b89fc948389695f2f2c64a8d25e2657e26b2d42546753190715a658a8c8d43439fc4c92524a555699625691dd495a46b19546d83a344ce0e13b2b87896cad258bbf52abb)
(k 9 13 0x20ab71623ad3f22661c6e0a30c61c6c9ca36eb52a5c46962234715283ad0f469275156aec8294a1d48996221f39a5a96a21d6124d41ed353ec141d755544e23f96e7510f388fe5ba9636a312526b0f468e256891c9c4b99f1b659071054997e21f135bc95d644c43e4b2316e52c6c2de829abad469d089a346798caf8d898add230fe4c5075bc6d46147350c6518a39ac6d7624e25ccf8d9dc4bab413a7f8dc1d9626292a34838af2aca38da4b35222569225193b27091276262752651addd646c23d5624a8d4d449bf55eeb0631fe36161b1cd47f24a8fbf5d6a30fe21d3224c7f5692526b077eaee2e24c97039a349a867c36a2638d9faab0cf07f75a4d3a33d2ecb1964bccf3fc7308399d9e934693f20e88cb51b15a6596cfe1fc992ac41d567307f8b9fe87a4dfabb95a542b435bf52a4d4fd8291b89913578cf26b230fd4352a4ad1b8284050799a1d059aa5d9624e21cb89d66b23266a594b2129ec9e1b13262928ad0759ec9d19082d6cf2b78686b27483c94389d447c713ad8e6b1b5184abf424e4e24dfb05056997274a92782c3465cd424b273f60a23c829c62e226b724a9cc9d1986905494fd0e307162cb9aa4441e2e8987b91abc55c5bd1e3691a3e23f1b9391f424e224b3106d32ce62e47d233f4918758da3f6311b3a9c66aa31070a396bf62e5061a49c939fb2b828918a3226b7a0c349fc5c1272b7e94193c164a414a319e46e0acb20282c948ba0b0720afd9aa75d69f))))
(br 130
(br 93
(k 8 13 0x15467c6c1750d30c95172370912530e427489f91f84a5af9568659f43a452974ad308a332cfa4f55d11147e5681cb4ae90147e5b214cd0d2a7f14356996838f940c8b98681ab44eb2cee45c40d5b091d65791b43d0e3fa652a4448fa4a838eb43e869921ecb59a34618891129ea34a5275f22744385d4994a610c244a7a126224e72b8fa641272d2763f174a82761e2664b3d099b1a5a1332b4ec7d66fd04ec247ccf4969f2ad8f83fa6676243474f6061fb1f23a27e9cab5224f61e2c6f97e9146589356881ab54e5b132659fb2115a24cc37e9d265a7656ef)
(k 9 16 0x8d2b41d64a3cd1a29dfacf10d46c0440dde27e855983fab421b2759a341fcef5688da1eab3acc321eb346cf5621325894f1b2562660e2649fa9dfab32369088929dfaf3046ace1e27c2361eb344b2e3e29c79c247cb0d9e3cccb242eb80a5c8d8779f44961a4b5f249ddead1d686849c9df277cf5623bc3e56e4f4e977d2c425f3271f2f31070ef84a252a3bd5acb14a4a84966b5b41d3f1b8f8b725a9f2ccef0ebb18eb96a5602a31f275890bcceb4a8933ac559e675a540f31ee568d59a9e7a12a59bcc287254abae022cc4ade6126f34f8f34ad668d1178da063f5d609375c95e69567abc2dde6494929dc89be427e3707518992dc93a8d66658968b790a65d630c434cb3fc1c799274954661be4518b71969387acc5995aeb02de4aeb4f90f206879d7251fb2b59a9e7a0ee8b92759c4c86a4227c90ace4ef31274f9de1df2716e49c3d66cb21a908869dc28cf354e4e9f20eb392bae02294496964964ef9044c36b627e0f1b0f993a362549f3e546f324a1322652e87bf65649de6b31de28d3e3f4b727e0e28c8485f4cc3d66cb8f83d8e995acc1ed0759b0c30d259092547d1b9a84266a5b468909ec5996e4e20627e37257ebcc7e895a4c3ccfd499dc799fa23cf31ee4e9f92bac126950a9c9dd69f21eb3929353be1221eb361b2d9e9d))
(br 126
(br 82
(k 9 15 0xb32ac75a4c40d6655986cf11781893619d7010f3539032768dbcc86bac43636c3678f33acc380a5c27dd62a3333ac4ca6b1b449193bd0d26661c85171217993b13ea797f4b81c7492a668b86d2a5873580a8c2ee9f998cf26a99a8e0613e86a5c1ee0267c0c819337c93b47d334fa8de628c9a917ac99f03598ef41d2b256a92b62fca92ce9701236cf618a709f90ccd172328f86b28e2ef90bf9985193e5fbcc5fb3e4a24cb31aca38bcd5d69d26a40ca5c7d012668ca2214f90a72991657c9df338f9214e480cd62f63338990fe4b90e30d3324a4ae2e93266873b887598869fd2a611328b935484f925433aa6668908fa433330e6b0196899a1c3f90e3a483a56879ac0c61a1a2fc9aa1cc381838afca321e2e77087999321467720c7f21e2e9527621ce99588728e2eb3a89250959a877256a30d077819de54d944d62e4a85326b1754a263643486a9e3be673b2729693b86c5c5f94750d3b7796624c8354c744c8770ee9320e2e43be4494a39d892c84bf678958bf4869f0324a999dca9438832fc494ca9599ca38bcd53abb)
(k 9 14 0x4048fb3c8fa1ebb1965597625cbb2a4fa878ab2ee3733081a36cf5789540cb35d89f2cd3b250eb8fa1e10ebb2ac75bce36a71764ae1a21e1e29c41d0ebb152cf8db0c2aceb67a020cf619d72f4e85d18659a1c955dc5c126cf1662eca32ccda17cb790a653a1e69f09d6197646c97166af74a366a2ec8199e28ce959a764a13365986ef13a2343da66030310380acc46dde2bd6652cbf81b3d0a16e9d07b2acb779c043ccf644a4c49aec45d767989381b3c2bd038088db2cab25caf678a899c7d5da342ce0257859c7d76994ac7424dd61565190f598854d5d6893e8a32cc4abad323ac9ea3440e7e4f5d64aceb20675a573d59a154e3ad0d10f3d27a2262e1d71f4ca557640c6193d55c6c2661aeb1339e8458b9329567c4410e55ccd962669728de627cab45c9975812a8799b2c4cd2e51bcc568b3429464abad261468520675cfc819e6af53843ccca749412661974875492e3cceb57a1440c4cd96675492e22eeb3cd5e9567853899c1ca7c0e4a8d266439561266122249d462e061242898fd54a5a3f3d23a475fe2671f88d4532955d899232f3232eb266c311d998938ba54585e63cd4e3ac43aecf39992b20ecf3cd87350af296a3799336181ad4621d8733186cf8184fccd1f45c4a8835fb3dd645c3d986cf27a990c39a9fe875dc953af9))
(br 134
(k 9 16 0x3e47595e444f9519d42352e24dd612692be4424a77ca221e6f93ad267551c7c4b8f91d525165318eb191fc8d9f291bbd46b10ef4c90e1532b3ad2647d1b0993fc8c81a3719186a9236efb2a4abb0772a5d624cc33cc49b3e3a1e63cd9e1fd19186b783941758bb28cc33ae46b10c332c8fa8c3baee4646cf332d9f1d1e6f9b28b71965188d186b750479a7675d9566b115228cee45c65a644696ef359854bcd1b0eecb67c7428ceb79be50a1d665adc41d23b2877123a8c1d1a15a3bc8c61997070eeb35bac433cfe27c5d9dd1a1dcb35bc743ad6e3ae4ef9928931965192661879afd9e75067aecc3838a319eeb79be4798cb30c4b95ef3978a725cbb32c5d92b46d0f67b0d0e8d0eb4793b11b839fc8dbbd464949192367c24c365ac66a9d1e6444997587cc243f9de5ba654620e7c9d6a349893146b70ef2dd46759e6f94e8e92062a4a325c44abde71d2123ad5e998089ac24246cb3f85b1fceb1bd6e9d0ab26aeb84a5c46cf341d5641cf32ddd6af5887f0b38baa49715681a3679abc92bad9e33c81a4c26b3d1de753ec4484be46583fb2e6a32ddeb11961155a8d15e2be2224c9fc44fe2231b2b5de995da5424dd63cc3fba6020fec3678c32367f0b7186f31fe0220e16de72b46d9f0308324cb3839214d5e64ad072fe4aeb4e853bcc5399eeb20267aac8083bc6c5493f46c74d44ef2b67b0d2e2dc75a367f3bc7489930d6e494e93f891ba5df011f279892d2e4645d250fe54d05d63bc4f8b13bc94998dc7d4641cad0c21c4ee146264a781a1cda7f01b50e7183830ea30f2367f5183f9549fa366d74cd4519321c461ab445e3ea33b91122e4cc1d671918625a888878d9f4c35192346c276829a9f4c374aa48dbbd76a5)
(k 9 14 0x222bb15e9f1771709320e52a8d622942367b110871fcda52ac5770312729c96a4e3fac54657881a4c44d173fb0c8ca4ea31194996eeb4e90307718d2384a2e81d0c9f8879e86f99c6576f9126234992ac42a4d2e1233abbc32cf349be5462bc1fd86a91de7ca8d4e1872b45cef13230c9399c0c26693798f327d464cca33cc3fc9586f94e87ca6477874a4d522ac99234a1a5e54a4c9d7c9d43683aa4c8d275f3250451849d4984546932955d8b32ac799570111b558ab24d86cf236237332ce1e22630d7f2546c30cb69086196e021acc399bce069d049ccde62a4a733c79c05563ccf90e967aa58697206495f246dde0a1a64ab87a66ef25a26499c5ea249499bcd3af98f854bcc2ae664c98679c841fd3b1724a79c0c3d956ef80a8c8ba42468a32224fe4aab087d0cfe8ca64368a397a4b177c911132a33a56630d1727e24e568793f80ba5522232b0ff4065e4049d74ccc43e671b778ef2fc30d17495473581aed4b1d)))))
(br 88
(br 118
(k 9 14 0x2bc9789f4348cace0e41d5e2dc8ca1a1199da166a5250d8ac1c428853e92747d2b4ac4552eb10711f1b4b9230c656cef1b51883a5c538ff928ab89a8df224c97598448a5454faa3236558ab11253c6e322ad1b86a1552c31667c8879fe7d21e7fa0e3220c23677878fe7d869232a448e1eb3139878ff178083cc343f9fef92ce4a2570508d12143e567d59c9443636436460da7d23687a1c7f9591b257074065a4bd1b50e42257233e5212ce4a954c88ca4af92370d2668da0e3b92141a556e10752d25192324151546656b324695a2a0439e54b498cbe4919192fc348b9f222f3348e9248e1a1dc4c9157c9fe56950a32562e8685514b4cd43439e422f4343cfc9d7c8911538cc3c2761e9fc8d672556aec4d4b38084a9394d53f1b2829ca6b098692b27c4fc8c43637072cc0ff2b4a9272dd354653e47d66eb4e83e913350da4f9358a87f07f8da7e0e10f3541448e3293a6a9f75c3447cff8c92d3fd1ab320e89a124553550884c7d155692f247358692d92856a4632f951848dff2b10748e5f0d1197f821cab254555a1fc95bfd2af912325621e77197facd76cb)
(k 9 15 0x51976878b3236c3468c32bc61a8c10f35549debb3e877a8c77aed5a0fabb3cc48e12b303eb2e1f2b1769193332e52ef07f798ab146b367c5d3b151234554617c8dbbd761571b25caf0cf8d8b384b2c4c8af33ca9282ef197353e89ac6c4fcff2384aed2a25ca324687aec7996625d860b6369f4c35dcfc4b84d9353291a2dc5d4619e970fe0db354dd9ea36192530d771b0cf5dabd4a196872acf333c33cb39d8bb97a4642a6448e2b091e60a591a8d9f1725e9189b2fe4a1e72f054aeccb26d9f2384d942eccb4d8659fc65c3d5248cb32956f414ec3479a0659895937032cd8612a79b3d5e4341f61a2362f1b0a581867a2b0977b0ccb518f32cd030a38d893c950979b3c24e779f50967966cb4e89907f0a59a895b6a6e370d256b32524fc958d8c3256562744eacca592c0c9d93f496060ce7d0cead27656ef5dc1422aa9558468814ea8d2b5984fe370d2668d91b86a8c2ad2b9988b89721e7e5396c5592e53ccca30be2347d539fe36a961843e470d09987acc26686c8c95c56364550d87aa4678cf8689d23566a365861c6c26cfa488b74ec8c3f88dcd4fa43c7f4c91b16e4266b2386a5425aff13237c3e561bc990de67c2646b30994a8994e91510e4ca772327b1123628e3e4ee464cc8da8e0f353eaa576f5))
(k 8 12 0x4094a86a8c8aacc5783aa2a52c5d46f310594c0c46d338e8449fc8b0ff117a88b09b22d02469fc4cd162568d9e681234ff118a848c897aa0a86a0648ddea729ea594f48e92296546367f9ba1a424a3c4d2377c5546c31fa4590511d49bf5322564adeb112464c8ff3d58648cc324c9595c75524147ea2aa521e43d2a9913323598265527e8a8a652b2b0fd4c9461fd871b16e46444d454a29c3fa553323868a514a4ac4452a52fd28696a5214ac32565698c16060ea59ca446e230d11b4cd3f3a9434cd2a59c744ce3aa520611252d048eb0e57050c39584ec752999c55debb)))))
(br 116
(br 90
(br 129
(br 93
(k 9 15 0x57c9acfcff04392d94cd4ef34c443fe5627aff0a19eae67f0509186a4a224da1c4a74589b25626e4a9ebfd0d8884f67eff05f3da2a9d82adc26b3f4389fcf60a7e92524afd24a16e8b90882cfe233d7f8754145489ad5d3f5f9df15157908a93be2a1426d82cf49095352559988ef1dea9a0bf63624541282fd455054e87ea434127ab4c448890142e8246d3f9aa1c4544fcd677c06b24f501a0cec48c161aa513d16f5d9f836c04712862de0e959692512551cb5fe4b49f8875fd247fa5452855cfe9b27e8736c9452a2aef8d8b72951516e430439f489518911229b5bcb4494719f97e455df1b0ea48d3f43c261a0a59287586a0a7721d3ab1080a7477ae6821deff02f9ec9f8ea63a187f77ae62241c83d7d270b988d0e5242c59a172925214a9b7f8ca5c8ff2e5673d13d505fe2cd732d093a167b59a764a4f53127a56ae4778b392a760a4952113182ae449682ff14a8390b98c6c45a0e1bcff59ca5fa49c4854b23242ef222b916e7e8829fe4e49d2177d1c4f6222576948e830b27e42647010b3488fd5cca61a9910f98a7e43e0e25483a7e98c05253292124e95c142027b598b7838b791cb44590e3dc953a4c5074fcef8d8779593896e411661e4715295c4f6428493d4a501aca649487fa3c1e1a4a45bcac1f4a595891a7f294dc949289baba3622c9b5bcc4496ae26c31952a73be361169b5bcf5febd)
(br 97
(k 8 10 0x4596ebf1525b97c222b745a3c459372228b47a1aef11b5285bcc4919488f8291b153373be227f0529325e9fe4e25ca30fe7b1232951e26475295466ba584a68e4a50d3fc8d3623c3accc47935445de5711a2257a889114c90d23d4a6b09ba951e7f45c043bc456128f3585bcfc49d1e1127f5bcb6564252d25a1fe7f291234fe4aff21228c2dadc495467f9fc35361462a76f4fd36571fe48d074551f4722a9e87144cea16d9faae9b929fe36b1)
(k 9 13 0x83a2c3688d26e4616e8b8381ad228d59ca4868e210e3f9b64a4b47149652b11114156e13645a4494a6b314451a2748da8c8d93a9b5286b1fc2dcdb251252db498d93a7158c542344ea96762347ea648693aa53593b09d529321cd1a6b598246528d2128687ecc6529921b11458263299f93f4b436a74af9d95c435299fa4616252c36766b21a528a54e9fd37010fe579521c44e88758c95012bc529fcda414892225b91b154588b0d63b9169d59c2c5383587b4ea641e47ea7602a5519273f428e7b1ad228d07b9ea9c4694a9d85729cf62648d1dcd70110e4683ac153e0ff4ccf6122648d578af25c4c9cc7707f9dc9e2b32b579ed3b0b59ae44d52543602202a585838adc5bccc44a524844fe6aa116e2dd13319ea9c505215288f29cbf226630b12d435123ccb79f88f1944cafc5ba26622752983c051620e91c348da4648e4a48c8dcc44c52344c854f3d24248d4248c868a1c86db073890d25491a6325588b148c7ecc54f2914121a24b1b7f93b215290d13a28613259192914349612ff07ed2d537fc6e630b1319292d9192d14b254e89fa5a92c8d071077ecc65229494cfc1ad0b209332386c05363bc3094222c37a6ce220ab6d1d593d88953ca420e57948398d62bcf689136718687122437a2c9fa1e2255e7b4ec044d612578af948af25c919cc8b15e7b4e857a8e93d5490d3ca093a77d5e1a4244c509a19cc8b7fc2d66bd)))
(br 126
(br 97
(k 7 10 0x415291224a9531b24e47c22d4b171354a5170799c0447c55a531549e5647d0715694c566626225c57141989fe56951719a884c1ca5a0a42a912e4854a1c6622547183af636ed0a58fa2a17a3fd17218384acc44c94b0d4545ca3e254b97fc1e5609b7fa2c1431f3fe0a1ff2b76a5476855cd54152aa4928a5389074a89750af636bb)
(k 9 15 0x414a51354c53e1852a54bb43b92e225334e84bd0c50d1333538a54c4a9143778af908ef98a24528671ce627176af44c93e2a54a264a51de54bb572a304fc6d7a3fc38a035358ca4a1e54e37313988392e4a952ed03ba252e21f31399012247721e7fcc47f95f0799af5570b09143cff286ef8283fe569522aa922a8dbbdda4143bc9595bb56e41c25ea70d129839078694141c176528291b76cc6569510d4aced83aa45c886a37414c51222c9098d2eef4c8494a77fa2c85a564592b1dd330ce524eea38daa4113418d8338ef415190f484ff2744c6831b99bbd4a2532b46c4b94a4350f42cad9de4cc6d135320e47c9d4a61614b1f28298c3cef8dd0c3fc7f9639ac6d125291b0ff2fa548da527fa26621567783ccd7abb20a454a325c8d92eef769053b43bddb335b824e54a25158d98c858ed20246ddaef2a662112952a4828ab9abbe2a730ed3be622a4ef1de8b8accc77a6a7692e262ef44a8d1a2831b0c333216a192999a5c22e365d90f2aca72ee8647d0f12b87c2c2a65744c6ce611e21f414a4e643d568999cc57a0973a97646c8dc3d7a25cbb77887c6d17330ff43c87ccd1647d1b0ae99a3e8dc5c80a3e75236bb5484e99c5d9dc98a831b2824562f3377a8d4acb22e2edfe414ff14a4a54e3fc9d295773b878ff14b1512e0cf530f6b987bb45f85cbb44e972a58789921d210a5a895296c3dfebb958495294c9295f86f4adfebb1321328b2757e0eb092753f270ed4a51a2832b4c54a495294c57a495294c53225693a7476ae44e8b937ca6930f0ed0e68d1da995c8a53b480a42891e41ed4a715eabe16b3))
(br 135
(br 93
(k 9 14 0x58a232d45412eaccb5622a2ff2ae22f50e7050a1aae222de528a8992ac7f98d2396bb44b496d0d562a6a192991cb53248d494ad4376917210ff91a0e2ae222ac54e56ff58a2a4f49ea5ab11fe2bb118da95ea13d91c852b2e4ab212958a590c6ddaa9132588977696e5281dd4a1dca0aa5db1b518a8a0254a648d92726d2eb1107a8952a5077938b6a02774d89b2c441d1ba8a1c90aa29954bb6470d21a50c5bcac46e5a8ac4495a2aed5588698c86a0a76a233f25a82cc5320ed8d98c3f9113b4eea35893328d4aef20a96877cf477cb5720f52fc8c90a026f4e8a924b0b7f8ff25323868436a290a5a42d732b2522461a909498489b2a65b23769053b42a67a2569ec85daff07782915496020f6ed90a7493959282a995883d46470d52acc3d4ef404da0a8bfd124bc6cc61ea76a0a85aac7a89fd64a58292d485db1ba19013fc52c9441e1241e52ed24a3fe62f599943151869ff2b2527fc2d660e24d8fcb71db290a1c25da4c5217ac6c809ea9295196890a6d0b0feb75467aff09b265521556e21297938b74944bd5d1ba8c3646bd)
(k 8 12 0xef2a5db1b11b76a94538953bc83aa5daab2021ec9590dda0f6ed4f54e0ea4ec1495bb616b30e64ac773bc54e12f521227b1b90bb6462669d28677a9c2e9feb10839c55242521a190977bb4112b79885352c2c2c4ed9588fc3496a5290bb505449053b60f1355891c044d886ed0f691a9c4e890a754a4ad2176839d0dff0b59af42c5ea4560a115888ff46d62f55489914645a9642454468a3528399471b58bd5058b844c0446a74274ff4a51aa70a52667a06f3c9cd1a294971cd3b0b598b127480a232d1571516e28c8f8b1cc61673558a52cd73057789896691c045288d9df0b1de9d918a742d6725058aacff988a720285a7567052469987fcc6160ff39cc52358bd57a2943bd6294c5453acc4a5414e94e11f4b8fe99294bd808ef1513b9dea358c8e1acb))
(br 132
(br 94
(k 9 16 0x7f03fe6a4d61b010ff4dbb64608f9ac04ed3be2632e3e48455c7cff858599014dc8e7e9725e26b018b88926a76c1cb3899251672185abc8388f25c9a9da8b61842e62919fc54e4648d0b3bd3a9765844d5e890ff8f8a9909219aa5d57330a12250b3d8ed25c509127688958a3d860fe8b054ce70b2c44cbb66291a3c9aa16769212853a48e1a976589187b44c347999691a742266a4ec2d672709aa25238589b2244bcf54e2543bcea26d0b45a2455936a97689e9eaa72a67a86595645a266b0b15653877aac45867a9a2e0cf5377a6d1211e4bb2d32ed9890b091a6dda992ca9a935116ed42876a7b0b13d539969b39a2410b45a6c6344a5c246cb448f54f54e1568976aa64227465a9c1df354ba470b1231de976589726c4b916a961bb5421439aa5c1ff5339cc492c8c86a7a92bcc57a0e4f53f4343b8eb493bc44ea23bceb354baac0cf530731fd5398cd51223c7f91b2c2250e495362251e13f4d52a65a24e626c9509532ea2893f88993683cd4a4ab70d2933d27ea4bd52ec358c6c41c92a6aff9991f24aff8593d43535063978a9cf5fe9725e7fcc507092a6a9b2a47e4f5257f9330266a2512c52ac33fcfc50912ef8d893bd52d25a92d4c3d5259fc6c5053583a023c83f8de9b548cb588a92dc9fd443fc9d330d21a9f8652249ba9bfe46bb)
(k 9 14 0x4c4619fca71665fc2c859e64cc51a4e99a24478e6559ac434ff449fd862ac4b95eb35cc044853a1662de429d127599df01123598ff48e4212f3377aee5a48c9746c8994b2a49791c042023aaa646bb86a644f4f5858c332cef2173726685aac4f84f9533d8b9df1b8a92d0ff96aa4b3236ef5dc4422aab12f48eda235ea30cab9ec6c3fd13af8c32ed0e3fcea44d1b55cd55208dc45533d13d8da23151972d4d62e146619135593a06d9aa8cbb8dc55de20f411462a6adb0e0f3512746d121de65cd62b1323644c4dcbc54c6e8e5bbcc1474b26d1b61823d52a365887254438ea775dc8e1ab121642c1fd87158b91f2ec49e2af30ab8ac4c47d155dc2dde227152ec93c2d67050f64c8549d498a663611b4b2972342d66096a6b4b4cd2f1310d2a6a23ac6d560d68d1529942d7e25c9b2cc4daa4870aba58ef08bafc364f1308b23e7faad5228c519ac7fa2ddf332e25588b071b89d43fa1cab9f87f27ea913f2b8fe9590893a831f1166f0ee45a3c9f9167f86c6d863fcab0a34cc8c9707f8d9fe8b0893994649d171726a979351331b4b82c499478ff2791c3446d462a71b4d9331571b11649d1b51d6d1228c43947338a93d42d33236ab4bbbc51acd962462873f8d9fe7b10b55a5c4c6368b07fa1c99919231414d67f1b83aa49fa5e17eb121c54a66470d2364cd2eef1214341cd533f91acd76ed))
(k 6 11 0x414ef02de571113388aa63e859deab04dbb6564cd0b45967290ab88927828f50a3528a376c1d5277c6c40480d654a48ca914a7118691768a326c8da1c43d64ed24618e4e953bd630d)))))
(br 93
(br 94
(br 126
(br 80
(k 8 11 0x2168f99c4be1e8b12e42d6709045a13338786119e3eab0839a483c7483bd4ce20e69474f5458f920695a6ab313958d86a7a67072aca4618ed30cce4ad0324a95c2d3345a1212e495334199c4cd2f092428c86792a2ea61fc4b91267125349077a9338ea2d0930bfc828aa8e883c2d0623af921307999271ff0b1da37cad661fe8b29c6f496069d2829a9213d48932d2e1876532c53a254a25c8b1fc4a9de0f1b)
(br 64
(k 8 13 0x61a5461a6ca720aa0a328690594a64448ab2cc83bb52a2cc894b833e164163f533fd321da9525299b199cb1966878ff2a72995853e4e87c06060e30f242ff33d07998a9c3caa9254aed2ff06559906cf85a2c54e1e839334a6562668b4ac41d4c33929a1a5693ace162324d4a9d06428924f0120f2981abc90a4a8e8a990b59a570f40c41c1e8228695a0633e67651da99d545999f258c91f23aa9c2c25c6f59cad0382a748f907466661fea9cc41cc5320ea6cf28693ace17090ad6783292b070cacf0c34a94e972e8cf40c8f890a965e4d59ec3868cf3989b33ca525d9632c99206a71314d6a64d68709131aa8a58cccca98ef819534acef998af43cefa18a51166554d05131b)
(k 9 16 0x14b1b2ac29ce64cc84d4dfe55cc44d94a4e8aaa3232bfc9d28299944a089d99cb5162750b0ab28a544eb2e1246d0321681a374353c84779664a9414253625b330de1bd6f414e8951334aadcef559432062751ba1c154e610af32903868778a5819953a52d4354c4d63f3355c0439912226421948980894cc45a53b211313289d44c064e20e858958dc85016784a9ea8320a7346c4b8f541a744ed0124b41ac9eb0d1eaaa828a5505496a22cc970e644a0c4494662ff16e3bcf92cc98adce6202a0d661a6530a64435f21860e1131b5286794a65a6ca708247df283a0c4cd0633cff08b67c6d9653a2642030bfd364cd0b459d4998a23288b11753185fe55a26621568526a8ea6265135504caa580aa4a094e2cc654a8f51bc654c86f2149529c2aa647aaa4505012a88357a961a0de8929c4c59e76832d0512a91123b489a087f289511534132a9636236a88cea51da4c516a913210667528833e444cc5535312a4c94e54985fe2a411f9597ce67ca0e950af3fd1646d4e891da53986a555859bb459a06a71da4c85f33d1665266ab095a3292be60649c8ecad666f13b50d475061624af941e06232f9232cf0af079988cbe4cf1f30337a0d3a71)))
(br 132
(k 9 16 0x42c7fc0c7a92f1e44a93a2032f4d96e818689d27e9b7fc8c52d3f91859d07a5a7f237f853a042892a1952eb12064fe46a12a42655a4d94e27f431452ac38d9fc4bccf0cf4d89290b194d4c633d53532324d8a754b0c51dda41d3f9ad0e364d47fcc4cf19e7face164948d9ff35818cf12da7bfc8d93a13695195da13ab79684e92f4fd0a9b0a720e7e3aaa44aade1b651078d94f41dff351da6793f33d3af591c845989ea2482b3c82905ac9db438d8b311b989674316624a8167d4e161eb494fc96a4aff25a9285ba75eb5304a9325124e549e692968811dcb72a682a8c36470f11d4b4f54c91d237353d5423fc4abb454bd48d8ab4a88b20c7f9fd43358393f1fe4ebbc12ab7558ef4ecb4236632a6a6f51522a4549dea18d850c1dfe41d5735448ef2168c9df6527e3fddf1d1df2d1de8c92f0933f3be362b507285fe1547f98d573513f9a9355593af54b9350ef4c9521522acd5431b0ef44942154ef41a759f33)
(br 129
(k 8 12 0x12524b1b162828a5065a8a6e4aff1073e8a72369bac8566a2714054b0d02c6b27f059a4751acc3e1a1514aac5fe20cef0ef82a4a9907f9196e2ddfe953ccb44a8a5868b33e49ea964a2628d8991f2a126dff250af4d8895392946cff5091b1362867aff52cd4da26c41d5f1b0fa0e34f27b4152c3442d5192851e3244a966a13341a4aa529e7aff42c848d8a77fa022bc53c6c53d4a98bfe423bc449f29abfe5a4d5411414187f4cc8ca3c1c26ca0a0ea290a961aa92722945054b51878a0a9642162a0a030f0d32110a4a91941d073396829e735725693a5b0f8283d86f4a4ff599217c9574b55126e466921e919f359040c654e4186f29c833886f4da964a9d)
(k 9 15 0x77a170540424b7da1925a9aac77a4a76853d0e0b1b10b98962a890580bfc2a32ba992b59c34264b11c44aeb2b31364cc8e1a1631910659d45fe3bca19c556246ad2ac7facc568e23fd669910d2ad6e768b73b4ffa88ff98a54f32d14e41d430fb0d4b495bb52a3fd0d11ba1bb54a0a5a9bfe4a2375348c55d0dea236a1c747f93d46c48e7aff76a9491aa276a36f510b7f82054b0b13f46d36ffa9c94da46c48e030d0cba7852d4e4aff052c2d568684bea3237f9438dbb50b211da9292b1db43829074145b8f5a1984083a1a95da7a9c68224e8eab3051de7fc942e91b378f65bbd54256562071aa8caed24652c9485a4f058087cdb45bbd4869337aa0b5924a7c9ea46c37ab32549e0b430506af2386927828a5216b348d0592c06a21f2529ea41d4c85acc91c041bc997a925246f576d0e420de76d0c56656b3083389de5bccc4bc8e5a9d0f92aa6248d338e8f93fe5a266ff1ff1d15191c34257597c99eed428f9237232371d09929e470d25aedaa9232751b3fc506470d1362993943519246a1c8506ed52855a374309fd46323e67290d4c7ca3a14b1b3fe6333266768ed8d93a236ed90c8deaa9))))
(br 86
(br 126
(k 9 14 0x7696c6502fa4ceaa11de95aac9a9490bf355092ba0bfc4d522b910722aef22a8cbe6662ce1645606141475de57d8433bfe56812821334e92b4cdfef92668dbbd421f3194b476cd52226b0b40c8a8f98cccc416c2a09152951da48a5455de5ccac67a0626acf77c6d0365077a863a4adda7c83092295122ef9484c9843087554cc447d197c9da94a449a875296922671d77a85fe13576887cb5f2911da5490743df281cc5721df1d2825b0a232ae485a3e878f98cd4c5088ea3267424caff40d3c1155091548bbe0a1444651548bbc378a2a9768429444e9fe1ec8b55a444591f61a85f213d24516ff2e54a41d15127a4acc22c9d22b4929e66f922a2cc9d252af878a5416925ccac4750a9aa0a4ae2aef14a82a2a456530340ce47fa362ce560c6ab3fdf22a62ac4ebfe66f91fe41482ca503032f85146c9d2042648b0be9395aad2a232f92528dc0d4e29453d33425036120a9a89d2ce52a125622caf949fe43d562aca58dd05de890f929409595bd4c299a08c3264a54891b256f9067c6d8684cd43e90724f154893a1955f2909595907092a58dd05030d)
(k 9 13 0x3e632ed414599263e4ed91c347aa0a2168176895c15de2847fbd5053b5f24643b562ef1732b86ce4599237c8678cf2cd335d8e833d0b650b9434eb55768f910d49bb498a65eaa9172869fe3d5050b7458f54cbe6a61629d3fd664150d3be3610d58d045061a7c9ea99918548ff7cbd6672d094cd5021732d888852741fd732d5885ccb5325287791b5392746d873916e2e45c9e49da087cae5872d82c0c1d512678ff598cf42c4092e67ccdde1de206471d1033504ba0e67cd6365553525a9591ac61a33c5249591acc4a8a0d549591c340eb334b9662851b67bbc8399e858cf918872ac549decf8dcd5da246b30ed12ab191c35ea3bc4fe322e64e1133f8dc0e0b090ef8592b82853c8c67ccdf23e50581830ddf2b1df0b5583c8911e59eed19ec31dab32563b4c316ea791be42165bd24959984acfd862054f031224ea568194f4ce16ef9484fe46c324eed24ea51033bd1640d4e2448b6192b48c93c2dda2929ac8e12811de1472340cef6191924491a75da84ac61a20a7ab0c4089aa05da58c3461a3a8881e50f3f33ddaa90958494e445870303ac254681bbe3715))
(br 92
(k 9 14 0xef237419ec84a910b90a744956242c96a42ef4c8f942ca0aa4ef3a8a918658c0c8193f61858c8e12771862a53584c1d2a282ef08313a8d9be82a928246e4254854d053a15277d04a73cc0d4b0d1664ae5a2832b2570b3bd3a28f2d12652932859de9d81849d3b030ee2648fac53aef84c143e4b31222cd2aef9692b1f27104cacd0595c2c82a5aef4e90d4b4aea5a9522244495c36a227f019ca95522a4ef20a9d0ee12648943070a19ab3d5226b2342d662cccf779d425cb3778779ec973b8a94348dcd60e9584bb4415de26477bb412132a656640df3251de1264ca4566495f3054e84cd9e83aac9298684994a1099598ab33c80a629977c74988cf2124ccc5de2049959c144163e908a924cab156c310390a665a4ad33050a650790cf55e1864cc0d1f43c95c36a233c90a653af94289ac24ed30c8491d40d1b6191b76d8426566679037cd3c4248db0ced9888dcd51d414ed678c33b5f27723a94a0a7c8f955905156f961819cc2f926250ca5514c8c321ef921eb32168dcc5db2b13599a124a484c75054c9051550920b1b618f9237350a112d7fd84ba39caddb074a876c9c82c7c15277c063e4ad218389dc86068299c90921be9210a32bb4881cd543512a29e9da8290350c6c80a4282a754afd)
(k 9 14 0x7d4b47c893a166f599de9d0ff42966215f21263ecb44c8deb309996be53a2748887d8cd749189d13a997ccb552f5059cad1b428a896e9115142bd65a2363ea94f5548969f43e5074986f59cac3bd471b0a5a8c8d3b0d21a779663bcfa1dcf93bc86acd0a3fca1c6c2ad0af92ce5a4349521aa53d47f954af14a4ac6c4a9237a9568dcb5524643e6322ce4a1272b48e1b5121a3e4b33bcca434b33be322ce0b3912e3d55227691bd5f210699415672d4ebb41f45ba465a2820fb3b8ca14438de618c3a8aa54a49519132266ca94cb4928fa21e6f52d053a23620e1a851fe86cb44c95114337acc37a94f992a760b0325a216b34e91b274b37a8954d47fa369ac1c25636ef043bfe46b3769270954b84ad044acd60e67c6c549354293528221c99a8a15da5049921ccf4e85b9414b60e7f24ea8c3d2b2386c242a54a3e42071b61a565a1871b3688da52f54148daa48dc0c94a36ef3e92d206af136328439226552c9446d9e19f2d20f1b4a891aa5eac31274ac261a13383a1695aa4ef0a313f51a1e46254432bc87a8e770d0a90f593952959f9df1b768f93bc42d0f94acca793d4eeaf030837ca062528377ccc499335489348ca38687115253cda9999cb70b727a8e0619f0b41449a069994729779f440cef8d92386c244193b14723869237ca5628c834156677bb53b15))))
(br 126
(br 84
(k 8 14 0x8591b51893c2d66bf1da11d45bb5fe40e1a0be8129ccf10e4d5413a99eed8db0c49a024e99e404814292a29c24ccacf20651986ad083c5d2642d0346d4e42d1b678cb083c5cb357c2d0380a366a29c59a7427b0f65b3df227a931565988bcf59622f3346d86cf274999358b91761c054a46c57a368d166618b355a029682ad5f0b0cf559871b9aa5480a7a9ca95dab912e4494a8f935242a576853c6c4d59e43d1b989cc4c61e83135282a58b889848a57689aaab071133199aae1622f0114e14f9acc6160caa54c6028b8190929c528a79887aa6b094bc2c22e4e2961f010479cc9722ea629e86cf1064591d4d4f54b855a2442eaa753d66229df2116892754a1cc9a94a9723239a3c379029a94a8b67ccd964cd030f54bc6c998a3c7438cd426b09474eb658db3c11707116a59988b81c0445a564d4a58dbb586bd)
(k 9 13 0xcf4f88d2949381afc29d39408a74e5f22848177a1a03aaa33567c363645440a36a781b0c538a580825c9555c7cef7688141487a66f9117809210cb174ea94938f98f893a66a58bbb59627a56a9c9a91752c048283294325415f24850152a7606264ad0654c94a9d04fc1e2e285deed8dae48591542d6629417d22938181ee4e816784293e41d2acf14e2049541c9f76a8c0e71727c1ce6a956784ad2a4f895102854162f0749c2c82932838a77c885c1507256f949c0c4c94e12e81a4e56083a4d0a43d274ec1413a738b867cd61255d0353a344a90a82a6492a2eed85acd7210244bb4b308b2869ab3ce625c45d135b102cf11676a670741820687254ad29079146424d4a5388512360219c45a14972567340d5c0f681295324048945c9d670b06f92a661732953844a940f6b9a78a7a1ace1620f3b42c9f865528a544a0e8b102449174951a9b80c0d7aaf))
(k 9 14 0xed2cc56d1b8abcc4dd670b0f554a161334b5eaa92370d79ac441440cd6264d61645c51a2654c9b8593f0513ef511b79c3562cf236255e60cf42e3af35687988d59b3c26a9f679670b8289aacc83aac4b830cd60e2359e2746d26b0751c6c779670b76ae456d0718dda67883912b110f44bb6861624ea5c899989aa249ac1c9aa024d5dab389890a664d8f524299a4eed4d51697090cf5254d6a6cf26a24b0136a1e90819e4b5724b211432429299ea70f40ace160ef3d5218da66a71519a93526b214b890a75670b21a22cb74342256f2d4a889c34b99a826d3ab392c0449c8dcfe0a49dea92ac4928f54964211a85c9446cd5720b72f44e1a2052126a92a6c4854e8b8db3de6bd093368f91262169399c553a24d4a09194a4d0b02466a889fd165289ba0527155681ee7e839670d059a12a72767a2ba911669d94853a124eace17055c8814cc5994b0b2c44961b0126e8697258cb45387f2170f8288321eb31f29b9290f0fe87c1443d661c54b25a89011073e562809fd0f4ce5a9d1622a258cd6164d60226b073f885a2e670914a08586a26d20d685acc83a2c86a6e02286a3c2ca9a941ec9ba3a4a25c892e66a1ed1b14f85c354b693e54e21296d1ca51370709b2de4af94ec857a236b9277011730b14a51d51237090329fea2a561ac48b90945d334e8b30fe409f21fd0b88a2d5a0ff1b24657e6b0d21a29c7f8d8a71fd024ac3fc6e220fe8b7cab58715097458c326d6228243df28b28e91a6e0248c42ac4a092e5289ea5aa0a6e470124652c2e1a136c311b2d9214cd164648492390cf536a718645d214d90745c0427cbf988809f4a70ff3aa47094d890a02a514f90cc5170b9aaf55303))))
(br 98
(br 126
(br 84
(br 144
(br 101
(k 8 13 0x46c45c548d916cf2364ce0e47dd6116b51727967822e664dd4351e36cf88875a744fc6e3a810812ac9399845c98b3d2655ccc49bacf224c4ce0e8ba0516f923698a0e47dd645d296792741c45c5c22d9f1b47c2668fa048f9bd2e459e493a0e8b93b8f879276668d95330c98a3283ccd165dac8c346c4ce0e8da2c47cc314b8f9bd2e10798b3d1679a39febd0f230d3a1267923f2da59410bd5c91f559e4679572d2768ea829d9988324d76126cf75847d2e4f94cc38d899af4206a68dc5c27481998c38db3d16a5)
(br 51
(k 8 12 0xa5a98fb8193333c67c0d0b5fa2c45e1612a75252246a65cb3df6932168d85f9fea517e7fa66069b20e54c4d906ff7c9312a694a37593b44d906ff5e88ea0480973071def91333149883083409de9d22e4cd179dae44988399a06ff05322d131b52aec3e63e17359838a0c1e562028fa951533d31286a9a67078590722a83abc839273f27ecf7d85f136631fe50d9eb50ff22276c7d2e4760e4444abb59e738daac779075d92720ebb7d82ae8717256ff1163fd763fd57079989b2532b17294c1e063fced20e679cc9f9ea989298397c4a5659f8459dd9f4911150ae636c3)
(br 76
(k 8 12 0x7caac7d9fc3e63e7fa161e449a75f64b417ce69d216a5a3e7955a5c3ed8642cfb41d2641d370304f1fd4a1fc5f838870e2833e439c1d3abb136499075584999454d36812a64e68617e0eab20e2beacca44dd4eea7328283c34f22ac8320e932a62675928347b39f2734ebac49e16435537582fdf267c0c67c2eae3e4c313367beca9bae5e4056d4f48590ba0c3495933a7a7b2983a2c33ca53f87523e5f4b90729431a1d760a63193351ca3d2d1f2fa5d5615330cea9d9fd36194ab25c5d883d2d565f076a6d9e2aca7758a74b9d4e61472fc1c5fbac2f93e77a5c2f9dea50ef298972ace652d5751e0641d864db3d171b)
(k 9 15 0x41e66a1a5c4aeae5f99e83a2c41cfa45abc3b52e4592b0eb4341d5e9325683a2e538bd33d0745c0c204a5578a54b9071da7792f41d02cf45841ce6af27ecf12e2060f3355857bbc88a3a9711650d335794c33d2e57cbc23a8b40c1d26fb12f4092f5ea624c5f224c3fa060e41c418875c95686a965a20e811067ca0ebd106a54e8812f4b4a5a43682a53e44cd56145270757aec55893948a10a79f85d57c749596d83d05021272f50df21066f22d3114e4bd0745a049994e41d17475e879107170af2763a1e6b2fb20e9ba1b415288b0e6559e5daeb12f41e561fe949f32b3ec47d2eab3c93f33cbd1174768695a5aa0a94f91263ecab4bc1d3a4bc9986f95c1d16c30a75e83ee2276b3c51e0e2fdd6133acbeced67af51641c3f90ea55d89711213d0e475410bb11294ed4b916531fe408a39ff1d4a44b99f113b6c22d4ed8f98c45955252fb1d683d050222cfb5e92b585da7355825556731fc33e2276a1c3d5072531f2f8ed205423aa5c8390767a2d871b093558cf30e3630dfe30c819871512661c1c49bad021558db0c99bec409571520622e1622c8f916c38d91b2bc4093f8da2df6cf8889d2bc6789da188b83c0c558aaaba5ccbd26eb09da18bb22e0ec37c8ab30c3fd86f9040956af7db3c0f2934089f95f4355bac5598613caf7587da2c298eeab30c9b67c6dda14eeb0af7daac43aec7d91b7694e9b103ab8fb3ae5e2054783867a9ca39474ceb2769c6368b13620c5d97d3a29e3641d1b45b0d7a85))))
(br 95
(k 8 13 0x46dd68723c8b14a612847f94a911e622e06282a5122a0a64ed75cdc79a0627ea53b5d68320e7587da0675a647d886a65d747949334fc30e97038e8819f64a541759bc57867bed0b45841a74af25e83a2dd7475e861cb44e95647c742ecab99987415284fd56fb42c1571d9fbaddb0124e4cc4354b2d5d933459152955e0e655986fb13655bce7e4fc85a2c9930c23d16cf0674d8ff5d986a5818cf1f68ba9433cfe9907f26c8752aec40d9e8b08b29253998fb11d9fccce628f2b45c266633f79aac21d0a0fa878a886a1c86ab68b6794ac38dc443b4e622d864ade64ac41c9d1f7593d187294c606f9)
(br 74
(k 8 13 0x76a845591d196c352cc413683aad0d528973ad071d683a66520baab30c679d69927e758eb12981b3e969311e2e88fa7a963a33d073ac8fa0e85cb430c3bbedde9fc75db012aa1daab256a5b0e522ac61ca465cf54224ea5bbc95c3d0745430e5679c36823cceb07f9cd32ab12b39b0c1876d87b2c55833e1ecb378bb4c99c9f903a5819ecb30cdf2987861cacf386a2e62f913110b035d849c0e1607343932c323e42aae3646d9624c8eaac98887619566d0a115e514998655be49711661a9230e824f65aa59584cc67c6d0ec319eab0ab338aab0e371f0ab9fa3633d16f33b832d06a51f645a4c16b1b8f8af46d0a22de6ab4490f40c87a2c7f855cae1e3fe072d1174ad56af11619e732adf629428a6606156af79cfc16c2ea1d861d457d65564c93f4bc44a1a65cb54152c6d3711)
(br 67
(k 9 13 0x186bd10b3ed261431b0ed38a5d5621a972570f12b76c6d865dca42eceb46d4a46ceb94875c5dda1d63ad42132bb236c398ca4758eb50bb43ed0d46d8620d7624cbb75d065e08b99bec45e66bb05d8b8ab083409daa79fbac48897a6f414ee1a22c40a6cab0ba76b0e7f1bacc648b92d76899c5517a0887cc4859f69721687b3c3ce7eeb949153cc4667efb10f466a64562e86aeceb97c044090fa0a6250440c65319991747d1941c77972a5cad862328b7989993f76c7c7991e14c8f119aca96f340c5dd6f90266677dcfd2e05ccf656c3878fb42c7d92f1cd864fd0f55ccc2ae66f34591f2624592b3e4cf3d1337c91696cbd7650d3709b1c58655cfc3bd3f0a71f5583d52f3f6197c136cf9b8ab09b678cfbf8f5436b6c309b67bce7e8b17609badcc498a2e95a1b4111f26d2e26d9f4961cbc679365d85f1cc77a2a4c67e535588c84b976ab3f19f0f0aad6cbe8b0baa161cf63711)
(k 9 14 0x33c67a6c4593a22c979f95e931363e4a1578bd22480a9450be480b3d16f315e233414c5014d93f202a0a748cabd26eb09b22e8226c8b8088b9894a3e49b22d321bc4ae52670ef1114c5732b33d8ca0a029d222af49aec1431b2569f99e9d398674d92b2ec7f91733d726749838cfc476029d07188c6d2e465114348cc6d16c309719e75a0eb8a3d0220e7d8eb76aacc3097a5af54229cc315661c745581c52f1d61a945594e61af6624c4659423ac8db0c75a9ccb98ca450bb48d9f64c4a5659d741012eb995a36c33ae623cc2953ac314949bae832f8c89ea849b91d126559871f26e77997179c8ef32c7d26f1d94899a2eeb22e45e66cb05d32e2ec39ed848ca0e959331864ad334994aa5c3d9613657c6457c35e643424e5f1975d04959164d90d79919435d647c24ec6a5c3d9621f2b32c87d2d87317c93110f45d366190f3bd56a51163ce7e4c6071d136273174995661bb41966197e6232c65aac619f6994b93f75861996459264da9d9f290cf4589715ea533df607194a2d8615e9375cbe0279)))))
(br 124
(br 93
(k 9 17 0x909564cc90c0dfe99099bfcc22fce21ff3125699a7655a9642a112a254b6254e21b461438ab2847f9194ac99c7ea6a590a044a9fe24b0510f195287150861837c6666a5276a1a9e9990ae48ba3e4a9321a4415088352898a6476986a194888a64184d2a12228c89dcf54190a95fe3fc143398b9052fc954cc7d56264c31327faac194a190a324c53d82a9572157171564154a810ed4a90552ae44a430c650da09190bf95c366209528cad2f88a6444532999292e62e264c30559732ba4a829cc5e0a1cc39b0c558e6614a97ea12ad8c4384ad86874990521d4a19d2a14a47cff55ccc194834354a21cbf55c5d121058f97e4c6a62961a1ac872fdfe6110e8522e8fa5220a5f9334ac7d5620f33292388734acac2fe57037f99c434734a91f22e3fcab1ce3e86a54bfb18952fce2434ff4395532112ab156a52642ad1752895c852f4c9ac4294e4c94a870ce955cd442944ae5e659bc7f8b90521c714661e26456a049592a5fa42a19490521c41449c8656ef2fd560718797f2b86a2c86883ccd56266ab5092f09549cac978854a92b4650790ccc92a53034084a90b3320a4aa4d72af23240e2e3bc51466664ac20e3283cce8217f194147120a4ae5e2fd17410b23892b8ec853212a43d448ca0b215c88eb0c869338387fc1c97c5c50c93b6c3e574112b40c5788397cccd62644199d0f1922e505254742c8ee1de3a939592581c1502041c14de6708b34974819ec539feab25681a66b705d8291711d95c15169303dcac2fc1d2a23e7b82b0d429d)
(k 8 14 0x2559eab094a9cb967c0c2e4ce286ab3cc7c546321cc5fc64a0c349eaa315958498b72fcba39c942fe571515315f35ccd6e678835fc650d938a749455cce3e15653a0c505515391f55bcc2e67aa08ba86a4e2e13f53840a9d9e5fc649089fadccf4089fadc5eafd432581a744150228eb1ca4b5a9e538df059588f2841e66e909371272b82a05164dd110f64796e8128536204ab156630819e8855c88167a0c8a921429724bc3ca1502932425c942105a4ab2a9c94a8937828b790c650303758a8cad0d2568b91993d0511222b9095d544d957414a892a5715256504ab2967b1714f190a595c34f224b2f1418ca4b2714ea0cae0a811724e92745d3355a85e6af))
(br 92
(br 93
(k 8 13 0xa8c445595e1fcaf49c1c176c6579da82bac378ce30cfe4190ea516a57825d6a818889090f5146d32236c322e619dd4b0d14a14e4a51d5095e811317fa647fa96420ce1546752895ddceb4c5328182c0c98a220c649a5ca52c68dcc65e20498a644c8ca5093b96a964228491099b194b1111f52c843b9129085a9db6340cc60aef0eb41d5e3b542444286364e9ed864ac5a92b61c7cef23e4ce0e8b882a522d6231f9599c4c62285558338ab2b01448719e5681ad662893aca8a020772b9883d8e6b50bea190c1d324c51107b61c6c3f8553d88365cb477882c84a8c46568b906415118199d4a95)
(k 9 15 0x7687b5e8829cd32b710540a9c20290c0d4a2dc2de4295828730739487314739cae42a75ea74414a590853933298682665282b3e062173111fa592b40e0a97ca45392b41c83d6465a96667dc857a9704f607114f90d2068ba9dd621a77a5d9644479a223ae2e810799218da64e622290c6d2eef090c6d024449927e9984768699c8636814ba7c2528888190c6d2e75846e8f2113390c7447d032912b98a02ed133678fb9fc44e6405113ade69555850a04878ed10b118da5446e0646c8dc0d9e40e0e8f0814c898a0e444ef0778dc859e734aaac21d02206224160646d1d11f8d88fc84bb1111195a43051114c63696bb52a9761ad46787922f0b12e81bed262d423c670f25d8b96b615588325c2de43037589321b2f112957982d50280a5455a0f218e89504aa4df6798999f7211e69555cfc48503408175f7214f844bed2acf888ab102eb3bdda2221be42950fb3ce223ed0b90a7c20f218589f99e8327e937d893053cacfb49cfc27f297db3e0612f211254ae428cc0dd61f6ef0f6679d70379a060a15625dd6811d69115679c644ac049f842d659e12efb55829e067b1128375c857aaf))
(br 128
(k 9 14 0x81986810bf75af4254bf5d850ddb2157aac2ee2245d217684aaed7b531e6818fb40d5e40c8eaf5d737117618a597ec3818ab57883c8483a5449afd7622c9f8b725cbb978bb27437a2e425faf49097f0375ca42ee2e22ebb3ae1a13f193bc4dc9d3ca3303177170693290b45e8240cf324e819e6eb3cc36b221afb21c2beb29521abf888579771716a3ae6f217683ad034e95f5515e4a90e5fd049083d8eb5ba6d2a13abb438fb21aeb5fd2457a42274eb43ce427577195e8af1162bd260eb90a2cbf2556e750bb8b8bb77bb44a903538975a8f325c33e4303578b75da042fd422757621afb57af652910cf3992e33d1625df6444cf798cf25d861ec2dcbf988bf67a0e8b20e9b8184ebbc195f70d242558bd484bf4e86550440e9e5fcb61aa5085d4d7a7785fca60642ca797f0386cc481c1d761568b26e0ba972465227f2954ce620c5b9cd3abd08ead52a1fccf9091d048863aba2d6b295fc0c23eab2dcee4fc94c7d3642c93976116b781ca5415fc35d699)
(k 9 14 0x9329c29d17172522dc45a7ea78297f031561e6a54590526e539054190545a960628f054fabc4bcff5e9313fdda3ac0f641916cbb193abd1ff031391fecb528ff98c860a2644cc0d7ebb07b4a89b0f334a2d3e08b34a544790e21d214592e8161841bec48445c153e22e8b52c0c77a565f92af322a5f84f9de45a26423cd2aab578b1a36ef0ff3bcda272810b5409ff030448b32ba4a72efb1c1429606bf23655a068b852cacb21651f23f3116e9194a547f926204949565d8a8ff4e47791b2ad168952c85762ac953bc869361ec8db3d867f08da555661905254c326c4f890a25de23679a252aab9f8869dec311f4aaad9e730c312af33d89fbed0b1573320a4abcd123ed3330c86bcd9e8b1215587da370d61a5c1ec976187b25c8288d97d7f311494c434cf636564bf86b3d160f6954dc0c858939591f12f2f8d855906a58b90521a9ea0aa54c60617f0307f17d1b52c842d4fb13e5e40d7f0d4588d8937f9572b43426e3617f1b09333bfe564ad1b8f92d86a949ea5e47d5647e527f89b47e3642d1b8689b81cc52a2527f956892947f92da9a5c4aec6fb21a94a7b03292486862943592b3128681a5e7b1b77aed3311)))))
(br 117
(br 124
(br 84
(k 8 11 0x1392628cd749089bd76325555d94bb48093a0e72917e9da8c744089315e45c4e1a0a149c4d1e21e9ba189ba6c8ba2a27a8ec5d152e89d2be269397ab45f93a8c88b898bf46446529a8c5dea44c45cf289ce480a265fd463a45c5fa642fcca2fe835d141297174392b45d621e54189ce61a4ac7d2b49a887a8a829d16267a3222e272924e45e3eab28e9da5645a2e23f59a0c362af312e498498812949947c4c47a2a8689323e2eb11363ec86a652e3ec4a96317498279631723a9947956a2139486268786505d49a048f8bcf424d1f1511714b418a88fa65170994baf48fa96730d3c84cc2066f398ba1f3d2328ba1e24e2b2f0bd24e521479c9c61a4e45697b519bc4c49a6e19f3d40c8516cb)
(k 9 14 0x23d0d226ab22e43d5621c879e61abb1133199e4f62e7985898cf3163174791744d561e67944cb186abc589723b576156ed9288e8db2914387aac415025c882a0489aae7211355a0449ae64aaf5b8a11321e502a72e43ca525caed97210b155a1a6584953950ca50d21443d2f5b996795d95d0ab5293b45d1a8121a214319e502ad081927051f624d1b2940929414589426322d1e44d238693355adc529624bd1746824d1b174bcf2272a12c48e9e6525592324b2b151504a5a04f22728d58c5e1af357c542f4ab17e998e9031ce0a44d231cc5c97487bd42857a559331d09939c16421031d4155a4548aca48e889a2e2abd0fb4988b89c141f6bb408a0a048b8aab40bb8ca9449c860a57424d6e2252b256815d9235fd463a999783999c7b2dc9591e5685d2aa848c8cf9597e50d3340d132565597b535bc864a1c44d50d38984b916e1c4e620ab793829e7a79414bf81a048997e20719828bf86a64a8a820bf92d645fcd4928a74cd25a381755f1749495a9e7b6104f52b3f9ac875393d8bd444bd161762f414082b4bf92d2c4ae4b470891cede20695c9495a9c568932ec5c8bb0cf48b9174150c55e69d))
(br 128
(k 9 14 0x94a465a8e891769054eadc92933071962521f49d8290544c89ca5dab7488948379cddab72ac65a75328b08b1dc4fd7643d235aa6c91afd322425fd4c2657f230b525279a9899415163b5053b88b89ce56e244791221948fa6cf3212d49d1058793989a2c20a8f938794161e77658bf15e26d6a6317e4c8ab0f6bf26d6b3f14a27e994e9dc9ca268b79c3465865a5caf22e2a21a5564296a649692157ae50a12e4d96f3917e4c88b22a9b1cd6f371964b44d8e7215bca45b89b658af2fde70d20e5b90757ae52217645b2c45525ac88b94adc8aa924bd0732e5292a84399e6658ee83ae444e1a8297e25e83aec35adcbf969432472f16e7710f65bd5072fe42994eaf42957e2429b1292f53a26d6abf4c91513b0d2c45faf43ed225a84ad0e5a27ebf92ca45ea52274b54cc756e1dc2d5369525a8a96ab10614e89b0a52f66e919289d4c89b5aafde60bd909214ea5a8accc9497226c5297a4c9ad3b250b12e66a4b6522663ab583c0c4fc4a6da8cc85da247218e91510e588815053a22d7b351214c96b1d11d9f8872c5519abb60e2f45ec542265fa0445976ba464a54e9132fd7b3503ba7497a268b17f519a94b266bf8192f2fe7f1d2261e5321949b5389f9172927f1d5a91327eb10219dd514cafe830d7990d2748697a8b22a21a8b8984991d4ca748e8819aa2e425d09914b41869e494aa686ac596a9)
(k 8 11 0x1211414a416a57bce1b178a810afb8394165c364208da5d3226597215eac432cf3868bd8a8ad264529332f1e652932bf0993cc2651ecb86ac6324d4b1022d7b330c63989fc3526fb38c1c4363625299db60e9910d475321bd0f5289722c3890f4c899379e57a24c8da9d62cb90aa446ccb4584799623ccb8ba440af55a16365b88dbed0d65c856212ebd0b14141de0a32d630d10757af672912522ae2e46d0711e659333986ad57215638c1c2a2817d92f2168f4355a21653a1c1327353ac5138d91383c64465f60cf39a9c67a6c7aa2633df6ab0575390f14e794d8771433b93d56998dc8552ed)))
(br 129
(k 9 14 0x5e963231631511924df6458b14dadc86a5a07b7d91622e272d48a2b1114a8e89b4a90b22a9b5890b0da9b5fbcc3d88aa4317252908bd4ec95364a517072261f64dcb56247447cb57e242bd14a5ea75152532d0fe90c748aa5a4863a9b83861c7496a54264c396ac44d986bf79aa48e92a13a8f22af316efb25a3c93a7b618bf2dcf31528e8bf11b1394c1c2fd222fd531111198879a231d6792d13a90c760e99459290a95fc448d094cb4792a51e41d155bac41fc7b86a3a994dad44a56e8892d2e494ab29d8388697a8ea52b726a8e8995c85a9334394c1e422944cc442653b075faec496a64966e4748bcf429e7a5fa0af3125474f21ec9b508409427f43e0b394e8b09059ba044a5f6b707b409295b89b1426d47c94959331626d9bc444952b3f84ecac3ca2e66f38a87b08b9984de0b397d92b52d5392adc7d91d409724ec1e421055b83cc95ff151325b850e3ab7948509324ecf3257f84c99caf5cc843fcbf9095128449afc6192540c155a49495256a1a4b2125692a1e50e43055b8a127b51125528995c8c345c998ec860e9d5d84a49092661b3d3b073cc5fab4898814c428653139c8ad0b19bce521888fb242951212429d45c4c5dae60f3d17e23cbf889292e47d92945976711163fa1e9d83861afde641c50c4e723fc50d479484db0c934ec1e431d0c34de2619c22e568f8885fa75191294a94f2b79c5552f9)
(k 9 17 0x19661c75050ef618992a596b1090a651632cab778ab21cb154c44067aa637211ea85c4556257071525bc844ad2a3d55277c4586ed16e4c84b6873133c90c4d56076aa6a70726c89a2d862ad0d0ea435024c90d1372d58aa4559054bbbc89a2d970106588ec6d32a9909051568d91b22d332111b90aa6221075aa6441d531922e415de48c2e657074bd5311123548a55b91146c21a97cad26a1a36a51ea868f58dc8d332176821e6a2157a90c1c4b84e9522757a86ce52122297cb54a255211da4dcbe4683a649692386a0a286a9986a548e42b709d9090d21a2665b293c8931734382b2e02049cae1a7915686a1c256999790520b2f256474f282ce56e21a82d0482c04458919cc934c838a5442a1d0561d460e9d2860852b50f5188886a7a7921a9e935434ed1733d43876886945868521a714ad460e14b868f59e9e596252869c43ca1c50a029d21a50a635d132474f226285095a32ff76a649493aad43d465ea9091b0e0e05c9ff3d474ed42cfc95a2c79275321de1e54f3d1ea9d0f2ed1ea7fa53235b88b1e597217c890c44ef2f432d4a0ff90b2d7a2fc56a1e22a91055b843af5963bcbd7f85297acb8693317aff5081571199c1c5eb2d530110e7d8619ecfb23a9eccd5625f171432520a33bec93887494a144656c30a730cf62f4a797c8c55a522864a3fe224a4ff97ccd5a29c930a194b0c93bec948fb1fe26d3aa15ec8c22d7a2f44f542637f89523aa1116289269d948449ac44a548fa4a7955ccd6e2f48d17aa91270d14e9d9f6ff65be62abb))))
(br 118
(br 90
(br 132
(br 101
(k 9 17 0x1d71f3f50b040a8d1367cd441cb12266246d273f418cbb3d50849d4b89ca4ff8092344d2722693a1691a644a92744ac44bd1f48ec222c91bad279ba86922c47e89b2dd333110758a7a21447e96fd2c42eceb318e659a66629510758485a4e1ceca9912782bf66247d132171b9ea8493893cbcd6117273ae262eceb58c042ee464be3693bd6a6bd2261364b9275ba2446cc6161449cc39a5ea6a126a16e8925ea69791b7fa541332f8d9fe8b9885dac43d576990bb979febd918f514e4ba24a126a8b67889a3e85a5c7faed672114329c93962a3278fd1233f49f4b3ae3e3ac26566bb37838cc4894548a96f4be631b2468a8bd44c9c20562eb4791b11611ea1409c480bf4518bd47889404f545c9d9f1704d55f4b9fe9625ccf9384d8993fd2ca5a5c41e964d54b97aec5265f279190710e41d633526a475235664e2c54154ede54e2e8f47c2c4994d88f93845c556e4bcbc4b88b917274cb3e3623ccf0a38fa6c89addd70d1274496685850af4ab2629933c4499e13d4ccc498a7acf39d4cb28851564c9cd13430509b5624c4974c89ea24a167a8e3613243a8c28e2e264a344cc421cbd508893d563151225091d2430b4ca5c22ef539829a25462b52221d722c2a350b3e66ef)
(br 117
(k 8 14 0x20e919078dae497a3610f55ae60e4a4fd0cf9790f94a8e021dcab22c4f556630f50ee43c06528d89f5ca8c5c89513eb9838b73f5072872f809ea739faa497883ca61e4dd292528f937a4a657e3f4a306397885c7c7ecbe92995cacc58a624a9531eaa92631b4c855aa60e0ee4c91f46d1250cc433c774fe3f017e894c3c9ba629ec6c55aa7135baf42565e43dea0e24acbe0e146fd14689aa59e07346d369941cfd5e86344cbb1074bd32b312f4c91e2ce0e7302ba044f5031f7e952a35cc5c0ef4b518a38e867972a38b854a8e3e12a38c742a4719fca452d662e5471716651c7e0e07354cf4b109a9c5525ca8c2f4cf9ac4e370d)
(br 141
(k 9 14 0x27af50fd5096212a734ccc453a2629dea25c42ac52a254a727a4796eef2c218d0b13448a5a269ebbca924289c3489ab59e20e7321a1ce2e779533d414548a98689777c4d72ab21a2433d77844e423be224861a89113a88ef88913434e2ad54883c5c26662ef13589a0e29e7aa95081fe0f17434ef1de868479d43ba25564f47b4fc9c1c61a77a5c4447555aa572a30cf8b8fd2644ca557a0994a97a455533f7a8a922c2849510eb954cfc588354a9724f4a367c5e0e41c2469922cb74a9733f172589524c96f2f15b5193f56e470f172cf868a34cc27abd999314f532970a198a7acf77aec6793d43c89b3e0e2b44a9433d41c4f5234bd0e25652f59f822e629513526e9b479faa13d57a15313226a127e951424acc4a1845a866e176b72a41ee7f434abd6421dd1320e28a541dd0e2b52a18d46b91465b936479133b83f96e854a89fab6631dd0738ac451858a2495428b0cfd0738883a1d5a2b4a367aa61ac3)
(k 8 14 0xab22c41d163f4809eaa30ef0755aa420f017eaf4224cf51844972a33588933d16ef1ea2f428dfa97bbd2e2e4f51425cbbd9e13d5cc45154a467cd4bd09528cb9978b93f8335f8712e59f1783aec434b92a54628d0f4d89b2b44d4a967972a3152254714ea1a15e8d5cc1e961522a4b356d2c2a54687a6d8616654a8c8789fa1eb356d0c598a997a548a959a6602282a4ac2a914154ab42a6929986cbc7ac4433d722cf299a9292e62e095398b2328a0aa4e3631625c8b1389314c87325e7754d2e1b075dc8c77867c1e9641e1e43c9708accd5a88a0e8b6195707586a232724249e1a7b22a9388f435528b07b5c89d2e60f4b51844966ad067c5e662e4ad14977a2456b3e4f1112d4ce9233d0f117339a9338bc1d57130e69188913144bf44bae556222a1cc51548d76286bb15e5d92d47e1efd0f687c45670b))))
(br 117
(k 9 14 0x22649d2d24e85ce62e20a51ce43ca7f0722651c6e1a2649f2cdfa19622547174344e61a59c1486889aad6612a7325a9caa2b346810d1eab54c1c46cc61471b5496618c9eaac9ea5eb311f4ca8e2efd94ae4525424c8794a4b112721494aecc62ece6994a8ad3d49b1eb27142fd8b9312ac3f4f54cca56611b50d544a91246d1d50cf47e88f508992dc8f2ad1d4a95b49094cfd7ef554846a5c7e899414e69f0e69384fcac51c7dfb170ab4789fbed0747d46a92264e52d8388d2a4fd95828dfb3f8facd720cf54cf41cd2320eb30a7b0a468fa8d525bcfc82962414b1399055991727f1b1531f51ce428e728f844ce5632786c4441c3f53aa35c93941c8ebf42dd07559164448fbf44f9570717eb7398f52ac8e9eb292e5473f548266530f132888a94b496ca60e42d1f7eafc4d63ecb21e8f8cb3f66ab95986596e47dfa8926450e1e8991f44e0e1592551254c7dfaab16e0bf318a4985671f7ecdc4be1e91865933511332d89d4c9f92f44d6e47d964e4a9838774fc5654b3b8c2b37eca57a0a354a3e1473f93c442b6a387838a8e4e0aa26cf2a38fce61b01)
(k 9 16 0x10d21ab716e3fd0d65ac40b74a8e2f51276196ea19491712a54cac7abbe371114630cbb9784acaca98d8619515dc3455a564ad76b3051c6d8628d7654451ce556a98382252ac307ac8d7699186b711b8691b7aa8c3d5463fd0d2ad6e434618a312ac39f8a1aee46f58daa642257073bc549665385d98659cad0742d2a77cf49490b55d245d9330cf4c8bb54cad562c4485de4f52a99246a904f52b3f4ad52c38dbd430c42c86b395859c2dde1deab28cb38fae62205cacc4d8eea95dc8c1673d21a9b5d81ee26cf30c9e9363baed472f27e44cef4352111e55aa461ce54ab7094972bb919232ce17111764b55644d169f838952ab2ec45b0d7a19e5dc8c67c4d670780c3cb6a3a186732ad2a19e692967a3bcb31de1772b59ab45d81dea38fc6cfb6796695023eab8ed252a146811f68f27b1b56aa49492232cbb30cb318647d254a257555263a11f61a54b32567da36ef98a86220e6ab0ab83aec43ce65da0e2a31b0a29d4bb0c679962873d10739a55561030751c5c3ecb0c6d564accf0ab9f887a1e570761aa48391f2968baec2ed0e4c8f62ad5b33c3e56b31461cc52a8e2e2ecc304390c6787ace5627efb1865dcac519779ec6dde27b1b28c77b2c4b91b4ad5277b0c9face3f11088a36635d8bb1cd5646c7f236bb25a976189726b1b28d3e32d1d0b1aee561473f7dc4465899132955d9471b7791f11f9f9772b1770b59cc57225c8ba9417294afe2f070ef528bd83b0c8384b844a0546ef0b94a546b38f8678813bccf51d2c67c9c1dea352a0f338bb2c26f4b0f7272633390832c9d33778ef8885db3c19c45ac6bb2bd9e7327e194b952a8e2efb02ae42bd45c5ecc5079984857b3122f07398bb2bc8fa5b0f59c2e02fd)))
(br 117
(br 92
(br 84
(k 8 11 0xba88c4cbf2b480a5e0ab8fcfc21d46228d84f63f1146e12a31132fe322a28dc4c236a2bf478bf7e88490941e2693569414651722e9323243d0946e82ab202a8a3613eab849d5473511e23cb35b8b717e8f889394f5fa23f1927e4fe321d6824bc38d06a31127afd101436833951a9446c49a8cb722e2aca38dbf65224c286528f926a32b49790d94ade1228c93a52b73f602234a10771cec22dc8f2cd447d85b98cb324e56126a38fbf4559265bc262295)
(br 126
(k 9 13 0x5451151c5c28d5d8f92f13ea38baccbd17e489462eca38bbe42ed1a22eb315e274b34baf65e17a9d5f8b33e48fa368ba7d47350b72ccbb080975669d2be5e27c98af4f20834eaf4464e680a7d7e22e9f22eb313f52e2ef951c948ca022f4f94b8b32fd761399dc7c4ed3fb0a3e88c5c4962e1863ef951a942ae7226a4652b52673635d8bb126a9ce55e4653d4954623288c5c399261cc934893b2b4f92b28c2948d97aecaf2224e49ccfe3241d1a912329d598972744ea842ce4a9142449d23315ec14274b347e0e2bc971cd2b8d83cabca309d28d975113a5da841cd4b55a462e09195cb53d14256523257c89ea6b1713d50c7e1224e7320cb315649d3e2ad0627cab3984fc7d669123e8da8c84aee62167070bd9ac2c2cc9f489462cc9f2749728e6b1f8084b9772b22e27c9717ebb9596509109aa8f227f5548859cad494bc7e2295)
(k 9 16 0x88c151705dcae229510742d2ebd166404838cb2b632b10fb8ca021561aa39a9171270d2f441e2e86966a39295d0c641c8ca8caa468a356849ab447a8cef0d10b46d27868a38b87324e5616e7316e9346a7c434a32a9073896e0935ba0f3f2bd1ab32562acb38395a4ac732cd6ebd8288590b92c5c41e033512b234b29ac1442cb722635a364a32c4f956588a5c4d1b079a8a5c9483cd4ea11a5b9653582acc32c5b946167194ccbd113284cacc80a628f91f8ca8cea232a392be480a0e41cea41e4a20f012165bc960abd1f28088f32cfe444cb28e4e8584ae4e6328cb35ba565a9102c31365a0f3580832e2efb43507948869dc22f5d9986f2c64e9f0f997ace322f4b34ac772fc59c1c59c6441d662fe1a2fd7b019285ec5c5b96705135525670720e8589a9230759c64838b72645bd056641c3fb2c938e6b75ec044665e45c80c664af996a74888659466d8b84bc445d947437c8444da4e91b44523130b759a1a50df2a33a92341c86c6d111465d8af5ed0c4450d2cd2e4452f41d768d23688c2c10daec4cb34892f51897a1f2d4a4c2b74a897c4d1910b2de26bd11b85848ce4264af28c9140cbe331782851c6c4b8da4893acb0eb0720e5d8951d5463688da8c58b2c80963072492f44d0d2366589fa1c644649f229670748dd42749728e3627c4fa759611951c3446926b312e9f839c446e1a28e3222e45d3e5997ab121ea383ce41fe268c88d065236268cd752224c13e26ab14b4e556a31f24f87b18d7a971f24aaecaa0ee9316241cc29f4eab66b09)))
(br 94
(k 9 17 0xb7284294858dc3429c9b8d90f50c735bbd44c50d14e2a536998d89f4150d10d4889f4ebd596b109b829ea9299613724b0d4cc842a686c153232d0758ce50a16f2912983aac4d839a6e5e112ab1292660a730e72f4956e4a50d65c8421f53435366592f21e858af55a1b055b93527eab54e0f394888925248542086598e697c8512b703294321348a1948a509fa1a3e97c8512cb0650ef05246bf928a1bd432c9497a4a19439a4ef5a1c16421762fe4e711fc83c2c898e6598b35fade5a994e85fa4289adc94c1d5217e4ed4c5f89f2bc4eafe430b25a0a159ca4909299faad22548564c22fe4e4b952830a13b9592fe7e7327e28642b34ec7dfb010f594890bd53a13b2726e4a22aab0b39cc355a22a45523294359649d0d07aa029d97890a76870f055a462a549254ec4d6e1564ec7c485422b4a1958ad92c5dfaf9045c4d52988b126c89aa61a2273512250d0c4a8ab54a6220e1a54e0285839012629cc34598c641d76952630502be5f5f4d9318587954bd5324c52344c2cd2222d5232cdc89a3eab20f0d1354b867cdc950ab9ac4d224f49ac4d531b5686793e9111fa1831c4ebe7f067d4e2e19e97d4e368f86512e5da0467a76469b6584ac841eb21a1c3c54e530703d531a1a44cb4dcc64bd0d3d4e71b11655932202892853a10b532364ea1a774880c63ea14ada0a2d53135b88fd2494a5e9aa0b310af2fe161d4a18fc05fb09)
(k 9 14 0x858896f212231521b09166568b397827c20e76b38ac6459a1b0983a745b84bd334ee2b1926a86c260e2568f256938872667f0d22a4692a42aae22a92628c92142602b8a768b9398291921f0151891a3309568732b43e4a915a4cace3225af92a4b380cbc27e9aacd178cc1d3a1397cab43d6420be5fc9df22be2f11038cd6328bc1d5649c329368cc3cb7085388bead24e24e95cfcaf9c92716f3f90c449c93f8c91784c1e1abb11f3f93e2131711784be51e143092429f8d86d11e5453f1b11e4e5154f9e48da468babe8fc261a45d214250d5d87ac850913547818c9932c649abd6369f2cc56a0e41e324dd11465ea26d1984c5c8b863478ad22ef525a8ac666ef915a4e5153c92113f3913f198d9375044662f392a73584c352220b0d12a5993346d4349d3ef516690c0447d6647d575bd1522e50e0b274fc6423e2e59899add432671922f354fc253acb)))
(br 93
(br 92
(k 9 16 0x33c41d1a2a8a320ead3b861c1ca336c34518a39a92b82bbc9a8a39288d82acc778a33bc9796251a0ab31663bd469548cb438858acd32464ef5185195a9520e51acc1c60ef9a88ad28c82a0e51acc5894682bbe729d26a09d43cd45051149a555a3e488a54a5a94919667c9511572d83cd546a9166266cb1471b77899d0df221c3be86888ef8da8cea3e4b321e2c6360754397ea9999c41f21d55333839231669d9c854c1e36a30b133c75488b3162ef4eb2c087a8c91274ef1b86943247077c87ca8c7cac5de41c48b3d52ad9a8b33be0a1ec7c82aa66472f266859df110fe7fa1a4cddecb0264f73d2b61a98c6c999234351721cfe2acad5492346c4393a5d10e4eab66b074ac2451a6a829056788321c3f899d451b43a8d4a25a95a9552424cf4c46789d3593151cd44b5194453151a944465625b115289d22efb678a598c15de21d0720aa5c5c96a0b0b09d9784c65a33a950e4bcff43e0b2b5991943c8cc5c8c9514b62e87cac4c455cae3a17f2b838ef10f2b87cd44b4af46895c1d174ec949697e4ad0e2fc4991943d1199a1e9e1fe8ba1d96a57c93b4cd0b20e7ca6288cac1def933e671707377c6c59895c3c4bc5999ccb95c5c2764a2465b077c833c5e022cc59c750b2571b98d2c2573d8884acce65c5c83a571b948979df1b9888da2e672567b32c8b8914c51195e165a4ac95c444b657318288da03171672b13383be64a5912b87892b3e3613aa8cacb3838ab2665463b0715195c3df242c3994661c6e6245d0728c7b80cd44cc1ec7f0f677a1be4b37792742d1b9888bccd1b83c252afd)
(br 88
(k 9 14 0x41886a94f5388b392c6486a0226497a0e8da16321eaab46e22a909d7ca4a15a38cae1a2cd078c88326cb30faa32dc3fd4aa92a6869fe851665196e83a76033924a2950708d9c60ebd2ce3227e6d41ca520ebd0a37face0213b0707fa94e3191561332f2ddff0120ef57ccb49e9ea21a4eacd230f955d0c95cbd321eb235190d21aa53e56e4f51923297146a51437ac8e37212167d9ea41cb33bc21d96bd8c92b1472345df21dead147252169592b77c448c91954c1d564c49da672521628c65ace7626c8310eb32f647191f64ed2f8c9ea48d3b16e77cce4af97f8a92dc4e8f2cb21e979465b90b4ee0e2772f3bd97192ae9792f5196e25e7965be61a4acef12532d7a14671549df198dc547c888a5c3d5f24b91945e0e9d2723d622232bd3e51783aac979de83bfe6645cef1de88a5c65ace1626428ccb50eaa4a9eb17196bd2322f5311325ec665e0994abe4b326abd83bfc2b57a4c95b1463fd8c988bd10a38a1e6b4b83c36464c45ebd50d20e45491bd5521fca9ab70f869c48697acb1238693f26662234a11174d53f319865183843cc70d4ba54998994bbbe3709)
(k 9 14 0x9f91b4cc845299e15a38a1e0e19f194345bbd642a921a10d48ce55a1ea56ce44ed0c8cccd6e4352d83be490923968a1a0d3a27a3fd3723978919532925a9d8384accd6f0113a494ad3ca0a41c7fcbd215489112325091868917fcbc122ad2544193aa199adc4be1a3ec97a85fecb7cc5422a67848c555a8722e8d9fe45cff153979fe8b08322cda48d8c90c6c9d82a86322ac9d4b49910e3fe43190ab3fd0ead20e7f841e5b254c5229509d928672752a3fe42a17c8994a441d3a949748ba17212162ad29878b38ba1c34883a86524a5329580bf40f545adc33e0285102ad5481669542c1c4c52afd2023e906156831ed2ab709559867bd4954eb2c7a83cd2c4662a9acbd963d52f77859d0c794a94382ab5222a677c6498a5e90a470d24697c04194793d93342d1b48ca2194879fb2d59a5446e324850b98c1493a162429d99898d2d21918488ff31232a1c8636f54c8b716e266472f0ba2dd2a4d64707127a18839fe4627666cb12a90899122cb8c9ea26a958393177c6c9088dcc49ac1d2a4653182bf54309)))
(k 9 16 0x20eab1238d899c1c4f4b17788a9f49eac242a262625c31c1c894ac6d5620489a4444d22ad08b8ca4685a6566bd12752c0c6757c911779ec3dacc33c93be6224d60eab8980f735adc4c89ccc226757796e6b21a54b3c56a2e282752561a13b3f77a8e363bd1712eab2ce16b92167d9f211321166952fc12a90a2506121aca24e6fb80890c0414a7114b218c90f48452afe02ab0419212fd57330839fa9c45b3e324fc97232cf29602fb11b52848c554219e839d4a58087f25683a2d1b56b0d520c387a36872fc48a028d12625d1b55966444bf61a944987321288c6d5625288c3d0b598b746d8695095678d627cbd20f1720ab385817f019a9cc4057a25ccf20288a25074a89f2f60a83049e0a81222952a62e27f0577a4df6af12918c8fa1df23e5de0c628be4d641c83a3e35cfc39be5561de425f31f0f9439de4fc5d27012aab21c9e212874fc7df22948f20e1c5f29f8b9312944262ef977ccd964d488a32ef26a255054d51220a9acfd4b83854d854b52c5df64c420e9faad2a52aa45290983c5c888a19a93d143294452a989114c54aef8da8d72fd))))
(br 94
(br 124
(br 117
(br 126
(k 7 10 0x94c5c9493b1514e4a62eb924229e0a84cc45382fd7291679761364557e712e42459f0511579d1d3b251664255214248c96521e6890898ba4a53a955624484a8451d2250c953a2aa52c843787313a4b9ee8f095cc7c93867b2cf38b8a91e65d92f5116679a463f0d)
(k 9 17 0x23eb90ba9194b012024ea4652c741363189bb5d1d624ac39bec9d5d9212a29d80c1425caf26e4233cb184952424a94ebd4172916787a97e48d3691808a1c250d5d9011067f1c44845d4f9665fc9d3b2508fa86bb0bb48a9556097a1cb5255c842562b30f248a4e54c4c48c961aad1015f99e29ccf17f01045c854e5fbd55222aa911253a95562bd0919e84c15724249c91f4ae2a8491f23e95c55229b0798a9238490147c3888b56c55235116219f132c6728488bce5418aaa61a2122128aa6c82d448a94a454a54dc85125c83dc544d975433d23e2fc3894e958e84fc9e0a5049b2fc2250a2ecf4a084d91a899ed862b0123a29c990de95880a664f0523e48c5d9ec5e4205d9bc85238489397471266a0a7b618abd45062a22ea0a6e5a0f258a0a71266a30d0e23f8ab0e29f93833cbaa14dc953af311a4d9325087f8683fcb5095c896a2a791234dc2413279a8c3576136954052545458bd4272b1af8b123ebb0de7fa8c34928a1a7cb396ae5224a41fe1245e52f525315176545319e9514249722c1fc8da8916a78987aa6351425630d54b2c2a4a19484a97e14c8b56a461a2a47aca4ab12379c35121565ca14254bf969478a9413ee0a41482bd4bf3fa444588b2e97ea98084f4f27324221e6589a2d4e264911212a4ca891ea484caa12129514387aac9392591c35762e44ac04212a14ac7448e12f50b92867a44c96a430f80c1480899c063a2131382889285018a845c55eb2f242999232671d1ea82c842657e82cb60224f414ccf52570d1164ae0a4ccd61fd433d8abcc93a5e167474a8484ca3bae4d6405155f9053d49b1e681afc4ccee4867a5fae4b628f211431595c953ab7))
(br 93
(k 9 17 0x25aff43486a8608738aac599870d25a54bfe72ad10d3d672a190d0f21eb5d4ea9c4c5012b49596a1a7aa6646274954b666b7099b0d5648e5248c91b0e1b0712396896922b32a3238689dacc29ea3237fb2c5692d4960e49490a5490c156e474449424acf5050954650196c1c4863214b213888d26e0e485055bc953a16f3d121339215bc95ff0325e294c3558b124448b0d2386829bbc58c943be672f7f8928a12a47f9e4ae8d69d539f72301467a73449422b49093aa1256525584ac045095b253ec2260250cf5ff3313a7fc0d6e464f52447aaa43ed2320d5245cfb48c3424b19598a8a9e467dbfd9715091a5aff4aa0a868274a1999bc99bfd239288a9eb33133589232512506377bfe66436472f157435690d1fe8ea1a9509d2970d91bd440d234dc960e24e90d0c86a2a7aa4a06348c3492bfd2b2312a1429d92c0c9e95a2862a4c51d4547f93b3d4a85595a910ab9093aa192ccd6e4cca192599adc92c8c52d5191c3421b5191bfd97090718c8a396f2516e95949310c24ad31a8a541c64a1852b217f82a26152a632b8684e9fe8321c43c344c5fead548951fe2566611d7fa565614a7fcbe3286d444a60e296564163286d047f8ff0ff434c2a5439090e6555fe559852a2ae0b31099d55fe414ab2a6ff8cc85122b44ad1cb71072e96e2564a48487416329d12a30d5a5baacaaa4a2569dc863221d5a29222cc3aaa4b2d4abfc4a8a0cbc599868ba56570d4892128705243471034aa42b70ce5baac0c2674252a2a481a4a999866742642ff07fa8f2590895d252524aa4a8e7b24a5d2de0a51cff2dc838b73fe57494aa7542fd)
(k 8 14 0x87173212fc2e53a53cac8aa1a9888c84bb3d733390b2c9093a1564e973218f845a4f194359e11693c64a0c362af31014a4b98385897f017980b685539e4186f38099ebf8e91929c8cca445b3dfa226ad15a30cac8ff90a2e32fd041a763280bce2b0324a2b4ab898b713333d221de8f58c9499c1df6266a701ed3a55d5c7d9df3344892a7491a5f0d48c547aa1a495055cb3c4353655ac5e62b5012025541c63280a7459ae65b0722a1214da544c92153c6426d7e26d2b014e92141572f30b7948b116280a451e2fc6b254359c41bcb748a6d3a40509484b75cc960645411e8b1329d33ca78c84ea464a14f3b5cc0c157194e92b14e92a74ab2562829197c362a2665cc650d67bcdfaaf)))
(br 132
(br 93
(k 8 12 0xb33ad235747596691ad46790b7596691a7492a8686875c9475935879df4355ab48ba5245ca92466a2871f1324051333ac893d052912250cd52a2871f3ec3accf3390bf47e9563f61a0ab99d662e28eeb03fa86b3431fa4868f33948a1bac508ab56cce6a4cc4ca7443e825494b9ac364707133679de28717378b12a4919aa4648e1a4cc87a675908748963350b167c8d3acb1077d8a9c3dd615675c16160b0945230d13a50e532191adc77a2a32cfd292ad16290a6299a984a9dea1252a3a6a97252a3a6a415352885ba8e9990a2421e50cd4c707a182b67e454549fa77a262f5927f47162489424b8fd2b513359987b07f58ab4996184a9625b50d90a64318954956226642af14b54e16adc3e471b)
(br 117
(k 9 16 0x3cccb2dc578875ace412f0790a3efd2166788194a024050b3087333c25f5339c056a485294352e10659bf50b0d64a50b45adc48e9290a5c40432c84979338bd05fa416164852f5b9cd3a990a1ca5477e89b2dccf16ea75a89189b2e93f92bcc9087b174bf9489bc8682fd1660ff3717f2539add3aa109b2e8732759609b39ad441a7486a5d322470d56ac44d916418b327ce62ad5a47ccf45d05504a0bf41cea70b13e264ad19ef34d929505fa46d2524b5385d1cba3cca99cc8b997510c64faa7430ae33ce6106734ebf4de22aad12545de656a34468839e66b1e6bf15ab1a08cf82a6c47ce647e024bd1767bf492a363f4f38b8ada9c2d0225c734e4aea521967f80a3f4308156c2e460bf859258093767bcca091afd1622759ecb15e5f8b325cab5899ead9a873252908b34e4739789d17e7391c048da4697c5492a52494a9cc5294a97f0b5ba442467f5f96526290a9c246a3a0e429d29298ac5011165bca53242d1529d5a1326513e2653a48d4e7924694ac596a9)
(k 9 14 0x4c43396e65c849097e65cd490a9c41d8629df612e7965ca51f20e5f9e665c0421e625fc2c7e96e27c7f404cf79879a0f4b42c91b2c3cccb265521869d224cf7e8505e715102cf85a2e66485291f64848ac35e72f47d0b186558ef485e61532165ccc4e8cb948f332c9986c8d2e49444bf4b71fa5baac4cacc06bb0c54cf45892a2d66224b155bcc588972cc4bb3d02242979189d224919fd6ecb939231234788145c59d4dfa5bc2c5066622f0b22f3355a1acb8793148c32cbf488f350c5413665c8c47a5e5fc55220ef47a6c459fac350a7422a9ebcd42a7097a0a911dea19c84d95665ca5fa1967325d32890ba4564a1de97558a4a5c7f6193d17449cef4fe2b257984bb0d3241d1521f2365ac636b50cf133012c53624ab18d88348c7e96eab15a48c814cace1648c19f254c9fa7320e5b8917ea0df6067cf49db083da768229ccf90a02992a25457e90aa4254bf4bc4e8ff418a845a3cab2fe0222c7b2ccbf4145fa0b358589fa0d9e91091c34a49159e9259fc6d3617499a0f2555ac5e6af)))
(br 117
(k 9 14 0x2664ce3e8911b99a74bb0a39ce36a705d9568999c1c47e2e4549d9994ef317e4da3e20cbf9991b23e86bcd4e5da647d9763cd4eb710f539764e84fa74bb0de87a9cf2cb16a8a839c6d3222ea914e4dad5156589d266a9149137592e89d38952f3081125223ed3a10f44a9c4cce29f54b2c25e4e1972726d221c53a4bccb51c87c8d529990ac49c9fa42d0f48c3390545c9d6a21e7322d5213f799329b2dc3389b16e739fad42de7ea916e3f6162a5e68b09991abe6e414a9107a99079fad415e32d530799c842d67e4bcbf4860e4fe3e2ccbf85bf6522d4a1a66af22a54a2c9290f2fd165a952b708b4896a54bcc45a3e5797efd55933267152d4112b5a188912f44a2ca7598b5919234a64ab7045a7e4e9188b2d65e4852587b2c24a9ba864209f22ce32144952f32921669f90ba9ad4a19492947493c551f266a0cbc65837d54e3214493354bf48ea4a17f1d7e891a5c48e4e832665124e7e9525b9945764f0590a653b01)
(k 9 13 0x30c3f94ecb08d93699618732ac91a6d96b112585907116996183312c5d2c41ce0a19d62ab3fd97010b15489cad4a916e65bfc5ba0e24e992c5969d808266470704ec0646b71237f94348d3acb24a136cb2329958861a468fa65531b9084ccb721a4e9237fb2e42a91562dc244a99db2dff0126646c4b923295684db3cef4349da46ff46c5aa7596b18aaec45d1b3fe425f8a7262bb1f629d872f23699afc1f62bd56f330c7f87f9e4fecb8a9333ec20e66f30fb22e2a1fc9f41e66cb10627e83ccce24cd96c34e88dccc2be2af312e8db0c8d91599b2d4e1fe831fe8b1069d2bc65837abcff47d131b13a266833387122636875dc855211622d3a992524cc8744b2c112ab19eb3a597f0b1164852e4bc44c864ef311622d861170b5faa48b9662249913f54afde6af09d9993222e9aa748fca69610f45a244d5129d08b30e6a5bca52a4ec8f9354a60f3390aee02fd))))
(k 0 0 0x0)))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [102, 106, 104, 100, 105] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
