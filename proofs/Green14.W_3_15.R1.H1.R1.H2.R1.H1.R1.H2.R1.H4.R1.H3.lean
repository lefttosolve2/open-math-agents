import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000005000000000000000000000000000
def rootB110 : Nat := 0x2082082080000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115, 103, 97, 91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 100
(br 127
(br 101
(br 129
(br 85
(br 152
(k 6 9 0x2c458946df12aa70f53e6a2444a38c86d2568693a1c1d53a4386d1d52242ca74a88ba3ae3136ed42afc4e8f5548912a52a4dd4b1a4913188789851a54772a54af7)
(br 156
(k 6 10 0x29c245be0f793a450e1fc7ba244ea1c58a454e6d11735a1a7711128dbe24e9153a543b4aa4a915255624351f518a123b431824ec5e0a9f0a34f87f23286bddbea9)
(k 7 12 0x1191114757e8290d09153c668a47c7ad9c8fbde83271da1cd7e2fc7f3b8414f63ba749115543543316ca256a2731627f539490e648afc6fa82a97bcac305da20b2384860d262a42433a9c2c4c251b7e323051323e47e32f7a084f94e1ccee890d633a448494e871be849fe2337)))
(br 95
(br 152
(k 7 11 0x26ca329c519524da645694e0554aa344cc2d4621653a55365454545513549bc4250a5450b1eb274c96b24e798ba7c2753e458991167bc5d5249cf75184e9f499132952354e6313a15336c65161827d3b4465c68b5888d49d4e87)
(k 7 10 0x82a9c20ca898e0a9f07353a1c8cd1427e4e5348caa28b7b84469a95119a6933450e645a8aa4c154f2b1469384d953055389396c7343cbc858305db4986848983498a9170b1afd148494f511fb4d8c8955555188cdc1cd4e2a5361d44da65461ef2b4dcde3d48fc5d3e4549b1c68fc64358f553bf50e47c8f9ef3714e7bcac84909aaa8a7ac9cc741))
(br 83
(k 7 12 0xa321c3e51d456863d5520f2f59388b24e8728cc48a8994ac444250d4a84acc5ea0f54ace60a102f510e3dcc6950da4e92b058c91513240a8c7aa1c4ec147aa0a954d851d05fac11318d8fd8f9378ca4e282fd918464fd489525b10e731528c9414e5fa8b8b88ed454914a154692952a2a4fb3982ac482a5628df243495c7448c64a68f623b2b11b1931cc5eec5)
(br 79
(k 6 10 0x9928d0512ac1076cc4d7051c24ed8fa1c8fc5e96212871ea9997ab488923459be455da2547713a6b20c988f5549fa296328b8b9491424a93a528fa45c7d71ce60ab1)
(k 7 10 0x589bc18e6e6715a4c562770ad4aa0a58b5c26288a543fbe55a1be76a747f26e54e6291a2d628706339937113153318e9378cbdc4365e48e622a48cb166e776f8589447526415b099ba46636b8459648894398be47aaca45493a46f5a0a5e4351ac121a37c86bb50226f3114298a1b2345ac50ea3)))))
(br 124
(br 111
(k 7 10 0x5048494aa123a2965b0123618d5210a9f236870c643a968628c9f85cc4289311472d3a8e31c64f6869f8b8fd4451709b98c6d0eb110e3190d4051a46c96a369b137918f795bf4ea46d17106a911195a46fd52abc4289ec8d0e1d56246c8da6d0b236a94a891b5d4645c59caf1fd0671cadeeab)
(br 123
(k 7 11 0x15ea110955a44a308d5795628cb12accb452720638da2f4342ce6952628e86345e728592b22f39256458c72d7ea9443898c2cfd55a1445d5618cab25b174a8a098c8daac379564ad3d57c5d4aa9098c5d1e2570910b1755841cad3d14309095a861341578a32567313d31aa54ec5)
(br 135
(k 6 9 0xc59d93d31a9c4797e5383f9524f54e95152bf31d0c2be122fd1617e8b27a9f8b8a94e54f2311e5793d4e51713)
(k 7 12 0x48d1642ddb2d1433fa16628d72fc50d5a7f14a6b90f1fa5c247a87d0ee754d8f5295522948888b90f4b50b16124ac54a73231179cc4dfaaf0a95191644c5789cc4d165195c3b55e63a3884a8c212a0a448d31abe0e2bc3987354afe2e0e7170a9a99466f0feab1529c98d4e26cc5146fd515110bf54543314e642cc47a94a39917a5cb4318fb22d463d4ab1dab1a886d18c53a2d17a1ce50f1b))))
(br 134
(br 123
(k 7 11 0x10925255b7c20446afd4e10146a2d5e276815592b49c5197c93b8c559468108ea455e8b32d145153a15e99274a128e4e05539a9ca31628ba189ba5f494a53954c14a9a8649dc650d4645ced143399c6a7588df45c6faa55613c4894727256a187b18e4e469cca492298aa57e95122989316fa2e51839a65561bea95788cd0ca2a96a193139cad4ec5)
(br 111
(k 6 9 0x48d4314b514eea31314ea5aa908cc8ce39788cd0e0a24e4e65ee34ab0448e5e49d4312250c8d46287398292d5153989abc27d462a52782828d3f4342c49e7296b8d2aab)
(k 7 11 0x95414c6a71f6b120a58aace31625597e2fcb10aac13ec27431a557ee3539cc5893e5388bac422d52bf16222d529f1294e52a82a9dc70f045c648c97ea1c25da2770928627c9197e8b8abb6ae29c4fa441dc9f9189fa18b17d9c68793a8ca1a96137434662a182779391543c41d3e52482ce5453bc9df6af)))
(br 139
(br 84
(br 113
(k 6 9 0x8f2d8e62fd052c5170f1154153eeb1628093982b7c314a5404988b196bd5054794e0d28f1dd56f7)
(k 7 11 0x11b22cdf06b7aabc46905464f547916f708f6f8a77b9411ee912855e255052fc5fbdd175317e4794e162f5578fd464f5415ee3dc2326f7ba3c3d5eeaf2369386f7ba9ea6730fb579be758b398a50cac7ecec578ae4e4df532327a8f54157e57d0dee8308b20d5e21e7ea2d4e558df3acbf22a20d4ab108b8c8458fa6b29e73054fc8c22e5a6f831a3c4b5ea8b077a5aadef13))
(br 79
(k 6 10 0x7eb7ceb1be758fd3143bc9d5e83296938218aef5878af27a8292a636fd0c879156f8294d68fbae326284315ca79381ae7adf7ec8c21515163194588b08b58c64c56f89d22dd6e3)
(br 69
(k 7 10 0xaf2c4a2895889297687ac6d0f1ea80bdc43d4e21c4329c5757c56868d052a3d6238c4e686f753891a26912948f0b1235ef4357c6453939050bde8673283151420af535054a46b7d5e4a4949139cbdca1a4628af789b7d62fd)
(k 7 10 0x7192733882c9ce6a70539ce361fb1324e62b8dee5148cc15beab0e65884e9222351939ac51e1630f0c60b72771bdc54dee15c5f8f5455536098e4e735389ebdcdf14e71c9c718f57b8f78c8f762d048c89193ac55695))))
(br 79
(k 6 9 0x109058a0a8b71c3c828ad2c4ab415db270ed10b09153053b8ed4260e264ed93bac62a12a2888a94f2588419c6991826324eab0c571c4462c652adf)
(k 7 12 0x1fd0f3ac58b7cab0f74588b588488e6f755afc3d61e465ee156ed43c4258a8cbdce61225b1fc5556584a32889114e49ed0e0a73938609ecab0c1b283f90343a098d11465bea708337a163ddae3ac3f505419193f51d2550545bdd7e20af71ee82d7420cc57bd055e06320deeaf08ea0deeab6f8df105132829bdee7308cb14f52a7051331d7b98c8c90587b8d4ea9))))))
(br 113
(br 85
(br 111
(br 134
(k 6 8 0x29d2d14d4e9232710ea324e24527a291949d2af724625c9ca52a926e67050a92865214788a565a2445093a4ac068a13e8ea451128672cd)
(br 124
(k 5 9 0xa59ec2484c8c589014c5ee25450cd243a143fa967b17043a965a5964f111467b9631d)
(k 7 11 0x2631547424e954f433a3b053dd231920a13e8310a4aa0a8f8caa44b9094644bc452a4656225c4652aa76684f94553a63197bcac335318a8cd3dd318e8a721c95a6e6b08930947434c6330320a9e90913f1516266c7480a7a9cc14e221288a029593882a448928a82a3c96a8a5354525b114f4d6515274f68649d1e958c8a096295107452669e85d5049fa2c048c847c653d9cc155317)))
(br 136
(k 7 10 0x42c991f3090ce1a4cd4b9360f94da5d8b3310d66884be5472713d84a4e4c5ca3349f11eb18bbac4dd31429224ad2a06748afc871125698a973084bcac29686aacdc4dd4f55d435fcc51644c72c74a0a620db418ec2c8290d66a7d321fc414da265053fd0c9899c5892b8290d669ed4f03)
(br 96
(k 6 10 0x4344751ebd39414e98a3b037a88f26dcab110e5190d27ee54b90d4551922b414760713146395d6474a0a62506335711645519474ce43d0e06bf23a4347a91d435cb4d93881a2e871025ea4632f7)
(k 7 11 0x7dc9c2289f4a97a1628727e1a7c9c49388ba19fc4551944d16455f627d32a911d818f9939de40c207758ba5af922f01162669471d20225c8b8b94181c5445c714a90e10f033ad7e5183fc5c8ea830366c2686ad))))
(br 95
(br 136
(k 7 12 0x3ac81a2a42a2c42ceb478f61cb0f4cd0345ac4254f93bd2e4cc1ee57273bce61318aaaa6b8189540cbd12b84bbdd61ed5722e45e1e7586381d0caea5b0b206ef115988ef96a1d16ad10f4cd161cb0f1554a9cb273da9c4c9d64cd273e44594ee53d9330c582c244c53781a653ea3)
(k 7 13 0x45c3de2e81a2c93a5af925a40d1606345c0e83150c225c9f10e8b206a338c244ac8ec0cef39843c0c8a8f6eb4c93324e24e7b53cec81c2c40d32eb51cbc3ad034392e55d1640c1ee12ef0ef398ef43a2d5a4ac8c8256953992f27868a1c550d475ca10939c9dde7b20677a2d4e2342352f37c0c46b9546c1))
(br 83
(br 96
(k 7 12 0x3ec8b25643dca7b0a37d91107d2aaa29552b0d11d7ac0c29a9521c7f9791d7bb94f7270c69584ac34438959dc0cf628cb145c6497829a9d9ce5f2712b88a33033d8b145bbc819be2328a8bd8ecfc8ca3b0351903434e5588879be9522b033bc99a1e81af65e9b)
(br 86
(k 7 12 0x3ca1273087a4f114a9521eb277c943115a191554cc6062132722303779ec3d515549de40430c242561f111462956266c7443d0343c56868b2224447c97b1d17b15a1899be4bd0bd8ea2b0398a6c518df45936039a561f111f30911628d7b15a18f527f155484fe2aa92f47abe64efb)
(k 6 10 0x49c4590549c72c3c9da0b033dc44117398ea3239622a32568192a88911475f213f4ee330382b7c082a2aa9979cc9b4c898882cdd2b88a2dbe21c88a348b0554564efb13181899234819fa6d46bd)))
(k 6 8 0x27c953e48e9058c911475f2b12322452913243cc61aa9083859d6445157d88ccec8abeceb379194743bcc44dce63154b1123a8ca453e26288bac93bed0ebd))))
(br 117
(br 95
(br 129
(k 6 9 0x2a4264ed9890b0af312a2a69331f84a8c988a089998d0e2a8c84c4ce1cd2e43d0e12ad2123963a12b4d41632c12324ce5659ca1d5c7d143aba2c42eaa8aa666311)
(br 114
(k 6 11 0x2571108f5494655a0e4a4632ad821471b41e2a46d2b1f623410a97b8a0c560e4758250d2747d2b1364fc1e233305593f438881ed224cd1aaf8395751c97d9d3725f070914689162c7d4709)
(k 7 10 0x4c5daa31da80ab44755227d234d8a322a9f858a362a648ea2aa8a62264a380845662994ce235305693e41d527b218ed2b494aa460a224160e9f3985ec243dc4444666475da256130741909286c11434a97b1105ec4666768bd84c1cc72b0855168225a8b106a1a66222b4ab10a4ba2c5693f331434ae222160e83088a3b4311da1a6755569ce12ef)))
(br 87
(br 119
(k 5 10 0x1828381073b488e3072b67b090a59e9631927a18483d2c29a5e861ca611ca4bd0d0711)
(br 114
(k 6 8 0x12b22a455f6273154263ea311f4ac9ba6e3ac103d9629b20e571114b3d862a867b2988e89b84cf426e67053191d4248723ab111544667054184cc75153ec8fa3a8ac254707)
(k 7 10 0x37c569bea5083889824ce0f0507741c8f1be83a0e3262c5c41e0a8a8569ac569be7715a9b9188aab49ba56df20b073181179ca3c8b9c60b072028e8c545d2b8c90745e0adf41aa47d95611a1dd22c551880ab51111195b7c8284698c38a7e8707418a9a472f09ca25820fa634cc144266e3b60e7da8d36bd)))
(k 5 7 0x3b60f1d0c583c649bc0c2521ae233f839117daf4455198193345c466069b9b891c1509445f6ab)))
(br 111
(br 85
(br 125
(k 7 10 0x424425471524699a4f0510b5190b66a0a49c31d470b5e91b2470554cfc14f3d8d90b20d338881cd4e95336132b14527b2784a3635ca746c9ecce22f90f9252a949c2258f0b519273e53966880c9e0b0d)
(k 7 11 0x117093a3ca7a1be40fe7ebe466c354e11d7ca1aa914e7bc65af231625193611198be4336670d6bc2c21afd09130c654e4644a963311628ccdd37031524292714f1121288cf52a25c329194aa9cd7588c70a111948d0dfaa735d9a5cc2955367153031522a455668e69f1529e8fd9394a7f2bc938558ca02a725a54b5def2b))
(br 81
(br 125
(k 7 11 0x4451525291a4f0921226c872562a10b50e6315043a9d0ba1c244a52f6295585c457a2529cc15533f13d849099195588be4514ee405314e529548234aa84ca484d143894f1de1654cc57a14246ca53924693d155f0d)
(k 7 10 0x1ac7ba2c9b12e7b90e3dcdf3b2a6bd31c4588d3157a1ac7b22d524dc3454a866b9362a48ed0cd726e1a0d7234566e13645cdcf78c82465e98a3a6b0c74dccc8ebde270305e93e8fa18994347baf4c78992d28294952c74341d65af92f60f0b))
(br 77
(k 7 12 0x18f2f15a952c48284f61ea70a74ac245298a58831a9d2b1195909445154158e4f5110c71b7c83dccc50d2a8298ca2a52c5252a925e4a60aaf86bec9589725277868a0a3a86aa64350ea963c4c12a7ccc51944d5a21c954151354887255052c5ae22a86a62790c695262870f64c50eb14154f03)
(k 7 11 0x11917a52cac8ea328aab49b8a99890d47484a228ed44a93f65610f3f18c9541458a0afd8ca9c255154158e44462c345e923445f33d21288a1a8ab3427f519193f2730d93c154e21b2917a869f32314f2b1f23361a82c9d5e082aa4d64dcaeaf21288a1a48df2585112b48322a86c8d1a4348dc1552a70a75e885a27014248999b1556b1d16fb))))
(br 107
(br 81
(br 129
(k 6 10 0x13b22d1b1098f8c52669c98e3af91418aa3a11b3946c4690319102fd10ea95391f46d1d4c931272a0c5426505a1c7498a7618c579bc6516f5)
(k 7 11 0x7abb553391563f58e868318fd55ccdf24550d1567bbe5db13116539323d47ac65da29ced2ac465daa92465f953530fd4295229deb4963c6c3d63625307131b2c6c4f963398a856aba57109919498d9411827b8aa6c8895d8495d2baa4b062a8d08d20e9ccfca4c6e2aa96389cc4d11425f242539273150b199a2a9b2a427e6684b161afb))
(br 85
(k 7 10 0x12344c898f99992e335131f3691844fd338abed8f4322642c42d16f99988aa66fb2671363c44252c721a95ccd9a257297b89f93999a2cc70f9998f9a0bde26fd099bd4613ed8e22c8c9fac705050b157daa67e2f48b28689b1c475324750aa9958b14748a9da2c5eaa9314fd8b87306b29ce73d2c48e91d45c4ddf1b)
(br 77
(k 7 14 0x21a31e93330f9569e44c97a60843d4b4ce868dcc4c14455a9511b252fd54afc87a362b4c127e66b11119990909fd0d2b1524705639114bc8493d88a2b4325e58cce1e50cc704a9ce12ef0739788b1cc88a02859ea2a82af410f65163297aa2aa98dbec4a962254b1a19192464e5438a8a78c8818ebd5820f6f988882c643dcadfa424fd2c498bd63703)
(k 6 12 0x4459a7bab40f7a1cc511568ef60a9c292a0bf55230485a674144485863a1cc55abf107639434cc43d0922ea1c544f6869fa6711568ef6085699a8298e36a7182094d0e2b4b22acd22b1356b1d16fb))))
(br 99
(br 81
(br 125
(br 147
(k 5 9 0xa720e8daa48dc0422aa7a190d424948af306831583a73671498aa1acd107869072553f05)
(br 133
(k 5 7 0x14121a8acc484a2b231154d95b291298ac1c4a6664c62b11)
(br 84
(k 5 8 0x27f152524fd418ac1c4144c67f1533ce44685959b153d505a49f31b)
(k 7 11 0x3e43d93e6b0bd2b6629185690a4ad9652571119991b17b13989314e64644c20485b0a274394899c549ca8689ca48090a8aa731b2125be2a80c8e822872922b2321a8896d50e2b3346cf6273232731b7ca6c2beaf8aa0e19a678d8cd88894c35114244cd2323e5f23e6bafc558244541015d3656b062b3122a988f99cc6ca49093d5ca0aec141e1b29115b791553c8e868d))))
(br 137
(k 6 9 0x1ac548a99c9faf725a7b9fb0b2162fcc65581eb5135aa45560f0b37ccc23b397b92948cae1fb0b3dc98be68211d7294b7ca6c8d0de5597f0b99a2c4e5fa234fd42c8e94286a6dca99)
(br 133
(k 7 10 0x8b3b4991da4c97c13257435db2325c2132f3583b65e91cc50d4d82bbb44a51617ddaf5a1afc0972acd691768bf4cc7c9491543529378f54544ed29358754a5426fa0932474306921d68315095488757acb5db07)
(br 141
(k 7 10 0x12352c2bd3c4c4f63f48d2a4de0c6791368115e669ee86a72aa266f5a18729f250ca935a443da6e62bf1363187292a66a9cf64cca72c9421333dafc8a99a525522a6726f35c1c3d9090918c91a54bb4d60f9579ed4e2ac6b13246899489ed7f1f)
(k 7 10 0x435433f4466723e6867ec7c3061a0c733a187e9527b21a9b2228ea2a86a33435392f2871d276a1c642358288c349d93b358852455618d37315f8c10c1769ac7e9523594e418c1a59ec38a861f2712a6727eaae3f03)))))
(br 85
(br 141
(k 7 11 0x11f254a726230a2a9391742afc5f94e18df6cd0a97d94e42ca95f8e5415373314e4c57e2fdde0f7057dc8c779050f6953354e4c4872626b5f905132bf4dc0c999f610aa9464fd2b68fbbe820d6ef8e87da8299a3a853f5f313)
(br 126
(k 5 8 0x50c868a7424a2a72618f8939cabf33687230bf93a561f2a78fc0c4e4a2be62e1eea11ae8313)
(k 7 12 0x464ef1ef033ec7ca3277c4c8192a2162764f3124e711857e668991de7ca2c618991322acd7dd0c77a0613993a32a72467da6e0a29dee1852739433c0c8c9363bc99a6e075724e4c51d81a1624f09779037a9cb435f877ce48ad04265371d1f699835ccc8babc2e26c11de4243bce699334bfa1a661434a8a72657eef8186113385a2c39616998991514f82ccdf711)))
(br 77
(br 137
(k 7 10 0x7e9827d15a3f4c13e95c7c952429821855b4115a3bce5436522aa85304ad5e888a14ad17ac131ccc889292aa94c6d114e4a1a37155688d2f45e98d82fb115a091a222a8b963a4390d2228691b8abec57b94ae99)
(k 7 11 0x2b43b499569523b5335ecbc27d7a3b4995484551b98bb55a951073f49954afc53e3622298ab4f24c4c12328ac6d114a8a715aed4342b4f32b1da3054ef51094457a264754ecf64450eef9782a4f72b82877a644cbf44c9154751918d02c15fc0c8d90d1333dc44a1ca51b3c9110849ce8729107849438ac8c3061a9494341e2a22b4388a374b4a854c6c46cc153c8c838a8c1d114f860a22553dcce0afb))
(k 7 14 0x14e4cd5e15182aa44153e414f6af838888af8ad2ca1c4c84a2a88b355a112af14a5392a57c444aa0a89b041ce229c894d0e2a42d114551b099a72a588a6245d1142e524a62b43a593146d111f33945626141a1c551122b3966ab516fb))))
(br 123
(k 7 12 0x46453e631b22e42e1a12b8cdad57819ca45d03256506071f0e5429134890b2a4e545cc445a2e8f13245d1ec58d91f3145153d18b4191a271718af923689b950d7eaac8182455685c0d821f31321b0b7e8e52a42869154a2ca08a7264a1a9e8b98c0e36a3)
(k 7 10 0x14e99bf48c8e598a1a578e52554ec111109588966aa424aac4686ad22657886c1c839fa9889786c4e660fb0729e361fa8899c86a3a84a232f46e069b0a1b04fd398fd1224ca26c1578fd14eaba4f1123a93d0e061313988535c5c458aaab4a2aaac139a9e36ab))))))))
(br 133
(br 85
(br 111
(br 107
(br 65
(br 69
(k 6 8 0x25b0d46525125a0a635325a435fa2c33112d479fb0db987bcb5210bf92bf6a7471298299a45d7e2964343)
(k 7 13 0x2666f266a199c1ef193f552214a990892ccdf2122f726648a629d8693c2423e64f613789d24e96be4fd5f84ec34bd11f4968224a7ea766a13abf98a5af912176927484334e32d7c9fa4c5eea927d4c4a86d1ee929555224af9089aac850a2c280cd531495194ea7c9996124aeb3f68e21a8cdd48ca1b614969624af917efda992142492be4fda1c5c9689ac65237b92521642ef))
(br 73
(k 6 12 0x909eea910a92be44952d4868f0d3794f21af72bd4c3f529368de1217cd3c57a1921294fda3a2c7c9fac71297ba42ef232989014650db095392892be4efa190d19a5fc95fb17)
(br 57
(k 7 12 0x4552924355202952324964e2b32bab8f913a9fa7cccab8ad938fd3dd2795899a435511729a78a78fd95a842c4cd485024fa6c4ad9aad256a73514227d623e450c5d9a225ee3ed014ad0427d17829623e47eb1c508854da7c7ec5d9a4ac90bed2b43)
(k 7 12 0x1129717e58a3c242898287c9faad668fd45c90d3d7e8b11e448715548f07bca48f9ad849599afd0ce1fb51488671ad3b25408a51da7eafc7e9f2cd232f74282552e4ea24155da435257c9fa4adee81055769fa254cd7c9197ba1487330959de851129d0a14293a18ebf4894cf723))))
(br 117
(k 6 10 0x23c2f64a2a49faf6621525ecc64ebf2ae4752124288cc525a38a993827ea2c151f198bb8c88952254bf25d7a8b88b8ce8324ae381c7c4957e446424c5198b8b126290a3288a552eef)
(br 102
(k 7 11 0xad3f493856a57277c852aa493a7dee831524f98e0e6c79592b31df29b09198a1a8f9454362e20e4e2448ba2cc706748916a97e84ed165492a4fdf33113a4c8654892b0d7bafc242959f92b05f9591186cb521a39455d62e93b8c2547c92a19d52839392b435ee0e72b28449521379163f8e6ad26d8efb)
(br 77
(k 6 8 0x17e82a427daa47da542955226353263114aa5c959de7d81cdde9528e9fafe6250d3f20a4aa434720a9984890bbe3ac7)
(br 82
(k 7 10 0xcb222ef0c7a2bec7d871c9df22258ea31f2658f98f9017189f97b2731df70522e9389725aa2c5d1111141a56445c7277c863c2439c85277d848a430908b1cd8e4bc45de9515a53dde485f61cccb1275096198a0c7ebee56f7)
(k 7 13 0x29e50bdc409f24ab2c3e52b4864e4adeefb1425552a4a5eeef0bf7790d1962157f31232216628f7b8f745cef23c8bafc45e563dcbf98a544ad033be8e4b9ef4f2623de567306d508c7286988e235c5cf75f9172fca31f2e34792b28ce31c68f2ec63d552b3b848415f2830fd7bcac4f92a7e90d7bb2c28e4a4d4a9424acc3505b0bec869fa444fd0cf257cafc869257cb8e4e91))))))
(br 107
(br 141
(k 7 10 0x152f70ed90a2e731eab3099244524de8559c7ca99474588b598429bc992528b7b8851668ba648b7a88b07b9ec8b48acdfabf2a61d69117ea98b8bf414f745a3c23c30a2e9623d5223aaac850a141a9bdce6ef)
(br 126
(k 6 8 0x19a5fa2c4fa3e971422b4a1668b344e3e22c8519c7b11642913435fb1c899ea7ca1a1227ad244254139cad3e4a55121291152166f548d057ef7)
(k 7 10 0x27cbf25c668ed8f87b3e4f55f909485dec708b5f87b4fa3e2430977bac4f91e3d57e27e4e3bc66a14262bf769de9963866a7cef166bf10a26ebf45ab444e2e778bf54a3dd7250f93b52e129abaa41dd528f7bb2c2458e27e6625cc784847ccd1631df644d0912a1cc975690b2177935484085a3a2e42215212869584bbdd711)))
(br 119
(br 141
(k 6 8 0xfebf1621d67aac51e0bb48bd57f1714f5294f7a9d6478a7bd4eb5fbdc277095f8f715b215286f17dea2fc84c8536c7)
(br 136
(k 6 9 0x10320618e999683db1e42a517e90c741dd764b810a8b52c844583bd2d332d63c4c2fe06245762af2144d2e26c5292a73286abc4cbf63c241ed7e1ec89d5cee12d476af432648fc252eeb)
(k 7 10 0x484f503d8fec7528e70911d48612eb25a26aa2c5dd6594898c3458484592e899ef1912f2d7a824473a2c2489bd686c117e4251e2fc778194552c72974ab9dd21077a3a6ebf7592d4244c95784c4c4d85d52c858f25)))
(br 123
(k 7 12 0x4d5228f31c4dd1e29f0d21b271318b894ace9ef5166eb14f598852666286b357f1b04253e737d966898292b309999475a4c364e436269109159a1acd5fbf4166f53f82668344e2e1eb2753d66911f21ddca24566282244a9b0c4c8dcc62ea54784aa15032a445dea86823e2ef522e81c2493c36c21eaa97ea457ecb)
(br 99
(k 6 9 0x1434dc60a129f19a556123f52546dea09f7ad0e2e46e4ebf1ea494fd93c7c398ad9387ec14a345c7e947274f913334fd09b89d0c528889dcad66a8e7e24284a8c90c442b48951bf63efb)
(k 7 10 0x47d25047bae4ae320648b2c19d360ce9b0be48c5c4c923277a8335099b8cb8bc0c8888f11ef592c9dc621227d472546c4cc44b3a22770fe2f48cc0cce2f4b38d8426ab03146bd92cdc8889d20447aa448af4b3106479669f92c9dd6bf))))))
(br 79
(br 94
(br 113
(k 5 8 0x21e1f6a31f73b639bea5117819bf1d04c47797a661e08588a4b475f9beeb)
(k 7 12 0x494f743c4452a213033ae5e7bbbcbb1de3dc3bc9df6df25e1eeb326d3252d2f3dd5a3dd82d71ee12b095d97e2547dc14528fb48a8dbe20a7db7c49bddae8f1763dd7e147276f8f74947bc1c81c447d9eec11253e526484f745b7daf0d20e81883c749b97f097b80f2ad51a94478469cd5b097d898bb48490f39bed360f7569cc888719292541dda1cdf69b1216fa221f4bf9284a8f238b7dda7ba4daec7))
(br 130
(br 111
(k 6 9 0x9126ce30fb4db1cc10a56584ebe5ae49c90b5df61d72183875a3e3271ac445d1e4359631c48c9df6276c74360ebb)
(k 7 11 0x12f11f251255991747a0ebb1ea839fa11f2f28e23c9d93c9490c1dd6bf0eb1d6bf4c8eb151849d6bf0eb478eb59c3e4a83b8c718e34783d60efb4d8519277ebed075d8e30f5718e348c95073f57e1093d52aa326d82c7075acc8f928769f6928e247ac60e102b37e8759f6b10eb40a1ab360b5c5d93638d4a22f0343ca8c9c8f38dea2c4b340daecb))
(br 76
(k 7 12 0x19621af76b89b63aa43347d99a222953ca6d8e335250e61ce229513739bd5aead1ae31d366589d40c4ea0dd63d44ebad4625e22e1e25e06f525e28c5719e8e4452eeb71afc244f5659ee0496133781a1e3d5ee737789740c3f66e86bddae4bc98bdc81073368bf48a3dd61251eb2f4292e1eb2f39c3c3d4915f8519caf597c0c26b0f1ca9ac7e22928bf1ca888ef0f97badc6b3)
(br 139
(br 101
(k 5 7 0x2ec2fe1213b0393a442c53a40dc6a50b12ce06478bf2c50371bd44e90d275bed7)
(br 111
(k 6 10 0xcd56b8c20dd61228ad1c7ed048696c832028c8692464a86d2d26d70879ce56838a298a4ac24a528a3c92a733addebb)
(k 7 11 0xbb2fcc718ee335c1e566eb18e719d63ad770708f7597e3ac8b24e505d6736b8a19cd8e12f63a94398975f92f22c2365e7363bd4505ea51602cd24aeb71ab44357e2ec9363866ab4bf206b36bbf41cd2a7a8f73d57e1eaef5d98e0e68c88320437a3deab37588198ef53ec47badaec1)))
(br 40
(k 7 13 0x24aeb5f8fb6fc9c6597e2fcdfa28bf32e6e24abf37dc667052a8d96759c67d9bf0717ef713a23c56982659fa9d436662744ebae4a304fd0bf4e91f2544516242f77d892a329d6fb5c222d741e661ea7ea4d030f55fb8e4a2fe1235ce341c95a0efd6f835ab4e30ad52a8df6c7)
(br 22
(br 111
(k 6 9 0x1967d9de22ab12eea68108b1adae65a7420ebb4a8ef24af9589ee3dd0751a3c8392b24b077e9f6c70c741cde22aad4b9f6e3)
(k 7 13 0x2ecb11d6bf0eb5f8bf849f63acc792a8c638e33bcf71c6c7849157d8779af3318f093ee5e1d693afcd71c628df6c792ab425dde3bd763acf75f8f7146fb6387a8fb8aa4a7924a8aa3daec10fb63881a2c669ee932cdaefd22a0fd63a4ce328e822fcbb3e8eb31ca32ee4a0e645546c77dc1c3e4f538d2e14b0751976cb))
(k 6 11 0xe335cef0e3639961d6d758875c1ccb4457e40ceb35c7ea5d667d0f75f98e8b1d62ccbb779ee1d6bf71897afcf738d8f09196435ae38c7a922a363bec7d9de398d74e9073ed8e3edc6df)))))))
(br 73
(br 95
(br 107
(k 6 8 0x7e8c140c3d031824cb1c948a8a5a94a65faf721e4ba06305ee3e494a0af76fac47b8f50fe32bde5247841e42f7242ed08b28be53aad)
(br 77
(k 4 5 0x3bd766fc1c304993bd66c7)
(k 7 12 0x4c982718fd7bacc1faf7598bb28af722e7bb7d631304146584a8ccb24adf7c840c63c6d32b31176fac5de4d465414849378e8f9988df86a8c53e367eacdee9122e4b8992b5de11b4c95aef1625184bacc8b56b8c8e65885237031823287d47ac447ab45682fca5fa53e36b37bbd4222955993718ee31f2868fd2250d63b7d463e425e8659bbc5162e40d177a84725ddee32a237d1b98bdd5acd)))
(br 99
(br 89
(k 6 10 0x4944252a52c44fd12ac11ae77a642949b4288f92895888d7608e53b444d4a6bbbd32470ed1de994da2666899305af0d0c18989793750d2b87bf487b05aef7)
(k 7 15 0x41ce323c43ce50429472f71a0e6b91e35dbef91ae47bdc42913929326f90937c4c9be84cbd1388bbd4abd13614b1320e9b6f844a14df09544dbea177aec1fa8f528e33bd9a06177c94fd1fa38a52df12a994d89686b3364adf2648999afd6b89b24a4cb8c4c9fad720e4cbbce61da4c905265be9b1de20a4ca6dbecd11e4c84ed2c956fb5e1a3d4cd1faa1132d706f3b5177a90d41cfd6ba3deea9))
(br 107
(k 7 11 0x21e7a9df294aab43e488bbe1e75a06207054a4949cdbeb10ce6f90f3ac77a1adf94839b3532a90ef758429829587af41ee27529879be955687a9f30f10539bdc8b9f2df5887a9630f1f27eb7c2aea09dc37cae524cbdd52cb07f3c9fa819d632c8ea64fd7b90f182eb056bd6862974f7ea5e264fd32bde5243c759297bcbc4bdd6464f57bb044d47aca5eefd0fd4a61ecb409031966094f7ebde1ab3)
(br 111
(k 7 9 0x4b9ef13096aa52ee30bd4841be4af95292175c1c435ee8390944ceefb0fd3dd2154a1a1c658ced057c8b12a438d52a58bb2c779d63acfb3bcce32c435db1312949612fb1d64a50d89d5cee4fd0d0ef94a1a833ee0e14a58bbd0714acb1d64091e86c4e2ebb)
(k 7 10 0x2863ae22e332c47872a94f565c1c8c91997a3612954ab4282f524502b307cab4b3848fd167297a9fc1dd175881862ef55484c90aa515242bd5668f65bdc7b885888cd3dcbd1d71716243d9a7bca55a46c9ba2eeb0eb8dbdd1e3d471ab4869c7114b84352f1110d4187d4352f07092a86264452a20e92994952367d58a3d76ef)))))
(br 55
(br 89
(br 107
(k 7 12 0x24e7312ec718e4a5d6991294d8c7458c740c5488b21479408e6eb4cc9425e956392143c90a4b0377882cdc9792f39ca5d6c11f24de06cb10d4b8e64a61e8188b14197a5c9963bf441454d5a42aa482a95160e6ad0cd45cec335df29415363b49da2e94a0b5310345d35525eb274a8f508b7aafc458f53dc15331b)
(br 99
(k 7 12 0x146ad15a3bd829539c244792e549422b4c14a86911ea92845698295b29253f43bd2e508ad2a51e2b48ba0a9db052b2f39bd44a8e34952f518719de9525c779cc4a89dbbd171b4955a7eb345190a3bd1e19a82b8c9dbbe3610f3be928514682a3e4a525faa51de97882a5e7344cfa3ecfd3bd4a99)
(k 7 10 0xcb0956688bc6c51933277a89546c4dd4647c944ab041f64e0fb278d86797a65d6bf1033ad3228a40c734ac249aa5a97bd44d932256aeeb608a11829b1d687a3c81a664a2c521334990ce66cdc26495b4a8a53c3999b5b54e823ac58bd4cdabc5e36ef)))
(br 93
(k 7 10 0x8f92aa5d6bf099c4d52589178d8b160bbc77848c4ca9478fb7e8fb51b1c5453f47882a0c829fb134888f7584ace7093ac3e8c748c4d4210d89a0a774d87e9df29117779cc89b1d4a49ca91057c891869dc51d3f7db1d46df)
(br 95
(br 81
(k 7 14 0x93b8cf70754167e9ba76c72066fa6c86820a9dcdd2771c0caa84b6832f495073aa0ac77a931236839be212c792ceca4c15f24148dc0c46e62f920ec7266a79316fc35ee9126e11a4ca1ac726283a3e86be5be31d2f18e86b7c2664e4952f63bd5c6cd1ee49c8da4b371419fc1cf754892cde06eb)
(k 6 10 0xe313a830eb6fa2c779d61f2cb6fa069b1960514e8df71b343f53ad745ab446dde6b88d9be8b1474fdbe839ee837587ba4423deef5658eb37c75997371be65c1c998a3c35be81b5d36a9))
(br 99
(k 7 10 0x528e64bab43f4df1be732262027db7d9ae356a2c898a120a7a8a0ca50552a3e0e3f4df14a66c1c7ba7ef57d87d893bedc691107524ea20e8f50897b8d073ed2af5609091ea66c1d131f208da0cbdeae31ea4a53b528df12b3b66bed5aa3)
(br 101
(k 7 10 0xf95892a73236a916282c0c3e5623f552df10f3dc7cb7d6243c89b7c29439bd5138bbdd528f0f9394435036ba2620a4cd4ce6f754835d2a730f54ab8d5a97023d4a489dc294f5a7c0dee2c44892952aa5bea3)
(k 6 9 0x1031c64b60ef91168187da0e71cedf2ad1073dd05479073acfb3de5286aa4435623354f43552304eb37d060fb94c8460a544aac456932a9398ad1051e6aec13f4265df1b082a77254ea3686b7e06d7))))))
(br 61
(br 95
(br 81
(k 6 9 0x49ccd1092664ef51316384961293be522434c710d63bf486a0ef966b7c6390d04d309be81212c748bdc38d1ba3a4e7b8ed20adf1eea92527722e421171b2cea1a3e8138d7aeb)
(br 89
(k 6 11 0x132670997ac3c9d932c71094a8f9489332721e25222ced42676952369b23a84a658eef129458952663624476a5484a658ed718e4589529e8b10d6b94f7aa663623c911ea4d442d05ae48a65faf7)
(k 7 11 0x77bac6fb8c35cfe6f92e9b1c6478f7609763bcf7459da38c71ced056fa5423dd63ad270d29731dc6ad20e245be3e489bdc7bbd59620e132c78dbbc4a4ce4b98edf4d81de4a1ddbe83d446fa2c3be0f1b12983a36f775891082b7e02cd12731e4a49d1b4cbd428f2537cee4bbadc6a9)))
(br 99
(br 89
(br 76
(k 6 10 0x1f64251b6bc7c26e62222d712d88a37314252a424ad7bbbc7d93b3b52a4960a425317bc3c236ef4d9274ed4a256f73be124c50d125a8a1298bb4a5bbdaf2f)
(k 7 14 0x47ca5c448fbf40a590a12ef12b0f399363bd1f12b0f6bd0c2449b0bb48d061211ef535ddb2f08f568a348860bd4399370935d2b7112f7a90935dee11e88a946ba1295246496969b7790f26d277dca447c9289576bbe9612b0912a97bb61e28d1121e8fbf5f73b11e8f8fd29325878a2c24305ea6bbb65f05))
(br 81
(k 4 6 0xe307da55221c6993ed4b1f1c67d936df)
(br 93
(k 3 5 0x10709dc452aef11ea9)
(k 7 12 0x4bd1ee320e4461e25aa5c45de222ef97a6c6f882a94f54788f066cb52183a36ef292718cd929fb0f1fa25d0348dde71cbc779f64ac77cc60625f31719294753186b7d36a903bd9a2b30f3bce7094b8f710923ce63d5c66bc3c3d43de8709399ae3ed9aef4588f2969192a3ed9aef12590862121769f743133114a898a659b0f12e99898bb4473be067184ca3484c4466984e6424bd1de9991cbd36ad))))
(br 107
(k 7 12 0x424ed4eab458a3c23694932955690320694881d3d2f43cdf82a04399f6769be955891b0734aab57a9b0fe2660610d4a582ef4bdee0ef53cff4b09913267978fe0bdbad3c33a65df238d892931849da4cc6c4a9324452577ca61eb3)
(k 7 12 0xcb11e2b486aed9707021e7356a5c588fb548fb59a3d96f70ce30494ab43d513a59434bce68f7b888a54a12cd0720e7722644cee1532d83a3c478a59497a975dbbc26d621dcf70e352a5c7ea6d52434e313626ceeb11d6899f6839c6204e31c6a523e839c6eb3baf5463ac3e89da55134152275a845e88f4888f75aa44342f626eb3ba8c8d8ef94a9576df))))
(br 94
(br 81
(k 6 10 0xf71c647df61f6a556898bed2f4db1c7b93641cf7494a39ee4966f0920e92bb5d6bf10711e86c4cf907784bec8e9458cbdd2220e71be43bbed4a47cbf41c5fb8dd6df)
(k 7 11 0x3fa1f2110f3bce640d4a950e31f6df14a71a2637daead45876cc5091821db2f56c84769de988ef84a54266971ca96d2ddf134db1c15aeb418ed20e8dbbceb4dafc11f13778479db133adbe0fb4a906df52aec478951ee5da3c4bd324455a25b1312d3ac2582977782b52eef3dc4b91525d32eb5f876a547ba2c3dcef4ab047792f2fdd67ba65aeb3))
(br 76
(br 89
(k 7 12 0x4fc7a9d72f21a7ea124894a12f61123494c5ea4c5373d5d68f18288a36194ad296f57b883759110e5849d67acbd2eef1f626e5e1dc978f88b1cc89a6ddec707b98e771d67a9ce5e25aeb3dc88c0d4b14b45c6dded704bbd5c640cc71ea84a0697779131097ea444a5fa8dbd5ee3ddae4a51b123250ef3ac44a38a327e7725297979014566f651ea514f545682768a4a464a5d3ddd6bf)
(k 7 11 0x38c43cef568cd54b5c3dd52cb03ed4a3ed9a899aead4581de734a8ef66ab412b0d77aa53626c4daa546c7152658951c62753f3ddd6a9419032a2ed09596898bd636ef1238dbad3626ccd0f7489377589b4087a9d7373dd2b031ee4d99a27ee3122f77a894cfd1b3ddd6a919a4db1d46bf))
(br 139
(br 89
(k 7 12 0x7bbd4cd3acd70f77a8f775a3c3b582910d741838d827ebd52ea11227592f46c4b9210c4fe414047156898893d766a96bd47dc558235d96951ae0fa750d73acf53f8f73d52e9560897a5d963dcfd08e9d6c52c27ebd5eea90914244b87af57b9d69547a046b87f0fe55d1b77a2d5a65848bdd1ea5)
(k 7 10 0x6f8e6ad07344c6691352b8d5a8b0d729552039cbd0f7aab41ee7e9f552a54bb2c6f95a07ba3c977aaa596bf14f4a9ea1be95488ef12b50e12df3984b91eef37c9189883bbd9a0fe41bbc898eb41b7c75a268f0cb7a88f89afd523bccb0ee2551341b7d4abb))
(br 148
(br 82
(k 6 9 0x8b56b5ccb0fb282abbbd161f648c7377ab5361ee7d9bead51b1c28d8e778fd106ef6faec3dc51bed8e22c309fc54a3dde1fc7ea2daeb3)
(br 70
(k 6 9 0x3d4d74599635c7d9dec74dab420c7ab2d524dafc639136f8df41cc1778f51beeb54aec4257e2a5be37c4dbed8ea3)
(k 7 11 0x6384dc24f577a842557e2fc9b63a8c5f9ae4586ba2c7aa8c7da6d8e19a8b2fcd71ae9b77ab41ee77c252e35cef4d860bbc389827d1ee0e2c177c247b98efb4a8849eaf70fe4b982ef0837bb5d42b3026d8efb19a37e12ef5d84db1c758ef3ad36bf1078990775aec7bb2c669d6df548f7136c7152df09b7a9d6bf519251d67d8eb7ba8c2123ea55eecb2127db047b8a16bbf56681)))
(br 184
(k 7 10 0x1076383b65b07305de44ceb6faec47d8e244cd3adbe1d6ed10744d4f669d6df5fa8c7b8a36f9ae35ceb3e57e778668df6ba2c262df3ed9aa320e9f8cd77a6d8ead0ed759093b4489fafb47d8e23647bd4cd3ac425827ea45ee1133ad2b110958484a92f2d7ab04758e64b99aad778a1b1d1b2447ba84889968da55aeb3)
(k 7 11 0x11f3ed8e6fa8c335f222cef6b8df12e6fbe5960e6899331bf436ba2c425be7da8c9fa5e3edde9b63ab4658eb4193613f53dbecd20663bd4eb51afc5f91b295de44ceb1d6a3295be28477a6c7da8d8ebb1d62fc504fa7da3dee4dc9525c9b92ead0f544e5a759ee8f7783ddfa659fc8b435ae3f4444c177a2c47eae48c979792f47cefa18979fc24a5bed8eb3)))))))))))
(br 139
(br 85
(br 111
(br 113
(br 117
(k 5 8 0x47ca912b1913d4849ea55df0911e54889099a453e19a48ccd628ea3e3305)
(k 7 11 0xf92547c9c52712b19276a1a7aa084fa168a5052aef0bf38825d8dee13ba2bddde2629e9c4ad90eb1c644a847994852568aef84945475090bf4f64af93de4e9113d4a895809014b53d25a1d6b29ea1df23e60a131a9a82ef4151d23e2867a49e62f90fe29b3154c05eea504c8e33549e1a1528f282958c8a113ead1c51949c514e20e345ba895a6aa602cd))
(br 119
(k 7 10 0x127294af0a15794afd17e4ac24514af35d1d868a2a444789d56e8aaf2427ba95f215a5f9414ad3443a424a57f4508f35d0a528a1d05534acf6131b2629ea4254ca9cf52aeb127564952fe1a28aaf24a4ab5c2b50e2b5eea57c820c891968aaf295fb23)
(br 126
(k 6 9 0x1093349387bcae128315e8f2462a454a464e145245f323848992448fc0d9abf10d7b8a95294510544a7c9994541aa55e2446d27c7ba0a8184b2c10aa99984fd0d0e2760ad7)
(br 124
(k 6 11 0x82a0cbf23c5fa0a4c4245973d84898afc8f66931495396b9c44f5060cda1c6d1e07bcf506a52bd9620e561c4478e2af0874a94538b357e24299dd52d10d4f6ea20e4b236baa4958a1c6d235f9af27)
(k 7 10 0x2322fd52af121a1a4e8cb5d031064797e2569f4744f92b3d38a4e48d1d8cc244660a40e3e24a9e8938cc15aeeb10610e83818839588ea1291152af0a980a629191926b3181b357e0918690d4ac9c99a071908ea0d5e52aa596f7)))))
(br 101
(br 123
(br 87
(k 6 9 0x2c45284391ea12268962be423c489564e21a47a4632244a0a85fa2829d11d4191ea162b948992228486cec295059da3a7ad4c22837cf6767a9398eccd06a9)
(k 7 11 0x2a63a849ea731c681a1c4bc4c8c9522958b4f0fd1527ea5d2213989b142062659bf50f1f12e429521b48c9fa62a150e38c8c8f97ea1421602a95287aa3a38c9c254e571c64598d2589f2fd23a434f9474ca8c9c60866f7aaa5228f127429522769d2544c52af53982c24f7284744c8f4092b190dafd08e9ea7e93d063793139aa522bf))
(k 6 8 0xfd44be435e361531b57bec4894a89a4ee318a21e3e10e58a0af512593a12a5a453e21493a1c7a9cc938fd8a8fd0fd39b96668fa457f03))
(br 141
(br 119
(k 7 10 0x8f35c2127a9fd668715e6b9ea0ca7aa3cadbaac435d0a14a7f35d5b2111d849273d5097e9452b5f223b0994afc3b41cdae75c45f635c6b9cc428fe56d0c42976930fe53d0a264a50ae9539ace121ea57a243d509a198abf1225295339acc39b5dfb3d10d18a86abcf55f88ea44a53aca4bd566f7)
(k 7 10 0x7f3f48e99a7a893bd69eb30917aafc3d60a206599bcaf66bec7da9e57893c3447cc423e1a62abc93952505facd2023f5275994f47a62f55fbdc5988f18a54abdf6eb0be37866a2d1e2248f5785f2bc99a3dd6d7))
(br 71
(br 113
(k 6 10 0xa5202cd1ea8992f331f27a99a2c5133352f270b16090943927444fb11660bd42565a84bbd224959abb25a2c58227b1184925213114fbac24ef51de21632871ca778f5514e58ca4582f7)
(k 7 9 0x1165799a48bf418b3349df222dfad711fa591652d5e122fd7b849c9344abc22dfa84a4576ef1ee19a15e26fd24e54c54d05faaf6b82c64eaf5dbec7b8f51df09109778758cbdc2c49f8cc15824f54552d411528999afb23a4fc164a2c49f4244fbec12b3d84bbe22eb))
(br 51
(k 7 12 0x8e8fd226ad7c913226c10b329d9a89bf5ea16689b048fa26fd7b911304529ea1fd9aad226282ad66850d05eafd7db1c3f81fd5a3ec3dd82f59391f8cacd3e284c557bac7a8eb3e6223ec2163eeb5693f2bc56673137eb5c4899a334fe0de3f8f59aa32c17b8eb19a75c4440dea3acf59aab53ee3)
(br 161
(k 7 10 0x2b476a7421c529fd5b0917e12648afdeac1056b34fe4f8993055efb07dcfd1610ead3ed8e2655ed712e93a0619aad304fe3e41fc8b5688b1fd82f55f87a99a99071458fead4fb8c2aefd5790915e5f9622bc9789bf428afd57963849097ab057609d1c709429323d5827f0bf7e9322fd82731c63995e3f4429122fd22c15d94e4eef)
(br 41
(k 7 11 0x57beceb1d657bbc3e5c67d8af759273ac315765053d75c247595ea08af4fa65df110c77d9ee3ae323eceb38cf793884bacf777ab42fd1338dee758fb3ace39382457e71bdceb8c8f51d6899c638e3e3ad67090b13ddc622c972bc48aee270d15efb77b0482a26668af15e3ed0f1f0918ca7a2463e22c8524626bf7b88b2bc24d5efb6b8c51ef230bb57a4e7bbec3de1a6b8833144b95e895dc4ddefd)
(k 5 8 0x47c598b15057f137ebdc59bac1ef4119a9f4c9271fd5ae3))))))))
(br 101
(br 79
(br 113
(k 7 11 0xbf2c4f912d5d9be43e022c472c7606a50955d82554abb8c843be58b091162a4569529717e2a5628b8781ad2e21d16bf2c6061ca33a1e1bc67a792c466ea8a9ca96a133b1310e33581a1d76f52223d4829037aac482aee6a29484a44479098fa54489164eac6322c507162f508323c7d58c1552eb)
(br 78
(k 6 11 0x246a19ae7a82abc9d85393ac42950981b948390981bb441a1e106af93882b5e06fb1be47e062b5253ed05939114683592aad20aaf20a81ac6322071941552eb)
(k 7 10 0x7ebed1d2323964e37dfb090b12ce06f504f22e066fb5c3048b8c919599523ed091f682a128cd4d76eb10f2edf62126bbf422686f96f88cac41ea8d2131949aec72aa4939098cacdd68f17618b4b0c584ccd5e2ec1de8a1de4eaf7d893a4487142235f27eabdbe2667dabc4692254b7daf0d)))
(br 73
(br 111
(k 7 10 0x75a847ea948488cc25da4d6022870944ca57b90935ca57c852c4c50c2444d164eb5dfaad1374f46b89d47c660a119759af0576913227197b8d77c87d23c508fa40c4dfab10657e9ee26247be423e26fd5292d14189bf5ae24258c15d6a9)
(br 95
(k 5 7 0x1fa971eabb08d39839bd61ee3119234fd7a8718fd39bd55a0e3458fd39bd562f7)
(br 107
(k 6 7 0x599522a43797840ac4a947bac758c57c87eaccf243446bacf518a4b552f94a8f915239bd44666e94bad630f)
(k 7 11 0x7e98a3ad520c582bae1e9713338d2e2a454b8c1527319deafb8d93b3d4162737ab8e1ea70e222dfa1fa46d2d4e3d5523f48d2a52e16252c6439952a70ad3891a54a5e5e464fd11a8c8f97eab44e4ca718e6b12a4de3ac75ca459c34e310d9d8f5408972a5c64053115ab139a9e1e464b11ea14ef59a8a78c8f57eb044c51958887c65d609e294c23f4e6b17aaa51ef7))))
(br 67
(br 87
(br 89
(k 6 9 0x2458a7ac6c29e5e31683270a528469a9850954c5978f5294a1142fd316827cbdca091138847a46321f684a458aeb)
(k 7 10 0xfd6f9f7231f67bc4c50d13435fa4650d14e29ce74311a9aa1b137b919234c575851637232725dc4c9d8fda99cdf68b1391249c9568a7a8f746c6fc8d137e8a29430d2268f62be47e8b9c3490a529c8318a739469f3137b88d3149c8e689bdc90a83277d84e91f191424eb147d945455ea83a35d6e5))
(br 89
(k 5 6 0x1fa93c0c19d1975b5c94a3618a97978eb1fa4358a978f8670ea7c9cd1ef7)
(k 7 12 0x1cc9d7b8a1a268b255be276063e4608df45a35c6ad1d638c4e922631f25252a730391252a837b8eb13b193dcfd3e4e36fac47191f12e45b8e0647ce312a7e9f271c25be38d2713b0337d62bf081bd57e414f96f87e9f2df52aec202e3939163ec8488d7a90193b8d7618abfa3d1f50c8c895a19cc4e5272d8a1c64e645b8dee246fd0bb46cbc5d85b4ec7c234fd4584e96c7393afe06a7)))
(br 55
(br 87
(k 7 12 0x22699a4499a341f6a9599214e6264e4fd99a2c2a4b34b90618b131f6b3132654587b9075311935dfa7aa0f331ee7a8fba29cb1346ca435d521aea9318415528b59c6c4b8a93948b1628350880aa5321ef531fa7bccd134893b1f60c7457bd4c8397e58939233454edef33161a28b19cc4d1b0d0b33ec97224999622a73b0fb457ba85fa0f732a2c7ba0d520fb5d90d285ef531ee3d60e6bccd1a73)
(br 83
(k 6 10 0x2fdcb0320646463a29ca4cd0362bdc819c63f63638dca40ce31cdeea512a40d2240d8a27639ccdfb0926646d0f7d8730e7337b85dcd5197185f2327e9ce06f50f92ce1e0e75346e06d7)
(k 7 11 0xeb2268b2a438d1345a943d5161ea8b568f71eef52067b894a36f77aa2d52bf0548fd7ca2e1e818a975acc598235193992295588116f78c889b7dfab15288db5ceb08b4b626237534cdf275b7c99aa64c45867b3b52839d4d337a8f5465d64b4629538cce626f754a3c528469cc3d51ae3568eb59829626df1167a9cb0310d89bdc7bbad5297)))
(br 87
(br 70
(k 6 10 0xb144c17ee5a5a37070a545458d15fa46d457cb7c2c5eaeb0515fb2b3d5192764ae8a9cc36a64e43e939869dc5cd3d466728f898a2a024a4a2d661b2b0a5515fa80cf490a1abf28b193d686f7)
(k 7 11 0x777bc9ca907bd047b9d6b14ea0c20c425d63de1a77328ed162f73953a910b17e9f2162fd3e4ae0d65498a6515dd64351307aca682514f558d0c4acf512254996ce538995fd4dee44c2a5d66fd4dae8b089a86a9bf4f96f913415d650c2c34b2fe2654d41a1d648994150dea29633737b8ed3ac3ba32f70a49f552f514a7ebe5628f))
(br 71
(k 7 12 0x879c64ec3487d8eb05eea7089bf5be4ed137b882a32f775aa487a4e21454dea75aa424f093d5193494b43e3a3f5f2917bacc0faf77aafc7a8c193887bd5c646d0f6b852a26fd13b529aef96f8329274aa4444cee71a32a512a29516488a5c653152494a63434ed52f57b90520b3d1ef1938c54bd5d6b1)
(k 6 9 0xef0f07752b7c40c54bddea1eea942438e1e12d71aa5eef545afc7b8398f571c9c4a8e37abdd7e4753b0f571c9c7b8fd50df21c67aa2c3d5c691589cc7c96245b5e1ea7)))))))
(br 93
(br 111
(br 79
(k 6 9 0x28b093ad022561b2b1096390986c1c12b09212eb40884bad1e2be1aef1317ca023e480a963a214a52542850a5292af918a4abbe12152254918cc143bd424ac25d6e3)
(br 82
(k 6 8 0x10707106f90ee41bf4174957c9fa24c49a84848f289a0e521cc898dbbc41480a54fe20aeb4190510550be493a6b01379054245490b0104941be50ee3)
(k 7 11 0x1d68f1f2898e375a54116fd43849c3483a26ed10d23e4e4acbf10ee398be447a1afd488c523ce311e71c15d6a91c6498a98fd49c4cfa3bc82b8c7ec4c89a4d2241483a4dd6a11f23e8bf10d5fd151a17e41dda778832fdf30d4884350707106ef0717787c9de913061abf4984bcb17e9f32b21b1350854c4c22244c4cb1778f95e87154a4d1eaf)))
(br 113
(k 7 11 0x1d69721c25a9ea56121f4fb75a7c528a12958e5f852c1d2e3bc77a84de2fc97294a9438829f6eb13380b349895f3bcc59ec248e87d3edd6464ef6693d84c1d3e850a7468a12c5de928b11014451aa725a41dca3d636a9438fb19a1528ca442a4fab17a8a975c943edd684c453e8f1de43843bd52e0877aa5d6224237bbd421de9117ef508f7aa1d4ec1)
(br 117
(k 6 11 0x15e284c54bc1c5095e3bc4abec3ed0a4aacc1ddf63bc8292b1959a053ec10a9046b94a9898a97da4d5e3d50924dde212ef0cd2c4958c8f577acc4952659bed3e2a49f1425889ca0cfbb0a4e0e8f)
(br 119
(br 71
(k 6 9 0x8dc248dbd47aac42c4a199966cd0a12c5fb1307d1624aa4483b347aa0e7399a7c1cd2a236952c5ea1f62609ca5a8988c4c3d51a3eac55e1422bd62fd0b17ac6d9a93)
(k 7 11 0x424af12227e1266c3449c6c5487719a6f508b309186c4c634b82355ebf142cd11b6690d57ac526424f54f8cd0cd7d9cc2c667290a597962112a724d9b1b33bf4336c62fe1210784a8439942a5948911facd408509ac952fe368516221a2cca739a56127a850a1a8d21ab15785f9630d14309236f537895095848287334ac24fba29cc4a8b1578bf494399f69548c353ec1))
(k 6 8 0x3d43b492a82f5838b32fe368508941d4a28433d05eafd13e1fc878d89f3360e44c19c8b5088d53b35fa44ccd152870737aa7d1efb)))))
(br 89
(br 117
(br 79
(k 6 10 0x8c9de3fab47db041eb273bcabc658281122388f73ecf593882a127ba144292ac10fa918c90921319182f577a3c3ed5a4c881c4632445dee3)
(br 123
(k 7 9 0x54bd477a4c2c51e4c50971ab47d93d4c61e7783bcc649a14fe1de9957818d223ed62f510518d22a0cf47acc51f1b0953f95e264b116295479053d5271eaef0a9d5d2a48c650e4ace315e2548547c6526c1)
(k 7 11 0xad1532c5c71115a888f50e7354658223254a1c931192a50e73978993d5278db5c4798a54862a1c8d91f059cabc47a3612b3d9c87f398126bd2967a8ea1497a5ca28e398a3229497a567a73848ad10a93b051b11e979828d9742a73d8d83f92f2f849cdeaef)))
(br 113
(br 141
(k 7 10 0x14f27073848737a88f66bbc3dcc1488912654e12239ac439c14adabecd17393bdd1e6311e5f8bf3dcfe334f59a80fe5f7bbd4cd5498a4e4a91ee850ad458cecd77a4c10af93f8cd0e6f59a8f9334308859e94f515f6f55498a4bcbf0c6fb9390d3d41ce830915a42be5de87)
(k 7 12 0x7cb1c8b0cd3d61e93bec43d037a90f1f70331c958f57dbde5e9921e81887bed0366a1223c5fa1d2b93c441033dd3e2073b22d0f43116ef849271f27d8f924f017b9fcef5286393e22d5293c044ae02f70a0a1c8b23d8efb6693549d412c45492b1eefb3fcbc49e7625c7f9588745d0deaad1f68e8873dcef8484ba07190735fc9cef18e7bcac8c9de8b3edeac1))
(br 119
(br 141
(br 73
(k 6 9 0x2bc869ef1d424f50992b55f391215794a4bd3d3ddeaa9087849ea2fc87a7a723d5ee850b6214ad459393395ecd)
(k 7 11 0x9ec252a12a58b0485489fc24562668b99942c69298bd5ee8f0956083fac4cd478475ee2567a734ca9c56d16284a514a6b9ea953f8254e666a3c39a654e6f07c899a9d6ce624e6695d5e109569eaa10b15690aa53f9273e47f2bd4e1f3270fd7b8cecd1f25059a504f9a2abdf617e9ea443995e9917e4267a7aa14d614ef91f24f6122a4cd7ed051687))
(k 6 10 0x3dc3054e8795f3b1820b6fd4a5ee4355f4b0f7a1a2c7b8af25c579ee8fa594b10d23dfaf745c4c3f59a11e979fa7919c39b064e194670fd0cb3943a3d5e43486a522444fa5e55a2bf5eefb))
(br 107
(k 6 9 0x28622d8ead21e4255aed182638c181bd421a93978a0a72c789a06fd0854d52709522c87569534caa5ea54dfb1b)
(br 99
(k 7 11 0x304768ad7c92f7ecec3d52f2fd4f438bf49c6c45a0622cc108724c8fa58f950516fd8984c90afd15ec195847abcf5066bf69e264a957a4c4059a2a53598898d4dea878dbdc568484fe8dab431a3e823346690f2519a7a87ac14cd378ad3d50f1b5482bcf992a3c47b043e60a15a871f2a0a3d9b1b9384c94a571ee22c8f6685743d05fafb)
(k 5 8 0x1ac8b4ac8995715e27e134395b0423c8b898990ca9327e56fd0732a51d49d5e3f59a3f5eb1b))))))
(br 113
(br 95
(br 141
(k 6 10 0x1ea668f558a2c3bd82a70f5569010469327fabbd5521dea717a3692aad0f5568f547aa4e64247c962f545a1c1f277c24cd23a22d1a7cbd55a3d56293)
(k 7 13 0x49c0c49cf7608939ef4324e7ba3d5a23dbe73056982870ad819ee93a1893a1c93978f924e7bac47caa51e21cb11de58a4dbe5b0f74c8a760943202cd568b120dbf2b1320f9a1c24cd0f7a189fcc5013dd52f55686692e4990943cedbe6b1ea3d51e1359891ef501c461469cc87849312c5417ad0d5a2071342622404ef11d5690f40d62f56088d21c80b344059a2031343aa489ac5be8b))
(br 83
(br 96
(k 6 8 0xf725e58a2afb0e57bc747b88777a2a15d2b0911b318439cc23df62c636639387b962979f49da3e3209522e9a8dc25def5)
(k 7 14 0x16c7ca0a2c61e424cd88a2c1f2af99a12a3ebd552730e68b58c6c0e654c6dea2c59a0a9395627393bec414fb668a55ea64262f73984964e7aa027ba3c7bd0c849eeef2d927334f93d41ce8709262f79589a8f73d4f93f8cd2228f779013d552738d84760211b317ca945291b2074343c242a60277b340db1b9a91b47bd5162068b1fd2710f1fc80aa4e61fd16cd2821e4a6c6c2a4e72f98bd5f6ad))
(k 7 11 0x950fe8f52af47a99a1f6cd3186b18d2e3d4f946c469ac46bed0e08d404f739cac235ea4d6766b1eafb4f822a87848f75288713ef77a89f66d0c7b8a580913335eb3545ab43d4f70d71311acd4787c96c6f9acafc6c92a36fb438834ec2b5ea6b0f7495eafb4f89941cdf08f668494c28f7ac6d26a9)))
(br 117
(k 7 11 0xc115a5895224cfba9a3c609194255a9d0ad304a648c3168b13415be0c6d70c6ef8d854e6f052c4f712e7ba73134784f888a7dbe9d1ca09b39548b111a5897482ce4f731a3d0615aef35c6095afb0c59c93244c84b5cef0a931673076f87dce4f7569944455a9d0da3de820d24694b3d889622228920e7dce4f718a3051a4f20eb17287bd0420e6f99672b154a3d26af)
(br 125
(br 99
(k 7 10 0x35dfa839253f4f77aaa47e9311cc877aab4225ae305eaa709541582838f72b482b05ea9f1fa838f50e2495524451aad088c7cf746bf50e0358fead908f57bd0c90c1d3eaf0d75689199a89ab66a11a14cfead052ab6423d5ee9f12122af535d130fecd5698e861417a89c8e6876ba2611337d059aad1ee8a8f73994166abdfa8b)
(k 7 10 0x3043053b0318281a9c7e93eaf18221f43153234c71b5691e57818e873f18256c0d3e8b0c12b53e338c123c7ca52678789f99c83982812760615a47c542a4cd7e8469632943454a3e2b3f252868c28a8e62a59a58c3d5e93))
(k 7 10 0x9d94360a3644c286738494313a6b66ab5be4ec812269d1eb1b1fa2630944dda4c5137bb7d16bf035b7e6e2fc3f55af94e85693abf15a7aa7c6713a4fb7c6090e3f57f1b45b5c50d7e8988537cd641cdf305ae20c1bea935c1c4f9bed7182a72fe762fe36c7))))))))
(br 145
(br 85
(br 111
(br 119
(k 6 10 0x48a9cc73de3b0308fabe32fd0a5438a5908529af3d14b2144822e42a553849d228ed5424e917ccc57e25aa535c7dbad2b1106541ab24a8e33e57e8e919565210992468ebf5792125a54a55af0d)
(br 126
(k 6 8 0xa11f31f0c708b9ba9c86afc3e481a8c7d9b030a7639524dcf75789faa4c74364e20ac714650c361240ca931c5498ea108363ab4638a145a9d9afb)
(br 125
(br 84
(k 5 8 0x12acd09ca1d2a51cc73dd274185319ae350c143e59a24a32a4283255af0d)
(k 7 12 0xad15a7324441606908ad7cb3482a6e90bac4559a75890a7c66b1cf9849290a3254cd63c25051ae51612f908766c34e3432b2908ad668eb14e63b3438b5e2a334eb1eed729e759fc7b99a3ddae759c60a262cd86cd49f84192b55908accfd35155bbc862a4fc4fcd41129fb0c860a05091361ac89fa1c15f233420c71284958488957d661b27))
(k 7 11 0x35c86a4265921255af0913784c0c17a90d0d7e2ae870ce3fcddc66b835e332184854a1c43c6455e3e9bafe06eb10e1fccb07315e6e4364ebf8d91f4dc0fea75285fcc51f66cd418e43c7d0665898a3ecd5faa606f904194e5fbe6624ad1f8e91f4ace32fc3e6632784849ce35089f6bcdc9a91d54c7e0a26f032562fe073115e40d0f1f35e32f7))))
(br 119
(br 141
(k 6 10 0x2bc4cafc5fc9c3f6821eafd929da2a4eb7da1c7692a3b4fb908994957ec7099868571ac737db5c7e9da7dbdc488c1264c735ca235e86195274747ebd57ea7)
(k 7 13 0x1fa2fe222655f27222eb1827ebdc3f55e3f58e21c7c9fac745893bf41fc7393b061a1aeaf0832ca8b8992d98890becd27ca3ac71aeeb0529fc609cd4f2788d0c3ae26818759ef1340d5a1253edd67bc4c4858e93c34939ea75c0d8231ceb14f2740e2240c89bdca2b1c5f94e7dc9dfa7b))
(br 123
(k 7 10 0xa53d5134647d88cc4cfb638af27daea31067d880a2735213196387f718f51eb0326676c150926a29d098cd5d7ec10c735d5e262629af3323298a03415fc6c958af8996629c5154d3099b098f8af236cd273130a5a0a8b097d91311672bd4167414891f4cb346387b958917cc257efd)
(br 107
(k 7 11 0x9f98e5798a93c24aba4e4967e1f2cb57bb431c2a682589337ca8e7e31c15255426664264e22a711ae7ea34f88924e5723693d6c20d9631c9f51ccd5efb1464257e405520af47cf7112b57a212ad21325051cfdf64cc453eeb)
(br 99
(k 7 10 0xa72fc848ad53cdc7ec7c2fe4e8fbb4424cd3f89b2268928d5e2434328d3e242828a1ab59a7f0ad84a7c438fe3b9060aaa314689bf512af938af3344392a2ee2615a693e59b4309b828bb21c9b66c6c578572ecafa08bb2bdf22bd094fa8e7e414fd0cd44e724e5524249f7ea8e3efb)
(k 7 10 0x5290f031f254872a1a7727e4e13d418ee44512bd75abc769ca849ea8f8910fe1fd4ef593927719014242bc0c828e584d0c45a124255a40d825904ac254640d32c51034c8c176c9c848419472581c7dd6bf))))))
(br 79
(br 113
(br 111
(k 6 11 0xef3dc96a3a3be221354fcf7318e73b82a94829decd0f710e3dd2139bed5a21c4298b2112af9415770922a12a56c861226a87119ab9de0aeb)
(k 7 12 0x31d0f3ac8798e475ee20a8a9add72f0fb638cd3be1e424849debf75c44405097585299a84c043d93645bd4eb87901071234e7097b901212f709b0f739d0e12fb63ab426e1e19a7b3edee424cd4ecfb23a8499a9b6391d3347ca43095dc1c5d8a542422e6af5879054249293284c3dd6cb))
(br 99
(k 7 13 0x12b0a57cc1c4ed06334ed5d9112232f41c84a6283bb5370313f4d92747c9c9097ebdcf64249f95b1509b6095a5da54b7a2a35c50912af26d821cc84cfd2756c84f7a191512b0909529425506ad848896bc8429c15be2f493c147ba0ad712b0920a90921416669b20a84aee0e1c46b95f4f11a6ba13070bb83a54529ae49d1557a243987926aa2a2a715792714d4a1c4731ed156bab546fb)
(br 134
(k 7 11 0x4257e24ebf7689942428cbb84be493bb60e1dc1cb4993c1df6cb20611551cfc314a951ccc1fe0e658a951c0c609616594983c9df6d71f6244cd0fd3064e731fa609fc4cabd66ef095a9d162bcf93f596242608c55ec245e952d71094465e142571426bac9338284550e82a8642af7d844a9c7e9dc415f27ec1c49d5e41cfd49c95142488e2c584bed76df)
(br 78
(k 7 10 0x316126690751b7cd70af888af828f741612304df212416c3071093590941501b0a8daefb23e778ad548c11da84916ad1da84a8d7e15b0918305125848a33060b616b884a0afb3bc9aa1282b5dbeeb0ed3960e12776c24d78192115e425af331218487b29e0b271aedf12731612415af037d843d27888df8cc0c5f9279a94b010df35e330924e1547f6b9251af19ab8d795c15d6cb)
(br 64
(br 162
(k 5 10 0x1ae6e4263e3964ebf3ec2663e82a12eb17ef71faef1967d9d607784bed76df)
(br 169
(k 7 11 0x1eebf2eceb146d71ae838f535df675b2c84b7c669ae3ecdf758b332dea1be72aee134d1de40cfb6b9d63eceb14f036587dc55096fa1c6b90965845997032068aa02eb5f90f1faf759a647b84c946bf759093d4fb1470717693bad961f7031f6f7182eb6b8bb1aeeb1ae84bedbf05)
(k 6 8 0xc13f4fb37c6ba6c1be6b3edaea31de1ae669acfb7bacc4864e147277d909212d76f826eaa26e4b09035c15f2d724a45bd606cb)))
(k 7 9 0x2ae8b26c21266cad16df35c415091fa84cadeeb30f71fa62a9c5783bb14ad84a8dbe1224a91556a8daefb03ec9dd61fabf7b87ec0dde4acbb3ac4862a1fcbb14aa7828bb4dc9595aa70fd56a56f784bedbf45))))))
(br 67
(br 111
(br 93
(k 7 11 0x44c15552e30775ec2475a2631e128384a92246a9ca32a61aed084a9cb14a862a944268aa308d84a9d7a38d52234a52a58e11b09122af11aa3262a986bec2958e122a7212a32a61afd1f64461a41c244ca468a29252aa784848c355e0897da0f1b31c93a0a8490983b8d4af9)
(br 81
(k 6 9 0x2f50d21afd1525ebdc20e3e839af0321a3f6067cb2c6ba1235c4ec7e06eb1f214ebd10956c0cf9a28f72a4a091abd948bd2a44fcee44a0ea7868a935c8a95c234fd3e55a54c7d8efb)
(k 7 12 0x3f49899aef2324261a3be62bf113425152128a9fd5a27486aa43b884b14ca4255a8b538ef1f2779cc779457ca745154f0d0d64fd4e415097ba2d5efb1318189d207095691913b0554889c14fb3bd5eeb21211654c84bd435f620e22e36a5425f24450d77855e6a90aa5091278dbbcf95f8f911556bed8ee31f6718fb458459f6425faa7116af8690946c8b2fc86abdf22c47d91a9aa327ea9e06cb)))
(br 119
(br 89
(br 141
(k 7 14 0xfd3e5112f4a51fa7ca6cad90d445c67b1fa7c9ca9ea228b21a949034366288a645bcf78ca224ec4cc9c30942cd7ed044f6c23d6ca4c4505facd2c29ebd6de71c940f2a58890d3f4f51eb0360893bf440cfd3995ef54ca9c7aa7aed2623e64e3f59afb)
(k 6 10 0x10d1f67321e8693f88a2c769f640d8213186c3c52c0e4a21e8b21b037ea227b2221da9d9ee1e31d0f1830d15e63c469618f131827ec34a5c4517431f67b90d4449b6389b28a1e4e586bee072f))
(k 7 12 0x40c184998187f7dc6c1119fc6e06274c10993061a305eb0f3dc4454a669eb1b71a9c22666bed5a2f40cf1146df6ad07b92a5e7e8711f553184fb8daa536c718e16253c6ca08675894e9b819271170f1eb1b71898c3d03445d6bf0fd3dd063d4fb445d6af))
(br 99
(br 125
(k 7 10 0x4daa449cf6b31664d9aead2222edfa2a2a1c44fd20b1b3fd3c598bd2a5467b89b282224a2a6df2a35d854a6cbb2ccff3f13915a88a34a911afd51c7c3dd5a1eefd1eead41927202fd0a9a7c6d6624f5b1fb1f0fd9cbdd46af)
(k 6 10 0x51c4c8fbb46b8fd3e88fa8cad26e92a6e122fcb305dcbe629b76c0c2131321276b5d461ae993b48c9fb0915e76c6c8c8fe3350944dfa8b59bdc13284c3d36459764c527426367b91112584ab5f2e3))
(br 107
(k 7 10 0x5ea06ad236a929c26a7f81b2c1527f7da1e2051b19683be43fbee063ec40c0c429033faf4568fb8daa5d69b13f7d88f96281819033b49fbec40e6ead206a77c9371f7294340fe53bee7f1b54a8c7690d07d424fe539db1b8794f07f65be6064bc3f9ec87c6deeb3)
(br 95
(k 7 11 0x24e7f1caaf21abb26e9389ba1b27394f98483e9da45ac43197645a9deb030731437aa2e1e494434e53e52b0926484887cd454b94f97aa2e36424a919660a9d76e318240d96889014148fc0d3209fc6d53012229789d65c0e822a454c1456953039285e953052ae274a0aa64a26e5e4dc9ba3e9d65c0dda12a5e93781ab612eb)
(k 7 10 0x24e7ac0c868a32edf225e254f93fc247ebd607070e63e636212f95d91b09560aec9abd61ee316639494a3686ace4e49cf921a49d3ae5839292128095222297997091394554665bedcb1f75abc3963e304ad898bd394a97d89915245ab4c1132849f6458809eafb8dacdc6f7))))))
(br 99
(br 125
(k 7 11 0x15ce3066ab4a94d8939ae49d0766d7d4e12327599fca89fa2cc2fa8d4b1f21a8891b09553b5ca5909ee3f50d66bbc1ae52c8449d4a6bc1482b354e294a951b7c14b1177a4e24f55839071fb1f0892b4ae13a5553c9d462227ec7c53c9e0a089519fa4550156c9cb7a4e3f95199c1d9a13983bf50126a549fb05286505457ec25eeaf)
(br 113
(k 6 9 0x7c9ee82acc44499598df12a73538f756c245993a14f275695220a80a9cb37b859c35decd053af5f282884acdee4bc9ac3c7ba12939fe02a520a4165e4bc98a130f8090743486b35de9b)
(k 7 11 0x6bbdc76822d4a48c44489114a8952fd330d1115288b66bf5de415311da3bd331d28253b34769054cb5c294cd15a4c9ce86202a1a56997ec25eeb30f948886c1cf95488d2554e20aa73f54abb20e8f9ae23ea3294a75d8ed212779da951ee779da911ee222793ddde995992512f98d3c92b5c4beab0729e958f287a0eed14a13b3ec6460c3498c452a2cca73c9253f51b66bbd3703)))
(br 107
(br 134
(k 6 9 0x7d994953fa6c8187f37df6a70f96596346d277dabc1fc9125457a65deb32126f8b312789afdda37d031024a8af3bc9df6a3)
(k 7 10 0x75a069b0feb30c132cfe6fa9c82966415f230606a31d626ca37c86fa9e0640dde40d0f2067ca8c7c9de1f70581a9c415f2afa9a743ed363b4fb518652127da6d7a26e06175819f69b779033b45393276bdc4c44c92b397a94f81a22ef59c6c3ad363ed4e3ed462bc2655eeb032abdd69b5e8f50ed4252a4cbdd661117dabc9b2cddf29))
(br 111
(br 83
(k 6 10 0x2ec9d18a7e8f77da2c4e8bd4c8a320e7caece318afb4a9cc3e5763e5962f48b2a4ef7dabc7c9962229d81862abea3a2c9d7d88287f5ebe4ef71a9422e062a4ef2c5f63dc86bbdc6cd)
(k 7 11 0x3ac3ddc675aa41dd073f484be4eb508fd21a8d9c6913ad521dcfd1c6f952aec839f60fb93c347d93aa523e7dbacee3e4f70ee84bad7ea30fb7b8f73f482bed520caeb3dc93bed7a46c9d7c8771f27ec1cfb868f73addeaf))
(br 95
(k 7 12 0x7aca45d8a957c344355e1332759bbc4088b8d90912a488ef4cb04459224cbf449dfb1b59bdc54925425ca7784a61e8faf425ea384b94ef3389928c2655f293b9333b49993851b051b7bbac5d8ef3dd1649cf722c7bc25663d47ba4f095687d494878ad7ba2d523347baa445acd323dc7b9f277bd47a9ee77b354ee3)
(br 87
(k 7 11 0xb307772a74292a2d84ef0d938395425651a4c8992a4cb0d04f729529d83b2c284a5a36995387ea1a88a26999383f5163d5332923a7a9224cc6deeef136659293b8772763e7785e95277c6c54a75eeeb)
(k 7 10 0x19a7abeced4243b4fb7b89193bbc14b0310d276065dc1d0f65845c6c8183e8f739a6636f5335de1fc7aa123345997aa597bdc52a122cd05669ee152517ac3c3064e294f5336360c128bd61e7bbbdc6a7)))))))))
(br 85
(br 157
(br 123
(br 142
(k 7 12 0x819ca86afc8691ee355c1230d7185393e77b8e0635c54b1cef89ce410ac57c8c572841922af23c23f4d4e48693e666f0389066f6b91e1c55e5fa6552cb1ae35ccb578c52a51e1c44291e23c6b4c916a91164cb157e264488bf98c0ca7c4ddf1b23e9ea56809019a83d9164890abf2028f54898c0ddedf)
(br 124
(k 6 9 0x43451c4c505aefd2428fb7c84a1a15262d353913d828244e35184bf63e3f45989b2c8f94e47dbe14e6fa9444abd961beaf0e247b349ac4d7e44ddf1b)
(k 7 11 0x15ecb0af65ca417ecb86c9c27df624ebf6087d952af65901152fb6fc8437c4a890a9552cba69fb1f090b7e6e3169e0952f4a937d4e3f1b113ab903436722bc578f56b9be364350344c5ea5686a07271bea9226ef3d8a9206899be8dbbe820d790c14549df131ae65c3562ed)))
(br 119
(br 136
(br 67
(k 6 10 0xc73ac71c9c3dc0ca5a7e8da068b07b81a9c9e92731cf62df1b49caac7e821cdf22430349d3f0918e75a06fb127718496cf6f51e06df)
(br 79
(k 5 7 0xdf47c6fbec122a7b7a8f0306fa45094a8df5897f27)
(br 163
(k 5 7 0x11657b5c52a9c81b1c42a2649d7f1d15e6b94eb1)
(k 7 12 0x25c732148312e57a3c4247da06a590a2618f094a97e7b0e62448523ca215e5346c8f37cea1be53a55132fcf6f904493a4a9a44aa466a44c9552889254368e6990d639a94479123952210721528c729cd74a9a435d2a18e6b0e695529ee822fcd731c45922a78e8a715ed7588fc44c89a650937d2e2867ddbc90c7d8e3ed136b85d8736fcac3d92139c6d4f5f))))
(k 7 12 0x539ae57c6cdf1f6304df24e5398e43c6e124850922690b0443c6cdf81d0410f1b848bb46e2646d13484849f693a1e067b11b868439eac137e06b123616290c6e1a46c48afc2855b21848bf16290ab44858f1b1225396290b7e071d09398ead3f416f39c85f610f2771b7e1218ead212439ae63bf62617f2724e872425f88589b1c90a9e36f9))
(br 111
(br 129
(k 6 10 0x11944495895486628ebb410e9310f3163a6ef901c5f2c74990947463a6ef935afc475360819fa6e9b7c9117ea9c59e324649b889217c84da5ca78eb8c90854937217c844bf419d2a2426763a6e22fb)
(k 7 11 0xa524f092128726e5f9ae2a4bf152d738e024263eeb1435f9056b92111fa992158c15da26ca1a3ec704d98e9337cdc8fa87277cc6c3f5358a8739389faa4c78f8b0913270874aaa499a6e4222c8f0a7a9962951d69f13f4a9c44852a1cc39ccd8e9b08963bf62223e93c144cd37110484e7374d8e393c25f2fb))
(br 107
(k 7 9 0xfd049a2e7f2511637ccc466364cdf2ed1214fc2664f118093f17a59c6e0aeb13f49e1a24e9fd0457ac62a27f137c8eb4fd278287c93e8b3ac4cd3ec709b316669babc2bc89a2d1e338f90d69f51cfe22fb)
(k 7 12 0xa910e44a7d5e719093edd71f11f1f327111338a33e443c464f0371903212426231f11d1331181a021dac14960b2775afc3794e2fe3a286bf24a8494f377c94f24a93afdda20ac114666a0a2be43251214fc44fd07cc4cce3e5473f286414cd3dc9c82a227e8829ee6644541272f951c7df6c7)))))
(br 163
(br 118
(br 129
(k 6 10 0x12744d0ef708dd3c5f20b274891f11b7dc9d0e4552146d36c7286434a1a630948582ef2562a34f17e3a439d64850922a90cc458c7536df)
(k 7 10 0x2871b119243438dc2450e4e50dae2568689b90d0e12df0d744d1f848a1966d71af131514857e2f5216bc9e0aeb0af09160aee26ef0d7959d621acb2cc75a1ad78d91b21a59b2e26f710d7b9de20b27236f5639d6153331472712599a4f1318e4fd4650d171510528315435227a88f54c6daefb))
(br 142
(br 123
(k 7 10 0x10d71ccd0311e31d5e56c4c899135f893a45c644dd6c120635c8f2fc225ca21a95a0d52af99913294d71ca44d52af4cb2c2bd9647866a64669d63155e316268b5f8429bc3157e57a2c86a3daf1b10346ce3b192b38d9a4d447aa4ef5290d9392b57895c6daedf)
(k 7 10 0x23e6fb8c638cd6fc0c849052222ce37014257e1322648b8dc050527e90c25ae4fd214242fd530114326a42cc5c638e3f036fbac122df939d61bf09958c708f92aeca0bae2621429517132c442642ad13658b7e06ef))
(br 130
(br 111
(k 6 9 0x1c62fc52b2cd78dbdc54e864d831d0dae13ed793bac58a4a26ceb998bd2a50d1d7358d8cd8f841cfc5893f351013d93f0d93bec7194e47d063ed368484dc85d703)
(k 7 13 0x4649f47d82c70445fa26d8269088a4a7ea1e3e7b09b849ea9f63bece311b0b34c8a92f4b34864b275fbac49427e4b272122157a215671b75880a871b3ac49d3ea31274fb1df6d70cd94875b04cb908fd32d0315f338c8c13f44c9f6cb938bf0ded70cd3ad7f330af3d4cd5f996265666bd3c3f8d747bee36f7))
(br 119
(k 7 10 0x2fdbf2727a4a8ad9097eeb049a94bf254e384cac849d6fb127438eb588aac26430314b579d65d8fd504a5abceb0c163c0d323ad037d85dcf4718eb5511e728f7250eb40cbb98a4b65849254d53905dcc6129cd94486127ed0448976b11d650c7b43c0d1713)
(k 7 11 0x1bf0323e2368b13e996b9be13f1f84a06eb08fc4c44e7e4acfe3f63ecd6384dc2426c8fa566aeb07ea6aa726e0626a831333da6d8e26d2acd6f84a97a42b7c46e1aa311b9f87119afd4793e46cfd6fa2c237353f5461064db7d9a89b1daefb)))))
(br 169
(br 136
(br 119
(k 7 10 0x37cbf71c9c93849d7695848b12fdbf2b13f6b8df849d6fb0f64ddbf031ae0e67ca9d2a122d7588a749d7e1f2a724e1b662df27b0943c6c31d762bcbb93a0615f2708575b5c49eaa4fd579e8c51d65a970ad2b90ec78484e48575b5c8db1df62bc1c67b4bd7c35dd626ca52458e4b8a539493c944d539226de755795d3313)
(k 7 12 0x4c453c9c5fb1c40e4e8fb8c50c1fe373f11b8991b66c7d8efb132eb24e49e1221292cfd1642484c4c2660327758c710a6391b0e27ea3d173f236316664ce6e17a66a3e7eaf7db5c4250e4d48fb1d278d9252133717e21d373138cfd81927758cd08731c10e51b1a9d9a7589ecfc999c5af3513e266cd638c721ca74aa6c6bbf5f6df))
(br 124
(br 111
(k 7 11 0x25a874252b0a98e829a9186c9dc64240d66a4d4e2245fb0d95bdc2a46bcd4fd6584aa0a7b8953dd4a20c6d43c25c71f24a15f3742642335098fbec14e4d99a84cde424941fe8643c243dd062fc8343b363e09b9fcc54317e41a869aaa31f8ec0c53d36658389529347a3e7787f3bc4893a9b3354e334ef20a66a9cbf23a998879f86698ebe9b63847b351d19a52cc5ee23ea1a3c66a0aa709139afe4f1b)
(br 119
(k 6 7 0x7da1e4b093f4578c73dd5a15f25296939275dc25fb131094396224efd5f88f2bc871314750ac7898a73b5ef1b)
(k 7 11 0x4254f1f048a8d7e28e6e224a319a43ab4fd8fb1c5791f1139f8873363ead63bec44d031031471392c9d7ee309fc264a9090931caf071569fa8b2727e927929277687ec7d2784a8e26d70e381a2647d1328253afe364251b17e35e13137e91f46caf054d34fd8fb5c35cde478c5578c55384e5233576c74254a52158a23f2b7ec245498a7e895bf61276c4d96f7)))
(br 130
(br 111
(k 7 10 0x48486c747b884c544a9122bd37219bbec908eb0a7a1c264a8ec0c539ae10ea9a79ef1b0fd84854c754a152e353d9a12e47906a957837c6dae26a54bece3206fd43c7c152ed406361015497abf35dd727)
(br 123
(k 7 11 0x266e326a2ce325f92775b04669ae849f6fd10990a3a23cbf11972850c752154abe661526f2fc285ca28552af958224a172952af2fc87938a92bcd710384a1e3ecb23e29447bd4af658fb758bd17a47bad016b8538a2c669e53d1f999bd7f1b)
(k 6 12 0x47c49dea47dc640d2512126533608389334750248d4462c864b2775afc8997e9b8ed3f63e3f453c9b54cfc60a3621c9f7ec7df6c706f8d85ec952724f1b75857cdc5791f3f0579ac639fc6df6d7)))
(br 142
(br 123
(k 7 10 0xa371c0c2b51e53cad378c53bd331311f81a2640d7e0bd9ca45c644dd6c1099aa60239465132c5868c5132a91525794f37ce6262274f1fc4cc6d48afc52c7e06cb1015490d7190d4c452a6b1f81b7c2255e5f876cd4ef4784788550aa450bbcde3bd131967797f31818ef1dedf152d709998afe1a0bf23dea37cbf23d0aa90d7378fe35d0a47c9c5fb16031b)
(k 6 11 0x80b8c80a2617f1b37e4eeb2124951b89bbc055305468d853a4597275f88fbb58e0a72657f1b7789b3ace31db1f3bdbf03))
(k 7 10 0x93bbc6f9138dc3465a36137216f84fe36d77589ec6c5dc4ddf0915e0759ab2d1b6b837e56cb84811e57cd5af1b0912bc979ab2e26f711b6b8c78a857996f71d68db5e26fb14332cdf3be1223692b1c7bb2cdf4884852593afdd6196bf3bc92a42df4d9132428da269b23e89bd46fbae6b03)))))
(br 124
(br 111
(k 7 11 0x2fc8784b8c21b2771bdc95890c964e4ac4a8e35199b27868419c72b1ae4c5373388bec4de4226caacac9bc96124ae3b030528a74d99b43318a71095fa4208195a6d9b373dc5fc9c2b54e5f9eeef39835b34cb2aaa1afc9b9094747f63a6e071b)
(br 119
(k 6 9 0x212fb0719ee232b111578a5a7f113f516213113f5767bc4c0e256afce62144790b1d3d56626aa0bde271b)
(br 123
(k 5 10 0x1033f44244894a6b95f1d99884c0e3e584fd89b2c598ed1fca72bd963f48b29d7f1b)
(k 7 12 0x42422725425231f11110956947211095fc6e6e1eaed24a4855b098fb1c44d5e10a49c81a4e39c255b2122249d1f56b34445219b8cd3d4a98f884c951b93a8d8efb04966f0311e51853a4623275fb8c24ea3928a38693f0912955f33889094cc889fa65abc0ce47cfd33889fa8b1113f4b788e86c967e9393f4248b2be661fa778fa8e26d7))))
(br 142
(k 7 13 0xdf1eae30d7236bf37e0226ebf47e12eb1463b860a048da124fa1489244505ea305d6999388fbb58e1969124a9b3ace36fc0c0e36fc26562b485434b1073848df86afe3646e26071d0e226fa5c2163690b1e06ef0e381848afd1317e59bac429ca9cb8d820911de1b3344c23e7f06b1fc6d4cafd223154b0365886b8c4ce324ce1b036f8a732c50916b320618b1345afc48a0689bbe36f7)
(br 136
(br 119
(k 7 12 0x236fb0c74fcdf7db5c7dbac1c73d18ebf12adf286255be571ee564c6364ad032425fc6c214639ecad909d4e3a09031c72b47d3f090d7849f64fd4b24b5713f75b5cae40cf640cbb35c8491671a5e823ec4ba2d6313)
(k 7 11 0x2129398e425bf0323e37e4e47e12232df81bac136a72122559b376f890c249ba7e256fd26e9fa3ea1cd682cd6388698e4f963330bd27d5e4352b137216f89f63cdc4a99a51a2631c4aa268b348cd1bf2128d13a08912148b20ca34f8a358cfdaefb))
(k 7 10 0x10d23646e26f70d7868d789bec759eb034a424ea332c6ba73157d8eb3d6069f11b44dee3dcef0a386a2ad77d8c11ea93b2c899eaf71eaef37e06b11de32dee32c90b7c90bac65bdc3062650c9344e36ef84860a868d88dc9d46c728692b5c7b8f749d3f6b91b77c4df612577c4c8f9beeb0c711360bbe4af51be77a4e37cefa1a3e256df50c260741)))))))
(br 79
(br 157
(br 136
(br 113
(k 6 9 0x314a70c584cdc53b1c62b7c3898a538df63bec3ed8e1ca8d75c7c759be2fc9bcbd6f51e06ef0cd8187cac475af5be3ed8e1be3bce53e91c3ea5d7707)
(k 7 11 0x3bc0554da9dbefb06fcd4ef758eb32c4d4ef92b7c759bed77da3c29c35912af7d843e42fb6581f7356fb2c41cef4b8ef3edbeaf24ea38d641e6647d2740ede41c39ccc839aea6bf75a74818992ccbb35dde14622caf13e6628e06d77dc341be26ea553be6061aca74cc56a0e41dae47d4341d5e8315a448d61ae52cd666112af2963ea310681890dbcd620c730953996f819e54e485052426799a6df6c7))
(br 124
(br 113
(k 6 9 0x92c25befb212569314852563842a132114f1d6fc0c4bc52b7e3af719692a1a32d2584c7c8486fa06b14264a206a717709202a8b7e3b07)
(k 7 11 0x1097ea0e19afd24b0786863c1dbebb0a317699848ccd0951c360ecb20e275ae26c8124a9d6f884946242d726dbf310a30ad21536df90cdc37d374d9274dd4e5f87b136df28daf251518e93392c1d8f031072bc86c3d9613b2114628e4f0d6b92708f2755a5789bc9e0f250a79b903216f8a310751c7c40d0e829072b48951c94207354955a20a6b206a7137336fc858efb))
(br 130
(k 7 12 0x10737c5f94e29d8231dae465bf030df6b93750d7e95bdc41c93a755e182518a33153b21051b15ee81883a0ca393c35ae4949ac546293626d03216f8fd0c17a850982af2a60e8328c29d474ce4a37e429b63bec24ec15f9be3dcdf1be35d078c8b12fcb33882ecfa35afd535340883aa493cd51e2570f1215897f27242a924e839ae40dbf194ebac24afb63890bedbe8f8a3242df7b9252731d203154660ee3)
(k 7 11 0x83bd441d76ef3dc779be3bc83b5cdf409071095d932ef35e1a304a315a29d82bf2562a60ef763c0c7783eafcb3939ee6b83989935afe0e4050935cf71bf074792737c77c245fc0cf7a2bac7a86fc25de31c4bb7e06212df4045899b031de2c5ca5ebae0e4bc7798b0737deee3))))
(br 151
(br 130
(br 113
(k 6 11 0x2ec37cfe62a949b2564d976cd0cb819ee32e1e7dbd45f8bf4c81665d9527da8c3d0792890c1df60ef0f3edbeeb)
(k 7 12 0x1097ebdcbb0bb21a529eb3383b2c26dbe0fd95976a72fc7e9ea9b6382fe127aa049d65c0c14e2bd033dc9d961f48909186c9c2744da064a8888126e43096f85789d2db0d6fa4c4984dc85be7ba4e7321a7e8e22458aa36bbec6f97e2fc6b851cfd7e1e4a8a128ca4515598770c192afc7db7d775340828d7e7126c2a2435faa487a4e7bacd1e0af32c51b5cbf2ac64579967f1965faa53aeb))
(br 94
(k 7 11 0xf7047c250d77aec1365dc35de3bdbe2fc6b2ec495097ca6d8f0324e435115d884c4488c35be1ee6fa4c86933889cdaefb22a2fcef84bac7d87926e0640df20f7809033dd223deb67b1ee3ddbf2b10337a1ebb26e3a264df17e06b81afd326f89a9e4155bf517dc45d6e3)
(br 76
(k 7 10 0x31d37033ec838f522a93c2606cb12583859c961e84a2aeb0df31e0621b03658bf21280acc59a3c2fe06848cb2cd2b2fe0345758eb0794fe067bcc475d444d9d70171c74166ef819090e651b5df624a2bcbf9a9ca9d7591d33459838c0cef5fbadc711)
(br 67
(k 7 11 0x849bf03073849beeb0e537dd6e30759af35518eb598d73ace68689abadc6fb04db1ccb0c74d996df819c613f6b90d6fa8c6fc0cb338df6f9083a8c4861287acdd61470d7d865c9c5d90a47e8a8ac245f93aeb19663bd606ed)
(br 166
(k 7 11 0xcb1be32cdf868bb26cf563c0c50e12eb0853e94e435bee3084bbd76435962430941dd624e579af0d7d90d49c2fc1e57e9d92bac4a8b32ed0b090eb5f99663bd606ed1766582eccba9a050d053a6deac781883c95092126fa0484d15d621e86a033321e83a07251de32e067b9caa721adf718cb1be26d8f0309b8e9eae31092bdbe7190d6bbedf251)
(k 7 9 0x32c5d90d659be63c0c3ea1235dbeeb1ee3e8a8c0e4a15b0f3dd4e404f76fb8c65884b2cdf1764db1e062ec6f97673109435aea32cdf60bb998cb3e8f7539bf1d71be4778cb31cdf8189d7585d9be3bd4f1d334eb7188189d6f977093ac518ad39b5df711))))))
(br 169
(br 130
(br 117
(k 7 9 0x4952b206df11995bdc71a5638cbfa18e31de4a38dbe26b2547c3c37e42958a94664a4552107b90d441cd7f1999c1c5f851afc51b5c2fe4a51b2cb34086f8facb182d719651afd3a32c4d64a99afc39552bb2cd1f27)
(k 7 9 0x425ae7ebdcbb07b20ca53d666cb09b63860bd5ae26dbe24e7a8f56ba046ba75970320241cdf7b8a8c3d1f7ab8c18efd8f8e33dc8889b9292b7eb1c2bcbd9b84dcde42df84883b1c2a2c792a0f1f7a90941c7a8df9fc0c20c939f8cb136df9bc847bcadaefb))
(br 136
(k 7 11 0x2fdcb0310743e02e30bb81881c7443d770971bbc1bf019382567d3d84b97709a19bee32128f878659f44ab7c9923ce383bac26dbe26d8e4ad3311e659bf4b1c66f8bb37dde0e6df5ecf46f8bb37dc62558f21848ef10e0f65ec952b3bc3d077582c5514f4e6df3ac162736fccc1ce662f61240d632502f5bf37399332676f63c85aefb)
(br 118
(k 7 13 0xfb23f032328ac1c43cdf41d36578fb6b9d7471f6758eb31cf760893bad1e17f0351903658f743c75c0dbe26cfb32ceb83d7c3ae1223f218192583823dd70f1ea49dd7039ad346584db1c4dafc5fb2e063d4d77d91523a8a8bf92c1c599255fc3dd6990ef5d89b09b63c26062bcd77d9d6bd)
(br 94
(k 5 6 0xf78698f031218190780848ce4df7bb8c7b8f741dc6eb)
(br 76
(k 5 9 0x1ae1ee8b26d7e63997030bf4899a43ccd4db8c2fe4e405ee1c6bf819258788f38e0eeb)
(k 7 11 0xeb213431ee81ce4116d781b2c32e0677c9428d96758a771c1c77871c1dd67bb7c3ae1e818f740e723bc63c0e4a3accb13675b8e0e334ef1ae83bacf76f98c5d9960cb37d8b0d0c16b9966fa047ab1e0643d0341cef20e568c56fbdc87a0e9b71835d275fa1e5460f251ae7ba1e83c2480b7dd632c196e5868f763c0c7b90f17e6fc1d1eeb21e81a0e6f9ee1bf0f41d363dd0775b8cc74d))))))
(br 113
(br 136
(k 7 10 0xfb40c81a6c37e0e808bb77a0643d034dc7481b348f92b818df28d3d415f637c8b17ebb7788b206bb206fb4385dc3cfb40d37091ca3952183892b9492c842cccd4c9f7358789aaecbd6f85fa150317e1ee12bb37ddeeb)
(k 7 13 0x40c659328088b37c19e0ebb778b1334a322cbb16251b2e074f1ee3d61e8390728c8b2eccb8197c7a833aee0e32e069b20642525879be4249937e0eeb1ea40c9110737e069b0df40d36630bb8390740dbe4daf63a176ef3146320e6fa6c92a3e8784be48790f45887c94df41d769584d61ef5659257d892c3c5dc1d3620e6fc7483854c1dbf2121e83c95d705))
(br 117
(k 6 8 0xcb2567db7c47e1281bb4659bf052064ae120fadf2bc93afc779f76f8889a9532526a54cac20ca35fc9e0a9d)
(br 125
(k 7 9 0x6bb7c435bf2719663c7c49c99b5e1a28c51a8659a1e1325115638bb32e4e21e21e2ac77a892c3463c55aeed09b6f880a6d8e37c2b546c784828e6681c34266ad51b1daf11086c9dbe24a9b147273d58e24c88c0c425076fc9431d0d4190d51c9daf05)
(k 7 10 0x21276c344da0e11f3324e6689398cbd76a3b0d77aec1eb3723b0d83b2c4adbe1be9b1217c9eacb9b88b4ac458f64ae0ad71dacb4e911222bb25644536df0f76288b88a0ad711d7292776b2e1a1ae7b1fabb04c63adf7c887b0498b7dda88a6d8f03)))))))
(br 151
(br 73
(br 130
(br 99
(k 6 10 0xa94c9faf72ec29ced0a97a99b4f599bf1b05fd44a16fc4c8d9139a8df8c84cc6cbd4d88dbd52520299226df54b8c898bf2ccfe44d2b38c44ea2f55486fbe4f54d9fb03)
(br 107
(k 6 8 0x10f3dc7cc4c4367e7b8f9434bd6f890a12bd57bec26d6218a38abd7aeb09b3f61e2327ecadee2644ca05d6b3)
(br 111
(k 7 12 0x1eecb05894a53952f965c6c32deee319671bac438ee809399f8a918aeb5e8ed86c4c4d95e3ad0909cc4d095dd9d0e32caf7b84dc842a6362a6434518a20537095382a642eb0c5909f30944ceefb0ee1ddc61373709b84bec54b8d4e42453a6d133f57f03)
(k 6 9 0x6589b23c47acd5eeb38c23cbd13a4fd1ea9579c643c629529765c1c1328123d661eaa908f7d94e4cacdc629c388f53fac4424f53acfeb31ea23d4aa965bdc7a853c6c51c0dc6bf))))
(br 118
(br 119
(k 6 8 0x7aaa58e12184ab57f033ec475132b6062444895b031eaa910e7b98e858dacc8d9038e89789a124260ebb)
(k 7 13 0x3e50d838f91630d07f84acdeecb0292474f554a3e1e8cacdee27e8f2f44c91e465eeb357bac7b87ca1acb8d9d61370d89877136a722629d36bf81b7c7b886966f76585492959c3c5ec1dd62ccbd1964bbe50d2a626153131625e95e4852954c3c5195e2bca354c35f6d706ba65ee5d8b337e362cc5dc2429d5259bd46f8bd608f25da6e06c7))
(br 124
(br 94
(k 6 9 0x7bc6d6623d1b5dbbc0a947abdf6d70bf818a51de73435f614efb3be36df236898a7146bf10a9b81b1c18e6fc454a494a737e3a1524db1e26e3)
(br 67
(k 7 9 0xdf4d977031365d9971315e38cef53a12435bf1b1ae778d751509236a56fbec5d9662ecb34d8d737dfa35ce3628b3778c718efd31430aa47da36ef52cec81871c1c6f9f683c0e423ee1e1ee77d04719dea74244c50d4d8a738d5277b7c77bee374d)
(br 58
(k 7 11 0xef35caf1de6bc9435cc73dd66579f4639ae2eddf0915e2bdaefb1ae2072584b7c8d87aafccb10f7db5d5a3bcf7236c735d66334639de31e0f095d91b3ed5f4d0af9b8ef4b8af2fe0e2bdee13a3155efb24b1321eb36b8af136bb08f4d9fa77acd8f3b)
(k 6 8 0xd731c37c8563a6c2158e215ae6faa46bb147b9be2fd8e31d76ef0fb62871c945495ef5568e315efb4e877c94659def5314fa1ae6faa46f98ebb1ae7bacd0b4d))))
(br 136
(k 7 10 0x10f23626e2a66b1cdf0c737c66a26bf71c0c227036fbf44256640dbe425ae15ee52f60eeb10f32d4e2f55e2ec4ed4f031764253b53a5429d1a29c9b94eaf62af5be1d6519be950e6759be5747318adf57af5aefb07db7ce353847509b2c0d7e40c26606a763831d0b1b12e23c85237397dbac8d84ba661a14a4da658e294eb71c0d6619c9731c9dac4948e663a9576ef)
(k 7 12 0xdf18f1b18f070c715a4da9c5fb7dc7030599528528cc1639ae206bf10f40e4a40d4ec771bd4838b311f075790717b096b9036fbac0a795b1e062132b46d6635cb3758a52cc9912b8ca9c53b7dc62c4e513284acc52a9a23e764053239652a965bdc599075d8bb2b50737d620df8dc3503988eb2142a61adf2b642ef)))))
(br 61
(br 113
(br 95
(k 6 9 0x2ec53c6c2b4a72a59a75c045194e4cbd42cc8db1dea2ce13589d45213baa5d70511121b1b93851c9e26f9)
(br 83
(k 7 10 0x7798e5e91b7c86fbe47ca1ec740cef8ea6c7ba06132c72f60246c80af5f241cef40c80c3cfb8891b3dc9b2027f82a947b863d7e02434fb888b3202a982b34289152764cc0e3a152f78288189b6394454c161ef5)
(k 7 12 0x589522647abed66f72367ba062225b1bd76ef0589de0623e90a063b9ee7caa47588ebdcfb62af54612a1dd530114af93bd76df1de3f880a94cd21ef5568f524a8dbe5522228092aa55d8df1bd4614a7d14a43d232508dc45de99598818df8dd7c7ac3d36c7)))
(br 89
(br 125
(k 5 8 0x29e4eaf21a243093d60af72122129399aa78d8a7226ed819eeef)
(br 119
(k 6 10 0x12718e5d9ee0faf9a08f718f114c843be54e14d9099c399767d18e5dafe120bb3e9530d0c75dc25db1b1da1949b868ed21c264ca7aa9e36132ed1224d9474cc458f03)
(k 7 11 0x568a5439224253626dda137471fc1850f1f29deac71254251b7e9193f54e21eed89b5c7a9313d63e2a5193f69e10ef550ca5d3e064149121e9995887a65193f43b4e27ea1f1b6b9451224cc3454ca425286d2d5e2bc7f23c61214b61db1942484c350f39d0c86c0d96f7)))
(br 81
(k 7 12 0x41cfb3955e4249290776d4c8f8e5899dd7eeb080c7dd61dabd436262f488a1a84be420a84ca6427c909202af869ddf63349b21275c7c26d2e3bc4c849ee4ea1afb81b7c425d626cc57d8938af304f7424eefb8690924e49d0986bedf2d70a735e3621c4ecd65dc1c5cd4366a9c13b8ed55da6fa6e06c7)
(br 129
(k 7 11 0x1314344ccacef10982bec262b13b87b9bea913aad4b84dc349d1444ea1c0e6f78e9da99212205eb0553b2c569055383f94f3150c84c1df252c8ea5c48531569e5da15287b34f57e91123a88a5ddec714e0975e94a66a9dde14a66a9d8ebb)
(br 137
(k 7 12 0x2bc77810c769f7333babe1adf0e53bc5eab4a9a56257058d9caa95f89941482cac4692e2a4714c9369588726ad78daf44e8549dc9741d1ee557bac548f935d2e2a45fb95d62a50d6f875cac938999ddf70d21af9099c1509759f6e557b2c2a457af484b95d62f50d6f83ba0ea10bd938e53ba0ea910747a1a5ea5ddebb)
(br 117
(k 6 10 0x8397a41d52af2fc1324baf47baa55f2b1095dbbc13aa94b97647c94bed0720ebd23e7d8fb2760ee557811eaf83d4c8f9dd7e77ccc21d2b39423deea9658e51dead20a7690799aa57e41c83bbd7673)
(k 7 12 0x5e90f539cc0aa95538a799b7c5f8a7998c7212a70a784d0c25e766694a8490717aa739ccddebb03e52e394f91f30d57c1c43454a74eefb0a54a55254d4e1eaa9478994147507786be423d29434ee27b94869053d652a957bde6605d95f0d769ca21299c35f3070e52a55e4cc579bf5353bec2960a869ca7c899415522a44144092b298c90562952a70c550dca4a552af95bdce6cb)))))))
(br 113
(br 124
(k 6 11 0x1bf031bf1b0cb4ee3e4b49dc0e22515351df3b8da945f9465994a294b61474129cdf8d9f62fcfb29cdf41d7727077a9cfb8dbd45f856d0493c958f13)
(k 7 13 0xa75e8eb43cc737e6a37e1b011322657e17ebb26d3b5389b6fc0c5397e46d03599034d86f932bf75bbc40d4e2ecbd6fbec0eb4c91f1357aa8b1b147217dacdee166995f887a367ba06cd1ee46e06f5539250fe54a764da658e40c31d36cd13563c4c90854aeca35e8bf81badbf05))
(br 89
(br 125
(k 6 8 0x24e75abc0fe7d4060a13d5263690c15d6f72061e5d64e488c0c8fc6cf7338fd2528dab4fe44475c251b3dce6ef)
(br 117
(k 6 10 0x4d9de990fe4d8471cddf0908da6dae1757e7b84cafc2ee1eaf9288891e60932bf232d72428cbde130526a236d782921849378189ec6d298790543c9f91e51c65eeed)
(k 7 10 0x3b48490f28d1b76c4ca09327687ea642629928e6aed6b83b643051f3090f984a330d20a76c6d96f724e12e6b12e9b6389929c9ec241f6828494ef90854da7aed8dbbc21b093d5277b84b2269b46c2661a8dc45de133110de24afd3ea12f91365dbb58f03)))
(br 81
(k 7 11 0x11e2b4771f6e557bac7d8777b8fb434f720e7ba060625a81a13073ddf211a8c98b073ddcacb236899f63edf23b51b3ac33a7e3d6367bbed52d70bd758bd436262c290a22bd109a2be45e95914f012a4ef0d7d85392544d36810ee9d43606df0df8983e54286a6e06c7)
(br 101
(k 7 11 0x1d67b9432edf63dcfb868f772829c84aec84d0dbefb1535797707236f77c9cc2edf605375abdca2bcbb7cc4c3dc9d26d5a5888693a5b24e7326d4e5d884be4829ea1e4c1275da245f2b11f27287f7aa9c255da3e4e553aed7f03)
(k 7 12 0x20a6fd4c2c8592b476aa686554d7030bd758a937cef2124c90d3bdbec7899013bc4ecc50d3ec6f84eb7cc1538df29d025e842a751b43552bf2224945ea14ad29e5fb7df22b5dac781a6c41dd6024a9dbf537d8ed4d4bd212e53ec2060a9a8ed3ed7a638a926e1adf8987eb1e06bb)))))))
(br 73
(br 157
(br 124
(br 67
(k 7 10 0x43cf74e45f9df1132d2d1ae779031aefb38d5a5184d89b71c0cfb6f997210d73be2617ed714e6b8ad5fb7e064fc6fbf4ef83c9483907718cb7b89ac949acc451d7e87d0d076f8c717e53b8c9bacddf1b)
(br 55
(k 7 10 0x4750d65bdc485befb0c735e4a26f2109b71c75bf031ae638d7928c735dfa1c647bdd9713089b5dfa3edbe23c22dae6f9fa650b12a5af0d65c3c8690d38e5a4dd0d206c718e819516fb8e3a40c6f98efd3be4b0717e6389ab1dc631c63cdc82c1dbe14b1d5143b4df9bcd465aa4fd7b93741ca724223c59a16262cd9ac73dddf1b)
(br 163
(k 7 10 0x43c47b8cf7056c25eebf0bf8d9ee81b1c17e638fd57c9626819f6d708f6390f598c771892a128f0ce47b1d7643df6ef031c3d967189b38c25dc71d819097d8a72fc5fc948797f072a22848f9acdc6590331d362f91e29492ac5053354e5fd0e36df)
(k 6 10 0x206c743c7191e5798e5fc1c578ad41ccb5fbdc21b0f658fd4962617c51afe061970f2bdf6d7113569137e884aee0e0b33391ec72fe36ef052c0e42107638972fdc7038e8c78788f2fcf741e36df))))
(br 142
(br 119
(k 7 11 0x44c2fd4e6b90963c0c898e381ab4212af2fe6e7b9213347bb8d03538cd26481a158f1b121848bf0bfa2a3671a9c5fb1e06df17e46e1a81881b8c3d91e48606c72070da3c445797623647aec2a4a137b1e26152c72bdee1d6af11ebb5884292e3998f0310d58aed7f07)
(br 123
(k 7 10 0x53b8ccb21a304a332c8f89ce42057e71b7c5797e659036f9c48198e35d7a304cb1c663c1dca227391c65fc6c87b2c81a02df9a8df206d71be4360640e36bf0bf14b0781b1c31ca78d9bee315a86853afdcacbafa3447823dd7076b91b11e50c1d8e6f8a723cdf35d96a9)
(k 6 9 0xe337ceb0b31374bb2cd775c3c29ced6382fd82c76b8a735cc714e63b8dbf031c68686f95e28d1eeb54838d8aeb5e85fb2c2c54ee37285d98254bd45f8c12146551bb58f07)))
(br 118
(br 88
(k 6 8 0x65c1c4850d65bdc89889bde422fe06df051bec95c1d52598a341ccb86b5c2ee3635d5a23686aee0e0a792c0dbeef)
(br 160
(k 6 9 0x5e9af133ec18e9b2fd136fc0c8d952f70bf819195e892b7c47902d75488aa4b0317ebb63c1c486061eedf898a731d033de3624b0311e2852a5faee0eef)
(br 169
(k 7 13 0x214df32ca3136c12b437ccb3e9d61f5ae970cb7a90f6ba9c818f735e263d60ebf109568f731d82af0e62b4c1278df3bc5fc1c5f95ef735cc7258cb0bb77a3c7ba0683afc77abc8db1cea18e6b9ef4332c63c6c29e12df14e639155fc1cc68d10a6f9964c45f9ae6fc855a2bc6fa5ca731d8246c63b0489cc51e691be29dde2fccb838bf32dee21afb1bf0f1bf1317a86c1dae1671b20e7ac0d8e6f)
(br 178
(k 7 10 0x26260cd50527220f1923305b0909608fb3dd1398d7c4651bb098244d033ee6287166638bf35cc7388b331d36236f75490f3ecbf7787db5c87a0f191be43dae9b1137baa47da068d97641d1b89bbcde7b10f9c9be4660e41cf731cef8d86fa0f1521e77a0f1914e639ef1baf9132062edde4258f1b17e6f9ae17f0363c546fa0e77c647e8d)
(k 7 11 0x5fc1c57bdcdf35c6f95aef0af8db1c838af7b9be6b8ad7798e4b0bf4aa1a2fe062bc5fab5de46d8e750f79c8f731d826591343d036f91927e9c90d31e2b29838a714ec78d98c7d92a1ee83bacd720edf548f735e1a37e062fcbb77884c0d8e6f)))))
(br 136
(br 119
(k 7 11 0x2070d1bee3206c717637c63c0ce35387dc846f9f7135785dc25035fa342cca72ec7dabe7a0bb849be97899035f8b32b4a743d4c242af9b9035f8b338c8d98f211c71317663a548da06bfaf86f98f131d66fbec63c0c2be6e63c6d0f4120e2bd4e2bdae14a6fa5d071c68da9c8691ed7af9071be671c681a9cd7a387113aad23c71a364d4959cb7d0eb1)
(k 6 8 0x20e6fb8c6f9ae2f4e583bac658cb2be0e21c4aa9d0315e26ec52354ebd6f88b2f437d7aaf146184cd57c345ea3daefb))
(br 88
(k 6 10 0x3ece332d52868e372c1c4851b7197e4345fcac54c8596f71ee758eb28caf40df6d71f646d133ee7e136fb9083ee4292a32a72fe06df)
(br 61
(k 6 8 0x75c3c728bf1d6afa98af15eeb43e5663c1c51863c6d5e20ec732d527ebdc899f67b8fb1f63dcdf535e8f73ee42639131ae53bee06df)
(k 7 12 0x63c3c53b7c7b8a77aafc38982af14e6b98e31cd7878d741cf75f875a36991aea313644b055e25c13260bed4e4b98c29df64f6fd7c35cebaba362be0e2a50a31d07236f75185fbdcc720ed7608f735d9635cf740ca92f4c76f9bc37e324ad0db0865cae023f58220eaf1076397e852028f1ee5fb2cb0a022549b1ee719f6a990b7c1eea73f4da31d0a4eb06a669)))))))
(br 124
(br 94
(k 5 7 0x3dc7d9135dbbc819f62fcaf8db7c6f8df8691ed70ef898d726e06c709b8e88db1e26e3)
(br 130
(k 6 8 0x46e06c710f2fd9671c1c718af2fe3665bdc839f68192589b5c819c63ee4a10d87b2ce340e3a08f549434dc75092be36df)
(br 67
(k 5 8 0x3ec56946839bf03111849f6658a32b4cb908bb92c4c5f98e32c57d05ee425bf1b)
(br 58
(k 7 10 0x43c3de1b2b20626dc7211c686a42314ef98c4c7a8c737c6fafe863ddfb1b17e5d90f1becd236f52f85dbbcbf19adf4d91b5786fbed036b89cc3423dae2ed33779113f58f5515e2cc6bab4af459f7350bb779af2589e0c2fdea40cfb17e6fc6d9a37c66b1cbf4d9033edae46d5f4d)
(k 7 10 0x10aef20e3d50d87b2c7bcac83b8c2229b639376b89b6fc0c6f90d6bbec849ea2fcdf668c710a88b7cfb4d95f1b0cb8786bc465632d0338e4218e9b0d751a2d2b3eccb898f71c6c7212df8d8c737c6f8fb46d9a43d0746dea5f0bb7797e40d8e23681b1c4aa9dbe9b2568dabc8190d7db5e9a63)))))
(br 130
(br 88
(k 5 8 0x1d70f1c675c1c5f817d52f50feeb65bdc7b9d640df6d71d67d8e33ae421f69b35e06df)
(br 142
(k 6 8 0x81bd42369b6397e6fb8c8d8e332e3246cdf29ecb54bdc839ee3dd07578494fe816b90735c8138dbeeb)
(k 7 12 0x10320629e731b2728c98231ceb88ccd2506bb1cbf428d72fd96275832b0eb72a06638f72fc81b7cc7998c7928eb1fa5f95ef718ed7959ec639be7a8bf8987bb1cbf37d9a31cdf4d8f712edf758b31bcbf206df6b8f720e6b93aeb57846d8e5fa144eb04718d77da3c7b8b36b97ecb075ce5358da4a3dceb2a642df3485f8cb3f6562fe36f70eb578f55fc1c495c675c3c758eb878fb8db7cf753)))
(br 136
(k 7 10 0x10f10f37dc7031befd0b37189d38caf8385ec1dae41d036fbac8383161275af5be37d2923c819bf0d6bbec2fe1211616d370f718b3274e315e6bcac5dc1dd61770f1be5dc24d71665893aeb7d886a627590e6bac44de12759af218184e4b645b1c42a72eb21a6390947aec5d89963c0e26ef)
(k 7 12 0x23683886c6dbee3087a9cc737dc7031ca6384db060622629ccb588e52657f0f719aef520e15272c1d5e41d3720f296b90117b0740dbeeb0e33ae1e264459325dc3626818909d70f15f1340d5a38ceb0b14dc0dbe40ceb113928a1849be86aee0eef272839be08b6b98f3941e2631e0644c8b4adc638ca890d9aafc4cace361aeaf07f8dacdd6434e521e3f91eb32528da1a46d29a7a1e47aa486b7d96f7)))))
(br 124
(br 113
(k 7 10 0x429531b11f2711b53996f72065d893a9cde49cbb47c1c1f4fb12556c258f1f2061ce3642454c6e3e46d11212ad93afc849115f9075391122256c258e29dee2cc4255abf1eea78dbbc4da4a2a4ef31e368f8bf28cbb93856c24da20b1b2131f494295465dc9e0edf)
(br 101
(k 5 9 0xfb1478db7c9b8bb18aaf868631cca38dc1c0c651a3c814363e28c458c6af8d847abe26f7)
(k 7 11 0x26e939dab78c72be3e53bbc1367797e411b507a1b7c24a47a36c721e2bd0963a36b3778c713f47e4a76a8daf13056947211022fca34ec95ae4dcd71774f43cbf6385f91b4dcc45f94f2524b076fc0c87a4e14f0f14f0327ea36b90924293893a1347929398fa8c1ae424264a8fab4a38b328e3f1163890a9c53a6c1954e8fa8dbefb)))
(br 118
(br 88
(k 6 9 0x3ac65bdcfb0a36b8a375890c6c41e4b136faa428dae41c45bdd970d1ae7dacc5f8bf6fc0c8190346d66ef)
(k 7 12 0x127425190b32a4c27dd848da0677a4ec10ef89a063bcc77dcc47da268d9663ee6a236d73de1a3ed8e13689a0edf8190f16713167033edde7b1f620eeb3ed5235ccb869de146fb6384db1cbf2ee0644c196c186c9c639df1918e7784db1cbb81c6eca8d11f75851642df899137b8d7286c744df62ec8da8c49dd62ec75a8e7ebd839133edde236ef29e2b5dec708d1772760afc5f92553b7e0741))
(br 130
(br 88
(k 6 9 0x12546e06d708b65bdceb20e0a98da42a77bb8c718af242f7658a36bbec7d9c63ed1328e7e3ece39087da9cbf23292b8e06df)
(br 61
(k 7 13 0xeb3dc758af7d90d89d9c37d523ed7a3ddca8698c7ba1e8b2cc29dbf0320e3de3e2a4bd40dbee30f7718329ea71c7df6c71d671966638839f72743dca1c6f73ee1a37e076520e7b87dbdd5e41d7e196f71eee30fd63bee3e35cf73ae1e1c69540cc71c638dd67daf47b9d629df647d2171aa5bf53)
(k 6 8 0x5e8df81a1b610a72ce4ec121b01087bacfb5989d0b3759f691579010bf38c9b90b7d521c68f1f6df12a59b2d4f53)))
(br 88
(k 5 8 0x1cae35f9bf030d737e0659bec35cbf819f62fdd623c4592f0d59881afca737dc6ef)
(br 160
(k 6 7 0x2fdc66fc0c8fa4e3960e81bac6b8bd6f8e312b1f63bec5794e638a756d1f59884ab481afc9389981acc2fdbe81a9dc6ef)
(k 7 11 0x40ce50df80b8c83a06eb029d7adf7194743c5295f1f63bec31cbf29e0631caf7d8af7586fa06a771853c6c8fb1c22d2b0d206e359bbc818df31d03718e51c703759033ac53b8dde1c66fa9cc71167798eaf0b1946af63c7df68d103718df1bf271666bc3c5ec1dd610757bac3aeb68f94eb32060f709639bee3778c72cc879bea71d63bcc7358ef538bd31cb38fabdf753))))))))))))))
(br 118
(br 85
(br 111
(br 133
(br 107
(br 93
(k 7 9 0x2af2b21d2b23147b28ad2e88bafd054789116274a2e8f9994c458e92355a45cef1d32b50877a2f430ce9694f2ba2f2b4a9cca7896d4d4b8b8c7233179987353c96a42ef0a12b4e717a1a4c90a2e4869e1d343494425024852d529736132892aa57e10248af490aa63283)
(br 82
(k 5 8 0x1de54ae496a421de87919264952b999334b433c8506bd1334aa0a4acad26c95a2642c7)
(br 71
(k 6 8 0x86ad424e551512ac7552bf0e927d170a70d998a922c5fc5c8aa4e99c3506b920a499314252d49d062e48c96a429547ba4666bd)
(br 170
(k 6 10 0x1cd0d3e44353a9f0ef58899c348dbbc8488199cadd2b91d21d2a920a91418968ab9ce672b4a92d44898c555abd1090c238933314452a82b1c86892c9d2d54837ccd1f49d8e50d16bf)
(k 7 10 0xc7122245064ad12bd06f938409129d8bafc4491a46cf74892eb923224ab1ac8acccd2d888bf106bd0531cc8b9aae6822448aa2cc711641af66227c569123dd0548af4116ad90a0ac705450b1d1555222b4345afc9a9598aae7024d)))))
(br 95
(k 6 9 0x2ecad262868a9262bd12b0d2a9310ab0d9390d22c91a873f1558fc0d0eeb11d7b8c71d454a0e8e9b0ea2aa8d23cfe45c36a3576205463dc874590d08d1b5065dcd4504da5dc9552b9)
(br 101
(k 7 11 0x93cac95c0cc72ab0921a31c9f2b66250d552b61287058c7458cc606408b3a8f314a84cd03a399d3e435315558e9b162638894f88127cc726851b1c4551b98a125664e95aa90347a44908f7959214a85922290cac59d2b310e621d12213414c52156c7d8ea5)
(br 119
(k 7 12 0x4b5114c4184814394a48c244f8e91cc9b2868784b0445d2245d4abb12b9092b84a3a48531014e56a53a97648c252a243092431d5690d4db1c4888eba62e4b9094b498a5a9f0ca4d62a912b50e4b531475eeb9)
(br 77
(k 5 8 0x1ee43cc5254ac868f795a0490a0650d0e135ee9f2422b49548686c7)
(k 7 12 0x24474a949394a9088ba95d2bd1ee102f748b044262e4fdeeb910e0ce43a0d022444bae415d4a20a9124ea533893a44205460ce952830548cfca094574a9a4fe2256a950e835e82a5464a89556a458f1f0bd29486ae68e304a52e62e424ad27e435174fd7284c641c546212915caf492a1ac1439030833c4ad528ad5c88326284c0ca348af63e8f))))))
(br 129
(br 95
(k 7 11 0x4951f11a1728d5398f2317a08b46d062a28698c5521759310e27cc940b28da0c54287533894346c85ea48cef0e2f907590f439da2e91a3612ad1f2514c12b51a57d362828922c86a2a88a35732b1173898211ab13043062e5f7a8a77580dac1639ef5f1827bced3611222d1aa71ea3aa4af745d731d)
(br 101
(k 7 11 0x9ba57093fc56962f528e8491d4855316290d1dea4ad1d7f88ebfc23cbef522e7ca3a912628738d0c9e94f2b5ee5a4a31f28e9233d7f851962479c4a39ee45d1d7f98deb351625694a46c9cc5d154345453986cad1d7f91d0be43c851723d5522a2c63a10ead29643437aa341d2c7999213d5099b921257091ef1daf9154848a8b190cc4869631da388d454469624c5f31b12b7bc75fe9b)
(br 99
(k 7 12 0x419232b4689dba445dd2909cc87a19370e72b2568ea433b77c243a656ff11a7790531818e96911de711de3bce32156828d0548c951d10659c85523bd82f52424855a4a9214154e4149559a948d9152631b4a91b4960a54c612a4c1262a59083d93f312be0eb09a390d7fcadd29b)
(br 96
(k 7 11 0x1727fa9c408b92368aa451f374ac418b9598653d51e23c5708f4fa3a23d626709f2c51e87a19c43dc439031f418455733747d1e8d2be1ee8e2163a3dd211632514e484cf2b0b1539ef1d3683a62a92a452b1ef1d4088aa42a115f9bc953e9b276a3843c4474c557247d2145612122b128e8724af714731c85eaef)
(k 7 12 0x8f3295b3721220d727fcac22b4745d724851f75898c6d2b7f86522430922ad4ae1223ceb22a92ae4e34316229d3727a56c7dd62570d257155ccd446c5cc951f4792b41aa49893188858c548d89795c45722831f28e9dcae12ef)))))
(br 141
(br 89
(k 7 11 0x45c4087f58bd4a50f953a8e8b9ee9120a15e8e474b18b858a0a91538f52e4afa6deec10ad759723bd4a2c4a3a2f053dd22bd12a07b4748ccee12e94152212b214154a1f35f12184a0b474db1c2729aa3ae94861a4844592242ba477a56127b846522bd31e0ad7)
(br 99
(k 6 11 0x12324c869197fa547c9ea11aad0bbbaa5477936a584c848e8cb1de2354e6592a91286d72bea3a6e1212a549847b1371d23284a3a8d7fba42454e659ae3a50d35d3705)
(br 94
(k 7 10 0x2443dea62bc52a4e6e42445dfeb109158c16868f17215a872548bba61221cb17c83e5230d7bbbc2ed2b398f97f8ad758815288b5ca9c3a4f70634ac2505a9877c2431c168248c8290593d4c849ee3de46ef3d88115e9508f82a4562d7)
(br 101
(k 6 8 0x1091224dc74d715f54e3a2449ab5d6246c5c244d78687f9cc6f08d2c5fe67959270c62451eb11ae8d8ba544854e1632b9b9ee50e2ef9)
(k 7 11 0x810f745c34869eeef12b7faa44162e4244acac2e6870d3e54e28495a54ada5625458c1687171724ac34a96b8952c41d35357ce605757ce709a1a9c0734ac250da9b5c9089eabd2a58c5ddebb14e4d976958f78ea2e1433fa9d162a654e2e4f4556828bba446c86870912345dd30d3dddec1)))))
(br 117
(k 7 11 0x2425e846d0d1986a9c11aad2f61228e8312abb4761abf2122ecbd828a92f4b92fe1ad70d70bb54afc53b042254e5f9aebd828a7172d71764fc9d6ba3abf86c9c2ccbd848c123abf86c7c8f882af56627a952a4b9152bd6bc5c13f0586886a9d7aff)
(br 145
(br 119
(k 5 7 0x24448d15315ebe4939ae21d8e4757f111ae29b190ea8eafe4e35e430d)
(br 127
(k 7 11 0x4abe4c711d9a91d868f92c57a3a58ea71424651548919438953a4a79589f869097c846be4218d69f8b9053a58ecb256869f28b8a345c5196a9f266359197baa5721c491152f9122b15e935464a928c53a358ed7)
(k 7 11 0x245275155e52848a7c48ac49ca35af050a1aecd790bd412a82b5e4e3f8bb1fc6bc9c20491a6c653e17f5d02ee868b2057f4546c2417b1f418c759884d0d9615246a1c92ac52117a235773d6b85dd142a5ae2a5435dbd57ef917e2cc59af4bf0b13d57ed7828c11418caf48e91d3e55a2e656544f96bafe12f7)))
(br 101
(k 7 11 0xb30f92ce57091ae26a93a445ab5d4795c348c9f24548e93f0d3e44364ec7a191d4650d24e749ee8321a1cd4e749634395bfc8ea3249cf79589dc656649ea635c7aa1b2713e205631909f4755e2554a6b8d77aa36661624f94a7a858abc9d6bc1460a2a24e72ff3e48c8c62b51d21c7ca44a5abad738c268717)
(k 7 11 0x2bc57afc8682467aa1bd5f2d722227639a9c256be4889552b1c41aa7271223a54214144543af9cd2ad7848950f94aa0c5cafc2357e25a734ab5e2e3d4f90e64f8fe8cc246b8a951d7226d19849198bbdd672b)))))))
(br 107
(br 101
(br 127
(k 7 10 0x3e4234ce129254a739d0e2f1b2261dc938689c90b2b44df2f709f0959cac62e254812c61a22f397cb4c46c8fb4e960e269c550946d4628c9db4dee246a1c252d25a8dd2c8da143d662254f548ce53a232a30ef4b46c34e3e95bdd4ac7)
(br 123
(k 6 9 0x4151b42c85be452b1c31e660eed389d7c2d4ee44df28f1534352b4a889cd5f22a7192a6d3599352a69db4d1963c7c31863a9962869137c8912958eaf)
(k 7 11 0x1f2d321a7ca3c4b9171224292e56acda71f09a9de1a2668d34df2af21a22a86a8d3e4cd5e45e3613a71052c46668aa368d6390d15f1708d57b1c86a2e9f93bec43439c5c428e6b38d890d3c9f13f274b8456567cd5490a948f1094852a4252d12f2159c7c5683dc9c9158a7da6127aaa74449215684b90b2152c7d8f0b)))
(br 141
(br 99
(k 7 12 0x51cfc43505486171f1462a5eeaf042a949d90939166857b8ad748ad51828d4a8922285a4499968518a5909d27b0ad85a1e8608d9da3b0d28290c2d52ef12225448cd4f6123351b51a8e92334c4ca3aa3a584749551ab62a4e499d048bcc4a0aa31d428a33a552ff)
(br 94
(k 7 12 0xf70917d9d215d0b3f029682852a4a0a45ee242a585c7c21682216228485d8e6951528915a912861c50b3dea6852b898a14daef1de10e9158bfc9f90b8896234d1342d2234d4344ce23dd4334c7b941a38bba9c4cae3dc779ec414f738d4c2460b0b368f71ef4114f5485374c2c5d9192055248ac6668f1363bd122c45487377a25d23dc34d13110da3a8f73da4448ac51eaf)
(br 93
(k 6 10 0x42c2334754c34af0772a61a95d3c2a61a48438a42a97dcfc3795e50d3d4151f17226262752a61a2b447ad442a8495849ea11e23d530d9d8e911f4385856a7a9510b212c62eef)
(k 7 10 0x47c74f5042d049ec5ddf092428f91f0b0ee1de7e8b8b177bfc3a5162bc46ba45a95e44d168f1d6a38688b245660da912267b90b22b1d74a2c7fa1a4090d3dcff8ea8c22d46224753dd1e8babdde05ad461af723a4d51546c4c26affa0877bfe3aa31fe8591546ba552b9))))
(br 116
(br 133
(k 7 10 0x1094843fd1611745a3cff5e8ff28647c5d7f332668497e23c6712a54c55214269e2868b484256630977aec243572431f2429f23d6ad311e133479543be4a90a9490c257a47447c957227492aa4309024949a47a157ef7)
(k 7 10 0x45c69a432307b50c5ab4e570927e90a0a14ba0bbc578ef4baf42434777aec7796ad384c4c779525f88d4752d4258e4352d2f626ff13e5f9198493b07b2c676b516b09698a931c6397b190c69fc264609530953412c44a51d4b5deb911e4595e4b8a9a82858c8af2828525dde0a5a0a2454e328f54af626f7))
(br 136
(br 133
(k 7 10 0x1a644e121a6a590c7c5c8c74a896a5ceb34d622f4b12d6429f25a2b4a3a564212b2d12b090851ed4b2163bbc17269c9e1a4b5de266b126634e4f135ea3c2428691323e662cd3363d1d16116ad28e93a5576bf)
(br 125
(k 6 9 0xeb2ec4cd3ec71464588513e8b5e85195d8e3e4b15dcfc57891a1c719f9331173f5c93f2958e8d15e4b4af63a6c4b5724852d5d828d4b216388b31c48626bb28e91a8e7eef)
(k 7 12 0x214a39fc3427cbf11e51cfcd386c9c34e1b1f162338b147c5c17af99f946758ad2fd762e48b9173e50d9faed1a8c90d15e3e546bf21a4ad17484714a838ab5f2bb038a3d7657d2e2d4891ed5ebd9383d8f947af5a71303da561231e462bc84a4eb915e96a42214952b4b584aee2608f93ad45d96223d7af90b589c25a6ef)))
(br 146
(br 81
(k 5 7 0x93afe1aeb1d691bdc2a67e7790d2a4ad63972fb1f2549de5c84ec3449d3af92a57f13)
(br 71
(k 7 11 0x3dc56bed131ee414f745c2c4351342deea91163dd522a4293330db5150552f78590d0a8a82f785aa5d6bf10b4fe262c51357829e9199c2c5493d2b51948c4dee1231315349d230b69af44350505558c5df63bc93be4549de5d24e2c2712c67f0d89849d575461a504bb134141172aa057220552bf0aa93a2a96ac616bb)
(k 7 9 0x1a6918d3828ef85bdc24f0d758712a62625ac7152eb15126a26f70ce63c9e16bf1ee177212873f287270bb90c55f63bcf90850e28b5f8915ebde2617abf0915ec545f93f271de1cc854f8855fbdc22d7e638855288724c8b5dc8616ad)))
(br 86
(k 7 12 0x3e57663877aec9fb1e2afb08bb1e461ee8aa3a8bb1c58af5a6ff0519c53e14645c550977827e717c878be5171310a484c30b045ace16eb5f8fb22a85a12eb099be62644d210e29fc55f67f84f91e5fcce168b5e88b97a17e717cc4c48438c5c38c567efb1174788b5fc2c8992185a12ef5d90927e84bfc10f3f8abec2fe12244950c2bf8a877bec7797e6190c2d8f43)
(k 6 8 0x48c34d1f86bac91972f718e9095f51c5cc9e1a31cb98abec9a9de8693b22a8ecccfb2332363854c8d72ff)))))))
(br 119
(br 93
(br 141
(k 7 11 0x42c86a16b92bc4b6a681a16f51721ddea8e823d23132c47aa54ae234952268f57c9c9d848d0d2a10942d7c42a9642102a52e48ea45d2a7143254e94884eeea9552b1c47848a147a94a7723caf4a8f515aa52be4223cb92bd6317)
(br 116
(k 6 7 0x2468e63c24959252772152888cad7303071479030a590d1cee1227111f5f4bc4c40d094882854b093b88ea4495ae52f0b)
(br 96
(k 6 12 0xa1c5d270719392745c86a3cafa5e26912867da162aa9ac9e0622e11b4355cae7f23c770e2afa5e26b909124e90a3626af1278191725e16077928774b6ae1d48511e6d93d0450c8626f5)
(br 136
(k 7 10 0x4aca1c5c595554ac9c4792b12f132568cc9d2a23d62475130b24ac9d5a9111347abc3892b49cbf468da146815a849cf647c4c93a8ceab9095a0693a547dc855a12b0344c63a8f2112dab92144e8f0b3d84ba8f130ef0b49d46a5)
(k 6 9 0x1032c4195194884d4baa12c5eb131274951d426064b62628f2d85a8c1a6f589893c5d137d9252872185889c942468222d49a18d150e731d4860645ca7071246562167390b1c9092250c9e12ad)))))
(br 99
(br 86
(br 161
(k 6 9 0x146f921674c748d9218591d4448dc8606a5060d048fa76a3c860646d1585bd4a58e9948c1182731a260a1ca0a462a2fce98ebfc5189dba5221033ab04911c50e2429dc0c90c2ce709)
(k 7 11 0x4849539acc3a53b84b4c3f8b33a4e65fc0c3a5a61fe076b0e995a467d9218594c26a9dace163fc7fceda649cff1ef1d918426de3d4a32124292bdc84ba6067b074bfe4611d28c7e062131f858ff7da8c3fd1d518f5908f5475ee3fdd31b))
(br 72
(k 7 12 0x14720c2968e893dc44859a240d0bacb0421293a468596f47d0b9d90949c84c0e8e7b88a5481a164c4988a98ea16364350960bdc7f8af17e8e28aa0a869cc6df28590d50d0346c68c2e3a3dd0d1fe93bec8e8be92c0d0617c88c2d2aa313b8da624ee124c488cec9dc244ebfcf6256832468da6d1a3fe3ae9)
(k 7 13 0xf511b3dd0aa50998d959579317f87f8a1a2606c17a9093d44c50a4c909212ff74a6c3dd0a3dd32a59585050b2989b12a2ce42a52bcf71110ec1103849fee915e52a8e8e750ff7d87b9fe4455f230e9609ee7fa1228e9d7ac0cf628a7fc8c7ac0d46831462647aa8ce9548a7c0ca190b1102ce8298a1636f7085a074344a8d4b1d)))
(br 105
(br 96
(k 7 9 0x45481890a4af789a6c439154f95aff05091e873a893c0d2b4f88dc5c389429b56c244b8a097ca0a1cea484a0c4d5a242565ef034fbd449e0640d137a93986927227038889da1489a8215e76f51d61291)
(k 7 11 0x3fd46147413e44d94e47c748e8439c6129f212ad888a52bc7b9631315a958399c53f09748ff14f2b1312cd3244ca34293d47c74506127a9218eab636b5048c0d1328e4a14a4dcac5888f2b88f7ca4636146899d484a7c93a8e44d0a5190344d1e91888ff4255abd))
(br 95
(k 7 10 0x21c88899304ad8991139c9c4762260888a64554eac189abc8995e5690b26292c4d8242dd2f7111939ee213470afa3c9cf7898f785a8c8884593b115687bcadd24ad2707356a575760927172a715a87a188ec9c8ebdd4703)
(k 7 12 0x4b474c2492a2223cad9fa13030899d5d24950956bdc568446324ee7a7b8731c55a8748c6c7d88785a2611f0b44d2e14e227114f4f543a443d62e4450ead8d89f12e1113d9174743c4c90a160f62424fa1a1e8f0912221ceab914123d0e27a915392ef581848443ca55b13094ab62685c2481a164e63689bd5eec1)))))
(br 123
(br 101
(br 72
(k 7 11 0x7ac2d194789dac52b1722e4ac348e847c2d179289ccd4ff1bc3d89b3d63a3d52585a3cda4ac0c4b90e44c8da274745c4d69f0b4790912558c4c86a26a390344ebf1d42cfeb31fe272c18e84f2049509e4ac37024250d12b7f8ff1db58ff47c7b2347ac74c61177f9093fe3ed34650b52b1c4ad3d428759283fe7223e4a652556211e7fb4d0b52913216899fc44e6b1f3fd5af9)
(br 86
(k 7 10 0x7f2fc46d1d44ca598bfc899fe2275f17f0b2169abfe62f92627d90345d13af8872963e2c4f14c5fe3d5095fa544383e54789a16873facc81a2e85894a56121f246c7c4a91b317f88fa62ff438ff4d834e3f2111a4a8d311b1f909854ac7)
(br 142
(k 7 11 0x2141fd0aa13d4234851d58250bfc7f97e23cbf2275f236ff7c94714747d3c44cff5f0ceff12560afe0642c85a06bf3fd8e9b13211ab124aa17c8892358eaf08ba06067c840a3d661668f98442cc5211fe8fa058ea5)
(k 7 12 0x8198eff21a4cd8e81a6c4cd2786a2eaf206a5206305ea45d0321ac77f90331d361430d57892a62c7529d43e44351f9da36c70ce8bc0dfe236c17a860b1c5151b175791924b0345c8da2ef94854b392528f97e7a88d1d4b124e3b91ac1285fe42484ba53108d214750714e90a9598afc638c73a90344c4aba4a133bfd3634c63c7c63bfd4b2b))))
(br 95
(br 116
(k 5 9 0x4642a32b8c8ab8eb1d9aa06ff21227e16818852a4308ff31a526795a6caf1258194549616b9)
(k 7 12 0x10b1d647d313d4ea49c9b42a7c84a062e616ad1365ccac44d0d2625cc0d1a3ad039a81b48581c7420642c766695a469f4dd5c859032670b7a92342d7242dd60a949e1aeb0869525eae51f0b10d51c4e8e21ab995847a6ceb1c442d04f121681946b9132b122685a4e2e447a6e0642c42d73033a87308181a1a9b42b063a0b385bac8590b5eae55b25))
(br 99
(br 116
(k 5 7 0x2bc9084da15831d073918ad6992b47e070911b53848cd51b40e3e1dc46a4494a6e56ff)
(br 96
(k 6 10 0xa729eb320a4388fa56d342ce7090891de3e53bfc42c69a1691269372ccfb31bd4af23691a163ed5e4dd2b21731434919230e70b92bed3e2468ea373143486cadfe9b)
(k 7 11 0x47d4a1451f7a91f8ec0c98a32466562343bb4e3eff0ff69a0614b2124705435f6a315e2a45989b81be50b5287abed460f9529ea2449b8ec0c4fc2d5b250a52a4890f97f9de3e3d5f610a91538912956653caf09998bfd3607f7abec45d667dd3d1f0f98f91798bfd5b1b)))
(br 105
(k 7 15 0x10912b848ad4ae269b2945688993ead12728f1348a3e4abd23e44c7321cee1222463b0d1ea488918ec0c82a1a8e92b8491f7a91f75a7d4e11381892cdd3e8706d164559389f8691f44d7a49d1f44c89c7606914783aa7c95a3ef51ea89a1c47e068592b47e12081cf50a7a8ea9f10a7f23e3a1fc8f89a444fa3e23b0b47bad664ac95a267f10d8991d81a3c47606ff131207259191d4366e20a6795a7d36c1)
(k 6 8 0x24242e4aad1398e89b5e91747d3e2bf1b44c89a369b2368fa27351254f93146d2510b1d47c2d66c1)))))
(br 127
(br 101
(br 99
(br 116
(k 4 7 0x7113b4ae128111a9110a3a9222153e8e91ac1)
(br 130
(k 5 8 0x831833921293cac4ac95b053a46d2747d2b52d0441a56306728d0e268923273274ad829f)
(br 95
(k 6 8 0x15f2740d1515e992168488327e4e1333181a7447d2349d3e11a739583aa24852068d8eb04182852750e2249511f60a34e6ad)
(k 7 12 0x45c7cc6c35c642b547a09f3311830d0c134460ab51b1f1366982a9a7273d8b19a71f4f82a9ccaf4690b43434da315b3a543e5154750ba1849eba9ad0e3224c6b0d356a3a286ad85d9e6246c8ac2df61c4c18688d1c45049f8aa128e9f28914b192520912f90f41474a2524954d48ad9cce474186924aa6b75a189126a717cab63ea3))))
(br 129
(k 7 12 0x9b29425562910771825899d3649c6745d229f13a12a4ecd48ec9c2b49aa829899e3e2c4c18ea34e6216674dafc4884899d362451a414e9122b13f93d122b10e6bf2730593a9c989a248d1f45d3e27b230f99ec7c82a1b27b191b1094d67a2373146c7c4c6ce0db31ab88d9bc8c6090956c9eaa0da58a1a8acd45060b270c186a2b31a3868c7c8aa3e670f98fa37430710d6d358860c151a7cc5e7287)
(br 105
(k 6 10 0x872727708f9384892aaf3390e2172715f1b3bb449c89ccdcce43858c74eef90ee1a2b13e4989634743c5c93a3e47e2e10c8a9f2869fc344cf1f91896a4ea322a93ac6169f)
(br 87
(k 6 9 0x9cac4489273bc344891b8e91b45e72f9143b3a2e4651d7887745e3612a4898c9cac45f9631d93b449391f45c869a327a190d1a3430a13462a78cd468c64284b1264d6434fe1ac7568c9e469f)
(k 7 11 0x47c438878ad0c244ce43c8d4b4342fc8727c859deaef914d4e64695a1a6891f23241686a728717058cad4e3b8c15fc3417f2bb184750553cad17a1b44e642cfb0ef0d51c9c398771632b68838ac439a362e1438ba1c3fa9df31b)))))
(br 99
(br 116
(k 6 9 0xbf47d2d143143aaa34e70909b2fe4609b3dc36561469f2628d5063f031412363e4d54e1228e8eb4328703091a8941474eb2b4dc6c4e63647c54c6e0afb)
(br 96
(k 6 10 0x2b440da31f0892349123a77569152b5f6a30915390d3ed2b4dc148aa122348726d3e95a3a49c4dcac4253156a3447e829a88d9891522b314d6869f136224852349ba1c76064342691568d0e16bf)
(k 7 10 0x50d3b03112d321a8aa3e224f554bec91a066990334e960e26734c9abed464549f9164ed2c4e88598471ba89fc55f6a32528c861a0a62788611c48784afe86ad0f95055a7d8a728698cac98a5624451ab5f31fa592b11a214a9a0c7c2666a8b92b54bee0b1b)))
(k 7 9 0x9ba3e21a8bc15f6c1232849095e9154760607324f438eb4414e93d0e3b03143085a1c9d3f0d60afc2f5362f45ea8e3e2071f20621d7b138d90d4dc20a5f3b848a7c505230547c7c22e914b89143c4d82d3)))
(br 117
(br 95
(br 147
(k 7 12 0x1030bb478a34f97a0555d93e8f11d47cfd525693221b472b4858a386a7d3b2524249606264951561a3465a2b45692abb12a869722aa8c2aa167e24a688a386d1c68a1b554ec44243258592550e0a22227e4b0b68846aec3685542a7d1d8688d2b49f0711d53e4451b5521a8f9739289fa1c7606c1)
(k 6 9 0x11d22685842c2e3ac104697b238488a93592ace1648490d0d2581ab48483390e7581903172438b9a6c2d8228e0eb3faac2e2240c81cd48e93ea925a152571dc672a88f43c2e4b1f))
(k 6 10 0x1828c90d69851b442549151af446b055f1f0b13fa32468c16983455ab323e7d8466c71f1835b5999c59a3d3e26ac111a589138ea3d5f17))
(br 125
(br 99
(br 122
(k 6 11 0x1438a9968da5449d820ce8da86ad2be93b2c5064e4db06063048da86ad8bc8422e811c5961228bc9d0b60c148aa0a4961627260d053b42e3ea3)
(k 7 10 0x32c27d968da543e61a8a92585860c550d42eb2a324a29e36609a3050ad306429b11f4fe1615b1727f0b909174fc54c7c2b6429fc2e76254a319656c8465c151b93a944191254936224832473711a54c7c2358265c5e8a34486a4a82a44aca0b5522e82ce64eaf))
(k 5 6 0x1278d8305ea9f81c5c7c9a24fa2e434d145c82a1a8ba7e4eaf))
(br 129
(br 99
(br 143
(k 7 11 0x5fa4274ab4aab0487272a08cb306b23060a8e9050eae984a4423a48b454610e2f88728a2f2117e51d532a69abe642711413e6969156884d5440a134d0bf4f891a99c4d309168c2d82f5112255321533923a9c9ad4646c95212a30852548d3088494f4344c855a23a550e62b50e2b4730b23a8d01cd1a44ab64282b4d96a5)
(br 147
(k 6 10 0x236a50f68315a4f856a9642122c113e9982a9c2bea0bd4a5908a58284ec85053f84aa4413a5f90bd53ecb155569825550e32ca8a42ad10e21d3a42b05eabf)
(k 7 9 0xe92ccbf0f509521da74f2fe62cb1ea528ad21ce93f9093d53e15a4c50f0909f24d82f55fd0c438fe4853e5f890ab432c7cab643315285fa6c3060a2349f748c110ead5fd54a58489097ead1214f8aaa7d7ec110b2b4fe4853e10ead5fb2deb37)))
(k 7 10 0x1d2b505f7a839d4d2748b0426e9ec256611d60a445da954f170b18e8d3848ad29458a4452d1e4e23ead11a9129e8fc7410ec17a874a248e98284cf4f548a7e2ecb24e15b09438ad0ad4ec5c274c1aa9094854156a3b277a82632560a7d36bf))
(k 6 8 0x212b312748b2c14b3f59824e954892743a7d9618268bd41965f5191b4aa44598a32555a41484a4e9515b2165a963ec7)))))))))
(br 79
(br 101
(br 127
(br 88
(k 7 12 0x57a0c1548a9c66a49e16a32324dd2f49e2ad312d4e5f2868f1455399a837df32d3c49ace515b8c8c8fa1a28e2b031a69695e37d2740dea20c9ca9293c8ca31170326e1e66a22da2d38aa6481891926df13d45c0e6a22e321c49cad2559392740c96a064c62b610de3b8a5254d2274e2344fb3969c5c9592b1436f9a7179c869b447d95e36cd62a4e5510f27f2469b34e061ea2acd5414644d4aa51ce64f05)
(br 96
(k 7 13 0x2149945c579d25f9354e52723f03519d44e8a32fc43c0c43947391be2fc8d93d14aa49cbf42c346f87490e5fd0d0b34d274283a64f553ac241472785881a8c1d49981afe3a8bbd4318d39394340cd349d313c90731c46a1c999793150d2726c875f84c66a75079a49319aa1a87265471500ab0d3d66b27a89034568247c81cdd2724f2b84846d149395e6926aa1bd67305)
(br 86
(k 7 13 0x34c93a2e9d1161d53a9924e8490345e2a42d097c9e427b2b848a38c82fdc440d3a849d4871163cc5c3c93a455169908b81a12f9989c48e869d2c854f527849174d43c95f2f8aa848c9713e63a2662af12721c632474a5c65e24764e2bd2734c2bc8b4393749d313cd2c63879758508eb435789969cbe2ad1)
(k 7 10 0xf924ea19a71710949d3986a329d3c4868992567212b197885d4e49a863a193969a662a2949ca541f543318771f5a69993b444191737c4cc5686455511e33591886a0b4d3a450cc6999391f45cf110da6933272c31569a84639d64650910aeb0e2409a3272821c663033c53abf))))
(br 139
(br 105
(k 7 10 0x42484a542c5d66bc14599062d916a51af37212425d64ad4d5854b4509193a12579ae20ac107d8292ab175c3425525588818929f64eb152834c85275792d4844352558c9c4c64e2b642fb6b92752c4ba4f2121a92a568cc15d69d0795695e1213cab54ac7)
(br 133
(k 5 8 0x23c9d58b7c84a4e43aec2c29bbd5823d49bc2502212ad3058e24af52953b03)
(br 147
(k 6 9 0x2c53a63c1463c241dd830d047b049d828b13061aeb05d98e8657490d34e918f3991bec849823051e4c418deac1638a2d0c3d643491625f95a575eb314953b03)
(k 7 11 0x21e12116b12edeb031ea43b7c2b5bed71ea435d635caf21aeb7d831d824ebd43051e3ed3aeb81cd422ac7041b1e2aaf2edf6242f535caf6f85dcf48f27483a0b4543486cd5d64741e55a4ebd43051e4ebae068d0d799888abc84ab4b16f8b317658a3c848812c69225ea641509a5a744153a58c35d719))))
(br 133
(br 107
(k 6 9 0x416429d21293a4249d150f3330f243c844aa42d363ab420a7aa0d3a24e8ac3449499121504fb0593a75a6275beb1)
(k 7 13 0x9747c69cdc2568cc24f514b1fb18ad2fd374d85697f033d428e3e9bc250ec712d6385dc952d455eb07121438f131d362b4c12663a2b495a5ec784b7c5f8df418c743546818bf6987a9d495a0e47a1a0faa563aec4bca52068763ab441d0eb10b120456982c77aafe9a2b47aac4345eabf4c85d9416084ed0562f518e5052158a960b27))
(br 131
(br 147
(k 7 11 0xc1266d11692fe670d13a2fc7d639e22b2aaa461b031823c51947478d9da21f484afe065342c4fb492934586c8c5f8274fab118ebf318465114ebac3eabc40e4a1fe1a275d6b11ea4e8eb2aafe9a21a4eac47a8f54eafc1ad22c12bd32274d11ae1ed5f0d15e60b1e0b53)
(k 7 11 0x21b0316231d4dd66bcac818633c492b443c55b0375cbc31caf8e8af8487d4b5af2312f88a4621b038e83c50d95a3eeb060b1e071dafa34215d66f9761f4bf8184451524b0397bac37d6257b5de24cc99cbd231f448d5ad7638368eb3c91648d3357ac48ea124add6c186a6c8f9ae3ada2213333ae1b19))
(br 129
(k 7 13 0x34c3fa4e69ac469b047593aad05da1eae09b60c34f12754e47486a34d34b82751aeb8f84dc2454e428a869a7646f59b8b12a658a3c21cf560a0475bc428692c15ea5052b29dd648d0e9d93afc3d5626091e445254e84d9d6c18690904e92d62f51029b9bb7c495ea26c959eb275288ea443ac248290a9b24ea39432fe5ef56092f12f8886390a944a84be6311484f29b25e4c68e8fa1d5ac7)
(k 7 10 0x1ae6f869d163f091be2c5ae162d737d3a4ac69d4c8f0d79095395a764f0509b588c16f88cac4c10632232314631d1d3a5154760afe4e2fc2c6325fc8e3f0d1235784d53282abc78a2aeb8f89b8d397c84788f190890ab58f1125e1fcd358c3434d8e58a47156b8c748c68891a764263c146995e246af68c364efb))))))
(br 105
(br 96
(br 127
(k 6 11 0x8ebdc414f628dd61ee51bad1f1f10d454f648d1745bbc3d44ccc4828eb1f087a5c34f64dd0d22f31458878583ac7d0d75afc425154766e1eb1d4566248c8297b2f86a6c519624365e4e60afb)
(br 117
(k 7 11 0x84a16f72171f092dad2f7dc5c12fa9cad6645d117d90b4263e8110f49449e17315f90b43d175982c967059585fc2d118f91125f0f15b177da74475ee4e52f87885afcfb9390b8fa3c539398784ae0abf939270e72b17f0b7b80f27795d5e2f0d)
(br 122
(k 7 11 0x12b2461ccc795859c8d1f2a6979672b82bdc24f571672fa989ba6cbb47927257394e89b4ad8f0f1362fd021764dd37534792b4e92b63c0c90a2a2432f8792f25f2182bec438fb0e6b311d49e6e8f7b8ad0f223e7551a0a43a3d8e53c20e82266632718e9b97c97a6e93a1d7f0b)
(k 7 11 0x8692163bec23e6e24697c35de24b2f63c0c86bdc6393a45e1e2ecfb4ae061a28f8592b888e93dc872229c954959397dc5e1a23c95a9c85a2e63a1afb82c9c4792b81845d672b7b9371d07bc348f428ea31c42e3e8f8292317677a6f030c75f88f9bc2d0e4dd2b0bf3da56f725e1d31715a539432f95bbc4acf74dd664dd1f0b39895bbc97863cad3791bdc4dd0d42c3d3709))))
(br 116
(k 7 12 0x49c98b5c45e5622ed71de17091f647d2781a17451064455e6ba744d9f635e168f12f4ae123dc484d30b6bc344d84bd1739a1ab5848548b51023eac61a0b186c9d214e91f0b6bafc9392724e8f2124ae4f0d8790910949cea8110997a4e8f25f0d77aec35d097b89b818ad2bdf6c7)
(br 136
(br 117
(k 5 8 0x10b172568ba1ab522e4147b6b91747de2bd0d14793147d27257054e9e216b3347c51cfe1abf)
(br 107
(k 6 9 0x5ecac4855a4bd2128f1510d97ccd7a4dd1711e98cbd6afb0759083aab4995f9212670d5a84bc7b9392f99c349792f568989c57ec726e939094c5275750d97a3d7b0b)
(k 7 9 0xfb3bc778a723d8f0313731e0623c97c35de9b2568185e9ed2b2edde47cbf85c9c435de818b317e4ad1f63ab49ba1ab53a86397f0342d331d16a27b1f3bd1e08f8aaf48f89910e715985facd0242d1eb59b8859373747c454a556cad8f09)))
(br 146
(br 71
(k 6 10 0xbb20af724e2edeb0f25e24f535fbac4585ecbd3649d77031ee828a15d8d71336ba457afb20a438f53adee265051c4d12b58e5d8488a568c9c4b52748b5d7a3e4a92f4758f5132275072743b457f0b)
(k 7 12 0xfb40d0b988419f659c5cf7a2af47b8599a287a0aeb029ac47c9c616d75fa7440d7ef114e5f90f3ed365787bc14548715fc2daec721642cfb8b8f72626baf4bf9b826527859211ee93c2dd6485276bafd3a7881e5370342c4dbdc4847185b5c35dee42c6b94b1790bed8ead093afe161d6bf122bd2c61a3dcfb7890b1ae85bed8ea3))
(br 151
(br 86
(k 7 11 0x10b3dc136993c90946551133313883c91d3aa3cff5090342c8bbec8ba7642b51179590b7a90b7f893a430b6b83fcc63c4b639d6cb34add6bf0739591e216f5262ff5f8ff13138a430b6b8ff0eb0343d36c70d78594528af17d86bc2c4dbfe321316bc2c98bfe2a089a2c8612bd)
(br 76
(k 7 10 0x454759d48527426d1f4ad52c71317c931848a2aa2fb828f14c62abd0ff7d9ae43cef12b8492d7fb5d420a6a11c49d1ea759ae815987da1cd73ac3ed0ef5478d722a40ce28f11d588f950875c751598bfd36b521238884caea223e3ebfd62216f53ac47e0a8ea2aff6887fc5481c75e2093ad6128abfc4dc0c12a68c54922d4f57cc2e62bf)
(k 5 8 0x17eff17a434ffa5bbc5e8ff3d57e59c2c1024e9e35b5f8f747d66eb0ff85a1afb)))
(k 6 11 0x22a8bbec8aa2e0e3154653675868c55f6ff18e274bd2ccc78190f16a2958f177dc843d4d7474ff45d8e3fd215ebdc819f67893a22dfeb11ee47dd67d94b2f45ab5c5a97a75c7c2c62a8fbedfea3))))))
(br 117
(br 95
(br 131
(br 129
(k 5 8 0x495331460f13e98c12d1e5cd0d761528f27446952810b1aa64af13592543c788bd5c99d372f)
(br 134
(k 6 9 0x28c73a98a8982ffa1c9ca387bd4ce61ef5331cac929514660a535fe454a8aa4889829ba3821622789829b14d3a97a8284293a4b9f4694ca0e1733)
(br 104
(k 6 10 0x92a748aa4ab924af104bae4bb3195b50d491e2992f5472f0b925a93bc5062f5470b085cce2aff097256466668b319274954624a8acad274cce753)
(k 7 12 0x14540c74206a2a09e297aa72523292c14888e2425fe03cc2e671510b51cb5e2bd1e254527a99fe274b93c4848998ea0aff419251fea99d418355a9c14e60fb5324a84a229d22244515a18a894354e22713e87b1c5ae8fae449d250e315a9bc48fbfcc72b))))
(br 136
(k 7 11 0x2e60a81cbc5ca5628e53a7482ae6868cc3c5c9e31f12b4e97254c4e973314ae0650ca1a6620c7b0aaa3a3c161a4ad030a3a3c35e32721e4863e21a831ee4e24e8f2829d2e4f128649d1e519273dc34ea4344e9e21ee1a8340c78acd0e13ad107b93c353224ea33c48fa7e1eca393c357b0b)
(br 96
(br 134
(k 6 9 0x51cf714391a8e2d4857f9ee9b26221e6a26290bdc87a1a3421e8e48442c95ef0b20a15495a9298ad498a169a414990a32aa7485928874168727)
(k 7 11 0x1251764864ef50a1c9521878b98f8a1d4cb993c0c4ad0f4bd3648cb3cbd0fa1c2427642939431025c93b352a7279294524e7328693a74b995c1497a3e47c42a743aae68e47490a9b31495ee47d31106275472593c2c49e8682943849098f903081cd4ea4cc7662ff))
(br 146
(k 7 11 0x813c497a168f1169f9ee8520685a1c5051e2061b0512f42c72a09032830b415469d2161e30f12741c2e9a10681828819d50551ae45caf48784ec84939c6061c5212f61624f0378ab435c7abde1621681a8aa915385a0a24e9d819c6a240d0d9890f434869274ec2da213a51c9d0307da8c3de299)
(k 7 12 0x58a430f40c274b991c244c4a0c65214e919455730b0f785a4e1ef313888aa2d62ff03c92140c2d0311940903484e309a68b9172f13fca1c0cea1c4a4a060a1fe42de31f5e90342cff13b211194253a4c5724c5fe710874e87340cf2b121e85a06f15688ea0ab123ad154495aa3093c4859278187184cc5332f)))))
(br 93
(br 131
(k 7 14 0x12f45c8b892a1d05213174087dc5d1f451252be4b9f72f318a49a32f3a8235832b8287d2848f152fb8bae431a2a968a392813d4ad7e065ec4495c545c94a54c9519979154652d8583ecee40cd67123e2ef103ee066395a4a162639992b4cc99c662e4ce170d)
(k 7 11 0x599f65397278850c1434687110d1a19f72f478829dca712782a3c3aa0ab9026e872142a6a1dd2b82c35830f0fb868b30a992bed1e20aada16b314e59cac47a4efb60c5c42c9b10591a9e861dc1e25c9635b8cc5d6610245d73090319e4ee53966f124ea3a46254b38bc3656df))
(br 96
(k 7 11 0x10745c45df68f88bce60f0d20e7d9074dbfc2467320a8325616c83a1882d0e467f090c361e95a6d4edf28e42450d0b0d54c50e132f7b90d8f882ae4a1c34414f75ccbc9a92f37e0a37d4e50d357bd4e1e2b695c3495c15038b8ab9bc8352c50d06f713a5cc3e16b3)
(br 94
(br 111
(k 6 11 0x24e2e4ff4368628e84ae50d0f291a1af13fe56a710d8b8b90e290c3487bc656b31258589ac5c2547999c2c9aa7f232252b86b5c4448aac4a35c849e72914461a49de307)
(k 7 10 0x3fcf71e22b50651c7c4dbec3fc8fce42c4d17f97315a190d3c553071ee8b9723dd1128e1a23f1178acc9387f49e5642c416727183858c55090e249d153cc455a2149c8b5939334e5274fd0a4e43cc9cf7111279c939588f722ce249d3988c1e1ad7))
(br 104
(k 6 9 0x23e7dab4a30771f48350cc68b87ba0ceb0721a85925217110974e9732f8789289d2e65f0f434085a1a8f2541c2dee13a97a64ad09d3c55b1909d1ee8592c2e2eb3)
(k 7 11 0x84a0f3f07988cac85cd425691a764a0df3cc65075ac348a92f8892b848a337e1a2e31124e86953254560e6315a089919070d6f90907385cd4b3978ad7b891c3535519d49ca2a928b12133d478524e6792c55a4952f4f4b16fc5c9387b8884461b275192f0e32b49e0f05))))))
(br 93
(br 111
(k 7 10 0x31d370f1178692d3061eef22f071530eaafae6123d45398f090ef2787a0e49c2e5de2130f3b9cc1bd5f43ce6b38bcac47495c24f55391d287093d43d686426331759945213170f150be420b5193a123a505a2c360f230bd45ce621f194791d11f090773aa2eb977850d724710d93c8e0e18e754148741d370b)
(br 119
(br 92
(k 7 10 0x10f49c87cac41e5b0b18251e5640e5e4cc8acbe0e1e64e63085afc93cbd820ef3342c60a9b275184565f03103a3cac3bc2c819094369b277493329649d7f2f26696c2e0e7505fcac38cce0e1f6454f5a9a86454f54c6667911546afd8317)
(k 7 10 0x99c1c83c2ca597e242a11ea792fd831724e22e3ab044ad273aba6121338490960c5e8a812168e8bd45e4e49d0b0a360cce1241c93c0d0b45dea8f2661115e9e4c1939034cc4ccbf60cc53649d2f0389432f0e7178392f45d833384860ccd5f0d))
(k 7 9 0x4ac9892529f2f4785c96d0f74a6c7a840c9493a8c3e8eae95cafc2fc84ba6462e42e6a284c9c5f8f238a6e5f071070a6c160ed12964e14649e0a8bc1dea44492c150724685a0e41d0593a8c9390791ba572fb)))
(br 125
(br 99
(br 81
(k 7 10 0x2a63eb92228ab5c122c18a8c1868c13460b2720e283438a882d04a94d63eff1ae7f9ee2b47fa3eb99a8c11fe6bab51a41490a1b4320ae94e486a0b079387ba25532311f27e4d55a68cc57218256c94609325ea0b07938525337bc951f0ad3069a5060b277a88ad0c2f65a8ac1dff0b)
(br 65
(k 7 12 0x1110af8a8af8b8f592a22ad10593b047f95e8fba4918ff9992b4ceda494e9548f52627ac948f9fee99a92520ac128ee9939ec7b8ad7492724ed1829ae494c17aa3c4c868c54579177ac855a15f2117257c55d21d2b9888939153a9254562eb91273a87f8babc4c457c862ef560d0c3dce95c8953ddae49d2d254e97f9ea48ca8ccc3fe6691aa468a8291c9e0b07)
(k 7 12 0x21f351d25691a11e83d4e167315a4685c879569ce17332623a5fe414af3fe0f231fe48d5e48d1a3fc7ba42d74282355aaf15ad70992355a873a62a1724855a5515a5c9c43a5721ad5a8d39d0c2233742c92c1c4a9d290c3ea6217251ee3a6232d0f53fe5a92c3c2bd2a74c5485c8686484839ff0522a90a348394742d0592931889e666485071eb0f0c18ad1e06414d71d2ff3dc749ef4320a7bc1e469b)))
(k 7 12 0x7b95ec11d245d1560828e5b4f88ae47ba221cc7ba2c1fe7e435ee20a9724af749887414f7459c4939ee0e45c58c5511568779399ac551124e91a5e8891144848a472783c35462229707fd0e7e2172528647c4438a230799a2c4cc734c92156abc92a0a8383992642c950786bdd7ad7))
(br 133
(br 107
(k 7 11 0x2048f2c4a910a50d0723d52f71fe478ff23c737baf42fc87265522632541c2157f115e888a4269222909e4919c55ac70ad4b9050eaad7b9331521ccea82bdd7208f4862ea9102495054560e1d622b96390712f331150f938cb60e133b6cbe22c70b18ca422e64af7047d0d332d92e0a91e6670d262ff41b7d7a9313225f09748275d2bf23a92ae5eeb3)
(br 99
(br 77
(k 7 13 0x81cbcdf084a2279568fb0f0b6238f5878848f2ad0f2c17f834932608e2485313cab41e4ea43ae5be16c608751e55ab9075569328d7bd0c4c8f14c55a2e4bd6084cc9484c442dab89e6621e612ad105479313cb0607371fe8ea6e4743cbfe470717a4c91d8398241cc17f85c97a4cc951130606bf)
(k 7 10 0x1193d61e9b8b912f5ebfe0e20e60ae45ebfd7e930939ac35ab4f517aff8f8791c5051331d3d437a47270a62f4d6ff838938bef52c693ae417a4c9f65e24e969e2795560e1f48aae438af499a1bfd7ea3))
(k 7 13 0x489314b53743e230909bc0cf743e1245c8729e755c8a3c0c91a4af743deac11334b84c4faff12eb9518f527425d26b98787f9732f11625e5e26ccf37818274be93bd413a3a5253c92f634983acc5250ea8297b2751ae4988a1a8d8226a7574bfc408a9479721eaa9214f1838813fc8f2e5d22d4851093690b0560a6deebf0998eab97794f49c96bfe0edf)))
(br 129
(br 99
(br 77
(br 149
(k 5 8 0x48dee828c15f9345e8bf4143aba572414bd60d542b4df2da942631160943568ad3a488c157279)
(k 7 11 0x1832f26691a5e48cc1121978e991d4662082a4cb63057e173333ccbe4b4f20a90882c94569826fc86a644490982f5182a69154c8c15ecc48ac265e305091ee2f6671f65e5fcc6473723a2fe4a2a4b92f4c10ea4ca347aa3a58e12bf23a889e65e43484ba647070ea5e91147460c84c67f83057f1d15a87c84545213c9d325a9892ae51d3fe9743))
(k 6 9 0x14341c1c4a98fa0e8314353d4e182b95fa0e2a47f9ac3aa3e26315475febf41d474b1725382f4e2b95f887ba5ff2b))
(k 7 11 0x7525f093d419e5e91a6c2972f84892cbd234daf4256ff45850e8e87778b91727abbd662048f25e84a3b0d2be43ae44e61eff4d8ef1224addf0920e53d6641d160feb395ae44593595bfd7adf24a849fe8ea561cc8ba468ea4ab9286f51d2ff4591d125608813fcb9749452e60f234d822aff35a8c7fcac41d727fa2c2643ca1453b065e2a4c12e474982ff338c12050d1d2b983a6ddebf))
(k 7 10 0x399ea182734d85cc25aef71214e488c554b57a1e43deeef0d69aa3235cf71726b9ea6b778af1e2bd286a79deb935e96df0609cc9b15a7490907174c357a50d0d5cb5dee1e2bd3d43a97ab90755c8b94657a2e45c8716baf61af7172849356090d212b96bc5dbf2b))))))))
(br 73
(br 127
(br 101
(br 99
(k 4 7 0xfa4d515488859f63ac1095a3a9b60a9ca5)
(br 86
(k 7 11 0x1431d63284bdd1b2322fd192273534e3a2929c9446f97e7bca51a29562236698d3a991b312328aac52b171be28685b7e1245c9ac4dee21644e6a6f087a1887262779ad2c53a6afb8dbe410f1910f157589122c858d93522626aa29fe372910a43c65eed1)
(k 7 11 0x1eed14da9cbf11d7ba2a0fb41e731b475f24e51d68833bac344f5255324653982bde5614345c74d71f637e873908b7b8238de8b9cc6446d1537e3a6b8eb3dca9a86df9ca34294d19c9aed38bac4464b14be72182df26e97bde3a34c69ac42c63269c762e2373913250cfe37d3645d3769c75f23ac8689b1fd0a2324dafc419fe962176750c3b94b5452a9b78bde56b5)))
(br 99
(k 7 12 0x50c549f3070b99c85e9315cce4ea1ace948bbc4750d4d89b5f94b43c9ca2a87a3a9b21e3063abfa191d286989d31b7788ea643d5054d90f53b043c90d4153a54ba65703011535cbe969db5d46608ef8db4c26d8237c41e32852654a4ac97bbc95a3b0720e6fb5d5241c41d824cc75470b)
(br 95
(k 6 11 0x3bd5a3e5aea312f1152570d99c1d2e518ad3a61e22c68b042a27995a3a26b195eba5ef0b14641475475827491d23aef56c0c8b8abc361e45d5a16240d830f2b421245662ad5eb5e5ed3)
(k 7 11 0x15b373ed0711d4655a8da0ed10bd3466e45df683b0408ec3d370353842e0e23294ab626a311b819d6a75eb7c434ef09cc55de2731586bed460e98792b7bc2c56a0efb5eb5c8aa32455625184d9297dc3ca31194d9de7dab44651556b5e5e15556bbcfb8d87da3a9b2a226e3a8f1314d9de7d8fb51ce414247c75de7dc6c9b9f61f72f77ab56a17a8682c61ebd34443c0e6e9b1174bbed82d3))))
(br 139
(br 105
(br 101
(k 5 8 0xb11a2ad12b84a3a75a9cc715a27499a2b0d58b5c2b612bf)
(br 141
(k 5 8 0x56bec8790f23a87a147dab56a424205f6eb60a9c438ad5794a5e87dab576ef)
(k 7 13 0x29cbf17e6b8d75883c5aebf92a643de56539de5f84aabdf6254b12fdaead1092bcd75f8bf63ba41de567d94e5fb04849d621f2b5384a55b095f93b4addf57060a9cc79593b1d32b77856aec889d2c76b8749d6b515a9dabcc17d99c304c79d884b06564acbb7782ed6a43d5b09176af5f8e9264ad3ac56abdf63a44ad8e3c57e990673c52a5f909295295eab5af2f)))
(br 101
(br 133
(k 5 7 0x4b91ef731c4798ed70ad7b976bf084afd762c4a58e8b12b5aedf)
(br 70
(k 6 9 0x1eead1ee75a9cc71d65d98ed71ae2c5768f1eebf107509435288988f7aaec2b2f5459f31d13ad75889c92b073dc7abe55adf)
(k 7 10 0x63b5c2f91e2b57ef7166508f535d6217f091eaf956b7c759ae2bea5bde3a3ac9cbdc35e0adf5888e88f37dd66bacc7b92f7dab44e5ee3d5be6bac4e3350759bed74e847bac8ebdc63aed4a3acdf1022063af75a8df41d09071244d14ebdd5a09d6b91eeb20a52deadf2c2a98eb86bdd6319)))
(br 93
(br 111
(k 7 12 0xaf0b1878b15abd4a18f123254d6dd6b30a1a590b1e23e91e50885d2e1aeb41c1c87a76284a53995eef077a84f23d5074352a3c5622a519435d6263530e74343616d70a1409e24252d2047aca4408b1479434514583bc4ba2043bbc443a3d6a2c34b86c4c2d460a3c730d738bc55a227530e7451196b92589bc562bf)
(br 119
(k 7 11 0x57cbf1155ca5c5a91b35d521cd1b52a14107af9f6b935e5e2d5094ce263d4d72bd2a44c8aa72d72369287d9cabd628f1f6286d72667dabc43cc2266a1b5ce21cd430994845539b1b5caf143094790742c58c550f12288c25723ec950a52be1e7dc843bac636ad)
(k 7 12 0x47892aa69eb32fd073ec3ec59b04548a98988d2a5f68f5783bcbc8cabc4642a8d2a942d067da3e0eeb07d84aaa4b13f97e7183832865125a4c5502272650ab154a8711557ab11072562aa11ea162833ee2a2f64aa94781556230a54bd2a43ee1e8490f4cc46bee2b291155f952b90ca464ee50d2a14b4fdf343122a992897aa4a4a1e2c5f7438abc55ad7)))
(br 99
(k 6 9 0x4bc2e4a58797ef70f9a18f5475526fc6c9a859cdc35c1d524745fa1f3b46e870302a4a5a1c3d1e3057e256f759898a4a992965fc1c54b7daf0b)
(br 95
(k 6 9 0x15af707b9e34b8eb7c6fb5c6bcac1ea5cd0d5a1157a839a3612ad286a2c75bf0312e3a61e304e913a6095af5182495d24c498d152556ae5ee212ad6f858c3c4eb7daf0b)
(k 7 12 0x3fab42b552bd10d23e6ac110f858a90ad54abc42ca94c91e4655af7688a7256f742d823dd0f21e9c93957c6ddeb3057c6d1313958bac3de122b626579ea2bcf527286bae6ac159b7c1170b598eb3ed5e2c457c4cdf04ac44b1242a957beceb0b987c2d7ad7))))))
(br 133
(br 107
(br 99
(k 6 11 0x196b32e44465e41c8f3bc88cbc88b7e5a12a43c461e262611255ea15ee43c8932cdf90a94174872a2a0bdc7ba664a25a8acbc37bde0e2552d43c86c85bea9)
(br 92
(k 5 7 0x1333dc569162b52ebd0ad3a55225ead21e84a2ae977aec8791525e95c3c92bddd2b3)
(br 94
(k 6 10 0x21f1126b190bf749bf214946986997f333b8bb7792d17e69ccc96a4b0fa9a3c2a298c9487c4532425d20ff1329484aaa7356884c3cf734d1f370d3998917ba2a155521d297bdd670d)
(k 7 12 0x1dce6f725e8ab4cdf0d337d2aad0feb324277a1e495be54c8490fa9be4509334be9a43d2d9dbbd1e2668a9e497b4c4869a55d0723e76a986aec3a4df4091e25c3caec455d2d31d2f78687bc4c8f568b3087acd0d3a4ad9790d83a5c3dd668524a86b7d3abf))))
(br 99
(k 7 12 0x173070a35cbbc2cccb97a0e6f8889332f28ddf5520e2764dacc65932a520e2cd82b9979093dca9222b9778b95fcac599362e57e32cbf6fa0e1724452152d34548df2154b3b136bd77aec37d114d91e599113057212d4ad2177c44c137e122a31b0f759b05eb0f0bf41d4628d7211ea318251ae4928b326c7ba3d0aa9236839be37c54bde4a28e22a59d859952f728c4dafd331d)
(br 95
(k 7 10 0x5da8c87a7413b07779076f91d7bc4c97887cbd2e2d469ab66e0bb968818abbe0e4748ca4a47ab5eef521e10d8eb7c959debb8390f0df5a9671d7ba6c4c5be37d763d61e1114ebbc77a12df56a1c4ccbb838bb5190322b0f0eabb7489721c77115a0a22590fe4baf55a41ca325668b0492a3ae924a779255eab5eeb9)
(k 7 11 0x1a286a7e12f99a5af965c1c87892af55a25e7f08ecdd2587a3d826981367f95ad43d51395a3ab112a1e2f9344eead07f9594f8eacd96f70ad8188da1e1e7b92f4b88ca22445d2266e98ea2677047ccd2d41c1c8395a3a97a975dbbc23d5a1de43505106bd899dc86886a6e8623c2d642f126a97890aa67f0d89a1c8681de1b33054c4e5a8ecfd07075d8ad11d5a9770d0f71de6284be596df))))
(br 151
(br 107
(br 125
(k 7 12 0x3dc8893986b4cad1298785698c9b34e424449fc4c154af56c3df2445de0ad94c3c94c4d522bcd31a6a986aec0ad89a0f2543552445deb90eb21af7428f70ac97325a8a430f548a93bd2e1528f10fa8a7ead5d95e0ada8a430f4345788f5295556c45a6bd)
(br 137
(k 6 9 0xf91beb31de598eb54ae44b9195790927f0d6f9d6bd1be56884a5cdf59b2c5e8b32f4f938894be51a3e49f8ad95bc5520ea5ea521d57309778ef2a61abb)
(br 117
(k 5 8 0x25683856c3c92a2b075caa4409965cacc94a6e5c8d38482ce6e4a6570f425ee2a60ebd)
(k 7 10 0x21a8525c4e92ebf1d2b9222c721a2050a4b8a95c8a943d8ef70a1849093e50d0ad9f856bc6a22b6132b8785ecfcf94342f92e12aad5f93f4242da71c1d461f2b83aec435766389512b86ac4c7109a188531c6fa74978cacdeecb1624ed7a54d0d5d8a944488ced8e21abb1294c95abd152c79584ae1ab10ad95af44ac4da570d54b1dee222bd2edded3))))
(br 99
(br 129
(br 77
(k 7 11 0x5e9079dc545ca631129e3e66f1b22a446a21e6762e4a592cac23cd122295a95661a29d4551b1d32b5c9d44c9823c8b32f4f5182b94248e2a5a6910a51a3250c6855483aa3d7210ab30bf59ced822a4df11e5facd331d14341e3a2447148459b05eb0f1d287838ae57ebb)
(k 7 11 0x77a2a4dc274eaef8dae4598c18a85cbbcb38dbd42a4d62a48da22b97793b46d4e554a522a8dbd48db4566911432cdeb0f20e8d8b3294ea2a4bf2cd32139445deb9294484d15391e41cd6a90d154ace771d20e295de2e57e29425e9eb959aec598bb848556a268aa5ea3bc839c41de6b1dd52e911ac15c9254443594e59a1459a654b2b))
(k 7 10 0x4c50d32c4894a53dea21b4f0f948a3b374dacc294bb8485cc343a9be5dc24599525dbe636ef0a288598c36361459b85c9d61b1b9c84db4ccb8e8435529b29ccb0ea84a0ab395bdc22a3aae4bf9984db04a514abb65c1c9584d94b376f9763051b22260a569b18284a9c57afda70f))
(br 119
(k 7 12 0x8197237c43c6d2242448c6d5ab309737e2616a1c5624ca5ca726c2e49d2d8e6ad26e4253a3a4a0a22ad5ccae06bf10e4ac7aab49dc754e222852648f2b53624488a95095e909474ad5fb4c294b9818486370323689c345cafcee14b29434426529dae52e252868516672921b3b5ca5c1f626848b19fc8a96a975cafe0ebb)
(br 111
(k 7 11 0x3e50d43c59d3759bac43cf726a26aeb2bca55ecdd66167212629bbe42d63a5dc35971b0bb12e82cd5660eebb1353b97e1027759c3d7a2f45fc750f1365fa1e26ca943aee1b13086c3d362269b59838acd7a1eb0f21b1d26d7f03)
(br 123
(k 7 11 0x68c1cfb0913060a292992b52129290a6ac1878ad21282b0468a5e564ac90929485830f7dacc1ad4e2b426f2156a3b034d8bd10d60a9e564e4ad434759eb0f7db4c869660f53ae32b39c825e1286ad47594a43522b10eb3f9194bace5626cb10ee2b29ca45625ac34b38e884be41fe12b33455acb)
(k 7 10 0x4797a60acc44cfb5e856af4c159abc4451e7d89b15b2b3ec1f6f540b054ed317a11f196893f12b68a06971a281a3d760ad7c875ab4899d6bb68a5d97072564ad0d5d83e54e868bd3e50d9bcec4354f2b053cacbb2b6127a90f474bb4dc0da6bf))))))
(br 119
(br 93
(k 7 11 0x40c434b988a5c4fd0d89921444df24258ba61ed722210f6fa96425f8b92a5d2c70c787839ab496ae486972b15f8832ae63c3c435622e626971722e67e968b3ab612bf2b91d2265f9bf290ad11da2a5a715fae443d3f424509525acb6268f0a974b1c08e5a871b2a3e2631c4d9728f74c6ebf07)
(k 7 12 0x4ccf72230f7d972d711343d0314e4f66f1b5eacc41cdf8988e8b1475331121ee90e64451d5cab484a4a5150d15ab98ec1c569411255895b458eb7e06bf2123a61a1720dee948c6c2a5ea52c945494b210df54847aa5ee5fc7606c721e18f0392847c250d07b87a06bf10d40d52c774823df2872c4c70ad818f6bf10e538ce3e51d47ad6224dc8710a56a9c74b1e36d3))
(br 111
(br 129
(k 6 9 0x8f152a72cc26d66c113790892a42f54255a44d4314e9b137458eafc54892a3aa9478a95397e2a5662450f2425fc7536c7)
(k 7 10 0x1ae17aa735c8cacdd70f18e0a998f1da8b2df3070a75984d4f99bacd7a296f95d8294ad9bc849b82c4df5183be59614acb1198494a4d854d3deab363c6c35d760f16bab57e2ecd710e6bab5962fcd72ed2a11e8741cd75482bcdc389529713f82b5d6620e7bab50f20ebb35d7b13))
(br 107
(k 7 12 0x8c8a323d5288cfc28d521154855e9fc9423da7115e8d32b596fb07d9a7253a4cb868bf32e26f70af758eb548ad6592b08aac6321725f21a5723d533f5d87c8b186aed7e26c92a2aa9177195e98f0708cbc5765c8fb2cc78aee86162bd2fc3e5e22c443aa61abb31e0e3acfb15f15e568caec22a42cdc7ca3d7a63b4e220b186aec63b4dd30f)
(br 123
(k 7 10 0xa921efb41c4ad361eb212124d90d495732b0e24da4a2e4f521a5ca6e0f1d81afc47846ce4a98388323c3063abf81b1c45a1a2b5a26382352f2b31e9e4751e2132b0c74dc757ecb0c12b4bf818c12b4bf849391972b868e92565fc3495c0e3a17a63b045a97e63ba61ed3)
(k 7 11 0x43ab495b1c1f6af29dd608f889d2444e943afc23e225690d40dd23a57e40c47c3582a76987a85fc7536c13a44d8bf888f5608af74b4d8f0f02367e11b3f68a0623292a3b3f54a3c08ed18c88f2f4b954abdd62364b9bc789a27c90986afd962a43a636928a98ea3c8aa3b0f038ae65692a3abf09b5fb2d8f07)))))))))
(br 94
(br 127
(br 105
(br 96
(k 5 6 0x1090d31556a5c21e1e24562455131bd5a9b0ea26d222455aa3)
(br 141
(k 6 8 0x8990f7da3e47cfb5688996c630ef48a1d1eaf0ee3bcae63953162ef15dae1d47dc3c2c5ded743a6c2c4f977847c7cfb4e4ea1dcc726c939e27c8ef9ca3d2231c589bc23e3e7d95d5aa3)
(k 7 11 0x9511e4dbdc8c92eb116252dde3ae3ea31de4d882a3c9b48847afc546269b3ee1e2169721287a6dae131759f6425191d68597c7535a5c7da3c8a8ef8987f37a6d5a3bc7d87da06c222a7d789d4899f6778fb4651e4da445891978863bc45798ab5472f)))
(br 81
(k 7 11 0x1073ed1f2163ace941878a1298bad5abf10647cd618331263234d8711de4c5367523e911d2a1a3e50e62ad091a1a3e2b662f98d9151294b60e8dbe5f63ec9b136bf23e7da0e9111983a3e5f9f647cfb43ab616c70a7a192908396c2e0e0ae710ae8308741c2c98a3294ab626df)
(k 7 10 0x954160e415d2c72863e4b19597e15a388ad85b1df68b0a92b96241cad20d5e0a925b0b41c1ca4a6284ab57eeb12218e1e20a910c70f6081d66f155690f12b75c1c7ba06e95f931305234ac18c8798c6c8d90e8290f74bec295326088c91b98a54f75689930491ab50f0b6391515197c3c9492f2c6631b08cbdd5a83919297318d8a8a6b194c5d231c832362b58f2343c2dae9b)))
(br 133
(br 67
(br 107
(k 7 10 0x434c70951068f5894a2268f20d524251b12f39b1d5abb236408f76390d236879dc554a58dbbc56a22c7919069b22231d3231d1ed3131262619795a24a84bddd214b0f8892f454f78697216a4292f43d769b10d4c576951de90a94545319a92f8687377a6636b3)
(br 93
(k 5 10 0x41c4d9f6c7093a0e0e1414b5313bbc4ad1462a61a45c56cfde28305495b3f41a3e26df)
(k 7 14 0x23c47a44425de27e969dc9aa4a93a634f41eaa4fc8fc0cefa3a0c2c4911c57222de2ad0974dc4de4aad26f0f7b92320d4b2264de12f70ca435070327e81a375511184ab4445724b6130f77acc478b31668f4890987b4c3ad664d8889274b53f83bacd321a54b7d063ac84b4c75bc4b98784844ccc5e2eb56afc23692a22445f6a56990f4d87dae4425de9b11e915187b8fb91a6c779238f91f7da8d5ac7)))
(br 43
(br 107
(k 7 12 0x10f37c24aa9265a6bf023d4d433992214469a451e22c34e2674a3d52242969be28721254e987a2c8352aec0f78dab5221eee946d2a24af71171b4cacc4598e7497e22c7bb1c10a56c3e4243dd3533990631c88863ab51b7b91b74c3c9788da4a99122ad7b9d2ef1ee4951174a3c8691e3dd5263afe6611b979ef3707b9fd5a1fdd34b2fd669b)
(br 95
(k 6 10 0x4bacc51d023a95ab90434dfa392d83a0d322cc59ab52e41c5ca1a2e4eb472b546eb089cb474c25de0b33ad1c92c3dd631d2b43dee9b)
(br 99
(k 6 7 0x2b48b1de839be1cd5abb0d356856a94b98388fa94b97da8c2072b41e5e3ed0987898a129521281bddde9b)
(k 7 11 0x25c92ab426e067b89526c84ab4fe4bbbc83874a9425e5e46d2a23c9774c24868a92949b3b90d4b8a92b49b47c4ddebb048acc97a5c938ad89a3deed311e10647c4d522268b1de838f189a54908f1899d2835288391ebb11f44cee47a4422677a592ead050d7275d1e3e2ca56892a1a77aac9e2644d274952d83a0d46df))))
(br 107
(k 7 10 0x11e25e8f56b4c4a863b4d32bf086973137594721a63cbda697086a36951068f5887f46cc75289092a97b1ca19a68f56aec2b5224351b4a90d1354c52f3bc6d32b30e94961e478f786935434a99fc8f14f91bbc909214666a4d5df0f8d92312a48d437bab58e9b)
(k 7 11 0x11ef702a51f2d25a8da944bc25debb08f7bb4c1dd224190720c44d2a7723d76df03aa8e2625ca3bdd3643c1dc75a3c3497a4e0a3889dc97a39154352d83bc5d641c9b28c2b5d6975cafc6995a518a1a3cef2fc2b5de5fa8e1215a3ed073bd22a35c90f262ef08f7d9df470ef519772f528bf12a56a56212a33dc88afe8eef0a30aab948895c24ea50c8f3bd5b2f25e84c3d36c7))))
(br 139
(br 67
(k 7 9 0x1f231daefb16257bac26b1b6b8c12b460ac456cbdd64ed4b21e4bcb17bbec878b99c9ae3ed5b1b77acc2b5077591b41c50d1354a3c83871978a97c962ad6b858c8c35d1991c1c478736b8f941d0c3c55297882a3cf158c4dbebb14a14ab38d9250ef59a44599df3911b598f77dc3c5f98e8db5d322cd82d3)
(k 7 11 0x1d2b92bd0641c8b6bbec132a957bac25c95265d66b895b7e324ecfb172529af1b77acc7d9d62b4549628f6b846d5a911ae58a268f778d70d744d5a54cf941a442c5ae2b4b189a3dbebb15e6387dabcb39788f97e77967532c41e2fb578bb1e2fb4bcbd5a21297608b30997dabe36d3))
(br 145
(br 67
(br 93
(k 6 9 0x1d70f41c49df6c70fb43d5a3a61a2b456bed8e424fb8d90d83b5c549192a6b6212693e68646c54b1d0d6b881434f18991b3c4a2c360edf)
(br 107
(k 6 9 0x1fd325494eeb0c74cb4c1cc7f3d9a61edee29cf73be36b3071107309fe5241c83aa485408eb34e1a4bd0f4d42ccfe429530d1eeef8d887a65113ed8e9b)
(k 7 12 0x3ed0f11152973031117c9f6af0a389bdc5295e43c915cc6c5790f4dafc106ef21a53cbf0ea41bbe629b81848906a31de7ba6c11588bbe8e7b8832a63ead7db1c5f841cef47d5b3da0c77a0e418b189ab546df058d0d4e3dc7f0f156aa55e44429ca986b7c84ab57eeb17e226b37b83da949b28c31d37391028d98e86a45de1093dacc77b1d1b4361ed3)))
(br 61
(br 107
(k 7 10 0x23663b4d323acc748abc0df959fdd6a718e1d256c3cdf287074aaec7ba124465234e1a104ef8d91b434b9488f71c4879ee8dbbc94a36d34cacc878eb3dd0f1a6759fc30932af948af34ceb8687d9ef2f14e90a6a5461b0f1663dce6af1f6879eeef8d8f73ed8e9b)
(br 99
(k 6 9 0x569319cbbc43d072a34f262ef4dc0c7790f262ef4db4c4da3e172a31d27ba6dde2a4ef24282c9d5efb0a553846612a76f9092960ebb)
(k 7 11 0x2cca707729d1f0caf775846d0d3bc3da6af1224d95e2e457a9cf759bbc15f27519661029b212b37b84da130f3dda62230f4bc878634ac7797c2443e4af775afc2a55e11f099a3cacfe47d2b54bad4e2547720e53a8e831de7ba0e3ba454629e89bc448cd4538f748c6421ea52bd4e7bbbd662cc939dc849d6a722657a4e8cc1d76df)))
(br 124
(k 6 9 0x18f03227251361a66ba6d332f1137b893c4ddea318e7b9df1b1366b852922a363c1c5196635d76df)
(br 88
(k 6 7 0xb959bbc779eed30f7518a760bac7595e5d96624546df1a65992234cb34c8ad3a50d105435331b41d36d7)
(br 52
(k 6 9 0xc72bc578c153bac5f98e8b17e2269957b4c6f9de37d1b265aeb30df35d22bb17e34dde2fc56b4dee43d0943498c6c7bab4e941dae9b)
(k 7 11 0x14f033ec7bd5c779ae7bc6c31df63edde7ba8c49c51c66122cca381b7c458fb464ef51937070eb538df17ea9458a72bc46dae6facd2a20e77c6c83a268b2ec89bad463bd0715ad74d8a3182748ef31d468dbec37dd652c0c7b91b26dae28dbf091193bd464dc1e82451a65d899598ad2447b9df1b3eceb18ebb518d31a6f71a6ef0eabf1d2569314c89940b5d372f))))))
(br 151
(br 61
(br 105
(k 7 11 0x11343ace1e2b50f7dabc59cb354d0d87afc43df659bdc47a720e29b10e7bacd2249d1311f095682b64e8f0fa975dbbc7b856a3caf8f97e14a7511e38a4484ab5dec71664d8a52bd1e11e44a942d4ef7da6c4d90d488c744abe22454f71114855efb568496a30f113a8c14a8a63090fba99f277c4532d7)
(br 117
(k 6 8 0x4a68639b5c839aebb1ae41cfe44c56bec455e3075485c9e307286d73ed36af12b15ed782899a87490a33c95f531372b838ad4ac6ba6e12bf)
(k 7 10 0x5688e4252e87b1c14f0f46cf739b5c15aef20e41c84ab5de50d073bd37036385ca12ef44dbea3048cad132273512b44d23196f853c6c21d2246c9b3395b033ddde29c8692987bdc4b5096f95f1310d43d2221e919a887bdd3677c6daeb31432a51e538539670f0871dd2b136f859a870f41c254e3136b8a54246ba1235c88903092da54849ae8f16649c7735cb640cde910a54260689a5ddebb)))
(br 105
(k 7 11 0x3dcef1ee7791b1de89a6c5f8f759bac77bee8e750b37b98e1666b22286a8efb77a442271b4784cbad7e26eeb599f644d3b31d370f2ec4d89b8d91314a54c6c5dbed1e137759f70f0d71327e77c6d32d7)
(k 7 10 0x9b8ea878b956b1cd70912b5de15a9b819bea304dc0c819eefb1724895b1b77829e1e4d50d7b8f777c6daeb30712528da1aa989886c4dbe2b4a7a6e067daec1e2ad8182a48531b5d3620e7d8e743038ad4671340d7615aaf37d460feaf1324255abf212d71358da1218cd1183292431b87bdd66eb)))
(br 124
(k 6 12 0x4dc45f623cfb2fc28cada1a3692a6e06c721e2cc23d52bb89b5cdf0c77d90f46d66ef1031ef139290310d93bbc23e6f0f8890f1664dbbe36d3)
(br 88
(k 6 9 0x11b59bbc5790d08393c1c83ab57eeb10775881ab54620b1341d76df1f67591346d7646d66d70f7518d743cef88886bbd8235e36d3)
(br 160
(k 6 10 0x41c44d76df3dc5f94e51878a7f0754bac444a1a22ad639aefb08f1f647aa49b6383ad52ad5f85397f25485bf031034d91b2370359bbc638fb6b840d27338a53d91f1146dde35deed3)
(k 7 10 0xd73bc93952eb0d78aa1efb21e3be36d31a62edae6f8b334ddf1324e2ee361bf318a86f9df3992c0c759ae2bdee2fe0e40dbe3c51b87892bec81a36b31828db4dde0df98c4c7ba0e44d0377c94758ef69c9c699ae6fa1e34ddf1b4c9ec236c7819f62a5d635c818a78dbbd6646d131e30f41d035d87d9ee8f304779056bc6da669)))))))))
(br 88
(br 127
(br 101
(br 67
(k 7 11 0x7709c9dcca4e52a910899ddeed724624e774187ba2d1556b4442e5a9c8a33de3e3c62610748ce485a861566aad8dbe43ad064655a4ecd115a8b3e48311a53c8e726b8832329ea8e3b9a33935da717086d0e4e274a38f9153d47aa2ac13a52226c51a0c8aa44d19c91f44c9a90b7acc40ab4345c555b03)
(br 61
(k 6 10 0x1226b93c6f95e69be4d117e37d4f2b1139a94729e3269a2c4760635e1a23e8e9314d626f71ea2466a3dc8b8ec0c89b4df220da2990a7958af41895c35af05)
(br 43
(k 7 10 0x10307d4d91e46be4568af9cb448e8d14654a475392b66a8b11e6b84f7c883688839586720c1e54ead45cec1ea7f4a9163b8d122d5a2d4f91ee8da55ae991ee6995e2548d53881c74d71d681a0d1e2945514e8d34d1717)
(k 7 13 0x2730334481cd4819034b51b4e5f24e5a24ad1b3dd17530f940d22418772d4a545c8c7ba2a9c9f2688f737e5622a8690d8cc1c7c99c89a1af745cec21a773289523a8aa2d5a23ef7418f9255ae9905391703958f74e5034ad066bc14479165148dcc46f873246073515f39468a9a2d398c89cabda717))))
(k 7 11 0x11547606df046d0eef51b5c99a1e3a5ee41cc189882ba4609d29b8192b40c4184cc75a21cc4353282a0e570710547606c112aad75afc3bcd74d90f35d7e1de6ba6e363bc4350e8308754b5d46568972262461a77a6c22a86d261e56afd82d3))
(br 133
(br 67
(br 107
(k 6 8 0x759a6bf0777b9a63e5becb0d3868b90f269c36ce4b490c6cee37c8db2c87a3696a3c2369539ab62ebb0f765865b4cf7869151ccd31fc9aa2e2561abb8d972b3)
(k 7 11 0x43d820838a95b1310f47a36f577acc5196687b4c10da3c4449e1b07758b937cd3206445e29bbae1e2cc59bad5abf0f10b659a068f7b87ca2e819033c566f71f281b7d221dc78accbf0f12752adf56b2c22e86bae0e25e93c0c32e1a78b4c479e286bad7e1f28bb2c9fa2f431277cc1c7889fbc642514f18bc4dbebb))
(br 55
(k 7 11 0x2e4f54ec8d91b569831777aec4bb4c25681a6c1eb0348a3a8f7bb2c0ee9128c98a267ca069b6584d8ef2b3bd0508b89c5d76df1a65d9032ecf708f81b2dea37c474d12670d41c1dd65c89b99c75c1c44cb9958998ebdd36bf0759be9b34d7e46ca99cc39b7c7b9be8f658831de8f1de3f09b23d524850f46ddf3b41424a8daa51f175d8e932c4e92a4cc6d66d7)
(k 7 11 0x41c25cb3698475068f65bdc11e8dbd44bced76ef06712a7c9df071dd76df0f74152a19d3208f59bddea226df08f29682c368ef74d89520ea920ed11ee4ce0f0d758975cafc5d8cb2ee5611ecb11b34d2abb0955d9d67b89569afe1a34ccb0a2bb7c88daedde13ab93dd1b1224852d4eb4c4891b4aaed66d7)))
(br 139
(br 67
(br 93
(k 6 9 0x11e4bc8f83bacd312a44c8dd0ca1a26a9478b924a5992af10fb9ac6d5ad72365f869c6c1252b0d57857a369547b2c41c78b5e460c67cb2c8390735e365c8d778c8e862e54524a96bc626df)
(k 7 11 0x15abf3ec60bac46dde46dae2b4c175acc2fcd74c8eb60b4c23dee3dceb34d5e1a6a723c8aabc40d1edf4890d254106f7939a6a508f12b0d48bac3e5073ee463ac7ba35063eda6af9c9030bf81cdc319671b2069d56859bacdf04f53b4daecb))
(br 49
(br 101
(k 7 11 0x2ec48916df02edbe7bbd516bf206122737b8bf20669a464e34daea70ee3dceb49c9d41883a543ba44488a1bdd3a839c883c6ca5a4e2448d9cc363a41d7620f1b13949d2b0d6babc579272bceb9c88cbdc37ebf038e87dbdd030fb3ba7a7ac9c7bc65223acdf46c3b9ea7cabdae8f)
(k 7 11 0x35c7a972bf07dc3c7dbdd1b778489eac16f9ae09cbdd1ed10ad1951ec175acc2bd6a2bcd75f81f72753a44eb60b4c4b8bf08b3ed72ef0f91f29110f8da54fed756857a5d8250c83a86af11b6b95e46cc11ae7759a443c4989ea43daf1b3f95e950b95fa2dbebb))
(k 7 12 0x3eceb0f5305be37ceb46dae37cfb46ddeb317e3ac59cee5e8d8bf7495a3ad82d303d636a96b91b7785c8b38dbbc488ef47b5d5a34c7abbd8235cef4ad130ad2bdae9116689a2c59a268f6faec759ae0bb909538ea9490a62f527a3ae7305176578af45d14514e629dd6489ae24639c6c9cc355f354685791eeb37c4ce1a1cc8fa9bde3235c6b922a709586abda6cb)))
(br 67
(br 145
(br 93
(k 6 9 0xa2c360ecb20e1830d75afc21f214fe362a4b312589a1e4b52583be5e212a711a67b07d9fa8e1ad727e236f53c64203bb5de2a2c1df2df)
(k 7 10 0x28e1b13236f53ac53b7c2cd137b91b245de4351b87b4c43d6641cad818ad6f90d6990f09d81ab5d6bf1d6579035f8f909193c3503838f92a29ac0dbecb21a10d455dea30fe3be367b8f751acd7221ed31be54a1aeb5f8df0df34de2f91a647dd70d1e269acd96d7))
(br 157
(br 93
(k 6 9 0x10d46c1d25fc367e22dbf131a61e3213e5136f8899a73f1e28698c7495ab36bc3c3a430686eb5fc0c5194532da251496a4af11971b7c824e83579275fb2c9fbae1a4360707)
(br 101
(k 6 12 0x82bacfb3dd1323e2be0e1275798dee107579ee69a552228cd36bc3434df67b846cc6a38386ba8caf34cf789be42be0e7b95ad10f94360e24489ab5ee8b1aeb3)
(k 7 11 0x7ac0c59bac2b50f81b7c778a346d66d721e6b9be116ad8189b9e30f41c939274c92735e2260c34444ad3061eb312126f1556c0dd6bf04e6230305fc9dd249d830d46dde435137b89ba369911946dde26e1a5fba4819de4dd6626cbf86b061e1470d3bc444e987afdaed3)))
(br 93
(k 6 9 0xf9435ae6fc4c78bac11ed175c1c1f286a8e0e13f7c90d46d52a334daefb0c11314db2c4551e78bad7f03)
(k 7 12 0x7b91377acc1217898c7340cb320659ab5d6bf0f741e1a41d137c93954493c947abe60634489be4b311b274eb6f87a945437b97f0356b2c778a72ccef4887d966eb059a657f1387b4c8d91b3edde46d6615259bad7e11346d460eea37bc346f9eef91d67bacd961470d21a19e36ef078a6626bf21a7c8f759b2da6d7))))
(br 145
(br 55
(br 130
(k 5 8 0x1d6d31d6cb1a675abcf71ee21ac132dd6bf1962cd76df0bf32cbb8684eb7d66d7)
(br 76
(k 5 7 0x37cd71de7b9aed3103538af8390341dbe435aecb13637d0740d3a40ceb35e1abf)
(br 49
(k 6 8 0xb32ec5789153b4c40d8240dd240e0ebf1035f857c6d0383b2c3ad7e5196640d471f30765976df0b35c883a549b5f87cb7d762ccf923675c3596d7)
(k 7 11 0x6bacc54966304cb28cfa9b176758ef51a0e65a0c608d737d7640d0d65a44778bf7b881afe0e32caf3acb9295be8b1766b86bc945f9aee932c5f997074184354f03136ef2a52241c9b9ee83afc32cbf3be8e40e6e7b8cb83b7d173b0ef2ce1e3460e3bc913ac5d996a53d6062d61b4d))))
(br 130
(k 6 9 0x29c3b916af1d6839eebf16681b7c4d61a3dd1b59b5c538d33ad5e3dc95bac75c34b95f9be236b324f0d6bd1c3455e32cbb6f8d337ceb5f85fc342ee1e7bacdaf2f)
(br 76
(k 5 7 0xdf35c7795e6bb4c49d07578f16f87cbc50d6bb2c6b9d6bf)
(br 157
(k 6 8 0x77acc599ded70d786972bf0d113af93191677abc818eb35e1a8d972a70bb1beb36b8d73bc5cb7d4e32c9b1f27b98c7ba2cef5787aaa434dde839ee9b2557e57)
(k 7 10 0x779bea721ed717e60bdc1bea58e85db7e8a7ac1c34c7bbad5e3dd075f8b3136bf2bdde2e4f52bceb6f91b2ccef3e50d6bd1c6b8a92a88b5a91b2e5ea1ef312cef53ac43ea6b3b5c5d94e57c9c5390f7b8f5838af2fcbb9389512b0d6bcbc40d0d9890315eef939197a886abcbf758ef24f0d6bd1cc74d)))))
(br 130
(k 6 8 0x44d66df12b75afccb15e5fb4c8384aafd07759136faec5d9a632c8791abb12a5fb4e1a1770f3dd66d7)
(k 7 14 0x7785d9a6952d5af0d0eb5d8f924f0d65c1c35d760bf9098dd6176d7598d769c3c6988f29d963bceb5dc0c2cdbe2cc08ed4d2b4bb460eeb5f83455f0715e2be1af76589769877c9c295de971034b97e40ddf075d85dc851334c5da26518bf255a70d0af6591343da6f9176ef23687acdaf3b166688b31a24ade2eb5f8f91d6d12cc7bc0cad2447c859bde1ad7658f73bcbf2bc7cb5da699)))))))
(br 82
(br 93
(br 133
(br 67
(k 6 8 0x21ea7acc98c5e36d710f599f648dae0ef31166d765b1c7c8c7659ae18ecb988cb26c90a7e8ba0e864b52145e2645c96be60edf)
(br 55
(k 7 10 0x4855a09724a7740d35461025cd353b74bbc9090f485d21dee95c91724a54d4d9889ba7c8636d70fb35d5a3ed464c4d765b1c20dae45d3b77863b5c41936ef98921276ef15a206c3178989b35c9d8f18bc4c509726389b789e454d025cba656df)
(k 7 11 0xd70ef4aa5ec71ae879de970b96b8f96f9de37cef51c599972f639d44ad216b8659af2f638c76fc1490845c85be1e451502e9778459e46fa8d8e242d7256df0d71d30940bbc0a6ad3c86fc85114c52a51b1cea3bc46dded737c15aef35ccb3c90712177ab4df32d2a37d46c79d8779e463898a427f6b895485dead32c39a8652c8b89898a867925a98a551341b7e2e57)))
(br 139
(br 111
(k 6 10 0x35ccb20c46c14246d73f8ef1ae65d0d163bcee28677d4c949e2f9419e495835e43432233d4c63678a5427af9415ae95840a34829e2a98984f54584c4dde6f041c1c78c4d1a246d719641d0df287)
(k 7 13 0x8db5c25cf2ef1056b9de6f0f959840b4d4e8715e3eda629c90bed8e3e52f0f945c8430a3621f434bde2956b8b90a1484f24a9cdde1213ecf93196689b5cd311b90bbcde35c31e0659cbc7d878d0daef943ab434d4e1af192346bb4d0e236fb40d191aed33786310e4aa347db4d5ecb))
(br 67
(k 7 10 0x46c26ca96fc4c31d1a3dc3c28c83a0c1c63c0c35e1e1e2d7839076fbe43a4eb87a0e3a487acc8d9e32121e44d0f21f0778be5ae20afb6383f91a44d532131c2a441d0c1dde2d783be5bf231f6838a4b5d661670f1aefb9088791378b5cdf7c90f63878c1c4969e53d661373165b1e072f)
(k 7 11 0x2a65689b7ceb12b538c7598f92cc59b4daf0f0d77c84563c1c53843e86a72cccb29b0763c0c8da121d52e46da644484a22b920e484b381b1c819f31b20f2918853c250739bbc5792b3ed8e18e7cab482b2ce96b8cb35c0fed787cac41553136f8eb20eaf25653d0f4be0ec71293c43fc861e28669c3d6649d071e30f7c92f43d8ed720e4ac59c4c4a9f3073f882acd1341d523e4c793b7cf723))))
(br 99
(br 133
(br 89
(br 67
(k 6 10 0x4fc510f792a223dd0a26285658d320684c8c4c8ef45e4af723ecb48d1c14522ad1218d94992a230f236918ad262997b890a1596d7)
(k 7 10 0x4cbbd0f0fe478a31464aa650532d1c2791e239750c3493a90f2930951487cecd78289dc94a4c249dc4435da64251b52c8f314ccbc238cb122a328823bbc4aab4cb0d38fa8e761fccb8b8959af2f47c9892aef4c95c5192141636658429330315b3b10f2b52a257094c5327335e5e6f))
(br 86
(k 7 13 0x2329510397a4211e6bcbc232909be5ecb69a5c4cd0f1ae9d95e229293b45e4235da68b088a62909a461098c452a79206979ff3b1f2345ee4aa64f625439cec185163992a992ba6c37cff2b925117213784acc5114844bcf64c52137e0cea1ec839967d95c7c9967d9be76a30e6918485ef030a2788ff68c8d366588f0ef1f22290bed4687)
(k 6 8 0x6f1ae8792a3c4ecff87a3a21dae9b25a4ee322248f928998ea8c21d1e21d053d849511409d546b9)))
(br 127
(br 101
(k 7 11 0x1390d3466726123a34e72d11f284a3a34e72287398ca4413645a5484a328fa8cc247421d2b194887925446cf29b11ba5a2c46e8681a1ca1a8c8d9368c84a851aec6686f70f251916d39889521c8cbdda2ad)
(k 7 12 0x264df23a98ab40f7071f250e52ada5a0afb23a475de1ec9c9ae3e0f956d0c2b86f35c1c2b6a6469527cc7c4895aef0818c9de1ad2316d52d78d9052731f152778ad7cc6df6a30fb35c9b4c89cc7c8dbbc3e636fb13b46e32d75183d92e51c7c97bbc43cf64d91d465179c8a38db5c94bed5ad3))
(br 139
(k 7 11 0x3e450d5a8d0872367da3c7b9f69937d528cacc2bcc61533996631bde321be8b21c474ad39abd1acb046df2875987cbecd709537832be50eb34c84bd1f1ad4e59c0cf708d22642fb5692f22caf26222dee51d3b53df66f0de9795e6ba1d96d3)
(br 67
(k 7 14 0x3dcef599a71b1de69849511699ec1ee9e569317ac6d66272750f2ad43d3611fb786b47e86ad65c0c599963dc46d11479ae445670f699212430f10f47df3117d8fb14f3ee728787956a6c8895a8da4a97ace073b14669856cc4f743cef35d3603a95b2f43d365489bc45a7030ae9962244606ef1f226e5e2453935d46569318dbdd661668fc0d964952111aa1903485df11415f723)
(br 145
(br 55
(k 6 10 0xef04ae067bab51b53b4c818df458fb57b2c40cfb4a843cf71b4bccb37e0ab31967787d838ad2a44895b273bdf6a3)
(k 7 10 0x26c879deb31de32cfb57881b2cfb53877c845be072f4d9e4778909e4a94d89dc0d4e43d0320677c448dbed6695098a4f47778b347c98a3aef81857838af47c88bbdf6a30ef5186ba6da67d8958ef98c0c8ec3c8ca3e95830ab6870959bdc8fa1e6f90935d27a994f1aeaf1670f37eee3dd0f3ecdfa38cb26c1fe066f9eeb32a28891990b5e5f05))
(k 6 9 0x43dee152df21ef73be36b326626d4325aa1c65eecb06b779962b43aa5ca1c3d3626c9d91d4c86f82aa4ef59c0c47d66848d78791f13bb3892bde9e8face06242ad4442ce3a56c0dded3))))))
(br 101
(br 89
(k 6 9 0x8e91d4e55f1720ad7256a590e11e4e55e97a3a638bbdc2451d10eaf8b90544dae2428745deed31254b44952d68cc51d478f713a42b4daf0b)
(br 87
(k 7 10 0xdf123a0a5e871ee6ba2ca4a424851d3189128463079569ae57122874687aa5e6322223cff48c64828a9c85f67fb4c9c95a50a228d4ac5c3dd0731911439397f9118b83d63646d179cbfda6f91f648d2f54cf731882a3a637f821e3f0722ef729a46d275692311f5313d3dcc68bd0e72ff8c810f397dc5c8d887939272548710f179cbfda6d1)
(br 90
(k 7 10 0x6f9ee85890c2d2e1cc631f6475eed353840a3cff34d17171020817fa3ca7318f737cff4d8475fe8f29da61ee8f25c871316f9fe7785c0c7b9be46d0323adf23af77f89591ef71ee40d0eff25a8fa5698b7e1611ef708744cf747bfda6f9)
(k 7 12 0x1a32f2068cc5d0b0732424e54568b4e2e256162268ba16f925e85c0c9b91794b450ef70f9236d1839ee47c3d90f2f818fb3acf711a31c0c344ded38ba9c8590b90a2e4cc85bddf2d71234264221e0621df28ba16df1be2454e1ee8b8b850c248590b4394349d4f31818a721ca142c22dee8d91b50a6df222c818958da4e7ba9da2ff))))
(br 92
(k 5 8 0x116779d63ec47502ff1f610254c6dfeef51851c1474bdc44454c6cf774c2d66d7)
(k 7 11 0x11742c8c843cbd198b89ba1e16f71f61ec97a6e87878872b62e43c414874cc5d4e22e23e17250fe42d1e28c87a650f2f7bb4c2bc4790f4387b205aeb31f6548f75991d778ff6ba8e5e26c6b8ef216d743acc35d0ea7063204a943a3c778ff6ba8e3610e8bacca714e23c831f30f43bbc7790285b5e223dcd745c5052f43a2eef1114861e4850f77931207217b890c2daeb30d790aa5d2b5)))))
(br 95
(br 133
(br 86
(k 6 8 0x63cc412ad31a6b398bd420c7759bac69892a22d34587b59b5c2cd8e1dcc722c7598eb39889531e224547ccc5e287)
(br 89
(k 6 10 0x11d0c7a3a3a87bbc9793b43c97bd492a5f133e85a9eb0f43b4c928b0a8b257a94723a574dbdc47d11494a99159ba1a75a387bc95118e9253c61eeb10286898ba52f4e9254458ed7)
(br 81
(k 7 9 0x435313d49b1de13a78c1cde7f9f448c3bcc475868750ef98bfc2b9ee3ac34c74d8953e478aa4839eed13bc7c9de639d4fb47065869ea7f878aa4869e2d10d13d8dec73e8ef41c3c552f70ca3ab1d371d)
(k 7 11 0xf535c45a3a6b8455e30d23a4551d86c1c4ec9506eb21e41dd66f8ce638a8ccd2d6b92d1024798f25475ee9b10e3e9ea8e9ae35c438c76bd44d1929d2d3196698f93c50d254a9418eb262ff45881952eb34c40dd669c3d0e2a2989be88c3488b4dae37c37e62ef1ee43c0c7f8f735e1a4c5e295115475e2a91d23c60e88a2d36b5))))
(br 127
(k 7 10 0x1a2f723a4c433c568e7b9aea323a286549a48745819e5f2b21b0f0c797c7537031154755215b0915b312871d8191525e83c75a254468a0c23b434db061aeb23a519151de818a4b44eb1d18268c3c3dab47c98ed797b4c31d36137311f4819f263c75464a52d49d152268abc44552768c755e0f625535434d28e8f71ee9b34df2b54188b13a698876388745cc47cbc55acb)
(br 139
(k 6 10 0x2a4ad21c439ae15edf3dcd79a8579eadf3dc37de2d7548af1ef1377acc1258ea5eb38990f5789dc3d0e0f992a2278dad2f6bb4c234d357906958b51a2af8e881c4443cc55acb)
(br 145
(br 61
(k 7 12 0x6f8d350d357baccef1bef91d657b442cdbe166af1669b7b8579eeb334dde6b8a9345d6570a91dea33e8d33dd36345d66ba042bdde32dbe6b92737cd775c342126bbdc57c3da61af1f21eef20a84bdd66c7)
(k 7 13 0x475473b1de69a2c6fa06cb0d61f2434c78eced4637d66206a3659f469996af1337791d818779f2819947ca051d7ba6c59936d71ee82a122567d47c9d4de066b893a0c6fc74d786bac819be2a5d626c77acc45936d32524261aeb878b3206cb13181bad5a2ccd33adae87))
(k 7 9 0x518b36f9af130af31e0ecb0b335c6bd4cc78790977b4c544f154854c1da2eb11369869b45032cdd609d81b2c59bad5a166eb6b90f35cdf32c434c6344a94192f59bac778d7899113a49f96663cbe1ed309d538a7878a756c0e7687)))))
(br 99
(br 89
(br 133
(k 6 8 0x6088f7bcbcef0a5925878ae9b7bc74779457ba0a0ca379cd2a0caad43c24416122632f8d92524b514c48da4a98bbdee4bd254461ed7)
(k 7 12 0x26cd71af0f09126c86b5e36ef23a34e13030af47482b5e96475096992b87bdc3a5056b89b136d147cfb37c6ba124a89b29dd30f23a4a91d35dd2ef11f3bc92c3e3a6ba12f73dc8c548d7698849af052126b9f6e921257bdcc71715a34cef578d325eef8492346dae87))
(br 87
(k 7 10 0x10d35cff3bc918ad7f8748f6ff4d8a28f9489af231f248bfd46fb10928668c365e8b893c8e0e06bc16468ba35f61f6a1b048e91da1b448a847e6a6332a4448e3e7d8633ee86ad7fb2c6b8879ba3e223237788d8d13d8398f6d165c7dfe43c5390f171464aa2a82bfdf6d3)
(br 86
(k 7 11 0x8aa2dfe49535255aefb21606f53cbcf7488793dc951ee8b7f84bcbc45bdc45d16956b8652550ecb09792f85cc52a4d52222b3147cfb7f9354944c612956bb4c4c5094a9d23bd0f7b8d7978f73ec48ca2a2b2f84c0d0e4c440e632f24a4c5252bbdc2068acbcdf98a542969bcc6064c6468785848d4b989ee749d44c612951f654c7b4bd0b988fb43c55fe9b)
(k 7 12 0x25e6348b2c8290584b4c9b1ee47cfb8286365bfc08d839f677a449b918cb23f03212ef4388e9f49b8589b1f51d1352170d32a444750b454fa757fa8c439ae3a5fe3ed0b47450cfb488f720efb41bfcd75188ba17252567dc151d23e7dbfc8b9fe85b5da6214292476a28585b5c1a27d828e920a35d4674c6c94a3a86bdcd342897ca4d14abfd36a9))))
(br 101
(br 86
(br 104
(k 6 10 0x1454541a717819273ae0ea7113438878ba16f71ee838d38babc4389d24e731438a9fd4e0d2a2ca51d1373ed139a87f11d9b98e8625e639393769c555eff)
(k 7 11 0x97a9c4c6168bbdc98b7c84869a16f54d662ff1fe4d4d311157a362e8b0fb40cf79a8f769897bde16b315e7b9e240c83abcd737e464246f9eeb5236f5438df2ce1642e2e2367ba6caf2066f9355798c4c53543a7a8984c6bb132d5ee8b7fbe442e6210f317f844dfe21c6185cc5be46d116b90b37c45b5d661fd4e22f113c55e95))
(br 89
(k 6 8 0x22eaf35c8bb7c6ba3a2451d8bbdc84a2e4389ac5dbe25eeb22edf3ddae7108eabe2e21d177b8f70f997c4c4bcaf849f3176bb4c2450e2444bbd51d47897cb439c6c12e4d97bddaf0b)
(br 87
(k 7 10 0x4cc6bc4cef2f06548a3a6bc8c0c66548bfc9c92f489276b850a2e3a4444ace51d1169135d1a69c5c7ba2e1ed1709698d4278bfcea4890744d176bbe4839ee8b8f1455277f8ff2b27acbc8bbde723ec86bdc93c1c69c5c4be724d5f24e62aff489070319d65e89bfe3ad1)
(k 7 12 0x85c34d13dcff09b86a06688ff26a69c5c1bda645c49cca4d5eb2f1ea8aa3aff31c0c7ba0e3dcd38b92f475fed148a9c26c8f7b89b6f80e3036fbac47bfc216777b83cc0cf718c3ddfe859ddbe9b3a90b22ef72163d62edf28640cf90ee9b6f85f4787ba5a8bbe50eff41815e36ff42c8ea463fc4b9bef725e7bbc66a939231ef2f2127bbfd364cd1b11da887798bde170d1d66fa4e85c5daeb5))))
(br 96
(br 105
(k 7 9 0x11b439fe97bbc4387ac8c870ea48bfddea323643d0e20af710f0f6890f2468790f8da5e87778fb040cae5f093ac819ef1d8ba9c20aeb8b887878f544c4be1244d1b7aa1dde425133ac479ec4751f0b1174265e858899d72987a1deeb3)
(k 7 10 0x8d26c26d398789b48c349c8fe4db448b9177b8f74d897a6e46e1e878583d5ef172468d90d1231b34a1c8d87bc4c8dbd6467b1ea3d4ea1ec86a368748cbc7b8f71eb0343a1f0b77acc4bd0e43c368c71d7f9037590d21aeb579133ac8ea26f73d43392b7ba6c3de2e3dcf61d49197bbd66df))
(br 90
(k 7 11 0x43d0eb30f643d0e9b08dbedf221298c0c7b90f43be536ff0ff4d8f94447ca0c8dc3d0eef22e0958dcc51d0952065f09445de23aff1feef51897bdc27b1b8b88710a39a5549087428e68197c2488a370b59b5c0f6b323aef11da58ff8990f97be54245c43bbc89be622af)
(k 6 8 0xa99787aa0aa98babc23c971ec3d48587a1e5e21e8785bdc1f6af8b91325e8dc148725e3ad0ea78788ba172510b43dea21e8775cbdeed3))))))))))))
(br 94
(br 127
(br 111
(br 85
(br 113
(br 123
(k 5 7 0x27a95c7448848cacd61a4914751f1926628e899590e13f61304d225693d144ace5230d)
(br 130
(k 6 8 0x44499a7f29143489112453e11e7158ce4419354e4af162689a53e4dc48d5e41ce5231927216348ce63229ea31d)
(k 7 10 0x5449193c351510b4592757923110d1348d14455e4452748c641bd228e90d45441c644e5072743a8c96a2e8e893d544c4ce4f845ae498a3ceb358880cf355c94f4323c4792a2e45cce66a4b5395463a21c5790e71a2d9e32b112d95891294959c95149e3a4e51d8a8b120d1d11a2bd2a42a7c8a9634fd0a4aa46323e499c7442a7c95a3a8a89f99a36233d)))
(br 125
(k 7 11 0x414e91229f1d28291528e99c453e35d6220a7cc6c43c346b93e28e8735d6315a19c44544fc24f99e856c5562068cf6129f82c9c4a60a86aa426b5146e0a20a4164e95d461a8a90d15b151af059489ec9d290d674cae124249ac6c41cac959ae5c93d48cce228d2a28888353c13598c54a635ab54612b2b65af126651cd796c44a39ae4c5295688b68c556226711425d30b)
(br 107
(k 6 9 0xb5214a90aa84a341631d4251a54be454a7a958a926a918cbdc235434cca1c75d31b2122b50d4ae5a23d0d2672b7b91943499cadd30b)
(k 7 13 0x1714461649df29508d63ba47ca2a8c93f45cf92368ec0c4b8f143c2e868f26a8ca6215a8b15a8ecfcf9a186b1054766ae923a49df3311d30d262869d31915a2b51a5893e0819fba63a7cd0e464749bcd48aa3b4308141a3b198189f10327d1d2c6867f20a84a3a46c8dca511475d286a35d62147ca5446ac44763286bde56a7))))
(br 81
(br 125
(k 7 12 0x1164bc96c2d0eb91112fa54584b09c7319f857455168f111469f225a7725a9fa1e163e443c2e8e830779192f8682e33f22e17318a90b8493d2173128f2f8890924f0d445f2911f25453186a12414424ef0b20e6b9180a7619abc4858a3dd66b318a8a3cd42e4e238d0720e95858711f58b2d0859dce3968e3a3cbe229f10b9685565221c9395e630b7c9271230b848712e294cfc1e42a90e8b98cd62aad)
(br 117
(k 6 9 0x48c8aab51d0ad8ecdc4e63a1623a6e31d21642d07119f92d223272872986c1ca1a6e4dc4194e93a6f318a88388898a533f49e1ae3)
(br 133
(k 6 9 0x97435191060ef4f26b198e891aa6f156c4c93a228aa328e891ab49fa0e520a55695544506f996c1c49c51d3e43cb506e3)
(k 7 10 0xf78ca3c4195aa702b9dc839ca3a246760935891b390c649c743e9724889fa6b1956cecd615c8d07f5cac446a445acae832528a848a349aac632ad0ee20cae3f926246ad7bc7517130ad54e2644c8ea2a8ccded612d88a2a9f1318a881a4483a7e326f2228c91527f194896e76e3))))
(br 113
(br 87
(k 7 11 0x1554a411691a1ce49cc4c545d71d18212645ab49968843d4d359cc546898220cc1132d124e919c8832469f25675c740ae953de568ea46a30d23a4bc95bde1af90fb4a8eb12f4acacc63ec4766b15468419632b93820c6b99bec9b89596a4f2b62c4425e58ce416e7e910879aa7e7612a4f95b50d233712258a3a3dd3f234589f09537ac49bc4d2f09145bde5719)
(k 7 11 0x1114652a589194f90620cb72b060cbe1a82a2218c8d8abec4c5119e9624455182bac1632b889431024a91b358a943545053dcb18e9152c4f709f476a29cc16463dcb120c7b911828a2a6a5558a7e328b))
(br 117
(k 7 12 0x41cfb11d628c515a537da4c2528ed0e0e1073598e56830ad4681ac6d1a577a1a7e4623b431632b81874b147d927a195a87095a88b3cac43da3433fa7ce64353f13f94874d0e3a27d3f9389f23a88cf65633068d0d514fc8d061f71b20e7d9d286ca49bc7426e6b8eaa48eb1526a7)
(br 73
(k 7 11 0x8e89bd2c46cee328da9c8e83aa7cb18c9174749ac64d63e498c451510a2c4ab199d88ca9d16d712f4b61a98847cd63241cd763c2c83a2a11b1556888a2b372530722a8d22a41c8988b16aa22a9f1f28aab40a597cd6224f62a4f6522a6630f5384698b1111b151353165a123358aa7daefb)
(br 69
(k 7 10 0x74cc44dcd63de8641c6426a717b91174cac8e842cc5524de6a4768643446952f9958d74ac27e0a9a9b51d26a91a0e32a722a13e8390e20b23549ac57578ad13e7112956a344a8d72b6270b6392b15b232a491a529595a548888958acf488cacad9a98d4efb)
(k 6 9 0x2671115220b5122af14c498a5699c453ec724e455114246643511a8898a6a791e288cf4e9878a97ca9c212ad4acd2468877c91521a4366b2720b2310799c453eaf)))))))
(br 105
(br 131
(br 73
(br 141
(k 5 7 0x29b014a43ece496a72949294e63a752525554f9683890f4b23c58d5672f9)
(k 7 12 0xa9a9a948ea4a5f33309b8a9290ea45c56675b25a4262a25f2d888718e896a73177885acb44b4d71709c9ad32478e31d7cd2c2125acf5559785155568cbd338a911414b14b62e4ccc54365225f0925ed116260c5e3aeb1338888b54e2a3c4f92aa25f55a5c465a51c9fa2ead27e99b5e52fb01547db8d252f8aa328e8bf13f889f33327e52d3f88bee5a25aa2cbd3f4ce530b))
(br 49
(br 125
(k 5 10 0x47d2d84a223c5119ea0a1493ac250d15b11978a97ca5ca49ca868e5245f2a3)
(k 7 11 0x528ea972124e5a2395321a28f1ca997cabc2bdf212496a3a99be532122f915e51b96122b49791d9c9f2af68d2c344f111ef9578a99d41f6aaf91ca7cc25471b15222284835cbda2ad2652e23f6354c8fd2d462441ac9271a64a99ca8094b48c2499a7294a3a4551d97b455eeb252969294e5a2848e54342e62a528f151d942fc8f8ad4c54be6668b))
(br 67
(k 7 11 0x49c9f93f96a4efb42c54884bbd174b8a99f29122278a1268a3c48a023e5ca99579ac5c9292172d5fa2c4b4e5859d64652922e9e106eb848e351c0839fc465a94c2df6a325a97a521e258d3c7cc0496b948db5c6640458cb42c68e6bca48aa226bcbed61af1b22a9c9af2fa984065b4f426469b)
(br 55
(k 7 11 0xaf3ac2a51e2b52e404f112a3e52271579ac534ea7ca122a70975856915728cdf6a31139491396882a1a6bc5c78a2682ca41af2946aca588692e6a71599899afe468b15a608475199fa4499a470123291bc69a4543ee534514f8992991cb489a46a9913a7ce4a79014651d4a56a7dcfc8688ad4e0254de244df255441c34d794ccce29b)
(k 7 11 0x9915a1ad528f13d2c5f68587d1e268a944ca12758ad7dcdc2b5f70b35a5c44d4a14b3d2c485c4d2e8b06b23e3685888a528aa3d1623d6a0489adcb4b46ca5aa6eb84896cfca6a8a1234d96a52c70e55c9228f7da8c849f62ab2f594b125e3c6ca589d4f9998fb06bca4e2a6ccc664bc225331316a9993363afc2d50d9b84a4feb538ac6d62333727a2fd3d8accc889098ecbea69b)))))
(br 141
(br 107
(k 6 10 0x1f4b554a3c58933264b5809334253d254465115aa12872664c96ab17785895c5bd2f4fcae998cc9ea122c48788a0b537da6c9ca6282a7a8995a424b5478b5425deab)
(br 125
(k 6 9 0x234570ae3bbe54615cf993a3c56a028babc234f951936c7094d1d3624c43cf9a3a6d3240454d1d1e09b1dcea26c777cd1d4687)
(br 119
(k 7 11 0x212ad222e511d3091d42933789d42ae3af915e5193b4d86b26d266704c9ad5e425461a26b55c9c5593d49c5c4991547448be5321264c53715146f999860d25315154d84b1c2d54f263179c91744498c25ca87)
(k 7 11 0x1ca870f98088798b1c2651e2ace52aa1c51ef93b8a30589f29b72a648089b1f28f72ad50e0faa326c9907d4d94626d32f963c4c3595e216e547c7c478c74d899424b55181f2e55495a8f26c54cf93b8f963a8cde1f278a8e7745cc74988baa4848e55aa3c1f3318795325af980a650ebf))))
(br 136
(br 81
(br 125
(k 7 11 0x13747c4365a4fd075526a2eab49986125e5a8ac044b8388ea574783bcd4b125af92e84b51541a1c8f5ad1c26678a3c5aa1e8f2f09da6e9f887a39c47d98871244c1969314f48acd63e1c4999e28f2b65e9f)
(k 7 12 0xe31479cc4c89871ce471a7e628f91317f3714a8acc44e5c63193e7d1ca779c62fcef38d3ec5b5a645853d7c8c71ddca13d62be44e47d4793e27d7ee59b8ab8f88b2ac55a7dc7331ca3148ab966e4b427ce5a5cc53d77885b944ed3172bae3f0923e778a5a3e2167789b9447556ef4789b8e589a1d363ac729264f9f57eb5))
(br 71
(br 125
(k 6 8 0x1af3f4144f0f909f2f5aa1c44d4b4be6eaf14a0eaad1532ea94ae9712d43896a1e7a25a8704fa392d43d2caabc65e4560a9f)
(k 7 11 0x2949f17e9b09f5fa262b425e26a523a7caac9b8bf6ba7e668b09b8a9ca19ce524444dcb1d57835cbc35c744f4ba43be489c2d4a4c47d20a914fa64988c52967a09fa5afc85c7c4f9233172851e5b4b296316773d77c245297e4ed4b77843a6c4294b3d1334fc15c6d10499ae3ea7cf226c77880d2eb69f04f19d372f3e4729af0b4389b1127ca3aab8991d4b5311164db957eb5))
(br 151
(br 77
(k 7 9 0x17e75132911f69d99c63a621fcd1aa9f6ad1f6d717e9b8ce638fb6ba4c3a98e6b83ecc4fb3383a8fab19b8bf0b5989f66731cd738a7c879ae86a7243cd75a8fb4f835cfab56089dcc47dc3cd70fa1b47198a7d3287)
(k 7 11 0xb5075b8c439acfb4cabc47c47d5aef758e55553742c56a6e630e535d32873588951c31b5c1cceaad7da5c4c95a4eceb7790b6b931345c62aaad15a970ca4495ad77da4c2657e0be2dafce3858ad07d1db441ce3e98afc1cd32215a2e3758265a27d0634b90a890a53193539ab5f69f))
(br 51
(k 7 11 0x40c3c9363ed5e55a3410e9b3ed4af91124ed363ecf29f06bcec77d1e6235c81a669b22b679b8ab8f9271af3b1571f16a68cdeaa1df152d67ab11f68f96227699b8c9aa66fb4fc144248b5682d676830b59da6c5798c85a1d3247ce340c9b88ba3c2c5aa1226c7d4ccec8f8e598ccd3ebf)
(br 171
(br 41
(k 6 10 0xaf1de1ca8b42e26972260faef58a6c3ad2e4dafc7c8358fa6ba62995889785a1c6b9c64ed334d896ac6169f1054487727c8ba1d0a12f1312e45ac55aab)
(k 7 11 0x10e6ba942fcae43a6c3baac47e0a1c4793457e9f071c5c3cb466a346aa1dd174242fe629b85789a2dcaad06b5f9ae2fc35c4c85b5d0e11638cd7399753e47cbf44c4d97f032ba6435ce349839afdd62645fa4c44cef38d32af358bf458d709ecdea6872670526e99932bf44c27f2d89935394b59ba66b14d88b424d112d89c2c1ae271d08b56ac5563f))
(br 41
(k 7 11 0x4dc21a9aa5ea22fe9b331ae2c46315d2e2733110b4ccb517438710ea45ce23eac496a66bf1ae8bc153f3b27a13f0b4ee2a44e721f6b12aa85afe5a44d3199d1c2b6265f87da655e44cbf139779ae4fe6eb14d8fb2fc9dbbc2b62aaa8b12fdcb371f6969d65fa6e634b9133e43992e82a344dd2eb155852c2c0fb2d16a8acc532b143898bed370fb8bcf48b8d73ee5a3eac49ba629688599afd3f6b)
(k 6 8 0xc75f95343a6c8eaac414871aeb14db047d8d79e8aace62625d625fab44b86b5788710e4b5aeb14d8b12d57e99)))))))
(br 96
(br 151
(k 6 9 0x1f63ed5a971ae7784ac25057da7c779f6718e33ed1e56a8c246d78c85ab5e1a7587ba3c87a1dc6266d716b1915a4f9af151296bc25de1af0d425f69b)
(br 171
(k 6 10 0x1ac94a262070947aac80a1a27d2948c68cd6322670d24699b5d1310a5acde3a9b2028fbac559ae45d3e0ae9b2ae3227ca59d6a384bbc28d222aca38c91323293a8e02e3)
(k 7 11 0x1f647a7c435197789f7d909464fb47d2c559c627dae4348689fa14b59bc75194d91d1571f13f0d15626e858ec044f95626c4dc756b1947bdc12a9f12b01868ef23cad26e1238cf78c89b38e3aa30ef4d93e414f75589f2c44f89b8cbdd053386ba7c465de71aac4a61a38e2a162578c86ba1af78e8ef1dd1d89a6ed64551944ce309b4f91f55bdd1e2269b3ac26e2a8cbbc456a65888f8eb8d4739)))
(br 151
(br 81
(k 7 10 0x44c44de272afc72b8c8f8c777872c266e6b1e28f872a1e263c41f5e29f5f88722a9f71c2c425de2d48f8ef988d7095f898c55c6eb1325aa1244c6713377a5cf7378849d50e9b089be5054268e2131f4f95a44c43c148fc25cafb)
(br 86
(k 6 9 0x455193ec949328c8fb84d8471a127dcc42129f1f697758d638cfb4991d46424e6f154db4489a3e23e52a6329475322266b0718ca2a8ea6da212e57ca5f6f1)
(k 7 11 0x23e1adde7d88f489512c5ca44d1d08ebe4d6a52c5ae970758f93ae62878789323a6b489aebf115718914791f7588ea0a912268f9c6e535882a12e543df6af1ae71898afc8fa62e37581c662bf22a85a3cb621ef911e4a91309415f69f2264c49f8a9052267da0a84d4482a2ad115b53424df627ed7557ca2b318783398e6bbbc63c4c68cdc314852d5f271cc63a9b)))
(br 81
(k 7 12 0x4651d23b3311d4587d1f28ead6960f94363a8accc8aa3291a1d373723a46696136b59189b99bbc4651d49ea616b0d163199d89ea629b88f55c751599b8c27cb111f1d2d55675c7c26eba438c752cc60877788763a6c8e9f2435ee25257474f9638b143a2ed61ee3e58e6f18e4c88f4595c3e4b13e91615d7c9627d4da1e760ad638ef332d55713)
(k 7 10 0xd738c466a6572346b9c71d2624c5a28c847b8e0247de2951568c8e58088b16b3591e9b2b901252f1468ab23c1d6ae6b8ec4c489a24dd1311d55c7de247c264d28f80bdc6b87f35d561a31547498a2d3e47c8c9148c8758a8758ecdd2eb1)))))))
(br 113
(br 81
(br 85
(k 6 11 0x9bcc485d3c4790f4311528611e719cc746291b113384fce5ee0b9389533924e62c44ef33067226999de72b52860ef3345622fb)
(k 7 12 0xe3392328acdc8093e2731d26f154da64455164551d13f3e9bd362731d455d6b511a4dc8aa1a839bd362225b09b839bc9f9dccc5ae6e2873f06f8aa324fe3b032628687d0fb15434df334d85491b1511b11203192069fa6e7608393c44a1a4e4c66f15272a1979939434e66f1d75a9c29e2a22b0349c93c2c809015abae5e2065727c8b42c4fbae22bf03b90f0d9388095ca721c9f253078a93345622fb))
(br 87
(br 96
(k 7 11 0x256730f099cbe6b130959c82a8fb39878692352f8089548c3426ab10e693a554e24e954bda24bc24e56878eab15ac649ca4e46a264dd0f2bafb97896a1e93d542acd453b9563110d14ccd62b739898ab2669b136a75892725e9cccc39a736b7bc747d88b3eea63ed1a2a75741e262326b21e9f919a9a6e5f15)
(br 86
(k 7 10 0x97a867d83be673948889ce52f68c544752249da2f92263465e49e0e26c8b4789692b3ae6b0f0699ac551da192f455f7011363ac8aa4e6b26e87a6d321cc9b23a95bad4e1ac9c8839ea5eeb12a9b68889a6c4deae47cd40f243c3e7a2351d5fd0d164bc9eccc4dcb49ec55f711)
(br 131
(k 6 9 0x4fccc2c7198a88793b4424637a6491906379c6669b091d0d199c9294652354854ce3198aa2c3796a6889bce437c5532eb1295488393a2a45622fb)
(k 7 11 0x20aa913982a1a8ad841d70f3949f1f644e72918286b0e27349e3b5124e4a62ad106b9f8e643d0d1f7355489bc4d0f0d69ac8e721ae4e4d62b010a38e73343eba44ca734455cce7221c7da9e2a29c418d6d1162ab9386313e319cc95a864dc3ecacfb50ce70f0b61164db966e4d5430fb2b87ce4488bf8ec549d92f35c9d3311))))
(br 95
(k 7 12 0x20a914f99c4fbac8186b399d604cc0c733ac87aca85a525be3a8b98c5481be686ad099b955a2a3033ad320935393e85c3c0939596d4e29d570308abbd2753bad0a2870b26226a9f42d1e10a9f14f1d12299a1c3c16b33d0d3e29cc60ce9f21aab46ccc99887ab84f95aa715a87a192b4dc5ad3e5ad1a31cccce47c0d1711)
(br 83
(br 96
(k 6 8 0x1191d75309b8e90f40d278888ec0c19d370f8cac4111476570339833c0c428fe33c3d372f26a4050f86833a6e323acab10d97a6e3af7)
(k 7 13 0x43c9d96c1ce1efb2061fc80d448a87d8299e1e4051d21f0d7ba6c39a4e8193675827cb187a668b4790f49c50c8f0eb3c99e064748d27e1e99cf47da061ca5b3ece643d372f09f2361e545198185ca36670542c444cd16153051f64760a8575c1c396622c4f78e93d4bc43a5f318a9271169512739cbc8789ac3e868ebde02394399e44d956759fc21e81a66799e93558a2e22ad))
(k 6 11 0x1333ec8b02c62f0345a3c98a224889133880a22877587ca23033ad130f94460693a26d13f858a3c8aa06874591d405eead08f8184651d81a3d6226c2d63a8ca3deec1)))))
(br 107
(br 85
(br 116
(k 7 12 0x9708b89a5a84b1c84842c264626ab589bdc638a92352e0e3352342991f1d4591d23a1cd1ac79188ea52770ee426569714d88872aba611caaea047194898d941ca959d69b6955c428ab558ea2e17331332124269299a350b1313ac750a47517548a92548f2144490a47ccd6a4d53321208153d0e9299a344ce6b0b0a7a1899cd45fd0ce285c75171b)
(k 7 12 0x9344c89a2c58a262fc46a1642d1f1345ccc99b1c42e663e43e48d42e67114e626058cce22fb267134b94b2fc7d90b999114e45345c4d8e465eead2169c9ee5a8fb1eeb554919266712a43894344d531d1ef0b4588ca1245e7691061244714451a85a2d5a46472c043becb312628c8a73ee028487bc044ccd65fc269a21cbf44e2214e6d2863eca791d260a8d2670b045afe62779017bc750b1b))
(br 77
(br 129
(k 7 10 0x48c50e631547422def194248aa324c51d415ca43495c749ac65eec127a29e675882fcb133cadf24ac47cc447afd0572c44988f78c9110bf72cc49e9ef19a793184c6c4f6468da1a8489f14a5718c5899c5fc6e222944794a102a5aea2c4167e52a9d0913d22ad632e9)
(br 125
(k 7 11 0xc622b4345cfc88a5e0ce97c45074a96333042515a1b051141d2a82b1c454f9989822860e642d0e7a9512e39ac622266630c12da4ca88b196a127397c3c99aa6918a90ce15242d4d173d414c654c4cd532b837d4d4e95222b1414e71b)
(k 7 11 0x52d328a8c12b612c712d4265e0e72d889ca4a445a133103988549d762284cadd30f08b748aaa6ae939877aa6b5426471b039a665a22cb58c92d15a60ca6124264621a8ea650949bdc3e52a5f86727d6215a96be460c2427d830d7b841a2c3ba570f033cac7787a4dd333)))
(br 73
(k 7 12 0x23d432aea18a78cb044262e26a4796e32e909aa0ae90c588be62e0c119e2e1e4829b485272216a26753ba6333b119338c111d7cab48893529632e9a1a2c22e221d31909f2c6ba3a667111518ec26872b0e941c60a224652974d75161170f40cf71317ca22c74c8e9094c1d1152b1c60a0e88a7e663048ca3ae911e94ab6130b286838c111a6288d226c599c448aa23074b8c14443995a6087388cbe1efb)
(k 7 13 0x4cd3e9731c63c1c4288f888f944488a1d5a6091b040a9535594ae3488146c65d22169913174aa4488f99890b2666388ab57e0bfa1cc5113044d53120c52a0a988a59ad0e3295ba48aa3a42e22106e98ca3d3e4b487a2731253152528ac2444c94c1686c106712d89d0d8e4cd054fc4442e5a4f66707056a0a6353c6df68b))))
(br 99
(br 125
(br 81
(br 133
(k 6 9 0x80ab4395364b5234552956d0c21ce24889f5c891202953b89125b014d9330574acb51514b96a2b3504a95e5b5556c44569ca4b5154453f07)
(k 7 12 0xad094a36613a90a22ae5405029b202c51318aa1a10b31809c444484a2a3aa6e8e11146e8e9b48860ca509455ca4a494c24aaa6b1156a3447dd226b1556878cb4b8c560e1433898b2d18a53e6b3347e229f252848514e32924e54cb448d3624f4d56cc636247451e32d4a60e2ab314b622f9))
(br 116
(k 7 11 0x571013491aaf11a1a489a1a0ea725a9a909446864b60e9f15a389112630946a2ca392d2225963731042ab66646d4e6926260a34c62cb2d4a499a5b111535965b1320242c6cae4b496c45234fa6c99a5a8d8814b531849112232d4253e223331531b0e598c251aab)
(br 131
(k 5 7 0x4b41f27196a22831363c446c4506951360e3294450705)
(k 7 11 0x216f142439907011298593125285a1e2b4b0874d85721d0621c4065a988f19495d171309b4a821a84a2a9f4da54569294d88b4cd5713a1b049d92da186741896a0c85885a553621c9541d0e964545453f338284d6c2a8abb3301c53657b7856a6c45aae172d89c4429cc62b51a0a791c14388664388515a809f2a931c4d3623498a0241511468857cc4d571b))))
(br 85
(br 116
(k 7 12 0x20453a148b1294d62691a362032344c80c6eca6121222e26267398d9dc80a12e52524594d4d62e53867304f134935535653966246cad20b2b246e584a348f9354c62e4ae1245ca7426469f155288a740853a128d349094d822e5a9c88999de6262246926e371d)
(k 7 11 0x10b3e47cc5ca70bf85a2c1dc7ba6c72afe668b91d3e4a52026953c6c1de265f88307148afd162fc51d4385a36ef84a8c7b9460a78fbde0622e262130b117138891311a122bf44df3310a77cc7e3629c8b91653d2ca32627888d9cb1742485a2d22bf0e58b91713a1ab45390b11a85a3a890ee9b899091dc84a6c3951221a9b4650aa77b9dec1))
(br 81
(br 133
(k 6 8 0x91c4cbf12e25e26778931153ea7e0e22c8e93e7d5fccc778ef44cee83872d2d234d81dcae9127d7e99027cd6978f849a86977791f0973cd0d7f09)
(br 141
(k 6 10 0x4c51313153bbd1f2461dd070ea7cbbcde4051d202a94557f330a72d97e0c54c5ca204751c5d29b2b8465017ba6cef43840552e93bcdf4f20a47d31819313be2b09)
(k 7 11 0x464ef1559dafc22b554757e4e51d2b54e849ac8a84ccc63a8c897a474f4250e11d43666ef26684d0cc69b0839d8e520d322ab072b422d2cd620c5f98c2350e7d23a7c9227287116c7caa2969ca832b92f3e4830fae543a65364b5314648c85b102b58e9a9a0d3657083132452d65b4dc741065721d36f9091394ada5a460c27892257419155fa351713)))
(br 77
(br 133
(k 6 10 0x44cf7a1ab4c10e5a597e2fc86a53074450a3dc95227311ad5a3dc9f60ccc7b8f760c24499010e6ad27d2a4a51d42513435ee4050d3bd134388720e88a7d7e99)
(br 129
(k 6 11 0x444e93dcc11827d151294ce8d8f75688899d1b748e960a9c43df28ea2227dd223a8acc498c44e93398225f0d2571d7b856a1c938da64958f9989434c55a609194c5d309)
(k 7 13 0x30449872d0d0a3bd82451d29791a107457c9c49ca9e46d0a748e5609f43e4a9c04e541c43aba99c450a6088318c8d10223b4342ae5d223a611c48756a2c574aeaa29cdad538797e2a70f2fca641d063a4411c4831d27b96c96afc4c6227488a9e353444f9a18ad43e5f5d09e13cc2728ee469065fcccc611487cbc53d7987c7497a3672be5264048339436ab50e99)))
(k 6 10 0x60a9e8611974d0c5fcbe7613ee9304d629c88a6453b044fba6561f2a78d8404e5a597f073043b9133bd0752a661693)))))
(br 95
(br 117
(br 81
(k 7 12 0x45511202454488fb114f90d21a88a0a9125a98c04256229f13e7bc76d69910146a3a47d2946c81a868d9459bc74aea703e92f989d68e72897a1731809014c4216939e471989434c4fb114f95123ea1bc497c040be574ccc4388ae47d4331c463ab509ba04918ea5e26f7b59d0d11d2b94e9ba3f03468e5133010de916286329c4449347778454d69f13e8195e1709)
(br 116
(br 69
(k 6 11 0xf715285cdc44454a6b1d99a475710b9b94c2a3099189ac76668599c202f799a571b267071094ce0e4752e7b9234c52d222ad438b91cd074f88729d5743)
(k 7 11 0x77a9c53872ab612395095aa5c4290d057388fb115a885236129f042a354e3bc49dde872125a98c5aa130b4b90b214a928a98a16424d2b54c8b542453a134324e96a13074fa0c3b846a1612236ef4a54eab25e2665a3be66224852644b90b332028693188ad6aa2bc8692f88ad4a194395a5e91c243383ac451d4b91d7b91183cccc6256b50973acce529b))
(br 86
(k 6 9 0x45511115444ae832ac50e2a88a64475e22636b8082aa0c7388a9c28715988a1c54a1c75e24c6024cc95cd483c2c5753346a164ccc74388a2c88911a188b26303858a1c45df09)
(br 76
(k 7 10 0x20e9f48c43c91a994c8491133c0c8795e338af19e222be0e6320621e8650d318d8319ad0d83a2c4683c91696c356221c43c2c31c756a50d3e22a8e88abbc63869e44550d99a2c77c244f8ef2170d5acb60e83)
(k 7 11 0x3ead44f9a250d2b27d6a83068c54f1a189f99a2c2a637880a6353439cd4e2a673246874d829e62e5212ef559292668b1364f98c7891d8091f476122d50d94a0e0e13331887212635aa6c4d9314390d46a9c424c619e6645899c1d434190919d2f50ce69f28650d4e23b438494347d0d99aae2285)))))
(br 123
(k 7 10 0x85a8c8b1031bd3612d7c92b2b6334321681a3d263e51f15a48c647c8c58ec05464cd1f14ec555c6c46501a988b8e92b2469f23a4fa8c5163a948a29f5092d63293858a8cad091363c55a4d48d24c9b95c660623446a8c23e2ea915a42ca4c8e3a4d6020d26795854c75ca8b212868a2cae32103498e8694750b94a1556e9)
(k 7 10 0x3cc1c889d210a4c95a9797a37031d2578671ca55ccf110cee9818a741ce98da6c21ca781903569092bdd224e4a51d8b94e850a739ab636ab0d626707212445cb034d95639491107999d44994ef98d81e3334f9f44552d4fa644dad44bc2616a3)))
(br 81
(k 7 11 0xc6f7246a709c95e2a1dc8496a573de3a08d9cc8d1508d45c754f37058a1c9f4194e2649cabb35314ef1f09b5a91f4743198b1584c1c2491523f1122278c756a11f9cc45154754e2351d2528e9849b93d88c5612ef22225f1113f1fa590d4244beab1113546a5f013089ac6c53a3e77c45e246c9da871141e2afb)
(br 65
(k 7 12 0xb120a94a3aa925a94a56998ea445299dbbc23f3b4f8c7432128a88d50e2220f150a7a19f68fc050928646c451da59713c5091f648e87011e250c8b35c744386b8e868d0d3f119eab44ad1f8091f45de24e486a232b2229caa31f0c226ab2985e238ca51a4444b6863bd3578974a1911839c53e41495a2f0d0fb1107d4d93b7791a38ca56245d0f0aba1a2e3ae9)
(br 73
(k 6 9 0x2cef715a4758337182889d243c62cae36a71177484ad1a6788911978a745e36fb236276b11f73d8892943495c449bc749dc6dd2ef21a94a3a1d5361298b9297d9c58a0f174cdc74a5ddf07)
(k 7 12 0x1070ee33a0e9b2ac1f69f4d83b9ee9b568a19434dc669b60c8c9182460e5395a87a187b9d28b11d9b8df3312a589d237d4c60c8d3620a7ba249b0ee11671a1ba556531de1d24bd0e0e1dc35cdcf7137a1884cdcd6ad14343486d9c86cdd2a0d7378290d0fb437bb041ac60d4e122221c61a950e30599c1c25e568384ba2c3de1e7da187d2a2773bd0799ba53663))))))))))
(br 133
(br 107
(br 85
(br 111
(k 7 12 0x85117a1a2ca0c2486841afe4a4a52528f312434384bac8892b4b496c556209533a1214b4324c8345d3e424a445c85090cf2782bec414bf4892a4b50943890a134f49d3e155496434f21b17498b125aaaa54bf8884465a95414568a94188b4b5132152be418488a565a17591a224454a8723e3624ae984bbc8ea6a1472051e531cca5999254ae464351949526f7)
(br 116
(k 6 10 0x8b08b4797f3311d4cd2e3bd137588f24aef5dc244d4e6267552a459a229ba2e8b5f86722d1e214a92ec5aa4a7377c6c2a646425de4d492aa4308b324d02855f884917130818496a45ccd1ef7)
(k 7 12 0x2debb3e496a1248962ef10a24ce25887794c2e51d29aa4b522d0209f428815494d1323245b4d22f7091d5492bdd7e294f77781165d24a8111940a14a6f73bd1f1b13e5f90914b257c822c854f89147c95ee2c4f71ee50ce69f7d872d052512e4aa272d122f712309087489628ba131b77ab424ebf47dd62445f9848b1764f97e44d1f097c85da3d4f7d82ee272d12d496af0946ddf11)))
(br 79
(br 99
(k 7 12 0x1090998e681c9497a0f2317f114d85fc4499a430720edf4982657f25137448995fc45a6f91031322464b352948ea13234d87141c4de12c14981d612c10e22fc534795b2569bdc829237b845e427bd0d1637d111ee9b3983e91e4855b25445a6fb)
(br 92
(k 7 9 0xf710975c44458937b838a0dd707206495ee22a92c25d613390bec5fbac90bdd16ad0f2485ca127257b8e525e1224af713590a4a55e570345ba48ea4a49436cd5d2242837d88b125569cc41e4274a0dd6df)
(br 134
(br 111
(k 6 8 0x445214d43069690cb5312068b2063994b544892670741bac234952466a58d6d978eb3dcf929efb998951064a9e66293)
(k 7 11 0x49d0317eeb0e6f725a7bcbc93a66779f617e991a640cd3248e67b75c44458499e48b7d8937b89093388a0c9375c1c55c9b1070775875dac42c9459a6ab57b93349c49bdc4a92f44512d37db04938c124a4c9214456a7922e061669aad45fc95eee9093ba6061833322c1f64a7da4dee1c47c85d7da44c1445a68f))
(k 7 11 0x698f759936212d33de5e88a64445de44497c25f64c509495114bdf2475097bab455d4324dee08aa55a6fb23a49612f7b58ef3dc82a22fb3cb04425ee9383e92584d5e06e902d97e2fc72ac5059ba6e0647499a0639c944248ecde4a937b8368f23896c74a0c4951549bedbe394fb13749607052fc495314de06e921292a3af74582fe4a2fe22f924a82849c251197bec8c91926a608e36192bdda68f))))
(br 73
(br 111
(k 6 10 0x22a96a12ef3ec588ef262f925afb47d4c7d8fb3bcfa3e552121a79e4749954a0e258be4ef0ba4bce6fb56ca496c347b91e11ef910247bdd62bf044a95f2c7)
(br 71
(k 6 9 0x43c778b18baec52952c73dc224c156c243bdee1633329f0f15a1e5633142576fb07f1827312d4550f7d9debb589f4294f73f8e61cb1d1365fc96064c474c755299)
(br 95
(k 6 8 0x41c69a1e8198e9912e81ab442922589292e5255686125c8583bdc4145ca161e4945ca15ee08b40973438187ba12810f29499442ae52ee9)
(br 119
(k 6 10 0xce59bdc505617bb1c7592e4b50963cbc1f44bd0b09598c743d035290f5890f40c81b1d33111ee4250f163333de525cab4928bb25e664453126f251ee72ca61e2e612e9)
(br 135
(k 7 11 0x4ac1f5ef19163111d72505399a4ae90c12b5d62b496aaa97c45f221325162a8ab4c17b955195d33712b4c42cdef25445322429287397becf7568fb166f7608e5494408e70574ca425c8574ae497931445f2305eec7)
(k 7 11 0x20b2545d3741dd626f112b431e5b077c88ba6f0374903242f90b94de06e91378ea422e440d5d59cde4a26ca592eb394bde9e7f097748d37d8b34dcb9758a592eb37b98e4ac25dd6b324a3e8c17d9333a496982fb86aecbf2f))))))
(br 67
(br 89
(br 76
(k 7 14 0x48d354949a82227981cc488c24a592852be511969112230320af724b09408a795b5512d889e4e7371a6425d63bcf93a61e43cef14b2f7bca455e064b52f7bc3443e024bc82c3cbf75892c3c40ccebf7490d24b0f7b8a54448899c43e6a889cddf1b)
(k 7 10 0x6548c84a047b9de951197b9dea51f2778f921e8dbbc4852f8da1aeb42c4477931253093dc84bbcca2524265ef7212ef4b82d65e87bac1849794bdc25e52ef4db045287348a2e444c12461226e7f1ee52a230f2fd16ad15a5a9411950d4290940887a2c32ad5094a94f2d497c252e44442ae42930f45a054ae9))
(br 77
(k 7 12 0x2949a94b1b17f291d27ba043a61e14a40c3dd7532227d9eec72363acbb9797e263290fe5da4a74d4e1e4549bbdc94c3c2a485a0842d8e4a49532554a55ac6dde3bd2f1de7dcc45dc258f231d67783be22749832987a0c60921435d231d0d4de2207f3dc34779eec7286810f74dcc240a964a3a44953152d3cbf091d0452cc69e9bbbe3618238a22444dab50b592a651f03)
(k 7 13 0x4bc11139d0d5a2b5be1f68f1253ed1ea569b1c102a90ca40a65d2264a969880a1a849168190969a64a9a06b1236ad08aa04839bf0d45aa5d6bf1d21f6748f93ee0e95589071f68f1f67cb7c41ba552206a7a1e8b1237cb7c89897b7ce6fb569214451b31c851f27dab48d88b40ba49492d485f6748837cb7d4abb)))
(br 61
(br 77
(k 7 14 0x264e9889cc8791f030fe3bd8f23086a4a75a048f48830933233f8834b87dc3c95cbce61f43fa648f81ac41fdd2778ef818278c242afdee0819293184c6d2987acc1de1e40cfe1eeb35f92f236759eebf86887bec5fa5eeb246f7948731d30347ad431d0a11b40dd2b5184fe23cc71847ba052ea5)
(br 89
(k 6 10 0x14f1f27b8b9205d30f45a94435ee425de43cb5425d29521e7c822d7f1b40c8da530f7492f23694c3c8da1a40afdee23667778f912f92bdda699)
(k 7 11 0xf70fb48a9434dee34d4a8b0eb588eb56afc7d88321a41cdf446a713758a3c1c3ae3e5fc442798f2f69a5c0e95a9076fa556223c51d0f7c9d28b0ef8d8ef6385d22674c451f09569133a4df25e759de485d2254ae3bd03290819fdd277c6c7c9de6fb1d4abb)))
(br 77
(k 7 15 0xf73a474bbc59cbc758b37b91b74afc40dee8f17e7b8f75687ba3697c35014c84abbc59a06f760877ccd0311ef70bfa39de97c6dd335242097ccd4328753399f275c3c97a36ef4a810a995abad7e20c40d6abf132534aaa9a995ac3dd31117e779ca2148ea6499a068f7b87b9cb1d748f73bcbf59a0446cad9092a23c56acc8dc0dee1ef2923c478b340cfe77c6c4c5114066681c3dd2a5)
(k 7 11 0x89b7cd32a444dbe3e4f769a947c8eb0df75aa506bf226212ef3e4fb4a8fb3a51644cd3226ef1a617626fb2a6e94788322c69869976268f23a3e88345ba552043cf2f95683cbe5be43dd28b12974874ca5be8352aec8d8e95288b23e979ee77b04424a53fba52a46ceb14b97bdc46d7ed31de40d7e8322d32b3)))))))
(br 111
(br 85
(br 117
(k 7 13 0x29443a242962e3a606ad22e4252e34484a228928e24b092c30d24b11a593128f11b3a0c7891f84ab50e26a98a54a390eb0a0c8e94192a24ad74bbc25a93a8e834390d4452a3c56228e446ab1f28f0d9088322ea3a7f0d82b8c47e7e4d511b391d14641a4688d564e22c48931435165313f4292243516e328c23f3f4893f122ef2b89143a0e8ebf)
(br 82
(k 7 12 0x44443cc4a0c9d2b12a4acad8fbc44250e45e56e914745de255481ba4519a256bc63e8f12715b2d4391f49c9578a0ae312156859d2a739592b22439ab58e1172124284a5b1f121424ea2b4ce41cfd0e4c44b5471124ae94148292b74c268e0cf214164e51c78ab52b7bbec8e98e4c498be5114252a4b4489071110656bc441c250e23b3f46c95a4a5063b0974895224ad23deeef)
(br 92
(k 7 13 0xbf4ac748ad20e3e0eaa3d0d1e2a445d3fa3a148b24ea30711766a49e22915f822e6b171232713145a5a8771bc42c521938a3c242b642244ad9f9251a256c543acb68e8b4393f51ca31cd2efb096b8c738b840a8c84ba52e2b52d46c262969d68f0943bbc8ea1a43496bbcfb17e35caeca434ef3ec5fcae8a252bf23aa3a3e4af7)
(k 7 13 0x23e71a3d621354ad0d4fcbf4729f115f85fcfc5fc6dde2569289386afca7a3dee34441cac446cee326a338e39fa36bf3e4b396182bec415f6f793a4453cd12244f926ad7d874a2468a55de45d061468f1127791147a7c7daec8f97e345de345f6ad24a23f117c830d4c44cfca37d94777a0d0e24a82c7c8f22292afcf71ee49d2582beca293b8e8f71ee5f9474792bbd2309))))
(br 81
(br 79
(k 7 10 0x11d488f1528a2a5af123a90ba5724952d1e26b1e2485255ca0dd707122869094791d25aeb7882d9e47122238915233353c924918b6755cbbc3ba0e68893a3c88b1c968831dcf2f152893a3c56b1e121ac344e6344d67d22ab892d1566a53e22710559a94a791eea388749e9e21c8f20d5a15c53839d572fb1074c52175890ae45164a98bae8e2232d1358a87990ae5f6e3)
(br 67
(br 65
(k 7 14 0x167102771de7c8a2a05d73f086cfce93be263e64e22a814a42228d30952389225454540c3493a8ee3759547588aa7f13135a5a7eeb77838e8f311c6eb819e4a28ee2e67e1c75326229626174812968b6778931515f228a718a5515e3674fdd6081b38e3a3881a2bac4443a9e288a06ab1377cb425aefa98f93be522448f9d27d9de81a297309)
(k 7 12 0x4b66323779c622a9694df6b90537da3c29a0e71854879a197d721f2789d71f2b6549d7233ec3c5d7553b9433ed1e91063bc62644cee47817e7e639f484a3c98a4ea2a5a51612777daec3e63e11ef7899414a50977927718531217c8b94c62a31e13750ee577d8f9464388e92f8ef2183898a14908eb550eb2d0ee3888b32d143c9171525a489290fb458ef2d3ca95e2ad))
(br 43
(br 72
(k 6 10 0x84ae4e343444d27639314d4ee41d16f124a84a4ef914f4c62292a2a89a4e514c784bec31545425138ca4a2828cc4c0eb0da790392afe3af7)
(k 7 11 0xfb20e44d27296a1a7f0751d064b871d1d7eeb1021d681116418bf3ed1e75a382fe22850bf889d424abf7ba063a11e45d1d3556ae42b63e242e93c4f925e0e0eeeb3dc56a3af1899c647d432264860ee912d8f945a1be447cee4c4f21de5a45bc5064b48b2233f0eb4713f49d4f3baec22c939cd8e24f553bab5f6a5))
(br 73
(k 6 9 0x96bbcf13dc7daec5d8f73be3a3bcfb39c2441e96474ad4b8777da942b52eeb0f731d7e20e6b2b41ad8e78afd2e4d53f0ef8e8f13de273321289cbcee91)
(k 7 10 0x811c6eb2943bae441ce321278afd8e1d6553dc7dc24ee25c7c916771f20ea7978afeaa9104250278c4cee41aec3bd073585c9de2625d0671863a4ef124e83baca7bbc3c522f75fc747d906718eb1ee778f77898e49dc691090a5b717889177ae57f47)))))
(br 93
(br 82
(k 7 10 0x27de32b0ee75856a1c889313a55a7778c4c49d457c891c85d20952b65b1378c1c39844cb5098993e3a526ef0e6584ad8981dd2a734f8638492b5e3130ee734392915a89bc526fb10e24c90a267495ca2a1e523bce9111779f67495c3ece9a2a1d0220e89a4c988fb9091d3add241e265720e8989598891a2a1de283)
(k 7 12 0x779e3133ac75907222f189a1c838671ddde21df622e43c4d1e931d610946506954bd1348891be4f13ac78c4c4d62620e12fb43878a44454f1425f6871e2eb49ab445a46414315e313488fb020cef0d7d883314b578c4d0e1267709f9dd2621b133a4ae2429abc4a2c350e8375aa4478eb83839c24eb7786388f39c25f69f))
(br 95
(k 7 11 0xb9049d527b4897222282a4a911e241886bc4f941522a914778ab50ee315a1de9fc1c1d2ad2a5df471e23c50d25d6a21a5509986cfd5287418a3c8c989253c49fc3522a91c628f3178ab5161c622d2a4892eb10a3a0c86a450e4b94745aa4f6eb23a878f758878ab509438f738c89bc47c8f97191d78ab52293)
(k 6 10 0x1cc43ab427c8791843a2eabc850539a9421d5b130875687b2268b528399e2b94753ee31134893e44c78c1ce33bd4a93)))))
(br 99
(br 125
(br 131
(k 5 6 0x1ec9f08f95c4454a9f51cec3d93e15c52a7d4727)
(br 136
(k 7 10 0x11271a7ca32ac7194628d3e479de950f64793f47c9f51ae49f8ad25427ca32989fa1e5356ae4438e64fd469ba5cc429b0f3bc9f3991f03da6c629ce870f9093f3bd1f51c24161574a6a528c8f9f8ab08756a8e3e1465dcb5df13)
(br 146
(k 7 9 0x48aac718910e254a1d5aa314a438484a660c25370f091558f70a7134d872a1d311434388726e8f0951bbc7b83dd36719468114749d4669a450e8f1461f290a967614ad328e4e15a4dd2d219884dc15210e6c128e129f)
(k 6 9 0x8abc521242252f14854b3b1179093f51e2a28f15478a51369521e1f310e64568e029d361f2152a47090a621ddf13044aae2622c8f09523ce69f11344aac1cd5aa3848a344c8148d36c1))))
(br 119
(br 132
(k 6 9 0x11f1112e87a642271112a89a455abb111478734c98256a6c245115691360aac4bd2e5f8489736146449522bf49835a44735589116197a4a88b94a4ab50ea3)
(k 7 12 0x24c98a3a89a8c988a33061a9b1462fcad1265fa26a30a32b5ee28e26ab488e517e55a44246f7a488fa0a231d089aad224b489a4d2354cc5360f33105dc465b131ee889854b25043903254d88e9774109b2ec93a0c1c8e97698c954a0bb8d98226e4b3125e929253950f1304dc8cbf17e9392c75467d111498e31232fd222fe1e9b988e528c2fe6672a4e2626c7b8f752a4c5f9234da8e3a99))
(br 123
(br 137
(k 5 8 0x26ca36084d94649d060f3f24a24b1d0a5a5b95268f1468e8932ac4368ea3488938395abf)
(k 7 11 0x929ca9b20e9f1074f9ca92a8c27e4aad11e5195a25293838a3a3e4a15b2949492caca0a5278c1d4b3b027e6e9b608a09268f047a4447b053e87a6c49941518a340c51a0536147195048192b42d4522bf92891a8c52b4c304853e93252e4a9383c7456937494a309118686ad07d9b894c9686c14d8304e649607374785c903488a34dc957f09))
(br 113
(k 7 10 0x97917264a3528a32fe3a1462a5273f8981a7414ca3ca393c042665e28e4e1caa312743ab62622213f039888f93cbd05092a8e4f1352be41012e93f2f5191141d1610e21c9f52ab62e13643c912b54b2f11548afc4be024552256c4d32f1)
(k 7 10 0x41d4656c4c26f094785195b095f92524a87a6e09f91a657f3124a20a9f9bc253642488a944c9464951147c4c3954b0711b41d254889392584a454649492c253ebf69be443c3e891cc5332f4d8519372f4457e1132b5328f2262b572bf2568f8912e57e08f9fa2c9989c449595a122529eca39388b89c1da6f1)))))
(br 95
(br 117
(br 136
(br 131
(k 6 9 0x25a8aa3a436aab113245972ad115688a9a1b475564a2a69fb44aea3015d07553e90d8ead425a970ae85419254b54626683282a3789729f)
(k 7 12 0x52c51cfc3c53e3dc3c78cbc878f1979559f896a63710cf551e31f1e32f098a65c678c3ece871098f91f17278d0e1e0b578d565e9716a1552d1235d2d4c243c4350e26ca32b9573f4292e0a327e4a8aae4ab8484d5325ac7de2494849ec8aa6441936b50f659a122ae7e851e24d956419667f2123c65aa325a7899ddf472624889f3e84fa8da2434569154950d59a1c9f4c84b8d34ca1c78a7d6b27))
(br 116
(br 64
(k 5 8 0x84acc5150943a648093fa3a6c26c8b8ea0222d06a924a848f745aac80882a8b094968ea3)
(k 7 13 0x16624a5741a649724a9f13626ca61e3312825aa1373243434cc5597325419091e24d92eb51e2339064b8f221d0a99598b52369bc2455c9427cfa469324b51d1c1ee97494c246c791ee6295cf115a8084b8e9953223a43cdd160caa8c34a393ef124f015acd45c867a3a4e495ee116652069b2a50e116b94f87bc94809ee8b0859fc255723))
(br 131
(k 7 10 0x10d09f9689f86bc50108b0aea38d892c15721154b53299ac42150651c861a1a69727c1f475a0a8c4fa3e908d12665a831338a97118b4196a428b78d1c2029b1228ea028b2987b1528b69825e1ab10e2a912ab516a994190125aa0a4b472022d4d18e95d4681)
(br 86
(k 5 8 0x20c7b2aca1a2c8a88aa3a98d1de29928f2524a23745454908c248c968e2e49faae4709)
(br 81
(k 7 10 0x49c8ebdc5728684833a45a247cf624480ad4d1424af471e23bc574882ecb4b534509226719ee02424a3b8c0ce7da38999abc53f2f1ee49eaa26ef749e3a1ef0d1723e92748c144c90215cab48c268f25)
(k 7 11 0x28f09116a91ee4050d2ce8e9b16614e4614cb3a3aac2068e33881435ee0b37bc750f2a64186759d1cae2445a9522cd23472525460a84c3d0e3bd273dca2b8d3e1eea39665720a5894759925167093c61e2d45052da3ace02878d881a6c7b20a84acc8a882acd02455c678a4440d363d8e316a6725d670114771a7e5e99))))))
(br 123
(br 92
(k 7 14 0x9f4789f74a6c9292510392c75021d454c953ea328e51e1a2b451e1aa323a0ea53a3a3e4a4748ea1442d14479464fc95d2ab1458ca1223aa328aad23226c9122f1d86a16362141c5e34541423289a3a973c4fa4790b413460e1418ea1422c971e456a16561e4858ed15d2244ad079479d256d2c569418ec0c28e8eaac9b344ea28d2256a164a93)
(k 7 11 0xa327c51ba43a88f24ca341e3b1312d78a120a4a661b1d8d85163313051a048fa0c760e24c2ee6b8e877a3a8c425132b56642481c754657093a7da612c25c251349d6627693a7d468f15a1ad4642527478a389aae4a91086a452b9288128e8f28c40ba6124dd292a30d08549a068f1022ba8c5266e9292154442d261b1b1469188549c1c558812156691885498852a4f151ba63a9b))
(br 119
(br 81
(k 6 11 0x65204a3a0f1309fd3e2238d326891b92897a5d07898a3c94ab84a444ba6c46515445228e93e454f1a784b8ee9327e662449f6884fa5e12b9)
(k 7 10 0x21233849c255a2ac8ba4c83a6e3b1b1720878890309598e346cf1252216370907f569d2b94990910e3c4cf1146c237314250e4a4f133ba5370f23684888a6cce46cb915b0943c0c16b3f10f091ee2240d33425d23a48e92984c456641c97a0e99c4c4a6222b50e48c240c30956ae52697))
(k 7 10 0x12546d0744492a0e21c9188c4c4bc5ac451b4c8912230f09192862cde229f4789151c24838aaa8e224450e28c86c9c9b8ea93c6c89c1c9b9355564e5562711488a9107419224987d22ceaa30f645d26ad5cbc43c54634d0e22f1b40c45e365048dd3e22f1051a22f169c4c8b8991327b97a4a28e978b340d0e9988c9d2244450d1145ab493a8d72e3))))
(br 105
(br 123
(k 7 12 0x2129f12e4253efb14f8c895c253214b0956acc4249f7d89125e9721e8723a849d69f599130878c90f4091949c244d6329ba271d47b04a3884a661e14a48accfe3ec8e91da2a1a55acd3e23291087598b09a3094f95747147389a224eb32129f489745ca4c40d2227c93acda2a547c943c4fe51c49c751e25a8ca452b11396a32ad29e47c752f07)
(k 7 11 0x718e34d65e1c678a955a609114bc4bdf20e7097da3c75b8e1e9f1468e8e5125518a388be62624c49bc5723e445bc54a3c478a0472c451d08f7c88325a911f5e313090ca48f7c82ecada2aab1378a9417c8b418c54888b56929455211063dc9c489e22b642242e52fd15f6b90a0b9517979178fbad2f07))
(br 93
(br 119
(br 75
(k 7 11 0x304e9253110e9498f14245acb623131462b50726ac125b11898ad28d2f1571184a44446264753142469205d29b0f156897c552943494a5af183879395097483c4813ead4949570988bac9492d7889112d22697ca4c23cbc55a13f948a0c4d1796bc60e4bc84c4c3da044aaac9787dcb626f1889110ce226fb3cbc4514fa5354584a05d2a5)
(br 59
(k 7 9 0xa33a45192543dd29b1564949b5889b21e7d74c7453c7324e5e2ad462ac4da05d309098a56224960e9788f94792aad462d494ccc3c840d15cb2512540c25d2eb08f568ad52875494e5424f620e425d28312551bed2644484ba48890974a955713)
(k 7 11 0x899747911388a54849094a90d4dba4af470ab6083c891126734ac2497bac4b5e31356c5c7492922a9487d96bc6260a528de32d4a4a5c95d7070b13a63a41c2ae2e2b5177da448b8b2911aaa0d4b839f62615644d5a911d29b07dba5366715a55c5e128f0954bc4ab043053675a12e907dba5367899e8e1d6c18ba0e9f)))
(k 5 7 0x2b4e927c3965e1dd0d99872c7d6a2b62e24c4dbc53f07))
(br 113
(k 6 10 0x4992a5191e264ad39423c0c789ca23bac989d70f43887088a1d82eb0ee1caeb0f196b450ea355bbc4bc56c5e0625e88cc492a231d878a3c95114bc3462292c3c9795b1741dd69f)
(br 119
(br 75
(k 6 9 0x589471d4247ca2a56919425cb2f0e589a12c10eb94a624c6125d53526440c263ae912d27d0f5c856cb62615b2d395d64550f4fd2d8e9314a43993f2d43c978b0a6652e54761311)
(br 67
(br 117
(k 6 8 0x24a576230f12946d32e508e558ca0919bc2448c95cb6113e2ad37729114945ac6e1e9b22a88a4a504c144612ad)
(k 7 13 0x2235d3945cc543966e45507092265543ed1e6278888a324dcc51396888c4dca0cb47396134b15a444b912288c25cb1b11b88a325c81e56a4c98347988889371113acc62aa2d1c4952226f2588b96130328a3a472c96265352f4a52d0aeb0561a3c9612f72222234f5c8f146c8dae48dc64428a3a97256091b5aa6e62244813041ce9a0e729aec46130f))
(k 7 11 0x2549312249d3c3ad0f4a8b917d1322223b3751dd2eb4999448917898ab24c78c5dd60c2a524c9184ab4329e20ad9ba54e92b894a3b0921e72881d063b257ba6c3f946398246324dc0cae1d33b474818e70916a9b33a2e1414664a7295b1310f4098215b2d49523091097493792c75ee8f02c256c44e709ab8f11114a91122f31749ce1e1ca84cdc3a6126781878ab5d625a1ce4b0926e1ce4b1d3adee9f)))
(k 6 10 0x4cc4450d165aa2e4de12e91e2ad1d2688ab3c55a1d2f187a7c43537609d22126895a72cde5e26ec126e55ba43966f2f3f88e8ad3a443b0613371294dd0f258785c957254353ef7)))))))))
(br 139
(br 85
(br 111
(br 119
(k 7 10 0x159488e95653e4b5ae244bb35d1d8d88906e5da5420ec24e512e97583deb23de3a9112aeb71c345364e25672a289cc8d5e2bcd7039c452aa59684e5454891d52b8c52c8dee28a912bca58dbe41cd2a15a48926bf3a45da566ba3b3d8d8ad20c3465a4467a98a544a91d52ba5d709)
(br 124
(k 7 12 0x51491b5c4ce0a4f526184d1244829212fd05398bf439fe12246716b88752d0c4797e23c95a0c91afd5e23a8f10e8352852a4b236baa45f8a52b67ba456648dae2234d5144b54539d6533085245673d3dca59589f8b1c95ee9127a27a8f7ba95c727)
(k 7 10 0x4251d057a868d8db5c54888cd5255c84167a8d46613032224d5d21d27f47d664d51171a1227a93acc5891a93b5c59a1ae382bac2bceb4a8eb7481c48d75a55c64ac516a6910e342c757ef12064251d4784590392ae4af10991884a3b1981a457e4ac95891a5691849234ad7319091296572759858e325155993a44a52e5c6f7)))
(br 71
(k 7 11 0x24626748af2e636f708ec6d137b8499f6af111448e2424fb2b523135dbbc1de7cc4482a12808e2e91d24cdf28b10977939495117caee2622aaf029d0e2a3bd1196aed2746df6d71764cd033dcef0fe8c939163a3c95ee272f777c74778c104337c95ef274890308ea049192bdd4ae3)
(br 116
(k 7 12 0x54ae4af2264260612a50d1b44abdf6c71ee2e4a523aaf8dbbc3f8714f8851fcf76281dc234a68972c4c139505529a94e267da0d5e25c72892a134741abc474ad59c6ddeeb0a9638892728d0ba38d0d5e2bd09758713ac424e657c6dded7)
(br 96
(k 6 8 0x18e2268957bec47d1305348acda671bdc579ee16705166f79a8415667da7e4e1669f69bac488e65797608389c346988789c2484bdca63de36ef)
(br 86
(k 7 11 0x17e4f8a57cb8c4fa12eb07f59bdc31df67ba323dda6212eb2127d9aebb34c3e525489e2f77794c7d85ca7dc62347f1f69f759ae1a71f1d6b317228a7f48b8c2964258923257b99c7c8bb22dae27c93be42e53e116915fc0dc6116d71274fdae9f7d9df431ee24637bedae24ef75f8bb1fc294feb33ec84b5ddf1b)
(k 7 10 0xfeeb31c7d8d347df2d710371afc1173f6b8b338c6775a7c11384aec2831384bac21e26d329bbc3f8fb639ee0defb6b88735c72943315766b8bb35df73d23af777859972f712272894a4e3aef35d7f1b))))))
(br 73
(br 117
(br 105
(k 7 11 0x7892f71a7c2bdf67192f77888995ae991c642511779ae27c589af1146c25e224b54578cbdf6ad0fb86b043fa5e1ac834c81ae5ef15685f27272a3a419296b91d35d3223b39569942726b9cab12f8b141ae55f07)
(br 119
(k 7 13 0x4c5073dc42c343393ed71061396bca51b11b41d628ec344a8faf14c888becd75690d2731b09ed4e2246d29a0887ca562650e23cae42565a9c92987bc5d2af087cf61223b3d8d91b28e6ba736138d322731b1ae2e6736112e2050b3d7491b38cf156acc8690d0b1419c60e1f6f156aec74a621299cbc4bb838ad25235e6eaf2cc9f84825ea6b31e2494ae3a5371c51a8eabc564e274a7e1adf)
(br 98
(k 6 9 0x813c5d2b30fed7084cc4814c9d2a7046c85724bc8d78841e423899438ae48793983bc5d2af1ae83878c4c86b5ca0953235e307578f10e3829e33943566df)
(k 7 11 0x7137cb91aebb1723ecbe304ad37daeaf15a514d742a9c0e93fbdc60a7d6653913173052370d3c45894b2ecf197888ab51afb5783295a584ad38ac474a347dcbdae38c38d3e868f14e49f434feb308d82a1ad76fcd443d325697643505394991e23c5f6ad2368697278ba55e2b4e921a3a573076b9131d286c1ce335dbea9))))
(br 105
(k 7 12 0x1ae9f09da7dc61e29f7d9de6ba943ed5e6b8af1f67c8fb58b5e223c4ef38cd715e6bbee5e991ee3be1238cf7358f117ee3988ef6b8af35c5c95e6b99c4f97257839cb5216bcbdf6ad097ac486a7daec10f95295e15e9905cb8e0678ab57e264ad77c6c62a1a31cef5285dbbcf984895bc4ef28afb5c89590d8dbbc63be43585f3e50d95bc44ace5a2bed5e0e22161a15f4b63be425a90a2ab957bedaf07)
(br 113
(k 7 11 0xdf13fa19dead31c6fa7c43d0346d7e7b9de46d3b6facc2b6062b5be2458f131ee10f39c6dde1fc8dbdc9db7d6611247c6447aa478b158ea513e2363c54ac72cc459f658e2223636a7428a91cc7b91a8b2067bafd5ab9)
(br 125
(k 7 11 0x46c57a26bb1824f854898b94e68f152469f2678788f1722a51e9f819254a4628f92c5532d0e66295321129389292e50d30901444e6495530f12915ab92821e4711cd628fa1c555e14360871194a19cd5b291830d087a344a9c55e2623e9e4731f2555888ac1d2554a3d76d7)
(br 129
(k 7 10 0x2e48e973253a51b0a51334347874c654e2e57e2e47ca960e11ea589b1c5f89118aa55985fa3af789b7c52cbb478bb638c72952554883b1c88a3d8a0b62a4b15da3c56a0eb9728c70f2df1be4798e5b11a60867395524649aa4aa927d8f3b06737e6e2fc9f5ca2dd2d7)
(br 93
(k 7 10 0x1071199ca5a8e88ed2e1b13043a3cb320e86f90ad41cdf15a479be87d0c224712a51ec57cb5c43e360e709294d79788f061569cc889e23c5bea52be3c50611f1187abc4255a6fb5d2a11eaf21ad758884a14579396b9e2ad0fa20e7d57a3c8692d2774584b7e26ef)
(k 6 8 0x424569d2af11992c4c3e51d3c55f1b21e7cb5c9c9e2297392331d7b89118aa50f7a18f162abe36df0b62942b4fe33a1c7c8f99c8f18794117ef18eabe36ef)))))))
(br 79
(br 113
(br 117
(k 6 10 0xef0fe97b4c698b334dee166d3828ef20ad38887791169ace5e992627d9660ce2227397beda6ad1523f91615925a22713ed770720a4148292b0d9a95241c4b52a3cc35dedf)
(k 7 10 0x5d9bc2ee8e4acbbac92c1acde2fd470d75925a645dc1c5d8de1e5053dc96df1331a641c0c7792f69cee221ef3b3ec7ba2d1e345013c4ef079889e2d35688b1f278aec3c97639cedbea50732066b0f714339c858efb131818f128721445f68b568f13ddbeb9))
(br 105
(k 7 11 0x1df0935c415d70d1f6c712f75bc435df2778d77d87b9d6b325efba28eb688d71ae88bed8e2fc5fcbde2991de759112231f7d9ee222fb638eb295e2ad12b5982eeb288c2414e765dc35de434b5a5ea3b5df62cd053ec1ef2babc35d6c1)
(br 117
(k 7 10 0x3ec3060a9a9deb32564c52b77b7c3a507419032b5076b87f598419154960684b5cb36fae46b8689c4ef598831de60aec39a4e77aceae15277a0e0e41c26707418e6d715b39906ef1deb36fc343a44b5df07418836f8435de83b7d760951fe571112d33a6a77ba44d66213587cacef86b7d66f1)
(br 93
(k 6 8 0x23d073ec25c86b066623d6644488a1a2229584b04e6ef10d8391e4aca1c356603ca45672b41de21cc5790f39ccddedf)
(k 7 13 0xdf10518a38d2c2fd524458af920238ba51e282ad41c8886d1c66ae95cb5c22a6b3de864698a0ad35d0d070829c60e3c4a5c441768721568ad41dd2b9418af40c226222434360a0ec720e1528acfe8623d0781a2daefb2126b886be45cbdc3e53b35bc446677030c13461a0951a2f793c35f22e4af1d2a522ab0a9a8ca6a790a57cbdde32b6f887ced4b0af35cb61e4d6df7792743c78a1af722274abdf6b3)))))
(br 67
(br 93
(br 111
(k 6 8 0x86b5c628a94360b13107070a982b8c1d683838ad2a4a57192918b2d43626f110735e461066bc8ca5a191b13193a95c6f9)
(k 7 11 0x20e3ead1e254a3c048df34578abe0ed30a7c6c3891a4c52554a3e06092b1e86ad14a86c1c81a3df2d71ae14a549a6d7428538734942b32541c1d52d74792711f1312d4862631c53e6a8f81897a36a923691cd48ad0ce6d756bec568a92b62607f97a9c3c4fead52b8c26254bc55a43456b5ca7608f140c8338e0eeb))
(br 89
(br 117
(k 7 11 0x94bbc6ba9c698f177a946993d5049e9c72f77c443bcc54b82735351dde654a8f11ee8152ba4236ef20a1c687cd5ee77ac41df094167a71cbd2ac11623de5e93838d22f76290f35c87bdda619cad9ef1b1ee19c53a39ae3051b3de736115387b8dde9924e425113c5dead)
(k 7 10 0xa1a2d1b819037cb5c4ed3226636789eed3276458bf2e47ba9636e328250c8f7c89d97e71a64a5ce4d7358879226bc344c94a445230922252be47197e24672133096b9ae36ef0f751c19e224947374a370f1273992e444f157ab5de1c67ba65a6fb))
(br 105
(k 6 10 0x10111707548a3a450f2370135d32bf0d6106eb094bae0e6b25efb4c9829704abc4d60759e3079c9ca809ac2370135bed32af)
(k 7 11 0x1fc26ee9304ada1cfc3e4f1a1c3c0fead20e749f2a96bafc458395d2af11aad15e23eaf1528f15f4356a0d8efb1092985489ed4dde738d8489ca56c4c8390737e1a276e937c77c1de28357bac4691654854be462a2d4a264df13245848a2dbe40d013e4b98daa4818e6359432027ccc47ca026b8d91345ab57e182eb1ee7d8852e6363bc72a1f1b759cc80931729823ec3e4f33156a2d4ee3))))
(br 93
(k 7 11 0x2cd4aef1de54b5c3bdaea71f6718b1425137791b2363e4fb97a26a92067d9f2b16ba3c899a60f197abdf6203270fe53a95c61f223d1b848e323e26911e2a5778ef08f46e2afb12f638b147be5aead14e7181cc83939a6d77d8a775886a132f2c5dec1040c4c62b8e0a1134891352c25de3aca52262269157c35e22448fa56579256baa46b9664c5c65488377a95f2df)
(br 89
(br 119
(k 6 10 0x4ecfb14a6bc6c2a70d425be749292530960bac3ee1e6f9a619cd78d8419096bd84e375a647d8ad38e368f1392b6267d887ba487b7dd697)
(k 7 11 0xf11a640dd2d708b23e7635e36236d7819134744ad4b0f7895b46c51d3d4acadf2df11b13d7cb7d4ae30af69bec6b884a0a78b15be35c425aee915e46d2f6bb047889ec164e38cf162b7d2a272c510d3c48162b7d2e1e2b535caf11b25f096bb4c5390d6fb1532eb))
(br 105
(k 6 9 0x41c789ee839ae7dab41ae8b54841d169135d320f183a2d5abf0f11e2f9488f14a8f10838f8d6fb5686bbe4f13ac8f8d6fb4cabc3dcef06b78bed5a3ed821f6ad3ac1ad4a5ca2e0e97)
(k 7 10 0x226f76fa443fa66d71825788d3142a489a3e4a15ab92bdd215e6baa60e8363bec46d3242454d1273748779cd8235c3160e244a9b5dbf1310d6090d2e49ca8ef1748869e2c51e2a921a8297278a35be8357bac478c51cc41cdf62a2d4a1229924e77972ad5f860bac3be5e1fcef8d9723bc991dec1759cd4ee3))))))))
(br 124
(br 85
(br 111
(br 145
(k 7 12 0x338bf6389cab2a8c7cb37b842c349cc164e9112220d522a47dc9e0a3bd2721e22a51f6418f75f8fb436be2fd51435524dcf77782eec2fb4364eaf2222fd22a18144e6579a220cbf48d442fd2243d0d1a2fcf720afb93c2488895848226c3278282164f057b896c45ded7)
(br 175
(k 6 9 0x4ac495f70924a24a918ec0c93a5649df68da061f727236ef849bc50e3649df647606a51ae84895c260617f378d85295e3984b52a736bcad1b77a4f11)
(k 7 12 0x4448dabc81a3624c7197e479bdee46cf723688bbd5e3dca93bd4b1d09120e3e8d839c7d377d8f795893236a50a7819f6959cc87a1839a1d1b222379ef2b77c244241374acb5df117db5c1226f10e5652d52c45c62ccf7167058dc9c1eee38f92735df61bca58d852c760647c930891bca57dc9c988af2eda24752548bbe1223b5515d52a37270939d52a599c624ce32b8e34f8e343bbe233b)))
(br 136
(k 7 10 0x5f90929e6ec715e08d4198aa39f852912c58fbec24299abe3e095529a2af29e4ee30af34e4a27a8924b238493310a57ce247cfd162ed374252129e23ebf3304f4291347cfdf6d723a28d2b0c73d94723968a329c928a352b4434d1e51ad64e14628e3efb13d4a97f2b2566b8d792c4e121625fa268f95c9b98e53d7c4895556a1e36ef)
(br 141
(k 6 9 0x14e2b57e29e3ec70af414a391bec8f88691e6f48d7ef70918ea120bf38a4487899093dc3dd222b50f131763dd0a4255b3b498a316643c4d4a47646ef)
(k 7 10 0x11393b8cfb21289bbc49df64fc38c9e26d70e2589222463a44daef70a52271f7191312218b1347d4ae37b868c4dde24ee32fc9398a81b1c14ac57197ef7246848871ee9189bbe4aa30de4961224b0944df624ebf71847e3b0344c84a2693c95ee05dc8e422464afb048e7efb2470913f38a2e87136b858922f712568c25dead))))
(br 145
(br 79
(br 113
(k 6 9 0x3ed0d1f63be1adf0fa7d98a77c1c8695a55e223be0e1f705445be1770737d4b3b133889bf311ee1ccf1979259c95a31e22272f72ee0e50c588d67bbbdbf1d)
(k 7 10 0x3bc959367db5c7bb4c415097d8ef29c84a56f71fd66df0d37b9de42503212fb6fd1411193acc88b4dde34cfb41dae3bc544ee25aa2c9e0ebb12757a126bbedbf0d1de3bda641c938af295deb324e8892786bedbef105f9aef7698bb0bf88898c465e11af783a6e060c551a0b25147110d790a0adf25a84a8a939458294590c1df6c7))
(br 67
(br 111
(k 7 10 0xbf078a3684ab4d753bec5f94e0fba2aa4a2bbc86c9d5ee3084c7c8490956a9df6a3109515f638cd71ae84beea238c71a0e86abd3121ad7548d71465688d53c268638c8696182bec8d9454f5c686c1e4ebb)
(br 107
(k 5 8 0x7b8feb316621536d30fba18fb4260ebb1665d9cc41da65dc344c9032127daed5ac7)
(br 113
(k 6 9 0x18f3920289bdd27045abcc718ebb89ab43bda625aa5638abced5e4b55d93c4426c97a958e7797e1de93a8a9957c6c53976145929f6a9176d33bc344fb358d15dc9d5f07)
(k 7 10 0x222af223273dd0f15e939ef1b59bbc236995988da657e226a325e92acdee4350f1e31112287c6dde49d09434519094d976650689ad5e4d976f183b4c2657e4d84e52551c4c50e269b7b8bf0a8d3cbf98a6e0626c4949b89a36a3778ef088cfc88bbd47472231f1435682fcfd1f51aedf6c7))))
(br 55
(br 111
(k 6 9 0x1c6bf041d142460b5121b2771abc49d2247ce33ed4a2a5aebb0ef14a57c9cd74a8e31c4ef4cacc839de424569615dc9df6a3)
(br 131
(k 7 9 0x9b329dea313703136d71162a527236ef27645b1449d5efb51b1c1f6264d72757b8c5f91329463a448b46d461471b1326b1e256d8e7b579012c22bcd79cc845491b9c9e2a31e2992aa8987d4368a6b9c536d3)
(k 7 10 0xe31ee89b1c59976d70c77b8d331ddea30d74d9de1f6c71034db5c26deed3226ef4c881b1c698d33158ef7226ef51c9431cd75d8e335d362bcd31de6b95eb31de7b9ae9b4c8f709186bbc5db1d472f086b8d5e38d7e15ee3146fb638e37b8a326ddf1b)))
(br 151
(k 7 11 0x778776f8ef37d7e0ef939dc6fafd8ea31c649dde3bc38d4b276f84adbe71a44718ef49dbea57b8996bacc37cbb398df0df5d927719fcef3154a6ba9c49dbe315ae638315e214d8f0769abc7b8f7718f72bda65f9314245e5218e90f40e635520290a958e31dae9b)
(br 163
(k 7 12 0x34cef084bde4a83afc5db5c529aedf14e137073dd5e15f071a22ce4af75f8b33edbf1b053aedae1765994eaf166d76fc3444cb37794e3bc3160ed35789387f52acca7166af6fbc42cdbe1dedf538939be915fb8c7d9ee29caf1c6bf8d8e340cfb568bf889033ec49e22ef518bf112a529c5fa8dbec7)
(br 175
(k 7 10 0x5aa4ab30f74dbbc3dc7bbbdc6a71667b8f777abc7791b7b9273ddc6bf0f728d4a34cfb57883afd053dd362fcfb26c7dabce214e84c1cfb90b1ca1899928bb838d32be1a1ee9b29c53aed8ed71f651854aec5fa8c4f53193acd2220ebb1f6c7077938feb313b778b34c4fea7528b33ed5e2ec86acdaedf)
(k 7 11 0x2fcc729c5397e63859c9dbf091de0e393acdbe5f98e9117e2fdee3dcc741dde9b0b311a4c93678c1da61ef1b1ee733c5de3bd276f82fdde26e0ed3242fb63abc212bb4a9324d85dc1ca5b7e1a29d8ed7)))))))
(br 79
(br 157
(br 113
(k 7 11 0xdf40d0d04994b2f13958c94df7b898a42c724af737e071d1219284e546af86c7c9fa72106ef314a592868ce4bb2bf030f777b7e3b0725a484df7d841a4299abe3e31caf37d331e25d9bf2d8389bb1d0737e0711)
(br 105
(k 6 9 0x3bcfb8491d81a1a87cbc3451e86863c246bc35f611f091470d7ba072518e27a8f6b89ba2440d1ed77d92f25a93a3d0d1f6f177897a7a8f26e7db1e1f11)
(k 7 11 0x3c60e23cf107183c35debb23a929be4951d6b92115a5f92f44537312869b8f75f9ae4dd0926ef74dc948e8a9222c526e4b0763c0c4455e93a1e24e446670d6b90f15a4a96653c2545084bbe4a93a3c29622f16f92115a40d3725242df20a2bc91295470712146842c8536484a362c458efb)))
(br 151
(k 7 12 0x3dc86b7c43486c25debb0f188a1a1254da5709435ee87b4c4acbf26cf126e8f699be1ec6b14ebb0a72663a4852584892c26229b63c0c21abb849453c449c913461249d5f0d6f824e8f43612ef26286c3da6222d3096a7e99c45a68f0df4991169c35aefb0fb86a0e2224dc0e620de5f9a63dd0337cd3528f7ad9ec819036fcac3bcde69aec0f137d6dee81a6e3ae3)
(k 7 11 0x3c486b7c212789072bc9b86ccddebb084c95ee87b4c6f9ae7886ba3e7b2ec9b63c0c9390d4457621e43e1278c45a624a4961b090d112559a461b276f888a6c26e4b0924a6f94682c9d8e44488b1c8889783899a0c936fc35aefb21a4860e40d1f9889292b6fbdd1f15e7b9be5dc1c698f737d16959764dc0e3ae3)))
(br 73
(br 151
(br 107
(k 7 11 0x21af70c725e0e424df87aec4150d7b84d92995a661e1942bcbb3890b0d2228f13648696c783b4c494568e33315b095dc4c579be37cad5d8972ecdf1be69cdcca424579bf111325698a5b53194c3ce62a484aec84a22d31010e711a9c3d1e25c4291ebb152df0c25498aaf15e3d90a47b4e1afb)
(br 105
(k 7 10 0xef43c819ee46dde87a0ea50a35f88f528ef11f0711ef70853086d3bd32c74dc7426536176ef20e1313398536c723d4a41cef1defb51c247d8bf23c84bee1e1c4f11f6e31093587119d36c72128ea3e0eaf)
(k 7 12 0x29e8f29c4886b52c1c2128da4546bf29649433a65099ba1e5fa6e06c7206475ee46d035f854c4c628c58da9446d3253a6d8e264ad2367daa44de3631d1b899f7510f183a367db155ee308ea86bf2ce064750d40c98a1b1b7185555e8d15ea97db7c888bb296361eee310a31cbb4d93788c6e3a0916fc6cfb11b31d4a39936bb8491b2cc51a364db1c8d9e26387741cc74d8c746cf152aee26ef)))
(br 163
(br 107
(k 6 9 0xfb44c3dc7ba6e6589ab4818fb8698f11088aedf626684aee261631d81a3c435f648606df0df5d8bf1c5a60fe6faec38b4cca40cbb24a94b4d1e3ee1b07)
(br 111
(k 5 7 0x3bd0738c20d8e718e38ec0c71a6e15e8f5485297f1d17f09a1c6c77a12fb)
(br 119
(k 6 9 0x2567dc947dc343c657111f631c5dbee230f092ced5e26c78cada62bd1d21a47c2577070f75993308f92a225b57847a6d8e2fcfb5184dcfd0908f83abd7713)
(k 7 10 0x23d1b879294744da12bf2bc44457b4612236af26e3a8f83b4c3c63634c2a65a8d88b46d8a28b1b69abe0ee315a24b4389878a4478abc59a6e3611b4d952af2fdc64943e9370703ac95368f69bdc8d85492507d38ce58aa31134795e5fc6dc624b130e34797e11f134dc6dee21e47c445393747c6e06c7))))
(br 67
(k 6 9 0xa19a62fcdf90c0c6b8c735dee31cf777c4c6b9de7d86bbec3398e2d51ed3889bf0f1e2869c63dcfb38e521c6ef92c1c1370f69847b1dee1c683aa5be132569bebf44c9ba1a87bdddf1b)
(br 55
(k 6 9 0x35cf73bc6bc3c40d8e11f036b8d711e6bb4dee44ddf2509bb8d8e21ae32fdee44cf777c6c236af2fcd74d881b5c57b8d8a38ddf0711b9b9f63ec81b5d521766bc3ddedf)
(br 43
(k 7 11 0x12303236c70c71374cafda70f18e5fc1c43d8e50c819ca48a6d7e69bdc89887cf463c4e2214a84aee0e18f133dcbf8d8f72ec9bc6c1e4715dc1e8a2224de36af2ed2aef2062bd1a40d5226e5fc6cfb43ddedf2864a61e3ecf727f1311f039293f3ecef13747c0c5d98e9bc3e2223c94c3cbf83843ddefb12554c0dbed7)
(k 6 10 0x23dae43d1377ab463847c0dae7b9df251ee38cef132bf23d8f1b0c778a065d8c735d5231cbfa1887b5cbf628e311ebb77c1c3ed1a2bcd75485fc3ddedf))))))
(br 67
(br 157
(br 136
(k 7 10 0x2cddf1308f6b86fd552563c0c57a1e6f88f435ae25b471471f63bec35c494b54cafe0608947d1c47b5df6262bf35c63bec2fd3d4c89ea94b547cde1e4dcf11af6f12747d6c788af16c9b25a78bed1f4777b4c6f9362fc4cb1e2608f4c9f6c72366391b69bbcdf5291f1df2d1f7212826fc6c9b8d137e5aaea1a56d2f92c9d5ee3)
(br 82
(k 7 11 0x21e24636ef09b899de15b257d81865e8d8f792a6e06c7107878bb89a06d7056bed465db7c4b576314a9579058f872b1caf3de264c52d4142451e3155e1469b378ad77d04308ef48c945db7e36e30f70d7899313461e999787b9df0940c6bc4e4a43c87bbe36d3)
(k 7 12 0x911de819ef39206bb35c47dc624a7db8d8e34c44d8e81b8deea312543d8e7183be132f0ef638c77bc9626ad1760a9928a793abdc7070ad51a0624f0771b7c47dc67b91321e848ef35cf75562743568ef1ee82b8c6b8a363bec6b9de26c69a8def1392881b5c92aec57b8e0e212a340c83a06e36f84da06c712128ab12464ae317e24ae363b4c71b7e3747)))
(br 82
(k 7 11 0x37cef1af1304c94f30a6d8f032366f9aefb113ad8a70af899bcdf5d9277d859a644795a39533413ecdf14e6f9f67b262a498e36e30c7226e3ad8ef0b26b91e35d3635cd707a588496b075d84c5c6c73be36394729770728eef43c47b5df6d3)
(br 136
(k 6 10 0xaaaccdf1666bc4d032366f8bb6bbec4260e26e0621b5b1e247aee264c5130bf98ad5098d8424f177d1cbb43cd77db4c46cbb9391b2ee26e3)
(br 55
(k 7 10 0xd34d840dc66bab577131661675b698df5d90d40dc6fb0af6988f5d8ef5990951c6c26e2617727072a8da70944cd77d889d04fb37c309230924e31e2634e13478d98c38cd34d8ef1ded337e362cc26612579aed37d8d33ec57b8c89b5c71b7d7753)
(br 46
(k 6 9 0x7196669c6c1ded3212df51966fb2067d9c62bc47aa459a8da67b206718519c4c52a46b98df60b554a3da6bb0d3a5903226d338cf638c83b4d761e286aec57b8c57a0e87b4c69b5df759)
(k 7 10 0x8f2b4b31f6a315a6f90338cd321889ab4b651aec186126b8bb2b6269b069c6d461c66f8ec879a6431c638dbe5b5d8719a6639d4bb18ead35d37530df8d8c738cd74d8d734ce337d7620ed337cd70855dc346fad5f663))))))
(br 82
(k 7 11 0x84c0cfb35c819bea307dc9dbe44c8ec6ddeb320e539ae22278914b377859c6c84bbdbebb11d7b9de2ec93acdbe3dd1b26c41d013fc9cef538471bc8d96cdf63b8c448c751888bbd133ec909e24852a3c4fb074b9131aefb1e3075787787583a5c839de3aa1ec718ed74d90735c6396d1e3bc23e4af735d66d3)
(br 136
(k 6 12 0x34c69b1c2fcdf5196625da67d0971624bbbcc737d761277191b89afcdf51893bbc93b7d669110769887b4d7e24b03236239a6e363a6c21a7898f0769abc212bb899f621b133eda6d7)
(k 7 12 0xa31a65da3c69a5c51c242b58e38d7e34c973bcc737d7631cdf226bf5185f91b38dbf2759a446f9f612e488689c51f0769abc7d9098996669b5c2fc9769872a8c5f8ef5984cacda63bd7673848c710763893a27074bb4c638ad779bebb0e36f8e36391b44d7ea34887bb8cbf20e3bcf72070748b4d3637cfb1277d8f131e0ed3578b344c44d3283b4dae6f))))))))
(br 130
(br 117
(br 85
(br 111
(k 7 11 0x38c6b8a735e872311d2ec8553841c8daf3f10d719ae0c6d743521a18e381845d0cbf286b3286d78d91b2524a4e3432a492a37357dd1c1f72546d234882354f238e88d12144bed236bcdc4187da0cb335cca29c29d82fb27ed744886d1c4ceaa9124b1d35d7f27)
(k 7 10 0xa196618b41495460b3a3c6c84a6653c8dd229c2154f1113e48c964ebf1f60869b9291626d4e49449e8f415f822d7e44d5e7b13f3f49e2251d3f14e84c8c1867e4fd0a57c6dd2d70bf928629ae59afe363ec8dacd82f7))
(br 79
(br 113
(k 7 10 0x24b111a633a64256a1a6495a86a788838d44978d34d68e51ca7a1c464b0f0fb246999787117e59a44a392bdc4465e5063a92849a5ea3aa47dd0e430714e51ca382a4ef5590cbdf61673d0a992d1c0e325a88a70c74790d0e1e19cab91c26b0dab9dc88a9e4647525286a3c860edf)
(k 7 11 0x182f7060c9df6df1113064e3de667d860c3c5fa8ef712748b5c7b93f3dcc19393b48da68592890beca9c949c947908bb88cce0e3ecd70d72b6b393a4677266287214968f076fc344bd7e48c95c0d2f49dae07b9c64abf518496230f35c3c9cb277494149497a6692a4f110fa3c95251c842fe66929c60eb9))
(br 73
(br 151
(k 7 10 0xb30b969c1c7d8c126566f7256898e57d8679b8fb34ca0b160e2ccf70ce7287148c1d721f6a31f659a65c6af0ca3b8bb7d832cdc971dd660ceaf0eeb371b7c2c576184b1264715784c9beaf9b887cace637c25d326facd0220e74abd72d7)
(br 163
(k 7 11 0x2269babc59a9c8da4a4452553b8c549761d2b938c99c34a08e2485415c9c6c5578495c6af69c1c7d9c641ce35792510b1b59bdc0fe57c36221fcaf748af839071fd021ece941d72d70c57d912106a93160e10f40e6ea70b19baccd7236fb14e20d524858b073284752162c1caf18ab322254a9dc6df)
(k 6 8 0x538e3579aef70d79f848a0238e82c557c1c598b35391114ee96b8a783c3c6b8d79b8d77d937718a90dec514e5491d62cfe0edf)))
(br 67
(br 151
(k 7 10 0x2060ed303bbedbe83aec1caf72edf683abc89a0e18aa55d81848142a9494aed36d713d848bb57852c94205370911369936996b843e6e9942480bec609ae48c95eeb31a6265662bc4450a35d32b3328992026ba6c92a1225dd224532b3408a939afc21499598a311559a655e20222ab340d22995f8912bca30ee44cfbb3aedbee3)
(br 145
(k 7 11 0x10a4cb8c29dc6f721a538fb7b8e54050f71abc5d894a1a216370f036a6d8226c8d42cfd4ed70428f6a72c62243d097485494f0f35e4abf08914658994549dd760a532840cfcee58aedf66b822cfe41922a92c57e046cfd3586a7ad728e54d766bbec40963435392128f512c452962bb2724368eaf1215491a58a9dc6df)
(k 6 11 0x10711b9fb5c598e946d0753c3c46d378787dca462c960eaf10f14f278890f49dd228e8b1ccd312a4cacc214e6a738e362c43190d41aa4a783afc2530f5f90346dae7d853d4e0e41dc6df)))
(br 61
(br 151
(k 6 9 0x20e69a5c71b7c41da65c8a54db5c37d625c8a912b33ae53612f531dd46bf07741c4693252b5ea612f1129656256772724e4926fb5e3626c973949135d72af)
(k 7 9 0x264fb23660a9c434ee4244d953255f90d1774311190afc88b8d4f0f14e4ac8dbed5e123255fbdc5f8849fcbf43d361fd212a643521afc3d4e25638a6492c351b2e55ed70af3b9f6718671454d6ae775f8af6b92521a9eb5cfb27a7d94786b8d4edf))
(k 7 11 0x9971a9c29dc66092b146fb25ee37babc9ba12264a397828e3b511ee9ba464a125425473774afc5d8995784bea284a4ac10a9c9672979514968e46d3949497d466e994d826f574db04e92a71b53b5c54871a957644cfb4dcd726ee3579133ec48cdd46df))))))
(br 123
(br 85
(k 7 10 0x2be66e31ae71837a45a638cfba389f17e295c71d08f718a91c57e9151c948f95e122af23e3951eb92464968e434df1d5f8506a63391f23e02247255057e856bc6c15efb4d88f2cca7a6c59a3f0969b041667dc253e48c7da3f3b1038cc24478897d9665fc9d2223c52a9c5792324b0348afc918a8c8d2252acc16471489472be32e38e85fd4c8da4efb12238951448913388d2457e8cc8daedf)
(br 79
(br 113
(k 6 9 0x12f2730737c24ca597a0e4e5216f9414845194a5cce64b3b01bea280a665e1369dd0485839472933b2c54112f48d36add464a18b2309162cedbf1d)
(k 7 12 0xd71ccb90c16b9456f973232764ac6093711ebf92a6d8e31c8f12b4988f50c1bd2242c9536c16b88ca3cb31194791986b5dbf030529443e923094da0e12149cbc3898a10b2343491b1c81a868f4dc94938c790c1dae35c92c252151492a3c6bc35befb0b347cfb6087d9366bb061a2fc60a6c38a5e24697a6d82d76391f4e447468c251f21252a8efb35e77250a58f9ae7dcbd1ed3))
(br 73
(br 151
(k 6 9 0x2570323a599f6df23619d1b122afa2872a9cc7122af9d857967510919ca069b0b3a8b7e3ae320e71a567db4c4d90260925137217d84ad8e90a944dac5a6d7)
(k 7 10 0xe314617e85a0871c6d1a38c51b4d62b924b0917e8191b37d6623da61371b23739494df71c7492883cada6495f626edf81b5c8388d5f88ea3cdf25672a3abf23a37e4211e9b92b5e0615f251aedf7d92510343522809cb1b20e41d034d9bf1d7185f91d4788f6bc95a73b))
(br 67
(k 7 9 0x4d532b340cfb166839f61f4fb6bb4c7d936244e5a2b8c35df611b4db5e0629c489cac71ca80abdc61f66bcbc23d226bc95a73b1f6132af15f3b7192538d07699be20646d0a6098e9b1a629ca1c25828dacdaf23)
(br 61
(k 7 11 0x53b8c518a553892a0f0f4db1c599a28491b4dafc598729224dbed8eaf07db0483a4ac746d36424a7133252eea3c6d66d70b338e3a28c54ce6b338d224653d6bb7c7d91d1195850286a45662069b6387da5c8f20641d8e9b081a451eb3698a321a90a069b12b808df31ca79da95c648c4db4c264df29d0f8da4669acdaf2f)
(k 6 9 0x734c9beaf34c38cdf57a2c25e83b4c4bd5ee32528db5d322528db5d829b20e2371d5fa3e37df6a3))))))
(br 125
(br 107
(br 73
(k 6 10 0x121047a7e064a5219fc4484a062c49f9fc948aa43070bb182d390892a7eaf2ec2e64ad384cbc9d827f113051b29496128a84f956710819d8af97b1642df)
(k 7 11 0x29d826faec819518da6c5791b0714855ed3979ec6392f51d3614adf11b52cbd764bc45cfc91a5edf53a1c6390631da650c81d1c63a6c47a224450d97b4c5e49c60c0cc7112df53847cfc9fc0d2727f1118f074bcdf35a7c15f1528f0913e47cfe220de8523e3615f1b2468dcd40a6398c7538da434310620c825052144c9dbeab))
(br 111
(br 79
(k 6 11 0x18b114841ad56455217189ba0e5492641d762a49f9c5c721a2abc2c292c36a22ec48cd65dc3468912ab5792152c9c1ccc790834686ab31e4631d8a2c268a3c449a2ab31e4f09)
(k 7 10 0x31ca50f671abc93aac49e134712f2c5462ccaf146c71271c74759cbcf61c6af0c78f9c6a34385790d89cbd474993b424449a234489a3c9d569125e7491a898c729c21e3eab25eaf14310f3f91a5ec5848a318c48551978a528ec20be24d84b11635143c8c4696224a83a3aae4ebb))
(br 99
(k 7 11 0x244e923ea3c4451a3628c5194e5dc6c54a4f0737826cc34f20eaf11157c7c57a3ea73dc8c8d84db04e928e7e46c46c244aa44316228da963e254911d2186228d2a44dcdd271229fa4e6b12280c7d5eab10991a4e40d211226989ba8e914dc2527929350e2c511595921455037187b19d373b29e0e63db14d3958911226d4dc26222434548c4462b3b28291c9e0e9f)
(k 6 8 0x1270bb93cbc10e4855f451ca5dc9e5f07156495114f88ac451b4384fae44551b438e5499154fabe0ee3))))
(br 113
(k 6 10 0x29c8da22bf0a39784ca672f63843c4c9b95e53c7497899136858eb1e362bd1b878bb11948e728d8871bc9f8aabc639234bd5f130579a6930719fa7e2a27caf90c760f01)
(br 116
(br 111
(k 7 11 0x1071ae869274250d41c4a94ad75d9572323e8384264687538a714391a95ae2bc3d926a51353db5d662bd090a7a1c7451d5e8c88d2be6a4d438d4e86d755c6c8e83ba949306b1fcf646526d7598a5077a9a5e7b1235894a518812c552870a9638c797a4d771314e89892a329f8484ee329327a9193b8ca7daf03)
(br 107
(k 7 10 0x21c9348c4bd264be3612a4d9fe4626d3b08953860c94a8c2537235dc3c24d622054a4248b15e9921287a4d661171b425571311e53cde5f89b928a511ea78c90f137250de5f8a529d1f190639bc8f8cd1d26132b30875d83fd3cf6a718e339092fd4f8d91b378296a34f43cf69b91893a3e919cc3f8f245ae4958c142536c709b928429173b8ca3d3f03)
(k 5 8 0x51a1cab043c7d2b5d835cdd1f4ad3f090bf4ad26b921289a1e9b)))
(k 5 9 0x43a22bf81a0ed320e8987b13f3723c2cca727e6e2329f47b042cc9ba797e91c6e06d7))))))
(br 79
(br 125
(br 107
(br 151
(k 5 7 0x25d332129692d4fd3386b7c928df9abac9096f968aec25334796f4ce1ad3)
(br 144
(k 6 11 0x26e1c69f330b9368e63c89fb14c71e50a608ad1d657aacb9266c738d0c7b07331c63a24b962b7c5c84dccd8f07)
(k 7 11 0x31ceb37d070eb37ea28acac75c8c0ef356fccc31d0d819031be6b918df23e6624638b1e2a1ccdf0e26fb144ddbeef96881c952d18e6fc8d0f590b98a8979f89799839c8d2b1df1541dd61cc930ef333bdbe3bc16d1e39a6e0669ac4255be24b0311a77b7c4fd374ccf2d3478eb4cc4692d77b7d573d)))
(br 117
(k 7 12 0x3c4e312b1dde271cd4d312b4d52f7894325b4713db38ee10ad3a3cbdc70f21a9e93d4a82e4e3a3c8c71cad2faaa2a1e271c3c14a7771cbc3c52a17279598b94194e22c528a72a9e5c7479ab7c47d0e4ed2f4b8918f195b7d4e37c51ae50d095b7cf243caec0d63339a637c6796bc68eef136a18bb26de237d7225e9b24296d0dc707)
(br 132
(k 7 10 0x8fd2c19e8f03073479730f156bb22a1cd2f26e2e54b2d13d95c5455a6e2ae8f257792b4f4770890fb619288996ae58adf09387a3e2b49b9791f4bc9694792a2b3725e51cbb43c3d1ed31074aebea1a2a25436883c0ceb25455361474747da62544895944c9428e665d88326c89a3cb58ac7)
(br 152
(k 6 8 0x97c3c9790328f2f71b4c51e068790f5d887a3d0d69bbc719720f32d22a96ae5dedf1a622b434d5722064fe2a51e96710ea2ece29514787ba536c7)
(br 157
(k 7 13 0x43c568ce3d94697a1a15b1f78b4c49a664cc895596713d49cdd0778b7c69a2a998468671cd8b376f93383b8c698e928cab628719c52a10e71234790f2952a8a31469548b1c87a063c4c525a24de2ef6f8df71844b149b63839a061e5e2ef43c2150344b1da6a521e96883abdc614a4852d628e99adc43a521339353cc0d8e243153bc29a065989fa44839f54618f2128dc6c514729a564cda271cd5beb9)
(k 6 8 0x12d1471508aabe1ee31c68a871a8e719a90343d151132d779331474724297b8d8adf0a38a8e351e6a40d1a3a536067448e3213a448a8d8ac7))))))
(br 117
(br 120
(k 7 10 0x671ed4e1c56a26ae3246ef6fc3c1d347778e922ca713d748e2b5878398f291a9c3f9353ca76b36fcac5396a25a69c9d237795b48ce32472b6fc3438cbf4c83b97e715a8b348d4f1f1be5062a4bd3637c5aa7a8acbc4edbf2d779554b451b7e4f07)
(br 113
(k 7 10 0xa1c8c95132bf26a2ec8568cbe1f0107121d3251c97a8e99276a3a9dde1332f51c368f248531a3a9e1e55ca726a1e5df476fc0c4ed0606fcb52577d1d2f14e68921a9a5f438786fced1f4bc6fcb6bf07)
(br 134
(k 7 10 0x132538699c56a688a7344b55fc9c2153221455538715a8bf1a75968c7c4c9466f83597239d5c959ec51e56df6bc0c918898f8c1182a718269a5b2517eb537e4eef1be5d5332429ca663b25650e428fa6657429330efa3b7d2a25aef14351857419c56a25b3b3be4b07)
(k 7 11 0x12714e2249568c7c1124ab463f0914749ddf0314387a568f91f7790f35cdf1af4326e4a47c95bbe2a3bc999334ba4e53afc12335cf52b77b7c45935495d24853110977cf52b494f611a77cf52b6fb5e061dedf0fa459a277845d4c3ed857e6f8df6bc5451c960eb9))))
(br 119
(br 129
(k 7 12 0x1772713629d57230ce6b88c9adbe20c9b699275dcec988f18e83cb7d7220e8eced2b1765ccbc35a57378493b6bcf4699be6b94b8489b23a2ee132f4789bc255629c95b7c97c2573150b634cf65d8e92c53626cd78683e9e4bb34de2212b313b3c946df5c89b2e4b50eb090755c90edf55d1c6f895a76df5c89bcec9bcbc539326fd1e6241c3ca9e3ae3)
(k 6 9 0x488e6ab2e4f112d119adc9e1a49cdf55c8c05d9e47d93ad61a0a73b4bc51cbb9389e9e4879da3cab84b4c22aaf2ec1772d9db7e0e0e6988bf8e9ec9b2ee1ee3))
(k 7 12 0x2561732b59bc44798ed321a78c1c0f753485350f691a5f2b1368ca4237c9ecce6b1d879154b50d4842655e6fcee0e4e5152ec34c8b2ed0e5fc3e02e30795c84da572584859a0f3b2564698b0929e20e5683ae5be093a3cac5a90a31c6fa4cf33b18e23e7e84a6c2df259fa6e958b79248f0e2b99da2dae23cbf05fa6c8b51d1ed7728d3788df12f879bf3110745ae443c5d9372f5392f37d8e83c75c703))))
(br 85
(br 119
(br 132
(br 142
(k 5 7 0x4dc81d7c27b3b8d88581afc47d37af903a3a8c37e564f636e9)
(br 169
(k 7 11 0x2ecd73952b4ec751be35d37256df3ad7c72a1c51cd79ea5635d8a49d2b1d34d728a3296aca1c8fa569b90f3d8aa34639ae938e512ad7248e54acd7928a735c95b7ebe22a969d42ce2725a3844e4ee522629b1b8fb5c4b4ea44cfb92d1d0e7b103a3893a3e8924a91ac89123e95d2d2a51c1cdbf2b2568db5e7a47c9ecad2d12b44c95d24f45bceb2d14a4292244c962657)
(k 6 8 0x1254f52d0dfab93da795c8727a968a526c812bab0a464b4729a9e915534ea4aca69d68e4c54d23e958bb62cf6768d11f4dd2b1278a92b96d1cea49d2d2575b47c9bcf67741)))
(br 125
(k 7 12 0x48d2b51c5390e162df6b9824ac91bac95a46d757c546f903438d79e8eb7485323e263ac5d9d6532268f10e2bdd2df28e822bc89aec7492a43bac565ae48972df1d6a3468b914649976af1be91b5c538af43bad633f0eba18bb479bea08eb3dcb45d8923a8918e649246b144daf1b)
(br 129
(k 7 11 0xbf31caa9ca871d621c529d657a096228c4da3e3ab50aea397e4dd274792e154c134d0ed11ca2fc7b2b63a154731ca7b758e952895a14ad5c8ad276e5439313a4a52e4418fe3dbac3ad8272a1e8ea72369585720e6224448cfd1b5c853c8dd614e4f52f3f46e3adf)
(k 6 10 0x11323b2746c4b62691a365302a9728ea14c193a36a70d7589131d6a38ead40cc75496a6475538f821caf246a727718758d8d72aa8d1599fc7646df))))
(br 125
(br 111
(k 7 9 0x759ae951c4399d6255af4127675a9e6b8759c68e7b0439d4915c9d612e4898c730e2936bac46ba8e1ae554252a28e9dae4d73aeaa4f52b0d72aa1295237552567592b8492b5c858cadaf15af8a3bac4a962d71d6912763a69e2c4e975ae66a8d)
(k 7 10 0x4b91a71abc2367e44c8487b52b1448a128d8f8449374118a7b2662463e8d57b1c09746aa625d633346d1e48446d1e38ac5375788f18a852424853662d0423d7648c8f1c52a48d0e2148f89a344b838abc9747ac67ed7))
(k 7 11 0x5fd4d4125a8d91d99ba493b8c17e71c9c2fe371d6fbc429cb53460216a255a3010ef090c26888d84afc474b12ccfe2ed1aa78f842ba446dd2af10a45afc5a94f1f08d5f874a268d9fa3f096b893afc93b8c8fc25beeb087938a714ee5758e963825c8d95ae495c244fd1d5f886a634771badbf03)))
(br 73
(br 151
(br 125
(k 7 11 0x234c52cc3ada70721ea720e7185c9e24ae130769abc7584f19e064b81d68e8715a9769884a6c9f9dc4fcbe975dbbc5796624b090ef59bae8e1c6eb314a7879475db7c428852d8a7399d610e85698aeca50d25643d3318b09a99cd5e0af9aa34ef26657b142b4ea2fb4d2e1022b4e7291de9f8791547315c53a9a3c57c35762c49ea1a314ef39912a713f4693f62abdbed7)
(br 117
(k 6 8 0x2525cacc2565f69c1c2e5667185c95371b4e0eaf10371b7c5d9661e2bb2cd2e0fe4e52f0769bbc4950994857c2572d7)
(k 7 12 0x256bb22621b1b14f0f71c0444dbe41c539bf1d44dc6f117e29c5cba58e6f887a9cdf14ec711b89972bf71c0c8a9634de1231c28e72849aedf0f19f83ea5e5a4fd5d84aee26719071ae31e7709698912ecdf02cec2758a86f9773b9ec26360732e57e2958f2b0aaa1cea2e4b1aaf3d71c6c698a710a34d4a9719c538a54bab457566919ecec3e94a25cbebb26e21463a457e2130719c52b1c8769a6e06ef)))
(br 163
(br 119
(k 7 14 0x96abca334c3c496a4b0d38d0669bac699d617ed32ee132b0df34e2a34cdf96a7efb129ae95d928e59c84796c59bac41ce21c51ebb1f6a39fc4c71853b7c84aecd37d9250e2408fb2ce7a749632914eb90a71bf1d9ebc44f531539be92b8dd70f0b59a837cb58c9a22c5368f18ab94348c9094db1c4d9d6e3988d335c71a9c53b1e561d6a735c6b98f1310f8a9ca23d6ab128e3b03)
(k 7 10 0x2ecdf20e6b90f71c0443dc66fbc414f0f7184dba4e363831cbb478afa6f2b3fba5ae35dbf0308325d5e17271abda60ff0307faf8af69c1dae2cc53b8c579a7078783c61e81acc86b5c8690d4c606e314f076fbac69853b8cbb34e1e1a65da3dae3ac58b5c29dd66ba34196126bb15befb))
(br 67
(k 7 10 0x35cdf0df819d635df70f17e6fc1c818a643d03479be3ae0e8dbbc5f9ae2bcbf838d734ceb3ee1e2ecd76f90343c5312557c1c6bb7d1b779148198e11f0327efb6b9be4660e1c675c1c92c0d1b77d0411ed737e061a6d77d85da6c71c660e4e4929cb030d394c3c9bc6ddeb1)
(br 175
(br 119
(k 7 12 0xfb37c5d97e6bab4849f66fabc8da9c40d7e13cdf2ecc721e8dabdd21be971bed78986fa5c87a9cd79ed4c206e9b7ab635c5dc24959af039ed048da0635e261aebb1775b7497916a6f9e30f4267b1d1079f907878b58c8bb23633abd2a19c978190f08f9ec0daeb1)
(k 6 9 0x1c70331c4b94e6998f0f17e63c1c1770708b5f91f03749077590f1a68f08f2e62aaf7db5c18ed781894c1dd67890f14f22499a426557b5df6df))
(br 119
(k 7 11 0x206bf3a4819aeb10a78d9f61aebb898d731c729aea781dbc1bf2d4251ba7913ab87d9bf352375546863c4c96ba492c646390f3ed5e951a65d9bed7a99253949521ed758ca45397e5d86735eba55da61f6af34e1e21f571294de1e95848974dd0735e5a21f570b35292257cde373d)
(k 6 9 0x40cc709ba3cbf8188f27e26b4f8aabdf6d709bb5e06112a7b5df6df074b1c465d2d7819d637cd312a90aa62bcd337d62d77dc3c638a9c3dae5f8fb4fd03465bf07))))))
(br 67
(br 151
(br 117
(k 7 11 0xd71be4c96abf147779ae12f471fe1eb309b6baec5da1e728992d5ae1a70f136bb0b54db5df62d4bf2bcbb28caa89fa6daed383ca46b84cad57e21f3d848df7dc6c41d5e136fb16b075d90f244ad21eb55fbc4294a36f869c1c69a6afb5782b49181a657ee3)
(br 125
(k 6 10 0x425473f04f19e8f0346c8795ee3096ae43ac2546df27a839034fc424eaefa3a1ed31be34e1e37e2634e12bb12e13c8525da646c8dc342b4c73f0ad0ee44b7cc62b4e669d4d76d7)
(k 7 12 0x1075d9bee909969bc45f8bf72842536e9639bf0317e44c9b2071b0ad17e914c9bf3b0df89aede22bc2629b6397e4d55e991358795e2a686a6abb93a9c49cbb57b4602e30c73da3649d0910d3dc0c6ba062fd3d84c6d66277270bf9dc0c86c6dc628c073849c6b34c90951852e1281d1c3eb94d7529ec849a2394d74c8e535d4a6b69898b4c698c740cd3a39d4ad35d36ef)))
(br 145
(br 88
(k 6 10 0x494b511b4db95ae6f9d7031a62edbef11ae2ecd76fbec7584cb4c48bac75a36e3578454f6eb38d4e34c7f1327da456619c435a64c636b513278a0e7f4d89c9cb130cb312e48aaaa72bad46ef)
(br 160
(k 7 11 0xf11a671c1c6389b0bb26e7ee96b8d73957e6fc0c405035f91b6b9beeb13f639ae31cd737caf4689fb1cd714e90a7edf62bec2626ba6cb329e366f898a6ceb518a338cd3838a72cc8d9bea310351a3ec711baa8a7b1abdf6ef)
(br 169
(br 70
(k 6 8 0x6baec45afc639ae5f9769b1de212836fa8c6f8fb2edae434f17589ea62eb71a9c2edc638dde425d63ace32edf6af)
(br 61
(k 6 10 0x2edae6fba42edbef11be43e02e303c686a7879275f9ae6fbac6fbec6991b598491be754954635d314d86ba6ca32bc4f5312aa9dd640d2d46c75abdf6ef)
(k 7 12 0x2ec7d8ef75abc7d8fb77acc719723edae50cdf1c66fc9c39bbdd6a71d63ed8e40ceb5f90316a92a12eb3edae34e0e1f71b41dde9b0f16f9d60fa9b3addea309b37ce33ee262bcbf37dd626ceb3edae1c66fc4c72bac59b5cfa3ec4b51b6bbbe623ec6bbae129924e758eb578e33ed8e1a6eb3edae1d74341d1b28dde1f68335c7daedbea5)))
(k 7 12 0x40dae6fba46fbc4868bf80b8c6b9befb09b49cd3a391f9ca7a35e86eb25a3eeba29d31a588ad6555575311e228d726390d2e4c74dcb68e4b496a3755a18f138d1b9e8d137ca79cbbc3ad7e5d86397eb94d8e33ec3c63e779f637d434f5c6eb578eb3bc779152edf6c70c741b7d4637cef1aefb2368691578bac8d9be5d93d75b8d4e8d))))
(br 88
(k 7 11 0x252869c654d0da1929434e393bac8fa0e23e955f907719a617eeb44ce36fbc421a8311b86acdd615f2746dc6435a6ef11926e5cc3c8f6b8eb35c8d9c6e55f823d1b4db5c72afc9aa4a72acc3389b3db4dde3ace36fc0c47d0f579c67790f6984aa45be12e9b34daefb)
(br 160
(k 7 10 0xe324eeb1be75857d4dc70708f7188f6388dcfc8f6b9011d6d715ae529ce35f9bf031034fc62c7d8e6f89b29daefb0d7819f62b4af29dd626f0346d5b47d66236d75bd5b69841abc2b5822cd2272c0dc6ef)
(br 169
(k 7 12 0x1766fba4f108f09b90c3ce56b89b1aca75f8a76fc0c839be808df81b8c819be202bf93880a9c80b5e1e1ae8d4945fc9e0eeb1ae63884c6d662bc43ce6a724e8dacdd611e8da6c49cf75b698494dfacc9c6397e53c0dc6ef10f1d6ef598a5ac6879d6ef38d5e6991f38d8e2bca76f86fa9daefb)
(k 7 10 0x71c046fbc45f90f9a8a72fe4e35da6eb11e3c61e6fc0c2be0e315be35cd31a6a3b1e1e146df38cb318ac78fbec5f884a55661a67da455e40c42b4cc725d360ce39acc759f6af31c4964e424fba3b4d4a4246bc6c81b04af53bbc638d14244d58efb56884906eb34ce323e71bed5e107758fb71abc4fd1f7db1c819f6df5188d88386bac6fbec6b8e58488b5cc0c7d9de564b981b8d4e8d))))))
(br 151
(br 117
(k 7 10 0x294df35c3b8849f71b16b296ba6c93a0e3b9bea31f6475de0fa78c1c78bbd762e5ae3ec22bbc4d8fa5cc1da697090c1d625a8f11a224612b923678ad53651c4bb944c9a3012a650e425ac1d46bf0ee6ba027da0e25c9b1aefb2b8bf1dc4da6a69b5e3637d153ec8ac1d7250cfb15369c1de2af)
(br 125
(k 6 8 0x10f53b8c5794715539ab52ed328e2125cd1d664ad5e4ed091650f53b7c39a366f8b793c10927dbea6af25da6d7)
(br 119
(k 7 11 0x109228e303212a5a4e394758d89b46d8e4248ea73136fa8c37d460b70314b270ce52b7d4e28d7ee31324ed0d14b0fb3b529152e2732712f1351868c750935c3a95a6b9148398e6b9c536d314e05b3b92ea31538aa4aaea9cfa34c5b1464b9f50937d226b8d338c698c73c52e4537d4abb09117e999394e6b87d1fcdf11f2719c52a9e0634c5691e2457f271578d99c4741e6c2e539a9c69b5e12b3)
(k 6 8 0x2cc53c0c43d6643c4bc1d766f8a725c2e5094db1e06e914e475366f886aaa89c1da6f10bf0a54cb1cdf08d26d72a778852a9c16d4a4db1c49d3253afe02e3))))
(br 119
(k 7 11 0x4960e3b9075f8a3bacd346dae25a8dba58e9b147133273b92741d7e41c776f88ec7c435364c5f74763a8c6f8294913f8cedf9386712a4d9fdaeb30aac9c31d226bcb61a37c3467293b4e0e35df6af1be87a4e26cd7818a31be71a15d62151520693a9481b5c93841b7e96eb3c854e06d7071d54aaeb6084c63a9cd7e362cc78bad5ea7)
(br 111
(k 6 8 0x18ebb166539af0314e4944ad4f03a8a4eeb17618b0757907519275992b21b2721a95a331d23e1fe56eb53bc4578aad1d4e2bca7af8a32bc6ba9d8afb)
(k 7 12 0x464c51e351229671f28e54ebe59c3c23a93bc44f5e2eb87b8c0f1a1a9c8697278c7dd6af1c629c5768e3b94f0f49c2d4d129e1e93c05d6bf20e29c4dba6067185798b1f7db1c818b31074aaec4a87f5995143d4e1fd3703748a52fc5fa1e9b21a2e612af10fa995184a06a7759f6d7)))))))))))))
(br 124
(br 85
(br 111
(br 102
(br 133
(br 95
(k 6 12 0x4d449dfb23554ea9113248ab44b527b29279aaaad712212287aa9232a6836bc7c1faaacd5221223d933356bc3424d119893f96888a0e4f011ae53cd72ba2f2b)
(k 7 12 0xfd257553443ee0219e569509fa79a21fe6727e5683256439216b88325c243438093ec79f8d74344fcadee9b2a63dd17659230711ccae37d4d276b8cb8092d4d48b92e6bd4d27958cb2d44c529aaa5b230da1b50e48907351a22449963a963e31c50647090c721e3f2d14faa94a31e7f210338fed1a6c9df6ad))
(br 125
(br 147
(k 5 7 0x1a30d1470920a84cec14f616ba7256c8c8492b3461aff)
(br 143
(k 5 7 0x849cc8720a266ab231028893991a34aaa0a4ee02a914d46eaa4ae22123634ac33ab60735)
(k 7 12 0x267353fc4cdfe3fe6e13659cdcd72be216a29aa9e571126615c404ad398ad4e4de2bd4c4d622296135f9b856a4d2b1ae82cce7f2104e4913facc3fab66e2cc6884c91b55a7a0c0e35584ab58e4fc7f9fc9fa354e2867120a84a3499aa5af230939f8630854dcfd4e26d4f1355694eff63831cb54d9acb30ce3794e7311a1c52256c8e6f1b)))
(br 129
(br 143
(k 6 10 0x569355f91e1bd3541bdc41b1c4d4e6a7083aa93556a028723a4051da19fb1727aaa898dd66a5542648d8ea5775a8833cc5fb23)
(k 7 14 0x27aaac8c50d5a2b6ab210a70a9a6d2688d3cf78d89aa9cf714ea1cee3a2fcf70cb29e6b4f919438bcc415fa7bde3a296422fccb0fe47997438bc044f95a50e021bd170ad9a90188d7e364d4fd17e0fead65d54b3918a726c52c04aa94a9aab64337059111af97e6b09a99c7faf87f2bace6e26f1108da89fb232aa47686ff5382a567233fdef2b))
(br 141
(k 7 12 0x9b92716b17a1a3c24c8f18e911174389163d0ce223d522bc8731c8f46b2c93a8650d1d1a2914ad0146a9c257352be43a2f43389235491d22f2b1270146afc53d8e9b853cac7b94e4358f3314e63d0ebe434988992461aa707b21e62c7a9a6c489ee204931119b9ef3538861277010e29154833a4c184144cf11afcdcf74d8404f6951528f23a852ca3dca7af9454e4a1a57518ea464eb3)
(k 7 10 0x719a9030d14b090e2428fd889414b54528b2910b1d4087f52c5c13e3a3f41cea631cee3e14b090991c66b0d9591d4ec869ae41a872b7f93312b40899a3ce2a927235e6627299a8a7395bf49c8812629e9c613438bb2c9b8fd9885457f1f829090c7659ae3454f0d7f8ad0ad7eb2ca28fd4893d3d55abf10a4acfe1cd2a1fd3e14595bf5162873949ca2a7afd48acc3d5524c53d9391fa1b5e2f23)))))
(br 95
(br 86
(k 7 10 0x4f4de2b31742e4a1070b9a89a99454606558ea441cc9190e7129a914a8439c49192c2491892c8e2e48c3dea692a4e16d723e918aac8d018d849c6c98a4296a4ee323e98a86489093bd27a0c8e2e24d2323e90cd606f5)
(br 78
(k 7 12 0x4349dc7c92a631722e8fc0c15336c95179884cc349acc441c964f0b28a8691f264719a981282d19289322e4b0a75326b2798c6c9891f435314c90b92927425317ec8c21735b1885bdd3613345494689024584891a229ac7d5f2b2168d8994464e1271b5784c6071746deb010969c5273de46107270719aa4a4d0e249e62496132907123e93a466a49bf616d7)
(br 84
(k 7 14 0x23624af78191a48cb331d1711f4ca4b031312569da47514c93192bdcca45c8bb8c828a39a87b9b64b0b46c415327ec8e4e912362447ba0e1640c81bde3a9b11795a3647dc65551f15148c3646af23e918b348d018d8b312d40b8ccb08fa86715dc8e2e11f9aa6292a442458e8bc749ba3e8bc0606f522e12d7aa4b179184091f9aa0c93c8e16d7)
(br 88
(k 7 11 0x45d1aaf236819164d87522e8d57c742568d23e9557891c5deabb04cc6d0b9a94345d0b56432de64a25692c9e22151a1a7e939042063999622598e87eacc45d115999440d0b92893c2dfa6d206859fa88a566291046c8e2e1266d24616d7)
(k 6 11 0x8e9b40651d6a30308d9ba2f1b8e91b48e4e9124648ceaaf12381901262918dbd4918f525691c268646c5dc9d1e1fa9123685a2ebb9887a90ebb212389fa912be3e95)))))
(br 99
(br 130
(k 7 10 0x35c42daea114e3ed42a514e8ea1248dae3ed1f26e8facd4a65054a95664951f8190935c50a95f74f08d21e1224a4cc9d2229c93acd4ad11338fa4e4951d47e060a9a7a4eb324ea18d9278bbd44de0653d378da169b)
(br 81
(k 6 10 0x109489ea5290f1f056c2616ef26e8fa12262ad043ab63f09859237fb2c4961614273244ad8486522485ab5fe47d097a93910ebb4043290b2c87344ab54afb0ff9189fc8c0e3554964709445f6d7)
(br 144
(k 7 9 0xce26cf5389d46b9ea8508e99536216856b86b98cbb23685235eaa903493b38c25f621c85b5c77a4ef537847d0f0342e6a35c8791ab4538855088d5683fc6ccb216ef35d1240d0b4d8f514c659ae892063bcb21cd12ad21681a6d0ea5)
(k 6 10 0x45c35d270b1fe49c6c658837790b6bc8c46d968fc0ca18426a71f7d8a545c4da122b5af25052c24e71f49e162127ac7e061424195afb10656bbc29612cb0e2425422951242d0956b5e4759))))
(br 93
(br 107
(k 7 10 0x58d4d09222446569389520c84c9c485054f50617d473f91bec54a425883d53da099c9eabd2a21a9ec9c86a4a20e7a494359073d7aaa433d0e462c45054d4f4e69595c5c212755088952844a947da863ecdaad4388b2243686d939214594384a860a29a67126529944852d43a242053539cac9a91749e62535552aa9a9c642ad4a9272565d5512accc4acb5630b)
(br 139
(k 6 9 0x212fd0ce4250f4315e24ea50ceaf4a9092bc7aa1e3e830f51faaf9989112687a1a3c296423d4a52bd2a2b4af58bbc5495a4a88b4fc4a9632712a82c25225282a65af515b091124190a56a950ee3)
(k 7 11 0x1c648c98a133f7d8f54253b2130b0af3f52d425c642507538fa1c7a888a551b2a71f1215692b23848fb13f82c6c4451f46d2aef52a9c589438282d4a52b50e834ae1621c4250d43d4dc60a59ec244952252c2c2cb430a343d8442cf67e12a4729d3f237d943212e3091378af15d2a58d4ddf27)))
(br 101
(br 123
(k 7 14 0x95c2c46859ab66a19485549371d07ea552556c2454895bf4449064aaa4de46c8fce5014742861b2b9aabc99a5654d0d494408df2b85b5c23f019a91f46c9591e329131d35d527e898c6ebe2a45493c71cac8da3e639d84067a98a76a92764ee56fd8b856cc52b85a948e853e07318d8819c6a93f62e42c4c92a56cc48ba84d711a5ac3656ff)
(br 139
(k 6 11 0x429221eb2146d0d0b13b7a94a7f939485aea91aefd0d754cb446a162022c522f5294ff54c6c4f55a858d70a59eab5fb0913d4ad2a14a91a245146bbd6668354891a673935c99a7a58cadfaaf)
(br 127
(k 6 8 0x475232524f50391a36870a79593d91a36951aea30d798a524ae5a35c38d3f370ce539af2b888d715e38e5b3715153cae3a29e36b1)
(k 7 12 0x43a0a8eabca1843ab5fb090d7888f535caf4344855e6bc466e2a52d2be3e50e12fb0a721e464dc6748dea19e3a50c9b84c0c20b1fa991f818546464685892b314dd3d5f53857d2257ac49d888a6caf10aa5afc842ce3b059bc6c46d0e21d4a21c40d0f1f24a9094757849094b48fa545290b21092a466696ac5af0b))))
(k 7 10 0x9f88bbc93a3efb29696a4f0b2168fc0c20c8599cc23d50219c858fb88a7c7fab4d2951117da0685a8c23aaf3a94e49d0b27d2a23a6d2228e91126f1d7f9d536b10fe4891f45d3a40d1b22ef55884dc74a12648fa2e46e4e9111d9ba2e29c7f93a960ab3))))))
(br 101
(br 127
(br 123
(br 139
(k 5 8 0x4c539272428455296aa9226fd14a4050ed31318ea56c5)
(br 149
(k 6 10 0xa9294c51428f9ae1fd8a1bc6b98a77142629fe9e0ff1f434404fec5b5a64a8a6a7e88529a8ec0d8aa71366288357820d33693f8a7cc4c5434eeb50a8a8a85126cd52dfb09)
(k 7 10 0x26f0b13971c74568c71ddae35e825a84cb5c2b49ab5d3339949372d49cd3e3b1313d319464e4ad18cc7899c6091b1cd43167a9ac745483494a48a64a79ace6071f27229f3926aad8f8a7c745aab66214f989dc2a4c5a0b1e031b)))
(br 141
(k 7 9 0x84a8c68c0c89a627721240d092d55a8707f959438197e1fa4ad01629cc4890a4699d9aa7129a19fa9c85fcc63a19a5fa4e56286cd80c5c424fb51891048cc606ad202a95f8fb3453b07f47da34b1a35709347e734f89854a4c99272852344d6aa344a7a18a77d92d1a3358fa459ac7)
(br 129
(k 7 12 0x8eb4431d3247498b1da21fc48c7c50d9a5897f1d53d448f95115195951a1c7417e8d4f6a22c6731f5388fa273144446863dd6862946697e588e28da8c75a2475398b99c91853d8f138e93d8bb4c10e3f98b3d8f8a5d34abc8d179889ec7d239b85f8c566a9e5709)
(br 105
(k 6 9 0x1325ac451d16a35e533b0b51ea9996a727e8d728e132303a9fe723463a122d17ec4c52cd62023f5af4b499c717)
(k 7 13 0x35cb5027c7daf0922613f0b968d707162a7c919de13571639592305aa24e3346727ec7d0e3f484d2e6e47c3463a424d14f854c34ef2323a3f67313ab8c53f62eaf22e4a494cec2134385c8c7da1256c7d4609996aa42665a84ab57e4ed17272968fb4194634468bf438cb44cc26871f1fa42546469094b5397dc8d9a10b3923b450ad68bf626c7)))))
(br 123
(br 139
(k 7 12 0x8116a8f1ca7e9a6050d3efb39629be26870c7549fa2051e11e39aa57e12589c2c7287189aa489bf4de9112225c8740862c7462c051e24480a04935f862c7447dfa62ce462c04decd0d39e8e63150e898d32a4c5a7863aa4c527a9cbf63e2cd0b3f48ea02273014bb151ea50714688d5492225450922fd22625495a2666c537848a0290aa44ae661133989906c53f54aaf)
(br 175
(br 137
(k 6 10 0xd72023f97e24aaf529843f95e808c51fdca56ad41b471152a557827cd57e202891cb2519a48a04fe99132122992163692a0216b3128492b15ca34dae13c9ea6b031dd5a6f)
(k 7 10 0x1018e84958b1d24ad78489126c638eed78686bc241bd2d4066b0d57ccc475c618f338083194ac515331d5a6bbf6122948093d8eb3462c26071f12531a527e89b89b92c750217e9c89b2fe3b0d19afd9a86f1035095f254c456c7c37c054b1b))
(br 133
(k 5 8 0xad18b2b226e50972a6522663baa64ad72122cd9a899fc6ba3c549091532548884cad9abf)
(br 157
(k 7 11 0x509ae4752b62c144ad8b0912b31d8b131ae8e8c68f24a284911012ba6480ad66a46d090453d90f134054a20286d9c92a034f46c8d9af1311d436c6212a124a84b150d39cacdeaf09113248b353624486a26cd9a88291d404919aa6448c9552bf08116a928cd829bc92a9552424a720495939319bc2a64aa562880c1492cde6a1ae48c94a715a95c25fb1f)
(br 143
(k 7 10 0x2b49519b0510eb5294415325a8b5414de2148ea026ba654aa908ea02cd09e4b90ed74093d4ac668636bd34de2029952b14405aea094d2b54e5a8474decd44c99a5ad74ccd46b8911424895a6f20496a9612fd)
(k 7 9 0x908a7c751e18a9ec7454c355f330629be3a848993357e0df210fd2958b0926684c355f2b10166a3a19abf98837cc4c5a7c6c52aa21fd8a2241c55ed79a8fd8488ea025690e7f26aaf5a93726aa0afd6f1399a96f4050362d3cdf13))))))
(br 139
(k 7 11 0xc571a5c528528e72172a5a8d896ade999bc99a1296c7c91a669f6bb1c47d1a284a54394f53854bd4cd4f8a7a9cbf8d91d42c8eb16123149f2fdcb0314a294de53d8e282a79bdae2149110a40b5d3ed30529de96504294c54491b3d998c546df6af)
(br 143
(br 107
(k 5 7 0x1090ce0c6ad84a8c18a8984b1c44abc9089996888b1488ab6130b)
(k 7 12 0x424cd56c6c224d1b3891a99094fabc19e4296a36345055791b8981cca556c2c49512c5848489c48313548b444b51b9aab59ac70909fb3b0a94885498a88a248d12a914bccc296135757b8c2b5fa62868a1d8e1a2c729c63a963a24443b1e26254ad0ce3292ad12648d8cea71322657e26a99568910a598a1da2c7668569233715a8718aa710e4c9225698a2b4c552b1e1303))
(k 7 11 0x41484a1c8dc4c96b34fe4f8990e53ba3490a26892269157bec89884ab50e48d9a24289ab466a269137837c842229b66c8d3f0308da44e50993452272c4c90a4a46ce591bd44844c9a323a88993452342e36cd15a918ad85c2606bf12d48496a122048522642c79b892b150d18b1118a316234f998999a68f266af8984cd8e2c5a69f19a04f37d56420deb142414a929bd532169d3e16d7)))))
(br 99
(br 81
(br 127
(br 125
(k 6 11 0x44c84c9c4891a4298a56a7244c6c4e4a933636888aa8bf4389ccc15b2d88c2c26b3388852a241c6aaad3d6731f)
(k 7 10 0x12742d2309198c6c4ca134326691b5c24e362b616ef14a4482fd1a508fd44b1456a961220c246fd46d8a772aa628d752a24554ea3298abf4cc7c9ca522b6622250b2aef707aa86726fa0841994a5a7e771eebf23a1dd4a894c850d840bea19cbd4274f51c67214b4358622891559a85fa1ab66713))
(br 119
(k 7 12 0x23efb0f75295e4250e0a5448a95fa44ad0afad9ef1d08952922bbafc6c24a46e6a894e4f7bb8ad2629289d3de729137865225393dd0f1315e55457892bdd23398987bc95116b8f73463b231a25f844a94f5425764d5253d44b94339c255b0b)
(br 125
(k 7 11 0x1226b111448d756a7c4684e6228962abc2b63646e721229d155094f9251224e889628f54694b3957c9c928489be1a35c6b99a5f266af8890d44c49ca932c9499c467609192a233310e6b8892f8ca48aee460d12fc46173f26a24484c8c439227aa042ed1256a964a4ec8999b2311a5498aa59c8569a35527f0b151556262428da7e2ad554a344ad66cd4424ee44ca52ab0944b16231f)
(k 7 11 0x1010ad2267691856c94994263e0ea24e57528a59c9fa89578849c5113f4204919fa4f255fb5c132cd2228da4a9112285c240d135a46364e8bb84c9d7e08952c6c6688952a64475022726b24a9c9dd4ad10a5a18a548e4b098fc0c2bca54263e14b392b51f050913399a9417e98aaf89882a4b2315f136b92344c57c6c579ae2a50b48c957ef7))))
(br 86
(br 127
(br 137
(k 7 11 0x4cc81a67350a656d4f13b45a0655666679a9df3926a22c7ba64d198bf481a664c51d1a3354ce7e20699cd53a08742e62fd0ce334bf334583588b3fce4428be2249f3372d0c949317ea3a5046b1fd1f4ceaa09166d6c4fccd7da675552e6b1b)
(k 7 10 0x12345c77a3ed1236539ae8088dcd491bf63ef71553f64647c338872463731818e51222464f1b1e30b09929e628fc0e86bf23650e021a2fd44493a234310f1b8f888848d56373504fe6a4cc7f52c465a938531aca78dd0df6cd))
(br 123
(k 6 11 0x23a47d4b032a277a6b1310917e84cc6461433513284cc626fd0fd848a52469b818439ae7127ea5bf4ef1426b94a77d5c77a46262846f294e585c94779364d6262cc59d3d1f3bd4a44cbf47d9b1b)
(br 119
(k 6 10 0x46d231438486bd0e4611196a127b1ae7a87384d0e162154b8da1c247432ce3685afc2af411fa2ed2392cfc4ece44b8a54589d22d0f4329941113354e48fcee3713)
(br 125
(k 7 12 0x21293c9484a7f1124f4327e47c7b13c1cceb2511a34b961226b2513f11111217354fd0dae0678fcd48d9bdea42c859bc34927449fd4b21019e7f354951b3794346cfe19c9ac44439232526b1b8fc4c26b1325a9ac6cde44443c6e3e45c96a6b1124e8bd0cfecd)
(k 7 11 0x24b2124e88b34929fa84a424249966c7c489259192344686bf0cea189294c92c24998f93f49c1bd23232257f1322e14f431362954f4f0de26cf52954f3790893d3c52a4f430ce27e861be373766917135378ff4f8989284893331122b38da87270f53490e469124c853cd52548cdd7e2fccd19a53cd4539178999a43a963f03)))))
(br 126
(br 107
(k 7 10 0x45c225a6a19437f877212898f89924c5493244d0d7f0b24a1bd0a1dd39504892fd32272712fc9aa268626aa928492a74a08a12964a852623b852cd51220c98a2d7e992989da6a928bfa0bdc3fcca3bce4cf13)
(k 7 12 0x93866a7e6e2fe2614e9ca944c8999ab363f0311f919231661bd0647c4e98a2bd42752991f33c4e724c42864a98c4dcaf724613a538987b9ed1341976ef0cd91898a3e998991f3dccd09b4c89926aa1298d119a851167b93a9941852936a1142d133c4e7213191afc2657e19b3548da31f4f8bf22e4cc4dcaff))
(br 76
(br 141
(k 7 12 0x11f40c498a94e63a26d22ef23a14aa126e722b699c75121d54555501474e520bfc818af1533f47c80c9c93c5df7051fe898a5245de3149118a77a954e226ef2956644caf23aef049a074f98a26ff4dbdc7ba06315fe26c98c0c62bfe02226a926a1bd1d92aaaef0931d6868faaaff0ca50d55388ff4dc0d22bf1f623eff3ecc53b9311ff554757e3ec42c74915393f11d5fbdd36cd)
(br 136
(k 7 10 0x14162bfc7f8d38b94ca79334e5fe672123fdcb430c542dfe1d43ba94852993934cd740cff33842a066722d091fee5a1904474ff35e26286ff35e1624606bf2264dc4fcc60610a52a6a62ce5f6266fb0e3131365fc2daecd)
(k 7 12 0x35c939374fd2784bec52a3a4dd1f84c0c26d222949113b033bcd39c8d38e8af244d372819e7f616bc4c89a1613a84a460649c93a130b6bafc40d1342c72c8d3628472c4d5e44cef29cb312398a6c8ea1681a26bf4888b83b99e273914e598ee28a674dc754a213230a0b157f1309b94dde44d235fc2daef7)))
(br 136
(k 7 11 0x7fa6c8711d6b8d71fe9b898ef3fcfb43b14539ae7d91d778ef26d0e27e779fe9b0fe475de475fe8989a94858a78187f7d87db148da9dfecd1f62bdde6b8af4e91f1766bbbd4a3ed091438491f46df68923e779f668a747f896b5dde1aeef424d13ee3ea5438ff22c85a357e3ec869337dbfd9a7b)
(k 7 11 0x3dd3644d435294f3d62e538f5415137d9fc29ef5294cd598f734e262bef541513335f66f19a7a87bc94a72befb52c7c48a427b852aec1126f9d8871be829129f1d89bbc29d1f7b8509cb29202284c5aad051d8999aff))))))
(br 95
(br 123
(br 126
(br 72
(k 6 10 0x24ee3037d8d9a938b30df53988a0cc5ff1b21292855d4b7fb5e82505458bc4c89a128b8519bc9392c2c4266e9ea4a425258f94149509598b19cb41494a2c266323)
(k 7 12 0x714e9370d33156c8c297314e8672829f262e55488dcace6ff1321b5624e92344c46e5672cc5529b0a93d91372abc9189503fe82614a952672127112398a665626a7156b341fea9cc43347faa4a22a4c3418992724a23c67a0aa40e2539ba2e16d7))
(br 141
(k 7 8 0xaf23e98a26911232524a3162e1bcff45e0218a54a9aff72a3c5498a23aa94d91d15301578813fc9326262c759a27436c149891e44d27599d45391a54995229913539896b95351de93a27254890b4d59aad)
(k 7 10 0x1b63aa92bc1d4549963a42c7b07581a1667b1a4424e1615f9fa2c3d84f409274b8989d24485aa646d72063162644e168f15e13a19553136b91342c55e0689a7ea948a8c49d0924f03263130b393c2d2224f1342daead)))
(br 107
(k 7 12 0x12642546425762ec5d8afc25465948d4d48bb15173f177278885787751d2c2a4ad5d8934589924475204919c5473f17727928931179fa4eaf23e4955f9fa4ea324e8baedfb1312724f1125a50e1293ab450e2e93bf5770b)
(br 119
(k 7 10 0x22c89a46af11d578bb49cf711091abcbb299273dbf41fe4e2275507324e918bd0d76ad1315552249d175d92729d1d24453aecf624c26cfe5550d57c748992659a45323c453aec84814522a77f9cc788f149cfe22e915d91d3d488c248b94eff39d0c21cfe398f11cd2748acd5b1b0ff8d90b46e6e11b37a4468c8c1ae3671bfe4ea3)
(br 126
(k 6 9 0x18b1340c4895e2ee131f1761bc994255e29c436a6859bc72c452348c9c2a55e1cb0928e4e282889cb2747e06ff)
(k 7 10 0x10349deb171175d89121e0648e4f0908bcc51d15548c2606ff13751884a1c4fd5b175d8519331f5788ba6ead14356a1c27e93389371331754a169181872aa4b106558a444e8a948a8c57a642766a4386d56522ad93c947f91f3fd5e5d90945c47522ff818212c55da1c9292a2b43fa3dca912124cabe4f11)))))
(br 107
(br 93
(br 119
(k 6 10 0x1130cab122e90847a262623d2a484909ed4a27e8f58c44425174a91722ed32be8ba2c50c2626fd084a168bd0d2a4fd62296486ae9fa2d0989ab44fd5f849f6a3)
(k 7 11 0x93a2e21245a348ba1271a1ab414aa93167e27240aa4728aab1478459c55b250a9c263e0e25721245a1e7e314a50ee44ccc2558a56c2447a2ebe2b44688962a3e2f1115eaf84f6a7098f847cf44cd6f47ce62efd162435175485cd614152591cfd462473f49c48e7f1308f9387123e8717568478594e3439188faf8a362cfc62c5e22fb1090dead03dd4d4b1034384bf63e10988a54b11fb1712a58d3d1f0b))
(br 98
(br 126
(k 6 12 0x92bdcff0cf17031a647b8939fa2e6222f390a9a94ff988ff2954240bde7a19e5613799c444ca662bcd38bce4578af3de4e95d0513131a614b31495ee4cd2724a814453e25e3e50495c2495ccdff0b)
(k 7 12 0x77c8c13338a4ca54591f3bd33132262964e91bec0a9295a6f785a262268b08f89b4c428d344ede44d0b33848e622054b0b54bdd3248cfb2273d51c947791312121d0a6689923e273f4587fccc90a66fb1092667e3fe67134b8fb44d5e3fc8ba1d2109ea1d0a4787fa5c8f4c8991167b23d1313699233fc49d394c88d2667a11d72a6499a2d0944c4c9b8ff9993b48cff9fbed4711))
(k 6 9 0x4cc4c24671579fefb07149e2624e38c4c99c2e86ad1f64cc99c2c9fbee6a5991726446a949ea544d89b4c91a4ac7126d2a52bed5f110f7116549324a84ccd4e2af89a16fd)))
(br 105
(br 127
(k 6 7 0xef38c47c4c4c5de4c48723e271b08f7788926c43a3e271122622e871de71a8c4c96a8bc4e22425171c689b95fac5)
(k 7 11 0x444255054f4e34293229cb338d3e57c5c2962613658c74226a33f884a6d3e4751ec59292b12b84a7dfaf722644c84a268f23a9187bc7626a39285989eabca562c5c3167248862c5d77137e8c50f651c8c4e6ce2cc52a12c51deaf130a323d6a44ca321c9f629772708710f3d62c5e2225623ca38ead444e568eb142c64e538858baee36ef))
(br 113
(br 98
(k 7 10 0x1413ec18626a524e8f9414ee26af1272ec78a4e43a8dde14b270a58fa4ea35789da3c91a8247a6c44d1247abc4791d51a95ef2504ec9c939770977830a8cef11d51c9d5e12b4752f3309728cc244c9528d330349dff1124688867a0889c94177513895552543098f888abc43c4c43a5689a4f0977851a273322651a649393e49d47097f8579ff0d06737a4652a56494439ff3172c4c8fa4695c25eefd)
(k 6 13 0x1135692721689a4eef51ad4495114783452b11212284ab91e33a55a2fd8f85894b1110ead8b9112131f15e25412349505fa92a8e122bca588c9c9f8afab9092be4f1311e1624aa44a556c5ddebb))
(k 7 15 0x4264e2948f3f5ee2427bc7636095a1c245785352852e2e93a5612fd0f121257d4c47d3d4a9631729857d5d273dc445692747bec3d5095690988c2c7a88f2be4e294af23e2e24c7a94352a9c7a94a0ff4356c5e42126af58c6c52857d5c84c9cf622e93c2449cf6af7e91712f3f0f6a1c255a42485ab42c622af212f54789314a388a54d5eb278dc4c8da2642c84c4d2e222408c5529dc6f14b1393a8d76ef))))))))
(br 79
(br 101
(br 127
(br 139
(k 7 11 0x3c8ad2c4aa2c5170f27a4f41e67b31bac0c14b43d0b3d56c2405fcc60655a283eac54a2873d4c498c0d2d7aaa44f52637e5643cdfa19454f64681bf463854cf60657b14a58953167a5497e2729507d1e6629b8799ea9562d3)
(br 145
(br 76
(k 6 11 0x6f87f87ac4639474310f5897e51c2cd31033c99a1dcd75890f18f035f83ed8f2d57cd485079819be4b484a5aad3f9466992d4d4d357a5437cd3968df4e4a78790b34e06f521e69a12c5)
(br 157
(k 5 9 0x9e916a711a628d19a88d4f5faaf21a7db1c4d51a9eb7c87a12d318a7ea1a2fcad316124263ea3)
(k 7 11 0x3d43f50956a145f95a9514ec52866998a7ea94a8a9237c7eb466a20edf3ec4ab46723ec9ba2c9cb7c1e58e0ab3557916d15697e22c1de6a4dd079cb7c3bb44fb5890313958b7c37cd15797e37d62770df58bec3f54a6290b3f55a37d62a3b89d4539f6689396fa0637c62abcfb28e1225a849faaf2fc8188b37e5a84ab72a34cdf26e9cabc6fbec52896c2cfd5687ea947d9be7558a8c37e0e81cf6e287)))
(br 143
(k 6 8 0x38c7d94b21296afe86c725a4d50b4b53218b4b162569532d7d94b21485b34c584a8c338fa10e5fa345f8f226e6333cf54e2a4bf2162fe6a794c838ab462cf61303)
(br 142
(k 7 10 0x56a142a30353b14314bf958bf9b937a1856bd4853169a630819a67f58881ac516286ad849393c4a1b35a226a28e86ad206718a3a1ac5be752061625fcdda61a2cd1aeb12fca3a190a4b50f40dea43cd34258a99)
(k 7 13 0xaac0c21e4c6067934caf9a83cc0ca32bd2a62a6463909518e3578a5315a73b1f66f85798ead15a838fe578fb699beb13a87d9c6af37d2a1a6a1a16871a61e5bf3b52893152d32629bc2c569520eed358bec9792a669622a57e2a454b3454afd8f4387cb486a12718628c5a6a9c5696262a660621ae32b4b16f83fa6493272889be1f50949cdc315263149981895286cd2fc5499ac531a9e1f2b)))))
(br 113
(br 139
(k 6 10 0x40d62d31762eca9316664dc8742e064b5be25b4f1633725b0b13940e628769a94568ad85821d4abb6988762c248184860699ab4b12ee86163038592528b3126333117210fa52cb552f5)
(br 131
(k 6 12 0x1332669727254b1c1e54ebb24a0b27996b7c1be872650591850672506671f06fa34fd99c8c2a4b12947d245fa62c9676af1a24b921639764edbe1323ecbe071d1256f8a55d8bb6287eb7e4709)
(k 7 10 0x21d5a58bd6428eb7c888c72b4b121dea1221bc7d2a97e69b1e3b2f123494529eb2f638b12628193b96a95096fc2c20a7d3454a394a5206bf10ebb8493303ec467224b0590846a229799cec4b899a5d8a91c255f1f)))
(br 99
(br 129
(br 132
(k 4 5 0x13244b1462936a510b929ea26d4aad)
(br 105
(k 3 4 0x26c6ba0aa91eabf)
(k 7 13 0x6fa6c90a0a43a94a394a45d52f5262cd087908f5828ad5f891a9c91a62df6683ec9466a0a4c55adf3ecab6320a19a892b63e29426cd76f88d538faa919a8ea627aab64228f3147e163d4484fa314a923511a7b34a7a942651136a6c3e9be55978a5099244a5a7c7483853b147d9b8998f89998b345495a82b5e475119a29c9b5291110e8ba9445d1198b3445e629090b92b5c51d1790bd55a79)))
(br 125
(k 7 12 0x69abca522e9197645d2d2470956917a5a1c4ed4a0ad88a123160f3b2767aa130b928af424d791843ab53b2bc2258b098fa8c2bcd791891abcf59992384c14234d35784688d17512af62844cec8bb5cf55484d676af216348ba9ab5cf5568828a929c8c47e76a31079190f20317a198c8bb4d4b21)
(br 133
(k 6 9 0x35c6b87b6693748d53330cdb1a22728cd0cd48552d79994c33517415525fa4c68888a4296ccd9a7a837ceccd425bea30d73d552d3)
(br 131
(k 7 11 0xad15b37aa45298a54a4c3463a3164a1fad12c7098fa8c334a58f8294d637a365e41496a4b3b45d5212e7b1bc92cec35ccda6a8b1762ccc5d94e485395151a485395152d54857a644d99a264df6bab41226898d0546a946694a6b8a514f0546aa6a22949cb35fa28a18e3b2141422d1acd0e23ea8d8b23)
(k 6 8 0x31b5e86ad0f596aa42a522277054d9334053152882ccc1e643437a8f51552d2b59a2bcbf1398297e4c4f597aa5a70f)))))
(br 120
(k 7 11 0x40c5db7c9b94f0f16247e071d0c58fa1e0fd315473b12d4aa8a434954942550f457e8ac9253ebf58b2383abc9b89918aa7878a717e998f9232462ee669b1768d043cee3e4e53d91bf42ee670b14ec583b34978ee25ed32b4c5888929f6a31527e98b3324648d2558b7c47d259d8631d4c591abe0e1fa9ac7c9a98b2115b1d0afd44c618da6255253cc8e06d7)
(br 134
(k 7 11 0x2c5a6d7099abc9995e69ac5aefb0cd3f509518cd276544c591c257645c4a95246cec3f676a3212345fb2357866916b110b66aec548549c4a1628a2ac458b35faaf99c1c43936424cd35d6628b333ec83c8c4cd23549234cdfb1757b7c5f8bf6989bcecdf13769c75362ecbf254c58493b277330e268c8cfb26e8bb4d5e3453737d9b0f)
(br 71
(k 6 11 0x25f031ae495bf0b47c9993340c5fb4d0ba78d34d86fa4cb3152d39dc3c5d89ea663d4d749ac49dacdbe3347a9316689bb34f54585fbd5ca42c98b16134f0f272a128735e0717)
(br 155
(k 7 12 0x3f9170313b5288bc0d9a243036baa4669ae19b0745cd799a1e4144d8fd9dc1d0f45dbe1f458e4a8bbd4a889b3cb5e064ec4754b17206d769ac469a0610aa522ecd8793b6f84f483036bacc335462a50b69892a2e91a16f523e85b3606bf)
(k 7 10 0x970a3ab92f030bb8585dc25f6df2664cd03978bb37d33858a32ec51b7d1d9d8a337cbb0df5897662a1c992666f86fa94cd5dc1647070c59989748cfb5d884cacfb6985dccc6693d5297c808cd2964291a4b4f19a52a1e064ec5da1dbf17))))))))
(br 93
(br 111
(br 113
(k 7 10 0x10912584a3a29525044a948f1d9dc1c2967610a7714b1d27a3988796bd495c26bf1712b849052233197bec0799dc1d1707983a3b05529470851743c9c53fa1c5dea20aa51fa1a238d151a95848548a17ec1d5f23)
(br 125
(k 6 9 0x10d43c87bd452a4a95c2420a9186c9c57a127889fc9c68c242ce4eaf86cbc4d98e43848a8c73938c784c2c84852c24c615f0d31cea0f152a2484873839e286a5478a1a84a9d0e584539cd0d31e0b23)
(k 7 11 0xf52bddf17026cf33b5295f0713614e3ba94f526cf296c3c83852acc599ce2e4bc2552257c5e1a2770f26659c5de32b0a2c5c5088f071e2ef528ef8492b21d4724a90b1d074dc2c39a2e08d4a9ccf12a2a18954168b0d0689ceaa22e829cd427893320b45869de0e10e82c3443a0a284e614b05639e24161b07538f11faa1c5d6723)))
(br 113
(k 7 10 0xc78e9f72f0a542622ef2124253b518d114718f3b276b1a1d8b09888d106f25e7631e47097ec7c162a97a8978b39ea962317125b190e24612ad19d9c55e27e96a075f22e346769748e3a4945acb48fa3a2d64b3b15e43891294879da5c8f8c592bec4a8c590c8e1307)
(br 119
(k 7 11 0x3d511069cee4b0901a5a73b84c9c7ac5c4961618d3342c49c934cd0252c93afce73b8385fa16734cc66868a54cd1a6a539bf4255227a99a8f8bd147e9468391128df634cfb262509374d978cd8588f90993bf511096c3e67079d82550a41d1e912bccd8bc342571d8892b21f3b2564ed4a66c5dfa42d461174852d99b360ef1)
(k 6 10 0x47cf5478c55f93683c2431622294cd7e8f5314cd2768ba960ea720a54a221ea52c841ce4e91c160e3d44393993a94c551bec2464e12327858f121687a3e220a595a1b17109958879dc3dfad3))))
(br 105
(br 126
(k 6 9 0x48e12f70a79dc3c71b1c48d361ae5326e7610b09294d7958a50e338c256621e2253d8bcec8b8e397a0b2b57b1487a060974cb161242dae43c96c2d170e34593685c8dfebf)
(br 136
(k 7 11 0x14b1713d42c3c7193b264a57db1c3c4e31cc3d9d5620752da6472bfd3abf0f67d8a79da2e2cd32296422cc11eef9d8997da9d0e246ef3fc849fe6bbed4635c425468d2744b93a995fb140ef92a57274c53a43d4b2aa8ecbc5f936990fb77a8c4be1e40d7e8f9b8ef868770f297b4468a96ef12f6887345ceefb137978995894b4bd0e9b24e2623e8d32785834cb44c6b61a61727a593781afdfeb5)
(br 146
(k 7 12 0x1eee331c639c7051de7b923629c663c24175662ce3a05db5bed5e5ac7dcbdaf1718e18f2726e2ce4ef55f9312d697afcc76bc2c436761366ba0a84cbc2fe1a84cedee424c77d89b3ec719ae5a8a9638e35fcee063d449d66f70f563b5c5a9ea4b5ae161b9bd491132d793afe168f212127849af33213230c5435097197e6bcedee31c93838b15af0d18a5ac25f61f671b1c3d49193afe16a3)
(k 7 12 0x6bc34ef0910f162a24d186bec8ebfc475c6425de2d51d425fe1fe849eabf38e1618a449a30d485f61ee778bf7f9f63dcff91c24206f54257e3d5316b835e92bf3ec4d44ebd57e4d5af3193c2c7a98e7f8ff3d5099b8fb2fd3731c49d7eff98c3c1c6a2cc44c68a5db5859c2503170bf2cc8f1e245dc64b26e718b6819d8bf35cef1eee33d90f1c70318a5abfd364dc81b8cf195c75332f))))
(br 113
(br 99
(br 87
(k 6 9 0x629532526f2f1257ec8c51c7c0fa4ca6e462644c9237e98b3914a9298af12a6770723e91a4a1473b88882cee0efb)
(k 7 12 0x1ea62afc7b9f61fa91a4a41df66fcec6fc5d4a3ec7d947250fb4ee068bb7deaa91f648d2185a2224697c4443c2ca1a17171be24a889e65e45dee1a31f445473b529174ec90a0626478c95ee9b8e86fc8c81875264e6265372512e41c2667685c7ca1a171739b948ba3e518d17ba96124851f11d9787dcee43030fb5488ba1c5c8492d8b90392c2deaad))
(br 95
(k 6 11 0xad8ba2c25cf5859fea30569ce124248fa46fd7fbdc265fe47428e428ecbc398ce4d4a9314962133723af751c947f88d8490962c467624a13256cf687174591f1fe92a2251cdc56c5e1703)
(k 7 10 0x136f725e83946af24a3fe1a85a2e4bca38eb7c3f55e44509213176f9234c43f647097bacc8184cc7491c25ee12535cec9fbec99a468b1119592321292cec7ba2282a132b38bf4ad8ff7d9071cc4960ef19da8d5ec5)))
(br 99
(br 125
(br 81
(k 7 10 0x494919c53a4954b27234839075051120e88a7323222ff44b142960e415ea1213ec1d8a17442d079da9491b5c85bd48fbfd12a911a3a90e4850b7a88d21327578359e484a7693a254a5c488a3e537f815e4707125a387591c243a91a9ac45aead)
(k 7 12 0x41c1c4d9ae20e6f852c46872d4d5fead062a0e2226c4952341b7d5220d03131859177fd0c45d1f41927a187b50cdf91d655a8718a2249b5288baa60e052c0e769b6f8af2869aa2ef502c9ad1a3fa16a5216d710f9d875849177aa0c999430631d6ab079192344485a07351033c8d2a59da6d5b2113f51d3613b54a0c4954a85ccc49d5e26d532383890a6dbf05))
(br 129
(k 7 10 0x41c7e8831acd76fa0ea92fc6f87d23adf7a892cee0e41c4ed0ba1c248386b6bb7d5a13241493bd43eb1612132d71529192cec1f525265099b8c524a7d266870b5fa8c246f7335325f891c1d251fa42a9c8e90523af792a648e8a510a52d4642df549250a22148d9da9c8092f9284692ca590b7c7b8a0c459a92a655a9b)
(k 7 9 0xcd132a92fc429be669533309bc455a730d7548ff35ccd1fe6ba1c6ba123de6266a655b230d7928839fad78b882c1c8bb5dbe5fa4c47889132829f48f2767f9ea66ab60e1163f4fa316120aacc4fac54cbfd7ea3)))
(br 95
(br 129
(k 7 12 0x45e62ff1271230b1464cb16124dc944d862a4f0918b2508162c76770724a8b81030b22d3a4748b7fd0d32038a7488bfe868b5688ba4af18392545c92a6c8e8174555498a50def3b42e4a8b4782a64a09d929ad333b1212de9b9e3259da2d46d7)
(k 7 9 0xe651bbc7895a7e839c942c68a297094ebf646f7078c461e093a6566976b92325691bf423cd754c94839fa35ccd56a4c49e4a25c911ae9d7eacdee12593883a4b2748bdc2665a0752664efd7bbfd470b))
(br 107
(k 7 10 0x4ccdf1be930a5889314dd4326e9326dbf0307b8190342dfa45c8ba74f1569464351710545e6e3be1b2307ecac90a6e6f036facc48516262997b8b0bdc8f19afd1213c51707132a32564ec47c5d161ed36a781897aa48191657c443c64a8690d13f49bc55f0708db0a0e1450d3c5120ab0d54a8df6c5)
(br 111
(br 102
(k 6 11 0x86888a0dfeb52b65a90c1c1fe8b539374d885a8c9b5ac0c2061a28f0d7b8aca8b273f62e27a40c5c2771798917959de9d13d8bcdc53e966891795c364626f2b2568bbf47b95f9ba6e06b3)
(k 7 11 0x4349b3fc1d61a3be2227643c8c85a1b2751bec9789296a7a9e49e9acb18b9274249394b177b8f11454f64e4f5457ec5c9392ba2a0a50d2b4de12f791896a13110ff0f48c514f14368e29497c34ae4bd0d425053fc9df6b3))
(k 5 6 0x146af0a3579114be12fb21e7b87384c2c45dfa25a84a8e16cd)))))))))
(br 88
(br 101
(br 127
(br 67
(br 156
(k 7 12 0xfb1a6a18af37c8b34e761f6df40c71abcd397c4454450aaafd6fc8c3ece33455e7b8b5346071f20640d165784d5174f15ed17b86b922770d15754f33a2da7131076f8a1d14a9d54d3a78a7b4d5515b357dc6c5151a22c57a55457e89511b52a4da717)
(br 107
(k 5 9 0x9dc450b45dbe4451769cb489bdc3d66248e6b03)
(br 86
(k 6 10 0x89a3e6fbf494a6af71432eafd3d66247d639ac0c3d43ed175594853bf5559890317f98b7cfb9ac6c3ecfe399ee518262fd26c7fa79431fdf71b4589a9371b2630b45dbf2d)
(k 7 10 0x4d52d4c47ba061f7358dd8445c7b5791b1c72d458fb37d46710fb8da061f66fa8c7d94ad396c4445cdf96a5237e62fd0ab9de5a3f55e2232d25b1769898c5dee47e068307ba373534cca46c14a5969cb48da0731889351d422f2d2ca9437ec69514e6fcc5fa91))))
(br 73
(k 7 12 0x2570f117131eaa99171b21e6f9a643c9e43c53def131f71b3b91b15268bde562043f4fa529be592b5161ae1aefb37caa66cd49cad42b636f528ca46f90d44dee3d47aa6aad8d91b16af726e37b7cd38e8668cb350e63ea5466ad45390b3bbd61e2228eb7c4a9ea4d656545353bc3c868899de6af712a3bb4dae9928a879ee6f86fd14e21eb0f3dc9ca3a50e1edf35d521ee6fd146fa95fa51452b5da717)
(br 61
(br 76
(k 6 10 0x40cd337c69abc45a066f9a655d1334d5e77034e5a75579bf0729c36943399353d60640dbe69b5c5161a50cd3968a19a70f47c2b49143cd7a1a73139a84dad63af7)
(k 7 11 0x35ce26fcd49cad41de1e81bd41cd4e17e53cadee69853c45236f92d47c4893c6fcad5e41c69d1c1c626f71be7ba1e43e46a745cec2d4d120687b7d360f30337c6fbdd1e37c4db4491a56979dd5e21b2344c8e9314e6274741c89a3af7459d4479ae58d4e3444dad4a1a9dee698e36f89b0f53e8e2a90fb469dd5e37c3ac351d1391c5ef130a791a2669c3d1729))
(br 55
(br 139
(k 6 8 0x46d034e49cd1440d4e40d1e458f727b0341aa49c92d1be81cf44595f3952857cacbca4483a2bf4489534ed0651d5ed3)
(br 76
(k 7 11 0x2a69510f246df3a92a46c955144c636f5afa348d90335e463d51a4c50d2a691cb4ea0a7a9c6d030e3a9b7e3a9b0d720d2a5a91b4b498c75eaa923e40e3a3de261dca7122f78d89cbdd131070f2271b9d82455e7721e81a9cd791cd446d233b891cb60e44dee6bb4c3dd1b40d361dd03479470b)
(br 58
(k 7 10 0xa8c7487a063de373121e4744ee0e34e8f558dca44ae1689891d5d2f878df8186f9f7471a26fbde37350d32e8cd10742d46df3888b56cb44eeca26edf968f740c87b7e62435133dc66b44df9abf4a988da0671a6dbe24489a6e83d4c26da26fcac869f68b11a4a892775784da2c81cdc8db7d1f39)
(k 6 10 0xaf23c9b28c83136519dc5787babd064dcac898af34d1b24671b7e0e37d0f9b93b4adee8b1ea4ac7ec7cabc4c2b66a9c87bcd4f548c6ea614e419469126c5aa2e4623c7aa468b9489aa448f22e7651))))
(br 76
(k 6 11 0x28c9aabd1a28cfe03ecdceeaf69848e5a8dabca3c3c96a6a8ebdd3675136ad2066992b22e8fd4d3b7ba0c819be3c8df28e5a147357b9a6d7)
(br 139
(k 5 7 0x13939a542bd1aa712a831032070f53a2c20dfa43cd720d528f)
(br 58
(k 6 10 0x3f4731fd2aaf28c40d063ec8eb7d468f0479dd6a15e50cff0f0c31b2561de72f740da29b086a6e9b3f55e3f51e55c69cdca1a5650ca334e6f6b26e2268dcc49cc748dcb6e35313757c8cfe8b)
(k 7 10 0x1063ea6c328fa8f22c8d14e518444fa6735d3643c51b5d1e41887a9c8da2287b7d173b136518fb579a61468f16a3dda29b278689fc8315e8d8d12d5ee9b9588d1bed72b48314671868bde2669dac419af233b846ce4fd11b43d1e539236f99c7ba0c6fab51729))))))))
(br 139
(br 73
(k 7 12 0x3f4de7d91e5fc6c4b496a3dae5faec2530b2a5af0f048afe261bd2f43c20d528f5288f25298a1b0f66bdc4950737a1e3f66e42e6214b438e90f0fd39cdd9a19c8797c8e97e29b1b87d0dea1e485cb5aedf033ce50f09197a1f1d5397e2a4869bc86c3daed3)
(br 67
(k 7 12 0xdf35c28aa5262a2c8ce38d9ee4e445cf6060d74797f030f59194adf3de868d0d7819477b9be46d2d1bea55dc2c37e463de266690723e89bdcdf20e9b8df91a26af52bf42ed7e3ed4712a1acfb52aed5e12a37aedaed3)
(br 55
(k 7 13 0xb39d866bf4e68b0d33dc98a1a8b48afc2a5ea2a59a23a9c9cd3b1be7e90f85bdd4a4c4fd24a43e630b48a3c39a1e098bd52551522a93f6362a4fd7b84c54a9169a9c5d8b325a8f8584cd1f2d5484aacc48a9da6d70633d6de14a7aa8abb20e421ae570fa54d33419cd5214a8b13952a349113939a1a89a54868e6245ee6fd15fa1f71b1f673435a6af)
(k 7 12 0x11621e6f9a6b36b8f714345bd57e34c52bdc296761faa18d39ea94f539c3c43da6d7539032070f0be6693b5291d4ed3148b7c4ed9a33491899131bf3b52bdcd7478df3dc47925514ba35e461dc7323c8352aa43dcdf9da26256f737e8afd09924448e1a953b90614a8d14aac9ae9539b4d5e63))))
(br 133
(br 107
(k 7 13 0x10f37c819a64caccbb129418f743cdf05dca5028695339ccc4de4b034d869a65666f1335d92f0df332532169854d05399bc7f7b882ca61e0494cb333bca5be9325a485a653c308e7257b84ca4b37819214a5be871be0ca7a9bcdf998777b8f52627787a068f)
(k 7 10 0x6f398f1898b30ad948a7ca61e936693144c98c3d1ef70917b895bdd034d9037aafc37a8e1cc8f7b82530737ced4a1294c4de9b24d9adf0d340d7e40ca544ccd24a9126a68a4aad7b90711e718ad2ed4a48cc456b35be87))
(br 73
(br 151
(k 7 10 0x2665d90d445a62ee26d70d7888fb4de36df0d7999762fcd769c1c34d7e2a41ce628eb4d4e236a7262770f2398a53d4ae3bcddbe1e294b7c868a594a0abb2664f4657d89995b4daf0f0d38e9ae3340fad3928cd5ac749a8a934e4ad7868549a71d21a519a6d7828b520a5ac74a5135989359592b4c686cd095a666a82b5e1ef7)
(br 163
(k 7 10 0x266698bb2a27f89b5c3f92522c346a27eaecd35fc1c35cde4850744c54c6cfe46c8e9af134791d13648c4d7ef71337d8f51e294b5d1d8386f33482a4a2da7d83c743e9537d86782bd636df0ee2d63a2d62637d9a194598ef1b7a869ad4fb1a6a719a8e9ea98b7cc634d1d1133f9f4913344d636f54c852c75130df29e36f51376fb360b0f)
(k 7 10 0xbb5fc1c9ca568e845ce50e6b91d35d1e474915fbdc7d9378d91b47454e361be3b513f60edf1376f91b34c8b53853a6cf51bea54a883b7c255ee435a6a73785d9a6631762466a1e2675490d699bdaf0f)))
(br 67
(br 145
(k 7 10 0x2bc699763d606bf0f55163640cbb4d881b345d9c6515e2afa88cd29e688bb4e54592abdfa2ec9cc4da707092c4eae0fefb5d8a7c1da62ec1e5f6928829e69e7f20a92a6b1f81b5ca893938d1b829392733d51445891a299a28daf518387aa631b81838d5e66c1dfadf)
(k 7 11 0x579c71f226d720a51e36df0fd8da1a0de8b89bdc7b8f78f8a58d91b29ef714671b7d3646d1f3442955f2529692b7dfb0703c622df7d8bb2be0e2a2af8984c4c671b7e3637cbf0cd8f90737e8e7911f3d5316f97f1b81868ce486a4a910cd81ab483a1ad77b90744c29cbb7da2641d0d7bb5da72f))
(br 145
(br 55
(k 7 11 0x8d83ea6d4681939265a707206252a569c3c869f63f4d31a6495faf18389c9fa3c53969c1dc6af236236a983898a6e06bf20e28c51a45357a8b308d2460ea352840c1cb3668789c6514e37ec1d5edf07da670d2c6f157848bed7641dbe2af5d4cc59b7caea670d13337c999abc61e1fc82a04928bb2666af18188789b83ca499c342649b83bc5a6d7)
(k 6 9 0x1031e30f09134e0e87afc7d899234713c60eaf21e16667a388b838234fd45a94cd53828afd83bc55edf0789fd4e1513fbc6065d925265a625b0d3c55e11b29095a893d9abc5bed7))
(k 7 11 0x43caf15e40d0f3bb7c8182349b669ea792be1ea71a60e70f53933136549cc49552f1145869251d5e2d357c1c5994e5d9be44d5e2bda6d7071a6c8f8e83e9531d1a6d7828a714b39abe0e11ecd091a58de69a6ca98a999abc69b5e1a1a659c353150c29e8659cae1ef7)))))))
(br 93
(br 111
(br 139
(k 7 11 0x287231e2d707348e56af4a8d722c35cfe35d313ba554a2bc1eb1b3facc2631b3fab5226308f6b88fa568d578719668b5288d9c6ad1c68f489bc5994a2fce612a8f57898a4b0b6ba4c91850deaa2c8e0e50c98a87235f943478a915b4342dae0ad91bd456a95c687)
(br 133
(k 5 6 0x46c95d141950e9b20e3b8fb1f6ad2629b43a948290e2632d4789b21c98a4c49a9652d7)
(k 7 11 0x2bc5f91b3ba44d7088b5ea62b4e644546276738d8fb20a8d84a98e0f3b71a1c41cd78790f111415af2f7d821f437a8877dd1c5f9257d847c3c77afe77078da4c5285f9f671bd4d7468ad48859d1d270f54a87ea94af50c1c949e2d73d87a92a514ef070714a8f556bec41d5a0ce38abc83c9cf54ab8c468e21c6f54a8e32b522bf1079490778b5d0f23)))
(br 107
(br 139
(k 6 8 0x8712d7a8af86a4c728319fd2a2950e24a72994a19cd26474123253fd0c3f926ef78ab420511438e51232537905494829cb6d143399250e3392a995268f)
(k 7 13 0x5192947a4c87a4672913979bc78a1a069bc522479ec931ca69a1e2628cf11528f818a949c43926d38387b2b48183a90f4b72a5a8f85c944fd0e126f594886cfd2f24d463bd2f43c91927071261bce70b12627f234bd0ef156854e1e7320a49507328439950597a4c2230f49ea27295396c2d1efb))
(br 119
(k 7 10 0x11b68b34a50cd29652434788fb8698c878af3d60e2be2729a3857a228d99c7ea5c408bf2b8f547c1e769315a8da0e2529da94f511668b34f64852949466c6cdf0b0931be4a71837c96361ea6f478ad1268f6694524f2907aa4297318f10ef1b49892bc4e329f1b37ab54a41d1b0553d49547a4d5f17)
(k 6 11 0x5f8af26210f2f45e26bf7e89b29448936bf0869c438a1c7b9784ab46460b2952845150e499c62eaf83b4c23e711f68f43848cbc23e4a875f823e4a7d8af68a1e0e21c49d0ebf08d49ca943a3e2ee3))))
(br 95
(br 105
(br 76
(br 107
(k 6 7 0x11324f0b1263dc3c7f91378c4497a167fa2f0710e48d0b949032068724c439270b4e90710f1345de325)
(k 7 12 0x1ff311fe8dc3c515664dc8d9e3552ce3a40c2d53797c3d1b9890f4742d63a87cc5fe9b28a1d4919ff558eabc3a891a2f1d2f32728aaabfcd60e33d9d446d2544d0e655989d11345d0b40e4a2170343c81c94a92ce5e2467721e366598a444bd077f8933fc3c6ab2f0ca7fc1e3a256aacbd1b988789ff55889274c478d5491a1649cac5791b3c6261ec4190f0b93d1c1b5c654c764a7d))
(k 7 11 0x1ae93c9487b44b528a7f8af26e3a11757d14ffb387fb46aa24ca2c5c39c94fa52d256b854a6c54916911ae931263fd454dad4475264bb44f7072368b8879ec87a1e62097979ec48c2c4365e38c9d91a1d178993126a9688798a528b10e3ab449e8e5a2c5dfefd))
(br 113
(br 111
(k 6 8 0x21e2e85c95111454691b45ddf1d0918291f46d0e46d26af0a721c3d92643d1e364760647421d16ad1278e92798a462ef5)
(k 7 11 0x3dc9dc9d0342c2a5ee938918188e9230397a6445d0b2647b9391d39607111227b88722e731fe8ba16919383951a85a449d935494f585a1e06ad12585849bdc972060fb237ba2e264ad5e29c579ee4ae069910d7ba068b7fbf422d2622c737a826f0b45d166f0f12a68e49499939ee7b1175693293488a3a4d5e2b4fd24649d5a72a8f25152778e58190b51d174f0f556c5d0f1b))
(br 89
(k 7 9 0xf72722245dfb0f1229ba4e2b4918b8ad24a569329143c6c51e4a24c4c94792c2c49c5d2224b231330b4dbdc24f1756897a4f0b25e88c3c7893b030f60f70b92bdd32d70918d93b14748c6d2646c7ea44d78b89526456a1e9d13ad71258da4646df)
(br 129
(k 7 10 0x6fa447bc5d0b21e87236ff21623a997f847c94859fe996b8439256bc2dbe9b08da4a91475324751e11b9aa4a9156845d254855a87bd4246864dc75be49442e2ead24a8f0fe4d92585a644ea2e85b7dae93)
(k 7 11 0x51c9741c3f68e28b79839f421f474cc344960e7e9250914cd1d2626afd7fbdc87a3612544e8e7f9ec899bdee43c13e4af76b9be2b51b43c4c8ad26a92a46263f5fef7099879257bb5c7b896a3c40931494cb2924a9d6bb7d270b)))))
(br 105
(k 7 11 0x21f137e8a597bdc2de779c92d28f31889ee3ec1d84dcbd2310eff2789d3bc1d5e043c6e628ebbc3f91b5153143bfc24e0e3edfe4a8839cce323aff50abd3223af712f13b2383abc1d5364992744d1b43bbc44cee7191d8387721e7210f0d44c4c50f112524a50f0741888d1c97a2283a6f1d3943ba0e9b83b994751f50f394dbfd46b5)
(br 102
(br 107
(k 7 11 0x43d376f856cfc88abcdf7da169320e868398df49cbe1e1be8721e579356fa4e222be4623b0721e3f91f110879db7e0626707266ad0e69913a24c379ce52df85a6c4ec49bfe6648cff1fe91b7e0644c4367e4850f3b20a88a264161b2f0ef939be8190f2324696bfdf6a30912755a5190f45c1ed3b2322e9bc0dbeb3)
(k 7 12 0x1ee8590f7da2ead22e53ca745e46fd0f58b856c5cfb4387d12643a454f1b2467f9263fe563fc9b11b9ba4c272aaa8f1b498937fbed4e48d05123113fc4d921569078ec0c3fd2956c2d463dc87a7487a36911ee46d224450f1de7ba4e674e94e1fc2b66e8b37c8c87a0626f0526f3b1059b9057dd1e369323625e564ec45a6f1b378a19df1b49c5d66df))
(k 6 9 0x4d8f7598ff28d5ee30ff718931fee3579035190f2071d0f74da46475261fe2ea5033d1e3626e061ee1e46c9313b278bbd566df))))))
(br 93
(br 139
(br 111
(br 67
(k 6 10 0x11f0a9c2e3ea1a0c13d4e51256d0e462a50b41b5c20e8620e1641d1f106d77eb2c4c64e25492a8a9ca2686e3)
(k 7 12 0x8b1cca19ae8314335d1612248cf2ad1236ba2423f23599c66ba54fe0b3a59e4989ae953b92124e6ba045793350daef138d06631de5992771865d4d3338cb397891b5ccb1ae13e6691a0c8da46b39084f542cb28263b5ca0acce3829bca1898a7b0f779663f50b0cf436585d10750912c73c5ae93))
(br 101
(k 7 13 0x18c9325c6b98a07998a9cd769a1c214308853f5032915a485394b4fb1fb0344b1ce343c7c6b850d166324d8f0f0fd314719f61cc8738e62d353843bece344c819527e90338d8b4f6393318a549a72124285a26878fd999314848169ca454a1621c99a2d8a7eb1dae6f1f634c568fbb0c844690731a86523ec3ecde43b4e36af)
(br 86
(k 7 12 0x10eb30c6a710e494de42d2710f433fbec3ca421e54222c24448e8721319fc929fa979bca1922876380f3253fd0c195224b512fd78b5c24e7f4bd4e14f2f3781bca797c9c1e4893fd0d0ee30f244d2f25e735094144497a84a0c863625c97a366f7185d24a1cc631be5a9106ba772131892c84de890de35d3b31a3a929e5e2ef)
(k 7 10 0x599bc1fcaf83b4c509021bd8e4a52d20669ce437ccde2d712f335137892e27a95698d310659bc52658cb33351337bbc1f683a1d4e102414dea7719434bdae21c7f1bc1acfe37a84498fb3f4de8924e7ea9d8e1cc810dee311218cee53c6dde85))))
(br 67
(br 111
(br 133
(k 6 9 0x4c478907431e24a4f141c7ca2c1c6391f84877136c798b2c94a4e0ee5720e120ca83a0c9b24e92a24224ba429de8afb0611068194844a4d8ed7)
(k 7 11 0xfb1f71b071cc51f8d84d95293212a32228db8c9fa363c5ae38e4e50e12637dcbc286a710746b2ca1a6e3611d1b0a94492b1f71cec46e6246e86659c61e263cc5436b8830832bdfa84b8c4c61ef18f896c9c2394e41d0d11065a190226a9ca7aa29748548c15f6234fd2a4a18a2a34a97da2c7e945549dc548b25463e28b5f49df629e866b98e0f23))
(br 107
(k 7 10 0x7dcbca324a90a5e3f5038fb2c2b5253c8fb22685b2c85bf47d8fda0c1cc21f6cb020e9e8399e16fd40ca48990b21f134586f3f47ea5b0b40e4a53d3f43df6c712524b1f81a1e2b4a0bf43b95b25898919a7253ee0ef1)
(k 7 10 0x539f72f212cb71abc7ea370f2528da5e8f81867673578810fb309032946c22e267dbc5a625aa289218d5aaf23e18d5f3b1f72f71c1c29f2f46d666584d99632cdf2f2471f928599972f19656c7e120fd316131f11b1e262c4cdf2f71817d473f14665c7c5694665c2df6c7)))
(br 133
(br 130
(k 6 8 0x41c1bcf6658fd1fa87b2e52d720e25eb33d8d732cdec718e80a860de838f9277d88306f50d0729090c9526c76b91b24e0edf)
(br 148
(k 7 11 0x25e1f72f69c1c25d463c489a5ea156845a0c44d169783bbc14307136a306f50ab5de50d0732c37a8df6c70fb090a5f33b09bc97c9596116790f2a15688b0bb2f116cd7eb5c2b49b638ee50cfb2b84195a576b89aaaaad2aa7dd8424d5ad7908638ee9326e5e2b49b093989dd46df)
(k 7 10 0x972bbbcd724e6bb7c1edde6fbc4779be424df978d73bd0921e77bec2b5de8b286df2bb1c43d9615af17786f6b8671366b9bdbe32c9b1de2249b97c9477c2415a5777a2c839ae65936df07ec4dae44d2537d964bd25599bd8f3b)))
(br 73
(br 157
(k 6 10 0x20e15af14bbbc83b7c8386f8c25f262309be1e2b845a4a37c4d0743cdf78b5c0decb8789b8190f8387b11285778599370f41dbec7)
(k 7 13 0x37cc720f2143c6fc6c11341e42ef206445253f62683b5cdf7890f40c77c4d8e750ad32caf6b92b24b13778fd32e1e1de6b994a11ae89bc4142ad585de6bc860e41c7dc3c90c6dbf2907dc1cd76f90f1af1363c1412e3bbbcd737de23bc77c24df63831e36ef1befb44c6b9bf0f050b4ec634cfb90c1e5235c7d9aedf0d78991383b1e0b2f))
(br 145
(k 7 12 0x2860ed320e1fdc6a716632c31642a7838a7415c6c702b5113c95f0f53b5c56c929eab338e362b2a731c96b5e1e0a3256be8d2a471c7c939faa111a4b5e263b5e0e47c19d426b88138e8f0782b7c71887b4cfb38d4e2cc335058d9964fd46fb25ee3639133c52910f6390f94b2dae2a27ea4f091964f5661e5af0f23e18e917d8c76bc15be6f)
(k 7 14 0xaf1c6a71e2d710946d4eef21e77b7c445315392241cef4b912c70c781840e12c729e0e29dc67790f6b91b196599af0f6f8c71ae77a5c31e1e7189777a9c77a3687b7e76631136b9c644c90943097789734c4b9a763256999a7218391b43dbf2920e35c4b9dcb3308d33bc819dec78496a3bc49d671b43dbe7509729e0e41da641d8e204c76b880b1dc623f1b38dbf05))))))
(br 99
(br 86
(br 67
(br 72
(k 7 12 0x22e263dcef8da8c7ba062232346ddeb311346e8e8f94756d1f1564e56ca34688dcd428d4b88a372d495de48cb33fbec44d167da3649d438b849e5b1b9792f1be8d2128dbbe76e32068987f9ae363ecdf40e3e1039a9351acb0e66585526292a5a59518e33ec29bbc7f35d1623e77c951b4bc778533f9e432c7dcd481c94aa4dcfb3f995670b)
(br 80
(k 7 12 0x2ca34850fe790553a90b1f72323692c0c92c4d0a113a7a4a6f9f6412127d9be553ca6c2767dce4ce40c8fc2eae48d0ba18ef40cf78d91b10a39c2c379a24cc0e5eb308f9caae424f7a1896c2d176fa3622f3b26c81a4e7287396c2c4b62f1b97b8c1e626819fe1be81cd51a37c89bfd3637c2ce2ef71fe57c4dfa4bc3c8e6df3fe16cb)
(br 76
(k 5 8 0x38e6a22dde3f9742b99438cfb202cb10cc6105360a6e30fb2da6cfe79)
(k 7 15 0x6342cef23413693c4d0b40e4a32e2e46c3fd0df6146fb38c8da6c85b2dbe45cdf0df91beccb90877abc458cb8b89740c7f7d9062245c8fb7c4454337e6afb8091344442d13aed0c50d671708b26e2644dc681c948f898c2dc6df25a4a5214b5be26c3f94e8647c7f92bede27920278996424658f140616df13b42e824e51f7fbed4689))))
(br 139
(k 6 8 0x571bc19a7fa19fa6308998d1e4b91345b8c4688d538485ca96c2d2e0f26311350bf516cb037bf5163346f4780d6851e5426f2367d98cfeb3)
(br 127
(k 7 12 0x4752948c631328da3a948531fe4641d43114df31b34f72868d8de31c4c44922429fa1e4f7468fd2355e1facd286f711a7ec4d16cb103116689330b405ee063428eaa1266261330b1be633ca6c80916848f14d5294c5f63ec85cc5016f891cec6f98c2b8c6fb4486f2764d5557d8cb22c8fbedea6f98d22a3)
(br 133
(k 7 10 0x22cdf345774bc4d8df4b8df3bc7f35d16570977788fa388f3465e25c9b25e6fa8c8b2b865a5c8b0b248a8c35d16b337cec378df4d8794b91620ea1a2cfb262df7888f22c15d366968842a6c8b116599bd43291661bed72267f458cd4d8cb22cb3378571372f24a32c87ace62f70794db34f699)
(k 7 11 0xb309959bbc7bb2c848ea1ee53d0e762cd330307953848c7477ceda2378b316c599e532e30d21473b4490338c57becb614f0314e11aa7aac1cef11a3f9defb9086907f459e49da45661672f13626d66f73353211a7e88d57b2c89866a26fb3fa2c1fd164cacc11b573c93b48a8cdf23)))))
(br 89
(br 133
(br 135
(k 6 9 0x9baecc498b447a86f68a86cb0cdba90a4c5094cc6c2da69cde528b8a4a861234cf71ee8b143aeaa30998bf41ec9b346764bd3250c9942496a62fb3450f11)
(k 7 13 0x43c7c88a36ef13b688d14ccbc4dc4eda31f8d8408c28f28e4a3be2219b1b40d2d6590920b3b1ef131a7274c9111df250d18da4b05197171a677a65234725e3ed0e82a2e4bd1325f274cc04478fb8f83d50aa11ea6f1eb099792747c71cbd32e527634d0e4bc43cdc97b4c6f7e86f658ef282988ee49ec24dcbd32d7))
(br 139
(k 7 10 0x31d0c21c6f8dc9c1c6878db4c3463646e061bc877191b09121e4b277da3c46df67185b3ec719ef1b54843becf738d8a21e87226979bda6990d38796111f32ce54f6bbf48d8de3f526df11e4988710ef740d8a1ee612850f06f4990ed77e8af25e899166f1ee2be8e6ba1da6cb)
(br 145
(br 67
(k 6 11 0x1a74f1f67f3dce31a61c6698fe4d9e4f7111ee7194f87871984a172bf46b9fa3deae43cefa1871c1498bde361951b2023ddae9b97a641fb1f8191f7d8af7b9dea30c57da06cb)
(br 55
(k 6 10 0x202a321e519961fdbe8b1a637ca93bcd3a391b3f905539c685081b2c539c71b978fb38c7ea8469b4493c060a28c69b2e2699)
(k 7 16 0x38c3f9257b9c6470fe7b8b2718fb495367913b8f9be47cef37e3a3bcdf6b9494c42a5331f87994878691fcd78891b37c98c46e246c8795e8f9de3ecff1149419dde3fb7cea19c26cf25197c4d93e7643e521de3163ea324af74c8df4e468c960b471de1e53a3bd3637c23831964f311488651bea323ef74c95c688d76f83fa6c913a868c7d018288fc0cdf1a2b0bdce33bd332f)))
(br 151
(br 67
(k 6 10 0x444f743c4ee22e309ca6da71329e7a9a269888a27394050f4d93943e77031c69c9ee8484c8a9379a739244e5a7c6c7b98a123033dda6cb)
(k 7 12 0x34c4c50147dbe475de34482d3def1b08f26c7d136df136d13a848c94489a31f829475bcd34950129c92bdd1f4cc0c1a73b8193b8f869dac77a3f3b888753949140636e31318da2605d3cb7c8544d0f9d8719de6fc6c4453626e77030853f60665c4cea26e215c64ddbf1b26e92c0c81c4e0a11d43d370323a9d90f3de62809df1b09b81c4d3293))
(k 7 11 0x2230329652e2265c4c4c9c623caf7ba1e484cd29e4e537056fc6c50d4f20a37cddbe335de89816d374db7e06061445bf4719644cca46dea6f87882c6c7ea228dbbc46da66bc4c1ea71a464a9c9471de62c7e22fb13947a9f032528488f1ee9e1f74718b1f8894f8dc3d0f3b)))))
(br 87
(br 101
(k 7 11 0x80bdc46c1cd321e4ddf634c629fa69a9e0e18489ce5c63ec23643073dc8c3163e1ca9792f9cc4c425ca0fb139cc7dc647d0144dee870737a95211a449bc80a1d8a13989a85fa1a248889909bc8769c5c9c89aa5a9cc8e0228c23672cd4be0e344398f6898f8891fa8b1522666a7e9de264d52f4b44a65e18e27397a9131f628e6789a3f391a6914050eff)
(k 7 11 0x47c2d8d6ff41cef10e112d749843a25ff131de47883c8cf60876287b3e95f21d13231de62bfd46fb097a4c46d0e8f9b9ae3f5112431b778a323c7f9ae2652cff45c8b9fe3fd271b07d1adfe23c416966b979ee0e45c2221ae728951bfdf6d30fa8091b28c9da3d0e08f899371be0f3b1056998a54c6d26e3))
(br 84
(br 77
(k 7 13 0x1030d34cc4c9b899899f621c6fbf48519a46dee3dc43b4e5e9998c3c878d39792f499137f87fa6440cff37cfb9ca1c7d9bf2121ef12d81bf313dce4494f705126262413da64ca670ce24d238290e1f66fa1c7d9bf05428a33dd1d11b2d8cb13065519eeff4cc0469a061be40cd34cc7451c8dfe4a499858df43c6fc2d0ed7)
(br 71
(k 7 10 0x34ce32267da36719251ae35cbd0f21e48c6da68723a26e2dc4dae32e1e44d0f7890343c999331320a439331b80a4c438994168e224f54c61e25243b4c936b8719f66fa1ca0a8b0580c2c21e021017b9cca7c0d13122b0891449ea7198d9635c6ba1f311aef123a41ce3a2c052717)
(k 7 10 0xd307d45cde20687cbcf62524cc2d17969170d73ecbda6cb08da641ae6194901828c51ee30cc47ba26d74cb2cee1ae92b2cdf21c718df6b8ff31496b5d971744a4c6f898a649135e5e37cfb262997f8328c301628873fd1d0659c6434c90f011394b5967d8fb43b5cfa1ae6f9397dbfc7d92247c936bcec80a4a35dbe1ff1b4948f9ff397da1d12a3)))
(k 6 9 0xfd3c8cd4ca4c3d84be02794ca6c83932fb07da662e3bc8f09b97a648ec1d26d320e818d743c8790f4c9bc8b9183ccec3ca5ed741d2620449a2c9da02485ae798b8819e4818e6f7335fecb)))))
(br 101
(br 87
(br 127
(br 49
(k 7 13 0xc512a47b4c23d9a4c8f22569ba3f3526f2d0f33d2088da1ec511ed330c442b6de41c9aa65612b6962276b25683a27411fa4f5a7179ca8434ade46cce46d0f12a3ece5a6d112d1a31b44468ce48db7e6a22f4b265111a28bce5a628253a2f3937dfa54a444ca1e47636444df2a65a1ee3de2651cd44c9be8baa67301)
(k 7 12 0x1e46b21e95a027308b509a3292263f64669c5c69a644a8a17e9a6750a94491a4891b20f2344d16116a1346523f4ea34d3212241aa46f922fd106c534e2e6f2468992946923629290fa9954889d1d07699ec8b9177b89140636445016289c93c96a73176989cc4d1f2c7371179ca8445e726fa45fa87))
(br 139
(k 6 10 0x832a67313d7b92b6f98c8d901398469072111f01244c6a910721e362850135d1ec51376f88f26e4adee730aedf5088748bf451d0e2249721cae4f435c1c43a1e72bece6d3)
(k 7 10 0x107152698d34c82c984a146ca4899a6599ea8f053a2e0e1be87ca4ae1fa69c1c9a9fadf71c8c314df1fa9ca36e38f8278c680c7c3ea03137b8c50e350bf60e41c8db7c4e5a68f8fd6fb8e463dc185ca48a028d20e719ee80b1471b4e5e87)))
(br 89
(k 7 12 0x34e2f0318a2526f69c3c629a64990f24e2e1a71742c94c7c629a72f4385498a69cbc98a02a198a7ec5c98c2c85b451ef71ee1ee85a1d0f22e85a066f9b82a616d3216f7116548c240c3e52d707949881246460af230658786f1de3693276418ee116d72569da376d3792717548538af2313b478cd35d3b3793b35cae49c5dfadf)
(br 90
(br 111
(k 7 10 0x20c3fdf69329c40a3c3dccd4b91e20c8ba07014388f25a81a1da21ee8b93243cc44050e4cbfcef0b13243843cc616202f721dfe217291d4876891b40c97c3c8d9318890e51898c75eeff31a6c404ee4b89b9087d9dc9726c46dfe8ba3d9a45c4bcac478ff98c7449a76475fe8bc05ee42cff1ff1d2767fc0546a9)
(k 7 10 0x97a4d1754a16126a924266c2e1e9708743d3613b4a5270f0734994f43e424c50f1769a9c38d268b9361cb2f26f0f8584d98d3b2571753850a626f1030113685b950e4750f21e80cbc44e028745c4c61e72c2d1ef720623b37699031eb0f89877236670ea4750280d5d464dc80aa59a2630f25a9ac044d60298a6f1d7b90f33431bdd4e34c69a069c9d4699ee47e068303bc2e367bc050eff))
(br 86
(br 127
(k 7 11 0x7e9cd0f3dc4281de6b1b45d22df1a29b063668fd07931d0ce63363618c6781846cc643a4485262809e5be2442151a9ab45eea714e43d036b91b37d033dd1a087989ae7910a3ca853621c9eb7c3c90e6bc446f86fa1e630df176b8591550e912266f90ea17ea2c165162461246df6475113edae475bea3)
(br 111
(k 6 11 0x11d4860e12132cee1e9345c43d1745942425171470b68ca46691a42c8ba352610b989e4a14dc6c4b90746d2342d1737891a3efd4b4f746cf522e85cc48ba468594268c250ee3)
(k 7 12 0x10b45c1fb1b9da2e85abe6f0e6345472f47c26cde23e8742dee42c32a4e1e1ee87c2ca108d7bb46524ed0b23af72171722e85c7dc69722e3ec3f59b078d91f10f2f1fb178186f2368fa1c40d434dcbc7ec5dee0fb32ced1711749c6c4da6245da32987a9c3c8459bc7ba06874888ba1e8b28652d7)))
(k 7 12 0x2362661eff10f8588ea65fe2029098c87a7290a026f202838bbdc8588ea648ec150b7ba1e10f20303459537b9a66f8ba5c379219489740892a530b21e4f6071747869c3c98c0c1473547532f77fb5c404d77fa066991723aff7b831902ff8790135c8b9ff031aef71fe49c3c40dae04849bcf4c73b39a4e1ed33c8f735c8f1ae1cd270f45882bdc93153819a649c5d2ea7)))))
(br 98
(br 107
(k 7 11 0xf17e9e47ea2c4cbecaf132252fd1257ba66161fe7b1fe9923e069b2268584ec3c9393b1721643d36a914f254c847abe2223caf8390f27695c5c8babdfad3078a1c225e293898f18192f4452927457bc5f61f489a46993edfea3)
(k 7 11 0x518a39292788d1c8dc74889494c53d7ec3c519171469ca1dee24cff276498fb7fa8d5ee31de7f92b46c87cec4de77175391b3fd11256f15791d3dcff11159bbc27b11778309431d83abcf61deb31fe77a3a41a0e9708dc3d0e236ef43d260f2650ff1b27495a3a818ba9d3241c0b38dabe8e7524a3fe2283126265117fc7446d0e49a170f478e315e8ec1c47a728ebdc44d11a39118ebbc889068ebfd46d3))
(br 102
(br 107
(k 6 8 0x9d06349a2ef122e4053a24d1778bec4a5173c55a4dc8bbc6220df134bc45c2c9ea529cc5dfa22f03094cacef3dc8dbeb3)
(br 111
(k 7 12 0x2247931bec1fe94a0c419363bc06164d47fcfc9b9117fcb5f6a312f0a74589d41c8c80a22ff1de937dabc43e56212631d5057d895a02f729e361313f8af2706554a4e77d1c95bdc7e9dea724e8d947779f64ee3e204850ae8b1fe6e6f9192143d0307bbbcea1dc9b8292f51cc71b4988b1527ec0c24e862b5df1b0ee3fcae2eb3)
(k 5 8 0x24e7bc4d0b43c45d2245c7978ab44dac25191d4287da2e9156c6c8d898c8d0945e1efd)))
(br 90
(br 105
(k 7 12 0x1fea313222685a8e4a83bdc839de46c72c1c989a245c45fe3bd6609cc4d073e8e520df6ff3bd46871f610ed1838d11de7fa25460e331a8443acd32af22e41d1b43a9c4760e3bd0f41cba3fc3dc1e262368e90220419df69b98e2225a814a60eff5191d2168ec9485c1dee3fd071294b60e2cc813ad1c44dfe83ce446d117f90b2a48183b94988fb838a918ca12063641caccdd3188c3d0e8f)
(k 6 9 0x5395e898754ad0114542c6d077b946e309b18d175990e38c9b1278bacdee44481c7449e770113b80c2d46df))
(k 7 11 0x93c5d0f07da1e4eaf11b97823cc7278ba16f710e09197a1e998b888a370f10f1757842d1f2f7bb4c8d9ee1d47d89147637053f8f74da4e20a6f1ee3ee4e639184960b0314782c6cf749825bdc46e0a46d2b7bc9e2edf))))))))))
(br 127
(br 88
(br 101
(br 104
(br 79
(br 105
(k 5 8 0x82aa539222fb23e8688bce622eb07d1d672fd10e47e2e1e51f22e43cc5f715086ced06415f727)
(k 7 10 0x50cfb03bc8c8fd8dc6fd1060fa1ad0f2320d5f272aea19fa98817692264fd98bd5061d5052bc4e4ea82a2dc70f045c55191654160e5bd5efd919194144ec5d2612a3ac643a91788a0b0f0754ae322bc3aa0a8b91bf5c6df1274c5393a88bb8c43a2f450eb3949e3245c57ce5278888fabc430754593549cf28324e2aeb))
(br 86
(k 6 9 0x1ee7187f5588b22efd13a45c6526df08b0e645cd5ee40e222aa750f798a544c5ee44dbf357e8671e448dd67da2e2a871261574311543957033f89506fc666a246878a9e49492343a3516a7)
(br 65
(k 7 11 0xeb06798a730322e93b4c05745d1e1e40c4ec3e2e0ab81a16671e48190e9d93a3c22f318791d4c60651535174a3a4f0d1171520e9390f1175afc9da2e4e4fd9188793a5649d2b7190f22f1510f27256fdb988ccec87a727ec8c87a731721f2b37abc43e62829274ad2922e87cc5ea4ac24f353a96b314e452ec2a1a732986943145a19c498a56fd12b37ce632f7)
(br 58
(br 85
(k 6 9 0x1394e91d4c5eb0316a25698c0cfe1c681c44f5206556568bbf53adf34c11ee39c9391c7273b8d3475398ba56af)
(br 87
(k 7 11 0x4d9fa8b10d4551d3f9154d935505fb7307d1dd364788f4595434e8e34cfd838fd3b89cc4dee7b0ee1dcf6458d32a67ea2a445199a9567287105475198d873879354644cb4e2a0ef35257417e8d31a64dc344dc644dbf6726f)
(k 7 9 0x1fa40d15759ee8b0eb34d03338eb11198a73034388b2069b99c7720638e72876f87740d0f0c2399be436072b21b397ba6c0fe7bd4e728e845d0445cc498c3c98c741fc8b8aa3b398192712737d3a4588b37ce43c8e64e94345c3dc68f)))
(br 51
(k 7 11 0x46429c8f9ac5c48e6a88a930507d38a232908aa3681cc6ea88c741033da354e236879ef29415160fdae9453637d0311b1b0ff27558f749cac9a9fa38cd31ec93456521c637a3caf9a637a4e2e11681d953524651da7152ca9abf49b87d69c450e22b0311b230afb2a6a1b5fa256228eb8d5739)
(k 7 11 0x4a9cc7b0e6264f6a70ae0a1cacf637cd5ee4ad0353a6c7191d81a3c2067b539031cd1e2628ca2215cf729e6b3b41438d4e379152bca5161fc37c6f538fe8d0ae50d0d444fd4154e8b0713f5397ba4e561314e6062bdc68f20e294ee2b92911ae353a2c26e8b758a8bd63669a4e3a59))))))
(br 129
(br 79
(br 139
(k 7 10 0x7d2221ac839a9e43a8574eb1907938cd4fd2db0455e6a06b6fcd6324d5fa4d622505395253d0d62dd4c35c7d38d760a9d082d4d06d31fa13982a8b378ca621547aa2b3123269a873d8e874d2c9ec8e6a8b)
(br 130
(k 6 9 0x4ad1f2229c9374ad1fa09f44f64695836c65239ba2cae85116cee1a64e4543fc9d1f48d0e3d5ae990555485b3c8c12a4ce0a22ad44fe2728895516a70a8cdc6bcf64650e3a1b4439d26bc8e32df)
(k 7 12 0x911fc8a9314e63a8891d456827d131919354c52ba3874c650d4548ae0e6e8b1237e94109b3c85747cd6324e5315062a8894735e3adf07ec56824c62207ecd5113c96c3c9fd4e4544f6e2a7c8d164551913d8cc8dbe871194c52b47e8e3f66e0aa7a9fd4e06db288723e6b190db1526e95c4453c75beab23a3042691e335313ccd6222ba276af0f475ea50d1f3d62a99)))
(br 85
(k 7 12 0xa10f73f522bf15223af748a3c56874c651b47e8e256728711a4e92213a48d1c7b911415c73943866aa49aa3a9147c5c26c915f8a92451e99074cd5314e483439394751eb507f5688d204953387aa042a936545fa9548a9c4666a988fd23d2322223e32464fd74cd53148891bf47ecc421cdb195687ea448c891275fa6d122a99c9113f6562a4a1a04989ea40a3e3adf)
(br 67
(br 107
(k 6 9 0x6d8ca2a88cdc8f874c66473d22286a2a48e0b390957acc489a2e19d17409133691347cf62ae7737c7aa964735)
(br 156
(k 6 10 0x911fa89a6c919353f50d147052890d3ea2e7724e9e8913b8df2d632155c62454e16c7f19cd34da5453d472e282867c1cde328b88aa0b4f8d882cde468b)
(k 7 11 0x11f2829ac649ac351524e9bc448a88b8c9378889ec640aa8b8a88b7acc43b9433dc5545a2a1ddea44d317ecd6e2ad1113f95a339351d66f19c1d8a23e9dd4625e9a86d98a6c9a91e29c9945cee4aa44b60b6339a69514e6d3d8a0a2228e0b2713250d6a8bcd428a2e3692b314182394286cd48c8fd34e2a88cc51747)))
(br 61
(k 6 11 0x8ec4c3e96a1b4794cb5c0db473392b6bb7c7a8df22e6a16a7722cea474f749cd7828c13dcd722c22e3a939dc1949d9391d7baa5328f22a7a90f35d1d08b139a4a54ce474b26b96c8cb7c6bbd60aa7)
(br 55
(br 130
(k 6 10 0x47546df12b45936bf21e8ea724e52fb591f09ba2cea41d1cf7a9a3ca88fd4e5372c9494752b4e4cea707f5395348d36d7)
(br 139
(k 6 9 0x1354748ea0c454f59a87ba3632505faa722a8c9fa08b9cc649caa63a116bdae7471ef4f57c7ad5e6a8f)
(k 7 11 0x4f44754b39047a96323d63b4106d1dd36479372375348d173515d37e6ea49192a691a6e621befd9c9491464d8da1bf5745cc4479bf398e8abcc48f17e7491f4f13622d1eb52a64dd47478f74dd4751b7e6a28c7ea3c7aa3a8a8777ea6c23c9b8c8df3d63b5fa09d4139bcc348dbd66a3d4a32d4a39ee8b1366d0f7328d75a9497aaa63a99)))
(k 7 11 0x135504b511d47b7c8c8df23e6a8ea2c1fd36478a326c4d9028f5a9be37c4763255c8c9eb479a94728f0f98a6e8f459d41cc8d11d4d61e48cce8b539193f5154e48ab5c2567b110d21d4aa6bcd4458989c53954c751f1711e2fc45a3cea11d54afc8f419354351d08f9a8a98ebd5ae99))))))
(br 139
(br 105
(k 6 10 0x4151510530a4e8a88b13b33956959c9ae871164992d43d2771afc1ad1f43d474aabc414e24152a1e51f5690d1071f8c83ca8315414a593d9c89e9e62b117d882aa49a94a4347d82ce5c69f)
(br 84
(br 73
(k 6 10 0x8f25671a868d89d46ca7286d7399170f14e2751eeb2724c51987a3a52c98a930f475ea3d54ef70ce6b88ca051e4e47aa0b0f1ea22e7b1d35ce223b530e98ea1e6bd2ceedf)
(k 7 11 0x730ce718e6a710f71a3c44d2338cce8b1ee758731ea9d3dd7e6ba0c539162bc23b2d4e5ee8b8984794e9135ce612d9d88ba9bdc388fb7aabd066f0f7898af3989da4e3a696af276f7418831dcdf71aac40935414fd2951622c4e94a7aabc4153aeb41882a2c22e6a7a93982b7c82badc69f))
(br 126
(k 7 12 0x3acd48d8ab0cd33a4d2b7b87aa4e1e2ac50e1e936fa041ce3613a9387848a0c43956730734ea4dee08755a75be22a830ee41855d0d5339cac3786f4194748d43107532d8ab0ae7bd4ce73943d5e9521e9191a48c752b4aa44d23438831ef1348cde3a4538de244ad5fbdca19222854356b7c5f93953939a1c3d268b09320e1e48c939ea83578aea324d6c25be8323135a1a4dbe9f)
(br 70
(k 7 10 0x26aa2abd0f272f70738d8ab9392b475ee26a938789488cc3cd79aa4dbe81073478515d66749850e4e3d62a830e641cac44d23338ea1bd073943d5e9521e578e32b489a4739438831ef1348ce3379394551b1eaf72330f0ad7b94387afc4e66e8790f3b889cd51937b7d268b)
(br 56
(br 154
(k 7 10 0x49c3cf722691abc1ae9d558b54786bb7d2681113558672527349833ce50f35c6b9cd1e4ac3ee8689ce50f57a5437d2338cde0aaad1ee87afc1dd5a33b7d268b0c17583ca4c29926155c69d6f8e31c6eb2461a48748dc6df4584ea0d5e9f)
(k 6 9 0x811028f102930f5415268b1d614545b8dbe9f0df96905a2a7224e1e95105455be13d71a7c8ea4e1e20b710ce93252812224554594a563612a40d149cc15ef4328a23d022ac94abc8f4a857a0d3f27))
(br 140
(br 42
(k 7 10 0x4982766a8f71b7c71926eb0ee43c74c9d4e3dd2713571926df47a041ce4e6f87324dd6048bad0e3990547ce5c61cc9caea9387a54568eb22671b7e5a54c2b5bf452874b7b89e9bf431bee38786fa4c9aab4a720a1bd139aa5471a3e728b)
(k 6 9 0x3d5434988f27c39a4dc70f03cc8ce34f8e347b7c3054e47887a4d2a11fabc8c4eb8d534fbac245024a9130e75337bdc54c56d14918a523ea739758a550ca1b8e1e25493226a99bdee8b))
(k 5 7 0x2228eaac2ac56a1e46445c643c43956ad39a54416469f)))))))
(br 134
(br 125
(k 6 9 0x8b07d93a7c27da6d724e439ae09369b5ec2650669fe6a26e7f2a55e12337698a328f61105519a73993894ce61e7722a2a50b0919bb4e5a1dc914e482a7e4f07)
(br 90
(k 7 13 0x2a52b1468b24e43dc67b9dc34c54dfd2722c77879394ac8b28e9c9dd062563bbddae1ee8b0997b9dceb5d10749c87043ce5167575c449ca4e3dc4e4ef2741866bddae4e61e21e2bca795baca9a56f7c3cd41de72938a91379ca2dd64c54506d4c8e266d45ef1d)
(br 83
(k 6 10 0x48a2aaf1472723248e0a13994a54a888b9cc15c70f25654c464e387a2c4a52b2b2c915255220f32721e9311654b8d3eeb1c625505958931be1e0ab399c695488a9cadaef7)
(k 7 10 0x3dd2921d150d3968d39ca1e1c53928f11758389fb657b9d44dd2b9ca1e4a49ccadef050ea8a8eb3dc8315f0f35d2a10eeb49e220e33bc3c4397e958ee4fc9c4ae721dd2b94bde0a15239c3c3f8e651c9c1cceee31533f95221d164fbac1163b9d4d782bded699))))
(br 149
(br 79
(k 6 11 0x4751147ce33f4f152c7ea0a888e34588338d322730553c3c15307a09114154eeb04e8f29941c9c4751914e83bf64621efd4744c86755c44a1c65c6df)
(br 84
(k 7 12 0x11313194a4c5aaac879ee0af0f3ac949faf74184cbdd563dd16bf09d933354a505ae8fd4750516438e4e7bd0d1f2261bd06e9a0abc458e93d93655b7c8ca3a8289c99c599491943c7a92b29415faa70993990f48d363dcdf55853c651d43d26d7)
(br 111
(k 5 7 0x37abc1ce228ca9c3788c9bd5e75222990e38888899dfaab)
(k 7 11 0xf13f4a18f52baf149ca50515648c2227f4ca4e1e2ac7aa0a937bb5c575d64a505116fd7b8ab9389d09b94ad4499ee8b78afc9d93b1e275459295a9293d5114c8fd20b391d6554e98790523f197bd747e8fda091947cf744d2394bc4de3f499106b555abc938938e74347e325754b1ef3949e0a35dea09348d434595e3fca5e249c7ba1e57ca4ab0ce2cc15faa7))))
(br 79
(br 111
(k 6 11 0x22a8c91982a4c0aa49e62711de22262710f2ad8a90b50e3a42c3a8aa8f10e798ca8c9ba3a2872d4e63250e1ee31ea43dfa60c40aac3aa663a3eca0cf62a4e4798c89e9f7514e43cc660b23)
(k 7 12 0x2bcd33ac579a6ab1d7050578c91943d1514338e1f4719a48de28acdcea26f238289bc651520a8ac8d0e8b24e8aa3e43dc6222eb1472774835ca169cdd1f78885cb52728671c3dea9920a1eb2338e1e4648ca7b0524c43e32e375a9c28d0f7a8519a7278282b47796b4c9cbac4cc3e2222c3fabcd323c569e62afb))
(br 107
(k 6 9 0x3c469c5487bd45a9be4c91e5188120c8f5593c6fa328988dbd5329dd4c91a263ecdf9491316a7dc6d5621e8dbd53277)
(k 7 11 0x3d4fd116539f71514e6f88f0a528ba517190fb3b9162328b9d9154c8fb37d56414859dc8ca2d074711382a2a22cdf11ea78cce4155165396a2369348d136f847ad447b7d560ee41995331d1f62651e1fb291bf0512241a66ce29c7189ba328f4c526df26478becee44c899c68f12346d322466f7ecc43f6624e6323f49978d0c53bed170f))))))))
(br 95
(br 105
(br 126
(k 7 11 0x10b4ccc43e9164c5330309f9984ccea7b45c3422c4a8fb4143a5225498c55320d6454faaad043d8d686cd4eaef0569ac7d435168dc5c4c506878889323dd2d0b4fb442ae83c8d164d5a247c3acb62245d1b20e9b9ae8247d0d94843d3348d172912344d1648c7b68a1e62e5)
(br 96
(k 5 9 0x8fbac45c5c475c70304d90345d5e1e45c8b489ae2aeeb4fc3449e8a556222669f8684da7e2aef)
(k 7 11 0x9327c4f89f68a06455de9922e3bc4aa6af14cc6c5a8b58688b7788b21a8f89f98ad5ca1ca9327c870ea97689170ef8a9171d66a20629cc5ca8b569032aa98bbc4c5161d498a3e4c51faa9a41dc9b989e53f351557787d4fb4533111155162e454831331d688a2c65110fa56894ccd41aac54939558ac750d7795122a8295b4128245c8b96c45cb07)))
(br 113
(br 126
(k 7 14 0x10b43c9f12e2bc29e1e7b9cc970f655c9d2a15694a5499a1e7bc15532b1323a84c85b3dcad0b15eab4ac3499893cad5eef06b0de7b1eeab9982e6530f49cab22286cad4ee50994b8a73986741926222995061629c47d043962229e6a0da5492b4a9ca91a099d57030a1c3e568686721b0f172f726613e67879ee4f12372a1a959ceba3dd33094cc5ca86c3d0b4b8f721b3325298c3d52395190ab33cae068b)
(br 136
(k 7 10 0x12b45bac3951a45c39cd4e52accc465162175d95855e6aaea2e2e26295cd48bd0dcb0f0c1274859de1a15f35555de43453933554a855c5c558f6a772c9c266a2217353c819d3e994e82ac933490e4ace73560895a55052aea1a162a85547cd5164c43990f3512622d564c50ec108b989c445a3dcb03)
(k 6 9 0xeb1530f21b2723a49c0c1cc475de476061ce2e4750b45d0deaad08d1c68623b03047cc4e2e53bdea21f1724eef21e10f0f9a8ab8ec0e324750f2448b90e77b961ac1)))
(br 117
(br 129
(k 7 12 0x4744cd4108b1e54f1905545c7686ad0e54d61a2d453b963a233515060ac121a2668b23e7a47420c99344a7a5c3c52d0e55a76e59889a89998c3c5453222d571d27629d56e5a1a5711141a288f9a93311f358693525698b9622232a09ad3328633a9e0ae9)
(br 57
(k 7 11 0xa78c919608b5286a7888a72d5d29f20a88911266c1948e9549073a51118274c153f2b0ba4cc8f8892b29cb51365493346a2dd24ac9f60c345045d1c60e267315055a41c5a94f1d20e46c358210e83a8699a2c4d92921ce2b51331ed36a78887ba36aea2c88a52b5122a725641d3745ccdd2e511d1747183843a3c39686999ee22d1)
(br 65
(k 7 11 0x4acef394127b3c55a250505475ca24e94c551924f1d7793342ca4929416c27b1748ea9222e529986c1c2d4f62d48b47a8620a9f9589f5748a89d93d9c3dcada22344f96a717288d04e92e994f9170b869151554e9cb2777c448e88b222b54f8b52a6562745aa7c8b26a1f465a2aa61a16a711168d23aa9729292328ea5345072ca61a3963b3325272c9ddee9)
(br 41
(k 7 9 0x2391a4dd4c45522454ea8b08b8888aa2e3ad107110e8d0ea22b3382a6ea60f7a19119a9849715a88a0f1545b94252af1ca973d91b13294c55164551d30445ab493ba64618274c3422d331d23a72ca666ef)
(k 7 11 0x8aa2c4f94e4d86145b04539524d8a945ba443511454f13a87d1d53e55894bbc1c6575124e4360e958d1185de753d83da9c74bdc788990e3054a62b074590543453916ad08772872c150dae8ab93b0429e4e54ba64643)))))
(br 85
(k 7 11 0x1267721ca7132265222653a264a760874a23314ad1d46d1703058cd6fd9186b24e36af22e1cc9b72872ba49954b5c8b9ca8989b81854cad1711d47a63032266ba62e58d90d5144751620d22948a922d1b40d1f35039a34a98eb95d22630b47d1323e89c5c4d6622a5d32b13e4a8eb0d2624c64689b95faf7)
(br 129
(k 7 12 0x7498238d0cfd1ac4658274a233b1ee97cac74a2243911475330b0ad395134adef1b1ae888504ea677e8465ae8f7491d0b54f90d45511728b521a8c833d5e2a6f6bcec2774137c146b9ca876088aa228e99c3c8f533b5c86a0a46e3af74ca6c23a77ab88ab048ca46fd3a4aeaaf11338a78d83d4569331d98c6c86ba5ee8b)
(k 6 8 0x25c5791b339f44bc3421afd95bdc778e925e66474d78da1e46c959ec7e9d29f7b883a368b12920e97a65de971fa9a894ba494bf61a68bdd270b))))))
(br 105
(br 96
(k 7 10 0xef20635c45a5c48aadde3bcd73ed3ead0d63d8e345a2e4348bc15f61d6ef0f6d720afb4fa54989ae2228ca3ae335e062d4911f69f2664a56a4444a90f4ccef29415f6d78689ac4445c544ba44ad232888678aa7c253338683ea1d298ab5dde9b)
(br 90
(k 7 13 0x3ec8dbbc35d3e4d8ef35e371d0e5508d74d86bbbce58d9191aea907d1423ea1c3eb5e2a4d4a98ebbc4d9421c5aee503ec75293b8ef3ed134a50e1c47d6bc3672a31de474d78686bc75ca35c8c8938ebbc6bc3435e3ae5518ef3449ca3b0d050a663ae557c1c4f89f3e89d24c35e7647d314f5329f1f621cd7869de4c49db5dcaa3418fb40c6bc34d114613e33cc4d74cbbc4761a21e624dd316bb953711)
(br 81
(k 7 8 0x10e7535c770873e87bce5073aa2c454ea1d4873e8d71d449ca666273152730d10f117d8fd4e43abc40fb9c9d50f1545bbc839de3bc3bc7c8fc1e823f40ff0d3ace51646c89ce41d6730d141838759cc55f6e5)
(k 7 12 0x8b117031474e4d77dbbc2755e20d2ed113986845c55de24c976884589d49ce5ca4550521a8abbc415154bb44a0a1a8e84ed04275f645ce60ae53dc1c0e34dd4f33a2e0622c7d245de22c48aae2e43c82a0da221b292ac4da1c45e72af1298ba5dcafd1de11ad11ca9107777a2d561c67dcd51508acc5170314a22f113f66a22e2aef1113f66a52894a72718ab443892f9d9164c51f45d297eb952ead))))
(br 107
(br 96
(br 81
(k 6 9 0x770eefb27c46e3282905748754144d5033b26a717a92314e3ea0537030a70f7438d92346d364143891a13d37157db941ac9b1327b818a726422a7da4932878d894c55f6ef)
(k 7 12 0xdf1befb22e50dbe1b54f030f78689aa3af737d3e77894ad48da1e990b6338e73372898bd4ef077ca62ae521f0d237057d90d1b49182d4df36c46625450f9aa1c4d622868f58ea648d9358ca1a396224c5413962b3b22a8ea362468da3af73d53223616e86339b54e0db196fc16069b))
(k 7 11 0xff07056a5df614f113a606931ca395ee2328aa7dbe50d0d3bce54baac25a99c442b4ab157d83fbee1a0ee8c9f4a737e060754a505a190d0eb152732346cfefb7288ca2a89d2cab10e55c6c4e61a4a472ce443c6e2a88beddea3042d3ead44446606df4983fc34465be8dc0c21c998d80e2879fc550d7daa4819f6264a72323ee2a878dbbd46434519be85a7c3d6366faa556cd))
(br 111
(br 104
(br 85
(k 7 12 0x1332328e919476168dd0c8da3a88a872b27256919446568ec0c4e6328ea168d9379991b23214e3aeba188cd0c8ccdca1c76068f2228e8458e7438c93f8d8b511a8b9191d8188e9fa6750e56a7059e873927e45ab457a7e2a12f3324e22fb20a1fb2b1fa9f0714f9654d4ce173353ace6323ed3115533cac9f0eb3988895d453f27ea28759ca2c23ceaaf13910238cfd2747ad63ae3)
(k 7 11 0x8aa22256328ea0a8b15a9b0fe4d839cae2224c9f13f111261b67643ce49d90ead8cbac82a3a0439666aaa9e48b8885acc43d9165a9644f9168f8cb8c95a3a41c9b2571124649c65d64444d9d44e62a88a7df60759cc4d0509b9c92b7ea4f11048d3b9ace4ea26a75414358e73b4f88b95c64759164dc75c6af))
(br 102
(k 7 12 0xad2848f2228171aac50e6a858a741d2b75815645a846b9183ec4656fd07547a560f34310ea1a9c3ca3e6b1971a7c4651d518f54644d632e355824e32eb23aa31354ae32e353aa43b9194751e28f19475c626b194747ea368aa228e82b547a1cd51d8ca3d564551d20a8ed444d66e95c44287354aeea8e86b1f4499574336c654f03)
(k 6 9 0x88abc23e16465d63ec4654eeb23a88aae569f01ea8ea05c68f55c5c1b44fa568ea0536454408814d5231908d206871d478a1c15114541b6631d22a9a88ea05565051521e71a87354391d82c654f03)))
(br 113
(br 96
(br 83
(k 7 10 0xaac451d1434bc4aa461a9b11623ab58685521e50e3ab53d606257454d486a6d2b19095869413d487cd606fd21a4ac7aa8a40c55c9eca918c9031572788bbc4a5fa4c5298689a927aa95481a6693a4449d333c843c0d2736cc62226e3ae5)
(k 7 12 0x39440d168ba1c4651d81840a5dca9b1ea8e87145a1a07e9d4d23f5192acd49abd47a96b1d818eb49dde3f50d1328ba4e99c443a91b1d72a3c4a63249887922958694512efd4cd2726a88a1b397784cceeab3ec8b21a9485588a5496a1a8890d948718ea6dcaaf))
(br 102
(br 85
(k 7 10 0x772a61a2a633390a31169f15a972bc8f15e538d122d1e29c99b4445a3d3e559a823e6a3451b330a723e6b0382c4445845c8d1f9a95226b1128253c660629c7586819c95c65238288f3aa2c8293f3aa5c828aa20c8f3aabda2fd)
(k 7 11 0x21ea98295a3ed472f0a386a33391454e5d622eeb82a1b070a53d881c143ccd4aa21ed10f63394645c0d1b111de3450d3bc93a33033d8731264c96c154b62a5ea7b959291299fa57191ee9fc8d16fd1521170d3bd461167dc360e08b38c3493b462207520dde1d5a248d194fcec39835a653e41882b45272b21a8ca4695a2dfaaf))
(k 6 9 0x828828979accd0345c443952efd082c0e22117115690520a8b7e8eb5aa9c435054760e88843cd5faaf)))
(k 7 11 0x5324e2b1b0a63bd264192986a3a1061c527398cc1c4d87b2ac52c973d957432984cd568f256779ed062569b4649fbbd271106541dca3954e41d1920e23e32934a8394ca3ed25394a5110a751c65de254ef14341cfb82a7c3ee4648d298692b888718eb9536c1)))))))
(br 85
(br 142
(br 111
(br 99
(k 5 8 0x99c14cd09ba1846d0c5691a54b5e4648d96135419fc9b21299a3446aa656e9)
(br 104
(k 6 8 0x4ad6746bd4e315acb13249d8305040d0d1e24e7f0714cabc49cea3892740ad44088ca72754895546ae5c6cd)
(k 7 12 0x45c7bc344352b7b8a52828574aa4435ee102f78193e28c20e86e91639593181bdd52cb19646606119a1a9e1a27c23e329586594e4d91e6d98c0c24d364ad964ae06205c70d7b88ba042e48da1a469f74b042b5d2445c6234918c8a711a40ae4ad958cb11e45902e38b935048d0e6b1915a7b9194d54353cae0607ba0c545c68f40ad4a89224ad02b986874bdc8f1062d572d71438ba061ee8395b2d52cd)))
(br 101
(br 104
(k 7 10 0xa1c5e7a152c7469351533d4e5313bc6c2448d6384c91b315fc0c50551828468ea9115e995fc9c69866a9e060fe2655ecd93b8c2723d6aec78984898e50d5e995f88195e2448d63857a6433a464e7510347ad59af1)
(br 139
(k 7 10 0x11531c3068727049afd05a1c6c48a829894760c0c6381cd0254d0e36e91025351b549a611a629414c55269d5c54ce6264d4408a723d2250cf447c8f609433908fabcc606f721260856e4e810ef397b9a6e3)
(br 99
(k 7 13 0x1131d31b48c294a9314a17b9d32b1462bd7e4d59a11241c0d0b46c4d69f132c620c932a26295303a6cadee0ca28691a27353a8cd62cb44d626f718a548851d6929ac6dd299066bdc66c6ec626acd236e9a189ab345fbd40a546ce63e284a899b4d95bde063a646a70a1335d309)
(k 7 11 0xa334c1dd5e69a4e9929c78a124264f2b1d249c69a367735c5059af74c88dbdd6a16b271af1b2a226c711dc834c96af795aa484884cdd272a44dd275aa127716a84cadef0d1094f87a9c6995f957424ce264b50c14c96af510993b8cee2d4849325aa3c8499c5aaa426d8221552848a93349b0b616c6b36952914cafdee41433aa2939e2cd0469026749d2260afc8f8b39034d95949141b39034d93bdd4f03))))
(br 116
(br 99
(k 7 12 0x1330a924e5677d8c9aa5a26552234e51d67219a54afc2159aa7b189b224c10be66a64a910a3aa84b74329e13284c7c4ca6684a82bf282ef236a7b184da86779d496a66c50ef50c8d5098ae5a6949061a0a033526a77855236849d49c8eae5a1a8480b143091a292a099532a9bcc8c8b84ca24a126e9e11b9ad14a18a12a69f2d08d1d543390a14693613246cd5522228962ccef313)
(k 7 10 0x9b11277952c5099a130b4b8ef5182148153d0c1c66a469df13236396670b45845b94505028522e2143de828145a9552d715e22e66096d055335282e52124cd5286c2dee1436ba2c7bcac6288b54b944698a045469cd531702a6b67324e2e1cd4eef8d8c113246b34a71161dd32a91334299a405530d11a2158a13740d0552e50ee53bbdd6bf))
(br 96
(br 113
(k 7 10 0x40c689ca47a66434d169a073924e204978187725dcaa31172166675885245173964e24e234c599d344c88b8b94f4381afc34a1a47cc523c6296b0d257034088d24699a6c35a1a47c9ca493398b15ca07aa3cdb030ea18c9b4cb9672f7)
(br 117
(k 6 9 0x4350321a81a869ba3c1cb374d94f0523e8b869a6e8f29c9b869caf70539cd272ce45a161a4cc99a86a77289a93772a3459e4e399d5a214f3124e0e2671deaf1f2669392753d0e06bf)
(k 7 13 0x8dc5d0d1318db941334f9887ad05354c6ae14e4ccac4693331a6c0c26d232472b5f94756d4f09368d44ab9a30b8988184cd3656899dc4ad6718b0342e9a31636bf0c5a6a36a723640d23a6933426169b7b87726c50d3342902bf1024153128636a724e42c3a8e7275fb445448ad0539459514e5a3137ab1c829038988ba52899dc1a61a4e54d44e068f13344e1a44e0663a6deed3)))
(br 136
(br 95
(k 6 9 0x10310a5698aef3949aa1a63842bbd723bc3891546855334eb3556a2c1deb93150a40cef2373556a9c28caf22a1c47566a2e6a22caf86a641153aabd32d1)
(k 7 11 0x38c4cdc6c526640d8a1164bb444cb1477ad5a60e54bb1434dde34dcab56b88b0f1459a2ad139728779ca8908520a6cb63c4a5b96169963c4c10238bbce5478e56b88991346daeef5c84cb5c25b132df1b6bbbc84932e3628265cb132164b626ef132c51dead63a8c2b4a7639d63144ccd44794f031330d345c6cd))
(br 141
(br 99
(k 7 11 0x272890f544b5c53d42ef152bf0d726c4c5ee66a9d4a1ae6f5491729d8a44d2b25689b94ef14e8bbd542850a998851c058a6b8f702f936a19cc4dca2ae24e9e4e541adc4cbf77a642fd1377834c0489a8453a45eaad)
(k 7 12 0x3956a77898264eea344dded31de5199a095a15e2a90d32a5464c54134d0b42b9451bbd7222651bbc4c9414c50a26546e562b5c4588b4c9a2089a62f7102d754a2dca3945498af79588f314a7cc6061cc4788d2a6622158af78b8932124c9a3271432b4e649c5c1a4ad45a9ddebf))
(k 7 13 0x759c669ad4394ef16b236b90d142e5226ef69ae429e99548a926512286ef1331f2274f08d1d626f550b1c3bc89913818ad91e6bc4dded35c8e3668cd226d3688f71472304886b52c7def0311713638a313f4bb4440c80a7c5391e1c52e1733f49cfed171b3414eeb4f8a714e8b4260611681a4e96a9284a4453bc5debf0915fa261d44c9b42665a0fe85b34c251dc41d59ad1788236268b7ab1e86ad)))))))
(br 136
(br 133
(br 99
(k 7 15 0x1a2ef2761bf2b968cb9384c4a596a648abecd1a18991318ab44df4992b8191f206264d1a1bbe96950f112299425de3147747c4ed3f14b4396d9df6a32862631525a98c268e78afc3ec55d2ea5a665a7e814aad45844a95332d7894715af11439487722e5ae599c4c35e560ad89a2c5f95a8fa65e225733286204996291350d2b4a83fa56a54fd1356cb5f6cd)
(k 7 12 0x206779ca89b043bd0327ce551b1422e066889727c84c0d8acd0875aa3e395c608f5ab9626d3087335a20e34bcac38d0ed15c982df1be37e561be66c9e1a46c38d9b2768895a634749c74cde06cb05ab4e261beb97492b2ae4cdbf0d66b5c1159ba56aac0c28e6eef84838d4333bad2b0ee13a7775c3475bbc9b8349235593c0d3240c3ae1a3addf474dcd7459031164ebada2bf))
(br 79
(br 113
(k 7 9 0x34c9bb7c4cc0c82ae410a8aa2e662651f26b3375833a9c50e2e9ba2c9981afc999312e495a2f094b82bdf735132e545e2a09e9fcd29981b142b4a7a191747c99a072b4692d40e324cc68c7c4de666fcadfa22c34a742bcd29517268a3419c8b5f95e990a337d72819a881c2428e6681a658acd)
(br 105
(k 5 8 0x2d4c5045ca6c5779974b137a58cb9d83ba64b58f8d799a8d05)
(k 7 12 0xa34cc4cd46c517260b7c0e9a8cac9cc7ec60c596ba68647d463148fa570599b1c21266d8c9d638335bf2b49cfe3455e10974b1c7d93268abe862548f9d46fc34a19be4551f7dcd546cb12a414a36099a344a314e8f89913ad193d0c47e6a4c5ca50e1b335fbac99927286675384d97e9925613b3174a9d8e07f45dd29925674a9d964dc4c68e9bb2c668c774cadbf03)))
(br 70
(br 99
(br 114
(k 5 8 0xef1d23a42152699afe6210a9395c6c9c939459321ad294e53168842a766713)
(k 7 11 0x4ac29e068f8df196cd95a26f11274ae060d6a312256afe3646c244fe20cd72b4918fa643a90656b4626ef23699905ae8cd19ac540881a373142455256cd4aa1a0aaad12246dae44e56cd9aba48d99a1d3432132b47ce62724ae1363418849ac35c6c4495b1f5189ac6e262865766b1312a628ad2466ae90ee20da220e56cd23e5b55d5969e95c1666fb))
(br 95
(k 7 11 0x10315e1438ba1b3345893d5429e5f33cae06e31338695519b0168bac89a369384260671c9d0609d93bae8e49e564251b12b818998da2d5aef1033ac731171af3327a44a30e61ae7348a2d5a45c869750ef3398a2c4cdd6d16091729c57947096288da06e905322cd28528d3ae5)
(k 7 13 0xe3053c0dc6116e31c629e57036f80d6ef38ca7171de86a2da637d0d1a6ef1d26f913778df86a2dae2570349c8b0ce56a5c56b4c438719f73566b7da2b91de728449a24895aef698e504bcd4e599955262e581c4dc6415bec1051bbc8bc4dca43493bbc33933030a54b95f2b26284b95c64cc72a8c728e6395471b109779cad36bb1437d5e37e1a34cdf2be2e264a737e0624f0337da2cb)))
(br 61
(br 160
(br 114
(k 5 10 0x24ebf18ee90d338cbf31e668d8bf93c047198e4ccad46ce35fcc4244ad5f98f2b)
(br 104
(k 6 8 0x89cc4699d71f0dfa394e3bd8f1b28e37d367e9a63358f331be0cd71c0c66b7d4e37d2e46d034cd8f2b)
(k 7 11 0x62b5cbf19adf2562444d626c1718e369812aad1654f2b49d9703286699f61d31b266fb9a84d5d34381842922529648fa66952065b19a25441a05d29d2664cdd220c2a9fa9566b7e56c714e6b84c92a752446998ad72d8591ae8125a8196fa197e46d8a95a68911724d55a628c73154a59071ae522569b48197e62a550eef)))
(br 178
(k 7 13 0x8b344d316a68d2c3454398c0c7d8a706d214a1a2d7229d8ad777853b1e060bfa1a9c6bad5cb1b2625a8eb40c5f99ae3539bf270989deae4c68e1d6245c747868d129cdf81862b8c98afdca1d34314a9c89ab355afb63ccc658970b93152e3354f0319b27718e912e938b92554ecd6f8b1a0c5f99a74d0c13ae96f9a253c0c4e874a758a4a4d138ccd8e314c737daf2b)
(br 154
(k 7 13 0x68ae512344554a863bec81b7d225d0d129cb522d1222cdf4885389e3b9168741456b353a18e46e86819c6a718efb37c819be6bad441b452a6917e35d722754e31df620da20cd8db5d6a18e953a4cd6fa04638cb31d4e3956a31ceb14763c6df6688c74adbea5)
(br 157
(k 7 11 0x31cef1de639b46296b0d344439d25fb9437d965f9036398a9512b9e8ef31ce596a0437ca78188b868912558e425ca255a30521aa88639b50d344e525672254e596835d8aef3467a5d0c58186bb15de72877a9da23bc7d9a26b206a747d8ea5)
(k 7 13 0x4acc7a1cb43be3e37e573d1de3358e8688fa36c74a9ca19663cae0a30460bbc4895ac7434d1394951a272ad4ba31c63b948f8c795b454b391de869a231cd14a9ca27468a560a2d472a0472a145a88d8c784d0d8a31da2952e86bbbc9cb44e51a29e8d731e872b52ca418b2b9e895394b596886ca4344cd8a89586ce44a9cb2d1be1a6c577a06255a33d2e9390e944eab291de818df95cf4959de72cb54b47)))))
(br 160
(br 52
(br 114
(k 5 7 0x30471b1435cef8d90513ae995b1c99877a2d2210ac54a839a4499a155a266759c65322d3abf)
(br 104
(k 6 11 0x13319a99d8c99cdc2bd1e32d2a871277191b7db7c998cb23cfbb18af2d50e465313edbeaaa0c2658e49dc665833a55bf2b12a32cc752c0431d2a898c7668c73ac60b8d0ead)
(br 99
(k 7 11 0x42b14ad2944153a214755694b5d18256a3e628ad214c58999a18afb829b42153a59c53ceccd62933197133354a81182335223147497e750ee1167541b353222666a64cb37d4a0cb89bed3a20c66a6466a748756cd4958b1cacfb418959df1b4996f24e8aa127eb2c555d31ba189b066cad8afb9991928e99cac84a36ef8185b18a871167da762695)
(k 7 12 0x12735cdf314bf0678d95e19dbecb0e335d9a38d8223671cd57e6987197e37d07471966fcad010c58d9be69b5d022366f86357b2c57b152b17135609be38da6069ad68e71a1c7f15aa7659271c72b5fc0c6b95a23cad2268d9a6d75c83b92e43c4d822bcd31a6d7628831327524439ab57eef))))
(br 64
(br 114
(k 4 7 0x699c6c514335cef8d8e995b1c245824e98abf)
(k 7 15 0x1170e38cb04c711f6392741d543ad7e6589d639be182e332c2d469b150e6688f37d731717e658fb6fb445c98a608eb5fbbc4d5d2899337da3ec73a8e31c6c132c38d825f9971707f26df6c748d1c18acd8b8cd25a26cc599bed8f011825f9053a474b344899a52d3474a758e40d2706781a9c4eb1d9610699b1ccd13a5cba5bf2b2366f862c6cd337e2e23699a958e2e44ba3c8da8dded7))
(br 58
(k 7 13 0x13337d72d72fcd30ad294c234d6a2fd1638c47b2c5cb7cdb031468989aa258a5f8a314647ad48b1b45790e4790a2fd16595c91328cbf60bbc14c856295a5285693a48c4d05334da304ad3345694a59ae8ad304910e94589cc4df6899ab1c35d8a2bc6fcad036591740cef5f8a54246fa123f54a23e99a56c5669849163a546398a5a898922bf60b946594a569316088f37d7220a5fa3d12d1)
(k 7 11 0xb9369ca3146d18262973353451219663984659c66fa7272abc5a8732258ad74a8bf0df36c0c37e6ac72549597e2fd82e5489746584ab2e062e4c5779ca225a21ca126771be65a1d2a6110a34ce644ca73fa44518efa588589a258ea5))))
(br 99
(k 7 10 0xa1a1268c0c37e329893f40e9e7d8a719a74c2466bee871b1d23a4cd50ce658ccb37d0617ed137e06574a719b09345272b14a4e89fa8f1b7d93f68c4c1c62626aad4143898acd7d89515b351ca1d55a9b0429865672b15d333)
(k 7 13 0x37cc52fccb066b8cd335d163ad4e0cd719af337d8cd0eab9305bf0d1a61d2b529d964ac5c9828b0832b4675f87f1b5964cd82a7718cb305bf031ae2d444e3669b5d7234d821a6d7628eb40d1b0e393c242b64e8da9d7eef18a10a4c53b0913a8b5f8d35ab941d64e958755c8df5a9133354a095bed6adf12b6fa0693b2d2a24ecb34d5ad1)))))))
(br 130
(br 79
(br 101
(k 7 11 0x37c3455e6f88130607370c18186fd0ce334c6993a3d583039ac5c45cd184909345fa4253550434cf6071f18e3049929c4dc26072b0c19aa2e1befb3462a1a4f5818df15157b45fa28cfb84c8c1549d42484982689a491883b1a8668abc9aa1aa37d8a8a0491a87010d222e6d4490a4d5022bc5f4cb0491b45eb27)
(br 111
(k 5 10 0x50b8c91868c9ca79a3237db1c93a3203dc6b2aa351f198189cc9e4621a68c9c9cc8df6c1)
(k 7 11 0x31ca891f489ae4ad8e18b1f698849a32319a628a1ae5a319102a88915453258e1268c7dc6fd1035f89588d28d2b8fc0c33946729f684c8d8ee928a5466a23c8fa33578194529c46a6c53d2b5392b4d84ccd48fa57415fc0c23f3314727a6a72fb638a1c8c50e1b2713549d7e53c65d6103a0a6aa69a27e834a073547c7da6c1)))
(br 160
(br 99
(k 7 10 0x10112781c640cb3bc264e8bbec40cd34899640dd31f266819fa40dd2232f74252709349e136323224f4d8fc0d972b1424e58240d967e899a06550ce284a941a03451fa6084eccd8a6974c4c35c99c048198a6bcac56e5651a071f7b828656670d24ad367528a34c0450b5dd234d2704da85272b7289b1be9c90a3358b012a4ada7256e6b1326a939016294f54a8df71b)
(br 101
(k 7 10 0x23e93c048d8bf7b87b9855e1c6af23e37bdd532b12b256a15791b3dcdf34d024ac6f95e831be1dc8923c8357c0553170e30a93363ef7958990d245d274adea6d60c0c3d52b6091b49c93a0c49d33014ad5ed1)
(k 7 12 0x50b443ece3548fb68b7c728d31cad78d91b74ae43f4e98b8e934c95b8d52c522e26656819d62a5ca256f7040cf733aa6567290306b33cad22e37e8e53ad0374afc759436f91f6988dcac1228f8fb4c46a32538914db7e0623ed3050d23277db7da22fdcac1)))
(br 70
(br 96
(k 6 10 0x8ca12c70fb63ce44e44c9bf35818fb2fc84cad8e689d43dcdf869a3010df68881b7c7db1d3622e8131c8b3457e91123a19f613950c4c50bec4cc93899f69b638a28699ac05514a57ee5)
(br 104
(k 5 7 0x1f6c71233397e44d8efd232425297db7c24e834ad8ecb)
(br 128
(k 5 6 0x8bb7c74b148b91b74afc6fa56256f70fb34c9e1a1c6f734c1dc8354abe2ecb)
(br 80
(k 6 9 0xe308b6bae4c521a95a0615f494e62ecb129425d21331319a9c952fb8d8cb37c99a46fb44d3646cdf7a867212e92522650981909122e949c6c8bb2e56c7)
(k 7 10 0x18e658c79c8c531cea22cc74190d31dae40c9489937d062267db367237d09212996bb1ea27118e658bf37c62b1d062e4c56b9ca37c4a47ecd58ed7396a2810fd116e95c90345ce535c4595272bf445d167295281ba57e3ec849324d94f1b152e914e4d89b7db7d8e91)))))
(br 61
(br 178
(k 7 11 0x7db1c152bf31dca31e2b330df868fb72a072721a818c1729494f5a21a33d18f39b8868c6468d248198f393a90143503182e51be7eb44d231c63a4463c04425515f8fb63b9463b5d032318e9c84eb1dae2e4d110ac172ca46287e982f75f8b9315ae0918c93662b044258ae913afd639271830334493c25972b)
(br 187
(br 148
(k 6 8 0x831be37d066bc343dd7e6bcac6b9c65f8bf60b94658676fb4451df68d8fb9188dbee6620d3348e56c7)
(br 154
(k 7 12 0x689825ca246f9aea1244449425c847a2cfb34491b7d22750cb37d42488c26889163a946098e28491378a1538cb236c77d86092280b1dbe32cfd46c91b7da239074b1d2211339609a20df54b2c728eec1256998e991b1e02690e9338df418bf1f674b1d22728a1a9cfb37dae3a4df80a048d91f48e9231c95a26c19c863a9491a3689b346392344d7e91a892747c6bc8c939dc5f9972b0e991b1e0299)
(k 6 9 0x2870347c5262b3310d3ed8e32e07270e3848e332e7a8ca932b2368f8d331c65c0c6397ee59391f2029cc3438d013054e68c66574d292244e518f2ba285fb94d19e8e50e53f6566bb1e7323)))
(br 148
(k 4 7 0x63a0c8d8c17b98f2b142d7394959cad1)
(br 154
(k 7 10 0x30444942a717246d8a49d9663bec63982df1be47d2b7e8c78db44488cb25691b1e0237cc768a9431d222458268848d83391831549e02690913469235ce5246a231c36b06721ef2347d150a53d5966fc9e0299)
(k 7 13 0x2074f47c63a0672c9c40d8e6b8d1659c72b0d11aec78f841b1d0317ee59384263ec740cf71972795cec3050d39512405524052a4acd7508e540c6fb1d22535494f5a239448b1cd152868d3448a5672d14808cb37da33d20260ce4d218a5fcf42fe4e7b901539ae5258f3b1ca608fb63ce53323)))))
(br 178
(k 6 14 0x10d2544ae320c77e8c7749972b18ad7396522e4c5b0a043f4e95f8df63a4432cdf5498b0107db1dbe25680aa596d110119663cace5a29431f695b1ce59c92b09b42b9652c1)
(k 7 12 0x2e44598e990ce6ba54394d77e929425966f8bf2e48198ec5748b93146fa0c5297262b5ec2810e95f8df3a58e9118e172e37e92b18e57a1283658718fb63d1dbed118a13653a158e315d2266c76f90d24e9aa5620c71a3e2ea912757b44959279a8a5274999cb1d9701095c2493a8669c068a2441b4fe3b93a49d223956144c066a31c959a27518e2157ee5948cb28681b7cc718e86b4e72c1))))))
(br 148
(br 70
(br 114
(k 6 9 0x44ce91d256874a62ad30862d84fd3a50268b1c748e92a662262fd0e6ad308e9409a2bf077226ad1ee89a6d8e22b1321af771830cc48b90d459a2695f93118e5f9a5d2c1)
(br 107
(k 7 11 0x34dde3f4df21ae9458df54ae43f5ee4ac3a4e7178dafc3be36c51093c49fa129cc555a15b1513351bd636454f722af1658a3335be37d17212424df49c2d1b13647d5a7ab4dfa13b310f19ab34aa8f19a955d2c7)
(br 86
(k 7 14 0x1bec1236bf0615fa541d3496091b292c15fbbc65b442868fd2cbf44ce91ee84aaa4269a3de1731309091334acc4e20ab35525421be99cd445d258257430d244c9312949caae65a874530a55e21e34b44da2c7)
(br 65
(k 6 9 0x31c15e4c5ef2b5f98efd0f75f86915550954cd63ba41194267a3d59ad15c8cd4acfb63b7c86a56688f70a9a0942af8b927066cadbefd3c5153dd8ecb)
(br 58
(k 7 11 0xbf18a5f996950a32fd133a582ef1f646e9e44dee454f565b1c42582335be3c596d11be3dc7b95f173ecdf659a30d17245d96608cd688cd14244da2f563ce47e8749faf746d7e0cd2fe46fd21ae91fa284d17a8d166c6d8e2bcf70f14c9a2c7658d131dbf2b)
(k 7 12 0x7ab1c3158ee907f8d8af3c5eecb17263b7c699961a6b9304cb8b9a23ed1323634626f5638fd0fd3a5eebf0d18db2c305ee748a13459adf17e1e2cb46c39a461cd42fd7b8fd424284c51a2f165a4c78895285fb23668692aa5514291b35d23a51b89b1e5667))))))
(br 133
(br 114
(k 5 9 0x6b8d73f49992ee940ae43a502c50c57e895236899ee9b4c8b3a655ac734426d8ec1)
(k 7 12 0x32cdf344ef0fd3a44a952cb7b884b2c5f9ee142996687bd75093abf58e152f76fcac3dd7e146bf778d337da246c8fbf4424c27dd0c68d247dccc50e627a8d166bc4998d111f7e895a1985e2a51ee5f9551dca1c4d1f668a19f68b23e7da86734aa658ead1966f9fa3a465bdc7eb7e563f41728b998b57bba45cb7e1a779331f7431f6cb1494ae8284bf466b7c3de12256f77ea658ed7))
(br 61
(br 58
(br 160
(k 6 11 0xcb1e2bf0fd8d8fb8ab1c3062a35cc5236c715a4e54743b069646cc5306267488da657eef2327a8b98ab448a86292a3a536c718ad72fe36e5)
(k 7 10 0x35cbf0f7959af0d1825f9ae35e127dbbc30982e513a1f6ad8a93337cfb8da12c70cb31e965f99a32e26d117e2fc8b1d2771ee6fb5e1a28ce9212c522674b044cafdde17f31305ca12f131966fb3460afda21f699c544a9330d1f63f9ef231a2669d27bc6d8f77))
(k 7 12 0x32c86b7c4eb1c8d8c132c4aafdee3f4e93dd0946d8e172cd6fcac628a93157e638b9608d331dfa74b947b9be7484eb1cd37e862b9462bbc3353ac78db5c6898e46d1338cdf31e561ee51afcdf10d66b1d063448ab1d5a18b1b3bc84b1c5a98a3159b0d6b8609a2693d50972a64196a99581471b6bb15de23689ae5ca37ccb688fd35c3dcc268ab47bc242b4d73969647cd77bc6d8ea5))
(br 52
(br 160
(br 114
(k 4 6 0xfd425151ae9e9ee7497f1b)
(br 149
(k 6 8 0x31cc11ae63ba4628f75f98efd12a3f509638a52048c9fa952a5eecb0a9196fd8b8f78cb7c6f8f73a58e205ae1e29518e850ee314fd6ba059a31cbf1be59132d745835de35518a4abf4eb1b)
(k 7 11 0x236d723e8c878b2ce9898fb9fb1c8d9326090644c89bed1956b446f9962d48b18a68a64ba32d4a12b15196fd3a8fd9c8cb34cd11f674b1d5a196fd2a48db14d36bc5c2fd827490607362a64e96b8bf34c4b626426861fc878db1d5aef)))
(br 178
(k 7 11 0x31d0d254569be212c7659d3313c4748bf3dce9639cac129a1be58e871556b4431e366f8c7659d21bec7788cb68a943a47bb2c3dd06df18e12a669d262b1ccf1b958fd3a42fd7274b05ca17266bf44258ecb1722e5ee66b7c5cba5ae81)
(br 58
(k 6 11 0x32cc73dcbf254658659237ebdc48dfa65a54e9638f749d335fcc45f8bf32d2a2fdde29489a658ef10e9778bf3a58e72b0452cc76591b1e2cb8982655e3fb2cdf6697ed1)
(k 7 12 0xc70f75f8c53a58f2b095bdd966fa0c12b31639a2ad0be458bf3147ea364a98ac717e8b988c72d5e2d73943f4e95c8d76299646d67196f744d8e2566fb1c8318ed7788ad37c41b2da2a51d246cf7658fd2fc608c57e89574b1c7b8c58db2cce1ee84b1c63ba4df41871bf4e917274b05ca33469bf48b9a646d09639eecb0f566b7c5cba5ae81))))
(br 34
(br 64
(k 7 11 0xc1554659be749fb172123159a7ab1c7e9d22e546ef1d222ec7658d131ca1c5dbe83066b1dd23dc5299ac78d9092327ebdc78c6d963a45cb35bf2b1de4c91b42596173196f9d24652b315fad71fa2fd3d8d9d2e5)
(k 7 12 0x196689946286128c1dcc2ad638d11fa6165a54395a66591946d333c58e8508b9de5558ead30877a2c2fdca2fdde855c9311ef092e58218e28ddf151bef5509d43362e335a244cfb63868b7c7ba36bf1e27eb1e5631c44d8e424f5699dc44d8e7f56877d54fd455093d43f9fa62b34ea32c45cbe4dafc8aa124559ac74187798e8322e77909639d43163634e2e3f58e46cc5779ddae28cf73a5ca99))
(br 58
(k 7 14 0x2fccb172698c132cdf3a4fd1966fcac7e9d26fb5d022fcc515ecb4ac5c44e3646d46748e96285cc6d7e44ce92728760bbc34cfb8b8fb8a8fd3a6363a4ad1df15196f589b1c7a8cb30434cdf5c99aad8ab448a8d73dce92fe36e5)
(k 7 12 0x5d194611ca63a14309a31918e659d313063cacce31d5a12a776b8c772c6c7499645dbe3a463c6c7b830bf5093c4f563b2c20d9a74b7e5645cef1dea32123c636cb22edf2362565662bf452ba5ae3a47b97e74c6dca81)))))))
(br 154
(br 70
(br 126
(br 95
(k 7 9 0x9126632e2e45d834923653881a4448b35335118e7b9131ef0b4594f310e519e361d489b958ed10a62a5164c88f3a49926242cd28b608ad236e50a92628b8db5ccd3091346da229cd1146819177b9ac8db5d2341)
(br 99
(k 7 12 0x1e23a682690839595a4d91b6bcc435c8395b3491a36958ad0ee6b95a50d074189a2c19b1f818e9336463a4cd8da9c4ad1f46d2a668990ce8389b4443656df286958f56b829ccb50cad1f7b8f51428f9af2b669d220cad394d7272672bab0b2e2717)
(k 6 9 0xe314e68833b45176988da268b6b86ba1ccd22ee96fae444d177785693372c4cf771b040e957d8474b04579af418b90d2064fc5409174abec235e83176f88bb7da2cb)))
(br 128
(k 6 9 0x2fc45da609f8fccc5fb45d60f734c5cd1718e96fb0445da628d3d4e64e45451c9d176f8a945deecb)
(br 140
(k 7 11 0xc72fc4c5415f9315058ead0ad6397ee906344d7ec1081afc40e8640d1333b1dd23ac5f91e71bdd821d2c1139898ad4e606f765c5c122bf2068db1d5a2fc246068db1dd21e248b1d96a705fb05d62fcc78db441c481244f165824686479aecd5c90346c9fba4f163843ae48da724e506cd68838d3647bdc48ba582df)
(br 138
(k 7 11 0x48b2cc11be608cb0c177afd2232c719debf56d0423e9f65bc4758fb638a32fd13608fb8d831e36fb658fb3c5bf4717e6399656d633bcf11725f99a2fccb48d8477ab63631cf16fb5c7da264c489a457e0fb51a26c71134c55abf8d91338ca4a62bf60b9444c34a27415694228c56c4d2215e63a8d961af135c99a14f51bbc07544a653363c4d8339)
(k 6 9 0xd18dafc8b8a73ec9934636cb2267d868afc818bf759ee9f60868bed031398bbdd96194d138c6bc8d2b257396f8c12e46397260955d30d)))))
(br 76
(br 133
(k 7 12 0x1aecd3147bb048188f19a51a7e4e49d1b3b9ae435eecb0cd3ac7ea7474a2d1b3b880a2aeb338c11eb4d3f51b9391b6b88dbd50d13e1229f3a8a94599afd7bafc489be1437dd1ce58a89112d49df6cb37e1a32c7292a32d4743146df808f73351f1cb132269b1313499abf28298b5dfac7)
(br 79
(k 7 11 0x5fbf432d465f9ee246f774c0417ec1206cb7a8951bef72fce98088fb1cbf335fb1715e30546305ee3acf728ca91333dd1f60c0c7e86d60c9d7e2d5d20eea1103611fa6592b38dbf510ead166c3434cc72bd2a38d312454626c49ca33aa457e1a24cd3758e829cb8d9b15)
(br 61
(br 160
(k 6 9 0x519eea18c774c040cd749aec715a3a9aebf7ec6c608f75f9331d265bde020779cb4d0325cf77ac4c56a0251d019886f98e95348c72fd220d163bed9b15)
(k 7 11 0x3c4638bf35e3634626fd0f72759a335af0d0d266923151ee939278a83ed8ea32fc91bdce98f89ca96f789c042fcf73a6021c6f715293afc63ba471a4695b3491b5e1a32c659a63ed8e9518a6098ea32621d522bf1969cb362a34cd72628ab1e360693d5833910124582d307f7bb2c7bafc699ee8db5e2777))
(br 52
(k 7 11 0x10d668cd48872a24f760ce4639035f8bf7a9134ae1a31c31c8b34d2b478a8fd46daf3118e6697ef10f76097e227390e589d0c89ba4df6392724e49deea924ec724e7765c045f83dd971744dea40cd318240c6bbdd7e1d2aad1c19daf5b63c4c15266b5d8e2b4d7136755fc6dfa3a4c52fc939eecb28674c7c7499713808659273ed8e9518a6091b6999646c8dbed8f130c7568ad719470fead68b362b41)
(k 6 11 0xdf32e2e32e26f519a749ae15e4db04bf0ad335d2c71ee5f99ad7898335d2c70eabf2625f99ad78dbf4748e937c7bb2e2e31ce91397bb2e270108fa26c72fd06808754066238c7520d9b15)))))
(br 64
(br 116
(k 6 10 0x18b412368b9be6099644c691174ab358efd08b3dd525c9830d034c4d8e3ac8b86989b1d8b010c762832a458319)
(br 126
(k 6 9 0x89a3ee335c86b7c699af4909b2e4d14891f4f917345963dcb91d4e571b048da2e3d68642c8bbdc27d0b509aecd9587ba9c69a4666b463e34433503508a1554ea418836bd0626c7)
(br 96
(k 6 8 0xa32168bafc45c4c2fd224f9c672c541a26fc2d2237ca31d6bf1bef74fc34438e32fcdf5c91b2fcf79587b116689bf0b488bf08f4596aa327e4788f6fbdd3f19)
(k 7 10 0xb50f7489cabf17e6696a152b58cb5c7796a3ed8e42c8aa3272d057e17266a33416ba8c8b9137d90316a8bbde1a46c538b571c0c1162e538d75abde32236fb16a31da319788d331cf149c8fa268bbde02cb119404fb4a90d147191ef01658a35c919404d72028ca548ca8d8e46c7dc5421d066ba562ec359adf))))
(br 133
(k 5 9 0x8cb1c638f56bc6c2d5ee688fb345ea49e02cb202df19680ba437d9606128656729af4137d8efd)
(br 61
(k 6 9 0x28d8e659d3011de7a850cd7a0b1dfb1b07bb2e022e4cb7ec4c5c88db5d8e3c56a32c788c2c75385198f3925681b2ce90c735cc248c6e8246da319)
(k 7 12 0xd75c99a63ce480b7c7a87bce602cb0cb31ccd8c91332e02ad3a4225962631b44d8efd15a659d23d4cb3a463996fd898df0ef35d8efd8d875ab46388b6bc6c7bb2c65ba632331ea2322274380b1d5a405be1ee1397b94682489a3191ef01658cd282cb256899139891f78b1dfa0f18da2ccd31481b2dd269))))))
(br 160
(br 70
(br 138
(br 114
(k 5 8 0x35ca314b56891bbcfb51b1c7d9c6c10f54dc833ad224c5823bcaa91e43cc636bf)
(k 7 12 0x1be608df12aa7658cb304304cefd46d635fc0c37dae46cdf3142bd3ecb3050e32d2a3f4df0f557b2d9a116e35fc5c22dae5698a3f4aa95b1b5f8a344c8d8e393afd82ef1be3ecef15a7ac7d4648c35c6cf55f84aab626668c117e4fbf4438674ab2c8f97e20d9b270f589cce8e29c8b4248fa4669b2cfd0a3315df1b37dae227452448cb3450bd672c7))
(br 140
(k 7 13 0x17f033bc5fb4440cc77b89c9ae20e56f7baa14568af6598e688d10e9959859a9519a6388bbdd96a511b37d723a51b2557e1ef1740d973d1966392335d2bba909042afcd66ba4463a96cafd0e36899640cd15f93147d8e0ef45d0324e7bcadfabf08194789a57317e9966fb1d0622e77a3d1f57d1456845d0348afcc77e8c740c4e95e4adef176592338c66cac66c0dbef50eb3a47bb2e2e32d1b3a58ec5)
(br 132
(k 7 11 0xcd49c74c8caa8ad3a6bb1f17e93a365563f0318e6b94b4f4e98f93d155819c6bf93bbc5f9822fe3612abf1eec77e8d7081c6eaac77485c8a1369024ab34c110620dd2c76fcac638c723674afcc10c735cdf95bf6ea3dcc71fabfa291b3a58b171d2246e96387324491bf491ba41ccc23f55548840ba53a49d3b62c6d7ee5)
(k 7 11 0xc724e3de2ecb26e9587b8f595b1e2611668a06bf31c3bd035f9963dc35dee99638cb68c4c2fc7bb1e56152c76b82f8d13a8f745afdcb1b98bf4394e9629171ca95a2f1b5f8df2a46fa4e8db443d64e516367bc5d9701))))
(br 82
(br 99
(k 7 10 0x116262cefb85ab47db7c8fa2e15a42d971396bd46f8f7658a332e3e4b493b2cdf859391eecb89862b3462c4ce50a93165672bde370123e1bf014ac30942ad669ef091ee35d4656927272184629de56f765c6448c729ef1b988d78c91746c48e176733435d2691bde5622c6114277143390a13165675035916b6a3a16ad2560951debaf798878a54a996b5e26fd)
(k 7 13 0x35e36d31ae22f01257096fb34394d15691f44c72bbc1134590a54bbe32d78d9d26fae46b82a5fad7958d73f4e98b8d73a446daefd77b146f8df488775788c8f780abd521fa629a6af232629a6811394adee37cd77e89ec9d1b27af780aa62e11e53c644095b090614abf6062364f64f01465a2cb))
(br 138
(k 7 13 0x1a22bd3ecb18a3450334c9b1ccaf65893cc48f91fa292798d9d8e950cb68a067785d069245de8598446c8a85bed8f130ef6098a659092bc9163a8c8d8a37a8eb19c3ab1d361d55e18f0b0d1a19558dbbc8daa4549de68bf522bf07eafe061d4912b4659be9f8b856bed8e216fb0e33f9062cf553ac9da2cd)
(br 132
(k 7 11 0x1eebf1d4b51c665b14315ae5f8f72bd966fa5449ce93dd962aa6928aaac2c9b5fc0c12b66b8e4e3047bb2da67e8668e334a7d8b1708db5d8a3157eef11f7b9d23347793691ba4ea3bc74cfc77d541ccd7988df42e56fd4a8bf1faf70e6e923e555f61747595b358ac70e31af1b3a58a09b2de7391ba58ee5)
(br 128
(k 6 8 0x8db94a29eb17314315ee49cf78b91368b2c7b9d218b2b45e36bf1ee28a6374a2e8585486962bdc5566226e8a34ba636237551a66288a85d1626c7)
(k 7 9 0x5f9136390b66a54206bf24ecb8587bb2c93afe2e32cef23c77c4c77c5e5af50f75f8bf638e318e7bafe4e24e63afe5a31cbf40cd38b877a563a4f798b1c3a4c59587bcae62bf18a314c798b5e3625677b14d32068b862cadeebf0ef62b5c1aef79883a68aaa9dcd21d4d785b1e26fd))))))
(br 76
(br 133
(k 7 14 0x11f3948fb1c7497e7b8c11eecb12a7a9fa49c8b13a8da1277256aabf819de2fda228c7eafc809fa9563cc42fcdf959de1be952fc4a8f752c24f13f58e405cb2d0bf4886598e5fd448fc068a28c93afc95bde630d)
(br 79
(k 7 10 0x304cb0e3304c72fe62fd25a3dcebae8f7959a3010658f75fcc5ea7e93d4e603171faae8d3819de3964619a952d4e593857a5460ad4e58bc24638cb35cc71c71f49d46305ee749333acf72568fc0c4c4d248c9d7f0d)
(br 70
(k 6 8 0x11f6383dd8f1b98bf4689ca8f8c51eebf8bc0463830afcc74a9cb090f772996152953958e202f7628751d67bc04d72457f0d)
(k 7 10 0xbf7ecc5010ef988d77e9e21caf718e9580c6c3dd965f9e27e8a91a6954e45fcf60317131819de46d276392717e63cc5014a9cb0923e3a44e5eecb95a4e2fc95a4ef798c340a563cb6023bcf13f4958df1473963c063648d033bce5849234ad27868ef3947b97e3dc3aafe4f0d0fd426063dce92fe1b1f0c531d2a35cc751880b1dee66c6eee7b))))
(br 133
(k 5 7 0x1eecb25663bf50115a7e99631d2b6fcb426303658cd3dd8f090d75a9964258e32da319)
(br 70
(k 6 7 0x1cb1b22ecb1034ae2efd0c532e362367bb2e2f010ad63c246698a15f17658fd28c3dde2ad22ecb638c732da319)
(k 7 12 0x66b7ce9206cb1be65c8c84a02425019e9032032b7b90166c6c32d2a32c65cac8da56c77b9d31903dd8f313f466bc4628cd63c06361eecb3c4fd18b018b8cd22ecb31e123dccd1a28f1ae236d763bf43348dbdd8ead3a43de56818f712a91205018b9a2cb8cddc808ef18e102c796bd46bbf4334a363c06361a6e540c93bbc669eec78482d440a9d97033bc779ae848f112b7b9848153b1c65b46327b))))))))))
(br 99
(br 101
(br 122
(k 7 12 0x94c4c4a5a2f741443d393090150cd74c5be10b1b25e89a3b3968a4c1f60a9f096c75be42df6a311634c7ea2cc229210e459466a52d271f68b9bf1b949e44d887b4d162346f51986622364b6766f2324b5a68b12f31a9d2252496cd602ad1174648b9f7354752245e0234c45e86f73f4a19a67dc9e8249c948959caa494b4da2af)
(br 123
(k 7 12 0x12d116284df352731f06fa0941284e635d272b14e35d2ba0cc43150324e5705143878d38f8b1b150b40c9395c2444d2b6b8c5519134ad5e24e2e122ad84943069d34c248ab51654c43d3931d0c5358b0324d4e1dc3d94342a6c53522af2862466a50d0334e9aad68c646893610f710e6816284acdf412569929ad145d521473911743e86731a237aa66b01)
(k 7 12 0x12a612051111639926a12a420622c52564ae4707093a0a231322285a1e918951e511a590b51a27312723144caa65a23ea31526f8af2a673139a8939cc93b4c8fa16a333612574aeca5311a73914b37c8fb36373528e1ec77224cd1cd8a54d470d61ec7356d2da685cb6224d509091c05533909ccd602505394fc9e0afb)))
(br 81
(br 125
(br 136
(k 7 9 0x8196b4c96b144aa342065a4ac2c9fa6242e5aef13942e5251cef0d79db4c51caf0b9694311b4f35e66234d38fd7447cee4a91b4cd1f4489c9d429a7c44b5d7210b89ccc44d4b2ba661cc9785cb485b355b35)
(k 7 10 0x4d50b20434e3e85d048dcc4309032911f13e56c2e5a0614aab652f113e489ca2368fa17314a4a3a168f93342d1f30d055b092722a63642e9a0df85c4d1f9ac04293334e52248d2780a3e4692347d3e0d620e5d4e6671b29e83c7e8305))
(br 137
(k 7 10 0x26449b7c6b0df6b87a9392b6826f35cec1ada6264b61dc7aa826b37c6c8c9fa46898ab4569acde464a3bf4ef15a8da58f7918e5504a7c744a53b2bb5c4a5417aab5a68b1ca1cb4b48c978e91a4387286156a2c992ba6c888ad4068237d411cb119d84466aad39652405330b)
(br 107
(k 5 8 0x4651f48c22e321ae3e0fb199d85326e464751199b4c47cf7a09011ead3999331b)
(k 7 11 0x15a72cc50123a404e525e163dd4b8d90191d0c3d87b2834b1ca5b8da1623a4fa3627e16395a67d12e69c24d71f2664cc8b14c6ba58569cb334d9332969cb96364a51125225349788b9265cb4137e17071fa8c89b8ea224cd1f26e124752323288d2da6212d31bc8195266a4c66ccc4ca12396831f8d92926487109569ca9713243c8c39572569be16ef))))
(br 105
(br 86
(k 7 10 0x1ec346962563e899ac948e63dbec7da0e3bc3db5c6b9093460e6b979413ed0b89a5c7da7c7da22838d73ec94c1d2a4c5197b87ed04aac44f123a9486b41cfd4b682f5099a085388a0f0b89a2c89a324bcf7bc8954bcf7a6889a2c89bedea9b)
(k 7 11 0x8c8d13edea3ee0a9b0e5899de415f60d197bbc47e0afb3dc4426e5e26e26116b926e0a232789a23961294cbc9c9334e5ea2e49d72c14f70720e395de22c9b1370f23e50a62e50f68b91941c33c4d16d75cbf4779112724ac15f66b9054753699))
(br 77
(br 86
(k 7 12 0x10f12a3c9cb4b12e1cb43a59ef33027e873352cf21d52921e2ba652a253437b9cc7293e1cc613c52a143aecc48cb45ee214f143c8c4a468c2496c44e643d1b1333ca360e62aa54299e65b11a5bec474a1c65113c94f50d238da12233237bc0c12a689d686344d6394d150911252f57d8851421aca1458f17dbd47db7cc6344216df9a9ca68a840f33580a2278bed0f13)
(k 7 11 0xfd26482b7c80a128891b48e0afb0445f67911181cbd053d83accc53c0c45c4c82a22d11ea44e2282bec475058db950a26294a22fb40c7da1c43c4dbeb9094bd505689f61f4fb8386bd044f9af3b43dfa47425f3178c3d0135cfb4c86ba031b236954143c531319262160215187a3a6321e8733c4dbea9))
(br 73
(k 6 10 0x232d73bc3f4d71306f93277899df1b0ef88887a22a6a0aa77e8774ccac346227e8a93951325494a23332228ea52d18391335dbe1ae879dd330b)
(br 86
(k 7 13 0x42c4b61631d4c94a3a4a616298c7434ccb790941cfd3990a9c907789bf2310b298e64451d464c62174348c839cc788e67b4a818e3685d0d2343d2c85aa642c8594c8ba328da3a63a1829c2e6642d09217013f51991b34f708531929505ea4d4ef464fd26b5313946cf194a347e92e428fd78d050e2527f4d4fd6f9011e329202df0ce29c461713)
(k 6 8 0x3bd0b2144490a224953dc4446a17073f4df11114388a1c99c14f618c873dd0511b889fb1342831d0d2321c9a9e242e227ec4dbeb9)))))))
(br 101
(br 87
(br 104
(br 105
(k 5 9 0x8738d1f08775a3c1ee5e8983acbd2743c4410f55476964765e2267b0913e71c140ae8f8da1ef5)
(br 84
(k 6 10 0x8327a46ccd23ef7a6843d4b3bc4c8fa26f79ac04164515067220c3ba4ee312241bde9b190eb3586b8999b1d09980a1e4193f05)
(k 7 10 0x3dc44e727bc0487a72f51d68da1f1123a27e0a88905133010ad94a3a3352f888cd21e02e32865843aa66e6f531c9c18cc22567221f5d24739978438ef230ee47d0e630d683a58831224ace641d4d13153399064acf6273355ccc7437b8f74ed2f4e5271231f10f430aa49d0f4e57331a3dc719)))
(br 139
(k 7 12 0x11d0af530595263a2871d9a98c446a618e82fd086405417b94e1f4a1142ad164ae8d1199a88d50889a34244839e947968833ee735388816656568a141a34c534c309423f52263a0a541cc6f95a3a3a5062354122674c752220c8d13249dd31d19a20e7691d0602a90fa489424de2252d0fa19351fa6f90f412a7110e980a229d4187ecd447e0aa12127a9fb414064627288c7da69f)
(k 7 11 0x459331d43c37a0c37dfa3ecdf265ea2828b8ca44459f644dbf010e388891a0a6fa090521e47d5b93c049cc45f62031d0ee71c45be9f226718a62351623341212a11c711399061ea8ca2261212425116fa44a0a12a131873272a123261212df378415d693d043169666a4f090cd24ee98e89bb8e22df4f880a641ef1338c8380b7ca3a3e49c41945d20e66f0de837b8731dc8371d05532b)))
(br 90
(br 104
(k 6 10 0x42ca90ce405ee9b21e2a52740e3a29b0921e93c4471c748f8ae4990343d2771c659a43d294245350687c649ac05ee8f042c659a43c9ac05eea72320fb69c44ea46481a4f11419271d67bcd60287)
(k 7 12 0x1414743ae231934c23a63938eb3de3269831bdd4e811091ee9ac768234ca087b98d0b34deb5d0d274cd66234c49e7b090a36b8a0a154d47c650213685d7420dd33510e539356ba2c8188c0c4c49328dea4d4a0c5e021dc3b95c1dcaf03131465017b9d29b6b86bd047ba04f51eb1d10b9d87bd051d8bc051ea9))
(br 86
(br 104
(k 6 11 0xa710e21dee29a43bacdf46cf78085913e6914e43ca612851096f8f7424439ef1953a448ea6a84887888238aacd3de328b)
(k 7 12 0x1fa8ca12a0a228b212df2621ea6f98d2243ceb88a9c235412a646e8273539111d66fa3237dfa69d043acf78c9a71d10f1c6f7539016fa3517170fda0a12254f71dca398837bdca36b8a0bf519425114388b08c94517311194251d31a443c9171153c0c849a64050966845da66fcc5011a7113c89a912223353ccf416632505117eb351644488bec6f9e488c0d469f))
(br 84
(k 7 10 0x12b43d1d0f795c041ef1d3ba8c237013b883202778ba4c40dee1f43ee36919dd4625298bf526d710f35d1d4053222687c05be37e06245530f7419af411ef0106320def1d8ba3c3e90334e2e43d057d90128280c15be9f)
(k 6 11 0xeb37c28501444b221f4358cce732741bce649a444aa1e759ef170916fa7c50a628891d3989f44482a3288a053a2e2e912a3a4c6102674fd350913efd1331d098a6ee9318e9408e939c452303)))))
(br 98
(br 105
(k 6 9 0x40c445ae4451d1e288b5d46474476130711ba0bf428c7b2cc455eef051bee227ea7c27cd78ca0a8e9324744c87d51b5e3622f19117a0c14d74760ea9)
(k 7 11 0xb24a9522a527070c278a8c809177891d106f17791926b012831d54ba4888ef51b8c8489abae028888488388b8d5e8b884a3a26d2b88a9e0620c41926fb38c488828f79ac4e022648587775cfd038ea8d5214e9593703212828a589d87a6696cd622fb21207395abe22e34fb7c6f8fb22303498a91fa889116fc0d361bf031113c636445f6ef2768187d246998d9017daa546d7))
(br 92
(br 105
(br 81
(k 7 10 0x4e447c74d728225e81849e21f72f1ee223c425df7115689b22c3c4eb1b8e88dbc499916fd2363c5f7116bbbc23b074790e6b89cc1cfa476624a4a0a5282a3a25e134d11b94a3a41e128508b9493d84bf502e5)
(k 7 11 0x89a0a6741cf71522233741e7a0ceef2a494b9626828d17ba3c339027793943d522269199da220b4125b073f5ca8723a82a2e165de1eb394750568845e7b090d122cc68bc749cc15ca40c25afb6bbbc20ae33ed13418fb1f73933b462222c8bce414b8ca268b77b5ca7a128bb95fa1ee899f7171e21e622ef262e51c647e5e8994d7bb455a97))
(k 7 11 0x1053dc43903829ed07222979eead0e343a26425eedf22e3c9114650e7b911748e9828fd474789fb1920b114f9057d8f7222fb23a789fa748339053da2e230349831c746fcd43f502e5116ef20a4e4fd8c8828c73937e3a4ec98a66466768b88c0c18d6a1fc63459231e28754931505ca504f116a99c8ddf1b031c6dde3960a4cc3c636ef88bed46d7))
(br 90
(br 105
(k 7 10 0x1aea9142e51a21ca8735cd14dc6c779194747b689412962067aa0c2435d3647c75cb07040a3c9f35c4f819652816bbd55225e4f9af1912740c2446e8246e631d779312820b28f94a3a84a05caa304da2efb4f841c1c27d0efb6888f26c479371d14683136d711e51a7dde20e8711241d1f2f08f26e6e19e3e4e5ae3ac2fd2e0ea31ae579072163da251e206874dc4dcb11)
(k 6 8 0x3bcaf83946e310314e47a7e2242d1723aa980b7c23288c0d1623303232ef51b5c889190c72f3dd1e1d6cd2bdc6444e320266bac93abdbed1))
(k 6 12 0x6895277bec508ad808938797eab47db7c9928e224ac8ca228b28c2031d44656df4f90154883c2442542fd77887a4f110ea88a6493827e8ba1c761249e22ad2228ea4e54b7da2e3))))))))
(br 130
(br 85
(br 111
(br 139
(br 113
(k 7 11 0x7ab2c8489111948a029d12280aa5eabf06710f21425ea08147c64a0a7ea975aec4e5424951123b194e51e4747ba444cd53015f854903412c49ca4448a7c4f9228088b1fc919c90458a6a2a48ca46822848ca46726d122a1c7566cd)
(br 107
(k 5 8 0x8da74c715e4253acb28290a12486464f5358dbd48c92a232b366bac578a0a768649616fd)
(br 101
(k 7 10 0x46493a1a8cce447d254659a52c74598a52829cb355301091a6650686afa3826f334794251d33a1abe72fd0a1ce5015784191aa92963a14b1d84ba4a1919232939272be8741a3846d05198e8f746cb391f3328290a361954199d0e02f5)
(br 95
(k 6 10 0x14591abc48b3448a170915e4059a40cb32131f43458e071924f0148bdc8482a6b30b8eba48d9062345891b19505224654346e3a80824d0c286d148b044aac491aa576f5)
(k 7 11 0x8d75c658209f6084fccd76f5a1a3c474f51198e88f7aa04d16084d5ea83638a2abd0904791a6711aaf30666f55dc7c7a8e923a9a91d8ca4e9126a2463248e4ef56089a9520fe9193bd5a249d190b14893efd2024f893c654148bd59a0b1a3994f513f3d49c47526adc647a95b8cb35d6b3)))))
(br 133
(k 7 11 0x1ef1d35c688d7508d7494fb4db34a3a3a40d19435ee14768c25f62049f10e8f75b041358ccfdd68f8d127e4f81b6c29168c9df62550d6baec3f59a4d9d61facd21a2872124a4fe430da3bad0e34480841d9e1aeb93823d23031034d8a966c644fc9fc9d222049fa459b0d7b88d89d93a8f0d6bafc0daa16b8bb35e3e27e93a844a9942464e66a12d126df6c7)
(br 145
(br 79
(k 6 11 0xcb33465bd463982688609a25dc9d5e12193b04c71273a91ad184890d0c9bcd490c9dea4d453b1daefb1ae4dd1959850a9c9e8918c9eab312193bed82f713d4658212753b05f6254a129ccd719aeeb)
(br 142
(k 6 9 0x14f43053b05d70d182658f71ef195fc0c1eec1335224caccc7344485ea27e9bafdd627e90afdeea9)
(br 88
(k 6 8 0xd13ac30642f5166cd0b366ce41f621dc695758d1255eabb0e94657e2fe0606d51ccecd59a4424566d7)
(br 70
(k 6 11 0x28506a932c1a2912bdf675b041074749df615268a1dc6434d1539aebb14e1eb03439191d70d0d641aab03345223ad7648456545245d70d3468e6bafc35dd20e64199ca91762134f41b45f6c7)
(br 61
(k 6 10 0xa721cc70c77dc9c3dd9a24eb3609273dd7e26a93bed8e911275999640cb36098f3921a6891949d66818fb638d1119599f703436ca5452717efda9d1c3ad7e8f9093adc6bb21a2fcf75998ed7)
(br 52
(k 7 14 0x31c9eafc4f632b310d2ccc7b08cd31d2260854becfd689432ce4347048acd9a639432cd833918e255a220cbf54aec276322649516663a466ad724e3ed8e3f606334eb2448cb5e1a24552176fb68d94438b33f863bf543242a941859b34c70b3a1b067218efb2fcb3286939fb4718f39488c73444d63e1ead1a1a544857e41aa5761ef270811c6c290cd5af53)
(k 6 8 0x17eeb33445abc4e5962557e8707eb1e12345ea26492aa53966a0c57982508eb3d552bb0de318e2d7)))))))
(br 163
(br 129
(k 7 12 0x242f511b47d1d4651e244a19fa8c9b54e50c90cdc47c65363d4fb47d211071947566cd2669b91b7a88dbd63acb1d21531b47df616641a6f214751947deac72868c89b8e9214748da3f3528690a3a9b28212d0258c65ea50d37475d6c1)
(br 125
(k 7 10 0x4899b2719aa91ae7a89389b8dacd9a5dcd42c29f0a193bacd75d90124a1a6522ce4eeb6084dc6d2766c344263e8d860962634fc48a7c27cfeb393b446ba124264a3d5098f89b15219d014dace360feb30a7c351fb1a0e4e29441893a0da2cd08366a6c9abd666c7)
(br 141
(br 89
(k 7 11 0x1af4310d485363d552334d79a9ec1a3435293a3d501549a47a8916bac44e53549d9a6b8a7136cd10a3fafdd6122608f7350ea136a16b93548d4dea6d0a53acf5808f526cea4fd221ec8b6ba64434a7d453621b4f9390d4868629f274f5531d)
(k 6 9 0x3d463b5d1f0f53ad7e434d131d374d87ab1d973308cd6d4e56d7e17e66c34d111d74b1d36434e924219da263bd5969311d3d5264850d344c621abf17e6bbd51743))
(k 6 9 0x35c5497350e1abf1ea2c4992449d5f8832147f21a9160acc2ee4221266b45fb1f242869662fc86b35c6f7))))
(br 157
(br 129
(k 6 10 0x2cd26719ef251ea2cd2671c644ce4b551197a87ad3d8f392428c89b3ed8e4949bc659a9f17e12ec12fca731dea71854afdef1d)
(k 7 10 0x29cbb14ec1152bf14eb312e43c7c5397e6b8a75988fb1c8fa6f3518e9b9536bc85ea1af350a99fa6ac774c6c4049f9a8c109bc750154b2e42f711549d3e404d790890aa49087e9ce3e93acd9a24e13eaf26e0321608af30480c7c871218093f3718259a024fc9da22c71f1ea4dccd8efb))
(br 147
(k 6 8 0x11f4050d059c053986853b44c71ae37acdeb1b17660850aec4fb054e6b8a71fcc15985d91b80aa4b31513057699c357eeb)
(br 143
(k 7 12 0xa731c9aa44cd294599a263a3a31d4a17ef729c7d906c77a8f76692c6587acd54e424cd4b8bf1671d405ee0fd84bed8e7312e2a5eeaf1fa548fb3d58e26acd4247aa1355488e31a309236f55da02870749217acd636d7)
(k 7 12 0x4747ac846694e53cf5639ee45484982669093d58e31daf25060bd53e33602334c76bc866efb04267ea70bf13553b0522304cd4fcdcc7928f7060bd4cd4fcde424344db04f70f75fcfc53d0e3b0308ea6ceb21d4e18dae29c24c7f21d52c735e9e19b4f35def1b))))))))
(br 123
(br 101
(br 139
(k 7 11 0x42454bd440542cd18aa51fa31d4a25d9a3360211acd09740952a58ec7c80880a12c14389728280aa54a4e493a331d4059a8f080aa48f202737a83ad0454c059abf23a40682436560e28d2241ce569c9d495a3290b942349d284a9aca8e52a0ea64341dc83629432b0a98ec7e66af)
(br 163
(k 6 9 0x4ac3358e54ca42858ea519a3ee527f0cd35e1a728fb5988e9bc93a3a993ee068f10d4d8545330d66afc12a63a8e362648321a54b8e560c23bb94379493b89598506a91422a50162b1e66af)
(br 133
(k 5 7 0x12b39424e5672b5c599fc4d94a295ca6ba3c4d84cc359abf)
(br 157
(k 6 10 0x2659abf11f2bcbf95a544792b5f92b475015790d4045797e90aa71d17e20d5f2b37aa44a5271f7214755e5fb9472a562a63a24292d64a94ad5e4750d5f8d74ae3ec7)
(k 7 11 0x2bdaf2147414b3923e9e3357e394174a51bd531d57ccc14262a9469b5cde5f84858b59142a957cac35ede3346f24c1bd52a5a7c6c54a023d5194343d532a94051e132e5132a9578f512b4055286b357f270549bd5e528a0a159a132a9153590bf06ba0aa59a81039b36062bd526f06f18552a58e863a9499842a9e56cd808c71fb59405af1f)))))
(br 96
(br 95
(br 129
(k 6 10 0x92c2c92c649281bd1f63a084cd8ce5a8c9c4c8de9b27a4ee42ac885a048cb9682b913223d3e09b538de852663af509f4769a4ae762469f47447c2e4b09)
(k 7 12 0x1370b0f53953657c8c91bac868af6388cbadca6106f8d8c59d8c531c638fd4fccc95c9490a5709918a2c8d353f62e73091a6ca9bd6a24251b095a04e54a4e64dc8ceb8c89f31c5c9d70d13675ace168511e0a74963a80bac9186862c8c86bad2b0c521a9aa3e1725256fd4f91b728eb10a9f1d684a7475a6492a124ca456727))
(br 99
(k 6 9 0x8ca0c69a32a70d3a7acc48e7e5fd254fa6c27d363089589b9ba7c7ec7ce61369f47e070929e3ed3e5656b8fbd4284ee419234d891139aca35f6af)
(k 7 9 0xe513e48d1772bec3ed1712734a3b253f92724b3f4f92724b0b24e4650a1d6731747acc4760621b1d40493a469f538b926c5c936c5434539369f9585c9dc48a2e8114e2451e9f8f88b9fc45d2e4c9231f14e474eb8ba1251d2392a7c4c88ec9d1f40a3d66d3)))
(br 126
(k 7 10 0x12b4242329f9189aa7e3e16333a7e56cd12b8491f2cd72d307db95726291b24b0b59b5c3ec25717a2a855e24651e4afb47c308a139cae120ce48d3f3747c9cbec38862a7d1f4089f50cad9a4ad1b2129dc7daec70e55c859885a3cb3a0a464e27c0e6c538cac59a46120c595aa47108f47d3e525415496691668a3c6c59a56122b392c2daebf)
(br 141
(br 95
(k 7 13 0x10139440848d4cdf1f172308cd23247692b9408cd80842ca937ccd1721649ea32548c34488a9458cd2462eb3246245664587337b5c7a95e6b90348848c34e540d7222c6f4a55262a8c59a1a3365650453e1b518e8c740c4d96ba8c347593693acd222cdae16727136579eaa98084dacc66b5e5299202729ae434e511d4891d66c0cde0ee45c3445b944893666ace8e2169150466c062e8f)
(k 6 8 0x15315ec50b38f845abd463951e2cd9a28c45abc8f62b5c4d9ea284c52cd4a2a4de26c51becd7578d74ee3ec7))
(br 146
(br 71
(k 6 8 0xa085497522d31226b8a91199fa44408cab171b346984c9527123a817190b6bb148ba767584093e36a449dc76062a4691529b2e4d716686933545520db6381a4616bf)
(br 81
(k 5 6 0x4fb5c185c627daec51093d5f648daec70b94f8818e9ae2170d05d86aa522bf)
(k 7 13 0x26d3e57b8c4fb5c0cda0c5cd33f8cd4f9aec509b529471369f42e1258d031f67b27d0b668256cd62a0c69a9cb3141309029b18a858674da863a48c91b4d0b6bb1c75821691d463aa94d91d4ad5e2a28f89f123a8c74d606727cd6419744f9358a8109fc76a271668499670b09f9f962216a3236b8cd40d5149c31dae59a1b0b0caa086d17465a8aa522bf)))
(k 5 8 0x7d8759732121a81c75c6242fb48daec506bc8df6c7))))))
(br 107
(br 125
(k 7 11 0x46c22e373749c4593949d77170b93163632d8f4f051b1451b2e4e24f091473dc448ba4e95bf491b2c91a4ea363a7c638fd112c58b89f28d1748e4e49850d1f175dabc5195e4451b226fd28ea36388d1159aa4e8923672916850e55893549d3ea3139225167293efd5c88b31c9f1418b99c6392e44c9345a6451d8e4694748d3ea362846d1a8f1ca5892346a8d773f)
(br 117
(br 139
(k 5 8 0x5048b62a6434e7e2355ee90af49d1910a45c2d7220446c457614229d4140c958a8f)
(k 7 10 0x49484a4b23074ae5ca5fc4c8689539451a267710d2833589a2cb35fc6c11b45b155e147459671b1670b5fcdc62a36699ca13b2509d86a657e21a9929c669a64ec953f2711e445320eea323cb327e4a424314a8ac34786c962626474c2431532475464fc964611e3b90f5b1668486698a599dd323151345d1c629a659a9e373f))
(k 7 12 0x57c9d969945c4e5324f6124d5398bbf472a2e31c4a9ca2358f4714709346dbe73175783bb1e3e0ee41d1c6b2bd1f23ea122e45ae422da6bb9fba48d88b932cb4242666a638214734096223d23498bc6dea27dfa10a5c88b2cd7f1b11547c86a3d72d32edd30b)))
(br 99
(br 125
(br 143
(k 7 13 0x95ac73b0e6444c1212e91065dbf4a62a480a1e3620d01202d1659093d4af3dd4c8091ba38cd494e946e6a51e4e15ee910e3368f1b5485da365192739dcc51a374f1d28dcad8b41083a39761fa8dd1cee182912eda27a884c44e919a84bf51b95a347a99654521123099292b146bb7ec2c3a5114ac4ab455e4447ecac65a227eb4612495ea9f)
(br 159
(k 7 10 0x84acc89925a98a53362e859471acbbb594c7e9234cd5e454bb848fd66891ba5114e5258999c4d8af998cd2aab0aca69236460ff273356626c770ef5b2721fe035389c6c359a242441b344959a8997e8e3451a48cd14f8629423954a66bf616a3)
(k 7 13 0x1cc91c4c28c3358a469531ba38a9196c53791b1ea48d9acb3fd3c07346b2ea6359233fabc9187e94c629fb2b1963fb44444ce9b849257aa7c3d824a9d66d1d9623660846b2c1ed22c12fd1c8d866d1d967fa78c11fa92c24274a9659212054760bd53e182659466b083659fd5f2722608daa48db168220d1b472068d9fe9e196f54f8831068d9fd5f17)))
(k 7 10 0xb332c12760b463ef509b13291a78918f9190c53f97e11abf4fcdc465231f8486f12250a9c5f88eb463ea314a1bd521bca716717408549bce229492aa5a2cb0a16894e2cc93a84de142a74f84295548c9caacdd7e10220522a7069d0522d18fb05eb03))
(br 95
(br 117
(br 147
(k 7 12 0xb330440ca291e48b949f60ccc40442c362239481d544760672d0c41a6e27e870d31582a70b34766e51e26167118084fa028e922c1077a393f1186a646098a1824c9b6aa182818e84e98277182122c1274a3a3a3a818684ea0ca0aa2912a2bb548a3a741a68e99132915982ceb6c1050e1a5560a9c38a653f25)
(k 7 12 0x15262d042a6168f24250dca102809dc4750248a02a786854d05668521a992428e9032cd0d48c9424453c061a46d0b599410ef3329dca42ca70a78cb9606c104cace8e29c24633332a484b9646202770eeb311b80aa6164953329c91b9606e9))
(k 6 9 0x4ac9f22e9d2169184c88153a7c4c94f1d93823d831d8bbd493a2ee51134261649466a26fd396060de4cc0c84a262a55e40d0efd8f8ab88b47c0c81c4472b2e2ee3))
(br 139
(k 7 12 0x27d1b23eaf0c18e9ca304cd0a74e84e97d82f54fc0c0e5a7ae5092129f2bdd2d3182698d3264e90fb93a32264bb629a6c19f8c12c4629831d26681aed1e27a858c1ad89aa168cb051eb308f60bed3e304889d223ce51d23953947cd4c560c4c62bed5eeb1a64f8bb314668b12a57662c0d1e1fc4cd9a8f19a19c66a3dd69f88996e3)
(k 7 12 0x68975354f9ac7f2ec689ca9f84e4d301394bb3b872a1a90d553f3f4244ead11fcbb4fc8c101549a2554a32436312f5348cd14fabdf60738485dc94a8a4a2fb05eaa7698669329f2a4d1444cb12e2c4ce0e309213111965c8a166cd53e28432e52b154875109bb9a43b90e3aac4438ea1d59a9f68bf5c71f)))))))
(br 79
(br 113
(br 102
(k 7 11 0x40cbb65c5c1564a90c3c1663e91f478c8cb8ba1edf14e11988a3c23e32cb8b88c87b90ccc46447ce54a88c5e0e13f90c1c41cde88a47196fbac9d8a907d92a6d32434d1838a9117192329b6fbdc4e51191939246f7958f741d0f9289bcec0fa3ad1d2368c1c48d3695bde324d4abb444ed2b68c6468c463efd)
(k 7 12 0x41c7ba8c8cbf572d11d6087c2d1ef592887bae222067d7eafc43d174794622e7dbae0e41d3b7e887891c662ef521e91a0e2a447c662eeb6faec48d0f1a31f57917242df1196f8878bc0c1f64a9a875264a1c96921f47190c3dea37c6f9211532353c3c4be43070714593a14a444a5819be8b2763211e9d2947d5487d2730d69c5dd6cb))
(br 117
(br 92
(k 6 11 0xd71198b87d29d7e4aca745cfb6bc44294de177213e85f9f666539277d90b22f19272505cb27478fb5189ca2ed738c1c35e56918fb93a2ee9)
(br 134
(k 6 10 0x95c3c1a6a73ed82f7093a47194ad4e4accb7db5c4ac65c8c609964cc9eba99afc1972149df62221be73191115fd4c90d1c5fc2e67070bb3065617711479114e49393988c65964e4934460f17)
(br 78
(k 7 10 0x13d4662eb308f9393241e2e485f6d724e91a3245d2746566df0df6b8df59b341f7276b9270e99ec8c35e4693c65be282749a73d2c2a2cac959af198b92b2667dc860ecb1321972120e479323ec9e8224ec132c90c1c83c4666bf)
(k 7 12 0xb345c919d2bf14edf12652c1c6ba0e14ea0afdd2518d72fcb322e41df695059934daa7608d707953c9d0715222c5b69c5d96242a0bd426ccb30643076f853a2ec13a449ca934cf5167198bb2c5053345d961f5770723245d2183b7e8a8112745e7a5f86fc74a4c5dea3345db9485c5e0e1d465a0f331334457e7d20e8b20ea720685b7c41d761d48b65865a94930b71166c5e328f))))
(br 125
(k 7 12 0x93890bd5820fb275db7c1830d93b4c69939485be45d0d57891a7440c45ec22dd04e9117b0b4d3aa59390313b6f93b2111e0ff414ec9deacb13620e9522213761909b50249d1e2726d869211fd0b07141c9c90b4d3a2772122aaf22e97a2ad30c190b7c1fe4634e2f03090a067b0ff411214d616d34e83f9f4d386c9d96444578909c5ee48e4f07048ec27190a6a93838c852783a8d72d7)
(br 123
(k 7 11 0x3350b119668d133646b31256085cc94df9185cc9495936c124a33632df81899126505322ce4ac111e4d99adf85b5c4d8c13f6562764348f4db060610349d3a54a3c7a9ae2048f4db0449c1cfd85afc5f87d959251832b475661827ea049d2963e0b32fca748936c18684649fadf254e92586b05aed3)
(br 111
(k 7 9 0x2cc8fa18a2c5e0ebb22e578a593b2c85845d973741d02233171474ee330347b3442d1926e0641d7611649d024ec5c4ec0d96e908f5d92113a40a4223ca0a76671726a90c3d9635cb326c53966465ae46536cd26e528f245d1947851647194eb2e06f5)
(k 7 11 0x4ea951d3350721e34499c864e1532113390c9d3a43c609171724e8792721ca58ba3c9ba4e2a32787881294878ba7606f50599965fc9c1323eafca72964f031274e91d86c3dd2d324e182658304e6b374c9c4953a86a2ad38585191ecd0753991e4eb0445cf224a79479252653acb04dcdd0d60b941c53a478479bc36a9d82275723043e94a9d65ba606d7))))))
(br 73
(br 107
(br 139
(k 7 10 0x8f5d8c132da681bec6586fb2e4213ac137e06f50cb6f9a637c40b4e2a32c65b4c65c2e1e26a9b8df9dafe06e90812551e37d9a23c9aa72e95c8951063891a4aa048f275821e44a91ac127487b4d96eb)
(br 129
(k 7 10 0x7a94ec13a42349d609bc1bd8227532bf14e8e866994559292a8f11a4a91e4e88f27443a059a304f72757edf1323791d4788f2749bb35bf472569b9324add243d3711ef706f2948fa7ba64a4645fc95bf0b)
(k 7 12 0x2170720eeb196f51071dc5dbd582fb087bdc9d6587b9d76d3d582252fb5dcac8993b698c1061336764e4cd43e56cb13219a699de4b0b7b9d620f3f2732b196608ee9293995bdc53da618265b4e7605f69cbe17217dc341be9d8789da170f7490b43c275332f226df758eb1322665f2b0654cc2deeb31ee133072832b75a262661624307146bb25290b05f6e5)))
(br 111
(br 93
(k 5 8 0xef131d70b226fb1d634627570f58d9f7470f5688eb90c1c8988f11e737a88c9199ca3dd717)
(k 7 11 0x11eeb226758eb90913116eb8bb2c2a6368991359892a26a1a6ecb1d671ace2ecd07ba2e9d59850cfb81a9c19e6ea389ad847ba6b19979191c7398bacd9a44c89acd035fa44759ea1c6759eab3668f55f913334eb166f513b7ac847a93d75c5d970f117479191c69ba32f75991740cb3608f71197bc5d21242495ef035f871a0eeb3d411ea911a52a2cb223475d7ccf17659032a31b1518db2da31d))
(br 123
(br 101
(k 7 10 0x3ac4e88f338fef533421a7f23dd622e6766ce497897c94eb334fe5fcac9590d22e9dce4435174ae77496690d14f374add64944c87f92d24a8a92aec85eb0f08b8b873548929fd6643c929fcbf86866c343d51954c5d1f1d)
(k 6 11 0x27238932b309d59b045c95e43c8e8ce41c944ad1d43cda57a646889159bf59ae30544da9b869f614f0d7583460e711c67da8d72d310723d7224b0b24490c3dea10b83a5c60c0e3abf))
(k 7 12 0x1a64c996e327e304a947bac12ac175abc265665794e2bc2cdfaa771874982a7698e315245bd48e88b2cd0d4ae7634e2eeb65c3c8c95271847cccfb1332bf3947c5d761397d9d219c9c9c497ba5ca3a68ab91ca8bc7439a1a22c4ad2f748e2e55cbada63d495bac86c3d970710f2edea41c878e583a0622b1d8bba5a622e90c3c245330310389bf5c6bf))))
(br 67
(br 107
(br 114
(k 5 8 0xa30a745dd2d31461333542d66103a7c2ceb4db048b88f7daec81a2ebf)
(br 89
(k 7 10 0x266168bc6c29cfe32c6746cde2657f030d3ad8fe539764a6170f0c126636f521e23699858c11467d23639a665e11934e5ecb2331106d25582464d365cf62eeb216918fa32cd348d4e3accb34d0b48d32f7)
(br 129
(k 7 11 0x60a9c37cf760a6cbb2fc6f8bb8da542edd21bca76087ba3d461ee9b6fa046097e2329aa3d9632c8f5dc5c1829b32e6e304e90f565c5c65a3e2fe3699196df9a8479be9b17e5d94f4dba45d99632d02f592c2c264929eac14d8eb136e90ebaba36995f8e95d83fd3d1f6591f1fd4628dbf23)
(k 7 10 0x37d96f51076fbac65bec758c12fda61cceb37cd36584d539479493ee36955dc5c6594626b6f4e5a65d84d94e5db4e1e28c1767d97b4c518a35d87d45da71b7d8a30a7a9946cb276d37b9231a632ccd91a9c3dccdaf8bb9fbec4e5965dc5dd70d))))
(br 111
(k 7 10 0xeb087b8d4e24546cd1ea44d3628e87bd5c648d0f1c687c84243434f61f0375afc519c638e2e4bd353acf58183a53aa39ee71c5c75c0e72cb11e48c4ace5c612374c6c89a3e7e24e7da0e15e9571bac39a367189591bd6422470744c7aafc1eb5346d2acb1d64453989a3c5488f75b8e2e5151312389b8c89bec91bd5a2bb)
(br 95
(k 7 9 0xbb1eb031fa8388b9ca81ae486a0e2ee0641d0d85c9dd2d3081c4dfa1525dc6d0311b4cc3deae31036099674a1e207231479392248e1f0d4c860c3c74982e5045952ae9ee1f2353874aa49387d2665eb325f030c13a66e25e7383b9682eb)
(br 101
(k 7 10 0x2edf624efb3ae1a38cfb68869baca70d375d1c236957d90d75aee2eaf146378495eb172068b9a327478d1287175792724e1dc8b66c341fe4eb323293c0c50d5f173a90d21b3b0afa38cd3796149420d1f1952c5e72f7)
(k 7 11 0x8790f4e4997ba0e41c8ba0ca71ca8f1274662e29d177bacd8245c7da2f075dbac878fd57848dfaf71d68b9ee3ad1b1d68f1d67b87a9c345fa7da367ba1eaf66847abc3449cc5d1f075db8c1d6c12be2e38c4ca9e1e24e89aec7d8a2a730d748fb0a797a4e91ba5cab93ae0e41c518a760c34838d151bec4e5463ee4e75acdeed3)))))
(br 61
(br 151
(br 107
(k 6 9 0xf51a6fb0eb4d97e659772b1965d9a62a6cb34dee2bc9b28c4db4df70d1a64c94e146b97db9442e4e8d84ea64a78785fc6dbe43c8db7dea13cdf26a91895539236fb04cd34deeb3)
(k 7 12 0x1a6971f681a1e1eb0f71a9c7d872beda641ce575abc10f1234ccad4ecd718b369881a6c7da1e2a63a8f0a98e8f587a9c43d5243da2af65bdc539965d85dc4c65bd446dea46df67b9c6cd598b31f659b34cb2ee422cc3dd6653b341d2774d94ecb81857b2c539eeb32ec539465db8da2df0549ca59ba5a646d21087b2dead12263d636b36f8bb1ea6729dc62ce486a695aa499b95d6bf))
(br 145
(k 7 12 0x86c3d960f5548a966c3dc6a703bc9df6759eeaf24214787a4e83ba5a61217ac3dc62652721ea7758d33ac7eb8c92acdeebf166819d24a50d0b37ad3d3243c2644ebd61e334bf7bacc8f8fe3dcb32ecdf03928b33d4f712aeb0f58f8f5a7c0d4e2067f29ca32bdf6d71965f976334f51f67ac9c66bdc47deed7598f53ec6b8f535d665da5441dea7da2e422bd0f474bb6887b91b6bacc8ea8e6ba9e06df)
(br 163
(k 6 9 0x23d7665c1c2068f65bdc40d36495763944d59703478275a65d9bc379fd66d7196908e3688cb81b7c1aeb3748cb236e37a8999170d7588b24eb309a599a2811364596668c3459a3deebf)
(br 55
(k 7 10 0x7299707196f70eb93886bae0e10d23d531d4adeebf11d65868c4d76df20659847d77031364ad76e5103a78f53a64eb3a08fb17e659a695394335365dc0c2ec9d74ace7649cfb3acf719637d7e95176e50cd4d9965dc0c49d1b7a94f74ace6ad7)
(k 7 10 0x65bdc53c92c3d365d89959b5c5d8bb68a06df20e939ae7a9d635c92a45eebf075c9d7e43cbb6f8cb37c75afdee2ccfb13640d965f8f743d669937daf350cb7b87d1f7436b87bd0c41dd6245ef335f851a4281ccdbe196f71f626cb392b5c9087d946d148666df52865bdc938f57bafc44c8f5fa1e44d76df206598f77d89b32c87afc339224e8e6b34c9036fb5e6b77)))))
(br 55
(br 139
(br 101
(k 7 11 0xbb6ba0c3ad2a19a7599d1a34daea71322ec1f6775d94541aa51a08d242d36b8ea41994a2841bde56879ae734aabc759ea5d8bb5f8bb1cc5dc355e8b1191fadf1d24edeea95289cb7c9aa829ca32f7668f737c292a97b9bf1d2ec99a7685c3dea273351ea9eaa42a68a5d8f79cc65d63ad0f46c8ca169ac0dae8f)
(k 7 11 0x12ac11d260bace30c175abc23d221164652239a3c45922df71afc3ec839f6fd22675916e95c8fd09d72ba55e0a6e904abedae75b054e26439a4e5797208393a74996bba57ed3043d2ac17597e236255d6c113940c41c9d3ae96b847cec7a99a8b1ae7ac6c23e3246582eb6facc608d747913244a122cb32728f38dbebb))
(br 133
(k 7 11 0x3957265c1c07395a069b2068f65bdc8e88f1a281a6d96196a91f6d15db7c2e52e25475b9453c8f37d823a4f565c0d363ace91417491f0311ee55d87591b7ab04cb13a12b1b0cf27a0932e959b5c24ed31be9b2e5d2206cb7a83a61b270cf37242266831528b86c1dd611f031a62649d5989d26c8f81ba486a0626566eb6b84a9a25491e65a0c47a2c549be3051b32c6bb7c6ba3a8f81a6deebf)
(br 111
(k 5 7 0x910d765848b8d16af116bb081659a2a319a8e8cd3d68e46cfb2ee4e3a5aeb3)
(k 7 11 0x3dceb698997187ac1ceb23a669ea75c3d96a7012ad133bf4997189b94e7db05d63ac7d9943d4eb4a916545a2e365abc3d6061cb076981caafa2a26fd7191b34c8b26dee4bcaaa1ac126ecb13799ba5d6bf1361034dafcbb7489b2cc26e06bf136136812554eeb608d311b818eb72a6cb34c886c3d0311981bd481bec0fe654a8a740bad96d7))))
(br 101
(k 7 11 0xeeb322cd709d2067ba1e8b7aafc8ea4e3388b38ccd3d61e6ba9c11a4a9dc5da2e363dcd7444749eea539845bac255069abde1a1ea749ee771d6295ee834eabc3de769395e1ef273acaf418af1f67b9c6cd222eb0af3a8f741a96723dcaf1be759ee811274e5be495197ba963a1c74d4f47b9d671ce49d90338dea75d261e1eac11ea75abdae8f)
(k 7 10 0x182d73ac21e7311139a3d9ae3044e6a8f60abc475be6b8f51ea8f116df71afc1ee336368f7184cb049713560a3dd63a4eb6b92311f3b1ea6899a6bc6c8c982eb6facc759ae3043ae0e14c8b74ae52e276b90a6e92643ee4e3edaec1538eb1cae9578c1264a9a1a5c9aee95fb4c3ac0fefb3d52ad76085fabcd71ae39bd4eb38dbebb))))))))
(br 107
(br 122
(br 101
(k 7 12 0x11b43c499569497646c275270f2ee2e951ee8da663dd174792911f175d88aa668baec95bdc1fc679bc3d2611ef755aa49f09f2ae4e2adee12a4c9be3687acc4388146cde0b51f4999ba1c51d4f9a9539890f998952a66e6f4791723c09f354ca753f03)
(br 96
(k 7 11 0x12703043a060610392a66817788dc3c92bbc8f72a6c2653623a99a4e2d60753409354e84d4e693bdc45ce620e4eeb22e3a96a4cc0d1e9f24e06f3992f6b4e9252928713a6f10e37a6636b31174a89b25636bb)
(br 93
(k 7 11 0x1494d4babbc3796a45c873eaa41ccea2acba2ad295a9034cd4b7786f52caba789312d4cd0332a826fb7b944a9ca1bcef25492b951e39556ad1298b92d495cb070779ca599bc438df175683792b170b5558dee53bc37c0d1f1b)
(k 6 10 0x27deeab2cc59cbc3bd3659c6c7789d2ad3e5d566ad41c9289b2ad32132eb3dd3e13b2512f75a1e253257b8a94d63699598499fe2e0994e88126e9f13a9347c944c89959c6e06bf))))
(br 119
(br 93
(k 7 12 0x266e937c3056641a67291beb90aba5e9b60c342d50d4dc6c8ca4a45492b94ba4951b5a91b0c18ccce1a8f22a8d91b3e856a3e4a6f9ec43c8cccd15479155c8df949258688ea4b334845ca1b3b2ae908e90dead99ca51772a4c498e9495217285aa3e36ab)
(k 7 11 0x37c8aa2274a4c8b9ee4d5156f92eab08ac5dd2b31033dc674bd1b4d89313a8da6c9293a8dacd5a13a8aa6dbecd1151045ac650651d351be4ba046f92e6f08713c7fa59298ac8c90895396524853386a4a8aa0c8aa4a8692526843663111cb4d3c91513f2547c0d3611b435333510346c94c3532e50992744c985ee099438de4f8d84393c4e99e07252061fe364bc5566c1))
(br 125
(br 134
(k 6 9 0x32d3e55c9c8384fa0c9360a5c27c8f928cd8384f10649a7d8213c7765bdc22224e0f2d3951e25496a66936587292a9360aec4bc0bf3349aee0e25e83a544aa7d8224c49cea3ba7d96d3)
(k 7 10 0xbb499a70f069cd6669f1764990e2ee525c9561565cb7cd34fc84609a6558609a7292ae5612647956cb548cb14347aec49b4e2e41cad32cc1172df34d3f151761a69727c50cfe24c8797aed5a2529b608bb176ad04fd0573071764fb062ae5))
(br 123
(br 134
(k 7 11 0x749826583a51b5fd2c4bd9a65cb5333504a5d649a6582e50c10fe37b3536558499fc2669669cbd663a48f13ac10834cb353e1327f2b2910ee34d3e265669d18226c913d9562cc9b0eeab4c9b44d8e923d56a95fc9441d0614d839d2835f9331254648dcc51d47c0d3610624e97a57594d5d29f69881a3d961d29f23d56b5)
(br 114
(k 5 8 0x2b474c7410e5359957251364b827a064fa6c328e6b39289486d4ca6e3ac1)
(k 7 11 0x55b2cbf54855afd662d53f3540c658ab5fa562fd2b4f84a4ff4f0a5abb29a7d2413e731fe6e94cac4e95694afd66136c113747b2cb91364193749afe07250549bd962ac55a7c1968123e9b035a89321cab23a9f0a920e9a5265289a3ab3047d3d0e8e8658935fa043c94a9d26e8fa6c0e4a26cdf2fc1d5028f17e47866aadbe252930de8f11eab65aa42ac9d5facc4093a558c12d51e6fa7e6b19)))
(br 117
(k 7 9 0x2edbe5aa544b56a1be670d2664c91d5ab94528de3951549c5c486a6395155c8b516a2d622399272d12639a233386a7c16a8f4644cc362208f8ca1abb08f9aa2abf7484f84fa3e6b190b53951f1d11e2fd322fc9b5ac35821373111e5cc65bf03)
(br 116
(br 129
(k 7 11 0x45d3337c4e91eb50df43a2e1be811be5aa3e7620441a3ceb3503aad46597edf23647a666a0b58ca3e9b111ca09f699965d91f4d5a865a6427c9b2fcd2acad66b0d2764ad31ac89f37ca7aec3796a6fa2e8f9ac546090d275a64647711e16c834ea7d960d34f8ff6b0dea559891d3d0f11ec14d83689d54a1c9f1325ad3ab326cb59be9309fa79268f5f8498fc23e7626c8f3a9bc8f90d46cb9a7a1d7725)
(k 5 7 0x23672c748d84bb4cbb1ca9399c344ccd3869ca34e2f15))
(k 5 9 0xa0cdd831508ed45830d04993eb321e2d49921d1e9b6089b2b48f5dc945d88f5a89f23d3311)))))))
(br 95
(br 117
(br 67
(k 7 11 0x1e283c44609225d95b411762ee22d11de899c644606df13240e2222aef25f03a0911689bf230e922a78c450745838e6249e6af5454274959ac453241d1168a7c748952444aa7d321a68ac1da30d0f14fa3622ad13bc4cc360e344ef40dbe43cf513f0d608ef11e8ac0c5d93ea389f93c35d225c87a2c879769511e4eb441a45b41a0669a7e22b5)
(br 79
(k 6 9 0x454e31d2f116a23e86c452f4ca5c4c96a86a5e47c34d6b0d888992d5d3271274645ac358211f3574bdc2662a264869d6221f4d114d86ad4511e27511d25b1186a650707)
(k 7 11 0x1d2f70df4a9073dd172124e2d48b7b8a387545ccc556224ce8eb583c3422c454ea952660e41deed10789d5294a8e34c9130ce834cc8b8386f9e48b4b8651d281435eeef2366f9d278899304e99b874a0d0312a4791d4cace4e21a77b042a63ae97b89b122898d14850d69a2c8ca3a3de4223da2778d14cc279de455169986a0e0e6f26e3d41bd671b1a31137e4e2cd1b0b322ca99aba5eeab)))
(br 122
(br 123
(br 89
(k 6 11 0xea98a64245565149d46c48aad3325055c9c6192b0446d32136a7c6cf13dc3ca793240d272a499929831d0d2558ab488f13dab445d8224f317e84ec9e4a9f)
(k 7 11 0x8dc7450d22ad07d778d111b98bbd033780872581a3cb93c53e9b0de13d328b84793a8368823e9e8326e9b81b2c928c115b1b13e56c951d81894ab492a36997789f6887f22c40d74f11fa8d99646e865f26a9295a8ec4e2e9304893efd98892aa48b11648c5c549364891622c8ea4a9137c0d1eab))
(br 113
(k 7 10 0x3f4609fa9749c3c62e43893accef33c6c4587d2d44d4f68ba68a6aa4a4c951d07b2fcd53222c92bbc16d32574f145cd50e22c2fa4c2da1e2f0f10f4391b22e93d8c4bcfd43c3e62304cb8c827a1f17107270b633a1e4a45c9749e3b03)
(k 7 10 0x4a576d110f19e6e8b93547448aae4e43c0c27467819039791719c878d878a365913a559175d86720678a1d174312978a36b356840e6a9d12587a6621e06812ac43c6d821273f2524552945ccd1b24a0ba9394aee0eef)))
(br 92
(br 123
(k 6 9 0xad77a2e932ac9f1fa74838a4c789bd5a8b08b55b7c4d830c35173448bc0d2622c23e061b61a9155847c0d3f25)
(k 7 11 0x10745ab44551622e1a45c8781ba456821e4b037eb8c176d17e93578892ba49b38c1fd224590eab81b7c4b8bb26627ce315838499fc9703fc5c774992ebb11baa911113a089aa1e9e8bc56868b5689d13643d26819fc9709399aec999034ce6aa28565354a50f4f45e2a8b7481d2ad9aa8a8aa2cbb26c22c9143aadbeef))
(br 77
(k 7 11 0x40c10ecb11f137e8117074764241e571378b7c8d98288a8e40c889d28dc3c87b7d0e37d2e2371d83bbc2ce6a91881a57355589143d2626659c34309be9324a6faae8e1fa952a4459526fd1c659456fcacde2647524aab07592a3d3e494fd24b0d078b2e1b2b89865075235d23a5bf3526a869be818265293292d53250df8191621a4792d523c449a068f4fad63af7)
(br 72
(br 142
(k 7 12 0xdf032933351d4acc5dd2718d349d3543503658932268b0caa96fbc46095a195326f8650df9faac2a893accea8f2d219475acbc5d23a4f123c6f9d2ab21a7496665a282a51774a0459a068f1be93a0654aac369033a903156a932c364af723643d1b8886f1e28dc5c7baad5a2cc5dced171eeab748f11e30f4cd0326aaac6c40d568dc55322ece3097a7925515ee9328a7baadbeef)
(k 7 13 0xd338c0ca8727c8f2ace310ecb92c0c12aab6f8acc949571bf4819be435c64444aa1b451d24ccd5a6f11357e82accb8b8b34ccd61a08386aac1ee561570da3ace4af722e4e90d7192d4348ba3286d15157887ec5d0d1be3061a23c54916ab7ecd424eb39a95286c95ee43492a1af73c42ad825060e6fc55df13))
(k 6 8 0x95166996988b4ac49c5dbef10c15d8936fbbc869fa928ea24e56126df153258ebdc699766f87e932d31175db7de215b3f37dde87))))))
(br 111
(br 93
(k 7 13 0x13f2145c95ba4568874d9133b89da8a814a4b92ae5626ab96892b47d0711f138bbf4439211fa4c62ad122b075c89f9214b53f36a1e260534fae4346c27eaac68ca64efb11947cfb0ad90c4d0e26a8f839a7e571d2560499fa1e43133b84fcaca28a0c55454f845a7e87899d7218392b47c49c1c1dc8f499452d4df138bbc424ee644cde12937a1f1d0df133b849ceceb44e2e24292d2e0eef)
(br 101
(k 7 12 0x938eba455bf44d90e558f70defd3c419dfaab958fd8ba547e9e23c4ce08f55c75ee3c51d1e2913ba421bc939e27baae5621e932ae2ea9056a1e2a335ee04ad57473dd0f98a6c24c877189b10ead2566755b35fad10ad438ab21c718951b5562546d43d1c8cbdd3610e28e6755bf59a23e3b0313a07766a4f2b0e32ad9a93c942ace324687a3a4f31247077e84793aa57d92b475e29f)
(k 7 11 0x10322a7892221c591dd5a25e3aef08aae5de25dc647a7c1ef3b4a494c1c99378fd4550e1fa75c1c90a2aef1fae31155cbed3e41cef8eb4423dd645c4f86d56a1d723ac8e91d3bdd68f102778f74fa6d8210ed12327e90313e549032b7ba6c15a4fcd433c95fae315215a8768bed9aab)))
(br 119
(br 93
(br 139
(k 6 9 0x93072a4e0e2e4f58da3c478971fe868d848a0cb344cde21e7f1dc67143789cb133ad26ad0ab7a86f27dd6c1)
(br 131
(k 5 8 0x44cee44d1f4b1ca3951e8325c4a4348fa8f4192e93133a592e9f)
(br 75
(k 6 9 0x116444e911672ab526304a31d260cccdf29113458f14f913334eb2b4c11338e957899d6e9379d4758c148872bec56a2d72ab)
(k 7 11 0x83145478f58d8ad22a8eba5e21d313136759ea8f949bc26c92bd51e0dead23ae9445e3470de5c9ea66824c8f37c6ce92890f20c9f15a495462671d44dd26f3a88310687a4c24d5a44c9b5189b2e513749be5246c4451668ae5561e28688f4364a434f12e6222671d08eb9666b974d3422ce95caae8e77))))
(k 7 12 0x12e22e8f7588781b0443515ba8da419e28ea364764a1ef292329d38d1b24222d1b94bc55a27c92a2b0f020d46878a8569ca617b8e54bc4cae886d1d0f9a947a2888a654172bac21e8704cb964af7279173dc7293587a1cc224a672360cf478c83a93532a82e592a1e06103a0a1d178a9314bbd582b3))
(br 123
(br 101
(br 71
(k 7 10 0x92a4f0d2322648392c0c45cd17e9e226c3b93691869138c8218b654c5c309a22acfe21acc5854d938309d633037ad1c2a4b3346622643bb44b311b49c5deb0f0ee8b8818187d2943e932f55989922e45cfb250a9c64938ba9452936b52921be0624cab8bbd5531d)
(k 7 10 0x1668187745c98c0cdf471a2598d10f598c0cdead206598952cd221e3032cd5b2f1133364a4a5e226a92b4494cadfa4ac7e91b68cc468967250b395ca5ea1eaa92ce3a0eb0d49c5652986b349492b68bd65e0e66f13294a4c3c529668f17aace1e7f))
(k 6 10 0x45c4393e434f54c84fa1f1907fa4a3223c9f98bd62ec109f43e6a869ea3d50d72b4445952688fe1a2b93b892ae55625452ae52e3ed3e1567f1d22e61e8712593a3a75a7d66d3))
(br 131
(k 7 14 0xe510f0d07f49c5c2d45a9f6a916a7da547722e1a20c3ee7e932ce24c839fa1da224c750836896a7da1dca12d476967da4e2e8f1425a88e4b9f691a7c44d0e39517529d61f648a558245443c342b481528ad8ac5c7d88aa4296bed0e242ad282e98bb9572d3041bc64e19af124e8a93af55187dbc576cb)
(k 7 13 0x444e93f48e8877ab04eb2ec479661257e932cd718fb1d69d1fa7dcdc75b8da640c93becf52067d83e89d4cc0deb370fa4c9f6f111d788677ab8d9603f8ce398def5609d2b3078b355ae323a3a54a75b4c939277e8bb10d69c9df610e93c0cbb7ab2e2e9f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [] [121, 115, 103, 97, 91] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
