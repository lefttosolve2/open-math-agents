import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3`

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

def rootR117 : Nat := 0x2000000000000000000000000200000000000000000000000000000
def rootB117 : Nat := 0x1fff40000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 106, 102, 107, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 98
(br 124
(br 96
(br 125
(br 73
(br 83
(k 7 12 0x11f2a689cdc23b031bd1c788e611c7316e4a206733f23a769479e9334fd5a1cc408e70312989a429ea14f1a691f16a3ca041053b8ba3e1067eab3c672670b92050a7892b1e3474dd339289baac819cadc11f27ce47940887cf5e223b3747ce6cb23a28f530b73f898ad2729fa8aed476420e7470ea1760256cfe0b1b)
(br 91
(k 6 11 0x1052553b474dc4ecbca5bfca3877a59479e84713e6e1dc4d93e5f0f4044dd563d48696503391721ea722e49d42a072b)
(k 7 13 0x256ff2569cc3c3fccf1f1027892b4ecbc78a364093a3990d47486a3a7114282a75521fc4f1cd3d1024e8e7055691d3d4928e678a7492ae4a99fead33d1c3d9961ed3632c7b7a84f568a92be5609e7b46c5495acb3bcdc274812f8ee65a3628a9d2e4f133840ce494a7a5ca4a3c4819c99d1b1025cb2c206722aab93c65f8327897d44172853c4cf4506740ce482c6e562548ec85ff17)))
(br 65
(k 7 10 0x3d95d171dc3ca0a13c428ee7b9b8f540c658baac789564bd021de6e139b59962065e4f4ae2eaf0a3ce626998392749920aab33881c84819477ac4e862649d13990a0a9b3db1c768ba4c929485254e50227f1313f86a14f128f030d7250ee3690263ce4f644c78972a121f3b14d8ca524f51d8791da3c0e86a7)
(br 57
(k 6 10 0x1fe4fd1f638f51de6eab0ff55a023d55a9b0853d66e47442ab66615b3f51e064ec828f24accc4ac7cce23a2b6433704ac768f33659192072126f1da1851ea6cb47e36a7)
(br 129
(k 6 10 0x29c4682e9da40cfc8f9054f6528ed1d4e4742e5424ecbd6e7b13a2fd324cd3f2ce9fce499add433b853cfcf6ab1434bd6e4e4cb8b832d099eca453c768e8b)
(k 7 11 0x5baac2a495538953bd6e7b05ba147b2c87b56a6c1fe879dd563d4a12ac7aadcc7458b731d36065458ad4db1c3fd4257ade660854e4b231d5a9b1ee265313331d375584da156e2549d22cab02da14b29ba4855a7450a2c4590a2155a9b7a99663)))))
(br 95
(br 129
(k 7 10 0x2428f847c7e4aab2029292550d2b8c84aa8cab156838f88b20cab3bd5c23a80a3d564744786d46c05463b5063d48ca4b1d4052b45c9c97ae648519496862347d23e2695adca188b9388334840a0c40a2cfa49d3f23b4347ce6a7)
(br 122
(k 6 10 0x20627370a39bc7c43d5d8c984465214749e1470f44dda4be1213a40c651d5ad2c4263e730a1274da4150f4082760b1d404a1c3d1727)
(br 80
(k 7 12 0x11d43c8ea1f0d1363bc7c3b656879194350fa198c43cff8e92724ead0ed3fc3e1a7789ba7e8dc954b14ea9149233450df37ab93f23e4b278086f19c9fa3e3ea324e1ec872e8a326c9da3895c251d0f24790e49cf7735b88f1562b51ea918ddb1310986895c35e2f3)
(br 143
(k 7 10 0x3cd2aa72ac3394e4ac4f3ea0c3ce6e20d4e9b0f32548d2788ed0cf39f9cc4d8e6274a716a81418997996c4e89b2ad1a23c798e68754829de62d4a741c3525409a4559e62745ad2c4ebc50608d56a3b433cce677)
(k 7 10 0x49454c74928264ad92a0e12ef0ad3988b519274192b7988b20e1e3cd2b78c3443c87c34f75594b13af1419e615a80c6c80bfcf33990f1e75d1e623a55a648ca75074b0834ebc4475fe2b4f38d9ce9277)))))
(br 120
(br 149
(k 7 11 0x6340c830ba494ed658a69dc7f8681de1a954153a1b4ed0d30d21292a1a82a756a1dc8f1e70d24a84b2d529321a4361232c8392886a0e2eaf0f320d0e494ed4cc833ce6e434838ba6c4d50d4a857a130d58894c3c359df092130d9e85cc360aa7)
(br 140
(k 6 9 0x11f45c4dd0d419968b89d1030d1033d53c3c24c2673d50a6e6e102b58f845cdd964d45667a2766b1f27b270939aab224c65a2c779ecdd4ef3)
(br 119
(k 6 8 0x29c47e7aa311a216a732c5594e51c7e7a2acef3924e14e698b9351461a54f3d8f88fa9cca45cee83)
(k 7 13 0x22e1a5479391b107278793779c345891751853cd5e64e5254d50626aa332841cbc39879dcd26425068724a7ea1a953b93524a76a6a8321a2ba40a9e6af34d92505c9b410e7d79cd475ae90b43c9a8fdacbcd0240e8ea713914e51d1e0620c9b2ae9328e1eed16251865a8d0e3b493539524bcee0ee83a3c267b1f))))
(br 135
(br 83
(k 7 12 0x102930464f53ca2de61f51d3d479c3506b10f3459265588190ab14190324c8688b24eae23a34c36862ac819cbb4f33d23e22e06465392568c8ed8fc6d261734341c847a89d4a67a194ed13b1f0a11e67b0da387aa1c935688b0a93cc8636a312bc0a4e24d7222c8324e3a1a4b98093540c9e937a6c9c40ce5eb05055a053615e50a8d0e2ac3c881d35395aa052640cf324e81d353927229b6b81a050713)
(br 101
(k 6 9 0x3dc770eef51467b8ef0d12b1dd2a4588322d461fe671dd26b51424d87d20c8b5187749c249ca0610637c349bbd5462e45cbd45455213c559cc352717)
(br 77
(k 7 10 0x11f16e3bbd48d91394a3f0d25e46c8dcae1a4bc97cadeb1711a79a3695897cadea20c851065d24cb78991b8fc24286564bc286860f2f597d2d39156852c8a311a3cce450aa49588d49a8689a155a4bc851461de8695ce506ed)
(k 7 11 0x234875a88776a8c2adda0ad4093d6a931562d427aad1b16a2d50240c84aa53a206b55ccad26770ee3287bad55a1960216b578c8ab1e693116a37a9191dcf50ef0d10dba8f51470db5ad428e730912655946ed8f81eb6b278cab51299ca5f0907baaca3278caed8988142517117a690945eae424ed13a19d72b597a4e5683))))
(br 130
(br 101
(k 7 11 0x106236b54250f2f1219585cc94b5102a78990d405254ac770b6a78dd1c9288ec3666496362e44090d2e66684a6c2d509319068f95bdc9591d46c8496a2054f133a83796af741849ad4a75692b424b51338ca2c95a9de73708b23cea2e4419751a20d0d2e4959254352b9ca3cde27b474ac539373940854a3c5395a54a0454ae52717)
(br 122
(k 7 11 0x20d2647d34175271d4e4868eab10b5498833cd3649d214ac466664f64ef34e54e8109ea0d724e58e272ab29a49e72c727a9ca3cda0f39ba26c78e851d072708393a573986a844792b499398486391e7911e49aac9b94d9fa6a908558f3339ca054e21c8f24c79a9a47a72815aab429e6a909355693744c8993d53c9de60f71329e3a14f3510384cf6569d)
(br 129
(k 6 8 0x835ca3aa71732b14649939184b52f845d5b39256b5478c72525c98eb5418a39ec5b0ad49aac31cd25ca0d4f13)
(br 87
(k 6 9 0x28c4355a9b1014763222f3986a0c565025c8f34e61b2b1e61033f20337ae909256b5a583ca4c87548c729c84cdc4958f47107179c89b9ec9b98ead24a84a2e9b13745d3641cac6388340a9f0313)
(br 80
(br 171
(k 6 10 0x834642b32547447c9eba23b0d9cd0c8095a1270121a21e32f3538772b5010be1bd592a8f35cc65073706f799065b9091529d24eb949cac318ad518772b52925656ce506ef)
(k 7 10 0x46c8cc9c85a362324351941a9e4f43202569e64cc8b3cd364e52713d064048324e9cbcd4f3712753a663dc479060dea5a3d272792a132b24a99a4e95bbc153254a67e50c8ea533f09b8d91b808a979cdeba44c89c961228f25047d0e3b5d938b70839b9de24c831ee261b54eab15a434c28f09b8994d53b1e7373))
(k 6 7 0x56a028cc9c4656a53879a9e373726ea386f2d45aa0c5ca9e4f2b22e2b64e809278c853ab456c04808a78e8a779c666e23c93a749ca9c29c8f37aa65757))))))
(br 140
(br 149
(k 6 9 0x10d93a0c2bdee113a6a4e4e81ad49a8899ee9d8ea1b3314e18d1e4d91623b4b4991d49d071723a4e95a15acb468cb2bc35a4c1ad1349c9d035a88ba4c7b94d40abc595272740d0725)
(br 121
(k 7 11 0x1433724e107579b8cb08b9ba8493a5e28e6e83aea644991f3dd374d85ca1b1f18e49cdd06172f74dd973307b04f9ba4e938992724e81c7c518c713d27374192f3dc9784f9ba4d96b5027606837e903a893dae83bc36668d8932869e9bc2868689a0e4e4cc89d7449c9c7a996204c759c63c4d26b513d44c87aea866ea7)
(br 128
(k 7 12 0x53481881a4ef556a3aa712f2075720693a9cff8ead428c9310651c2c30c4e6e23e4e49c7f8ff519ee89cde3a0ad478b549916750ba99051a4dfe28e3e899ee44e067d1968fa068d9ad7428e062d4ff2b2f75089328c51a0c2dd4249d267b1ee90bfe6e2845692a2854690cdd4e4bd9725)
(br 142
(k 7 11 0x3fc3fc93a5c7c49c9c8fc0c9fa6e97c4c419ee3ddfe32e060c74996f3f3de272512641837a6c3a8de7fa3c9ba2665a4c278cbaba0caa23c8324c13d275156c5c4d90655865a3c83ab8b52ac6f3d87340d264d45d24d5b33142418f540ca732d1f1fe8fcdd4614e8b0fa3aa3c4dd1e22d4eab1328323e65a356223c8326e99b2dee1f4132c72794e831339b8cb7b9ee275d)
(k 6 9 0x14b57497c4c2d4cb174aa24c7a976bb1713f32e2e4d52931e3f031172d4a7ac827a4c21cba49902b51353c902a77a8813fc8fa26932a48fa27030af40e6a2ad267fd54faad)))))
(br 155
(br 90
(br 86
(k 7 10 0x40927133dc5663e8d88524ccb236af89a13350a32ad061dd1328d1a0f6c718d1e44c7749c7485a122044ae3693ac8939788f102837b8aca126d126578876598d4725216a5893978935185d156932062739)
(k 7 10 0x23e89a1a830a386bcc4294276a1b011ee3a88d9cc8fa36938095952d1722f2f3dd06770cb10d65abcc64348ea1b01499091627bc350614e7bc35e629c41a8449c769724fa4a4c49b2c86abe272b1e61e7138683b6031f4342d683a6c4e721e693c041ee6623cc79cc4e3af5))
(br 80
(br 121
(k 5 8 0x63c744f4f79991313237bdd3dae9330c77aa9e730d1ea525290b742cf61b09)
(br 65
(k 6 10 0x4cd1722c63a9c86a2e47612459324f49ea4289bd54e5d25645d0d3b8611724f435362128ed2c84a2f3d485ea6f13253a4c425132ae9645cf70ad10ef5318b92794f13ae92b2b64eed)
(k 7 11 0x212769398698c8693a9327aa69db131563d842a6ccb318a726cf55189d49917264ed29e271d0933b8631db1324e5645c65c7c49a8e7694f139e92f4f497c8414ec789c7429e2684ce5ea7511d2270d4c890a3af55392b0ff51a6e4a46c97a4293136959217ac4ddb0127290887146ff08f9c88f5489e938487711f1304bd0f13ae855c74f54250a6324ddaad)))
(k 7 12 0x589471f146ef3d47ac4c7a8a7898770fa4e90a3ca6cb31d2723c881589467b83b6733d1da3b63af78688b994777791d4e62645d1d4849cc4dea831de29c51a0c92bbee63dcee1db133dc469635d1db1b4d858d7489bb5eb010852361228d133e91353827a26a7408a19cca37f88f1210ef398f9ea79106f710b1376827c4c47a8d26ad)))
(k 7 10 0x23aad1178ebd445e4acb10b15651ab64aef041aac92a3a47602933b88308f24d8f1d7a8a32ac40a3cff12541b1d5b1f26a9ca4a8e89d1272faac498c640a3c4191ec7569397ac4c8ba1219c631de3a44d6e20c5151d2e5069557811e26810eeb90ce438b93ba742d91310f090831733a3d272b))))))))
(br 120
(br 121
(br 143
(k 7 11 0xb92c44d51e4daa4a38792fe6a1fb394d437906aecf55e4c547204872541cce2bf4e9393f5351524f09d9aa8f0351a9c4a8955389b29d2f54837906952e6875791518d03518434f73f28c81a2a53a757f2510e15940a542067687418274fd33a542e99687498952c4b38fdaca1d1e1fa81102950fd40ac54e4dc9b9f48ca9c83519152929ac344565e94bf48d89d20c7b9fc957eb5)
(k 7 12 0x8292aaf425034dc57cbc658bf32cba1535d0ba9d9a8c329e7a26e4792f6597eb51375193726ebf4eb0c43d1b9b89340e4ea7a6851a9b271972f9289329d2f0ee2a4b52b2a749997377ec6408b8c8ee1428b4d845a6c7782892a84775fcde3604e9174d9ba771914e5fc6e1e564a6ab287105a69519a8c32aea72d6b3370a93b8a932d0e24a84a0c426e6775797e2127953d1e570d))
(br 101
(br 135
(k 7 10 0xa35acd49c89da4e133d0a74689bad4c32e8b128c498752052ec310249a9c2c4da469374c4ba8ba6c6424c2556a54a5c8ca9e6a25ea6af4a3a9ca9186af9ebec0c69b2729a9de361173b16251d36321630930e570d)
(br 100
(k 6 7 0x23d527d207211f7150a6cae6e24df62a5df1b09326d52579030ed4da7b095191508976857bb66b031da9ec252f1f)
(k 7 12 0x46c848af226071f082cde360ed5a95e8926e3e09714e4bcf6071f12544c6e8e7516a9b903425154665e09b8acddfe1dea30c640a06af1de20606978f88fa5c81a8c8fabe8e831da21d0510649cbe124550d414c34244abb572254619e54e0ed3390d2128dbb50ea11024aa0a58a9c4352a3b65e5350d82a5d6a105434ee9326e9b1861c6129720a3ca9d524950920c92c0c4ba7a3e94786b0d5f2b)))
(br 126
(br 100
(k 6 11 0xa91565fa742bd213b97e298af2d5069713a5496a2a4f24391e3ba4c9792e4bc8f8ba6c8ba4a4e525209174e52534a8c4963620c90a4e2eef)
(br 65
(k 7 10 0x3fc5fc0c224ad97f47939378bc3414747868b124cbd8a8bd2c46516a770d2898bbbc5896a518691f45a9db59578ab29cb1162970d24297aa314e7697245d6244abc2fc9dab3195889728d12b5aa85aa5c225264aabc2e62e5aa743c93aa728e8f1f)
(k 6 10 0x4994653c7c0a6935494e4f424cce8951bbc28d1b86a3ebf22e43428ec7177785194c771565a94657a243c92e5786f25d469b14e2bcb528c4b946b1298ab2d4ee28caf4499e3f39)))
(br 91
(k 7 11 0xbd494ed1dc469da894f424c44bb62efb0ed5f94d538a98930f2a3ad9274c686a7262a18939669abf8684d8eea198c4be7b03137090966db3da684ddb5099c9194f65e937dc3c4f642127374ce2a22e930849ee5f039284e5271746c0a6934ec95dec9)
(br 81
(k 7 13 0xa124caf40d1b0d3250bf2e8bf29ced8d8832fca7a6c3c46c53c9c2f537179c89b1365fc6e1f0d109212ed418ed45c1c67b09648638d87d20610a3693c631070384cf453a2e13d1718e130d0a63253642457a546344bb6721365f9d48311b274d25488ba6cbf31b264b1f22e496122128528484af5062f486a3e47e161631f84cf44350a4354249a2672ef)
(k 7 12 0x9d534bd10929c9395992ef12f2c69a5ebec778255f6779743be9ab595c54958ab26d93250ab3b93626321539257dbb4a387726c61a9c539649aa56568790f14f2b58c34284b15a850d2e63082cdd6a9316286b0c21a955c95220c1034d50b0c205064e94d274ce935ac965629c86ac4508ee434589de67449253b44154258c3656b59c88524c2a5db1f09d5a88ba12931271f54c95928f))))))
(br 90
(br 128
(br 86
(br 64
(k 7 12 0x12f49449cd424c8fa5ce409393d466a13b4de362164f699291349444df70d2b655c167224d192ac49cbe2b5907bd7539929133dc57ce5519a85b2bc938a9f446d7e89842997137b849aa48f9cea23b463c167331127a892f8a876d2d052969bc4e72f5)
(k 7 10 0x3192f3ba5c55a36930733dcee36a3c26e635191e790b6818a8afcf70f59c9e4ee990793b81b6b28f928428f246cef1da48659884de7e8d8f28f9c9254bd39454ff2644e4ea3ca1d8ea11321f52e0ee509ed1e1549287f98f1f9a9f49a9927fcc50e0e73f23a98c6c92889d75518e95526a9))
(br 118
(k 7 11 0xee99146a108f5088f5191d1dc4dd163b8832fc7787a27454ccbc8992f44d1f81b2c2152a28a853c94632d1d19695d165e26e9fc6465cae271b23647d1b3b820c8f4999609647a4c8343a665643deb39)
(br 142
(br 76
(k 6 11 0x9ba8c9fd2c8dc4c1de6ef71163bafc20e6e429133ed37498cb24c8f236975498e2fc7d8939bcbcf74594b236bf26f2f3dcef450f7a591b7d849c6e6f150fb4987dc6d2f3b88f1ee8b1dd9751)
(br 146
(k 6 9 0x5d2963dd3752ed32b08f3ac64bf08551879cdd16479632563bcdd2622c51a4ceaa915623d5211ea95a52a46546c9)
(k 7 10 0xcb28c24e3665aa44deba57636a10630928b4692a24c8f16251a343ba55921e65d1dc519e6116b13dc47b25967d548579262be36a31264be06b70b657926f33cd843d52b798a9658a2a2b2f1167aa56f3162b98ee95c6e6e32d2f25e9bc6df64ac7711e7fb2c398b0e1d1f2f25e24ca3328af95c6d9285)))
(br 134
(k 6 11 0x65c6d1f236fb065d15323cd0ab099465a3e3ecf74164a21cb9cdcf715992a73058d9dc28a8579849d4257d64f7928cb8784796e65ce60a15eb77dcac5b9464c5454c9e6264988a3a2a864abf)
(k 7 11 0x1612367708192c64929e6bf2722a64a550ba929eeb9051c9de6226819cbd40f795843b2e5f15b08fb9c8a911e771532b929251358a8658ef1b49e0b6120a46cf32e8414a39ba4e4b191e68f851bce4e98a72f5ae9f44c90f465961f48cd1489ae5e61dd2b9c8b92bccb8290547d274bc46e6f1915e204fa21437a65732b2fe2a1eeab12aaf1160e7454e4ee9932432e0a7bae64a25f15252226819cdb5ea8d)))))
(br 88
(br 126
(k 7 10 0x11f1064e49ca6303899de23c2da0c798af41cdc2ae72c98f8b0cdc8fce52923e89a373165a2411f3f18cb644e06bf1fe7999220ca72d85396c53bccc98191310737266476769ba9d5e4cd3b4c48ecdd9719)
(br 101
(br 134
(k 6 9 0x99bec4766e8799453430e8a850deac8b3399b861a2c57a0e1f2b079a14999ba1ef512b23e5166ef31470fa691721cb711698a3a47bdd3319)
(k 7 11 0x4d5151133ee6b3912b89a1e8ca0a4ad198a83991f157aa348f89a9f4ca1f512515318c9eb5d2521e715b090f4144788f3ec56564c48b99279a1f458c9291024c90346c640e64dd1e5d1f517157ad344a95e10a44aa415d126351839a554e1f695c6c43d4e29e6e734595719c9bbdc33a329522e46e6e465eea91ea3de32454f79ba2d1f1d))
(br 121
(k 7 10 0x14d18f1d5090a4e52b57c4c0b657c555915f45a6857ade3b1908131d4229d1624f1510319478850b751d34fa16e40adb2928e40d142054f4d46897b1d371139f88b9bade3af5095a166e4144e542429eb37a38a72bc7aa3c9ba150222c7a9cd6f0d)
(k 7 11 0x1033d44197431c969ac74107377a8838f8f523e2623a8523af5778899de284af86a2672a311e1928f2d82ea2c86861cdcff8ea3c868ef8ea8d4244d5e146c922677913192ef8ea1a891f664d845791e539872b42c6c958ef0c7138e9573ed0f8691d1dea35088694713578a73ec324f713818731f50d08faeaa31d0a31cd1a0af3191685116998ecbc2c88f2347d0c68510a3ea2e3a29e1e64d35eab7))))
(br 80
(br 86
(br 156
(k 6 9 0xaf25c3d90ea3226b723619c82a271b4988da4c875b843b2c8357a043ca7e8da1247d1723eadc253fa591b4266e8f10d42515438fb067a3902b5c4c89cbd5ec7)
(br 132
(k 6 10 0x12b0d33723f5518e77895a6e31d0e5d10e419a62a2373786d2421cba31cff3a89d2aaff34c9443596174751a64b31)
(br 138
(k 6 9 0x40d341e440abe9af51062a4f71d0b73d881498a931d0512635879994c646d5263d350e15e8131d0669)
(k 7 12 0x1254741948f3b85fa264f4098f310ed3d63243485a1b3731e4a23e772168ca3e89a1e8131e620cb0d2748f31e3b811da31c8f20424d02699288da4c8f8e84b994c723c9311e5f99689a0662a9034bb49bbd6321534be276d21a8d92f49e275992847c948d9fecb3bc5fa972b25efb13a8d98f130bf3de1a3dca37f92f3cd1b89cde3b69))))
(br 121
(br 134
(k 6 10 0x125010e7b23d7f3792aa494a4a43e9b152367baba526125352987a148da569f91323cc720a89bd52b9ba1f39)
(k 7 12 0x2fca183dc966f19272f524a26e63bd6721bcb724c4996e639a4464f53c8d68997e818a889c549591b5fc9446e2a5cc6493a5244d3731e7244cbf1168f31e2af52ed348a88ad85ea2e48cc569a1434ee4e276839795d9bc64bf92a743796e539264588cc9c8da7e84cdcf72dd1e1ee23e6e12b37539ec7b94e6f24cb74e91913f49c4d8f1d))
(br 156
(k 6 11 0x414f5082a3e562dc8f31c4ad135b9b5eb4d2263be0a1de6e7a8992dd8f1d1462368f2dccb1eaa3ac834a8d2b3d62644df616e65c4c5ba8e1e0f640adca31063aa3e0b0d)
(br 142
(k 7 11 0xbf3bc49cdc49a744dd268f1467682fcdd264788ca4d8e9918e26e5fbfc3da75460f69d1fe4996919d873f13b379fef70aa2e8eb0947c944298612ced30c5fa8d323b5133ecf64144c89751bbcfb44d271b116063a2bddfe25c4249e4b8ce9325e4ddee8b3283ac6ca5a0b090ea3d8c6f747b2c22485518a59dc4bd32b09274569a79498592bc4989d4a9a4f6b7)
(k 7 14 0x1db314346590d51ae65fc947693a22e89a128cbb53221a770ff51a2447a9a7fc664a2248b9ff1965a0c1d481928932dc692365ba062a41442a4e81857a0cc254893c4ed32508f4595e19c698dc54ba0b9424bb2505949add3a20a8f46c7b9133de6e82b2c2169ab78691346d0d26e25eb0d2d968dc25db2b186212ed1271b4c89d2631b51843c650d2fc538ee935b81728b8ad344590a22b2ba6c35970f)))))
(br 64
(br 152
(br 86
(k 7 11 0x43c7c2971f2f89330e6e8f206bf09389ef59b90d95847a1d2f8f91f40d7e832368c8f540e0a1cd035fa9c5386746cfd49b2c4794e428838199611e3710ab710aa71532799d260ce19c9e43d0a9332d0f13)
(k 7 10 0x89cbcb714e41b2c4b94e12681c4d06fd0938d96e3b50552d972b25e89865d652f44d0642d13a58b73f486b2e0b392262fc8325e9d17e3bc35325b89310629a5c89a9c7a9f441a34829ee89c35970f2261271b479133bcf55b83ea3c7691e89a5d96c9))
(br 168
(br 122
(k 6 8 0xc94ac53c3c879929cc4c3252b8b886ce6264be1ecb02ea0cbf4e9192fc9ba731324f0553bcc3cc7311a3cd2f4993e320a727c4e7211f4b24ebf25693c4c89cbe2aad)
(br 101
(k 6 8 0x82c5d1f2529c8b9296ed958a5ca52b79c4c7995a12ec912f2b7684ed374bb249bbcdfb191069c919798949dd1987849d655a44d0f2a489a5e570d)
(k 7 12 0xbf1fa47b242fd5b0f1db2b12b0accde0aa74995ef302b4d3055383ba3cb71ee14f1bacab441526f39b8953de561e6695fc344bd2621a935b87320c9318641abd5afb2322b464a5656c6c25c433ece4a3a72fd0d23e86956bce921392f864a729335adc4e5354349e8aab44bd2b4194ef357c4c264aca5e8997ead25e8997ef38a8bf119acab48ca261a57ef386824c83978f389cdd4b1922b28779c65fb1f)))
(br 121
(k 5 10 0x3d495c34414bf8da061ea8f206499ea82a9e4e57457c565e1facb7bc642548729e329b97f1f)
(br 100
(k 5 7 0x46d1f041974958b8cb82c9421d263ed6e24d1e11f2f12e47bdc7bd15961073747c7bb2dfb19)
(k 7 12 0x2965fc7c82bbc82bec8fa1a8cb2c0ed97a4d3230c7da0a938d85798c8aa0a935b876c6505435961269909382a1ab721a41672cb2ccac9c895d2cbf3dd0d17e9d2068a92b4553a45d1976cbd32067a5c7d0d20b397e90d464a5a072b09926eaf8bce59683040d7efb52c93a0705928fd535251fa7d564f50fb2b8c88f9f453926691265794b8fd6497bd47aafe2a4bc8ad2c478ef3ed267ac1672ad)))))
(br 152
(br 48
(k 7 10 0x28cb732c4ddda85107251562dced51ce417e65a8cce32c6941bf429dfa4ad1e65ae45191e12c7565aa4658f532d1e1dcea2acbf31c47e965f9dcce4bc8cbdc92a1a7eafc8fa0665a5632c8fa06fd7fa543ca5e7ba26c7418bf32c65a0c2fd06559de1e99)
(br 40
(br 100
(k 6 8 0x25c44d26ad0938989d77adc29a263d4c63991b49a3c4495a23e3ea314621484d851b4b89325d5acb)
(br 135
(k 5 8 0x215125fa8c42adc24cee990933b842a8c732369354ab412f0d9591b3fd0d569eacb)
(k 7 12 0xcb0891dcbf54bf4479965185f9ee774c93f11e65bdc4bcf72fd139bc6d5246ccb266a211e4dceea9156518ef32d2e19c97226c74dd26890778fa06bf7ec745ba3665cac2fe3e2151f40e264dd9621b0523f4b0e64992f373b913638979ef3723f4b226c74c9130ffa58c328d139bc7c4bb2ca587ecfd511fa97a271b9ba4d52ad)))
(k 7 12 0xb70eafd32c5b91d658757ea5c2fc84a96ef32c9e2fcef32dfea31ea8191b3fc89cde3e4dc936598ead053a4d4624d1e46d9617e2371d53a8c49b2e1e0d287065a273734a4d5aa90cb8ba068994b44e722fcef44dfa32cbf11ec717e773a88ec64559263d449c7cee44d8f4b3388fa1cc756893116bf0e6499dc1bd2a4351624ceecb87a6449877a4d6e51884a4cf547884a8b0f09795c6c3ca568f3fd96c9)))
(k 7 12 0xbf4e94653bcc3fcb732512fd18e9917e538a72fe1a7da2629c53bcc31d06990de7f992a38f9a40c6b78e864adc8ea6464bf632264fd868992328ea7264bf63e772723ec44c4d6e22695a0ca779abc11ec951bd42328d225462e4894b8fd2e52a112a30f63a992970f7799928f5488d3b48d9fe898979337bc651347c74519374adee89c3532cb))))))
(br 84
(br 100
(br 101
(k 7 12 0x40a6e8b044ccb3784a2e45d2a4dd16a31fea38654cc579168dc943b9132bc266e2427ea2cff46c8ca664dd4589a062e9b1f6196121f6196133726f0f3b8b09421bc779099446c9e458ee818ba4c22e322027324e3608994e2f4d2273d2267d3f502971fe4b95146c8da2c1ce66499e651a264e444cfa5758c266e2263f63333425ee0df330f78ca26631368ca8c379091ba4e2e8f)
(br 81
(k 7 9 0x1431923276843a864b4324a23292dce6e25c22e4b375ea6c809032f45591ea192afc76917424ed508bf81909097a6ddb1b5ec4c5f892bfc929db1b4d88dbb4a592e1b45d4766f09069a8a7e84c5d1f1f)
(br 121
(k 6 8 0x8ccdc9b87ecde33331374d92647c244bd1f51d364fd272371f478849dc6b23e5ea6e6e23e9ba3c4e93f8f97a9b1cd7f25)
(br 126
(k 6 9 0x2fc48527370714b8a194c5f9626347892a6f334d85f484439c5271f048637432990921292c6d213996126f2149bbc5590e1c47d1ad2e4785e90b214d92713)
(br 86
(k 7 11 0x4eabc899fe4e8e6970d28f942404e68f15e284814ddf63ec4dd7b43808928639bcce3e10ea10fb4250e8b92f530ed2f51f4392f1b27210242bb4af3789a6c899f61cc40ce457a132f9b8ef44c43bec14d0f254e9173b477a27094788f9de4745c8992177c248fa26ed22e2747343bee3693)
(k 7 10 0x24dde45df6530a61f67691d272b0a189a3e3b60244d01a392f485139ba2e9b10144d0a2335d22f4d2271d50a3e45d2625713405197682fe86531feab8bf8f98c5dd2745d431323a8da1246dda262694ea4c236bf809ce4a8f))))))
(br 86
(br 80
(br 97
(k 6 8 0x1027728c9b8ee9312b9f909a39097695709e3cd0ca6bcc5f9597dc6d021e46914792beca1bbd3a87)
(k 7 12 0x23cc716c6391e2752616d03192fc10f4094d363fc8f5188fa6f3f46c82a429d49c5c5f847a8ccb9b8bf28e8e28c3da5c8f13a63846e270514679cdeb2872e851c95fe22665869478471948f22cdc8fa2665c3d27090ff439434e52e6592f2cb430a1b1e4a5310e4f463c9539a3903134d90946c24a5d3b8299a50e9d49bec2048f8c88f8e8933fe4244c8dcde12ed))
(br 95
(k 6 11 0x3cc808a229d0223cd27328c4792e53853bccee23cd229c53d0ce610d3ba648da1a1a4206324d4ea1d8651c7c479030307b4c898c34ff1cd0e29cfb44c42627314052ebd)
(br 75
(k 7 12 0xaf40ccb28c43596579ec8724c5399632e3e24c359323d926cb8991f2bd03206730f6cb1962765e2ab1f8da4df7512264349365881c4ccb828cb19699236a78ccc453996424ed89a0a26d1329ccb8c877a26a1a067b2065e98c46e3e8191b5e9cc565353db2c4be127f91d4e95526b538da4df7210938c90553846d2f8e9275120b3914332cf3357d80638f9567279465db01)
(k 6 9 0x4dc5d0930c4390332d02a70c308fc853a735382150ea732d464c5010533cd4e8b9da814dc3c909214e92140490af5360ef2f20244ea229e431b49861abc3d89d618476431b39a9c273018fa6cf2fb))))
(br 121
(br 95
(k 7 11 0x4d90f1f2f4770ee4ddac47d3f439554168e0fd9fc7c9f8f6a12f66e102a17bc947ba6e4dd7a1433786c249b87943c7ec6439d544953a5349bd1e1aa143b0c4ed358d9510e69d46e32276a19ce1e21e5563e73a3827a563b9743bc348f97a3b9ce6ea7)
(br 80
(k 7 13 0x14b2bb4789a1b294c48992b8ad341373fb9a5613b4784c941b51d4798e2575f147929877386ce44799622d4eb08829ef0d3b90d49486a2d360da5ec1489c749993f1464dbdcde3dd161027b9dd8653c36724e495c9444eba4951dacc36133722614daecc44d8ee53ce61b0f21a0ba9da9e9a29c53a4c7ba3c26f25ac8a7a6a1c196692043294e5d9ba2ebb19)
(k 7 11 0x4253144c58902619331913623b511518c8cb4dcc54e14f3114e65d46130d0e24dcc798951262a786861d349bbf63232cc3808998a7899274de33512269594e256a7aba061dc9b29d7a08b86d1c47bdc465173765cc424b1d9392b5788b26d7a65c04df05)))
(br 128
(br 101
(k 6 10 0x14d3dc3de3a971727f87bb0c8cd743b94e618fa799a8f744c519eea11e61b0f037a2c8f7b8a1a570f5390f46d5d256c34bc141e52610d3ca649322d4e26b0f47c82d1c24e3a5ecbd2efb)
(k 7 12 0x3b4a10a29e4a176c3c3c913508a749bec5f849c154e7684d849a065d3de32a11eeab206bf92a3c4ac3b4f29b878ab4bd1b24228a979799476a3a8f876a5e5e797d847e36c325f035f8bf0f78aa8aae9f47ba5f1d11f39a264bd1b49bb6329909930c82a9cca2f437c1476a853614e930bb4d2067d0a192c7450bb6323b41d4478f64a769a42ac8f92a84979da46cfe0df3745af57ea3))
(br 58
(br 101
(k 7 12 0x426269891b51632226714c51986884cf48c89b14689926a798c34f30f2369b9317e9318692b2e499a564ae724e5314ae1f0d2a2494810774ace30d9c9fb3737838c348ca048c87d3f50244d3986cc52f0508ca9d6206538a4c4e67a8ca9c8ea1a1c67a8ca5ea2fb2128da8a4953d4088b9257ba6c8da12935c9254f5fe51c98c3c4ae6e22f3187d144f53b878932564da15259bc2429c9724e564dce61aa1)
(k 7 13 0x26c2629b3cc3c90bec29d2b618c3879217da843dcee47d3623e9b1da86cae1e16290c7490bb50d7d8435871f40d7e1272f12630c9395c6e32990358c32fa246529c4961a9b5087794e93212559de4e61aa1828a126c2861a8dc7c2853653c4e1e47d0324c53a4aa18c9250ff989a498a4abd24aa15fa8c22465778ee4d9032bcef828ff0a77fac63240c7fc7c89a1a988ff4351b8fd1d7efd))
(br 135
(br 101
(k 7 8 0xa1142a71424650d37a8c5ea1aa69391874d4083ea1b2b4653297097286360eefb45cf20f2772e43b996129312e458a30ae37a2d6228c7f0e29ca5c284959c61a8b618a321a8b2329aa1a974c8349bd1b13234942156426521a2a3579eae5263d)
(k 6 9 0x11f15590bec2629353c4c40d7e4d8fb498732564351f5fb0d13119908a789a4e36990932854e0f250a9cbf868794241f6ba545394261a76c6e3e4e45e8a749c6e26a3))
(br 95
(k 5 6 0x50c948988f8fa06fd11b47d8649d2f81a642bb3134886a648b5e845a132546d42a3)
(k 7 11 0xef21452cf7484ee9909377a8c519ee89a6247d628f2262128da4d1347884a3c2e90932bbd1329d4622428e128f2126565a8418e937788b94f13142ef518a114e84a4d1e4344790949cdc479bc37a1a9765c140994bd444bbdd961ee8f29ccb15e65ac5fb190932f642588a750858a431b12f2f4c83bc6caf24250a4c50a72b09214ca5d96fb))))))))
(br 78
(br 80
(br 121
(k 6 10 0x4947ba3c928873dd063dd1f2b2331f286a3a97131434f54d8ca1ea724a2568761afc2fd379487ba150f8693f1258a90b470bf92d2e2709)
(br 86
(k 7 11 0x12508997f0d1134d853499065da685d92bec0ba8f368c63dc872fd02c31378b85b8f649c74f57d88324c40a1d872120a3ee3a44e7a32444e7a5d8a898a3b0d044e6f492ec5636324819a43b8c69588720e2a819764b09)
(br 91
(br 100
(k 6 9 0x9b10a26e9b133bc185367794d89c5c89c24121a191340e5e7b2e863255154f50a0bb1512b4ceca2ec869afb2d244c5f98c77309133ec9b102bf8a87d92795d95039085326c770c63bafe1325)
(k 7 10 0x29c90c14bf242fb4245922e7da4a496129b105848677da4c77a324257e2ac84a4df63bc97bec44e6e24df7212c884a3c51a9c92c4c84afc254f617c7749bec971d11384843a8d4e14c6325e45521a6a4df70f))
(k 7 10 0x20aa72fd1d06344d7ec917e09649c14bf8e8bf648c34748ebed0f0fb2987dc84f731831a6cab89b250b1b113929154966e424424ef44e6f1b2324fc639b842cde13258e931126f544cae8a742c6e1e45c8da2709136478bd8986f5fc9592a3))))
(br 64
(br 86
(k 7 12 0xfb0a79892f485ea7b8539cc7ac550f1912740e4a988fb8a8fb22a93a06a7a8853bd643052ac242879285d8b88aa1df6c90fb29e2a30cfb07b93a0639a9ea212f7d919539194d58751287217a89930c89a328790382a9e6279186034c36368c9ea8fa9d213992b29c6194f21819031e697bd62abf)
(k 7 11 0x20df646d4e2428abec8191649c6449c148c8f5909656f2b0a7242858d83d642fb0e6a721a7aa42595bc3c226af7e849a6c49606bf22e92c4c0e74b92a42ef10a8a897c9606fb5bb243b93640d154189b5b81dcf52bd0e89a0c40cf2a8c3c819eb055388a90f3d43ba2b1f3987381a9d7ef3))
(br 144
(br 100
(k 7 10 0xa32dc2e5133bd6f3323e3f62677c5c24d035bbec988b75cc947e91f27b1315649bbe2e1371b13d899defd8488eab45792681addf610a8f9178198c5ba54418851cd3644af64a511564d87b26c419363bd193b97eab7e925172631254dc4c1374d49626af1257da27035b90944d1915e5ec954661)
(k 7 11 0xab23afd0bf4163a87a8c5fa0a4bd437d892c64579ea81c1481bee561f7031f6f587adc3fd2b3d63282ab405d7d8a73ec7dd85255360ab79587aade1eb91ea1e55a3d441af43b8a320d7b4b5f849adc24d6f2b0ee7aab5f64ecbd40d1347c5ba5ef5878f50ef0f0b93bcae3299))
(br 152
(k 7 11 0x1e6692143fdfa87aac414bf3f63a87881c150f2fde6b721e40e3240e0a5f8ee4658ead03b9e55a3d47710679af420d7b4b5f8bf0f54191353951575095faf4515093c9ee23f035f9de1e2fc898ad4194ec716e5f9de32990f712a7ba0de63dc9544e1e17a2f50379bf60ab924a22f5724a9317f033197a206632f42dd7b17a885fc9492af612c9)
(br 56
(k 7 11 0x1ee652347917a819157a84c91b098f8fd11d20e3e7ac25159bafc8492b5cc148e95a0b784cbcf22b60a206b72b57efb07ec24c3077569e73744cf55f8a30f25197ef52362fde71f0934c88353c4e1e17b138292f26a30c7b2e926ad25e898c605d9788e97455264a52b2128287b18e3b2f81addf751)
(k 7 10 0xa323212f7dd863ab713744e0a5fbcc3ce32fd119978b74aae44669616f193ee5e0b941af6261a420e2a20e1abd0f386a32775fa6440caf47d135189b23cbf0c64be06fb17b135b9197985ecdcbf1335ec4c51c7dfac9))))))
(br 126
(br 100
(br 81
(k 6 9 0x47d131949b1173b63e2262ae3f17a88af207131571f32e4289212544ed13d65a73098fa4a23e9bc5c8fa268cbb48f9970990ab440e26214ff23c4d91f098f91922f1f2121124195c8f8bcdd96b1)
(k 7 11 0xb9909631f1722e6425891540c4c20626272551e4858f83c93d15242859ba6c5f8af24e6e2428917281658812a290aac419964255138ab413665a048990ae44d90941ac63e15a710895cc8484a2e45d5e81ac48b8b976a06261dc8911f8490990ab48da120a68b27b0942ac5de97))
(br 95
(k 6 9 0x28e5ba6440d13769314cab430d092691d8191d0c38dd5452e62556869bbfc3998686a27475eac40c25719d122dc691567fa66063cc90a3a4c5e7372367fd557aa3)
(br 130
(k 6 10 0x20456946819435384995ead3ce6e45c2c63a79cdd97191622e48117303172bd17240b2d2e15a812c58e31c5b828d073737ac42250656a7279a055f131262c5460ab8ea24812c458ab52eef)
(br 140
(k 7 12 0x8f0f744d3258b1caf11240921204f2588931628f51ab4242899ee9955890a64815389093b485da990f281568a7133035886122e53c0ccb51853853c7d2f79a044ce2a81ac55e830ff4c9721fe4d2bd623b47d0ee990b6b15687b88329d13a8a642d93757ac63a97)
(k 6 10 0x28cb129c9b1434b98e51c7c24d46ef0c78f8c74995f132269084991f24d46ef44d123fd631d1ee4a89326299204f25895e0ca44a14af51a0c899ee3b4f24096223f213dcb144d8e24d46ad)))))
(br 132
(br 99
(k 7 11 0x2dc47cf590a2658ab49ca3a23a9320d325b8a998c86a2b1324a3d52544d1597a0d5a43489bd47a985e6a11e62b5de142f32722925d4e542ad89c14909138d93328e9bce56e25d154d41b543250f240d6251d1550ce55afb)
(br 81
(br 100
(k 6 7 0x2157a56cdc197179bbd44788f9c9158d84d98c8f928b113650af48d8877fab5971f1da46d1a4dc65c6d5a4bd3915b1b3697b13)
(br 80
(br 155
(k 7 11 0x18cba970ba1755b1524a79a7247cef8e82ec6cf317f2508f2ece61a2725d3fc655e98447c5fbbe3a46cf322b25157398684b98d5a10e3fce4ff23a79897569957a5511d3cc479964dc347fab4c62345d45a1449506434419c486a161e4bc4ba2b1b4955a215e612e5392cb7106ab23e726d)
(k 6 8 0x14b296a39ee4bab4f31174bdde2b4ab28f2927f1b89c142fccb86821ca79cc351b8f8a9ce44fe3621e5e652ae270f))
(k 7 10 0x474ad15aef1fe9ca0c41a3e13c658989765c3c8ba426586d89844d2e9332ddf0508fa4a6134afc3d50626247d0d4c536bd0795ea42f5878691313c886c3cc2bd5fa6456a7226cada9c4bd0653bd48dc7c5389b194835ec4c45a2e1ff3d434f2cb8793715a156af32cda5ec4c65bbe0ab1)))
(br 87
(br 80
(k 6 10 0x89ab4f31965bbec4b8b79cc3c2166e30df68d8c320c30e6e6365bfc9289b21e95b2cf33684bdea3264b5d12b43c89b259643de73d21e79c350ab922644d6eab)
(k 7 11 0x44d365390679a342ae724759679a244b865a5c5b9266d4487729c833cd1a1b4c94355a06720d1a56bec5691ac9b09c444e1e475f626e9b6484697226e9340d12fb21e1254da1593135b844e36c9568555054ba242e50ac965c845389b5b8829929b6591314f0f325e6b1))
(br 101
(k 6 9 0x4e47182a249911387a0aa721e64ae46483ca645551221cf24cc6e4243d05236c938ab45686d186795e887af449ab4ca47841a0b2b1270f28a9eb2572a1)
(br 141
(k 7 10 0x4dc28586bf0bf8692176c7c5c84c9dc56af4e616243572852b4c626ebd1628561856d848fa6f21172a149bec498a1484b17d97e17b2b2fc9aab592ef0ef162634287b54cef21a769495698d4229cb928477ab5262ca82d1d5f3bc24e1e64d4d7b13)
(k 7 13 0x10d47cef3ed1307fc7d136491f44e1e44e0a51df6530bf8f9de7da26671f623b374adde4de26143373263e7b1de8f86389a3c3d66e3d65643d377d9331cc8ba5693778f5284bd40c559729389adc478bd588fb1f682cac89c3cc95c85097a398b949bbc81c4c416568788f44d92f55b8931627316250a3d5b2f))))))
(br 138
(br 87
(br 101
(k 6 9 0x878c28d1f67921e2b66ea114e6188d878957d87da6e8d2c592571f64f53b0ad51987375092564bfc106116b1a69b5420de41ac52a1f6a11219eb250a18d131c48ca0290c94485ee22c6358a151ab9)
(k 7 11 0xad0c95b879284c95195a9b1368c9ea25e3ca055a830a74085ca0dee2dc5bc3c56c661b2b1922ac55a84c951919284c95684eca78697319325e71f16e5692f25ea3b264a2b52526f1b3cd4f131628984198ea10a19c89344e3624d0a3ca055a4e454e6f1340c5c89b11a868ba8540a4d6efb))
(br 99
(k 6 9 0xf72c415b138d8ad7ba84284998087ba26a129de613620d4e812855b1915a2b5de2dcf32b62705113080a6e2640562858d84c9426728626e6f015b85e93950c6d5afb)
(br 81
(br 80
(k 7 9 0x49461a2f1b22c7f95721117558c345c8dcdcc947ce44de367b91622c45b251e1398e95a5555a1455893a3d162fc86a6e6517eab0bf2e9fe45d928f8d889aac8ba4a8f7b9845e8f521e9b9a54e1ea8cd0cef47c56cdd860ca4d9ea56cde2e79)
(k 7 9 0x48445c0447c45c05361968b7ac3c22e02499971921a3cafc6590a32c8d91685928cb2a31f8bb244588329e1e23f176483d4f2a710d7aa0c46a6d055e8ad20c97a2e30d179bc141e54e6190d8b83cc35170f26e8bb2596b1))
(br 101
(k 5 8 0x87897a2e02b72b44a95ac90c942932b90ad3c98624cc33291e12b5ea64851b572a1)
(k 7 12 0xda4299c20e6e778a15fa2c3d51d2f562539567917af7156325725887b1626313758a3ec3508f744c5ea26fb46428586bf4c8f744c49c042a71380889ae5422025358becc942c6c404509eac9478428855e88b7ab25362c4995f8b12848299d017784da145093350ca6bd21e31a26f507d2f4f24e69642a4d037dadc46df6509921f6a1324da1426d1037d98c12b86d0d1b7d94e3e8ff418fb39af4f2ad)))))
(br 144
(br 66
(br 125
(k 7 13 0x2dc56b2c5b95a2b8b7409567f8cb5c99c2aced3fd5a40d6e17a6520596790b965a2ca695a5e8cb18ca9a4cc38e8b2cad1f4dddb1b1da5e91340d6e26f1d47c4daf63644d1719c4dc6c551431d3d55ac70f5408a16382ba6cab1170313d3d5025ca4d6e15a4dd3713137649562b5025ca4c4b9554dcf2273254ad3750b0e361925710f61a04a691ab90a161bfd96af)
(br 100
(k 6 9 0x21e9bb2cef1de2acb946e2733057972cb9ec5c55a962b48daf66e2ad370cb44e969bd144ac9b2e9375eae55f2511b958ff46c7fa36af28e3e2bc80d7c3fd5f37658812ac98a1e595599bc6e26ed)
(k 7 10 0x474ed23ab74948ec6c53ab49ea3a769ea495fe2b48dc74ed808ad50ccb14f1b3b626a109b4acad5393750d2b768b946ced8f81e546658cb578ad47636a728626e36ed89840a9c51d0c4da572f0af9b88d5cb2deb0f)))
(br 54
(br 81
(k 6 9 0x3b4899de930ab8f8ab89abccb1054655e5e8a2c650565ac432d1f44e2e47d131971976b24405da3b49bc95fe2b5391de418f75fc9556a121e18676ce55643c9caad42f5)
(k 7 11 0x24cbd40ca1850bee72f511b285f62a9eaad0a15b94e13549c6d5a234fb0bb19324a15cb2c619f65392f7a9fe324fb25e3624b2b23256a1e3b5931313722f39898ab1569bb24814990f1172f81bed6e3244f186971066494e10689a849e20d2e2574511241a5ca781a043092b81bfc25e324ac87cf54244c7dc0d1a64ae596af))
(br 81
(k 6 9 0x32e1ebd145a6a7a569053d57aa71963be3a1fe6356887c7d7ac308fce487992cb9e9133be3a1fe63568f55ec5c8991347c5eafe96237130558dc7cf5879433fc4bc6e32ed)
(k 7 12 0x11d14eed2f42863a7697a284bd7da32c717a538f5565353fdf64c9374bc5e83b9563f1b768769867d89bbb52f1b5789923240e0aa70a640cf623e978d8f5a1bec50e324051b50df6ed63ab43ed8e29cfb3b52631c4998efb5e8fb8188ea2e46ddb13139898952f5264be06fb57adca28bd4f48ca6eed5b89b21e73538ed1db1b568514f59e974339928d1fe40ab48091b0838ba04ff7d8ad4e66e8cbb55ecb))))
(br 100
(k 5 6 0xad23c89aac89c6c47dda44e2e1c4a192a8c5894247cfb44d563ed2544d02af)
(br 125
(k 6 8 0xce56a0443502790ed23695c34ad3cc049ea1a12e5b94e8b15ac78eac430e4a2b2af869ea45cb75591d0b757a364f29d8ea1)
(k 7 11 0x45d0d3c90d7ba27312047694f010839e95ab112545cc39589522d4e18d133cc4ae1a56b0d0210689abd5644cf320c799075729d8ea10798689b44ca7558ab0f28da9e022bcad1daa714e8d4088b9864495a95a0c30d1751b2c56a56a75888b116a710d3d54ec313653aad430f))))))))))))
(br 120
(br 121
(br 134
(br 88
(k 7 12 0x21cc710f659479588917a9b46423d8f2b9ba2c28c47aa69a197234ac2fcaf43c7c20c8f91a5623e364ad1737acad4a391b15245c652b9bb0c91a8e12b42d666f0913d50e464e5471599ec8e3e08b2128791d1e563051b27b230fdacc646595742cae6ea7)
(br 130
(k 7 13 0x3ca9e46cb2fc1e4b93d92534cac918a51255ca74a914792abc5488357a1c4955229498a72a6ae51a3b48f1428334b1cc39589d3049587b28e6992aa57f3f125658b9539234c52512598a9cd261c3c284cb928bd29c8d918549495657e4dcfc284bd1728d1a5368b2b229d820d28b30d52778d89692d349875914d528a72d4c3acce65737)
(br 118
(k 7 10 0x9b54cdc0f661cdd532b0539ed531f045d1c98d94d22bd1a15f1f1169fcac2d66f1baca5410e5b9a5420d279538c310e4aa9d6a19653c8c3c8a39a55943c7d5f3d0a721e3ea311f51843c7c929a41e6ae9f8a29e44deb33f8f9ec4fe4a95b0d5214a34d243dcad82bf)
(k 7 12 0x53afc2373753c2c5494ec316a578792e54e4dc8fa9d468d24a458359e54e518a742c54b0d7e424a714f0b30eb2a50a73c909106a74e8b7256c70b227a95d1d23564d24f52b3ca9d2a136a7518c310b0918651d3784a8c2669ba568553aa57ebd))))
(br 143
(k 7 12 0x4cc46d6aed15e6496a76c044a5fa2fe4a2027b4bc29ebb0b9a8a2c0487a024057f3f10143d0e404f62fc7797cd5daa905197efd217355384a97e51c05dabd08349858a0d7e2fe4a147275a8418ee932bcbf106a37683da34812f4b2bb427a818589d349261bcf69526a5e9da4a53da3a8c4186939afc9eac54f03)
(br 140
(k 7 11 0x30d7e2fece7714387a9c42cc35290b408978f6619dddb3726a7693516aed7f87fa6f294d49aa747fd34a688761821cbb0997bb5532b1969d8a7a18a795810246cd686a787811aa765ca43f54d4794d53ac64f0314a5892d2865e15e8d25ea5084a3d52ed29a5351eb1958a110947bb44b50947a9457516849fab19b83dbb426f35468a57e87ecddda952c54ec7)
(br 128
(k 7 12 0xa712f54b2c26aa9478459279aaf4c740d4e4bcbd40d96650a965884a16c7125a5a5e82aa66e770ed9789bc967e4bd3f1168489782ea2e0b498dcdd7a9b21646c1ee37259f92f46d7a81afc29d1a5884aa5eed0a7af8b64e4b59bc145aafe3616797cd49797f25848b130c5796a6190930d62659052c55d534bd538b130d7f4729a5ecbe2b2b)
(k 5 8 0x15f0519225e879dc2973784a4f2b82aa41130514f3d87a4e0c9579de5f03)))))
(br 101
(br 130
(br 119
(k 7 10 0x5a946425532516e4bc0c90cbc549629296a4e4519530161c9c328449eaa325e7228c9741893a8ca916a97808a925c5ba759323036a856a11e33ad43b89333ae53a26e3ba4c9ba4e8f54899ae4a92ae97c242e62a84ad52f2b)
(br 134
(k 7 11 0x773d48348c566732b0b91d4690f28d172b1918770775c9d6360950de8d5787b4bae4998a7769e657471161eaa73c90608b4194cf59c865808a92e45ca34539a40a73c965275314eb10975c952c395c9c3c8a6a8eaea2c3bad5722d4274a93bc94b5a9cd22d47aa9d622c4539a44bae44993745aa5870f)
(br 122
(k 6 11 0x8d2c49d0813252e046a2d725aa5ca7a38a79385aa5c61a743ca9e1f0314e1033cc3d464ac618c338c3d3abd)
(br 128
(k 6 9 0x29c4da8446ae4b11363b829c9751cfb5d05d1b64a5389761d3656a91022732b5086525e9b5189592ec325e93a2d52bd)
(k 7 11 0xaf28414d5e89129b6b045a92f51d375793ab90f69796e5196a57b24449920f64590f3fcee1de569d5cc845b834c3d4e49c43d3ab74490f29c4bd9229e1e9d3b89d2bc274b253491a529d34a9e570309322c8926ca71de1e069498591d53647a4e470f634937619dc1f4ea16c6d274d2a795847cac34a6c3e91f270f62132b349dd92a9)))))
(br 118
(k 7 11 0xb50c90af8ca45fa28caf7f82455e53c6c5bcbd2780c847d88da5e244a190a5c64a3ea3808519432f02865f2b4b9471f84af425cb79781e522b728c9592b48a9c0ef014965eaf9084f5724256a9712eaf048cf4f24aa9c3291264a8e3f030af3c946418951092e52ea10f260a9c4aad65621c9da5c51a5727808ac96421d422bd2a20d46690af4aae44b92b5391f48d5e23693a3e69519e68f0d)
(br 148
(br 94
(k 6 9 0x4cc40e565ae1e2c47aa8e02a70774ae027ab0c8790143cee46c9789120648a769b0f9e89bc55eafb12b16f3d4884f52ea92849d2e91f4dd2b23e95a1e64cf50a27aa32c47aa7a912867309)
(br 119
(k 5 8 0x424212c94eadc3f60246d0964aa4257156189145516608fb8d8a327254cf612b1)
(br 129
(k 7 10 0x13a47e5e971014b922a908fad4c3a3abc48a0287adc3f43ca7696274951ac919e87aa747abf642a70a35a88fd1d5e22c955b92b46451c94f510f51cce22d233d53a345185ad1d5e27492a556ec908ba391f9389523d6e14d3ecad193f4a3a4e458ce87cf4a3bd54eb1)
(k 6 8 0x12508d4bd6a539630f087a9c87addf621efb14f0145c847e9214bcc387a023ecfd08b9ec3c7ec044f54d53cad622133d1f72112f92cad92a9))))
(br 127
(k 7 11 0x7912b190937784de56a3abd2ab910330d5e5389154a045492d42519819de232b51dec30a92369153bec54c266ab10692a6021470161848526a97d858cb53d4d612bd03ee4225606425deb74e9234ad521213baa55e2a45ec253640d46c9)
(br 100
(k 6 9 0x43c5192b58c0477bf42a4b17eccc8187754c943be02262f516f25819fab51154e8a940d5efb12f4b95214753116b28879acbd7b09)
(br 94
(k 6 10 0x8a935809355141d5534d86b0c8aa42fb26a3d673091f626ea316f2f2c6126312b43e1a4366643d8612f0d20c917d87ac3c53cad39849e4488a329cd229d621530d3d5273bd86fd)
(br 88
(k 7 12 0x574a7808917dc8484a1e24f3580aa44ad1953893c051f4ae5a485199e845a9deb0316e8a94d4d4f580bbc53a124190987949809453d4b94266a29c8310e53cac9aa4301ac8478af0ea41a2eb269464539e4b91164dd3647aa69b0d1278ca021eaa71370186847c9c8ca9e062a44e50ea3245defd)
(k 6 9 0x2bcb5202a710d40cea48a03531167d90f4055243d015acbc5387954b0c878818917d9e55e22495923195a89127280a1e795384aabc45a6c30cf248a5d728d))))))))
(br 126
(br 100
(br 119
(k 6 9 0x12e5ba245b9dc97afc4989755c7c5b8534b96a2fe4a4b5254f6461573d2c42a49142afe531b1438183dafe664f64616e5fa74a992c1441433a4ea616a449ea939791f3d56317)
(k 7 10 0x17a3bcdc42ca91dabd9ba6c5ea06bf05fa2e168192f102b12524a57aa38bbd4928777686324e7e26c2153651bb57a15e6728c970ed90893979dc25d0651afe06107210ee29897102af4185d4dcbc25d064dac45489b5ea8e2f1f0af9788fafc775485fc6c26e5f2126e91c557a2bc4eadc3bc7e06089499372110608157a24b51373949cbc4dac62efb))
(br 128
(br 118
(k 6 9 0x1dc97c64bf12f3b93617f3f8faf491a5e21c954be3ec71465395e1368b31d4a11933a950223e7726c5b94e48d5e8fc652247c38a941ecee4da4553211f6242979de3e09797c7d7f03)
(br 148
(k 7 11 0x15e5a94e951523bc3cc0d4f4b06525d5240d6b2f09b7d9862449b3d54f210bf8f98e77a061de549945ba45f61e44a97e6942d4e17f033bd86a51861038f97eb530c4dbecf60b74d97f2117f033bd222467ab1cef17e8ca870353ac451d375f86f20c971465faa428e6ea1ac54e2fcef6183b9365fc6c4b9365fc7df6bd)
(k 7 10 0x4944bc69acbec77b0c539157d9de4e63e15f434dd1f4d853c85ea0a77ac84c740e32b126e146b15392f2c5f63bd86bd0bf869439098649d1f1373917f2114e5f90d9bd35621024de9a53646a712f5fb0d7b0b)))
(br 72
(br 119
(k 6 9 0x48c226429cac461a468baf45396e5e92f17ec35288958844ac67329133a497a18693296a387b2c68703908b70b1479465bc0cbd9182c513391393b86944d262f05)
(k 7 11 0x76a171f464769ea14eb114a58ca454bb63e2dcb14a48fbb5f721040ca4b17a851a9426c8397bb441ac63e2dc49986a510649bb4418635bac5f7170ff8c97e24a4854ea511e4187328d4eb115e538af51bb63e22eb10675794e5b91f14e5f99cb7528a758ca44a9559787b8f88babcb729e42ed7dc0c81a4622e168b92345c57936ed8f894c6c4d8e25bc8df6bd))
(br 65
(br 156
(k 7 10 0x81a2eaf2d45ac148b84a8af28d13038f897b1e32ed1368f90b45cfb2173725f1f57946a51de8f82952e45ced57c7cee10b22f2f5cc7d3647d234bc51c2deabd18e8188926e2e45df6779274dc44937178690345e32b1)
(k 7 12 0x23212b1f3ec34bbc53c648cad6b3170798a91f85830cb1ac9725d8baf43c963050b925e898192f8c9198bbb482847e07290a3254898fbb5053d85a8a325ddb1f4545e9125a94b059785e94aef45d0d61894bbd0d21abf0fb86a0a22eef3ee52891034ba5229c978bbd56347))
(k 7 13 0x434ff45c8bd6429cf52fcf24c4bf54af48f8ef9e844c5dea1acbf29c8945e1ab10a34bc819ee3eed152ac917a4c1481a1a3d51f858a75662e2d41a56a898291722efb1463d84dabe5f1f7688fa6c85bd57a45cfb14e449174dc7cef22f19588a715e5a94e1174b9dc94a16a75290345c28e2ea758897216a75e8c745c448973bc0ddb1f14a51d4e14753c7d19768c38bbec2c62e40d1782bbccf39)))))
(br 96
(br 118
(br 134
(k 7 12 0x849727b1a44d893538af2ac9326ca73c81a5164ad26a70d29b828a751892936519a57f0f14e4d8a98f89b03bd4d272b828939ec40d42529274ad52695fc04518519948b93d91a9d2b3489dc7ca6c9c50947473d82867731d730528d1a83)
(k 7 9 0x31c1072f9584d9072f63c245f9470f11e5390620e5e106712a54625e835fc0c25f298792f0bf1072f94c3e06106498834dcbe2efb23e294a795852cbcee25e8f2148b5f882a5e7721e8fa6c3d8a9a4e0a126772468797cac22ca387a3e22c8f81afd52424294a94389320c9b97c7d8f01))
(br 130
(br 119
(k 6 9 0x92c052b11a8691295ce41ed2f3b9128306991a664e64a156b94e62e28d3914a834ae132d1319183baac84a8ca79c8671dcc714a434d2a7418a795c0c2dc874e5332629cad45ca72a7918aaa0e2ef5)
(k 7 12 0x16a8d24b2d0daa92464b656c721ea183da9e566384bd073725f2b8bbd4498b929cf626ca724cd2588930b91a64a9b24abf091a068b28c9334962a78792314734cac4689ba6cbf1532b34c94b51239ba8648c9395a9e022f21a4b195a24224f593a562952b8bce43d845cdc50d4d55cee63cad1a1470bb4d959dc53656c734ae5070d))
(br 88
(br 134
(k 6 8 0xa71794254f0f15784c047a909ab8a54669a8324e538b529e030b03d69a9b2c9093d4a4a72a50d25292b7ad350717)
(k 7 11 0x57484bbc879394ac45d0653c3d5e25487a56830faa781c64819193e96a2460e6a98fa067dae8af2570384c043ee1e3ed099590977853bbc53bed0921f1981cf49ca5642442d07178f909809031fe91b1c5593612a4dd64a541c5df72d08f639de23ca73be4612f84a0d2b08f1029b95d342568141cb62ef5))
(br 148
(k 7 11 0x44a7b0310951bbc2253d81a2efb1fe24e12116a529e072b04bd4aef8493d2fc47d5f2f0d297a94928ef3ee7a8c8af95a36063be168317e8f91f52d2f08340841a0606bf9288d2a44963e5f94e0d2b77dc0e7b0f125a685fbbc5fa5efb9695d0778f8772ddf695c0c51bbd1b01)
(br 82
(k 7 10 0x3be163bcfb4ae2f2d25642d4e7da2f190ef519035f90f4ae5f251065fc348592b8c8fb4ac419463ed2b1742e5b5909d92a127f90f21253c0443e3242602ffa9881a12832330f21301469014249590941a1f179791f0af8c9eb0f0639df2d84c061735)
(k 6 9 0x1070d14633851c0d062552587c7c4d89326c8357cac5593623f0351c0442546ef11f81a1a0838fabc86a9e724650322f0d9584bd5e8322e9b2fc3d6a640cf585a9e1e81))))))
(br 91
(br 119
(br 100
(k 6 9 0x156b50bf819059991b5a91b848f58ba5c81829cce1642e2e84814e665ac2d099e92317a81cbd4d828ff40c4bcef091263dc147fafe4a9d)
(br 128
(k 5 7 0x4345c8f34d045bd646b10fb4265a7aca44b6162852d16af591c144be12bd)
(k 7 11 0x17a22d630d4251725e0b145c8d17a6852a250992c141473d3d6168b9175e84596a892468bd64b922f0914e84bd60a3d50945c9e96228d7b0b121858a38bc14cf390fb96884cf5623d53d215252c484d1c40d622133d3d51b39948772fd173ec9c97e4f4ef095e90b163230bf459498b96a84cbc9088b91a2f39094a1277468bf97c960a91)))
(br 125
(br 129
(k 6 8 0x163232869293d5352594c3c9089512a90bb67223476a564a58c5c5e9212f891274ee294c92fd160ee7ac84f72f)
(br 73
(k 6 8 0x8d32414f0f45bb50d1298793d3b49eca6360ef0f97af490819d2b39a583264a9ca5476889489929cc86a624432922ed24a7ab248792164af65f17)
(k 7 10 0xa52c4bd17a1eb21242a525a7aac4a1a7aa6a5ebd45a442c5214597ac91152f458c364625ac77f92187887af65e3262e5321e3d6467fa5e22dda2c42c66f2925aff3b58e404ed868255232d3d52f097a2dea2465ab18b89ec6cff2868dca422cd3234bd7a63)))
(br 95
(k 6 9 0x7aa2c80bb4848769cc43dda2149145a12a380af41e4697691b42e0254d434161f0d24a6492f80ae64648ca4b0f3268703)
(br 83
(k 6 8 0xed1db01246f50a3768a37ac5c76a0a94880ca63303202bd2168b891cf4f5a3893c150b48c4dcde022c458c8c1e546ed17258c161f0d)
(k 7 10 0x101202c724680c3412358a0b5d3b60246501819053b50186d0c404929eb0f4590f768ed6390f1fe979214bd058791b43ddb015e892a0a76c3e1a3b476c3c48646192bd85897a46bd8488788b48d934d8bbd44589122dda24b053b58e48d0b4248da42ed5ec048590b414ed8090587c366e9b)))))
(br 81
(br 119
(k 7 13 0xce8992c144164b0916a8ba1292a0c3d4bf8291542d05618f52262e4dd494f53551e12294894f45eafcff26a214692f67b098d92922494a0abf92a4452a0a5897a2f4b542494a9b1b328978d30524aa52128daf57e2944569ab12f4b5425eb0120a588828698ba12795e885a12bd08faae45ca61686a0a4a612b19e85092619d0934c149093585a0a4d61286ac5124252916a53c14858c33c91f84af5eb39)
(br 143
(k 7 10 0x324a706380a1eed14a46ddb0d236849293264a42e1a4850921a90c6ddaa912942e7242d0d4bc5393739849014350926c244c94dc6c25c5fd9e032f76af4848a53b4bd4180c3455ea0c5850709648a913654b264a14a64c2c32484a1a754daf67317076c04c95f9092125ab24ed101849dabd41917112ed0bd849198b9da830f5949621e57a76a9e720a541a2476a52bf3264b03)
(br 95
(k 6 10 0x4041fe87bb4c9929eb2108d925939a60a76c3429d43878ed294829a4c9938425db0197c0c8790964896ca4c93b481c242458651d3745c6e020d2c34261abd)
(br 83
(k 7 10 0x1168b97b0f1da4a5375ec048085e9264251a792c49e9a61f0d1da4d448bb6327aa2e8187a88b34c14ed26a81ac61a22e45d370d09a9e64e42d239bbd57b3922e15e8d20a4351976a85164660641487bb55325)
(k 7 11 0x2f5ea86c3c43d532521e59e1aed25c86858c9e068f01eb234dc05054595214b254e448992f58b822f05878b142d0580a6c2c51683868848a5252ac974c98bbd48090f26b0146c91a0286ce61243c910eac92730d8ba6d7b37)))))
(br 141
(br 66
(br 118
(k 7 9 0x4ad2117b0925690c3c286a72869b908b5121a6aa6570125614f098784dabc9ba8ea929e420f301053a6ea9499872bacc344ae022a694aa429e52bd4367a4e49c9e461aa4579525515224cc35794e91908bd28f0d12b49c5eb2fb)
(br 100
(k 6 8 0xbf13649c7c4f52a0bf9ea1d522fc9b5e8ab22a9b22a938bbec1099eac4b54b8212979e94d5622cab1cd7eef)
(br 94
(k 6 9 0x15e619dc14d26ef0b14b88b94c35a4c3bb0d5efb12a426024244bbed175ca6c424fb22d5261afc436562468b809094d44f49b91c34ea186fb049ca5f73d4361ea7)
(k 7 12 0x1f653a2cef14e91090bed1625f2b77ae49ca564e4a90c354cc61e1f6af29ca948a047783da5e4953d349872b0d261c3c917d877cb6020af7d94f2109c9233d53bbd1b290a75489514ea929a96c5df64b60225648cd480d347f93584cf5de43d012030b12b3ac5e1ab1))))
(k 7 10 0x16b0127eb1a3e416564fd2b64892a570553425e9395bb602a945c9a92345d627694314249cde0a3b449c165611691ac4ed28624e7e2c49b9bc16030d12280891405024065240495a5480cbd4a2d4ab24d92257154f480c3562ef))
(k 7 13 0x4a4ed3242d5de63884b2552871194ad17818a946602465fe2570340652244a9768ff64a54959924ae062d448ddaa980cbc192a97fa1a09d52ca4ed81afc48d8e81a2e45c8340491a2ea6cae1a1a48932509274c72ac34a9c28586b520264aa5df05))))))))
(br 128
(br 84
(br 118
(br 95
(br 151
(k 6 8 0x1ac97137429218fa06212c95e9cc4d4f3a8a420976193645cae8a812121ed579f84fe921a6a3095165611fabd56068f)
(k 7 11 0x1fe5395c95a526913f899558f9ec24e959a61a23e7b9a90554c8f9ee520e68b1239ba3e3b572568192b2f503a889ac9c95a074545881a3c2b8a29a54ea39f91f043c348f34a844591f0360c9493a6e12a1ed16732ac8fa068991d1a6468f9fbf41de76959458f90d4d5294ae8e0778ea57450ee55e57099b8694749b882c3529439ee7ef3))
(br 149
(br 71
(k 6 10 0xb54bc5452626c8dd95431316a50c8c24ca125e5e236a189c640f3a2a133725d239791b89b2430494c6c949a6baa4834a4e7305)
(br 83
(k 6 7 0x1138da5c21d8244de6a11135691379ad4a18b931d8244e36109475434b799e41e55a22c4a6a62a73934a4d8305)
(k 7 13 0x1425a8a12b50ec312f46d0e49c79a368731cd621f6708dcbe1f57082bcc50b045ac6c9228479408a10f2c15ccdc5ab1cee932260b22e9dc8d9ae5e0f27b4bc49c6d5a970fb0d297c3cf24e4ad2aec18289ba12f30d2485457f889a5f4540ab41fea29a50ec15088715c2af233b9132ba6422745409214bd132bab4a2bcd929b)))
(br 77
(k 7 11 0x23a97d1c1ee261ee0a9791d4bc7b90cdc9b91f3da3a23f2197a5c48e6a4347b8288ed0e42099204f2515933513791c865e7724687a6e1456492f3526f2197a2c82a467f9052872187947898c955c5ea5e5e1ed2f4144769230542155095ec847e983139bd4c17aad47e464dd1f5591f0799ba3f217d92326f1b4be0ac7)
(br 140
(k 7 10 0x4bd26990ff17526ad25e50e427b28c51857cdd3f3dc4c6387fa1c9731d5a21c1032197a5d3f23ec73dbec919e654e0a978a1a18a34be3e89a3c848992064247c8f9ec8fa4d8e24c4c95b53474a18a1a9a267b14d34a8e7ea7)
(k 7 11 0x47cfb23ec910514f2343e864754b2372f484bbc166e10e4aa42a12128da5eb525e90b2434a3a978f3619e63e32490bf482b044755390c6c4b84ca5ce640cbdf67719250849ad4c92849cc166e0c3879e5052468ea6eb55390f24247a844e5499794b51ad4c98f843a8c9ba4c9716aa724624e6e8f898639ec61a1c16cf2a714e4bd1b3ba4c8d87397a5df6ad)))))
(br 142
(br 100
(br 146
(k 6 8 0x24c97a0a8f27ea315628d961cc4aa4c9fa8d1e28c735fc9c4d89b4a8cb17b3751837a157e570e6478ba0ba8b23d2a82839a3c39a2d7e77)
(k 7 12 0x3f451b2c90c6c5594617e858d996f71374d8ee7797e7b877ac44dc8493a46bf05f91f230caa39bbddfa46c8296251c9cf765a2c3f4ee11e3bbf55640d462b4fd12f1b4988f12f3ba4e8b1168da5c4651ef765ad43deae47c23c5ea8ece7ba43377e895a5c5e9429dcde361cca588fd46468f28b3797c242bc938d9430458f73790bf48192624ce72f3b88daadeefb))
(br 125
(k 7 11 0x1825fa0a4dcc7a59ee7b089927373dbf411747539614b9eecb11612e5598f51a394b455fe0f257bf448536c10329ad5e3cab66f430ffa2882bfe8618649cae8e1ccc32421dc9ba4c8c26cc71324e6f1b0935785e9cc40c934592330d5e653b84d986651cdee24c569fa14c12ceec30a635a4d32650ba40c937e95a2a2a2a42cb145484ba774c8992b4fd5e9cd2f2f)
(br 90
(k 7 10 0x28447b2c1ce7e8d8f2931222fccb0c689ab4fd4b87e9dc7eafc82b2d1614f3752c6385f1de6f2f25e7ea3713415267511e798f33f6061fa3bd378dd852b11e45afd0a1bca324e7ba3c29e468b65ac45f9132fcb61ac3dc77cdd46bf42863a3d134984591f2712923e5e89a5c47bdd964fcfd0f34b084a4e6e22c9791cbc8189761afc5593761bdcee99)
(br 95
(br 146
(k 6 10 0xf71ee52d2c294ee4297a26c7ba2ca734c8c40d1e55d549f8d259d2781c647f9565e83dd47473fc55c8cd223cbaa11512e97b05)
(k 7 12 0x1230ab46e475546491847c8eae17b237e8a327e1d4b1264690d2bd9bc8e368b08b51891c3491a0673ab873147237e9373fc3ba0673799133fc77a6e9fc8e36a71165091f48dfa40c9bc8e5e28c9f88b9bc8e36256a7256f712b1de7650cdde7092528d8a11dc917995a12745c0cbd7e893a5f030cabd26e237233c91b1748dc8eaa55cf78c9dd32c3))
(br 130
(k 7 10 0x1ee3ba8623c779bbcc51e5693b2c4fc2ecdceec12364569a5685d1e665d344fd3749895a4c8f37b06baa70a77995a24c94a5d96c311e4989f976ba49c7794e1cc79946ff4d82e92b0f4d29347cfcde26d5725)
(br 140
(k 6 7 0x2ba84893568a33dc7ba3e4a692122655a44d2f3dd964244595f037ea5c2c6ba3de4a44cf71edfaab)
(k 7 11 0x454ff2123de4a9b2366191b84994498de3cca353a122b5864bca344d0d24af7348ad13656a8d7a3051b22ca5a5e7bc9428c97a4cd224ca33cd3709126c32ea8446d965689b2b5fa32cfd2b57a32d0952884a8c4dbf5623dc3b9972f20630cee790ca4bcef554c8236997791e65121a19dc84a4a9b5592530d091363298e55d74bd0a3538ab156f792865a2c979377ba6c8f849a54323)))))))
(br 130
(br 86
(k 6 10 0x93a36b59ec5e95f0b2a29c9538a8915f9a423cd22369fa6c8f648bd5fc94509960e648cfd1b49ad41ed2e2f5222bd3928e1931b9f8699ba5f514d9394bc4fea31b49bec43926c3)
(br 94
(k 6 10 0x53869284c992a6c8d83d8de9122e4abf0c33b88b5393729c46e8e7b9395466e4de7f254d8244819fc957ef325646cee29d3630d2e4a47ba5e9b25e8d9dc30d2e574ee53cad16cb)
(br 134
(k 7 12 0x29cd34912608b9b9ee9b34c942fcd2a3095ca42566f2fcd3252d67e09b2fe4a69a889294e9b29aafaaf2b9cbcc538f629cfb4994a5888f21c2ea2c29516af24a539f655c37d75252a6fb95a4cd2c1116187233b81a686a721f254d8f749cb107b9be4a539a44bb0e56cb)
(k 7 12 0x304f30d2a35091b49879ae6baa70aaae90f46c37cad272512b79b0c2064a22c9761b2c609e66591b19721b58911de95a4caf32d21928f332d861869308f95b2c9492b4fe4a6914647a46ba6d139575e626d5e1dc92a6c8aa9a61a4a3dc8b1ee8f18697aecad967d))))
(br 100
(br 126
(k 6 8 0xa6c6484c8421ea697c94848a32fd2f92bcc8f8a32fe4a2129790c2c9f9de518ef4fc9f9df09a587da127726e9b908fb4649b9f69b979030873890b25109429095e92781a2d7f29)
(br 146
(k 7 12 0x95a2b233cc90bfc959574564632ca37fd4c4ade67f9a481a3628cbf7f846d7f3f799eca8a7e43cbf45cbc24679a1e9627e2bccb95a6e5e7d12113f919fe874d92f4997e54c6340c5fcfd4626e91cbc3fcd2a30d2bf47ab49f93735a4248d2f438cb13f22e6e9b51879a6c3f91b15c694250aa323639a2d7ebd)
(k 6 9 0x163232ba5aa130b0fa3ed095e8b53ed0956cbc4784bc4ca32c4bd94b2c8585151ead5a83ed945197f1f1465fc2eba4a44ed5a5ecde12f31e62669a46cff5e87f9ec3494d7fd4c84cbd5b15)))
(br 148
(br 126
(k 7 9 0x1862c54e791434de42650f24dc3cd2ca332aac4d92f1367b29cf21373dc841752f2f32bec27f4b4bcca2134b25e813bad440e8640e3e14eb19f93b3049dcfe9697c6448d168f8aba2e0652492c7c8fc8c7da324c647034c9255288b14721337459957abf)
(k 7 11 0xbf609136588b2fde75d1568c88b5f83294ec132e1f4d0fb65af42045d53450af6962f4b5978529b450af57f250cb29cca4d97a2d56232df61f650b04879f6cb908fb2d495a84609970f8993f4243c9620f250d5cd252b042d67e84bcd7f0d))
(br 154
(br 90
(k 6 9 0x3dcbf11e5397ef32267bb2c2fd1e4fd26ad1e63dd963cd7e40c4bd1e7330ccb24d5a9925e1f48b29c91a3d96b1)
(k 7 11 0x172cb3ec4c962ab2fc13256c265e3dd5d25f0930d9611e3ba6447ac5562c42161a9905ea2d862f6132f0bd29c77186f74cbcd7e4bdf6651031dd32568c36595628c2c54ec125e5892b61b2c26ccb30d32ad87861a132f10b53a1261bcd7e32c97ab5f6790cb408cb589150973dd968120660996b10c35287907755b04f73ea669a1ee972fc1e8c340ccb849e43c8915fa055b19))
(br 94
(k 7 9 0x146569968a845d5498995fb2307ea5c7e9964697bec1e691c6cff92aaa48d0b534f312390891a2e62fd32afc65a1632cad919e6154c3a682fd874d8a84ddee9b136cb25e7b9263fd2343ab421b373fd36a3069869fe40afe4aa1)
(k 7 11 0x7db047d96acb045afd0a2152f4c9214bd39518796087d96aa765c8c48c53ced7ef32320972ad373914e48c6646fd095a07195f8773bc4bd2ecb146bf6184ade625c22d0abf91a9c2fdfa79996c3588256797fc3c2e879868c37fafc2635d4845fa42fd09722d87153288ab0cf3232467fc65334d))))))))
(br 99
(br 125
(br 88
(k 7 11 0x2468b454971154b5293fc95c74a6852060a72345adc9192b9493982820d0a51c8381cae3a20c41a64399069526ea3a2e5ac114747d2e4fe32fd1438e88dc55054769a9a88d923a69233fe86979692d28450c1672ad)
(br 142
(k 7 11 0x858da86ad13642adc0f73188589a6d6e1a434af4a556a448f903a391f12b479688340e5612affa1818d0b1b2dc2427ba15362d4734892a7b9bb047e9433fc3c9164189697b4339cde42206c11564d983434948f92326e6efd12129c6d2a09bd0d5a8312d7e842d1e369b898fd2dc4d92d29c6dee99)
(br 61
(k 6 9 0x1352963f642254915e840dfa9516b4b1fa5ec853329086ad4914391f46c8fc0d2a26c39a069915a9190bb425aad48854e7239cb58305)
(k 7 11 0x2b491adc25646949dac123e47e5257d3f1394b50b4391a644b5035288540d2d4c97a949da4d4ed1372d2f5fe2b4559391cd4ac111525ca639a648a9154c9217f92d948ad82a84488b75c891a2c734caf50322d4c8aa5a4b489ab2fd529152372d3f57a7f889adc89b04fd948871fa957682867222c9196b060a69))))
(br 90
(br 88
(k 7 12 0xa73bc1f51d4192d3f5154e48ed76471f1828d9e64d52d0b6264b73ce6f1db09944295e29c8f819e614e4790b2314ef34588190a10e37c8d5ec10fa4385151d539d48121d5ef341cac3ccb7304fa12f5b9ff654d65a2ba9915e81b063a2471f12aaf287037ec648e89797823291aec75822848f29de623a94a9dfaf5)
(br 76
(k 7 11 0x12aab25e9308ea5f234593723b4b49cac8591d7b877978f312b033d8919dd0326a7691d4be471f3984ac749bcbd268f03f6972912aed3d8f33f4ed23e24c779ba56951423b90a9bbde3a40c8e90376cac25cdc9aa3a0aa5d2544e6ce8776c7e5e83153918ad85841ab65e4ac39926255072f106f78ebbc4752609379a8697c750713)
(k 7 9 0xf3022a1c6b8cab452d13ae88fcbd139691f29dfb291096084be92aca12a156c7428526232a19288ea856e44ca723aa1798465ea20d5e8114997a855a3d4af28444e5a8687349e3a9360c142b4f347460c7e963cc3dae52a2571b23646cf3959ee0a15a2932341cdc4991e2b5071f11e24cb94bcae5eed)))
(br 130
(k 7 11 0x4847989bc6c4ad42f353c5420c58cade615d9cbccad53919217391deada3224c7b959bc2f4af29de656a0e4a1e65b92156cdc3cc5ba4c56a0e732b76a441073757956508f5588931234183aa0e56af2324d95a7793920c9395a864a3cd13226831399ba565764e1073989bd41a45d4586941a8444cda8681652b5d8ea4d4e0695395e1a54a21a34ce55b370695395a52caddac1)
(br 85
(k 7 13 0x12910b1d232898734a9237b8a1107191197ea5513142f73089b2365089b96a5513246f74293946c4de3a85a46fd11b44e5a7fdac42d237ea370912d40e8646e6e8fbb4f29914a8e9435ad3250d1f768a70a726d0aed2121ea49a9cf2a508e9e4919952db093747d368ca664226494a3aa789891a65eec107e91960a0c46e46ef4c87ea0e122b48ca46fd20642a3245b054eb1)
(br 80
(br 142
(k 6 9 0x3044593642982991e624d1948c951165d60a9c2468ca541329b91bdd832511f9792f8c92513641cbd1f9192513649c6c25d4991cbc41bce6f09)
(k 7 9 0x42c4d9172312591a1648e1a42c79a9c8591997c969aa5060c969a44d2148e1a183091093ca321e5369996ca490849537234be2a0db252665a4bc949e73714e4bd064bc978fe992dd372384af47aa321e53215b2f25a9bbce124652f48c4b51522b0995bcd16b1))
(br 75
(k 7 10 0x46c4c8f558bf42c5fb190fd2f5720ab2111d7ec642f52d56a1d324b51b08f96a328b58d745b896af55a295722468dc85130fd3b8835e87724e3247cef44e5b2f4c88fa272f1fe97c6447d1e1578f97afd41c8d63091195696e0eead11b3ca9d3223efd2568fcbd72ed)
(k 6 8 0x1daaf1221dafd40a9c21d2115f2f76ab47ea5e8e9da1fa485da7953897c243ba067ba44769e55a9909189179cdd2b458f33f4c122d4e26497a2e12b1)))))))
(br 94
(br 72
(br 95
(k 7 9 0x12530eab1b0737d8f32b4fd61d243ed6e30e3628c40df6b79685196e7330dfb29102556360d71b14681987299692d16e51bfc358ef1b918f32468e86b1de5b1b3fdee9914628cb791877798fd28cb70c35196e7394925475150d630cef2324a4dca24fd1a738d91d10651c948e852cde6a95bcdff09)
(br 125
(k 6 10 0x1ee992dc338973dd3225d965095e18c935b9dc25cf742839bdd3244c978c7233dd6e9b22a234398ff4bcb5324bd1b3fe12ad)
(br 130
(k 6 11 0x2b5874916f29037add3615aef15a5bcac2b4a39b8a31edee4ad6e9b928ad6189b4addb3907726e721dcef1da4ad5d92a6d6eb9)
(br 80
(k 5 7 0x3bc35cac9b212769867b9dc9488ac94ad84bfc6596eb9)
(br 75
(k 6 10 0x77237230ef2d1963bb0c658b946ccb3f4a225e9b44d1a25e65cd61e3f48995342dfab93fc18c5bd4d372996c24147092e43ba665e61895cbc51a6c77878cb236659dc6596e7e8fd8992951a6e5aed)
(k 7 9 0x849da2c5fead32c949fea3051a26b74c88713f4dbdca9a7e56a8e4a2b58615a8315a5b9dc2e5377b8f73b837cdd135ba6e1216251cdc4d8ef1b136b90ee26af74d89965bfc3b8cb2dc2b96ea34dca61e8d))))))
(br 75
(br 126
(k 7 11 0x42bee5b2924654e5a1ac8342c241063bcc64646eaa4dc52e52fb2367b91621b6722d5384c8cca3dca310932ab4418d62148b1ec8332afc1ccc3529de5a9908519652424c342c89bb65a254810f73ba64859628591ae4475294c92f0858ecdc42933298484c9032126e26ea7092e5dac9)
(br 132
(k 7 11 0x1732325a4b57264cec918a3172649434b94d5c28c94a6ea9c4e5a3dd724b562197234a5433908ea6a39ab5622a6ad6491d4b4734c92b54cb12843252b3b4f52a8ef40c3bd4e5a999487d136851421754a42b2c649ea8a8a58a5a9d865a9aa65732f1314de1a4ec64cbc1ad59648a34c963378e8992465766ea12a695b25db1b)
(k 7 11 0x284c91f6b90fb32d7244cf746c2e6a68e987233fd2f4c93932461ae4db1514e1072d7d88dd55154e4126899ad6e3bcbf51cb532204ff0fb1b1969789b8d8cb4bc959534dc6e5aed64844cb196858c8e2b5d26a11b238a8cb2531b1372f96bed7285)))
(br 87
(k 7 9 0x84a8cfd1394250f539f68516e255fa0f74d8b153a344a92f498b73fd231ef2f4dbed0ab904d89b5195a618489b1fead8a87dc0dfa084cae5e6b1239794789891c85139ba6c898ad9b89fadc84917374da8d0ac9)
(br 100
(k 7 12 0x2b47693745a6c7f8ed39afc4750a2fd323fe4a1fe8da15db2111b3fd3246cff92c54929da27ebf4c88517e99948429841a45742a2c156a69f9ee2426545a666efd0f7658855f8cb48c2167ebf8d8bf47dfe10b130ad9fa0c8a8aec952d4541fea6acc7535308570ae8b42a6c9a88daea2a12530a34e627e5742afe6f09)
(k 7 11 0x7eca46593f539de9bc24236729488510a8d84c3c8ac14bf137849fa212610ca85b08455099ba2d367a89f9169b3d61e46cff0459947f9159ba349bcb4c30907b22cca43422ccb3730bf49ba3646e2a22d1b9090d0d62fadc8695e5a4b42bcde1248d372369b9ff2d7ba157e990f59489929d2530d0d132ff8a90f48c3d4bf81ca51b3fc8e8da8a8653fc3fd592dd371d30cde12a1)))))
(br 119
(br 96
(br 130
(k 6 9 0xab29c7aa8c14e694797255ce429516435422e5ea22d972724e116b996829cd28f0d2ab1164aae6726108d1f6a53b9253ecd22b5962d5ea73)
(k 7 11 0x4b4518e6ff17e1dcf755881a2c735b8592554620ca30ee7a9cd4f2324a8592524a3fdf67324a90a1b03a6a943d4a4c3646b114628c9bc2d564257e49449cf71dd56992724e56232cbf1dd32b513958a9e47351215b94628c772472b508854b4588b75199477558b110a12a7b25e58a2e06b70999092a58a9df621a50c9ca991b91a14849463ed091a54a732ae13258a2d6e434fd53c0d7f29))
(br 90
(br 130
(k 5 8 0x11d4543c9932d12d64ab44b69224d925ccbc49c943c99211a975cb2c2b50d5083cab5025897339)
(br 142
(k 7 13 0x75212a110312f46d16853f4f24ac95a2e12b109325e5e584f5518a320dee28c835f88dbdc8a865bdca4cbccb6126e8dcac3f52f9bbd448e36bf4592d58484cdd1b27f492064bafc61bdcee2fc22d7ea112b33a4c7f9dd2a991261752e5888f25cab7b84bcad2ac9)
(k 6 10 0x3fccb2e425e7956996812862fcc3518796592d978cb425fe2fd0d079424eead4b616990fd435151fb39918a332e6ab11fa9686592b2d7f8f52b616c9)))
(br 72
(br 130
(k 5 6 0x5f9397aa8c8a8fb96a4a234929f72d9cadc2428ab0e9223c7da0672ad)
(k 7 11 0x4a430d5b1d18630e520f74bca38ea53094bcb428d325891511a56ce51b3f54e29ca328451ab64a2b4a310e3bb2c5195aa161c8c234ad8a9fa4b458b2c3c9fead9a85bc945bcb430d4a29c61a94cafd9488da9c8d9fa65ac42c4c649adc1e4c6ad8ebec6192d4c91d84840e131d146265872d9487fc24990db29928212ad529cc22e3a96a8e3614684909398529ce371d1863994b4fe0691ca5fabf))
(br 81
(k 7 10 0x11af52b484afc53a4a6189bab4bf84c743d52918679908ad8ac147a8f5455393f505538791234dcf3153f5862b4f584ac44684aaae5a48c48646969234b4fd426e659328ab0972866e55965ea4b50926e4546591c85350a19bc3446e5a26f1b8aa12252657e964818a18a9fa46d0d4a4ff96a557e99)
(br 132
(k 6 11 0x5b99613731d655aa52969a8b732ca9bf54ab90fd909ee5f839ab49aa9230a94b9978fd21cf716f2f2fcb22371d42c96cbd16992367e90681ac4859fe8eaae48456cd65e15a938d91d4bdfac9)
(br 125
(k 7 9 0x58882b2d72234ff475331525258894954969f49687790c75321634d1973525a8dca572852528e8399271b4c85098d0320a8ea4d6e0cab96588312f4e66a731b463569e4196a594a3a5645fca4292f72fe5a4ed3750e431d4c88a94c831071f40d62fd)
(k 7 10 0x126858d96e56997210992c6468ea0b150c91eab191bf48287ea2d624a410a7ea2e46b14157246c5b99656c848ebf59248c236468b0ce2fe5a7b8938d8ee2dcb12acb945a141271b3de3a3dc8e9628b91bf5335d)))))))
(br 129
(br 95
(br 96
(k 6 9 0x778e9db572dc8e8da45c9c9f93f8486912ab111ea5a487724e5ba2d330d10651916284a53b8ed254aba2e4e0654c92a8b5b88314a6d2542c4d28b53ca47693b1173f5b8ed22e4e0699fa2d4eab)
(k 7 10 0x40916c34c9454a6132f08b4c94507361cbd62fd212458c34246994897c8497c25da49cb71155595729e1a954c84553255dda951568b64a8c30dda3cc4abf562106812ae0d64bcbd867724e55d3f7e8652065e8b4cad430d4a5885aa2d322324cc945b93256cbcf3408992dc8d14d22d6f211164ed3f8e8db0908b5bcb45ba4e55c951b5258f8b1294b79fbf65291))
(br 59
(br 74
(k 6 9 0xb54648ca1ea715e14f292e5223f56a43453ca5831f0af7996e24687c34b96095721b291331d3b4c95acac245fa4358243c40cbd6efb)
(k 7 12 0x23c156b585d0c7d88f0ce47a4476a5e3efd08fbf6528e8af24cab76b04f312987b2c106af0a12e4ad768b52ea5e3e16a64c745a9025cc8d0f6582656a4d4ed5cc8d0f9586096a5796f2911f3ca05f72f0651da9111aa76592d197239584a54a5ca5c91cac6095a4a55e2056efb978768ed94cac46aa62de522dcad97bec94b2e1e0c997a869721a51d4355bb4324fb7e8ab60ca63f21))
(br 83
(br 74
(k 6 9 0x2468f2467da1f2943412260cd529ae8519e65ba4494b069a0ab0f658bee7e1564bd345f8fca5fa27efd0a147b063b19)
(br 64
(k 6 8 0xf310b9aab415b398fbb49191f46652fd0569e61e32e468cc841e4b51ad961297db2cfd76c4c24486ad5236595a464b579894ad44fe461233f94c65fab1)
(k 7 9 0x43c8ec641968da38a52528d3b61f2121e7d8b927f0d3ec86a530f9583063a25290d0dfb2711d609fb3f8cac40ad90c2cf3528fd2563f632c11468d94891a8d13484485225a87b60cac28d21918c187bd5da3ed0f1e665c8c32cad9a9297ec65626d)))
(br 125
(k 5 8 0xab2b42b51f7e83c95b47658b92c4994acad97a5c4ae522c495a3856a065eb7)
(br 101
(k 7 9 0x324a32c44ae1a5cc8c5c92b94c3c5094a245190c92b995462468ca3d632716e2e4c94b8b725264972977a89795cbc25d7217297529622e5922bc64a8c509922722ecbd7297769b45a95e25eb55b861ca49696b2f05ccacf53cbb52e81)
(k 7 10 0xed12ef52b45ba4e5691d7aad42c56e4b9290912d52b1d93c645a95e2b52e49cb710997a5c848b14bd6e2c64eb547cac305563b4b12555e1da67255460fd58946b50ad97c240aab52b4b997bb52e12b2714a768b14087ec652a9747c7c9490284897a5c2fadd1d5a85bcac60902f52b5db13))))))
(br 134
(br 59
(br 96
(k 7 11 0x99474266462e4a5132849f68d9484cc8cfb8e8a1a844690b0f11a475534293739bec2ac992868d42c8ddb2110f9a8ab2d44d95639bee3af7034a84a52ba9976850956ed0f343a650a1e46915a8d0ed29e6e7da94e6bf1722e51d13f55e525ca349fa5a69398b91ec0f32b5ca34878509eca78d94d14a5c94353959a67305)
(k 7 11 0x799e4611da46a144255a4a5059c87ba3484c7484bb50aa11095690520acb14afd5c8fd15348d4e5690b529e4bf3dd32970bf859863a91b8e91b76842d0339828ed3dc9c997055c8ed27f1d25642d0e919f7590fd4189761afc8ebdd32b5))
(br 69
(br 95
(k 6 10 0x60ac49924e2345155d4b64e99609a423a5f5a8f72dc3f5573786b5bcdd462471b588b121c43cd2398992c46991adc3d96248ced34a9d828510a476124744bc8d322650992846e468749d82a1)
(br 149
(k 7 12 0x7932cf31e66119679c543dd1a5085ca12a13ed6285186499da82891abc8528e935b8264a53b64687c84f7415969708776825d97055c8b7196873dd322bc57a0b1b10af315e0a6a129d0ecb58ad44a4ed26ab10d258aa7059c876c84b142849c164ec1)
(k 7 11 0x20aa724e16253c9e0a4544194e970995a94f2791b2c2367ea728aac68e7bbec43d276583ee4329253056087bcdc7b96efb0b725c51a432791a1ecb4c9948584e52f1b8285389711aa7a3d0e46183053b44e4b725e0a91b2c82a9e1e304a39ee53c6c43e864b68eb77d860c14609728516e16f05608b151abc7b8ca8aa866e9b)))
(br 74
(k 7 10 0x57a0aa726a9492e2151525e471f23e4292e1f653cfd5e2bc53c3c29d5f050e64295efb60a6c4c8fd3489696a99428970f29486f4c8d2a3509271cc1bd323da844ca1582bf0ed42842bb56e2dd5e4151d3b425c852be72b11e647ae45090a1bd26995a8af24e4295ea72522471d4c9055cd74216522153248c57c15732505bca67242bed832b)
(k 7 11 0x2e4994543b6369f9ee4a65a8504992d31add1b32df646d39769e44b6162c6462c652fd16e6590a10b3f4d8795681e71591a0aa73ec58b0e56af1ee8289758821c97898cb7ba64b1328ac9e47b9da3deb2995689921425d86a15f8f30c34ca725ccd45c84992f5b9cc141553f2be732924e4292e9cbb656b5))))
(br 74
(br 149
(br 96
(k 6 9 0xb724c82c9c3b9275090a11aaf2153614f2721526ff20a2951b2331d41450926999288ec148d2c47fa468ea66ba8f0af4692d4149ca4e8d9292d25b057d82ec144da36bab9)
(br 90
(k 7 10 0x57bcd1b4544995f25057ce60a3245095f0592842ca457927058d8a12146491a931622e51aaf79d74215e69a9253cd9224d2511ef316264ade0b2d05d5085babc855888f2dd9224c498eec34cc749c86344c935b92d4e5e61dc1ed1d30e4e4ba8496a3a850b99ca4e36ed)
(k 7 10 0xa10a70c6fb589da85064c748ebeced42adc25b394556e1f6b142abc3ce6a284af8287996f19284ae9422dd5f05a690520b1b24682adc23d86f396861c6c61a2af30fb31ade3a2728f142b91e6a70b9968f39caddda91)))
(k 7 11 0x4b4932bd1f18251855a8c82b0448bb54229c7fb0526122a3226b73055f19146608993b4474ed5bb250a2e4b720a3ee3aa74987d9dab73055e9b0a526476a4ac9518a31cd820f748e3a96a6491bb4494ed51b250a28d233052f14661c9430d2e9f84b48cc945c6d42bf1727e8b957850bb429df68e9da52bf426cfb91add220a79495cff08b2666e8fae43ed4a474bf539cd8277))
(br 101
(k 7 12 0x76a326485b8287324cc34b9f71b09123a7699636186974088d2c4c35cc8c324fb8d8654ae0af710646cb9918f72ddf60531cd32b713240a9446a5ab94bcbc8c8b9829291fab991c9c234b15c8b1324b98295b4ae530f)
(br 125
(k 7 10 0x14ec13f424d4f1b2dc5b8c146cb776c3c8e92d3f4a4a761965ab791bdc475fa608a71dcf61271d0858e84750a65b2c8e3623b5324c8e9fb235bcdc2e526046ae481919268557939246af24c31926855b8b115e49adc20d4249a645797258bf52f2f)
(br 95
(k 6 8 0xb11ee91a6429d82489327718248d320ab91a6497a46b17ebd41cea646e46194ab09b5b85f7bb25468514692923608c9102c348e36a1)
(br 83
(k 6 9 0x49d05149428fd3b48d578c150c8c2e91a305db0f0c1828a9bb61e2de472b0a33060a2cab14a5fa3f4175431b8e8558e6b72843ca0a50b05db37)
(k 7 11 0x30464bf448bb44bca332d8482a9a96857ac5fa76c64579465b91d24e39bb582147237ebd448c519830fa392311a969db0f5b882c6cb97b91b264b7304a323a769fb2315e2c582518949db0f48d6e9123b159ba6c57891ae4b14c9371728549d822bb233b443ea62535d91a6d6f2b))))))))))))
(br 118
(br 96
(br 84
(br 125
(k 6 8 0x435170e6a731c44e3624e5f0f25e2adee0f70d21a26d8f1d3c8530a745c0c9382ce429d265290510382cacaca76ad3d89b284bf9789b9ed1b4bc49a7681a927925e8da863b21)
(k 7 10 0x44c28d4e1723de72694dc349b9213de1e21e798f87bc7626ab21e25713798899ff3723b0f9090f0d28d9e73725e24d23439471f1297993797c4e12a12529c8a72e4959bca113626e9b29de7293488f2ac538a179ca62705081d5ca34be1e43d130d28ec35e64ac7b4751321f1f9093b43c3da849ba921ec53a6e6950c3450c4e12bf))
(br 99
(k 7 11 0x26c7e9ea26ef511a20e5b1f9091d20deeab12f81897ca5fa4be12425ea86ad45292914b39348ad4ad1a13990cdc9089b0f634a9c839ccadeb0523a4b50382917020e3a792361af7040ab4834d84d8f753488af40d1b059c8a1a248d24429caf41d2c4d94e56a5650e3a85089569cc475173c91a0f6f582ce48fc0e42fb)
(br 129
(br 59
(k 7 11 0x14f0511d11f0565921a1a56f50569e695d5d7e13f94bcd474e44e67ea3939abcae0a28694afcabcae1f0d053a0c96a1e9314b9490f9caacf22ad0f9088311a55e3aab5fc7c53905559478690f2729da3e2735350e1eab2870d9092f32d4711d978652ae8e4961eb71398ba3e12305a3a1e1c5218ea9e52fb)
(br 64
(k 6 9 0xa51f647ab420ccb8babc19df62347b89aac23556bf2521ea794864644c50ea72187889ca4a98f7217d97e21f294e494a72959ecb48ad3d52b9c92b949a60aa7)
(k 7 10 0x43c5b94f052fc95905658b729d7ef50348f2a553895a9e0a0d2a787c345c8a78686b16f2f41453afe5245e42fb15682829d57057a8fb24e2de562954f05868a129ca53fc52853ce5eaab90853cac6594e5fc7d138484186553c7c3294e48897a0ca787c4ca38915b86553bec20a7b53cac938f34ad6e53afe526d)))
(br 134
(br 59
(br 156
(k 6 10 0x41bdcb511a0b95294ef33c8799089b2adef0f26e54c2794f1d3c8892644de3a79236422bc3c91aab7bbec20d365391e204f650c79d5c5c9e656b2d1a24c529644adea528b534ab6a705)
(k 7 12 0x7da0a9323a4253f56c8c9191da1a0c82bcc558f35fa0a2850f15a79afe12611f64683cc8c4491b21247095688dc84bf3dc5fc8cfb8e905799cc2fe46286a9ab4834748ec8c50e3afb2870f9091d3cca9a3b0f9495320cf348cab8bf79c3e1285))
(k 7 10 0x93a56832d22fe92ad20af343c8291a29e5629cab24c85878891e55b2120a95a1e414bf29de7290f35a87914f530f74da361e51d1729c53c8426d1af77d8cb3d414f274adea23c45d069b10656a35977714e2bc49b2ca756d4e0b39052c14b59c8b52fe1214f232fc9c97e46e42fb8e9370d2a74184e56a50cdc4ae73057985fa1229e4285253270a6499062347a9e5054d8828f35353ce61e8b))
(k 7 10 0x50cbe464e42ae73274ac978812ae73378292710540ce61ef50734e66e4ac4dd2f7ace60a2051b0a740ce61efb023573398285190f97c2490a62978d3057a92f23a97865ae60b3911b8e88dc750a2ae73217d8f741465a267d8fb15e839791b2114b7fa1e24489a5e4f7dca482827a0c930c649d4d2f7dce50317)))))
(br 100
(br 84
(br 137
(k 6 8 0x7ba36a11e63dabc48bf42868a3ecf340ea3292365584fe3697a851f0907b2ae4a26cab7e88721e9ba3e973de3721)
(k 7 12 0xff091a867e7e9fe7ba3c84932799217e8911a4932851f37079bfd3627e8dc15093dd1f2b1fe40a423fd099d87fab47ba8c84bcd42bf051c85fe4a43bc86065849103dabcee46d37217e847a8c5593631927371565f89328d1e7184c7c43a5e4642be4a24e6f215688ba4c8ca42873de362ac9322e94a328115e439ee9110e1ed1d3b8ab7bc85fafb))
(br 94
(k 7 10 0x1f642513212a165adc26489913849ed721fe7dc845cc4d6e9b21e1732f22ecb84881c84568b965c24fd8f8132b984cbc5949ed4e131b3f6269711384889bf502089898892b440a15f6930c20f62bbec2bc4d0a9b908f3106429093dc7c9788da14b790bec4d884a429b42889242f73dc4d22af1fe245fa7a88ba072f1fa84c6c42521b2bfe3e424214912bd4c84cbc42a1e0919ea63534bc6e26a3)
(br 129
(k 7 11 0x2dc5bae4bf090a455e5182d65245d095ca5ca37ab2c255562b4fd15a832fc424895cb2d2e1032f4855e1fe55a0ccb1215fa55471f0917e8fd32cb75a8ad2ac204918babc22ce22e522b79c865889156775b95aaf90bec578329ed6e2bc7ea5d723f45fa555615aaf07a9ed967ea5d0313)
(br 139
(br 64
(k 6 10 0x25e9c91e65a444bbf4ab2b44d8833ed13215fa20c4e50a9356913042a6c91a998c97a0d96af2361f6939791f12f49bec25c8fa8c4dfa1138cabc971f67e95382a4d96b5)
(k 7 9 0x97c24908a32bd22fd0b52dca397bd45a87aa6d6f2b1195796a3dd722d497ae43dd2f5cc6612284b5142b982b2c15e917e82e596919c85b996af2ae42fb10a146ab9081966344d3651add222451f25f1316efb051bfe6248b2d6a95))
(k 6 8 0x1fecb26d395ba445b882b2d2eb504d996915b905196ff519054244c922fd04266f1957b2c2dc48b2c8557bed1721)))))
(br 132
(br 84
(k 7 12 0x4852b8793d2b2a14866f1b0a75a84c90b375f8a4afd3750bcc24d32478c723e9223d721fa0ff43a85e7495f82fca1799ec5f8912427928536ad1363cd7e990d24ede61ad220d2ad2a2f350a3e6e23ca3237212854f1905190ead5a8a314e47ad52243c97c66422e4538d243986979464de431b50c7c2332126ea3d449ba8ea114f0f8d816b3749d441ee6e94a85e611f510a4bccad47a865f13)
(br 72
(k 7 10 0x4796e90cdc1075d4e62ecb26e65bd48d9e6658b732e732b05acbd9628c5ccbc9eb2e3e89c0c136b73ce6e6587e9972d43c65a863e20b1b1967e932b989af415b37979e62e456a0c9ca42a72364142de0b5d9c9514d429e0b5d79cde324842d53226c8356cbe3ec7)
(br 80
(k 7 10 0x2143d93748e3a61a5cf311b32e2e2e51b3cc2652ecb95842cdc4866f2b14f0f1ee3de3acb10af386a2c8f8b995a26435e62566d65c0c44cc22b4f381836aaf2b0f661c6c8999644e3632c995ccbd2ebd)
(k 7 10 0x5ab2c5a94690c7d132a298a425196b0d0715a838ad66e2072f5f890c64434e2b565a2c989313c8f35f83d93747d2b97c843d8bf97cc52ebd0f74866e20ca70f320e5e7bcdc95c863203ccc5195696b2f25a8cc863ec7063c65134c90311f81ad48ba1a8b0f59b9ee82b1ce22f486916b509b7b91f97b1e62b9))))
(br 92
(br 152
(k 6 9 0x81879c658efd0b722e5eb2dfe81a0a415037ea4409795bfd0d8d91323ec77e9050937fa0b171164bc0c9c89795c3596b5)
(br 140
(k 7 12 0x5093965c5cc71063ec1ed028308141bcd8efd09531d3220a4162ecb2a64191f25e8363bf44c882a269765cad0f0a786849d3782a9d8ef340897a6420a673dc9795b2c86bcd42b5029a97a3d6a8108f1dc45a9cf795a85e6a90a14796e658931fa8f09397a644bc8d45adc7ba5e4e51acb8b84bbf48f9428f548b714d15f3982bcd8e91)
(k 7 12 0x65ce48f8c722e63ce5f6fd08fc0e7222e87cbd13a888fbf44bb2c40e3e86ce48d8a8a5d972b43c5794b4151353bcd022a32b46c25e56cb206f350ad441431d1e1172b53ad489a85e6a923e7e891a5b1f81a1e3f45ba54818f5196630e27ac0e2f2f7d85bbee0a45cbd2a492c0e2691)))
(br 84
(br 144
(br 86
(k 7 11 0x14e10ea75191d4dc3c30d4e47d36fb12b29e1a8f89b9edf63ddfa47c1e66efb97886cdd2b0631cd7a4756554d26fb15f131598cc7e36971134c85ecbd2e14f032f4869fe8551afc4dd43256c3aca3a0ee4392efb0c37dd66362bc1ddf68fc6dfe4dc7d8fb61d1502a1)
(k 7 10 0x44c44e6ea11133c8c350c3c3b90f474f214e55c744394ec350bec26d5626e1e2367726c8ea5e797d92f5f91b1ec7dcbe329914e8fa264743de4b0f5fa8c3ed4752919488ab2fc9b9034ed493cbee3afd))
(k 7 15 0x3ecff44c9395a3a44c9387a64a33f44b91ead0f25a8775fbcc1272f30e561372f87814f3f5a97e695683c96a5457e694bc53b0de6810c3799fa4bcaf3dc9c899878936389395c6c57bf52e27efd04fcd31b20526ad0f73b8fb35a269923d6a9104ae37053dd2247492c3d4646c89cfc475ef5d11e3ed2b8da1b51568f726e254873dc87a9c56cdcd28ec35e6a1))
(k 7 12 0x65a369712f4b947174343cccb16f4d494ad7fa2e910f34091e1229749e3630c32cf3a5951939a479c75fe1221053de568134a3acb1053d51e2b5032f8b87bb2d1b0a69a5464cc3c4c8f765c7420cc24b92740ab4f386ad45b9965794628e1e568414f715a9795a1f1b0a35b99656bfd2321))))))
(br 122
(br 96
(br 130
(br 156
(br 99
(k 7 12 0x1e685cdd2b106508528baa120cab4584191f373bcdf330ab20e27091262560daa189a4cd244d02b506989885a063246441c4c106698993749cbca06326da687b2266924289a1681568959a61a4844dd1334d763aa710234840a6c913d85bcde3afb)
(k 7 10 0x204b947455d2729c6594f61478fb44ca7558a74b57303022cd28f518b915a8153885a2c56a9d56ef26610645a854e474459edf61170b5286f126b50eefb0aba394a8b0ee24e95a9516a73488b116a708f22d4e7b0fb29d5b5311653c2d030d))
(k 7 12 0x45c1a4b5869e4778818ba1a8925e0a52acee8b3ee863ec558772dd163dc9baddf7434487b1172f5cc8449d3a9592b133aec74818b89f9cca694d93cac999171d3ce1a4ac8ea6e26c379ec8395ccc4ae7e4dd2b44e4f4d2262d48b41cbc2a33799bcd8e4cca1c9c20626539733f81c644dccbaea4206147916518b141d5c39cbdde1cc9692f3ce6b5d63897d2c5692d4c5354e9733f25689d1c8bcf60709))
(br 142
(k 7 11 0x1e5212fd6108ca657e9d0fb9097eab0aea657e4647dce5ee3ec508f29990c349ba1e7d865a8c29d56b18c852963190b18cafc5197e9d1f6ab8190f17e09a44d7563190a57dce61a1565fc0d1743c8b8a55746b9bbee428b2424dc89cce7210d9ba27332af17272a7558f72c424e27395a84191e24e8b2454eb18c848a949da6ea1c84898f716f133489152ce5f6c7)
(br 88
(k 7 11 0x79d241e54f030479374da4ab31712d8bc848188326e2e14d41c5d0387823d064dc5e560e6a740de71921e848f38c8b52ac55c2455881d361e95c662e26e45d56fd90884c5c8496a45e332b041c669a29d21426470f0a74261e4de32f386a2c85a1a4348baae422d4bf84bbc45d095a9f610655ab52b08353bce32c7)
(br 154
(k 7 10 0x1ec4598f2f42c859198ba1229c5c93732d468b4c84192f4d99717216a740c3c7b94e42440d0d3beca992ba2e2aea1c3c7b8ef31e273985aac242a73c9030a779a063226f2f848ef157559271dd3a1f479a754f0321e79c3532bf)
(k 7 10 0x4590f40c645f94f0b12d85bbc42d2f4592f4088b1ee95a06331724695a1e8ca730d2168b92342e1a3cc899467bc5c204838bcbc8b8a7818f363c2e323bc9caa703212f32428c863a84bf84881a568b7dcbc4b4a146521a988ca0cfb97c5c968f38c8c79cc2eb2a5)))))
(br 100
(br 94
(k 7 11 0x5b9462ba7dc3c51c2ce737226999f68bca4415135b99699932b9266146799888b8917dadc89a6e8ba8c48b2e5315102172914c89120457ae6662048f8bf998a38b92f7da4652fd0ef98830a8c4c646739b8a309b9ad465b996912865212f2f0c23696ea11297e84dcdde61dc89a5e9b5b89b65a457309)
(br 119
(k 6 9 0x25ea14c44bd131730b42ce45ba7291252244b18bbf48291d4152215b05408828ab85a2eb720a8bb2e62b5089c2d5a659177e88f1cc58ae65e4c4b15a8b725e58b2c94bf52309)
(br 129
(k 7 11 0x2fccb2925f8bf798af2c44bafdfa44cbf51841516fb116bf5b848abc25cfb9794615d628b65ca4519f622d7e28626ab0fb5b91f7983694745d1aaf11746a5d961f72f44c8cac5fab9196216721234a5f6b78a9133edfa32c2c50689996fd4b87d9e644dfa4bd1765abd221e683098cbcb141c7c45dfa4bc58ca56efb16f1308bca55e44d294bb2d6a81)
(k 7 11 0x8f2e482a128acdcfb0ae885849318aa8e6e2d5f72f0a3388f728d2208f8cd75627dbf438897c2522988a3948a3478849c446a5e915c8a31fab92a699a46454fd51a3d62cb1134886324c8344d6a8a91316a56a0c11327ab56a939785b95e58a440f32f4988d2b63244e52b56590b26e52df6659e4f71072f44c8f84f454979bac4246a6123537b841a465e1069158c65fa81))))
(br 132
(br 94
(k 7 14 0x2dca391a440b9959de2e626b748c14519722dd0563a84414bf489421f64d8ef1dc89a6d1a5fa444dd8e2447f4a572a15b81e66eb10831071382b1d5a0b995a2611650a5d072326e91afc486564e922fb13a1732b44d379ac3d332f2722e65e7d92312e3284ca5cf32f87a0acb12f9092220ca321aad5883cac4915f921123297dbf45f937272c782a1e244a10a13bcbc5093798a3453ac646f3)
(br 88
(k 7 12 0x20a56cbc94bf4107198ba0a22e8343646878bf48d371373ed73470c320e6e7da472b0cb5cc3e5e24694c848ba470d7e8a732ca3a3214f4791a1e16b599bc35e68b26e4b89720a83568ad20dfa14741cad130e6244a1aecdde6c7)
(br 130
(k 7 11 0xef31c3996181881a74737792b44d8eb71de2dca51a58ead11e77889add8f390b75f94e217374ac9c9071363bcc4ad133bc95b1d6e56889a3c574ab89bbc5762644d5ac79c8a72560349b6735d89b1de6a12424689d5088d488919c9216584e9dccb31de6b9)
(k 7 10 0x1fa97c8485856b1e5e79a84909e632cf311e63ab42b65e79a35222449c8bf97bbc245962fc4b91ab9979e68b4ccd47994a3f6424344bc845597eef21a4bcbf9892b90a2d321332b18e44ca386ce4818a3c8c42cde1af3508b71f49d3f45fbbc40d7e8b0bf1b67a1deb732e5a7ea94979215b90379a352329))))
(br 92
(br 144
(k 7 12 0x1368d2f49d0ee13afb459de3ed0f5ea5c3ee523ee0a14e7dca5059c89945c4a50520a650a68d459052450f5ebee5eb72322448308ba451a97986979185e917174e48b9179a92f5ea45f64d61e0f65e91a61a5c8b9f63ed7a2b25853538a35160e28b106bd61a760acb0b1ac861af44dd4332d16b11555ea46462c4c34b4ab0a731cf248bee52fd)
(br 140
(k 6 13 0x9114d48adc14d4b93287a056a4e899234b148b2cfd216828fd588b179c3489a0a244fd58c0c3ed227e8b14bc58a0b331022ba8182ad5e6c7)
(k 7 11 0x7dc55051425a98e77c4c3eea2286728a8a8b2d6b2b2065e9151327d96b0320a58c345889d2d6a317658c34bc358c34bd393ca043eca781a2e63ac5fa831173be5a5e84c94f134148290331cbd89bed6e2f44f51a9787dcb5631744d96103a58fb97a04bd1f6b17ea4489a1a9193714b53c0c20626c75a829e1a63ad60af3)))
(br 88
(br 144
(k 7 10 0x4152926463831cdd0f45bec778915e98e1464baf4c78e87da5c7da460aad10a2148345917465050f248d170f5183ee3a8bcdc7dca522cb09930c8b0879cd32bd9b8cb2b5024142dd22fb948ef20d8f2f0aaa24aa9e519b28a720c4bab6b21474ec6728d57598b829c9922516ab14e4dc897db1e3a40c919e52d1f645cfb3be6f1d2467d90396a4652fd)
(br 140
(k 7 10 0x21a95a9de67eabc7e8cb958a714f0379ad429de64b596569fa25acb106ad3f62e912061e70d8a83991e9948847adccb14e798a723d97031322659679c356a4746594e29de703435fa8b12245cfb4545393541a455a20c8b29c44d374782ecdd4eb57991d13753bcdfac7)
(k 7 12 0x32c63bcc32d0343516638c779a142fd7a5b8fb6589197f0331de7150cb3cd023ccb732e06639232fc45996fb8aa446587d97e53adcf30ae1656e53b2e06096a6506cb0a7a39519bbce1a32c8a94e29e06f34092b3ed1320a86a264793753bcd8eb50fb47e064b4b58b8fb132b514b2d868539965f8a77dc0cef1f65ac5d2240cef31c1e5f6bd8e86591f5397f0310691a6e5fc35e6fd)))
(k 7 14 0xb72b4f312115a8197c5c5696e7989493af3539434e6270326e4194e274b520b391f6414a3ad90b475053dc971ee829de8683132619055acdd5a29c9d20a8ead56e09d2d50e834dc2056a2053a4e55e45a9de70d2169489cc4e0a2d45ace63a25f1722e7d96b1d22e7d96b05568107059b840d7626b5226175399ba9de6c7))))))
(br 126
(br 100
(br 119
(br 144
(k 7 11 0x5fcbc4497eb0c74a52c41dccb5b8775592f25f0916e5f8bf1d126b942829adc82c9449bed09398ab2fc8992f928671dd3b4bdf6b781a741438e8f677558cb21c4de5e658f67749aa4529725891b1ff6b4c856c148dcbc5496e13a7b3fd5b1d106b19985b1ac162b94294c919dc8324ccb8b8aaa7b3344e1297)
(k 7 11 0x25246d1f848f613b84ab4b5212a58ea5c8b953236a59491f45d298488b11ef78eaa4828931a52f8b89d27a52c87b0aa6528116a23d52126792948d916a9132b70858d88b2de06bf9491f44cbf08d9cd3a2fd4a23a7324d536184a4422e8f5592e2fc32e2f3d8485faa422d0a81a5e52b1))
(br 144
(br 125
(k 7 11 0x15e58a440be935b897a7497abe2f0314a2dd361dc4dd2f3badcbf07397a6d3a1129113a8315a2150344a4c2165e9b57af41dc9289b5cade5e197334752f173237b8931972305f112b94989365d4c97c0e2e136bd0be9322a42abc5793a52b2e6e8b25e47c94cbd0e25e9b20a15ecb8e9de6e24c8da5e9b11d49b2e2e2ac29abc45b2deea9)
(k 7 12 0x45c9c2a66eff0de9bc5c459233fc57c5d361fe771ff035f845c9c2c493d4d173726f233fc19516449224081bd72911228158c5d97190a91de1209b32d52a34cc99c0dfe0975ea8c1de4b038585ca4c172972be5e58a0c4a65e9b17a41a8c4d946cb8bc7c9b91f2bc5caa6bd8591b136a98e9530d62153665aa426d3a5caf44d99626cae52e1620c9b58a062f13))
(br 129
(k 7 13 0x498a89dccb4b82252e5795a8397894b2d4620d624957f1f1055c9022ad5b13040abcab8b96e2dd5a4152f3b8a3c145796f2f2c4bf94bec44d6e5f841c5d462fccb4b84e92ecb097939538bc4d022dca323a8bc4c22d4622d6ebf4884886b45b2c49d174888b4ba0d6319)
(br 94
(k 7 10 0x10526e8b922a30bf948a3a8a669289b20c48afe1224c4b9264dcbc4d883b0a8e2f1f09f95f25a9a2e0631bc6b45d229b5c8a325c545369184c4c27f054bd1d488a5a0a97a04a58b78297e20c7397a4652fb)
(br 139
(br 64
(k 7 9 0x49d4c34c148582ea0e5e12e94a0d631f162319061a52f49bec32d2e1a52615e574d82ba6d231319623e2649849bec4895e1949149c4c499362bca932b2ea604f9b8a893df64ba4c24d6a57a0e5e4b44d89125d071f106af15223c37a6c8348b2d6319)
(k 7 10 0x15541537a48a3aea44b11053dc57a8d221a4af588519ee910c22e49e2e522b165c643893b2bc9ca4c7bb2d224eccb58bec24ca38f9f647c49bed131131467bc66a61ef610ef198eb2d222ac14d1e4dc7d130cb47c6562a9))
(k 6 9 0xfb1f684c4c92a6e8989b2fc5fa267b28c8fa768f48c6485891c250b8f8ff48c92a77538cd842129b8f9098989b23e32b1))))))
(br 88
(br 140
(br 129
(k 6 10 0x13b53996ff45c2450263c14658a720e2e1972782ce43fd0629c53b1cb223ccb123a68992448f22cb6a7549431297d91f63d352b1d05bb2c91a9d6a11f2731c53502545fe8fa9d060d641a9d7ef3)
(br 99
(k 6 7 0x79a9c84a2e833ec41897899177dcb47d88b53833a5506af11d53853ab64623b59286ff0692ba5b4c95d45c3c8d30947c8d071f)
(k 7 11 0x2bc11f238f847946a79da444de3e4ed1f48cff53c744dd9608b93a6ecb829ff21032e6f590af55ca78f8c12d48b9b9ee832fde70d08b20c9ba8d4e26ca315713116fb24e206728325e5a23ca925c25e469b07911e754bb0c53a8c5a881489461352e838f8a91531d1f6898a39b94f39578751531d24456922790958e88f48ad44dc9eab8b9488b91228f4a93940a0d9717)))
(br 125
(br 148
(k 6 10 0xe69731c5392e639744b98f47294b70c64598e818977792c17b474b8a79e88731c4757a974490d25b172f5368312e5b92d2f491c7d3612ebd40d1f5f9213bc5b9971714e5bc0e7a91)
(k 7 12 0x294aaae50617a9731ca51965ed655a40d2d2365cd552213656cb4488c72aeb220d73558b8cb197392b45ca460a12f3350c968f791aac2655a50d12c709748cb7aa88b25cab20ec216e52b1d5a2f537378ec84aa952868ad63851d534bcb57a4f52d0cbaac860a09b45cdc9bbbc26e6ebd12e4dc8344b1e3b09))
(br 119
(k 6 11 0x2b4f2aaa07214a44752942517418909d41a4852991283242ad91aac113039187fcf51d84ad43fe42476120f2bd40e52bf0899093d948b50d2832fc8998853a6f29113315e84a53144a8c44a3d9705)
(br 134
(k 7 10 0x2be53393ca0cad25242442ca5e6bf2124f4bf0d24497ef394ad484853ae4ad1965ea673114328d4e79ca44d97e7981cd2ebd56c24f20d329424408d284bcd6b23159172ff2b6429c89b04dd662e7fa0c246975eab45fbce1245c4da7a5fd1c5fbce532d)
(k 7 11 0x8ba427921290d5430c63c264220ccb81884a528332e2f2d24248c812a62e29c83056c5d072d81891ab45690944a0d8eab07384929425522ca94bfe4248420cf348d4f2981afc23ca78490908344ca62e1125fca60610944a0d8eb50c7040a8ea72e60b032f66245c96b1c54e5a5f8b931e0abd84891a3a2e62f2d25aab17a55afe4313)))))
(br 96
(br 142
(br 84
(k 6 10 0x44c989124d83aa9ccb22f378c9bc45ca38f91989aac4663e494a781afc156498f73790a2e27721525ee0de9d1cc9353839a9c9b2ad8efb)
(k 7 10 0x7b87712657a6e6e29ce60752649f3745bec15628e6e65d76322424f7d894bec2bc933c865a3c9d3789d41c652b1720a2d4bf2541dd6a5fca63e898579565b92f25f1f3b97f297d90514e2764ebf20a47cff5f9dc5b929538ff1067d97f29a693a958cc0c264934bc955a853912ab2d62620657a540f2a755a9447913558932baab29d06998c84492b5d13629d074b2468f9cc485321ec834ac0df6c7))
(k 7 11 0x8323e778eeb53ec81afc40df647d035fc848b92f41c6440d7e7d8bf152fb848f38ca948b8fb818fb40e5e3ec8c84f7dc5c8fa325f91f51df70317eef4887b4bc32e068fa1ab50a781afde729119578fb0ad3db2e42425198b84265b130839ba5afb6385398f133ec2455a19727266f33dc66062423ee5284d1c84ab452e126928e94829e8e569ee430310656b2ddf05))
(br 92
(br 130
(k 7 9 0x1de6397b3114b21156579173bd6a44c7b4bd2e81097c65020bd97b1c8994f03988659031925efb90a0c40e3240c3b94ea914ec798bcc44cfb8187b2ddde15f2f2068f13685adc7d9de7b4084b96efb3bc770fb5ba6d7a91)
(k 7 12 0xfb16a25d869787d9e486ad672831de12b1f5aa3252d211372f7da44578a7638cb4dcc729d6af31de3ee420818b8ff45d2f6389722cc790a0c30c8b8ba463246448bec4e4f35aa5477a3e245f72194a644ba3231df640c46672810f7465474bc850679a9442d2f4844c9871f44d0622e9b4892125e5561661cc4849864ca2677a464625f29484949292ab2f4da45f6bd))
(br 132
(br 72
(k 7 11 0x8ebec65c5c47d7e2fcfb9485fc7c9b97f19196979eefb8e8bf4dc46e92fb44e0aa905b94afb2fe521eeb513b90852cdd497bbec96a6e46e92bf8e88ea5e3d8ff619dc23c92a2effa49a44b9523993a19ca31ecb77fa4e0aef129106ff96a264a4ff7789d15a5bbbe0a30c8dcbc9b8733cc7490a5ea592e16e773cca44e89bab4e7057d87fa534b51c4de3b4923a91cfc2473f92a92fb27f132528ebbd7ebd)
(k 7 12 0x909e72921a5f84de3b217da2c4a41cc9328d3b9b8ab3ecbfa4c7642ef2524651d30a62077559064bab49b839cddf71d90b1c226ad908ad3ce6247c4c52141c4e464bc92c8ca4c8448d5a275e7315f8474c756c85f6bd07b9f65fbbe3a246bf4a444d265e8ef65c166248d0517e7d9251d60aad20a32e6e4bc5e9961975339a4613b32b2d27377dc7642a9))
(br 144
(k 7 11 0x4a48ca947d99705246294bd5f9032be0b47046e5f597d8acc8cff5f849bec77a4a24df624d87594c60aad05ed557e7d8bf2963229cbf18649a06ef1862055a25cf73dbee0a9119622f37559035f87b28cc324ca3a92a1c0ccb828ab13253afe2650d3b14a2bca4aaa9d46d2f2f2929ca771719632e362f4cb4595e2f4af32d4a4eccb9184eb2d1b49cdc32e6e9d87330d2fa4bddf71d)
(k 6 10 0x41417e69b8ab494a0a5fbcd1d20a40d5a206c37980eaa732c9d8fc0c498ff3acfe3b310bf939fe578a323c8eb2c65abc65bde2e26c8f186a7252fb0774994e47ad482a5211f718eafe7e91)))))))
(br 119
(br 101
(k 7 10 0x1732115a5cc2449662495318484ad2e7b07349ab4498e68e881d854b424f6b790a74276428491d425231cd1e26f211219b9398bc2526a9056a0509b088ea128f58895a3c4ad1ea910997a3a971fe18c6995a7662b5)
(k 7 13 0xa91615a892a72a18487fa2e84a5c7da121ed0992a7642ad0a122e93908b12852f848bd42d1d2429ca127b2c52229a8ba4b311263985097a610fb031ce4b0924a099dbe926124a733b94249897bed2b0773d8e74381c853a123399dc45957032c28ea4d6ab7))
(br 125
(k 7 10 0x4853b0313790af42850e44c5e943374d89d46c90cdd26a9272274a126eaf24e422bc90a724863a938b92125e930f62429397a444849bc94f622c7b24e5e9d5e89cd1c545214253a2e490a752607790a129d45cbe06b7019642a54596a45c0f72f5bc0c8b8b0c747b9b893116651167b0e6bd97c853a22e9ba2c978909de6e2751b8ba4d52cb)
(br 137
(br 94
(k 6 8 0x1391394dadc102975493acb1465b843c6d525453b2508154837c953a2e6731709d9884ba0c4ea1d4228c4dadd2309)
(k 7 11 0x2449d2d42d49d6589cadc5a93aad16a4eb2d03170bf559254e85a92eab2755a0f65c90297658bf2e43d8be5fca56f0323a798a8cdd2745d1e2d5174255a2b44395a4ec94478879fc245191f175088bab55e2fcad819334244ad1f2709b4093a5450947c5c4a51b95a065aa2e84a5d96a9))
(br 140
(br 101
(k 7 10 0x15f1714a8b0589b51715012f3736a85170907ba4e1ee6e8b9090905f45c9e0622c54e42309dc818ba74588b125e58a062e25c9d81ad422d094b8b114258cac4e95b219b845a5c8f9389723c4ea2dee0ee9d23a349628f0c647a062ea9)
(k 7 11 0x45c549d126b50774e824d3a8b5195b2115a22ca12bc935b890a728b51849ade571727e18e564989321223b514253aa19288f2fc935192f091284b1ae8b54969b2b79843c948f24b2b142bf0c28b96a22e84a6d4226d5e424b549cdd5aa9097568b522caf27e9d5b84ea8c4b8834eab4489434eadd7f03))
(k 6 10 0x5e984af01ed6f030c2bda884dcc2bd848bd4ac3b8615ea572f12b939ee429d09ccc62e81ad426cad40ea22b662206424c52123e4e2748123e2e5444e89d144814d91f31484eea9)))))))))))
(br 100
(br 122
(br 99
(br 86
(br 125
(k 7 12 0x11709b40e3a8bb047bc541059fc95435a93b7e90510647c5d83191192332560943495518abe49288ac95f3090f78a93544c9fc660a2071f09b2dc9f1311350c55f222aa111325536c18ece44c51f4ad0651e86137670794dd2c4266a3049a9f2794dd1c82cfc2d632f7999334d48f84dbe68e9fce62711)
(br 90
(k 7 11 0x9f12e10140cd697206958f9ec4a87789888a029777aac3bd2a1a4a8cbcf9109544e27b4b87ba4e7b4bd130fd4665f1f1ee8985712d809518aa22454618c91e5f434fa0c799de42e868a81e64e9f0f98aa04408c28d418a5c9c11ce72f3dc8a9e64164e202a8bce17371e72b0f23e87943c7cf68f)
(br 132
(k 7 11 0x7bccc30bcc999253da2a7310599a6c4152f8b9e6831e60daf34793645d1123d2f12f4b8979851ef341cac2730b1072f8c830c164a44656ef13376888a0d6212e9b0d70315d30a2a3f438ce52e81a0e5f1f09ccdcc24e4f24cc30ce52e25d5647c4f9014b9f40c3595855156e5e79a848aa3d0713)
(br 118
(k 4 4 0x41423def1523e47936c1)
(k 7 10 0x16244e728523a3be1689b048292b44e2211f4fa0c39889c45068f07988a264660a9b608b144e2a611024bd13a88478fb2f809394044065a44d059c94d0a52d37083a8bf441c4d0530888a169526e95839a3e4f0544c97a267d20652c838989ca6c8f82985832520a9792f26c8f609fa8a84bc8f60a2a839582071960a2a2c5fa838f83e91e23e22fd08ca8506083a8985360c68347b062717)))))
(br 77
(br 96
(k 7 11 0x7da168bd2c88a168b9177689305d39adcfa4251142c88c5d7a22e9352cbc8ba3a809da4b51d529254ac9bc5c5464afb5ec148f85b94b254ce162de2e07b99a3f1145c52c75f6951f63e8bd11d279f6722724e512bd3091d23b1123a47666475f7394050b13)
(k 7 10 0x41448c4c7691a424f12eae445d3344d0a4a897a26851f6958e93342448bed7b11092a1273859f6127370e7052562e0fa8b9f6910fb9c91796a144884ba043092e7d0fa915e8911851b0989adc8fa168b8af294404f192a1247e2eb922e8faf65e10230a344b8f2a5202852127daf626fd))
(br 80
(br 96
(k 7 13 0x831de8b0ea20c8b2ecb412f3be571147e728c83ee27392563e49f89c4445c669a42489c5e5a6d113449258089bd754a4ac7420e5e22e161f6f744c958e92f05da691d9cc4df27d24e8f93949e2649c30a7d0649d373ed16bd)
(k 7 10 0x235068508344cba4a91abb0bb36822cfb9c9b43ee731d42c4425aef157134891342a2e26e7bce4a1a06899ef157d92b0fa256935e8daef3ec24c6b4681f67293368935ec4e12b72228590a2162626f0b44e5a22cf94bc929172b1f3138a88ccbcb10bd9ccdc9b85ece4bb9fc4e12f3))
(br 92
(br 126
(k 6 10 0x10a6b0d6b597c7c20c469aca4c4d6a9705ea4c46a0cb1106b58f897a0c8f8984ed3547c5df69f0933588b77845d092d45a9de5e938f89f0a68b7d9433cca1975132869b9f6f71f645ac51ea5)
(k 7 11 0x42974ed1e28d0ba46a94214a627c939ed6a2bc47a9489a7c27df607b5ad0e5e7bd74da47cef3ed7b110bd235264b4951f68d58adc22a849645a8b1849ae561632722b2f2133722a234b184cad1e244af0d2245f23e51ab513746c2626f3))
(k 6 10 0xf12ad17110f192adc222859cc839290b45962c1017c7781c7496a070b273135b982069b288358d34bd226a196e47c7622b5)))))
(br 119
(br 90
(br 101
(k 7 9 0xf1081a04f14a9031cd32b71373990245d115c9e29322e45d11a2a1245cfd4091942501127115c8819fb1d08b97c450978a5c24e7bc063a8491d49d2312f2b828a19232725e8e92758c8d2b8887ba2420e66b122284cf62e8f)
(br 86
(k 6 7 0x9c89330a04478e650c8f55b0424d7224d2b47841687571132563e4f55c443991f4989f5589320c41d5ca28f749cad1f01)
(br 92
(k 6 8 0x2bb192032d06b2ba8f206324653d8bbf422e5e7ba9a2ae7a27c4f9271f12e4f9adfa3dd4d13e5265efd0c64989f91a5e95cf51f11)
(k 7 11 0x932ecce9f916f10f755ca6ab10b9890b78878c960213f8fa86f188a644dce642d05445e2c109322c8ba466b7890348d1350c4065a591167d55adc828911ce163c4c144c39c2eca42c48c14c109185cc460a16f19e845cc51930562534a6a9765071a6ac4a5a72116398e68a4ac7178cf6222148b2ec7327a8e99431837c2ce647c85d0d07571114750a5d9164bcae028f))))
(br 96
(br 85
(k 6 9 0x10949436a8444d32848416af2d4f62e9b0594c9364b54247a948b8bb899627b9111ef0b08b1fe4b235f9f48297e4dca3c4d1f84839d5e2ead)
(br 120
(k 6 9 0x12545c952f6469b0b7919358b93d4aac44a89b2557a9f0bb5ea4a9688fa5697c4488a6692c8cbc963174d893c457ea5)
(k 7 12 0xa1116a511748c9e26aa49f27d2f4c242a6c45d234d93f3f516b71170fab74d93e1174dab448cfa4cade6e73084a1485a126b217310e67d4d8297093ea6d624f839a7c8ba3e3ea6d5a8113e4a885284955b8898f999a4622221557a6c5c8ca235d4a9f5620c242a6c919538b90648d174dc86cb1114a9cd4a1843ca6c3d9cd5a8f)))
(br 72
(br 126
(k 6 10 0x11344458884a23131272f13642ac5731f1625e8a52c596253235f9234245e9294f51b175c9ac4a46b2c4f78b8ab26641ac6122a6a4c5d0952a3c2269b5b87922691afd564d511464f14a5627d)
(k 7 12 0xbd0bd4cae44c9167baac42c55c1423e7f1392adc42ea6b088bc151355855afc8cac294ae53222eb96588283ea6ca123c9585c94829ee8992b175bcb42fcb7162cb8e8ab22eb7828bd22eb78583e8da2532f5ea643ea2c2f6971788bc423d722fc8f9285ca146d11744d567d1e25caf6220e69b23c2ac93369295ea842269b31926399f56e444528fa5ecbc5b9725e88358c5d9709))
(br 93
(k 7 12 0x85a0b31226829eea14446584e4f955a8485a0b0192cb4588bf2c4f7948f7889112528cac62efd0898b99ea14264a13d91e7d88888c7c2357247963177e8852856e4ac54d4a58c5d962dc95a2ecb2857b0912d65a12426220bf4c96e4cd971d818fd0fa19e97118f9092de16163113f44aade2ef1)
(br 132
(k 7 13 0xf1284ab0fa26d1a50adc10a838889b20c8f7eac436a227e92f4ad961971747d1118c97a4c8fc0c7ea5e958f7134284994b89adc8bbf51ab90a2c44ea444c208b454d56280ab4285022dc5ba86524f4889ac3f52f444f71f0f6a15c85fa64b732de2bd)
(k 7 9 0xab09988ae46595a16e4cc0456ccc4a56e65c5d0b2d1628092388891c0422cf75cc45324a494ac6662b48113e2e65e4bd7b11252b18bbf47e8a52c4bd888445732f2162871d81afd323f6661625ec444b57258bf42c68a96ade2ef1))))))
(br 94
(br 120
(br 101
(k 6 10 0x12343c888b781a1e990592227d4fccc4696e7e84bc76061053ea5c88a543888e304b2a3938970bb1352e9528e1eb50a30fab3a6cb797a6f09040e528b5b84f66b474bd3efb)
(br 95
(k 5 7 0x10325c50d33111034c86b47c81bed22fd2dc8f8f24592f47e12a3)
(k 7 13 0x1f6af08fa7c418d69710b35abe5e990972be3e2bdf6fd2dc9f93f22e4610e3ba661e20287b06562028a9fb2316e51c2c8aa1e4be16994cc28e46858af2dc29646c12a645acea397c266e12efd15e9909957b04a38f9113f48e89597a6ec12462448b97addf615f2f11f3ecbafd12ac107348e6eb721260835abd09979fa11c978fa8e2e9b)))
(br 92
(br 72
(k 7 11 0x5448997e7dadccb09b2fc7bbed6e26d972906b4592f4c8957dc441138fabc9291676a6de63dc4fe271f2266b4c8a15b87691c6b65ce4858974d8fe44c4bd371f3ed3225f67133371365fa85e66592940d2f1133b8774da856f091ee5f92312f89c249bc9465c5cd61ec544d72f27c5fa5e9b8f8672dcf715d1367388cbdf6fd)
(k 7 11 0x204a176a2f514043cc4450e5280a225463e07989a3f118bbf48089b409132232b4dc4d602444f244d1a44d3367358993cc89add4212f4191a9911a3cab44d89798506fd8fc244c85b91356d44c22b5113c89ac4c9b09b569325b9ac25e9b569331f12f4d96efb8493722e4cc7c81a22fb126f711f1ae72808449329788c4dfaaf))
(br 148
(br 101
(k 7 10 0x1fa1f6129721225f09213174da443c8e284838c55094886b3edfaa522a928938a8c0e5f157692f848a8923552a284cc62ea324e445155456e7e8973de560d67bbf4710f74256e9907193a8ea651c9725eb749e0628caaa63273f43dd094cade2eb5)
(k 7 11 0x1465bc245191345d6e22c519133ed6f530af4c88b2bd6f2b16e51c5e2a0af97a64155159b9374462ea31f651d17898614544c91328cae559bade122474322f1f25efb7ea6c20c6b25dfa425030e6915b89b8f74bddb150489ae4afd14b9f846d5cb781c2546bf))
(br 155
(br 57
(k 6 9 0x3f50922e84a8c51b042d61e544c13f62e545318a8fd2dd1516f1784b2c1daad28e2a0d645662a384afc1ad017e8fd22d22205014c4136629109198a8e124743b9254256f2345d829b)
(k 7 12 0x3097e65892a266150a8c0c35151892a12bf2be02fd2d451996212426ba4f0a528612614db0445d6a1e62a1264d9470f4144dc2d8208b4dbf60244c26ddb150a365937051422bcc122d370b9c811d26af106a310b2633551afc4b9514c546cb1224592e1827e96f132272f579152468ba168acc51f13d1349e30a2a6b51a6c2029ca2a5551a861281))
(br 64
(k 7 12 0xf685c144ad1382a16c113650c548f9f6fd0bf32d4643c3cc5d6a21e7dc5c4dc2d833113628ca112e609469b2fd060932355e51ab4608a5c5ec25192e9b11751a86262570f45c5b9134dcbd9709049abca3286262b5f62265b96745d4709146455095ba4450e467dbf44c47dc264685814725a1ce61e52c59e1339899318bb05365f89b28c416731345c44d365b9ee2629b8bc259753)
(k 6 10 0x13113345dfa8496b1122285a2ec12121fb2542546bf0e2608f92ceaa8b5a1cbe221e42dd27208e2b522ec198b2c2b488a468ba6d82fb))))))
(br 124
(br 92
(br 90
(k 6 9 0x29b110546334d4bbcc102474bb2c4a8954b55180844cc75140ab445489bcccba88cb4892508f32e5a8a8358ba8fa8cbc8ac4e028d)
(k 7 11 0x8bac42be4b010a13cccb444ad3689511ab112f444cb8ba5c65abc4d9f6479968b42c54444da1966f3ec65a2d1a12ab732dda13e5d1434d97e50d1eb721e1ac8f8bb2e5a9114225e95a4a25e92a4626b72562449789bcd1a4b48d175051374be2a4569b13089adccbb086b16f1388cf442de6658cb1ac319168f5bac50a2228522258a5d5b09))
(br 85
(k 7 10 0x4aa4489c44848851b62e76a8c4ddf64e50989adc3ee0a27d3989b0445e2222e4262685122955b8b123e4144f9b8ed0b727cf62e8560a6c4441ccfab748893a06399f582bf25a3b62a44e1245c8abb48f9399bc25462731f1358fd5c4784f2384f1ccef370fa2fd1376c9cabc5d8224e47cdc17c554a88f24e5f51c7c2dd514abec9c8979b89c97c8f93c4d6aad)
(br 71
(br 90
(k 6 10 0x8142c80a3418e9627c63a1a561ed1589c9ca1a26b7095c9e03530b728902575152d32d15d454da39d44798092760cdc25d1a5b91323489c666e4cc399235105f1f6a28d2de2ecb)
(k 7 11 0x91929da0c28acde12a3093bb52a32e2e45c614f93f24a8bcb50950aec12e8d848a142913212f32265f9135092b5348adc197332142a691215971796865c5cfb22e2a28cf320c3e90b1308b979e73732e12b125a3b62a1e73744e1226e8ac5ced1159bc2546ad10a2553e1f6950734d917659f56222e955183d06b8ea143aa026d3b5424fd1f55c95c5c1fe72428e73717e8b8bf3e93776c9d5ac1))
(br 155
(br 86
(k 6 11 0x8bcb47dc5458c242c51584a8cb50fb4987b4db044562e2c551456122a276c247dc555e1512be329396e9301acc64693ea280a2aa35a8768fe9324a84a2ea30fb3b49e95a6d8281)
(k 7 13 0x212f304746abc236122032d45509429174249522e84a34ed3ec849f522b70735b84f1cd624e48b946734a92f1173990f45d2532add0ac108b28d82214af1173ed0a84add02a112207d39a456e0e68ac254628c92a8582bf11744d09488c15183990945cfa9b10945d3645d154256e9108aa362ea358876c4c899f4fb5789706340923311028d15e4badd6acb))
(br 64
(k 7 11 0x51885424b55b983133ec5195e11346c241f684c4d1a855b844d17589f5829b16e13184a34a151982bf09707d4b96f5f3ec24c975ad1e263ec2556e468fab5878af0fab10fb8cad481a26b78bb2c1f6855b82d4c1499471315efb5688a91542ab444d0e43c57c4e8e1f429bee2ec10c1214af8b8af30491216267dadd3616256946c15f8b7464a28b784a722d4c1122afa3c4c0fac12bd365bc5d9753)
(k 5 8 0xb72c4c12d4fb117469825b9170fa975a92f0fb0f11a3ec5d62cb11524b094692abf))))))
(br 129
(br 101
(br 120
(k 6 9 0x5ba8e93c8c988fa1f60b0f15e58a662c5f62bca32c51a09797abcb13e845912b716e6d5a8b52c42d4fba3aec7dadd2b1d)
(br 92
(k 6 10 0x4692f36a5c2451746a7c5442d65f01aa96412f13979193f62e6b12f4b93e27e4a4552d4c896cbd054588288b94a5d6a2a31576d0c22e5e4a68e4a62efb)
(k 7 10 0x2dc98a0284946ad1153b66280ad4b115a588ed45cad2128bac5460f22de132f51c7dc5d5e51d1724e8ba8c89a5c80add6a21289cbc5a8bf1da4751c9c3049198c5ea68116a2ec975281ad231751d5e22e97abc828fb97ad451afc5197eb14588d2dc97897a44fa45d1aaf146b10b74c8475187d4bad5022ecb712d48ac48b8479392d22d2e4b48b5bad52b29)))
(br 95
(br 91
(k 6 10 0x9713225522ab226a194242484a3502264ed4aa8c4fd2f2cae63b5150fb25254b922b292528ebc6864bdf68b)
(k 7 11 0x47d4360aac609fa1fb29a18fd3065e4a5e6872861e294bf451a525cbce3e227091cd292122b6a2b913244e129197a5caa87d3b4ad98860bc63e45420e6292a3f09468c18c88ea53153c43c63a23aab8cb06862448b4bc4a5e25c9293c5061dd571f7ed5c518994892524aa37891f13259252789f42c8fa8b7e88b28ca188b2443acc5013b4ceab11d9991d92bc58327))
(br 92
(k 7 11 0xed7995a9720aa3a1e3b509979dc49976558ad3c8f34a879a54b116a45d5e15a712a2fd4bcbd0612f5aa7c7e9e6bb0ad1325abf65eaf0e246943202a8cbd5a2d4ed798992d5fa9735c7c08346cbe5a15e4bcbdda286770eeaf06b97a8697569092456e7ec4c7e83392997bf62e24caf22d6efb)
(k 7 11 0x226a30bb2bdf6b73041e70921247cfb44e7285578fb5ba0451982214911da8ba8c368eec11da28ec12529ca14eeb789882b044e6264aaddf6ab0b14f92e51877041cbd5e2968351c7c4996e608b71ac7b20d5e51c4c5b98224c8357bed0211751a0c45cc133876b04b52f8b50ed3394727b04ef1316e2266760bed56ad))))
(br 139
(br 101
(br 64
(k 7 11 0x4c4851725b962911f625258aa2b749e6218d291628f28afb8cad44da4e1f647ad4b12b632c10a32347dac652fd09b2b4af1825a95aa3a98a315a47c64579722bca356a6ca9a26b79786090a51ab53e24456cc424430abd364f9f442a3d6309)
(br 74
(k 6 10 0xb10569e62254c4dab4b12de631512923d625b84fa3cfb5ca441ce6211a58cc51e5b855ce647cc4b125a918c839cc4fb11a244469cd628fa8ad44c4fb399274651ec1)
(k 7 11 0x9495d4151ea512f848a523652af0f74891ab726e2a66b1f6f74bca394899294632a6fd2dd1eb5091a986d1f7534ce5e2451ab907d52936165460fa9b399722329a9362673d4dd537ea948a96a42a8d1eb12128a83ec9c8513131d4d221fa84c8cfb5d841c9c85608b12447ec441069756c25729f)))
(br 74
(k 7 12 0x85a631554455946912322171598873226498e68f2268fa8ea2b511e51bc423d6a2d428c935ad455b2f12b9892b3ee2a102935a83ea6c31bec23e5b134892523c97bede2b70a8c7c5bbee2a09f2c6a2544b1aec64b75a8fb1f5e31101f4fba2a6d0226c4c4e6a30654dade6e4c44994639ab51e2ae95cb495c75e2c1)
(br 64
(br 86
(k 6 11 0x41c2413f2f4191f28a98aa2fb2a31349ad45a89b44e122a31f7ea8c3ed0644c3fcbd26518612c484bb5514db045456a25e9325eaea6d832b2625794715)
(k 7 11 0x8f48bf4a325e55c789f72f7e846d9d1f51abc8f88f1f5fab1216134899765e3edfa58889962913e8a31f6af1f6f146adc2e95e1756e519621e2af09f131faa694b5bcf11ce6ab13eb044bd5e44c57c242366f155189491384a156ea116a8ca1211eb5928b142448a128d5b82c5225855189a3c4b9234250a20c9322a8f5ac7c3dcb14292f25f295abedfab9))
(br 79
(k 7 10 0x3045d91360a3c5592f4c8f17e87e90544e4abb478f123c82a27351e2a560a6c48c8344c4be2a8887d1cea2b52ae95b051e28cfb44d56ad08d5a8849e32f4c8b58892309335a5c4ba0c979323391f132769a85ad465efb7e8544b184a231f041cbea245622af12f44ea20f35188ad55ab9)
(k 7 9 0xa33f4c12dc5a9625ba3c4796f2b1827e96efb0979b452bf51e2648f2de56234b7252a8a2a7b962fd7dae48892f7e91125efd5c847bf5621e2a51373992b788f152ac58216353163235b95d2145bc5446bc5469b)))))
(br 79
(br 154
(br 120
(k 6 10 0x92a132f2e493a3c5c8af3e84bd372320ca34cc7c1f61e4cc7e8fb25939250973ecce3ebf20a849119388d11b310b1919f61ecb065d9d2f0bb65d1e22fb)
(br 92
(k 5 8 0xed065bb465a268d9ca229108f468fb44c95a269756c2488a1649c51e1297898998f9f6fd)
(k 7 10 0xfb26676a127dafc5798222687abc3eac5960c176a12a35f86121476a8c1861243d1376b055a811093b55a3b5095f8fd2fd22494a2c7c8fd5c89a0a3f57f271faf75d90925492a1245a94ed1068995749e4a1ef2b1ef13849054251376ab5828f18211384c4422e22808fafd212155dac15f876a8c49ca1c3d1f24f1376b055aab)))
(k 7 14 0x444c110a848fb07f3b9ee93bb58250d1949d6a4bab484a26cb11509397c24b51ee93b055a65d4c4384268b2320eae4445d88b3b5825ac164e2b5ee8f08aa132f4c8f7414768a8cbe12972a24bc4bd0e02b55690512eed4259615b0912e93ad622b924e415114bc889322650960d5d3643c58c9d96f1))
(k 7 13 0xb14d96e5db045b95a1f6b74887da6cb11f6b7608b725d6a811622dd22515764448b14a5b95b250369171982a233316e7bbed8249c8cbdcad28a975aa3c1f63eced8aa456e1f6768ed7bc5576116a8a5c3b62af75aca4405114286595a949e688c5488ccced4b92511e5ba2cfb1965bbb5222ec8f0cb3cc8f8c8c646a5d6ab911d609115c8c1116cb5888889787b2d6af1))))))))
(br 119
(br 126
(br 86
(br 125
(br 136
(k 7 11 0xce7b90e3ba4c8f27a1e4f746e6a9f11b9e89f0e68f26e8ac112650d3d514e63dcb747aa45493f908a9a283d9cca99e827cca3da14b08f67340e6a9d16d1ee7251d1f11b4d91f5523a5891f439a841ac676c7)
(k 7 10 0xc73dc8b8f6810f6b10cb928b18ec246395213c6393b054089d5890545d2f4ed83190ca3991d8d89ea769f26d824bd050b94fcd45cd94aac745563a7b4e93b63c849a93d48535328874d57a1eea926ea1b1e3b01))
(br 62
(k 7 11 0x2753d44c425524ec1428a9e89f9aa16128c98eb10b62ac9b3b935848691564d8e67713d4db2df2c113a5491b2ab1f1474e6ab138488292e932e6b1a0d2311e5c85893e9d304a9a2c4e2e24c47527a4a7b6f1269e93e54c6caaa7aff5ac445489f5a96212737525ee0c64f952b588892d7535135928f7ae9964701)
(br 71
(k 7 10 0x54c947bc5c16c825cad4b08a99ec24208d21cd6a8b85aa1e321cd3b11789c7e12c10899ef1d5a92f1824ec4c41bdc39906798b841cf456eaa57e7b1384c442b2b5919093c88ead5097bc0418c4ba0e2e4449c94b1f21612b1)
(br 143
(k 6 9 0x2744ccb691b2c49d3a830832b8836384c93ceeab0854e92354892c4d2363a6c438874e91121d6a9311958a4214d2d1629d8b932444875a8889633932c80ad61297)
(k 7 12 0x1829f20288a5c8e91a19442aac8ea22834f92eb5092a756e0ed134f9130ec5e94d2e2642e66684a5cf64848496b612668bd25256584b89739c5c9b92f3307ba592f1323288c8d361323dadc24a99a759621cbf39a7c20721444e6232186433365a5c8d8738b83dd2c9789885242a922e43b0465a5e6619721446469b13d2745ca36978889ba749790a4eaa1325aa7c445325aa5e8659)))))
(br 92
(br 90
(k 7 11 0x89cd4849139c84ec5e92247057892f44c97d2622809dc8b943406468fa264d4ca2470544ca7610f944c97c066a0ab91c15139c935226f90f18bc144e4d27c89724e5f11a4a2425f5d12f82d2444d1e65be522292910fa9d292898885d23c6b1f2f72250280c6432c674991f55827a92175027d1e259222789226b4b85f1e2771ac8f8d6714f8811569140449cbc48d11298c6571fe8d13b3ba7d1f3d)
(br 82
(k 7 11 0x47c994249ba5297bec909174251114365c86c28c888c5c24d2f099e9249391e398731fd3627c8b9fd7623c7da469b6392344429c5c5f93648ca68522280b2c4daf52f670f74988ca7a7324c4665e4267a5894d2e2128f24d8e45d1f50d773b1437b91997a7a3de02293057893d1ac32d0c32ccafb90891c449ea150310a81b2d628b)
(br 66
(br 77
(k 6 11 0xbc935a4a7b1727b2344c849e28089196e4244c89cbd2388d5491a1225d238b9ac99a12244f18ba3c2352f3e62e25f33849331f0ae44488a53495b90544d8efb)
(k 7 12 0x47e2e7dd8445cf4c6892aa11f333eec222d099e94c35afc3597e2feaa9917e3b8bf2ca3e14c892fdf6525092645fbee2227a2468bafa6653116bf588b10be298ef211498bc143e4a682cf47dafde29d23e0f19ea5cbf1e2773e9230a7174251e2fdf6ab))
(br 78
(k 7 11 0xfa2f5f7110fa849f63c481a468bc848487348e2e1372f7dc46aa6509b23c973d89b32c7b0849f7111f6f14f994f24f49b136cb589093ec88aec88a068b10345a648d9f684b2d7f351498b93d999263f8cb1a53d24e81867789951626a4469278c5c5894948de333479353e489a2f49196b12931122ef13e8cb24c48d17888cb909cc49aec6387b5bc0df705)
(k 6 9 0x1012c48199622448cf440d22bf4f88fa26c7196970998fa4537351172453e24536651361433ee0a9f22682a6d221373510244c152ebd)))))
(br 128
(k 7 12 0x1eebd2c43de3a0b78da127ba1652194fb49646a90fb398f72c51e12347b04bb32a948d8a525e463c51b3de3ab50852c63a88a5e5e8c725c1532f63a4e3e11d9ba3e88a5e6525ebd7d8c126e63aa421c6b9292f7daf6469b12340d3284897c0c328bd4c84de3aa992c8cd64bc22e5f0310a27ea93293f5ec8df6bf)
(br 140
(br 101
(k 7 9 0xb70d65f9eea92c482a4a8f9452ddf623c9b133479f6b7121999277baecca9d09d5d949485221631f13360a3cfb22e84839a45f73d3887bbec48d33479f6c132a943dc874e8914b96215258a3c973891148c8726e99bdccab5)
(k 7 13 0x12e608899f4751950548adc4bac444d335b91f8491f60aeca924a8296e5d88712388c14b13e847d2c7311720a90ccce6b71824cd2f90aec8fa2249aa4ca9d1238b98e2ec47aa49731cd24847123c45ca9cbd2392916c13b8c749a945289d2cea52c91116f037d852b04b89832d09d99a7e5892960c0c295324bd237dc44fabf))
(br 146
(k 7 11 0x9d16e9116f2113a4295624c359f6855bbc44e90544d7ac1048a3a84aa50a252a9152f13054a46c94b057a711522acb748882aec8faa5e248c8fa468744d827d0b5829221054ead5e221d822d443a442756e5abc41f69d5dc844d93ec144b2c908a5358c1484f17d8849e23ee92852530313e54af4e224681ca48da26f92521cccb7cb048189f196a98dbc4fabf)
(k 6 9 0xb12ac5589722d62852224460a2228520a42adc9aa0abb8b8484f142adc90a2248aedf69d07daec7d91691888fb11622cbb7db2e42a522e788a523e692c622b5))))))
(br 130
(br 86
(br 90
(k 6 10 0x80a22972867da7c7f891cb60288a3ca1885478aba3d3e83101444fa7d92727cb723a444e67725a97a18854451eab07d2e4734bb2c84893a3cfbb092f27c97a56fb2568f8892b2a63ec9e0293)
(br 132
(br 78
(k 6 9 0x4b48cc0c4658357161466ae81cbc8ea564ceaa4bd374d5338c87db067acb12d4be261532f9e8a3d5454cf657112062a5032e94755d3e2ab336590b24240d5760ccce725)
(k 7 11 0x8f28511222750b24795590a225098447ac411f2f4ae233d24258a2223c88962973689b2662865e9723cc2c70f64cd362dd253987323d2619639a5c99a6c4095539a4cea9eaa426695a5efb4f93d25e63bed362148720d4244c96ccc831cd1ec1))
(br 125
(k 6 9 0x4948189b42c84445013c9eea919648d2f8886320ca2a4c958b9aaa4b11093348935c8e6cb2670390a7490ab24468a0da41aac9c87320e8a9f23cd223c39a0d4a484b2ce4bd18ea2c4536c1)
(k 7 10 0xb128489b0460c6410ac725e9daa84bae686274c750c842a6727d07d9687d54895a4f214e83e666590732165a8f26623d066160c941f4f22e5ee27b119685098450bfe4226c733dd52142cb4b425f1348e8b11196498cb24cb224d42495ff214e8831cc275429b2ac18c7320eae4e65a27b4588a3d8317))))
(br 101
(br 90
(br 75
(k 6 10 0x111a492748ec24454395ae4276c22f5121d47891e890d29d95cc484841c5d23476621732f8890948d2778cf44791d2129d98c64476562335393a4701)
(k 7 12 0x25492a324acbd98a741f4b14eadc1cc409f552254589f53a8b22e91917c19122763249c2a67318c839ec5c1bc9398ea612e6719ab81bd524054a4ac7446506b17f82c54a49cf14e98c1626321d3a52a0e568f088bde5e495199984ecc62e2f64e0bb3c53b310f721a3e5693))
(br 78
(br 146
(k 6 8 0x4449390646666c10bb98cb44748397a6e2627d17ea199c2497a6e50c5da0e8e0d2651ec3dcde672109f3e9764756ef1)
(br 125
(k 6 10 0x8c93398b042f51798898aaab0a7b2f889234ce3345032c665e9bc24499fe464a1224b93d9375544388b24c9f5cd2499c64cb21)
(k 7 11 0x2548922278ae45549092b88d25728c9644f6227d03da5721446aa2232b40d23a49234bd378ca849ea621e3318e8651ed2b256a10b250d2417495966aab5cc6421425d25ec18cccc166925094911e514fb3d888a2c44c12222c4a560a3c919374990699a863225ca291d96d4c5152758aa7230c1abcce631712f4ae2226658a3e3225e95d7cf110aa6ccd72157aacac4cd7e95cc495a6e978c199c654309)))
(k 7 11 0x78adc2632d4866678ae48ea4227b174965a495e2bb0589f4949631d1339ebc51624688cf48e9e325b188f4a4737baa41b437cf5524f845a2e7d9b562c121244497c849ec25722663ddf692c8450973095d9212c5015490108f8ca026d12a80cb422e5e0fbaea0c8b109439166d3283990a4d232809b51f3d60a941335ccb62e2e5e22562167ab984850c24f15d90927c9b49494a85015482862e9b27d82bd)))
(br 96
(br 80
(k 7 12 0xfb22c405f6459b48b9172d2024065a4852925f19404daa511626cab1ee26214426aa92984bb3183baac7b22e060695fa2cbb262978348de3d8c765929254c43dc66ae9b9984592555cdf0b3e45d9ed069d16e1fd760f66387b94a731348c2a46192ccd360debb31d06bd)
(k 7 12 0x2034d4f52d13349481bed129d13d88a5a48c834cc4396e894e84cd6f312669c81ce66b744c94419f7015ea6c929318b9172d5254049116e5acc42951e2d4a5a189f989de5a14a58c8c419e3250da78907171624fad4318e618c27e4673af8b11eca2a7cda5149d31d06fb88892adc5b93a8b2d4465314ebee06294b713392837cc62e44441a672f7da6c4c498bed3a78a7d7a95))
(br 91
(br 94
(k 7 11 0x7b2741098890a7dcbd263dae435888a4a7da4c7b4ea5437902318a91730924a9d3d84be234522e92cb463ce425cd63bc2526a125a1424ce632d48917788488e73112242ae448a861245d093ed1126284c953a9b)
(br 78
(br 80
(k 6 9 0x18c4fe2642e060c6bb16ceeab22e92a5a8489298e6691a6c81913485254666640df67b0f65865e1f72f88854d964a93)
(k 7 11 0x1272126288a24a693192897a4749889f44cd2510a81bed1253498a1498c9422d63113eafc4a521045d0e5b312628ba4af1428a2a5b3124a7dc84f1498a6bed19159909e32581829a2c930c6b124a485037d9ee229507b81890a2c7b428789dc22ef139a143d87745c0c908f142a4e5e1263dc844be2e91bc4b1a68849f693091a2cc6b10a2a42aea93037d9ee22b9))
(k 7 12 0x13d3ea661f4da284b18e933444a10fa7d9170348ce440e3a3fcab36c842673f10d421f66d888ab1ec474ee8b818494fb80c7526a92224992581bc478a022628510b4d99890a628ea146d244f18b891122f192cb445826cc501968b1888ab22e061e2f920278c7526b5)))
(br 136
(br 61
(k 6 10 0x1574340d1312d1527d78c944887b9b552fb1030774bd0d724ad421e241942bb2261e29593aae4a2e4a1848a9206b111663ae5f69d13a2e44ea86122e4c718ea917250a75f6bd)
(br 71
(k 7 10 0x7d49a74a90734e89d49ae4a5126b50915593d5492d3c5092a54a24c4ad26bb1e2b94e9a45d95206395ae53a46489a473d24f2b5aa7c5a8a92d4fa44c8313645c8c2bb2324717a2a1227b237898d3ab1)
(k 7 12 0x274a92acb516a25d569515624b493c53abf13a2769245de2b916a5e895a263ee86494fb91afd3a24f435584f4fb2578a7c1fc6781a46318a62fca194d5648c509721453ea74f15fd0d160f7348ce9541ac426c54afce624692afc066fb14a4fc957e891069506641a853a2545fc95e225c8b2469b09d7d92e25de2935c85494244d234dc945cad58f2f)))
(k 6 9 0x12a85274969e284896cc484a848bbc53abb1265091d1424fe035d3c52a12684a84f14eaa40394063a84d5d0a10995d5d26217314065ab5))))))
(br 120
(br 94
(k 7 10 0x46cc1103426564da7acb152bf212968978d9356087dcbd6e1099e9ac87659092a57f0110b16f179691b32c244854d80ddf6854eade3a21647622b509d27cb788bee7a27f1d4b48eadc5aa5ac116b1b80a540a64dc2e664461225c9325e4ca6c25536b78b90117e84c6c7d9323d89d4fc441f69d88b2e6ab9)
(br 90
(k 7 10 0x274889533d222276132f2023fd034051a3fd030b732d2234c453a06932e36ff28b119ea54448970ca95aa6024d49d10935aa67a40562206b732d2b23624d035b8bb65a249f8675d8932dccb4ec9493a7e24c95a3e4a24c45c0d6e256938dc0424d57808aba14938d87724d6e25c9f9dc93126b78891b1674796eff65cf52b1d)
(k 5 8 0x50e06bf1365fc6d1115208333aec8f4a9110cf0307da253a14c9b1ac7354a157f25)))
(br 124
(br 94
(k 7 11 0xaac5c27b11a2bed0916e25596b50ad8584296e65cc612254b91725092ab712a50b2cad039cf52ac18b84ea02955acb42129b12d4db1d0a254969f4fb27c4bd8ea14896a2b43da6c39afc6597e568c750c248997f1b54843906a1176952369f04266685438514ae851cd2a89a6d820b7438a5adcc189a84246225b89b1cc41aed82952fd3b25)
(br 90
(br 150
(k 7 11 0x7fa37311fe8dc048c91b9883bd0c9388849c6492cae028f1222147724e628888580adc8ca02c1126202f7428ab24c559268f88ae445d1998a224ad1f46e02cb119041d2dff55173438889f2ad8224c479723ea1447863a1a5c7f9ce02ad)
(k 7 10 0x2028f222b73040e67760a7423cfa4ab2c84909888851cc39a7cab6094b0e75980ab4889112228dc052627e1f711a28935a63701428b140431a271117751e2280a4d6e226ab2267ba4c4a9ef0156889237011129511ef710647ac5971d))
(k 7 10 0x1524e94258854d56431709ea02859089b24c734e9390e649c8552fb0b14467a32d119a8216233d12eb1aac244e5214250a44439873409430910a39c853a2745f9561a47d41c9c14c7d4193c32d133e89b09b32e668784a1423d0e3ed2a1f4fb5f9cd820a73311e638a14ec4c8f8a152c4cca6fb89a6ccb0bf3e8cb50d337d9014451e7311f23ca6849214266e4fc2790f097da4d5325)))
(br 90
(br 142
(k 7 12 0xc713f1dc9347c946394355850d0649b1cab4c8a2a5b4348c772569347c4425ce65e873264638ce19ce6043aebdcbe8549c6c55cc62a4bb3b97a8192b40d1b49adc2a47da7cf24a89f4187fa54f75587311ef749ab446d2e212970e6a94791b2ae8f236972128dcf4d624e54a3d624ad3b5155308f49c6deecb)
(k 7 10 0x438ff46a5e23c9f84fd16227fa1d5a24685a233d17b312175908540e1613e5d88d152b251968d865a1c4950654e328da55fe286ad4f4568c792a361827320eae95858873dc958b77fa543c82b8baab2652b0b2361f55a5c87d4ad1e9f8889320c4786d133355c86b20c93126734a89328a848fa63a0d5a392f65f2d))
(br 94
(k 7 10 0x204b92ec4aa5e7bb1c7f8ad2958f251233edee0735fc6e4aa9098a565a7d89b096a37234da1c5d8fe4c50a27ce69592b040b9428b931d4b2f8f8bf2b45491b4bb2c46e5e6589db2dee5fa163a2b4c132e6a1cc830734d9ac60952872fe4b09)
(k 7 10 0x46ccb11b4c8f765c841cd1e65c945d97e2fe4a24e360831cd7e9765c2423d5240c908399e68aa97d86323c47a14478e690a9535206c7093a2aa6121cc4aa144d98e4f97e0e681bed2ac11964fd36475264247dcfca5aea8f39aa64aad)))))))
(br 101
(br 124
(br 90
(br 140
(br 71
(k 6 8 0xc245ce72d11739c74fd23e9b8f74dea64585cea2609ce2ea322e234815c82ea5522970ca22a654588ad34fd8d865245eea9)
(k 7 11 0x810f749881519944991b26efd4b88ec45252869d82b8d3519bbf546891fe3fc4992ea98088d24d822a21ce62932a221e62a340ab41ff1d4b62214d4b50e39d456215a968a32ec9776d4502474ed26e8d9ff2d489829507ed45023dd5e3f49524448a344a9024712d4ac7d2eb9))
(br 86
(k 6 11 0x2368fa1e204c19b87322681469131031f7e88154a4c45e362971f153317f87ec7d2524ac10af319ba8c80a5c46cff9887ea5a92a250220602b7)
(k 7 12 0x11f08ea2b1b89adc829da898ee544318deb13b65644c7711b44cb74b9532b3e8ed12d9ca34b744cc45b889a0a8f5484d1e3154a8fd0f1468f17ea8d1325113469137e9133f52eb902072544a8c4288d91f1db0a5d1a112975b92b23a771164ad1b3dd1e5852b4b9f55301)))
(br 118
(br 86
(k 6 10 0x1c489a8c50c8dc7d4646d3711b9aa6f1347d2efd20244c8aa371f5184d66280c6d2e790fd44c89cc5013ee364f4a37f91314240abe6e8522692839d54fb8d939495fe08589a6c39a4e6ec1)
(br 87
(k 5 8 0x2344f47ec4d22809f4245fe4090378a244da3240a848f88340e5e7b892bf51522a92a4626b9)
(br 81
(k 6 9 0x3fe3280a347f902a122e3fd178ca269511347c19e3eff4691523ef14aafc2368f996021952550b0447d1b3c52a115a1bfd42bd)
(k 7 10 0x2544292a9707d23e2e7fa3223d1b89a448b8954b88aa3e951554c6131348ae4514f1468f14a91725cf15e889d1c4ac5c8ca268a92a970954b889a32979791522b13a3915494958ba45729f22a08cbfe426d5d842536bb428bb11e1198a996367fadc2563240e4a849254662ab948842a6c8f24228b439299582a1))))
(br 94
(k 7 12 0x1514253649aa484a8c9ba131b1fa2161248ae443a6e3c48a9fab94b8b917315848a91faa3041ab49551bfc22afd4bae62f1f1550fb2d4c637011155093e27cad4551a2456e1151cd26ad40482cc41cd262dd3745d173d54bec2e5224dd8210151a140cea37f89b8d89b5ca448d9fe9bb068609b7f85f9ec7f0c29b5ca456e3fc2fd6f1b182304fa1166550cdd52224910a33ab05fb25)
(br 86
(br 125
(k 6 9 0x854549f1fe3f83da355e4f820a811966f0922e5bc6d26a91fe126734a84f927171273782849cdd434664ac1)
(br 132
(k 6 9 0x1350ca9acdc4c6a24dcb99ec14979552866f151fe27c93137329fea3172977e8a325ca98ac7c5496e8f8a37f8a113d4db049a8817ea8c0ae814d86549aa66f25)
(k 7 11 0xaaa0afd137549822e5377ec4c5184866a7eabd0a3fd1b23657cdd5247cff1fe1cca97ecdc7fa6e7d60c94496b28e9264dc495029354842a6c835791b1faff05498325454af37519054552e214c113d42a0a2be4aa91464b8a325cd624ca5a6ea325e3efd22858a26fd1337eaa30515260c94fb17)))
(k 7 11 0xa4a622a4f13067a26ec18cccd09047cf5525b84751ec18cc5c609525b85497f1ba38579531b9b8a98bc942a56e304a9a389eaa62e0c19eaa4af9bbec45e2622e26e668522e2bc9726d0b1f5c87ba3f3326e47a3e3fcb9aa8a928c5493b51d54cb178c8a91220ef4720b37107174dae45498227c5fa8caf4485faa4fa2449f226af5ca364afd)))))
(br 128
(br 94
(br 90
(k 7 11 0x474e241484cf4fa8b071438969154b50997a1d6e9910ea50ee95a367891316f2f49c4bcca40bdea693097a1ef13b88d9cd1244c414f7aea13292571b20af13ea5c4bd35388459474bcf7a99234bd1db39c67a4d52f10341c74caa3)
(br 84
(k 7 12 0x415554f43dd278e9948ea8448d272532b829f4938bf3dd0a5289097e7b8bf3debb291465fbc66a3fc5fbc62a9910f94851b0493a4687a2dfe49c5fade372518243d1624c97882954ca3ea2d6e23697a4c8da2deefb1fe8a92524a8ad365e14b1d455259d9292a651bfe7a1e32f1e24a61e9712b94bde6b09)
(br 96
(k 6 10 0x11649ce62ba94264a124a8d32a8c3b5251db2f47d0e7b87691e4f1b08710f054d8b3925a9a1c8b23546ff091a1d0a82946f1)
(k 7 12 0x46cb910b2115a4d87f0fe6d21573153f45bbc45ca428a9e27ea2c46cfa9087d2dc9b7891f7ebb4227534d8a6a7a854556e7e90f17278cbe6b0912d3f44bd6e294a17bc2652284a510e9b7f84d96e9978aec428fd329155092d1ff1517e4dbc5320ad93a1446e8e93bf64a14242c848da4e8fbf4988d24c90af17693b15a32cbcaba6cfd0f197cd612a3))))
(br 129
(br 118
(k 7 12 0x11aa30652d4ad5195e8728a9a8b52e45cafcad7ea5c11a9f788ad2d5022ae9f3b8a2a342d5025c9e3354b81647d4ba2d6f2f0ca14347d12f113578845a3652655796e25d135c881568b728c8fa26975ad1c28d6a13560a8cca3c656081788caa31729f182a15f95b27)
(k 7 9 0x24f1d28e49d1622c9754ca44bae41f64e27ca32fc9ac9e4a7dbf4519253ed095492540884a5d72ad10e21c3bd1d5e07797a2c4592d474ee995b856cbc7ed1c8e91d32c9d46204a30da40c4c1cc95bc63a2e48196cbd2eb5))
(br 84
(k 7 12 0x3291d494fb4250afd0ca4d87ba8e651f6ff3ba94848ff3dc3f926b77d89da8ea9bfe4aad1251eefb42444e4e7b9f5fa1947d11f23e657eca44ba4e3edee8f5287ba148d24c8b1164f4fa9713d939197ba3c51491bc65e87847c4dee775a92720a48d273dea68156cd41ef1d0fa47c954a23b0920b255683ea2c930a53895a44d053ea5c4b90544e4e2ae6f7ba3d6b2b)
(k 7 10 0x919f67b8a39391b3ecf749d0afd16e28ef125c0ae8916e6597a155e17f2750bb459e1221f6749e4a7da94494fb1f63ee3a850fb4250a2e4b13ecd5fa30460a1290c6c8492eb95288489790c6c4252eb9568f125d1f0658d8af78d1c32c9c569055c847a14f115b27609275dcac5695e5d893aed1e09789bf5095c8196ceabc8c5cc9c214bf195471f78cd5da9f))))
(br 118
(br 129
(br 146
(k 7 12 0xf11e31f02b49d3bd465e15e7f9dd1a7ed9c788bb15aa31314e982bf468ad7ed5c15e77182ad0c1a5aaf354689f28c47d46ad7ec5c5c982958bb28ee627423a8d5a2ce50c8419c9551bc57f271425788ba5eaf284954889595a3c57f271171702f57f51988bb9089578cbd3ab7)
(br 125
(k 6 10 0x4551d13a94c4c242ad3b9214382bcf72904aa74f645c744aa6256c856f2f17e57c7c1729f2be6a2b5fa1720ee9d98a2d6f17)
(k 7 12 0x5aa2425278a5d6a9513a6095ea10954e96a5792f2547ea252eb908321d3a49d462849a9fab94bafc60a62848fd13a235ff5f90ab4a493520b279881ed2ea101a50e4b96f5f90ab42851a5b8ad93cc53a2dc5196e951122bcb7328975fa8652048ca4eeaf27ca8a1227551426622a329426c27ea5d7313)))
(br 94
(br 125
(k 5 7 0x4544e9213c53f351724f95afd25224e368a8938b89d13a9507b4e922a12b642b7)
(k 7 14 0x9d306468da5e9b9fc306468da5e3066e0ae9d3062e9b2dc2849d90c9c518fe2568ba46a19a43b89d305212bd4d3626290a74915bbfc2c88ba7cd6fd1275185195d3621d1725e120975fae490982ad7ec7c4089d50925286a210ea16087926693b04266c1545365b92593a76620fa5c91550d4c50d2a56943217b91f1ac4bab5fa22e4b96ea113621d464bab4455220f6b73f5354bae61313))
(br 139
(br 79
(k 7 9 0x3047118241c9c60a6c4e983131314853b1915a2e66a20ab913aad8cc2456865245722b448ae63e1468115b219288fa74b91728f8cbf492a428a8af2b4b99a8b927a9cab5fa2bc910bb90935a5a7632fb)
(br 74
(k 6 8 0x2dd4b14b4e96a48c645191a2ed365b85ba445da7423d46b58cbfc8c9271214e96b19349131214e96b1926689ade5f0515a24d6a13b195d88aa4d6efb)
(k 7 13 0x3f450abcb520ab92a6b713a24482a756e4157242505585550d69114697a0a84cc56b191054e9195a841a355e2429d13a935bbec7e8b58c882c94909468495182a6c9ea422e4ad28c51abc4d91e5195e4a2b5f6fd1f62b5fa2b49d8288f2969cbed6b19a984d847ad63309097389134d89d2d6330509d2d632fb97828e3248454caea392bfc5695efb05792f1f3ee7a2b489abca39287f922b58cbf51a81)))
(br 144
(k 7 11 0x3de867dabc82a3213ab77da244655e13b05424fb13646bfd7ea112726b1f3ed054490946d423ec4bc7c2bf431ae268fa0b471254e8a1a744c53b2582c9d5a9f13a12593bfc89bdd463dc416369723224f43257318291926e9b7f8f77da755a51c8cc9cfb1194ae4eff09d8cbdd7611d12f534ec4c93a5f0513179bfc10af70ff374bd3a4dd1348bed6e95)
(k 7 13 0x47d1346478a323062705424b39e22be3e2ecf1a3bec4653a4656a788b52e42ecb78c9729123624573311225f8915d8915ca84f18a84e84f5a977193c5fe4b44be63154e44ebc60a46547056a7662609e3272328fc253f2b)))))
(br 126
(br 140
(k 7 12 0x4dc7da6f232661174393a6f053fca193322c2f92eb5045afe86599391d3ec4bad63f032762a7052c6667f894d2c32d4c58953371528d26ead1fe2d48d5cd54d614b211524f8b540a8ca29524f8b5408a52d506b18f82753e4a494a75274b09e4893d32d4c2964258cedf6162a3146c1182a904fb05465889f2c60a9d0a315327d46656093b22ca958a9451aa64093d42499bdd52204a958ad51f17)
(br 146
(br 144
(k 6 9 0x1271e3474dc2f4d23d93e0afa9bee6e112569664f0513bb396310920d4ca9152599ba3eff15e569035c8ad46cb94f8a5d9d370af448af569ac27a9f2bd1256beea717)
(k 7 11 0x89d84910fac13c4489822e47d24f0578a7c2d49d4495a3ec82cdcffa9826cd3051524ec4c84a8d0209f5fae52227c54e6e8fab582bd03ece6cea18297294495a878f8ad3c64f030a3969131aca311254e7b61578af15e81a244fae5222bc47a94b509f35af4409f428d02ad0b52bc9189ae6a211f40a8e5317))
(br 125
(k 7 12 0x28e9f09d294b1458bb3053f171132fc2fd3a4f96ebd13e4a56f03a389d2f66e20b3713a08594a7516bd7b85ea744589322d3a57881cd53e6507ba2d3a579624d53e898bae4548c15ea06143b0a7af708d13ab724d53379084e906af0a9abe7218c839ea7c9aa723049d27b5390a4e2ead)
(br 143
(k 7 11 0xb52951a28ca5589454fc5c9aa1227d095e84bc8cb581840a428d167919061e536247351944ba96c21951512ea59ea7c2253e2949d4dac62eb90a32b92e4257a26b11485094f91d2d60622691a6c33a4c19dfe4e8a92b8a595d02a314b4e89d5ca7c5493e2f4418d69f5ca5e2ead)
(k 6 9 0x47903172224764281893a7c4ec0cfa40d6a8489d0ee4baab370a3409ac13f114e84f409f62ead24e84a424257a2d60625c9b16ea8d54122634f8913b9f4498a8af52e234912bc9ea5d3e6b23e2eb9)))))
(br 130
(br 125
(br 139
(k 6 10 0x13a9f0b54a95a23d3ab126227c39a3c1831d4a942939e839a4d5aa912640c2b5524ea269397881a2d62b708f254ad5493d1fe95126ad608479274b54d6a2432f0cb5326a97d2d3b19)
(br 94
(k 5 7 0x4fcd424cee524937baa449881d1c45cdcf62849d13a7b22c4e87790a4e5eb7)
(k 7 11 0x14727a56cdc98a7a2229d8c95af70ee44d1b17315a3a7c12ab791856a745693a7715a0a68b24d3ab797854916b3ccc2b5521435253aa93b89d45cbdee16e9515212a929dd6e9d16e24d52ad9bc842a2a94e90e0f69522c3291610a892a2ad0da45d84f69d5b854982652e42e6c22525ca3ab7a485b9ed1598a742629d5bab68f03)))
(br 146
(br 84
(br 86
(k 6 9 0x49d171821ce1257cdc8486b12131a6d5eff1464d926318938b96e45d3f1b15124e8bc84d28e83d94e6223a579dcb7848b7544fa9d)
(k 7 11 0xee3051e9d1024991e459272dcfe49cb73d83f9166516e810f61a4fe9d5ea843c67a22f5130481bc63a0bf398ee26cf73111e3b9a498917a89e31d4ea548493e13739425424e5092766216f29127aea7622117a4bfc4f89d23cee5f9174d984479364e93e8120626e2ea1a884fc9c40ea25a87b28eabcad034e9dde27d))
(br 94
(k 7 10 0x27c5a91d20d824c53b27142262a34287fa6e93ab49ba4ea160817c6593a853a7f1214283ba2f51286a891ca14e92346c30cbcff1fe7715d2395d50cdc2371da8c5d829b16a485094c4509ec50c753ab7)
(br 79
(k 6 10 0xad1095691e142ad425218da144a893c6d5ac13c4a881f68e8b98e6a243178c83f90678cacb39948f2a24d50318de27d0fa1f4ca3d91e4e9d)
(k 7 12 0x1375b92750a742247d2dd6a4d51949cb74e89d0ad2764e8c9a45a9314ecbd0317047569422525ca2d4a4d5191765f850afd172711654495a043ea2e5e204f6b74ec0c16ea19ca4228de249d311765b82dd7e7d81d4407349ae65e4642fe6727348f72117625e3dcd447c9d7240d6ef14e898a2278c9ca8c6497a3ab75a898a6c5513a569ec1566252cbc78a323c64e819198bc758295))))
(br 140
(br 90
(k 6 8 0x8b2dd3123c4592b4792a56aa495a8608e20cbf4393c0c9e95a8e8ff2a3574e8529732f2c4544b1549124ac751f17)
(br 139
(k 7 11 0xb136c2447aa4419165086d47b0411eb154847cf4479b4aa9fe22c7347c75829515e04740a8c978489313e81548733fc8160ab497a6aa883bab4c199933222608ba3052a7716230a0c8e56d2b2b6a9bfca8d5e624bc892664aa0c5848a811628b508a8d845b974b11234ce8a4cea31116209631906654fb051e9d)
(k 7 12 0xa947426ea1909826d11d5486d47582951273de569b91124ec1a1860cad1e25c95bdc40d2b5f9722fcaa54c9c60a433750a74484da27c8b6088f5487b916a90a97b9274dd16c14a8af3041cd2640aa55a27c2b5532b40c2e92b889274dd828b4eccc4f916548499166523c81a84da16495a3c99a5e22e6e22e5681a853a274970973a92f4de4225c9ba4e56a940d5b09)))
(br 139
(k 6 9 0xfaad152a14c4568fa2a5422c2ad8483ead46089f54ab4bd98a041533d5a9513052a8f15a5085923ca1155979624f9f6224d55149c4ba4f2b0be3baf6629d09f13ab19aa4eb9)
(k 7 10 0x12d4549d3049389d3066a9f15a1f43bab656a92522627d4e973030973c9314288146d52608a14eaf423e4e11f114c56e4c423cfb3d236ad5484bcc4ad0b7a48b798a74b9818448fb3d12e21c772253b315ead426277a596757e562cf3540c54d51b3af415a9d4f52ea904e9727b81ade5e2752b2843b850cf656ad09750a6a2a2ad2e4a1a9af66f09)))))
(k 7 10 0xfb23e7da7ca90b72fc49d732b928a92dc5d9525bcf45ba8ebf7da547d81de1e95928b11fe87a56562543ba4e23a14b879dd3a955bc9606b51039a811a979584bc3d119ead52a13284a7446936975c89f04ecd53e47488cf56e950bf9aae5f6bd))))))
(br 125
(br 86
(br 126
(br 99
(k 7 10 0x8ecdd1f18d03081a74993baac9b91147cc62731717a8fc744749f9aa73118991f1fc7713f8897a6323e5e94e469b0c12c51e13f2473750e429b5e83de8647c8e22819cca3a6e47499234ce2231f40cf62328a97b234747bc468645d352333b4451e83)
(br 94
(k 6 11 0x404e69f07739a4c21e36406129b11349489aaa47d1792c6c41881195273710a81a2ab99095513649ae6224fc214ef3780abc24a7320d3e2044dd253b9cd2624a8122e9b9cd36c1)
(br 129
(k 5 8 0x6741c5c4bd024ea1c808af24d45408c1559212fd3a7728e9797eb7)
(br 84
(k 6 11 0xaf47e43254dd0118c4388f8889d57c4c918c648d11439118ba6ca3a6e7ba2e51d2f21cf745e22732228090e405ee3dc3dea63bcde422230521c88a32f79f91923f2111334c462e93)
(k 7 10 0x464274c149c7c54d2f9c906af1138891f2022e6232fb39012365cc4488a768e2231322257c05ee276274b98884e9de5e1069d8fd9c24e2650d06f790823ce64852641cec4096257a3290c7c1cc935c842d154752c4d92647d462623d2f41c462e9f)))))
(br 118
(br 96
(k 7 10 0x20a8ba429f3e4c71214fa064f539495f263a34215f25e8778192163d0c31c734f87347882cdc82c5c90bdd26a90ee4c57a495130730ae855ecde422429ca7a85287257c9215462e0855ea3f2124a5ec158e9b)
(br 84
(k 7 10 0x4949ba4a38d4492d848d9512863a8a9612864af913b24caf408f74bd3b2bea223705454a8c9543190932bd1f8d849a55138c8a289b24e6b370b721e3713b096547c398d29d13a6393640ce62743b9cd26552264fcff31cf62748149abe4b21102479363998e31c7b57839d44478e74597821ce66395463abe4a2bc9e8bd2bea24ae8a87126b71374fd1f90b1e3701)
(br 90
(k 6 9 0x712049abe45798e3889312657ae503191f20c79cc6463c567645cf9296c78f9430f24eade0731097cd53e4bd1b7c98e474a2cbe0701)
(k 7 11 0x4d827cca40a4c44cae9b42c844f92546503152a208357c96424dc832550323e81c04f21ee828f78acc5010834f91a5b892a869bc6c9babc99c7d372142b1c4fa2e63935544b78188bc9481d0e2a20735455f220a4ac5cc71f247d8f158c8831365bc4c4dc833f8c74d91540d6f312868989d9cd2b1925e1066e9fa622de762969b8f88b98c898c6b781c96429d))))
(br 130
(br 129
(k 6 10 0xf915e7b16a465090f7514ea1c3f9522d4a92750f2f0e61cc834e97213a3baa52650d57470c12a28aa74ce2a411d2641a765f1715641883a3b1c274b90a2aa2af11d3b2f3d84ed1c5c8474ecbd26b7)
(br 94
(k 6 10 0x8ba6e97adc4850a9b16e1218da1536c715e18e3b9cc0e72f50cee8b98e854db042bc43c6cff24a97a04731010fb5192b1d3625f4524b3724a80c6d26a9)
(br 136
(k 7 11 0xfe4d96f210939795158c5c5bad44db040e6b50e69d4384ea1e5e13b35a3838cd5ee515214e49cc649b1062755f512a3158ba7c4264a98a428b880cbd2110144cf73f45e8a4ad3f51cb73dd178d89b1cdfea913f899474fe464653129a4d68ea8c966613e9a9c506c7)
(br 87
(k 6 8 0x2a4275524dd8e53137548851ed8e1373db1ca69b12f3dd174f9f226d251373963a0c4f89784713e6ef945d022dcf7237170ca38a024e55148501b2cdd5293)
(k 7 10 0x8dbe48c915545f226cb790a748c9374db047ba6e4fe5e51d3f2a3379290126e9b8daa43f93613739215f222af94e8242c1429254ea6c4da0d8e2dcbf2464e51b89975237010ee8dc4d372365d64ac7b2a6c23e728d92f11d4ec951bb2a4d52a1)))))
(br 124
(br 138
(k 7 11 0x39bfc49cdc43a265fc6c909119ea320ba5fa844a97f111732192a745b89320e2e14c9b20c13d02939babc7f93320e3e9b91f4ecaaccd434dc92a76421b4852329d5889991a4093a4050a41d1c4795f3789b1c928ae24a5cd2e2228735544a1d6602b5)
(br 146
(br 84
(k 7 10 0x13b472fc4ea6eaf15e8492f213474eadc99a0627642c718e0bda9a1d1726651e86c72993717ac74451f31a6c30499c24212b735abd022a6a3a1e3646cc110f09479652ca874ea4c81897c251b45d03ba90946e3a1dcc721c88a3e6673)
(k 7 10 0x7310e5789b50cb70b99aabe422de128526a1756e07b9aa8685276889cc8fc0e429d23e88a064051a4be32213112969ca129309d97c0d6eb527ea596551e72398ff27347095428e737226c7a193b4bcff31c81c5e32c1))
(k 7 13 0x8f26e9b2369354884b1c24e6e23c8d63aa48197e58a766a16e4995449c6c3fd3739b04498a3c44e64855181a752a262508c7449629ece44467a58c24498c74184467a9d4a917899554f5659bc844decaaa89d2ac8f28f439eb046086098e57cde4301428892742a2b74a95189c44b091325632c10938dc056b1d)))
(br 142
(k 7 12 0x90a6af724246c732772160a547f9214566e24dee24c4f9cc39a6d82bd40c57892a864991357cdcff23cee207474dcff23c48636935b81fe3647a4ca99cdeea924695a8622b437f889d0d1b14b111365baf45bc0e8e4d63e49454c6c89adc579215ed0e6ec7)
(k 7 10 0x424c72a4638bd2552131d0a0e69512ac712a97c0d6a40c4daf4428e681a541ccff48d2ac7609233fcc718e1cdff752468192631ce699246af54c948197a26ebd27d5e4dd4346d5215f374951b26e7b89f5e84fa0d5f43638bd31dfe0f79aa7cbd40c7faa4a59627bb1e2315))))))
(br 92
(br 126
(br 99
(k 7 10 0x1174dc8f09bc850a9d1110f645907214e935484818f66b20d3e650b144e6a3dcb19485ea7c81a369d0a6a5908652f48f9ee22892464e53b8b9112be7e8fc64908789e63e1e4458f3115287b4e888a4721223130d23dc150a4dd1f44429c5c9bc8c48d0b1310251d2342c157a9b)
(br 94
(k 6 9 0xf75fa7c4265e4bd6e9b0ce17dee45cf72253e24c8b5b85726e97add3626c7896e525ee8b5fa74127172dc49bdcca0ce5bc0c3de42888f780a151215397adc9188d243532985397c5d36af)
(k 7 11 0x4e94a2fd0b2f09b5bcdc4e94a2c2652fd0af709b2fe2227488a76a57ba7c8890a26c4694c835788d053a4a0a14e43534bd261368516a46a4c9791a41abd0248433a5f1123e898c64186723d268914a9b0ba589ee978931265f47cce3dcb12451f194fc5c8f91fb084fc45132531f4482bcbc4585f4f8932bc9f4489d8c99e2e2fd6f03)))
(br 118
(k 6 11 0x4153a8dc5cf731c4557a819033391313a5a89578857ce6332f8b8b5465157b98e990938a89316149a2e2e1269d25eaf7c84bc7b94a629d3c45f89d2448b4dc557a12b1518d8e24c5f2fe06b7)
(br 130
(k 7 9 0x53431c63a85369d023b1d36bd0933e88ca85254ea3c2d53e3dc5ac5cfa13f353dc4551f171364651e28f35464f6c74e89b09b639ed7b1107d4284bd229b07b12242cbd3628b2f49abd7a1d46f18c5e90a81a2c638854592f819ec4848b10abd979174bd477ca4d3ab7)
(k 7 11 0x9f11a9509546c048c91af908bc6de218e9789d4fbc62209b4289113390a756ef91362fc48d2f3092f42a6d6f0992af409563cae225b8f13e463a2e7cc6cb74689f2c4bf22245d6e9511e8d92b5b91b2564593649add2a5fbe53a1ee5f87cc4cbf4dc6c5f87b2fc3da55371112a7b9f222d7e3fd174444589544d0af90f13491b234dadd7b15))))
(br 95
(br 91
(k 7 12 0x182631128083b87b98d0b051422926342bb52b2104ad3b11085459ee22d3b49829fa0772152a3dd432176aa44be0a182a176be443cf754816cc69d4d92f2024e94c808954e98d16bd07f4e892a02bd3b478844c941760a954ecbd1703)
(br 123
(k 6 11 0x2f4039a569280aa50a4057b0520a76b0413a9f0c690a5412b33524fa2629511f494eaa60a2a48b5ec44465014f89fc055210142a7c4e8fa46d0aa9a497afd)
(br 163
(k 7 11 0x1494055305202bd22a5e8f11e207da89e27754c95da9911b0f6775489e9018eaa54a13f350a10ee9582aa4994e89d07b4587b14c7343aa57b110a93e427553118283c64a80aa444e4af976b0492a020ef490e648c733bc05520e645c057afd)
(k 7 11 0x40c7354bb505054a073f829da5e854bb5332513a2a454cfc1424aa167e9d82878aa49d5ec449089f2a6925ea0640e3e09188a7c92a02a90e680af492a03039fbf47889d3c42989d2a6072576854a9478880a2c78a1d52bd0778293226b0533a762209d9f89d97c14908a940e4a80bb58240d230cf1f0889cd3e3c4809dd525e852952f114b0181cbdfb67))))
(br 118
(br 96
(k 6 9 0x1018e8a994a622a43ba6c31a06b790a144065e2a4bd3e62645c3192689ade427bd1419c2ae8e772de26226819dcb735c945ea062f60216ebd988b71524d96f6540e4305)
(k 7 13 0x2449d2a42bd0a4893a54c944e97a053469368557890a32f754c6c8d9ee8a86d57857be457c0d0a255031ee8c8bd4dc5522215154941de264c5253197482a2a98843cc649d2c4dc54bb92af421e7bc662a23c909dd7695112485054c5253bc0d3a07b5591e5d4bc0ee5d5591f25105979058c9210d28e9764a9d08ca7b65319271b05f23e569e88f4bd1b8cbdd52b7))
(br 130
(br 91
(k 7 10 0xf65d25e2c47ba692f8c8f99e9b4638f94887b54a127d1033d87bd25033188daa49111ec149c7424df28e898be47fa2e45551a3849c0ca997d242a65e2a68f25ba8c73e489a6647aec8b9f293ada740c697a449d4d84ebe4205526093b2f4989130492a74f6bd)
(k 7 13 0x54af417477549ee9d0bb1ee8baacc7888ab3889d31d360be3da747b89b63c6d5285176428c71b51d548bb2a53a8f1174fa067c952638ba40cf92a4c78e823e2e23ca97b98f1936847a4c7f91ebb31d2a20645cf75dc640baf93b98e9b22624c8b4a87bd0d2f1ee6218f6524648e3b519293f45cf79eaa53a116a907b1b89d3b88363a6d7ac1))
(k 7 12 0x206af2ec177094c91ec72a4485033ba2e7b88309e89a6d8ec12dcf90a926d825b831e864db04a918221c93549224eade4a24ac12263592a244a93044a90e9d92addf2bd08c9564db1e362a49b8896e4e84da6463a7a4dadd7a26c4ad3d26d3b1126e8ba3c465371474de9b2b12b25b28299ec31a6cba9c89b5eaddf315))))))
(br 95
(br 128
(br 118
(br 96
(k 7 10 0x21491a4ea126a1cd2756889a3f3515678c9d0a9f1464f91f56893a8d1350be443916478753b9251d54244cf328e3e1576724e27f0991a268f11e55a8479c7d0aa91465494228c9f2a5e20cb272dd5703)
(br 84
(k 7 10 0x23445af47e87ecfe323c4ff9084abc64a6911f428b74954243d1327f1f56d14568f14952a49d3b0e6b73f43b8595ba2c39cfd0b1d0b73ccb23c4ff358f115b458f9543ccad2a8a340cfd142f322695add0b09)
(k 7 11 0xb928440cbd84ab44852a7c9135ea06b725a286420b7348ab214257a81bcc23f354f889cbd1f8192344d1f5ebf427e062164a40de640dfabb10a509278f8852851612523e4e851e31f4f91f4b4a17c8929fa5b99478d5e064c442c85093f487a4e8fbc57aa3)))
(br 132
(br 94
(k 7 10 0x206b73cc5ba371d3f44da167ea948d8236a32b79835cad6f1514a5c885a95e62e5fa0da30ae55b351298982c89f5696e7391a0626a9726e9b79aa43fc8aa4a15e6b371159b966ce194550ca4d4b2859882b50aa54543095242c963e49542a3)
(k 7 10 0x47aae8f93e16791cfc48ce73527f1f54a147e88dc8d824d5463f525247354ac11f2328e3b3b092cfdfb1f548519831d1532581a94609461466b23c474e65193f4ad1f3b23aa11471f5485ccbc55c7e06ad))
(br 146
(k 7 12 0x2863aa923ac13c478cb44f94625681a549f609034f48d051a34853590328e3e49d2b4fd1f1d54a9447d3e2ecab27ca314647d67529ae0608f8ec8c9fc0c1e34714b294748ec8e7f1f54bf42549f60847c749954ab414a98cb49396f21429474dd1f7e89490239cfc5293f2863a4fe631b032cc5322dca18ea2d52bd)
(k 7 10 0x14223aa942c6c47553110a1a28d2143272de3ac12340caa9065aaa8ca18d850aa622bd2064751146d0b48d034293506554947375ebf45688f95a3c51f42a7c8890a1dc9f1e651cfe3ea90d62acb98fc0dfa06b20e2ab91064ddfa286aa5526279aa4216622563a27eb74d93f237550659bbf4aaa30f75491f3cde2154a59691b28c15c6727d471f7edad7a99))))
(br 140
(br 118
(k 7 10 0x1f2b73ccfd1e63e5fabb0255ff21348ff3e542a30ad2dcf39586115a817c8690955b95a7703b93e835692b1f9084ac848aa4af950a741027d3a9214a8ff42676275098f8426ca7badc479fe51ab47c92328dff251fe424f795bcd42a9)
(br 126
(k 7 14 0x23a91c7c569133ec447fa5a8fc84304899de4af92269f841a269d9985ccfcd620b334a435a44928b3273fe8610549523a8a5260922672dc3e62622c9d30492a0a91a1c9cff3e91d06b949fe2949f4189f5ca663f03)
(br 130
(k 7 12 0x1f64a56aa44856e5452156a74518956089d152ad04f9844ea2e5690b06662a2a909d7cb044acff49d3b219284ecae12a109f4e8956082c68648e569524f2509f9ee8dd74fa28a735692b4eccd531114620d821532512b50d6e8b2527fb052a12593a8c2543b90ea19f8256873311250c964ec107d11da1c964e1cc8b23b25424399f67eb74e83497220cfa9d305250a32569d9fc255b03)
(k 4 5 0x50d03081525424848eaa4938733eb055b25))))
(br 118
(br 129
(k 6 9 0x12f2b4fd156c128c518b97ea5c6095a4b898a74b94f87e95a9d13ac14187e98267559554953151c9c92aaa3e94249d2f98a525c9434c498cfc7cc9d56b7)
(k 7 10 0x25a851e65ba7492847ca1b2a75e7211827b9fa84824a9d8fbf6429f15a304fa255213b9218f8c13ccf71ef2125690c2542a91824251504eab642fd09f56b063e1ef154245b95a92aa4568a3ade4a9d24ac150be42e56e2e5e67e84da05523f4b70855ba6d3a242952b44ecc440a8546bd))
(br 132
(k 7 10 0x50a748fa062862aad1119a8ad13a25e9d95a85522a44c6be9d7c85bcbe070510b2e63e554b94966a495522b456a4b1f7cbf42054612ea39882dcde9b274975c82dd5182a6a9720a928f6a93e8972748a92e549ec3da8d42bd)
(br 124
(k 5 8 0x28c5e826e36bd7ea44558bd47e36a9304a38839391f063a49072723e475423ed1e969d)
(k 7 12 0x2229083044ed466b114853e0ee8fa22952b488a5627692a1548ad1524ec44318f6b75e856983272de073313a909354849aa4347095a762290c9d3e122608630ce9f4ec9cb78185ba44a8a757a47d3f0bda8a4213a55d44ef4725e87a7eb749d532515a5c9525ea0623eb9908ad2e4a92f4558b75cc0c274ab568aac2d73219989f09d8faf64afd))))))
(br 128
(br 86
(br 90
(br 71
(br 99
(k 5 10 0x42d1d44d2303cd0e4641873a4a142150650ce72d0304c74b939ee97a2620e57110633f5071f)
(k 7 12 0x21497042d5e467b8f749e2625a8545489c9e3e12331d5cf70c649c9e569f23e2268ea4c779b91f227274dcf24de1244c9328dee24ca30b788882a3a939b9ce7e2267996c7b90e9395aa48da3255c8dd260a3049bc6c82a6f3f11f9f9834b92844ed2aea14938f7a5a6e938e895a868fd6449c74a8ae62a24b533cd2b14679c7c5c8733b8468c71d1f4b942d0e5af9))
(br 143
(k 7 13 0x27d0304566ef940ca9498a940d4622a54c6cb94f8f913e3cd2f819f2b94b9ac2ac4bae53e49c5c9ff2d1fe44d73157c84bae4ab81a0c3e66e24d723e5fe1e495559dc25e534b8a59094b9ae0617d5625c4453e7c8f34b286b5c4c49caa9509f25dfa27c9738cbd06c7)
(k 7 9 0x2bc7715ec70c74b887d0cc625ec7818b94989f13eaf1729712e50d3ec741cac5598e4b606524f925b03419454b4ab23a969ecee40cf931c819526397c5598e77988ab12e4fa0c7ca4cfa0932be6e650a94995e81a04578f74f897c0cf94bae44fb1cd713)))
(br 118
(br 84
(k 7 12 0xff31c930f33e8ff509091e74552d052469ea96829f492a8a82a866e28b0f46c95bfc484c65151d3bcdc8da46c7a1a6c2f4ae15e5717a870af9ba8a7740c4c3cc9313e15d5e7b28e8a2cb2149490d163625ca2a429b28dfe24291a6d8f1f12e1272b44c9aa8b1faf8349ec5150995a4caea12a297497a0a739b92746ca19473f426468f)
(br 96
(k 6 11 0x12b11f270e64851342cdc50d0a39a067721e8185591e8540e2623e562ad1b297458f88326a42a3e8f93a7c4d895a6dfe0c23983998d1342a6e6ebd0838f93711b42d0c48d0b1f4d94947d1ec7)
(k 7 11 0x3bcecaf2570309757a066b20631d0357d0c5791b4b90350d8f1f18e9894231ca14d85b936c79589bbcc4c6bf1b8992726eaf13e4db1e862bcc70c72ac9c4fa34bda563b93e50d8e9b8fa149591f40cc7a28bd18e89c0c4dd7a63bce6b090970fa47a1626495358f81de87350af408ef1f818a326e4dc4bcd6266b10a5192f1f5e83591f3713e9aa5e9184da14973594948481a47353cc7d8efd)))
(br 132
(br 143
(k 5 9 0x4b53e91bf45498e818bd52c742bc8528d7a639235490b1472381c941732f8184dcbd8f15)
(k 7 11 0x11d48e4b3f0f315f234d90b3ccabc8d1f3510e3fd0b26af313597a4323358a9a7e6b285461ccaf25c9fa8d06bd0a58ea4a57a5a48c835e84191f238ab1c819e6498978f779abc2f5e69731d064744545ecd65e2a4c792c8c25cd69792f54bcd3631c42a2a92aa51f2b25a13e7d23e6a12e6390b2d1464bcf33e8f326e91cbcd7355e85ecbc59d7a63bce2b13))
(br 146
(br 84
(k 7 11 0x27caf24c4f88ecdd2651c7c3e8c750846e4687d1c438ff3bd5c91b1e8648cc78f8bd47c7d07d5ea3e572645a67e4bdfb1d1268290591abe6e9b04752679cac63c7e964fcc72af2b18f1f9195727e63c7c8f926990f65951f3195d3f526918e62153f51c766e8f)
(k 7 11 0x4dd7aa325ec72060af9ba3e6b6389f2f546fd12d9b9024852a46d7a4f8238aebd11e9f3088f0c639905256469b12a836388728c4fc8d9ff2b2471f22a50e427ecdd7a20d8e6b57a1495893a14739b8851cd033b9354ad3e1434dbfc15d0a498851855e13f35a6ce61364198547375e89b47c95a3d2a106a123c0c6851cd36479066b26e91897c8cfa872558ec1))
(k 6 10 0x5ad7a47d3f1520647d7afd24240dfa20435af49f8aabc20c9b0da8f8a9130f31f23dfac706bae86b0ee49a54f78e83de46899238f8f79bcd489d15fa23e9b0b649a3e2aa9)))))
(br 90
(br 71
(k 6 11 0x2234312796a231347c44d1f9aa165744bd0ba184989cb44a91f97bb6322332f26ef726b137eb1c3b9128591b4951a47cbaa4cf34942ac2ea5e5b118cbe4aea7a12f119689776849c6cf34951b2b)
(k 7 10 0xf33f4f908d978c70fa97888c72bc76a5de607b31c44ef2b1f23f53e1034b8c7498fd4f9ac3f6067c8fd63a0e5e1dc8510649a64f34ac7c31e5a3e43bc0dda8d86393e959273dcb62231cf97981f485249ac3bc0c408831264b93e6b9ab1dfb13))
(br 118
(k 6 8 0x3cc95a26b716e79881d144ccd65e4d50312ebd89c24478c74d88f0c74c91e9b9584aa5c92b1e3ef123e2ec5dabe260779ac4e066391f44d7afd)
(k 7 12 0x12526484a4ac7031d0657cb44b52af192c1411b3ce6e854d8255e22dc9b42cb4226c74dc553206b0d7154853608aa433722b234d9ad5e8592826b2f95a3e89a642365626a9789bcc4283ba1626b7097979e622b3744d6e1379296e6b42a6e12bd13626d0a5291f2273511ea54f89f2bc970d69944e062644bd160bb2f92a6c47e1210a6b92a958e0d71f15e26a970af3ba1613130978f90918f2535a6d7afd))))
(br 118
(br 124
(k 6 8 0x8aa7449d26b5142974944e8a895f194c56aad22a57945495154e9250e247c5522b709aa2a973888aa5c3da2aaf115a488f8cad5021f43296a6b23d22fd)
(k 7 11 0xf32365b9e70923e4555e4b4932be32fd0f79696a24c7b9e65ba862a9523282857cd4ad46e1224438841d9d1f23d0248c5dfa9f03ba2f094d87b22a9b5b8931e69b1154dadd3a2dcfd061245367e96f0913715578b722af315a2b5360f26b1ed6f090d6fd4baf484909419093b83ba464a0eeb54255a274914c5095b9fb03))
(br 126
(br 71
(k 6 8 0x454910b52152317212929258ab1c5d9054552e4888fac53a2c515136914288ad443ba443d87748c456af9)
(br 53
(k 7 12 0x88b1c492dcf91116391f4be062a24f95f357cde413c656389710ab75e89fa3e9bd544b92247d0b3d7cc2425d7a2f4927c89f3e4ce26ca8a4c4d4a52d6a21b4f94897a970a8ab519b3897ada0e5e12656d0aaf17a975bc5c4d93e26c9f5d8a8a4c638eeb0a7d6a13944d845a97b510aa5e90b2157857a7e9789f2be8e7745d2325)
(br 59
(k 7 13 0x20a972349d294852227cad4650b57c9ec4d5254690a5aa444c8938ba12244af2764abd2a27ca22136859091120688a74613288d214b53d8b0c25511554ec457a590f988851d2f88c0c88be4f620b033e5227d)
(br 77
(k 6 9 0x1c64a84b1d1716e63a2e212c72f442be66e13a42be44baf492b1c2789d5ec5ece591f24b8bd0af2f8b820cc32542441a658f1f)
(br 143
(k 7 10 0x18ea89f35549463a2e275f36116a2229097b558b84462f554d4b57c89f2f4c73e48b98f5128e8b98f2192a2425e33c5d3e27c9d215f33d0f927d6a45d5e22e90a7cf922e84af52e2d5095848ba13554958ead)
(k 7 10 0xbd2065e9844e95e4f98f2506727df2b50654f4adaa8c72f42f4b54bbe66e17a9727c5793e652b6ce591194e55e88888d9c578a8aab2f88c5d3e1178cc1445d3f118191912f4dea24f1958e40c850f37ba4c1c52e81abdf27d))))))
(br 130
(br 90
(k 6 8 0x23cad11e4888f3e64e2b63213eaf40ce36109325c9f23c7156cc424e7b4a86b23d8e24438a4e7b23d3f11)
(br 132
(k 6 9 0x27cc709aa3cb76393e23cf31363d8eeb77ca744f8f916f034b89f13e4da055e2045893e2be328363ab4858ad1ecb3840a5e62854d89d24c4b9ac0c2974086b42a6d6ebd)
(k 7 10 0xad2f4bb2bc5b95a5e9e4819f24b4ad6389b2bd7a850b7968f3136b75ea443e51e4c55a7983b8bd37a6c7b5b893a7cc72f52d88a742bd5a16eaf5e84d95e5baf5224e885a5eb70c741c9e5b250b711e4d89f41c453a2bc4796e9115e2bd6ebd9c8ad135adc441ae1658ade5b17)))
(k 7 11 0x214958f69d2448895a0674ec44ad418ad3b848a149347c388c71147a5ab50f31e66b23d6a2134d2652524a8321292a6d3a11fa8c24b556c545b9264944b96f093589d31c569e6af25d0624a8ba128511592a124ca44429e65ba7536bd))))))))))
(br 118
(br 92
(br 137
(br 124
(br 90
(br 126
(k 6 8 0x9bc649bcc4989318caec20e6e0f665d2e634704b87b3bafe5e1098fa5c4f8bf4bd1ca798860a0c197313ba466f55)
(k 7 13 0x8f955515ea8d256808a929b1950a3e235331b0464ef2f2d9193387ad453515f19488a1cd6024bc8fc6c8da4449d445551b0998ab498a8aa888f318939eca5d35524fd330bb9fa372f49c2ec97418ee47a561dc3591eaaa5e5e93d46331120611e7b1ea8324c639391f40d1ac113745c4c57695bde3223caf2a24091b8087748a5d1acb))
(br 140
(k 6 11 0x44493d9449e22f514212ead5784ad4622a913a1f5221434bea29125e9d7a9374bd5e264b746d422bc9726e9165c544a92526f155692f2a4af22e97a46aa49d1728698bdd76fd)
(br 135
(k 6 8 0xa910124484a2aa1a6adc499154d87ac55094c854cd47ac24aac555b2f122515354b8ad54c6c94894a5eaf5268a5352f7a87d1564bd7e5109f7aa063b9948f87781a366ac1)
(br 125
(k 6 9 0x4f9762dd1b26aad446a29d11b9488d91b4bab66a88a4aa90912a2ad9b84dc6cb707a99d5148b2e8f1525e868aa9965251e4ac1)
(k 7 12 0x11b122ad15a48bf409f1faa9eac1202548245975516ef58488329a9109db0cae2a1d5453d582a1155978f726e97d4596257114be1247d3109f97a3e3391f84d55fa42451d273dd2a46bf57623e8d16ea107b4be225b81ee7f1156d5552132569fa88a0cbb4e8419f495a4e92a84a3c7c6591f32e6a404ad7acdc5b854954ad9b8990678f9968da3d5582bf)))))
(br 84
(br 136
(k 7 10 0x2ac26c5693f79a4c9e24d4e46c4bbccb714993a7e8f959a44fd2b8d92b4fd27798a724f2b47a7c08faec165622e9b15525e0a7da4ce32f25e938b51d4928ea891faa6a567e49d2b12a92cfc8fa7e93ad6964951f2072f4fdf60b57ecfe323cc3c9565fadca751c4b95d12f5538cbcb3c9e0a7b)
(br 128
(k 7 10 0x24e11f0397d147e9833528a9e8f3306520f70311e3cd4e4ba4caf9a9144f68e949357e92912ea38ad93cd5e65147e983359796c8d9fa4bea2508869ed5e25f4507ba287b9fcd63e2b4fd5ecdc9787525542244a725e4667e869ed5e4d53f8f97b4d)
(br 140
(k 6 9 0x1e75110511eb5569fa79a045465e9a8ad15ab715a8f0d62d47947bce929315a79a2a3d87b2b5022b4b726e7b48abc95a4a2127bcad0f5b8974dd273dde6a1)
(k 7 10 0x10f1518b8a17bc94a894214d509ec4ad423ba4e1e40d0548adc24d4e414f61ee8f4bc7b5db041ecee54515868a195bcc123051270f2922d6c2ad978a105bcad430515b0f8d89aabcbd09f918b597d24a492b94a85e67e8754148fa06bf27a47e8a4dd039aa349e93d82a858309))))
(br 94
(br 72
(k 7 11 0x1090fd3b9365bc144996e12d5bd4d36fb0979fa7995c7720b174d95e830f31dccb4f8f332d3632c7709e9b04f4d8ee7b5ba843d53220b0956882cd5e625b2726d9626c4b5967b5b84beab1112d25a959ac048a92a82cc5fa97)
(br 78
(k 7 10 0x8312f4192f0f6b787d440f70f5ba842dd430902feab2f2aafd418bf17e1dd2ecb14d4bd7e82ade5632c53a4e4b893b2d7efd4f88aa4f0527ebf05da8a4e5b9327ea5de731083829f651cf34b89710341d1c5452f2b97853c0c538a7418835fc9c418f632c7b7e8f5a8a5d3f11)
(k 7 11 0x262b70f65bc446596e1512dcf2ad98c544ae5ea98f36595a1ecad32c4087b50a6ea210197ab480b2c20b679793ef39a8a11ea89126414d67d1e68795a7921e569ed6f090f340896a7d2f888992047991b56896d9d3e6107b27d5a79989312133526a4dea72d80bf45b87ac3c799fa8184882c243589f7d92f4bbf62201ee5b354bbf602af)))
(br 79
(br 136
(k 7 13 0x13cbb25c2fc979696a7a891274b50fe31b060a106c1292b579c9c91897bd49b7d88f25e478fb4ed442ed3b2d8c88f09318c834e88360c14418b2f5938910657d9564196a4f2ab272ec8f88332cca1dccb48a5dfb1724e1e6a22ec2760b276096b0d16a45cfe29699a5f17263477e8bf0aab060a969664f03)
(br 140
(k 6 9 0x12f13a3dd275a92f1b32c4b9ee93bcc4552d4b8f52eca79f83bcbcad46c456cef387cd48484bd45ea42441bd5320bb469069d9286723dfa3d4829f69d0715092f093f59717)
(br 128
(k 7 9 0x6096b352627e8ad1eac13f66b47056ad498a6ac11f6fda3c0c3cd2f43e6a7eaec2072fa88cb3ce6a51cb3a8e25b678fcd5fa970994889acbd1b26af35a84b6cf357e8bf26224ccb9a9140ff2f9abd58327)
(br 132
(k 6 9 0x23697a3448de697d447aa624c53243e362fc976589fa1f677994712f8b905a39d44696b6714e2eecf0f60cd42be8e0bb3b94f052d497b391f48ca4c146095548cb62efd)
(k 7 11 0x93b2c8d9ee2b4f25dc544c8f31f6998aa4440cf332d7e1064d4b699206ad32df622aad3cc8ab2e0a9d20a7b90597a36b51ee49e063ecb5868cb4b50325a998a741c9e0ac11473dcee96a3e17f2712e5fd1d9625a82c9c29df682d1e06fd)))))
(br 129
(br 136
(k 6 9 0x5a92b2ed3a2ec60a0c5ba4eee691fa5b8b5274aac164e3ec93c168e7b12e3f55f24e7ea0c9712eb78285ba24ad7d87f25c3baec4ba0d7f2f)
(k 7 12 0x28f43153608fb4149aafd3b2526aa98ab25ca70eeb7a3bf44e84b96efd7d860a0e0b2f0774e8971dd6a2a29d928970fe408ee274b53daec5792e91658af25e1ee1e9d20a8787a9ecda1ed2a915b90f29c4788d418652d4f66d28e8790f5b9dd832909a96f0597c24a38b526ac125af5a18a8cd5fa0ef2d12e3bad4bf21e2d4c12bcb72ce9796bd65f01))
(br 134
(k 7 11 0x2bc3dd7657a85311025091a0eef35d91b0f546bcd2f09087adccb3cea2184a18490512e5fb2ca124632cb73ce0a779887dd447b88a7449e2246c1dc8f25e56cba98770cb98a03352628095588c9cf632d311970146ad429ea63ed0f1e50524eb53d9272ed1a20a7b1ea5296a828f346d743d89ac954346aeceec1)
(br 74
(k 7 11 0x16e88849b2cb732a7449d962a2ad2ec4bd0647c9e22b517640820eab2f88bf47e8b797a444c5968d897888cb3dc3cd427a8a14c596978a84d96e47bd4cb0f632d6ea1488a111e23c97196b750c648a91582cc45d87b4bc453a0d6a5a4c498f6bb06b3da5cae8f5a8a3c3ce029889723e23270cb2b526455274791b3cd114b98c9889780a356b2b)
(k 6 9 0x8cad45dc252525f111764887aa0d115aab43ed762ee12126bb11e59d2f2b5a84bcbc92a3522cb2a249ea64dd053ee5e24ea8c951ac111916b514955a2924b6336749576fd))))))))
(br 95
(br 134
(br 96
(k 7 13 0x3cc9e31879c7d525713e4e8a1c3cfe177470e64a57757045d5e0648d0f4ad769d4dd1a2749ba3446c144791f4ad3ea5549dc48d1f399e227c2a9ed52a721e5a8692360a27c99d447c8ee4fd0e4a26c31aeca995bdc879e640e56b70b7458809cc87a028b20cd22b4f64c49bc051a1eb530ad20d6a7ad0df20e6418f6430cba693a7a964418f139c7c65cd53f27)
(br 136
(k 7 11 0x11f23f2724640cf32de7e4655508b27cc3aa9664f5115d2ee7e12ef37b8554c71f93ad42dd278192b9992b7991f4cd230799988f9f9eef3a6895adc9186930c9f93a568fab44d93e6193f2b89715c7799bcd3aa91e651e661e73f9593f2669d8f84e9d44ad2e8327e4ef1)
(br 121
(k 7 13 0x2a3194c42367613b3bc666e466662349f918a8cdd5f55c50d1e57090989e52e7b89f206509ea8d84aec4b881c051a2124aea28112b4cd3ea18cad4948778c846ca5195085baf47727e629d29a1ee528484fc8d2b11a618b53dca49dc66a212b9bc244de568fd143dcfe02a913b8c82de7ea3a6ea913f81a764a0c64da74a8a8e9711e51ca6d5d3f3daa6560f2970ba5d5253daa427e6a92a763ef1)
(k 7 11 0x7f78a747b951405524c4a14e91f13b3729a9d93b2778a3c4c53a549511035a89a9dd3b31a1ab42b53a24a4ad0fa6aa49d50881aa60209da1c9d0128693a4b0f78adc7c8bb508bb98891d34bb8482b66e47d2e4adef1909998a03270ad98a028d5a919233272565da8420e4e18e2a5688d5d8f749c4cd5d4d9593f314e827d2f1f0834b93e22c830c72b0be418c69f4ec9de2cb))))
(br 129
(br 143
(k 7 11 0xcb3ccad27c831fa771e6a724e24f3112765bc53e539069d0a2c055a47aa41e33549d3e13e4699c7ea6aa19dd5611a3aa3c91a6a4091a93a7ca7399272867ea9d06c1101568f17992720235a35964c4f112da5c05fa97)
(k 7 9 0x1572dc5bcbc609552eeb590d354ec9c116fd888555fa2a28b5bc465e2b4c1444b787bec4688d2dde62a4fd18296ade2259cb74465e5564e494b52b445906c10e6b787c045a9821832d4061e4bd298aa12f5))
(br 124
(k 7 13 0x26b0f0c12d61ef51275dc6424efd3053e304a9569275d8f547ccb8a92747e223f493ab5010b796cac7d856c9dea65c56a6631f63ee2a2de1e3d511177190a9274c1568fd444c14fc7c5685ac64f547e230fa19cc4e8ee23ec18094311125a93b06870f1115a92760c7dea256f70675a92f1f65a0c232b52a55a0f125d6a4e9532b07b54c7c5a95278c9e2247dfa0fd8fa5d96c3)
(br 94
(k 7 11 0x9892b88c542dc2acd60226cb7247357ac245b91f6591f79a22f12227892f48c78c7df61379ac8c84c7e02fd10598a22111424f131a7c3f6623f6228489f78a0e3e424879864fc45ea4550f027e8ecb2de2b310cb3f62af107545839bf53e61c45f69d16e7889195a9f30c95a7e7b888ad2dc9291f9abce02a9)
(br 84
(k 7 11 0x11521f290c35386312ec395c443fc40c255a7e9093dde62b4f39d8b0ab47ea1ef38f92b2dc55c97849eef3508999ec538f6318f7998a791a7c29d5ac32462b58679cae23190f358c3bb063e08bab95a1373bd5d1f232468fbce7e15a60c8cc32129fbce5701)
(br 79
(k 7 11 0x1153c50906330df64da4f111361871193c04568f188897c259652551535153c5e62651132d762851f2b45d92e939e31123e7bbcd6a2648fab4f332c798c33cde3114ec648c9193b87e9e6f11e21e5fa27ef33f56a1e2f360c063e0994b9e7092468fa12c17a9093c5152328aa5d471e2609014bc7c80c9d9735)
(k 6 10 0x15a79c6501444bb05b9962ddf7518c8c32de229d2020eea8ab4f32a250a0acb8c89749e22b509d888b75093123298bdd1165c544c89d88897275e64144ec4596f1)))))))
(br 125
(br 123
(br 140
(k 7 12 0x2b48f14d11f3f152328a9205234b4985d9228f918a4a5a7acbc48a5acb1765692d48bf539a9c5c999159cc3416a992dd4227299106ad2ddea12a40952ad13a4a85f54adc2056a4e9528f49cac8b85320d5e2b4b77a9234cc9fa66ad246bb10648ce622c7)
(br 136
(k 6 8 0x1492a32510f1fa9fa4af44955d5865e20ca93f497a6d3f17152304a92c898c6cb38a94fccd370d06528683349434cca18652f91f23286834f986c7)
(k 7 14 0xf563a2e95c14829ea2364a95c3454d0f5e91b1324d9eb156392f2b20a132c9348dccf5a8a34978a9aedfb498b8b732cc1869152a51b2a24d8a146a644e952509533189d244a949adc508a949b06572922a46ca3a77156389914249b04ad32c9b2de2e2dc5691b4d96e9323630536a132e1b31)))
(br 130
(br 136
(k 7 11 0x3f4b71fa5496f650c79991525c99aa6562b45bcae067b09d2d4c738891305361ec95c6d52525fa9f13927319116fd186a953848ce4fd1863d91ea963cfc3f52b40d2e25656c0d6f2f2562731925afd4f84dd141c5025e9534b0fdaa95ab0c0e5f17)
(k 7 11 0x2a5031032a646c708d5bc5c32e368ba570d18e51d376585e93763d8449606917e8911228d4bd6e43420d5e81b1d83290a1c0c8aaf55a51d3745d9640cc745c4d98f0d6091717b1522a8ba5f035b85ecdc5ea07237ecc49c92b31e3622d2b2de5e13e45ce4fd142a91397ab1e7e19657ce49cbf62f190af2331b32d6a26e930a1abe72a2ab4a2add52256a913f91b1c5396e63c35822de5b01))
(br 151
(br 139
(k 7 13 0x284bb16a609fa2dc8f789145463298a2223de218c18cce831fcba28b113ca7446c31a74c12e9551fb35514f2712228cbd4659ea3d4b23d5364b4f516e4e632cb31896be4878a92d4c1959252d4f5488a95dca4fd1ea2744c95ab53f4ca958af26523191255b89126632465faf149d4c3896e5d8244c645adc122f1446aafd07178cd5120e25464b110e3315686096f2d4a5eb03)
(k 7 12 0xff2b88aec2b47cbd61e3f63e50cfd2a6229f26c7ca360c14d95e1f371f2789522b5fa28a96cd481bf6024d52b3e6364d4f5202ad8783e53a65254f51f29b0e256aa481bf62259cc32a412a45ce551b3caca9859d5378cd4498c63993341ad4a8a5af52e92af98ca5c465112028ca2293549014ac3c5270f4457a0cb3d6324ce22630a93c6328889587a4df224a7a9ec8b126458ad4e9554acad3cc4606b7))
(br 74
(br 179
(k 7 11 0x3c49287a95e91123579eb518c9194948ca3f3980ab48a92b8c92b2032da6919404a3bc64a465179cadc5462a78b2c26e2a19e2e15a678091f23f178cbf432e2e1269d3c51913efd33841ab48f9ec40d1747dfacb4b84594c4e515569fa8330ca19334d9527ea7e30e3e7b63811c8b26c5318d3b3345d6f11)
(k 7 11 0x236818c388b1d0f047b0d8f1f22281a36238b72f8fd8fd1c4fd2681aa71711747e2a508a14647923e63ad622f51318d95246e5a4c4914067246de245dfb3726e2d44663ead23efd33892a3e8a88fb1e32ad081986c78fbf44b87e9521e49d4dc7d8f113d82b5fa8cc7d37091445fa24c838cc5d9617c4ae8e9ba2e631e24dd5243d2b4ea4d6f4b))
(k 7 10 0x45d192326722a2a4c78c9ec8ca1f4318e50e064ad29879394a62ec10bd8aa328b9264e606b7206233398bb2c81a7e2f66e8c8bd31d038f85b9124dbc4418a949c662efd23e1193f4f71f6388c9fa54a9e7e31cad0fe6714e63a8e7b0f687926b7958b70b796a24ad02268e7b5bcae0619ccb2dc958ce65a7e2f11)))))
(br 101
(br 130
(br 134
(k 7 10 0x1dcbd09accd2e49d072b24693c44408ad98a0225cd24ac7fc644bc9cf63dc45c9d862733124f0146ad48b823a7e4e26c98a728d7b826d5a22c835293b4313b351762ec5dcce628088bcd5379ca34eec123613f1b48cee25e5646c4bcae6e25c9f05f23d3a4f89f29a594bcae4ef1)
(k 7 11 0x1235d9e277101b3a5d470f130603271194b89d454c126af1a3878a74c11e23725e4e1431522a9d08f28632b514349d3af14acac4e9396082b5368127c5ba4f117a850a72b508327d1efd262508a10bb50cbd024c447a04a14fc2633172622bde249c8d608fd2869ab045ba4ef14e909272c17ac0c849fa7887d808a1a4f114953abd))
(br 123
(k 7 10 0x8a9e6424c195c342edf27acb422a8d49e1ab5115479534bd4220c54d6b31256a18b9334aca99171525684a74408ee49d7650c4992f530df4d959334ade6b586895c54255fa4ae2a910913b9025d8bb23c9795ad5f319)
(br 74
(br 120
(k 6 10 0x45493c4493c0c13efd9a8b52bc977c89f26cb52229d25e5627cb513e9d2bc5852b4f51a9781c7c49c9bbfe564ddf31911b4ac77a3825e569d939393cc8d9e69ccac25e57674f66f0d)
(k 7 10 0x3f5f27a917223030b748be5432d1fa24afd4694240d0d206fd9884d9fa9788c8c4a60625d177e825d5afd7c9117a83d5065d95b2704bab6628d86ad47aa2e27228697177f879ad49d868a125c2be961072b2b52e25b175dad44dd4247d3748c55f212f1f0832451e2bc9d25c918fc5dfb19))
(br 151
(k 7 11 0x12f014244252f190ee4652ef123212f234648ca3ef180cd42d63212e418834f8f527295976b540c66131721280896c052e11f9ac05e2bd24e5ba3e25e027a829535809ea979188d4d5275a89396f2547de30309b2dc809ea979688d25c4bc563215e07181cd52f1f465e247c8b856a5e3e8d26e1772d22caf8b9014ac6b4bc656af9)
(br 60
(k 7 13 0x10920284a3249d1f78cd40a9a0673195a88ca7e1227c5ac65fa7ac5c2229f78af41fb2325c51d354fbc63f030752963248d820f68f0ee9315a8d5a84d9274f9547578c3412f018f9193d4284fd8ca7e2e1fa9f25cf55e84bc8c4692ef50f14f898a02fd4bc7e074b)
(k 7 10 0x12317122435828d092c0cbd22e84be52226ef924f0360a844653e5e8a53688cc5d033e5fa2f4f94d4f548a5c47df25e846a4f0323ef92f542103a392f1f1019aa0686c9d3ef126e8fa4e23553103093d62e25d1f45c45c9e06b5))))))
(br 122
(br 143
(k 7 11 0x1e688a4488ad4435035ab049692d3e5361f28b92e9b508f925b011f30946840e024b5f28d5a8974d484c5c9c90956b1c4065a8abe6332f135809017990d26b016092725c8cc5c1b632c724ebd436227912d8192d7c85c49fce56a48ab425e1af38c89b1e7194b440c3398e4bcae72b58081ecf29b10d16ac79cc662295)
(br 149
(br 96
(k 6 9 0x2ca1a790f2888b7849f27ba844f4f793ad49398e2dc97aaf3584863a6cb709323c4fa0e9b278888329c4790d4d847a04afc3506ad0b220ca1a6d0286a9493ad67305)
(br 136
(k 6 9 0xc324e8312a97a5d3b190f248cc350c3c3b98e5396e4b90627c1552e7b2de130518e4fc1ee9697d4486ce6320be53d2c3d91e23d0d9cc164eb5)
(k 7 12 0x232a190979ad4848254f98cab44e63284bccd64149784a903398294d7bc651e9110d42486bcd6a3e486ade1e1ee832127c96e799ad0d1258ba5e4bdee8f8cd44829f2275158c9321368cc25e6212255f29d1f284a456ea105691f391e612b233cc83479431943d2243c56847ce5e7195a8f30979aa1e31c978ccbe1301)))
(k 7 11 0x2129cc150f2224e4b74441070d9cb060b27232978869dcf7918b73dcbd43496a5ef987882a1b232068a90691cbc446463ccc718f2f8c84e93960c360b2711986bdd1f431228088b909508f980cbd3231c3dea30d2462f48f97c244565ef908363c055a4050512317095415370f5b90916a82a12c72470d799170839cc3497be58337)))
(br 128
(br 130
(br 149
(k 7 12 0x4d91f112dc2549720e2226c835e84fa3cb796a449c8afa4e4e4b88f23519434a17988da355a0f616d1e23cc72788ad428b1b3591b3ccb7869372375f478a68bb1b5154212f395e857cf257d2f3988aa43b87729d274f87f2dc91a6c93a0d8e1e48d15f9cc44a154b048da5a0bb0d152a11224593654af5e611b0d2a493a1a54a849aa4e63cb582f1)
(k 7 10 0xaba22116531cd4f3f54857adc8895ea7182578a923687bc69a7786853aa57b4315e24639926a79f8ad2a45491646ceef10a5235163c4eec108d608f192a460c69b8dabe1a28aaec6caf4b58e0af9caa45bbc57b37))
(br 74
(br 155
(k 7 11 0x2f44be364c8959e56f2d11f9c91f4688f47e3211979d7542a925e4bd324e4772369312f41abd5a4fca118e9379ad425ec74c8297353baa49b2369731de631d0d5bbc448d8e4fe3625caf25a771533f31e3efd)
(br 143
(k 7 11 0x9b1370f08325e569f98f1918e4b9332d21e4684bd363213f46ceea1236baa911b3cd392b64e54854c4431d26464ee57ce48a2728d11ea9b1ad44d8af0ee41a5c3ba3c8af10c64f8ee969e22d4af2a67e19c55d6a7706b20e8e4b696978184d995231863dad461a5c23d3e2b58697a0d8efd)
(k 6 11 0x3fd2f0ee5bc3c46de231c639de4625e7fd36328f21e4463220c97264285226392e8f12eb79690f11a23d2f191e625d234796ea1548931e6a12228c8a191a3c23cad229dd6a3cc9792f22a3de32b)))
(br 60
(br 151
(k 6 9 0x12315a973c4a98fcd49b891ab63ec7091ab63f0316a40cda294ad232b540878c7d039a86b23ca11e73b40c3b98e2b52f1f445532b)
(k 7 11 0x26a3c61a81d0c46d233cc8f20e7e2b491b04f314e2d4f71b86cdc5aa4e5d92e305e248cf143e063c52343d3e2dc9193b2953587b0487ab51154cac5490314e54cad6a222a748c54c7c8fc0dfa13e639525acac446564ad5281c3c4d91a3f49b6388d818a2cad531f6088ca46c712357cd45acac95c0c8184fad54d2074554c7d5a31d030a18c8a988cade74b))
(br 53
(k 7 11 0x1037896a152a111b5ebc69b43182548a54ba46246a951d275a82352e5abcc93b05e32b091cfe328d878c6d7a7c82854ac116e79854a3582f123679ad61b370a120e321095092e4456b2309754c648da32f195935256639f319165799f31b9b8c725c2d58e5152ea912e7e8f154c0c96be4304a9468fd1fb2d4b891ce5454b56a15226d8f6378cd63f2f)
(k 6 9 0x26a7ca6c234a1878a98c8a920c9b18e54a3de231c91a3d6b2b1525a856906b5638b50f1b1a5b354bc7c23cb2a86562a447e6a975e8a2aa441b0449ad5f24b51f20c8fbc44991f4192d47ad58f37)))))
(br 130
(br 96
(k 7 10 0x252a124f1109f5096e7b84fbdd3626ca51369d20657ab54e2373923691c45311763893b293bd0c79906aea523cde22b45691aaf9ccdc0ee9d1062ecee8d50a0608d5497757046d5cee539070394838ad44d4ee41a341de1e41abf039c87927f2328e5b13693a0e232b)
(k 7 11 0x2b4f35a879ad4af9cc645a899bce32a115a5b841c0de69c92b207435acc417681a4e79a1a569c893a469c88f26d4550957430afce4b651d394bcad5209f3ce86a723254a4e57c8ba4e8315f8da5e732b5ac4449c919dc9c87b79cdd1e2dc8dbcc1c5e65b9dc8893779a254e50d1710f5b91b79cdd361431b13e61927107473dc4425cf24593a11a97a38779fbce56f1))
(br 123
(k 7 9 0x1e4b5a8a621065aa4d822dcf316ac150cac2862a284834784696b571e6a195c6449936419254e51e1ff1915223d6b5116b31568a92d5e6234ab2842b5562b49da0d1a50c941dc8355942a525693ad58337)
(br 74
(k 7 12 0x10f11fa6c6450cdc8c8b73cd4225cab48e22a921e4c5118c8f32dc7991e5bcac2dde71950a7425659e6f315688ca85e646622b513a176799dd274789d2642229d8ca7a8f09d3b87726d2ef38f89913af30c725c8a4944bc453a8f958959372515e4dace992dc4ed234d4ee8ca564d92b2324d9eeb29ebce6ef1)
(br 53
(k 6 8 0x5dc645092388aa429646c111a1e67d16e7989f60a34aa444f32dceaf113e27de247e22425314455a4ac46c7d3749d824dc46a32a725de6b5)
(k 7 12 0x14f432232b09b60c7c50d2b47d5a889434ad1f79c641e6a74aea22dd420779cc7ca760c3c2856e11b48cee5e9f3514c55a17a3bd44a14c5e61395296af360cdc43e368ba4e48cf351d2743e8643c8323691bce6e44409f4693a552d4a53bb042853b2f66ef39589b20c4fa4a88a3c9930420d2e1c48d5384fcd4ee1dc974dbce3ef1)))))))))))
(br 96
(br 95
(br 134
(br 84
(br 82
(k 5 6 0x34bc49ba341e32544d767d2023488f8e9051e53e59)
(br 66
(k 7 11 0x15711317d42bb14ef321e5d93e53549798f3a28a2873a4bce3b210a73dca2d1df64cc9f1a60b1111a44d3750c2440ed21a69249d2b26eb0c74b24cd1f0f631cad274f895a9c3d93f4979bc4ab90528652515278882aa127b27c39c74723cc15a739bd5d1a23479bc5322b4d301)
(k 6 11 0x5d9f47c9094051a3e484a34e67985934846c05090a6399e6f112546c863e5a5213c478a13358181ee8aad1e6929f6225513e2851a11aa12b4d305)))
(br 91
(k 6 12 0x6340c3d6869588b4fe064fd47898a1034a9d164cad447a949b9e2852cc741eaf92c8a1aa66342943293270d32578890a527729282a2e070f039a15161cd133b84c50a46a2e07010eef3)
(br 147
(k 7 10 0x11d146419a450e528d04729cf61470f3492946a04256a132d3a404cb21cc64051a8b19698a021648588885484f140442c45124c48894580a6240c8378955322d4a54d4448f134a16929f11a5a8ad15a2cad4d2494b55091355ca4d0c53a3a56cddeaf9)
(br 70
(k 7 11 0x7c8f94ea4225284a1479a3e659cc9d996bba392532c5d8e7010bb929969dab9dc458cb4f8ad47ccb398ad2129f428771f27fb2d7612ba8bcc94d0c2ee4a6593580d5e06871163ccad2b83c93284a143e6862b4a179d74ef370732ec833ccee485294250a1dc42a7d420ef293e596f7)
(k 7 11 0x851f2ad28c94a1222529a9a3a3d5f29d1134ac55cb285848853c903449f29f042c76464394314287878f911d558949e290d0d4a77a388510a79a8441a94529027cab66e08352d7456942857b9fc79819692287212ca14f18782c9e2a52ee5643c4ad0f40a9d160ca789429d7c895c24999e455de22af3550e1e19490a1250e1ea7a390914387a67497ba153e9b)))))
(br 124
(br 122
(k 6 10 0x7347c26c5ba8c4bd439ba0e965dc3c5385da768e4bd6e1842dd325093e6f1313a9289d90a6a24b3f4bd6f030992056a23d5a40d132265d8c70f4e845a744f8faab23d4327)
(k 7 11 0x10310f31a06fb0ca51c51e9675a28b75ac4c23e2748f819973511f32e6f558988196b1d485f6ad14349e222dc5095acb818a3a7efb09f8f8f73e87baac8fa755a13b4750d2e27250a154896c7c4deaf1d2ae65d143b9973523e1ac5581c951a4940738f9dccb4691f3556821d43271424cadc56a356b01))
(br 129
(br 128
(k 7 11 0x54cbd3f2dc4d646495358fd5c9faae89a4f53157928a33285ba9c39aa50a28436a64a75a88fbf4495fa55e4e6d2a54b2923e4fd6e3f4b753852a4a889944fa9e4eab054d5cb70850c68fab94e5cd6f3f8e9254d61e16a52bf443a7ea4a6aa98f85496a13f5942949529c48fa1e4ef1)
(k 7 10 0x24294a34fd3fc8eaa67f9e32703aa9ca1788f32b5021fb251faf14fc7c2b57641a5252d0f1473f539292ad6e555311314faac98d4c4f61e2ec83aaca64f131e22870f47d5643ca927efd53845c3d6efb26a4bd6e938a728697adc5594950ea72790a12f5))
(br 84
(k 7 12 0x18e1f2521f290ff415425690592c849e92b4864a29cf74cd232242ac9f428ab3aa869311169429258f8aaa0a4164a89149a2ab62211e55a1453a424a5ef2513f88c1543132ce7d9673ee7613779bfd421dc9f8f89bc8d130f1b3884c8d1347a143c53e2ac469ccef1f9a8476761ce3f6d167284b3a3e463c48d28e3f57051a861e938a38f9f6899ec3ece6a79f9233cc9195749cc68f2ae79bc65701)
(k 7 12 0xa116e3fe3a87bec3987326439a9c919fea12ad0b0105098c9b0e6b74289993bd482a2226e122ec9b2a72780879c0420e032778850bdcf51f68f9497ac3d05101969478f9968d0a73dce651cf755a6c8f93afd1968fa020f22cd24997ac9e420f747ccb98a131315744d1f197274791f55842acf2f49d0f1331f78c0443d013c9134053248d1384bd66a9f)))))
(br 101
(br 120
(k 7 11 0xbd040a8d1250c0c52c46cf60649d429f07ec7d2f81bec82843a341494fc7d12fd10727818a30a321c9ba1a85f325105939230cb27246195471f9a83bcbc3f47151885234fd4fc7c4393d538891954727818a142410a9f3b9055381a5430595c6c1c5464f9371f5ec049188d26e3e938409f2711068726a9f139a1a6b4714241cdc1a4795394207134a153f279e826e6e29c9f93ce60b0d)
(br 125
(k 7 13 0x113475394351b4fd1d3721a7ca2613d864751b484e681a9cf714713956cdcf7868af284a3a6ead7c9fc284ad8b894d1c508ca56c5e06484f70829dcf7418a39dd77290af419764f88556ce61a27caf2843b8a3c353ead7ca344044fa244de42ad5e85393e8913b4f642ad8b89ec5c4c53a20aa794d1e06fd)
(br 130
(br 134
(k 7 12 0x7bc845393627c4f8ee8d56cc43d53e27d061352148e41a7d5b2710329c215364e94a2ed1a77a38f39b92b7b8bb0ca8393ca4518a3204715a841a6c49ebe41a7d0a1868327c3c89f30d07271064fa6d4a1363d92745d3e7911749cd2835684f9c45ccee4f89f34ab51b39)
(k 7 13 0xbd27c8197a4fcc42066284ab44c52993a2e4c5094a6064c5094a57aa10839c9214a54224f112da49d474deb32113e9984eaf5073110640c9f46ce5132514a25e4de4ebd40d173993112750e4227e563dc23c9ea69bce49ac2502106594e84fc5c9ca2e4e64f0347bd41ce8e59dfe0caa59389ac9c4e6be90c6d3e0ca50c9c2868e0fe43a864f1b053a2586294a134bfd7b01))
(br 90
(k 7 12 0x3dd0915afd22284bd47e888c9d42445097a93523efd23e89a7a294ca7fa372780af4849317f94b2f4a194893a84ad8992724e28ca75e8ef29809eb0313756856a36027abe4388772b51a28c56a1c80a3ca7939090f9569e7132ba2350a93bde6f0d)
(k 7 12 0x56c5d2112551a42ff2524e48bca64b0314a46d3e28d2981c043fd5a13e3bc04514cb214c8f320ca528cbb94c3440e3e7f89f2027faf47fbe47fc0d0e8b91707fa1e02bd1fe94c0e4e2f503206ff13e424ff5e8bd27e1a81a1c2161aa745c155594cabd8088586c9e460f390c3486a12bd0ad3294342be66ea1)))))
(br 122
(br 77
(br 130
(k 7 10 0x31cbd13a63c848b98e10b318687b98f5952cbb909e41569f4292112fa2aa74b5ea241068123c91a1eab4f8815e93743c29e1e54e6e41cae1a4ac9bbed8f3908314f5325ec79588ba1f531432f9b850af455a7e2709)
(br 125
(k 7 10 0x56cbca8bdc7bc340a73cc74f786ce408397d157a4be2e44d17266f78687b1491e666f763c44a190f18e87d0e3a091a7e8627cc799bde225acb78b92d28418e1e651027997c849ba3e4451f43d173c8a9a870f0bb5bc5e4213d5344418d3b0f9789f23aa392187a148baec409568693e26f9)
(br 135
(k 7 10 0xa1a5e83a5af42de9642be48f8f93e9094e4f99b842a7321286f93ca04958852ee424be12214a1aedf29d11350d3e1374e5435693df2ab26e5a5492ee860a23294d50a14bb8492b257437c92128cf7286ab28690a3e959e6730d)
(k 6 8 0x11722e5e884af53a4c5214261b2324225e4ec257a484a69e7098684f45ca294d84a4286c4df33709bd0e423e5218f8b71f2798b8569118ec344b50a9f3e6261392731d86cddeeab))))
(br 83
(k 7 10 0x9c9e4849f337139aa8ab434f30f11380a42484f24ae7243d172af3f44c8f84c145aa1e828819e4b516a3cc3c3c8f61e53e18e8334c167244c8990d3cc3df22269f22298af482a023ce421569f31e228924248556990813c8819e5564356a21a812f44348f3c9569f82ce4ab270a3ce5f643cf31397dc0cee414fb459370d244ad444c1481bed7a4851343c89bedf2b7)
(br 80
(k 7 10 0x10113e274d3211379097186be44f9375e8fb4de1a13f2113abd0859093110a5dc86d30d13786be6867f113908ab8885ecdc5591f13b490d23d324351f13d0be23d161f131573726e8f7cc9c95a624dd0f909138488f10f28eab3bc4c25e7790bee063cd0921286a6f1311249bed7a274908d6fb12b49e1a0be3b977474e93755c4c35a3df2b7)
(br 90
(k 5 7 0x204a491f9ca7cc73e49888fa4a722574923f394f88f63886a0d4b4ddf327)
(k 7 11 0x51c34424f94e8b4d0d090a4aa32789be44f9467bce61a832261027f4790d11e8689f23d8f2b17a23e129ccdc869375e9473dd2711f394fd0d07052724bdf227c8f3c8890f74fce4c718ef910d4f91e639e686fb063ce4f97da6e27d0326ef90f243503829dcc7a183c91f370f31f07b3b93e7cc4e6a1056391f4f91f227377ca0c9b89f82a3e4eab)))))
(br 125
(br 86
(br 124
(k 6 12 0x4e447cf44f5214ac63c7e7297d7c86a2690889a34a1272ac9e63b4309bc767a2a643650a8a363a444cb552a24dd019cad44de722349ba5e9b90a264dd030c74de426b14ea3c4e8725)
(br 84
(k 7 12 0x86a9d2521a2764aa115e3c9452bc47d2f4dd1a3cc74ee0e73d0e7455398f0111e4053e27cea43434c050a40c80a6eaf20269828639ef2540492a3a5798e24e3f3746ce4a290d31c88a3f454f905215363dc24c9d349dd4245cf723a1ed5e7707b57b1d1b21)
(br 156
(k 6 10 0x11e46846a16864dc343f88ba1a92a151f469368120a3de862bc8bc0d1f46853883495ef2128f0d24b174da7c828f71453cc8686434a1c8505468a52a30549536c7)
(k 7 9 0x2ce9b99c349bc04869037e81dd430d4dcc44c5fa2629bd95372110118f1117a81c868618f034048197a63c4492a0b217ea2498a02444b2214ab2228f9ce4240511111a19fa29442c14794d93b46c858e18f0148446cc780863a147390a6c638ca13f313cbf57b59))))
(br 80
(br 91
(k 7 11 0x7891342c7444d0b0143c4a61ebb0f6359013b90522e95c94a61ee9d4140f749449d4444fa853189d414446929e8f7929d526a90892453621a89244f6494879ec2532b4e9e32f49af4809761455dc364a21a7707d244ee0dc4f4d98d0a4bd1324d6af923a878989dc8f978b52ac2d4f6a70b53d8a5559de8e0bb94cbe0b03)
(br 84
(k 7 13 0x25f454944f6230515644692808ab4a51147446e1e4de3a47cf44de422234589c34a2c050a236274aba3c4c6b9284ec4495c84514d301829dc4dd3f24a82c0cf6499251fe4ec148561a9c4a4a4a7b11429294f60a4fd114844f93a2ec9f47d0c235261f55647d464af7)
(br 77
(k 7 11 0x9f21a13abd0bb89c364a2ee0a0ca4ec84bd11b44d059b91b4168f0d11b5154b92be6da48427af4266bb5768e4166f0d04f928ab42be686770bba8a8ea191152451d5f4293388c3455c853e2eca4a757af7)
(k 7 10 0x92a62bd4349da072112b538529e4693b90d7bd2422cbb868a3a9e062eca75eca446d3e86a4a1867710aa7a2be40b229499429de1a1e243686774f8777c9fc80865909434490d1563dd77214c88ba2c909438184297743869de5228745495f28d))))
(br 130
(k 6 9 0x13f94a0c94a729fc0c8191740e721fa5b88939485033f64a444a5af47e96f0398a245b95226ca94f93922290a729b41c34214895e8c710a44af5362f56e0e6852f4499bd5301)
(br 137
(k 6 10 0x27c3f506bd3e42253e869f220d7a2256a4f17a485110f3014f9f246d4717a4de1a7cc044a61a7cc3d3628e80a1ef921ebd5ba1494a621964a24ca39ed6e4fd477ec0c80a4aa9)
(br 144
(k 6 10 0x9b4294a38c3452c045496e7e8851d52527a2423a852961a26e02510759e89ea149589f40e7a4da9602073548935b9653fd0f4da145253638a961a790b2a14a1a6c92a02fd4189b3f4e62de0665)
(k 7 11 0xb726c5b9fa894949591f2f48fc0dfa5b93621461d152554c050d1394a489819f210f78a14a54d96e1e294c0dfa1d4515542a90a3abc5520fd819115ea244fd0f81888a1e857c839a147554c0481842a4d6e12639a1552143a2a3624e1e85272a54dc34f33d))))))
(br 83
(br 130
(k 7 12 0x429ecc30854d9a454c34d0e1a214f195a2c2168627290c6d2b44c4350a78c3d360caa123678a42869a51116a3c9121948342a225593a7c95834cae4e4dd36c70f1508a513e852c8831168514220d0b2714342a6cd2263392152710a9399461bfc7fa4e5649ccc66e7344af43a8f2214de5084f8ea7908f959bcaa4a4932bd112265b286959bc94a56a1a284291e791bc36a84d2a9)
(br 120
(k 7 13 0x11b40c4d9532b0a995cfc4f97a54c9c5e87554cdc50e3a2ca8eb1c549fb038f89a9b4c726a9f23aa9958525527521a3b93e2af2b50d1b54a167a791525e854cae06434a1a56bd07752e3e49c93a9687cd4a995c0cf62a48f93d8da46bd24e2a63f03b284aceaa92f5861e691cd42af4781986919e72b4fa1c5aa86459522462664e6547d7aa3)
(br 90
(k 6 11 0x8d9ed0327cf913e7ca070f1fa3889f2068694348d1b4fa1e1e474770f6bd9bcf45e98e287032f4c73889f2f449b1dfb4b2064597aa30ab43c939b6061127b5e9f23f50349d3f13)
(k 7 10 0x9ec9c3a90aa90bd10a8b9396e1d48554cdc2b4a5286852866e10a529c49b1278691f49d1b7c8a5c7d8f373c8f927d0389aac4a4ff5e8ab21a7c93e799c8509569f0da28caa28d42bd9386528627e26ab28426ea67c87cd0c3e6871b4582ac353e79428508ca712dc5283d9e4a32a9131556f0d226a19135baae0610d3fcab3508b2ba147f8a313ec32bd14514ea42a85530f))))
(br 155
(k 7 12 0x234ab10aa1226b50af9cc1421e8552c82ce536559e40f2854d91e558855091d5a85ad0c3c9565acd4eef907c995360d3594e60a50af41ec932f53647857d160a24c44cc33babc8f468af24c415217fa6c4990e34a3d42a90f22bc97a3d6a15e5ece447aa60ac7)
(br 130
(k 6 9 0xacc4c9ccac9093949e1a24f0d8988511f274e6569f106bd13641b1c0ee63cad132be8f34897a4f134ae8aa9)
(k 7 13 0x44c49d3e3f4a93b87ca7c3e53e8323c9b63c7c26e8e10e8f26eae44e4e136875e81a50e8f10e47a85522a4bd4fd1f11e8fc34ff11f3caac2a4424ca9b869574725643935434f3573b88f91eb563c8c9a842c9d3586821c7ca8d7a51ca1c9d3f0d4187ca1a2a65610b0d4fa1d3650c4dc7c50d36ff23e26cf247c9b28b43908a2d34a1cd6270d11f3caacef0f))))))))
(br 94
(br 101
(br 120
(br 128
(k 6 9 0xa712f30e5234897a6e12a325627cee16f2f47d369124e9688d9d48da4f05348b524e1a6370594a12a10194bf4f9566a1fc9b0cab74282b90e3b9c497add6a99)
(k 7 11 0x26a4b97e9f09f9aa8c7ca6c819f240e6a07927e7b03938f94d8f927dfa951223e5464b91140e4e274974da842fc88cf52a20648976b750bec8d92b256a713e4e9dce22468da7c91a36a30799887734a74fe46d6e48c830fe275372b1091e656f39b8a30f61e53f350694e92e9b8f8418791549d51d3e6513a45a724c8a726220d2e9f3ccac22d533c9061e499958a98aa794fafe4f0d))
(br 124
(k 6 8 0x1558dc045b89b2ddfe2b4b722a919ba84969fa4851526d421429b13789adcfd4bafc979222b43c942bb0937fa456efb1ea4c57680833cc48dc05123d5223fca2a5a6550898a25fab5)
(br 128
(k 7 11 0xfb41637214b48dbf43f64696c242a84b9548b4257e7d82a92f5ba5e5a9911b414d2528b784a848d92923f1b96890bfd424a51b3fdf6911063b8774b90d045afe4e5bca5095091349c54e4e16ea59691684ca484bfc828411aea71b448f52fca8a3646c8b939c44b51b97add32b5)
(k 7 12 0x1f67925e49d87291f71b16b0d16e2fd2b9392b439224d95951491bb89b13683136bb2448da0b2b978f717e95c9d869d0b75a8b52757e7d85fa4b0317e2456af51762b4bb5bbee5e1f67aa753e9921a7a9365ba5a4349b1e6b75f8f55a8ad3d47aad5224150d3fcf722682a2b370ca4de1a25697369224ad0d4ea6c2ecf34e8f386add4309))))
(br 95
(br 128
(br 84
(k 6 9 0x24a6929410af1414d2214f32dca352cfc878b73f440cbdf6868854950534a2c9aa224164213f90bcde2550fd2532f5a92f3cde309)
(k 7 10 0x2dcf3222798ff2656f2d13226d35798a15bc242a8995b9514851f79bc421245cdcca1071f7884a4d32d26b0944bf421247dfb293fd0d4c909508ff43c90cbc59e427ec9c7ec7de2a30e23c4714c88b4fd0d88889265e621c4592d424e68912f45a656e4b531445091f68fca4848fb47d099493f78a65fab5))
(br 120
(k 6 8 0x1294be1eb722afd2922d49f30d431107b958a98f895a86a70792a4f749938a1c9c1668650e430f5b82666f210f2216124c87b4dd532b1360d24fcf73754c7de70d)
(br 124
(k 6 9 0x3f45ba745bad43f96e7e8f5434869ea834e8fd2dd6a2547d21ef543546992225690344d6e435464441ee1eb75a90f21eb74ea84568ad92892a848fa5693c461aa9)
(br 132
(k 6 9 0x5bcc4ad1465b8a35689b1369d79a845b851c4c9b2dd42f521e1465ad44b726e9b12b48ea221642a927691861a5ca99ba85e70d)
(k 7 14 0x2b43fd5a3fde6a109f43e4a204ff56bec5b8a2a0b431ef25569692469b9e5052241d4d2a179c343ecf54a50d3c894a1b2710d3dadd6a26c22ce2c34e87aca50d0f51eaa31eab594925106f54ecbc49dea5549b86a7d322b4f327d292743d9864943c8a79fab4e61c4a14ebec55505569e60aa7bab4f36181f5139fa8f2547c44cfba3ccd2b0a79f89928e8f23132518f7274fc355311)))))
(br 122
(br 80
(k 7 10 0x2dd371e651a0443622799e4949f31524479861ca494a1b278890d1f3295bad428cf389a6e2ed0d12e814dd365bc247c826f21879373ec26e430fa18fb92be56e26de626c4d9f689adc95893c4e0a8789b7d9ec5b8b77da1ef930e229d)
(k 6 9 0x14e4d93b0f0914dbecb520a44cf218f054194e1230f0b73ce6e89c1537092122122b523378789c8c74da460a3cc9badd6b01084a64914d8909e50d568790914ca6c2253a48addf64456af9))
(br 125
(br 86
(k 7 12 0x4566e92da50506191f499364f25e36a1236565454d6869788526b439e9e44892113f15098a7c4ba372faabf53204f94e713c9cc39c6c14f3f27cc3a2c3453a4ac754c44415222dd124c85798e46d2e89121544ca997e905236a154c044292216e790b726f432271baaa462a2371549552f9)
(br 80
(k 7 12 0x7ba448b13a9b09ba390d3c49d26c4eb0d0e2d50d27a86c4d014b887d147d538917baa45d936991e221e3ac34f154887c45013c56a12534c3d3a274f1489110914ebe446c9d889e27cc3c5a92301498f11e29125649513879229d4d85312f2fa4c9b0f913b2f499dd76b7)
(k 7 11 0xb73f47e8f23f53a9f24a21a9ec3cfd2dd122072b43cc313d2a32b8696a9f88aa4428854c83ca74e20fb11549032430f5bbe427f2b0f2a382caa50a4c8c338c6cb78689b137112dc247314fbf52af108da6d0a5b96a78911116b725289a4210af12d67b1b54831cca46d2178a64494d2a923e89a428da25fb01)))
(br 83
(k 7 13 0x3f4a904b8cb2142a12555530f12554a84428850e2551a495a26a89f41165d7994656a5c46cdaa154c1410eb75083391639adc8da3e4aa26fd4491b08b3895451a270954ad447d36548711464ca6c50d53428d69092982946a98d89912a5a946711329b26a90aa5e643c4a5531b27b2715245cdd6e46c2a50e194b525d2a51c7dfaf1)
(k 6 12 0x3ea3e912a424e4d96f39489fa5119447dfa3f5320a53f4d73744c7ec7d2254854c351f87a5c26e3691a6e84952a109b28463a0c891361cc61bfcc741ce5222369b2371325689a5d5305))))))
(br 101
(br 124
(br 140
(br 123
(k 6 12 0x154bb2b51d1760875da54c331237110fd30a22890436c2979592f4ac4b4097959569b514a95b315da0410247cbd761a5159587fd2cb4cde3aa125e8da6e1fe40ab662106bba19422ed1e91)
(k 7 11 0x575158d9e28708b0e7537d91b89a5c4b5124794d8d89178adc86a3678848c548da5c8dbc65621cc71f2869d8abced7e21cb7a5bfc898a13c6562363ca84978afa5a269156cdc26e91204a1a589ba4c4c9025094b48d4c205eaa396881244a10a1a59e424d0247c4c23d0d7a8919ba566717))
(br 126
(k 5 10 0xc6a31e220cbb4092226eb3a967ba24bf98a549ba224dd2208798d2d02ad2669b88f2066313)
(br 91
(k 7 12 0x95a62254bf4445fbc61a256592ed117a88da22775692f25e7780a647a91b3dc2fcf78ea265910e7a99c8dab6622232f46d1380a244aa5e7ba2622689236ad9888dcbd13809174dc47cbd137aa445fa262ee1a95897a6f1323a99c3486cacda28f132032d17f312027891f2f2972b1224550956cdcc6a1)
(k 7 10 0x44c95284103139b8ff1265392f1b7dab42b50250c3444d1b9794b17f2d8fc04f51133ba5644c995f91f46d1744d123fc7dc6c2271b98a448991398a055a4dc2b66f313c45d92b4e4b24c55a818689ca5b1f46c8dc4c206979794552e265b23e898638da1e0225f034550d28aa8c4c4acad40c5dea8d))))
(br 134
(br 120
(k 6 9 0x5b9a42567a8297f3708ec652b1f0834a85f965172708fa4f3d4ae72848f32eca324ebf8ca043b88d518479072711e5d9c48ca563ba34938933ce6eb74a8418f68ec9c93add7e99)
(k 7 12 0x811139b88b28c95a66f78c9c43dd3738adc3883bab4bb3cd2b5b8713d8f708b7badc47c8f4ac9e3b1117e40893afd1648cff3bc048b9ee46d0380a120871c517019388ea556e212a8cac544f7426567b54c4ba6e7b92b93b0c848f793c743dc7ba5e5679976810c320e560b3278e8f71ef1579a2e32a1))
(br 129
(k 7 11 0x49c51c56cbdf6b707b45c36cbd6e93a84569ea50897bd56f0911688a3e22e4e16e774c84b88b4ccd42cadc4ca8b1f25a4b52345c9d1e15e912642bd6f2f27a51a3a2de5e2fe4e8b949131139acbc84935a28bf196531f0a2994f596c9d030112b0955bcbe224f4a10a7a38318f72f5ba563a9384267a81284aca72a4a527e9294e89cbf55e958f84595e5bcbd271125f8bf4095f1f42602f1)
(k 7 14 0x11b47c8dc9d373ec244bb9a65226f1597a3af70488d28e87161c9ea2187272ee5a8abfc938f35b92746e324cc45094045b9fe82a127e9f680853c7d372027ec9c28551274afa5bfe32f11fe1ee7f9a52a4bc959a50246420632a10fb3d56e3d422d3a40a86332f88815397a268f38c648ca6a912842849892b2ed43532569c9768f838aed1e2ed432f8ca061317))))
(br 95
(br 124
(br 126
(k 4 5 0x23d2a2748f44cc447e622762211d44c7de319)
(br 136
(k 7 12 0x80d14f109928de30d0f523e3ba544c53a84ab5022b4a34489d4348f3c5426308628e968f84798489264a69ea813dec211fa1c9e1a4bc61cac9da969fc7c87a568ec9de31911d1124abc6328092b29b2786aa41e29531878a551621a893992743d015190181842512479ee26b7)
(k 7 12 0x2c2892328090f405ea812a411e3254a8444d038088344ca38c8819eb314051a54a641dd1f40d09449528087713b47e326911f8c95193bd50226e1e64e8498ca9508992a4a8a6f0111e10e634ea84899039aa128a844c83ae9a4938e68abd6328197ab423b032b499989e23d439c0e0244d0304793aad89d348ea1e3391556d0c3d91244e5e1ee1e80a8d42b7)))
(br 84
(br 128
(k 7 12 0x568a34cd24869454587d9cc51a967e48d131ce1285212a127e84c7c8ea1a9489fc75e222ca7a292b29c3c4d75784c0c9592b0f31fa2891c34545432b8492b47e062dc8691f9aa52879fbcc49d13a493f8f89fc748fca606fd09fa4f0d8e9271139f9ee8b11)
(br 140
(k 7 10 0x2b4fd0fb398fd479c456a04f10735b9463fd095692b79cec409e31f11d4ad6e23c84a055a4cc61cdc4b9ee25d872b79a842ee52475330f6c378879ca479bc6560ad34a3a4a89f4754f3f3dc8fc9e1b11)
(k 7 11 0xf347a848f94202acfeaa7b47c44525fa4ac9fd5429de229e063c6573d0f2459ee3c48f5092b4988bec544618d2a17992747d1d53429d378e8a4cfe3e26e7b95bcde22ecf34ac2273f958f18f8f1939eca49e6c307b89927a483d9a5429f113509124ac76230d)))
(br 120
(k 7 10 0x1327e89fc7de7011198882ae7b4ac65e72b08b889fa5b845a12991332723ef32dc93a7e4fe3efd80c0c13a892644c9564e11d9fc7c4593e4ac9e322249909f8fa6f197983d90f34c9c4a90a458f3445122228b4cc756f0d)
(br 128
(k 6 9 0xf32a22de53113f4799fa9a8f33f4811fa79cd5329f08d2dd32508408c64f91d30d172788c3425d32889e626486a3ef39a8ad0aa9910d5150b11938979328b5b88b54c5b917290fb4c51f94a65fb03)
(k 7 10 0x4c5193d47a96f034348c9ea4a52a49cb716e8f16efb8193f08b99bdc8e93f2708b8eade1b1121a49cb7227030994fa3a6196f0d888ab9eea9a3c889e6813fc5b84bb0de69508ebdc8fc9e2212e6324699a569f798a35bc3632a1)))))
(br 122
(br 80
(br 91
(k 6 9 0x129253110f69b8889ed3a47c6488c5c87a2684c0c256879ec879de3244e130d12f7da2644e6e254a3213138689528c4abeca715a2b686b0a23134e850e5a9fa5480cbca2a129fc4d1ef9)
(k 7 13 0x416662ee7e2528ebedef0d12981c05093e42272981889c5cb4c36224bd117cc9c23e5e889e60979bbcd2a13e8f28c4093249c97479472f8b94b28d131024798c12e9d56913519274551f2f2d2b0c45f20f2873dcaeaa20ee0c32b4394f5d2ee7e23b337b8a747e4f1123e4b94e9bbce1b19))
(br 83
(k 5 7 0x18e86bccb70f32de0614b93c4493bcd8f0109328d13888915651328d1a40495a27112456ef9)
(br 124
(k 7 13 0x101a5c7d373ec48a5e88c4c445018f92f9b9f68995444d2227e4791c6328c80d2d1340831e96fb1471f08f9fa4f1388889a525466e4788f2868363a449ba564b63e5752d7d91589a065f1911e959591074b28e3e21c957da264c4810c741a269123e89c065e2969794680a268122691a1a348091e7da2625efb44d011f642627114488f1034a90397bec47c4d22b7)
(k 6 9 0x4344fc9c27e2e49cf786c6486adc86871206325b87ba5ec71024191f2b18e8cc7c40c4d2309119479124c93e23c93a060624f370e25ba332b24e8cc7d8f01))))
(br 125
(br 86
(br 124
(k 7 12 0x2328aa07434e453c6c8c8c7418a953c4444454c7e724c488a3f398dc04a191118e7fd0d062dd439b93950e0223f014449bd0cb73cd2c8aa864348fcc48fc0672404af47e36564a6a151f2634b88a5447425ea7199d9338f85555149c6e220f28f276072f2c280aa22a32f8e8919a92f8c9432065527e8d2dc4288d8fc6d519893110246d2228e892456e46d535d2321036197d462313)
(br 128
(k 7 11 0x4648d88547caf9ca243b92657a648ca6a15f354ca7c579322bcf2889118d8792bd1b9cc342bd122bd325a497d1486ce4f30311147e724451f8c89a830e3f35aca1c9c9394fe320aa7b7e96e954488fa2281a1c57a5532c71224e49792f8fd1429ce663c74f2474a121448a3b1147cc78d93b12fa2a730312fa2a731f2368691f4be8a63c44aaa9)
(k 7 10 0x6391f3f3dd1b20423e7e7ba36910539cc939dd448da2e3dc871dc83869431334bc6d52a11024661a25e89c5d0331c286837ba270d0b78683d94c832b27363a55321cc9fac28f0914394e8ba571b14e4644cd54e2c70554f89544ca73498644cf78ec355311)))
(br 80
(br 91
(k 7 12 0xb319237013c4bb0bba6a02889e293127171ee24e36a910f3c457a3701077999ef113d94d445270d11e2752610d3c93b4721b0f3d94711f2f8083bc3d174752f78c0c97880a156110a9521e5162296cbd4b3190f2032f818af46c5863a87a76265d93729aa2cbca4891a69644ed2d26f9)
(k 7 10 0x11b2923c52a1dca781a2e7c8a3a2e2edef611ee8586c448b9f2868c64ac991c63623678be50d2647ba2e3c63e8f2ba7891f4a8ae9e2838b8f7869c6231912627af110f01428a2a048ca7af123629e7e7bc3430d0e53a1420287a2a3a0f73d48a3e22a9))
(k 7 11 0x11af910e4abc424e322c29c8ba938084367af113d39c050aa9043e730126e8dbc526116912528bbc487c0606b7102489190e645d2645d1d81a55e22a48fa46c709ca534b4fe3f0380bf47e96e8c91927e8fa2e63bf481add120e319224449fa40d6e48c938ca55e244c44922b77c845880cf48ec64e67123a48a54475265145b47478a3a553da255311)))
(br 83
(br 84
(br 137
(k 6 8 0x28cf33f5112ca8fa231b14546c5593a6e46cfd05bafa47119fa3c81945889422b4fd3cd114994681)
(k 7 12 0x1119192343e064dde68b0f3444f143e569ba4c7303cc74a1a5655424f60a19ce3a79425fa0e71f0e7435680aa7949cade74b142889113991146d26818932dc87c6c87c465623a2ac0c3f5119188587a2c24687a2c91a1f3f21f1b429ce873d2462b68650ca112995a4e362372b23685285e61222acfcc727d2b88c141430f45a7e4760621256c0c2acfe3ea3))
(br 124
(k 5 7 0x8da5488c4c40a8c2448fa1f39568a344e368d1274a52b879679b9031de26b7)
(br 80
(k 5 8 0x2144fbcc4fc44798774ad09868879e343818f34f9c48193124481c752ab7)
(k 7 15 0x435034dc51c7d134ac799467eca47996e7e9647991a5b9fb0918f191e40f395a4c3ce6b1f4453e0ba4795b191c58e2534324f1123ef31e252e52fd21eb781a448c8e246cf3468854456e7e90544c95214ad444f328c47511458888738dd0cee710951dd5a799468d1161cceeb7868f3296fd2227996f2b0ab4a946a595327295adcad4461f431fa87c4e064647123efd11b5592626e553d91d7ea558e89))))
(br 137
(k 7 12 0x8d8872bd026b47ca126e8f24e25d274ca7c579323ca1287c0c9396e4ac2be6e879ed122549f16e774ca130d1358793f46c48c9e325744990d57d466ef910e2f8ee1dc286562366b48a1d0225c3da1c444aa772a288a365f8693f49c9fa4f1925c9fa4f231094747b49cdd1ea9)
(br 143
(k 7 10 0xfd4253943c30e73232931910254843aa6463e49f4fe32a31374389cbe4ee10d43c3d3e20d4330ca1c658e4e486c3c3e673374ad644658e8da124d4a94651b4dc8cb1e7231c63a56a9a2cbc3f52a4fd521dc812ae063fd397c87330c9ca5e516861e5fa8315e1e4af619ad8f4b)
(br 149
(k 7 10 0x1031222aa5c819e6b7142329fe46d094fd0243d0586a4c6390f48e1abb0ffa5a469bb0c9b8a13e5fe0775dd0cf38689caa31163a0c438b649cc74187c9532f2552e2a461a45458293f1875731e460a9a8bcc91ce45651d499871b12f54c266e8f)
(k 6 12 0x489dca143c8e7ea924e8787791c3493a9687be425f112be46c740c48d2746e1a4bd1b7c8af6388d9dc8e8a13d91b47526a915993a5e8dbe482a5e42b1d1f37))))))))))))
(br 120
(br 92
(br 130
(br 119
(br 136
(k 7 11 0x13d04287f4e91ec39aa5b1709d08f1f59625cd73d81a872f13e0ea7b2d448b0e87270b14594e0b19e9d4bd9c8752d431ac4c3489491861ac8f5a88f53cf53f2305899e8e6387d0f69d10a6093b7953831d16751166924c4f51e9f5a81429d3dd1c4b93e51cf69384858c8e2e0fa9f29c8f2848bc8cabafd872b)
(br 101
(k 6 9 0x27e672108d2c68e999862665ad1c55d26978acac338ea4985d24d3e0b233a744989d9aa7d861014ba34479d4935ac9c202b74693e58845a7e6625d6a0ce8b06593a7d8723)
(k 7 10 0x10b40d2f1229cccc5393999c8448a022f67217b39999010f54697b3953c8c7aa5e24d229cc5c30ca70f69f9393129c9894e9f0a79ecac7a8c396c0426dfe53ce64613a276aa98a1b570c3958959895786cb415597a766a2ae47cae5a4d61af58bb04618599986b11653d0e062ed331264fc9e2a29c1ad318197a61a448197a1166b4b67a9f918bd10a4ce2a23c19c9fb19f51227c7d13e8f4ed262efd)))
(br 122
(br 101
(k 6 11 0x1352dc435165ad1c4049fb3a8627cbd4b96e117432de8e25695434bd9bc8c234bd26a9d2c84ea2c46a54bda192b48e1b0f13a2764a11195a1a47a75164356b27)
(k 7 11 0x49d1724e49d7e2749531c589870d04ea9e4e7b09d9aa4e8f958b51274ea2c93c34bda1c449592b50e060bb2b4f84d94b2d6383ba4f2b22f2d4a850e0627e565922e49c9b95a5427cb2a192b27d1f354e861c8ca1c9c26735aba872b22e20c9f93c44958b514aa793ce61ac1087a2e9312145a1a5ec8e6e40d7e48d2f49686b7))
(br 128
(br 94
(k 5 8 0xb7143878a9a3b2c9c96e24693a56f346d0aa712b2571b4b922458a112e93aa596c3)
(br 101
(k 6 9 0x93a7c87aae24cafa396e93aa424c93a1a49e6ac14f89754b0c4b96e4852bb383caa4ee8b08d3ba4e48c4bcac93a2c9ec6d52b5)
(br 134
(k 6 10 0x49c9b2ba929dc4d88f1dd6a20c9296a7712a9b3dcdc93861cde36bf08b0c12de46779b84296e609de86a7051e4a858d826a7746c942ae7746ad426d4aa711ac36093f31ca3abc5ad5de72b)
(k 7 9 0x23691a9d3109b2fcba4dc29926a746c94609e7350a1a9d1a2de5b210799f52d9bb1c24a61a35822a4a6aba8d798799f46087729de68d578798c360a34c70c62bd1a49c9b15e8d92a545a98623ca6a146992aa6ae11f2524a61b065b2b))))
(br 134
(br 149
(br 163
(k 6 9 0x29a9ca99f293106588bf0e2549dc81a9cf71113e5f89d2954e27c4a93af90ee63a3506c10f93885f9ec49be5521dc216ae81a9d1af309f26a9d0af3a9254eaa4ee13b332d52ecb)
(k 7 12 0x12661c6c45cc38d88312ec388a3c31c7729c9ba6b174993508d9ac5d0613b2d44586c112530e4ecb29aaca6a9fbcc1e688a5d275a93749d863051153cf45fabe2735f9b8a6c444eb2c5a93a2fd3e13b4d41b064e4d441a6ac1097a6c462f33))
(br 95
(k 6 9 0x9a94f252dd0b16e1e6a92de4b0f0cb5496e2a6a39ccc38793e4dde71b196222659835541a1e3044eb2d3f27)
(br 101
(k 5 8 0xb791c3c8dcdc30cb53a88b4193f2713313b259ba6c27e362349f918f39b8b507b4ec961e77)
(k 7 11 0x48d76799dc41c9c3b91b2367b7981dcbd458774ebcc4d4eec141cdc10a758d887c6c2366e91bcd114591b5e90f44454a86c121e42c8d9bbcc43cf34693ab73b8a922c5bc3c93982830a91628ba38a4a2cab9de6ef31829f44a9c9296e5392511bada9e1e8b91b24683117608935bc3c2a4bd274618d94e13ca7266bd4589d92bce6e9b))))
(k 7 12 0x3f66e930ea8b54ad49ba4e5b8751529ba4f3d3e89ba6cb749e5a49d377ea548795749d3e49c45a4e55d4749cce9507d50c8f3baa65615e54a26423fc33d5d272de064ddf28d137a19fa23c4797e6711e4e5b8691d4b71ec9a88f93cad2a21e79c9cb72465d9217985d9d47b1a48d879dc3d91e0b2751ec69234ef2b5487faae7717e47c9cb7818888a33543d5726b470bf3e8338f7354786523c9d3e9d)))))
(br 94
(br 122
(br 136
(k 7 14 0x25e9320c531de658ef32e568fc244992228f2f419961454d63ea3a5e9712ac73d83a95548cbd6efb09d2c5062844992e79274f6a7286958a1c3d275f9276589fa8e7b2c49a9477e9235bcbdf68b1220a19ad1f97a462a12650d5541cbc42d06bf4e87b12e7313f2e8654ea0d62991423f47f4c8959eccb3c8fb4ad8e2868bc853327b230cb4b813f479abecef33cbc32cfe77cad3ac3)
(k 7 11 0x48c47e033909348ca5a69433beb31524f2110f9b90995aaaa19f68fcd42fca7938a78f90d24258a5ca70a726a838f99e4630c9ba3eb109d9789d58d5425e90a0e3e27e9ac849acbdf69f1499aa42918bbf44be2e22c9129c48bbc48bee46b71167d8b78487f22c8498c7d9e4fd4e8c313a4abf47d986849e52ecb))
(br 134
(br 95
(k 7 9 0xc313749d06fd2dc23e93a0dfa0b24f906976596ef926614f2724f47418c314765ccd3e0f73328e9390ac395c440a74da141fa85cccee53a0d3a256a712ba391b9bb0ca683dcd63ea3ccc8d93595c252ef3)
(k 7 11 0x4847989d6589994761bcc4f987119091729c214ff113cccb58cac7d8fd46cb78b888bec5bc5ece0fd9ba1f2306b53a66f32667da3f1190891a64f327479a5d629b246246a75b84e92e42b0cf9658b725c3d8419ecea1d485a0d0aa710ac3888794241e48d1f62a1f4539e4aa4a89b42c8ddacc323f334250a9726e5b92e8489ba0d8620c7b53a75e73d))
(br 125
(br 126
(k 6 9 0x45d214048f9214d62e25e4aa76224452141921256026525e8b91748841c5d3e484b116f2f80a6c4cd2e45861d1d22bf)
(k 7 11 0x5fbbc8ba6c4a94a12e8ba6d0b1b2a207ba3a75df1112e17e9d2025fa5ddecb17e2fd2280adc14c9b588f95f87ca2e91a6cbf5b8a39febf6589b27618e66bf4ae231512e8b88bd8d4725f2b43c358b15386725ca64d97e998d87320cc313b2f2c45553a12e4197e9d6188358a1458e3e484b12fd4e47d8e4bc4bac44bafe8e7b88833a4c9f097a3e9f43d0132a5c27c9d4bafd9735))
(br 119
(br 126
(k 5 9 0x9712a1bd15264aac5d3630d7e912361ae2e9889109532a74978fa7c5398701)
(k 7 13 0x27a8b9871114a1229727c9baaa024a9115fa644453e4d9114b909187114eb2c46e66848aaa4c9b8badc27e1684a0216398c26361332f0a74e9ec53936b12069f13a4893ec38884e89d61c450965cd44ad2e4f9365f89729c9b2fcf917e998d85f9369127c4fa472b8885f936914056e06b2767a95a4c30e2291a7c9b0917c9febf099d552b7ca5d9715))
(br 128
(k 7 12 0x1365f91f26cbf97a645fadc58a4291b2c26cbf5b8bf658992dccb9189e9434d97f2129b2b79c543ba3e958c74d82a92245b0d7e21261a0c9b0a92448b61a126b2548aa3ebf79887a2d6b12e484bf54b0c4bd2e1630f4becf0965cd40952c647374d8b130d9624648e6ab15391b1355392761c2d7e1dc63a6cbf216589355fa9e3efd)
(k 5 8 0x13d0cf2b132848994253a54a7c8484ca129d41afc9b2227e93226e1297))))))
(br 122
(br 136
(br 74
(k 7 14 0x12e6399625cc73d91731d6e60becb517645d2b48d82990d243cf6264a51367597a2c4ac1d4b191bbd1612b47cbaef5acf423e5611f2b8b92b12fa8c5d477d88789795ac4479d51613e49cf72b3bd6a9d1963591e31e8616b2377a2e2469f24c58a0c4f4bab50734f97645d06998f92131c4192690a469aa5f177dbf45a87320d321331f49c9ac5c4c997332785ac7c4fc9cf62d4a3beca8c5e570d)
(br 78
(k 7 11 0x1212fc618d242cea51d27868918cb879f7212471703aa0e2e4bcad628b1969592b5a9f64ad8647ccb3ecc3908908fb4aca59ab0cf226495a3ccb12ea3bed6226b1f49ca3ccc9993597b0d7e9f0992d6864bc4cc8526264792c64648c478b250cad86ef)
(k 7 11 0x123a1a3e7d8fb47e2efd0c3162fb2e853c7c8f962fb7eb1c45cc32e8b1246a730e7a132917ebbc4f414f1f4ad8eb141851d4e7922c8b9f6af3ac344f8ef3f5323f4215df3d2e842c357eb52ca6193e3044bbbc30d1ec709731e568b97877afc63ac69a1f6c720cbb11e51d2f7d93b26b518fa7dfa2148fa6693afc29cf245c861aa5)))
(br 88
(k 7 11 0x4acb412f2345a342ca4212b47a2c41a7e6a9d2068b8ef1f6434fba18ef4369a8b91adc1653a0ce9d458994f90d4cca3bed2acb1224344dd4746a4442c051622c5dcccfb4a8cb1968b23e993eca74f90d25453a7cc78588d294c725423d2abb1064e94a9f23286d344bc8f7d8a72466e26c819ac4798c4f9cc4e94a2ec9d2bc914a90a838fcd62efd)
(br 154
(k 7 11 0x1ac63a5486a0230e161f619c8f8fa7cbb8bbf4929377d986cb0bf4e90114e61c2c3ec8f4f977177e885a2e9514ebf26623e1224c9b20e2e1ac95a3d163bc8f61cbd82a5143659fa27cc33f62e3ec479433b89b23c49a5dde2bc618fb399069d4f9744588b7e8ef116975289f25d1a6b9788fbf425e064fcbd7e0af97c7d65057d5ebb010ef0b0bb27dfa97c5d2a99)
(k 7 10 0x16a4fc5c8ba128c86d8abbd0d1017797486afc4b52a2556e2549ba87217e92111f5d88abed1f4fbf62e455394b47ed2447dfa954361627487a328ad7420c9f859f72d11f9c83096b1f4fa02fd978bf0fb4ae2e42515405de3bcc32571763cbe9aa5))))
(br 126
(br 124
(br 119
(k 6 10 0x770d6932dca72fc1159645c90c6d0a2fd6b550cb45936558ab26cc66185d26e6b49d8c26ccb9998625cb5255269f09712a49a643393ab58f84accc889272f0972ac934acb62ebb)
(k 7 12 0x12524a95222818bb3ce3eb516a9b82fe374723679cde4a09f4aa5d2512e44a3225d7eb58fb2c4289332c25e3ebb03d9dc978fa4e5662e830978f9594f66ef34a8bb3cc8aa7457996952aa25ca79e9e6855891b0694fc9c274a3a6ab54189aa4a9d26ab579c7d7f0d))
(br 136
(br 125
(k 7 10 0x2a49f13e26a9f77a7419d3ea51064885d4e89f52c8451cf64649b28e1ee3e894fa541322ec0eaa5553604f974a9256aa9d8ccbc4cd3e5d886ccc27e5ec3a3afc4b8ef45e2a05398f5544a0d0a2ed4a2aaa3a5ca3afcaa9368ca0d2ab1)
(k 7 12 0x49d1f4a96a24f035fc644d858c9d0610652c8427a8342ac54e1dd276593d2c51716220d2a9914aa70694aad63e216833cd4712e13a774c834a7d6a0d29f027666694f842a94eef353c7c22e8e40cc32cf334fc9d7f0d12a254b14b8995a8c30c35fa64466063188561ac522194792c4bf06b0fabfa4a1a25e3ea512324e2e9508da473d359275fad53e27b2f0954992f5ac7c4bc5d76ef))
(br 88
(k 7 14 0x40c8a94a3cd174ac640a7579964294a8b15e8fa56424645f93553c7e0610aa747d8f010216024acde42466064658e29442d551509142841a16ab358bbec42933ab88f47c4a93ecb4649b8a8a520285538a717f2711615ea780cdc53c7e1621457a7c8faee2e14e5fd1c42997370994b94f1f79c3490a7246d1f9a833c7c539194789735c0c29e0248a141167dadd22cb9188547e2eef)
(br 82
(k 7 10 0xbb3cc5d93747de75911f858a74dc53c7de72122e8a9658c9218684dc8e3e21a8fc5d76ef2324a903908525598fa7c9692a97aec2ee424ac562efb0c74d54e7d81de3f3542d2a29c53c34539aca1a7e9bbec29de71f908c71363ba07433bc81bec266421dc92a6e6b1f97c045d847e070185903464909259ac7c3ba064dc1dd3f358fc35e6bf)
(br 76
(k 7 10 0xef13645df64c50177cd4779f60d7019a93a11663becef1de7718e9b42c8420e3e779f61071f13eef3ed1223f01202ef3b83ce6f0d202ef11557bec3b95e5d88363c7d36951de86886cb4798bb4a83bbcd3f1f21a9284baec6b2a2838fc0e6abf)
(k 7 10 0x4fc6c9e8b54aa064fc7ca18958fa6214f6320665ae29f2ee7aef2068a84bea3258bbec23e65a7c919338faec6194ef39ec343bd1f4b89796b1fab8cb93845a6caf9b87953893b2ca74dc97a431f7993747cc329e1701))))))
(br 134
(br 74
(br 136
(k 7 12 0x27c9727a8ca0c772a4b726c5592eef1065d9e626cb74eafc7d9de3b8838c8ef2de7a22c18e3e93a0d7e1e68b264fb90893ad5338593c2d67a93936658992d63e7791b49c4ca672124f0b12ef35f9477d9eca3a2e9387745d270b19aa7a973194749e424fc4d56b570fe54d1c5fc9c6091f170c63f93e2d5270a93b9f7473da5d3b2b)
(br 124
(k 7 11 0xbfa38ee5b849a6a834f4bfabb044ae1e266978f85aa0d333eca1ad70f4ae6ecb22e4b96e25685ac8735fc6c8f8b74493645d474d65649d35197472dd7f2508ccdd2b26e4bcd56a2329592f6712e60cf6662dc9a93b3716e5fd1e4af3)
(k 7 11 0x2dc4cbcc80a1e4d9f64acfb55d964563685a2e2dc5ba64a3ccde6b112b26cbf4c89f21445d5e998d8113578bcac5acf4958ee5fa9491a165fa6582176992c59642c51c97b38c132d6a92a344d8774693785a65e735)))
(br 82
(k 7 11 0x4dadc4056f0b0ee4d89731e5611b475392ba6bcc3ed124d89d2247993e9b5388327cc395c44428834ac18c5b31c9795a3e2222c9b5b84ba0c4ad2e4ad8e8f11145a6c4652b4598ea779ac460a364ac8fa0cbb11e9f888b712ea912e9f1064649291e60cd53e858a9619dde6bf)
(br 90
(k 6 9 0x214c132cf318647d2b11e754fc4413779cd61627d252369913e41b044b84b9ed4251d358fbcc4b8ef4cb2df222499216798991ed3e6904ed5c99d1cee22c8da154e07b53a2c9f939d622bf)
(k 7 11 0x53bccf9041a467553c440774ac9b539d44d8c33ecf625d2795976232129a27c777989aa8f2526a1fe4a990779ab049a94792bccb77c879a14b71163ba6465932798999aa7c5b8b7a3a4e10699aba5640c992dcf3539d622bf07dc44f622f1195899117958834c8f711222cb9a849e46cb21e22de6b71965b8f332cb78c8cb5fa662a12f2b2fc418b77997e4444bcd48d95a2d0ab1))))
(br 90
(br 146
(k 7 12 0x40d1107d26484a068d9a8549325293e6d8887dd34a39268d7c89b9170af4fa65f62a597350a99e89f4ec4465a324ebe4bb2f080cdd1a1f67b27c698888d275f29510309d81a666a13a772541c45d2567da766a9f08b3a94aa6893a3cbaa9888a926f190c6236459d5527d08b23c993691b49c93d94bb4d081a3cf38ca75f2bf)
(k 6 9 0x10129a32d1129bbc445df2b29a9a93524df3191e66583abbe233d08d4c91b3cccb7c93d4acfb27aef88a549591e428ef4c8fb4ac45986ef888f326477c443eb2df2bf))
(br 82
(k 6 10 0xa91e69f0f3958a1a574d9088fbce6b011178d91748d6e1764fd845893e9b2fc61a464fcae22fb2021434d254b117e4aa64858d96e27c5faec4f94791cae22ef)
(k 7 10 0x2644fac5111e63cd8692be43fd1f2472b5890f47e6a1354fc7c2564f2b88b2c32e6a2dd175889f4842de2e4ad3eb113ebf22e27c8f1ee5695888a3c6c4da57112dc4ac9b8896e9521e8fa8e4ad1e5bafdf2fb196197354c842c6c48adca39fecb588bf1625fc6cb77c9552c4aaa543ed3e4bca76126c0fb31d1cbba1afc5392361cf41966725d262fd8691cae22ef))))))))
(br 94
(br 122
(br 101
(br 132
(k 6 10 0x163232222c5352de470f13a3e81647d879e45193e639a89726b234d825cb29b264915bcbc1f656ef)
(br 148
(k 6 11 0xa72c60a889fa77a67232a62b68b54d4e44501b58aaa3a9d29e672716a264b530c8b4e9462d52e2d6995b833d1d4f0329288a069b848ade5efb)
(br 76
(k 7 9 0x10f26222e430128677c550d21e8a89f869e45baec4592e5194e22d6e28f032869ac3c9a9272713a45adeaa2dd771d246958fb4ae5e16f434ae1e4553912f2b7785924477a0c0aa77d54959df4dbc9e64f11)
(k 7 10 0x45a9c49cce45a8cb19169124649c9189d97bec518b1608a3cad2f4eb0e22146b51275ab0672592424ae1e2064e2dc50eba12e53c0e667dd663a43486ad5393ec5b8b7459f6631f6bb21a9b880a2e72fd919a41df0d4f91512f0f6183f68e9f7d90d21f3549c4fa72fd53891a1a48cfa9f09f9189787b0c91a4e24e9ace61ea7828b127c77a5625e1ec32468793597bec91a568789f93a9e2279))))
(br 95
(br 126
(k 7 10 0x4593b291f68584188385a068fad4fb94a4420c8b4f8a35390b61827e8e6199c8f9114765e970e6917d9e44063e49c4fc7e222448fa7c22d3f94c0616404a1de44d90651c7c4b916fb1465b96441916b524e9f9f651e628fa7e3a99)
(k 7 12 0x40ad4206794bb0c80a1f091558191f809273bc4fcd45aa963a4a494a9484cd616991278590b948fb2d47da441f61c49648d0d16998e8a490394ad4fb21e4060643d0151a650997adc2861230cfb1dea728499a7cf25a9291f679425225b84fccc4fd338f90d27e77ad6868321677b0d32067425df2f16a4cc9c27d3284c7c286c33c93256d1f84c3d4711))
(br 83
(br 126
(k 7 12 0x6b10647e024046758ca441835c2d23809824dd1748d29589a43d91f21691cc4ce4dc26a656092e51c7e021949d4f906992168b91748dde9b899a967348cb3ce43da3a918889eca39c9d458a0c91a7e3e42d4748ca327cb5a4e8ba1691a0e1a0e260a0c88a3a7b27e13f4d4e7114a63e4d62e9199df679)
(br 136
(k 7 10 0x254b724e8fa8c47d3d33a849596247d2b50907290f651877cad1f6092b1467d1d562256ef2dd43090c128e4e49c51c7e164ac3a93e1d4a141b048e88f99c759ca8dde791353bd3f8e9273be5613993a1677c7c77cacce27458942c128d062753e99)
(k 7 11 0x179424f3232462132385cdca8916246ef3c90542ed727206425de8ea46297033be171f12343880ca5464a51d1432326e93a46a39cadc9389ac9e1608182cc428cb14c89f3ccd62e42486d25311364c8f335918859365ba663a1354c54643563172624c53242c4fc34f216780cde13230f249d0b2dd331da6820e67271069ba3f0b2ba2167999c7420282d75099f9055292720aef23f0b3cc8e72c1)))
(br 77
(br 76
(k 7 10 0x30441cbc85a8c50c9ba032f57820e2287a032f609dca194609f20e3f111764fa032360a1c24448a0d6215ebb25290a45fa55c8888fa0c3ed5e6ab160858a0c20d829f12641a465e47d3751c5c979230ef2f5790f45d4645d2321d7650d374840ba5b98a867dcbd22b7)
(br 96
(k 7 10 0x2667dc747d9515085dd449d98c5c4ce2226f333ee46102a326a951a43be22b18bd2442d110a177a6e2858f0599ce44d4ca292268a32cc3c4bd0b292b187a0d020b22c5070f2ed3a22ea310f295072f22e5dac4fa2170f2168311798a5e9c92f95bbc91c054309)
(k 7 11 0xc73ec8f9de63c242c50d1644e92f1f999298b92f23b370d2949c5f6fd21e4e66e2849121c2729777c7c47d23456028792948e733784841a1f494a49ba1f0911d9b8accdd354a4b2fd25297c462ea326e4bc8e92337123298b90124428e2e4e50191a8494a2e97bbe1205dc8e531723a45d292432348cdc87cbdf6b7)))
(br 80
(br 91
(k 5 8 0x247391234bcc151a644a54649c5c28c7635c2454d039485a9232949976fb)
(br 96
(k 6 9 0x49d2342d171114be2e30e8645e4f2b1119385da0e171f23afb24e95909a28565071748e6214661c8c418875192b61c4672ef)
(k 7 12 0x7799c831014550977a4c48dde9f08fa0e160d69311d4a515278a51d8a5848aa8377a5c4c90912e42d76998f8bb31df62569350c4eb0c4990624c834b91f4ac9745d769977c448b881a6485c2485c5e3e2028ea648b9872920309109a2927a1c442d63e938f24bc56c6b94a231f84ce5dea3)))
(k 6 9 0x3f4a32dcc116e608b728cc19cad40a33cbf49aa62c1ac8b794c5c444ce20d3e5b8832233922f312dd822dd4b2224468e52e2e835d84d531a5927a1a72672dd4699))))))
(br 128
(br 95
(br 76
(br 121
(k 6 9 0x27f2112ba3a7e98c3454657151474bcb49d90d2d66e294b79fc744de3a4bd374fe6225e9fc750bb3895cde1a27f3b0972a94b518f885d9e1335)
(k 7 10 0xa725c9f434859deb50978fa16fd0ef5ab2c1073f47dfa4d4b72124f91d5aa0e5e4744392e45cd5970311d9d92d4566e47d2765898a5a45c9c42ea31f7e8aba1486a3f3b51d378d91d26296a6b6b25a8aa3a52de4819319ac265ea32564764e4ad279a9fa23a94d1d378d91d23ab545459d06a50ca2124d35959424b27dcd65ec3))
(br 84
(k 7 11 0xb5ad5093ec4d61212eb530c77a9c8b8da8c46ca7424e60855ac6c42c254621aa321b4d0d67dcbd16b71364b881a88b53ec94b0e3625f3525f4d14e5ba16124ed2b2770f21e4ed2b4a637471035bcbc584715aad661c9d16cb2065a9f628c97b0e362073f4dc4d63a26a6b94c9c30cd67dcbd16fd052d2535429224b9474d52b237375384bcbd2b4dc958779bc6d8647495c5535137a6a629aa1612f3)
(k 7 10 0x23661a8c3ccfd338c38dad43f50647d1b799f63f4829fb1b61a44859e630c61bce1a7e8cb3cc61c6e0a090cbdfac30fd4a8fd245f71d1e629cc38dc16b2691f63bc40b0c77c6d4629cfb2068dad56e20aa1045a84e2b52d65a9f68516a916589511f40d6a618c37da45fb29052bccb50a54569aa34085ab2c5abcca350877a941366acb21659e6af322ab7488b721648a8c4da165bbcd0b09)))
(br 101
(br 130
(k 7 9 0x61a84b58bb409f430e4643d2d958c38d8b530c5a987311627d9c96428d6a5396230c8b2d54226ca725677a8583290a32c4a1a38a33054e2c429d2721d824ba858669256a1a1e1de8e4ac8d9dd6a1949f25c8d9dd8643d2746c459298d9c4369164c56b42b054ea9)
(br 88
(k 6 11 0x21e6a7d084a1c9f2a4fa50cf44c89f3e9432b1274d53e4244ca132d13e4c891d9e13354399422d294692b1fe91a533d08796d824ae1245cd5527ea9c45a122470f47d4e9b)
(br 81
(k 7 10 0x11d38ad445a12850694a4a953915618ef2528723a949c56a26b0f26b2f08397bbe133d034d9486a7b59918990faa99a90f1873d94830ca78d92745aa43be5a8d916998e88ea5297aa497bbc59e1e97cd612650ef4b94e9b)
(k 7 12 0x136a116e4da6461a362847745aa47dacaaa96a2a495936994262a13e4dc24958ee4da64329363b8b1c252ea99acbc3b87daa449e3a348aa993285496f1d09a9941de3a9aad4b74c92324cb7454619f73554d865e27c49d82a70d294a12a113518cbb918c312efb8e8fb9492f84aa67a6b18630c50ad6723f5153489acbe124d5311355a9344daed324e4691430922a9aa65fe215352d65287))))
(br 83
(br 126
(k 7 10 0x26f1d11d9bc2c4d5215492b232164a5314d50d91a4246d1d42c8fbcc4cc8d2a772424854d85959486462e6992a66a254a30d251aa63a254a3a8622e6ea591f51dce52650a1ca50b48e7e42c86a43239b90b26a9fc743287325ca34aca44a89f94d6251c8e3e9b)
(br 96
(k 7 13 0x12b24e52c2c4a9369893f9ec8c50d6b28695b0e1e1ec4f8f6950f6a30872a89b3eac63e4e49ec9c1cd62519069f94b1f1369eca6162af3748c43aae79cae13350a9424ea5a909429461f49b5889b2568d8fba1ca52b1d0a521450ce4d24d442c7434cc5520d650d5c55e16ef2623bd432b0a93294234d0e5305)
(br 121
(k 6 8 0x1f4a149c3e943471164d61337115147358f893a368b9bdac40c8b939394d63e1527731c54a2c20aa945c6e6f55132829392652aa5)
(k 7 11 0x10542cef1233aa0a22d2a9b10e4752a22e0a1cc7794d6248d29246949ad210ca29ac5055488aa1c2568586a2ab125532415292524750b424298ca2baa66e8b2729488ea16919d67aef51c6c4a51d4a8a19e849a865982891a525548ea1691cfc5aca4d73d28705548abc6d2320a8e90594d0c45cdd46b7))))
(br 119
(k 7 12 0xb728cc14a4304a694964691fa60a52fb0f639926518d64188dd649aa2a9691b8ed84a623a8dad4c13b89318ebb95a644265a4b69a1472d4158225a8ea8e3618224d32952128ecbd053b82d65f1d454c195a8448d2f2dcaa47d0b12b236092328e3624697adc8e93f91a5efd246c110e5b87314d2f1b7d82865e99097cb54a4ad2f9ab048fa3697886cdd0ea326e28d3d8d91597ade129b)
(k 6 9 0x2a49b46c4346731c9bcf4d650d2ac112a908ee50d374d867425753042d4ef1b5367a16b3d26e5eb7)))))
(br 134
(br 95
(br 121
(k 7 11 0x16f3b50c5bcfc548fd2a47c952b505541a652e4f48eccc0aa994ecd54f1f12147d1b4cc18e668486361cad2e4cd2b3f54e5bd1c1363bc6c3f9532ba68a1a165b9a49a963090a75b9e453aa50a2a4ac9f2a4a6a90a36a72d5fa1e4848f24f1073f14a5493a772a29acad3337)
(br 136
(k 7 11 0x8fa367d94599aa499ac451be47c8f20b2bcc9c49e769fc7d321f23c8ef4cc9e8e8313251927619278187d8f6659e4992a6669f2062a66624e3fd1d872b0973d88b274c328d4210a3da7c7d0f63aa843e8ea0734ea9d0a595483dcccfb3c85ad442a497328f2b108332a75331d)
(br 126
(k 4 7 0x93a7c27e3651e3e1de5392a41d1e4ef9)
(br 101
(k 7 10 0x3ec50c241f4752489f1f418d3aa396e5942aa4a3a6a4dca883b9953b350b18daa20d2771fd3b47266b7aaa64186b5d64d22870f13b2713b2b08561c6d5305022e8e5bc761e9589dc3c61cdc30e6e969f7478d89baa63ef9)
(k 6 9 0x951642c94c8793e14ea98e9cc5484d4b2a953b0c14aa3a671d2990b23a1dcb33761a64879378e93e24e9bbe49ea131d77a8c24ef98787b1fc42aa44592a25459429e428c962ca663ab7)))))
(br 101
(br 77
(k 6 10 0x11f08ed34fd9192b79879dae3e26ef348c82dae1ea70f33f6460b15493aa713a5da1c90a5e3e47523415df3309bc7523518a70ea8ea4679cdd6309)
(br 59
(k 6 11 0x3792f1b09f3c9fa998992a4fd5a8fd61c8c8d89591bec0f29f91bbc484958e88312b1d13254b0e462745920e0a182a7274a979cdc919233ce421f2b53ed2a48c54ad60b0f)
(br 149
(k 6 10 0x9749ca92a20a7233ccf2938b120a7954a9c49c445533d8293749d0e0fa7f58b0c29ebe4449cc14889e4839389cc14f39b8f92640a68d7c9e490a0aa94bccc14eb154858cde6b09)
(br 50
(br 158
(k 6 11 0xf34147992748d867d883107233cd6b5924e5b9de538ef445f6ac9e44b926918a325c42a4e3a0d34d475113a891a227d3ec4164ec311b82a2291a9d3e5daa4879338fbe42c63b09)
(k 7 13 0xfb4fc6c1f46947509b389f2ed0e2ed6e26a9f53c8c4763612e9f12e8391bbc13b3548d4e2469f246bb4389d13e889f2874852f1f097a3a0a91879246990ef1553282d550609f58aa4af8a34ba4641a663b272769689ac3e362dcef51e4608b79c8c84c766e20c13aa32c63ab52b220d47888b18e8a982b0e4f73))
(k 7 12 0x7990723246ef14e4b8a721c54a5ece0794ba0ddf1f0a91e6468d846e3a919d4833ce6e29c9757d350a73a976a98f8972dca716e631e6a3a6a91d9c41a4629d0979a2e1e2544e9467523ebb0a325e3e91a0dde18d053cc20cf35ad644f83be8e9f13f117d9e42de1e8fbe43ea3a1c47d4f8b51f576a91de9a8b750c24833d)))))
(br 119
(br 77
(k 6 11 0x4cc7d1748c2652a58bf44463e4e49cc144cc99a6b5741ac62e91b048e9335dadc4263e919372ed1d4e62ea312a5184e62e26f1d84a8cea4f49eb053f1b)
(br 74
(k 6 10 0x16910613a712996a46df64cd647d85bd65398b9dc4e89d298519e458c6c9624c7b02fa762ea34f9175d87cb044e62ea30a32c4a69941d840f6a78883ca9d461f6795b885a23393e5833d)
(k 7 12 0x4554658a0a5922e28cb18fa6691885a46a338a0c48d273f4c128d063f43db051b4f8848f2a38e994918c12de0a7724624e3a4fc29a8b1f48c49c6c8d9ee222ce7c9648d879919d43ca0d4648c498593cc756e12746d2332a7d833d04b9ee22608bb5b88da131d2ed4646c2756e60c14eea1)))
(k 7 13 0x1c4588ee21f1d9ea56a926c45d0f475523ba5643c834da643ba7a9587728f3d4ad0a27a95d1cf651c4fa3a48d1ba3cf4438833c92b2b389451329545d371113626d6244448d1da8c6c475527cd0e7ac128e8ba4648cee20d3748d174dbf4499031379ea4e3a87adc26c548a9a39ee222a49b12a2a54f3d6089326c46e6e908f24ac7440cf99e877499370f21e8baed6ea1))))
(br 119
(br 80
(br 130
(k 7 12 0x32cc116e4cd971d16e30d9660ca430e531122e45cee4cd1795ce44d97e2ec8496b2f137395b92755d392d44eb0d0926c4ce3a84afd96246770838ba6c91a2f2b60cc46189cc5c652fd46117ad95597a444be2ebb5b851e2a84cac959064fc8d9749)
(br 138
(k 6 11 0x155264254b121c979996a19c876191d4a5114be12cb25e4254632ca3a4917041cbd8e51a66aa9b1962dccb318991114bd0ecb6188ecc47f88dcdd2f85d5546bf)
(k 7 12 0xa32fc7cd1485a2e952128592932841b054b492528d89925299ade1617e21cbf95b0e222ec41b04b7136a38bd545a8ff4de3617f3345cb55b8619949b16ebf0a361bfd962c4bf20cc328d0b16a65bfc9597f034c91f29c19ca37c932b517e2fe56c3888fb40c658c74ca5481a364da8c5199642d035bafe631d)))
(br 74
(br 152
(k 7 12 0x1052167e860ccc60c5e0a9b276474fd5bca451915415964544d97f1d5b88da2a4ed6453ca5fa6911d42d054f8c12dc475059ca8e2e1829f0f6b77d84fb04fd1d4b7539e445d6e1464d97f2d8d820d7eb57e88ba8ccb2368badc53bf4f2f911742e5a28c3fd0b298ee4da56610bf5ba37298e89b2fdfa2369b17951afe2a99)
(k 6 10 0x1590c182ce52944460a22f90f9659827d0798896e4453a4753951982a720a16e33a7e60c1672b522a9791d4559660848ca636122609647913a38be622fb))
(k 6 10 0xeac11f23aa36273090913ac6d464d5829b12f13e54c165620a849f2a31f23e4f29f13e4baa67a22b0941536cb22a455095187fc747fa5f156588e93e730b57ca8e36bf)))
(br 125
(br 80
(k 7 10 0xc132c9b1225dadc5aa3628695608a3afd960ee5fa545fad56f1d025ca65faa49b8899626c98afd6f1516a4d843ad4a75488729c949f28d053889118e89f2231d53aa59650c88a8e774dc1d552a76088ad1c7fa5ebb2462a67b3187ca12cb2d5264be071d153318a71dd2681c3d6f3d)
(k 7 12 0xc1061a9e36bf077978a712e27d4ea99e88e90f5389ac3d15a3aa57ecb0bf2663660881afd6e4d48eadc1e4999a91d5bafd962645dca447c772b24cc8d4e4d8b75fc75fa32c4a5113e57e17f1109f5fb2e6a7122260a6c21ebf8aadc45ee64d848c457efda4824d4f3526c1f31d87a5e8dadc2456e3e45ba4479ba9293e4e2cb14346e3ac129227ccb0f27ca9ce2164f94d85925e79196f95bc467a95))
(k 7 11 0xa981c745abe4948a32fe1e4a6073521e7ea067c88e9f2b50a6a79584ccd4949f2fd5f8a721e9925a7ebe5364d48792b2fe2a7122a43d1553a6c348a77c8a74fbf6921e4f9060c3e52444f27ca9c34ad67a950a72d60626e1216a84cf49b0c6bf12729dfe84cac29c4bad67a25cca1bd7f038e8425337cd84994445f93642657510a725e57431fe88c9e2aa1))))))
(br 90
(br 95
(br 134
(br 136
(br 147
(k 6 9 0x4a9ec7d14e77a241cca354847a74c64ac28669a4d1d167513a4b8b10b1539a499459510c74740831ac481264694aa0c8194620e6653841dccf618c8330e569f)
(k 7 11 0x55e073b23b1b10b4188f1ed76495e646d0b3bc3dadc2de060ea8b20c7b99a9e3a4cc4a94ea995cfc4f8bb18e3a0d2a99592b14e4a87714e8b2556f1d8dd1c539965186598c25c77abccca35d8a914f19524a34f8112452ac650b2aea3bf5061549fc2c1850e2a8e634a549f9497e8a1256329f0879f8f94e98c4941ee7f4943aa5e71f))
(br 124
(k 7 9 0x1825bc6c60883106c128c85bccd33b11b5b86330ca3938991de93c962a49e16a1135929320f64ccd5fa1cc9aa0d82125409a54625651d599f9bca4a4a81132608892649b3579c7c11622cfd3ad1e3651e5626e81263471824ccd49bade1e51c81236a8cd63ecb)
(br 130
(k 6 10 0x5ba04851e61032765a926907796e85ab8c13cc8eade0646e928914340e3a4ade629285102a11e66940e4a564ac84f8d3695650b570ee202accfca5428d3498d845c3c45cac165011d5172746d96a9)
(br 142
(k 7 11 0x236799468902f8e71b428a3a2d96a90de3bc18d96a9a39a43bc53aa50a7990946447aa59660ac49fa6e9393749cde32d2723623c6565a5c619de6a186779de8e99112549461dd3228e3625ca77988360a9422d52215122254a22c892128558881a2ca34c851a144f53b4dd0b51d468926640d3b328f540d4e8b12a16f87d0d3331889284959f9ecd2b7)
(k 7 10 0x46cfd0264a9acc7dfb3526e099aaa0e4f4d10b10ea92de764651b9ba562a5374ad4a204a90a73e906692848c9378d865aa656b1a684790aa922430606404c36590942a0432caa196554b84f994890aa9543a666af3)))))
(br 119
(br 142
(br 76
(k 6 9 0x262659ea3d6868b0971dca1add170310a50c97a8e770a1889ea6745b0c424d63386b429474dc9ba8ea1c9d16a313a9f895a186735881d547fa1280b2c81bf4b283)
(k 7 10 0x13e4fd5527d16a927e294e71b08927f01819ea33845aa50afd1164dd0a24a9ec44690cea54488d9d542a31461528b0cea31199aa22973a8318639399c4653a8358b2c0692ca444249d81a24e61d50914a4c53d34a2546174329d440ca318cea8912a44ac4399430df3f81a444a8359f6899287dcce3213a44c0e627a9a516b7))
(k 7 11 0x24a4ae3208361c95334d1324961232e3335097a842665ef58ac2c8d850a761228c06343a869a53443c94facb8a865c6dfaf905ba841f48b21d42cb8a92f4cc65cae4b050f5115aaa74a4bf4418951f53e5d90330d233d978a4d1c7a8a4bd5197ed564e0fa8312261cbc9fa7b031064f850be461a447ca0c9f4ec9e4a1065349d61c941f50661c544247d4188961cf65711))
(br 124
(br 140
(k 7 11 0x95a6f4d8da841228ba6b2c65a06508812364f929959e65da68692ca891e6a14e881a3cc128c97bccfb25077888b7659112da6e264b74e89932c9b93a694a8a33cc81b0429cb61a53b113e8ff47c54cf70f1872726e4464e8b0ea94b04a1a0661cfc618c35196e9d50c748893765a0604c9de3b4327f0311b9bbce3efd)
(k 6 10 0x1531d10398bf43e9423fd1f51ca3a3ea70f384a3737548509131d5b84492b4712b1f237377ec942262265832d1b98c7451cb632d4e43c95520c61172f81c756efb))
(br 129
(br 122
(k 6 9 0x1fb5949d191768c89185a4e22d015b8992548b7eca487a4f051322c43f4ee99ac84fdfaa19dc609b54a274a31cc165622444a964d2164914ca2d6f1d)
(br 128
(k 6 8 0x16f291358f91f9489fc7e16fd109aba963f44252f352de5e565352dcc193852c94fd26a4ad4b2f3ccb997339ade7f1d)
(k 7 14 0x5491d5bcbc5bc3c276222763b2726a29c978ec7c53845c3d6e7e853cd4a92dc5565efd888fd12a4bd1f65a5c23e7565a9c4bd16b78ebec286ff9a887a7f3d165349276193e9d8890f4fe52444ff7e8529fe8f08493a834c84c94a836093b3fd1e26597570e24a9969728620de6295821167565946a724a658cb5489d4ac9c39893a759632c4a8e22cd0cfb45ade3b19)))
(br 84
(br 159
(k 6 8 0x1871110f42d6e42d3330e231d23a475330fac388bf461887a394e4f44f50f4330e22187117ebec82a3a7e84a63efd475e701)
(k 7 11 0xfd1551b26e3b8449d54e2ed1d3cd1e1d43ac7430e6f0f45c944759626661cf62228f1b7e85dbfc27d1c3894e2150f0f92bec21e7d0fa4a8e31d888ff276a1c3d9632e128dc645188547e4a47de621e30e4f3d25e8fa4f1d6590b47dfb0119608ba1c44cb3184b91d8cc444752ecb619114044050e4bc6c202978ec25e72b))
(k 7 11 0x13d0e49d889c64b092641e71f4c9254761301079a1e43ece274c37d9c4ad8c37d9f6220712dbce3f191051274cc76024ccc311d50a3ef318679a3b118c9191154d51147632f32220d31d8ca0c409056091979905659191a42c6331d8898d2b2b))))))
(br 101
(br 124
(br 140
(k 6 10 0x286a5a629d90fa6a8c7e96e47c4ae9b0f53ac4454a1bf5fe0bb3cd2afd143acc363e8712279a2a12222cb750c569a25ca9ade3b2f151869fa3f40aa958eb048eabe964765f37)
(br 134
(k 6 10 0x11b12e3cd0f1f041a1d1b237734a9354dd1b43d4610e47c6d626503ac16364161e770a8a2a8d26ea94a8a98285793751d0e53a3453aa5632b)
(k 7 11 0x2dc1a51248bf40ea978e96e2571526e2c6571d77a844ac4a4959d5527d0ef3b96346d5195a5446d374a94682a263a11b44c7dfb3114620a8f29ca3548a329cb714743895a1ccaef508a39ff1d3f4a725eb71de469fa8712b8aa0a2568dc163a46dfb374a8ef3f4a714f0516e7791b469fa8715e51a361471d848f328f1b82cdd1325)))
(br 119
(br 130
(k 7 12 0x13a84c741ea978eccc4f6222de3b2f0d225c952844a942ff9c8971dd523048b274b719c80a5c9e9fa8e93c4f67280bfd132312a2a4c19e9ea10e274ceff44c9c43833a75164983393a45a127d4b833a2c9313a8725e34a3a84a5d42292525625911a61a3a58a2449aa424e3a2858658c251f2b)
(br 142
(br 88
(k 6 7 0x12a670cea30ae3d54733833922955ba2c30eae40cab98d6e0c69d0fa1ba2e4e09dd5e3259254ce8f)
(k 7 12 0x9a91136a2449d573a92e47976a903ac0c7aa6b11425122251950875235521099293580d85193d53225ca12028c88f7aa642852640d014597626481adc9347aa4bb2f0a9468970ce930a646d263fd1524516b73489320d1b22d329504c91223c6c23a764e584894f48f9194f65e9bc252e46446eae4e5454d47fcf64ea3a24cea3))
(k 7 12 0x454f5434ff0a33fd123f451c0451bfd024951911b01435333522a4f47d27af580939224f5405197e901868fd2028ccd5feb11123d52a27b23089254979ec7c4e9fa7ac9c25e3e24483938954f6577734843d1d2b146a5c9d8624e8aa744396e4bcf44093227522f59783d4ce8b2464ae4e8f0a33a89ea54f548a1c869ea13ca399d0e434f593a0d6311)))
(br 134
(br 130
(k 6 9 0x2570f49c95a8421e562de3ab1236958409632b3d64e2c692592563b91a1836b27a95d664e691238788b9388f8d93712645a370f3b83191e8b0b147c6e56a9)
(br 88
(k 7 10 0x5147d424878b726453aa68f4d1fa538b787a6e938b71424aa1c7ea9e8f5923e9588328e9ba2c8c9fa87919190d284a3254c8c54cae9af312b5386346c2dc63438549d54f234ae8e20c41cae4f1105794e954689ca333711f2731817e4e8b12a2545945a9c93a3d5229c7b0f69523c464f52ca2d6f1d)
(k 7 10 0xf51dc5da8c1e69528d52234c33cd02194799c45da8c10e57d9e2a954ccd4958f61e68728d862563e12ba89a47593c444694246c4bc7c8dcdd2713749d16499a48d548a904992c839e93a6911e994a8468c66926425ceab08758c84b91b4254e759eaa5471d)))
(br 129
(br 122
(k 6 9 0x49d19232b124f2924e28c992c6ba16eb12c8993690f49c4b94f472964a6869e847a3add2b1d09712f0fa182cc3d6e12c4ea0c4e9664f05)
(br 140
(k 6 9 0x1294454d3fd272467f91f097a193d80c9e5249e22fd2ae2af3d04aabd6e53d2e1e28cb1254978f8b14f458a7a9d27aa92564f1d)
(br 146
(k 6 10 0x8913b5710f4a4993b8a726a13b057f9dd128d105aba124584f63b1f43d4ea92ae2af294763efd27a4743b89d44c161e1944c92a7709d88a0a50c9d8ea265eb713d2da9a4454d608995253b27)
(k 7 9 0x97c450f1479889729c4aadca5c3c1628b548a7116b74ad1e7b1d27a29c97425522632b2244496224e9d34cf52a2c46508d2c6528ea25fb1f2525889921258d16a9097548a949e7a6b25e93a8c2a54e5b89a9faa72dd272dac63b01))))
(br 84
(br 149
(k 6 8 0x809dc8f11d84a5c949514a5fe2ec4f4d2938e91d88a5449d1e4650153ac43b8949dd1649d1e4a48f5390f25c87a4e8b12e47c6e0305)
(k 7 11 0x952253d0b112e58a267a2ec4467b1d1270f4abec978a623ca9a9ca3a3a29e1e8b9e888cbc87c14ee4150f10f46933374a88791a409dc8296c8da1e206120ef0f3ce0b3744c945384c9c6a24be123fd2f14f0f1052d8fd38c9d1623b2f07187c14ef0114e9b8979dca74de1243c7994387cdd1719))
(k 6 8 0x4d51d08d4a49924f198ebfcaea7a8c91949e4a465277a9272249909393c663b11112588d292a6a938691648914344c951b05))))))
(br 119
(br 74
(br 136
(k 7 11 0x1190d23ec944ac4cc7e72f50693e64a8ca741073f4ec2c67f398cbf426686418ee266562241a5129d9288b0692c6173f0939fa7632133430992c6b33f13244ce5eb1d053cfd1222d622c49d4f89d16e47cfd7628ca399485d5d070d07dcfd1b4088558820cee49a0441ac63224c9ca045d8c119d06b14485d10eb15484756e10d1f38d641f51f3ecce19cb79f8b145a37390ce46d462ed1d5bc64d33d)
(br 124
(k 7 10 0x106993045d88d4d45d41bf4869557e883106991254ea8e3e6913260841c5dfa264c112e5d95619d06fd8f9dc4c5fa27c60a0e1a850993050623b1951a844662a4750d9c845cdc869465bd8c5b9029d9291543447a7e456ab1d8d973584ac93faac641e91f19a25fa93)
(br 130
(k 6 9 0x24a5bcfcc110d9c880c94fd5488eadcfd44a4c2a4693ba845b91da18694189ece42a56f1d11e34953253ba56214c123aa324a8eadd13030b716f2530512116a323a24646b727a86b0672f5)
(br 142
(br 76
(k 6 11 0x63a4c3f58e8312624e4e9c83d47f9a576831427aa8c808fd7aa4ec667143818819eb43479272c515aa880c0cf57ea2c33a8620e5e24c499cd1e0d27a94c7fa4d6f3f0e6518b719c774dd271b)
(k 7 11 0x7ea4c2ecb73b9013ec4fe6f2527f1b3f526a91fa5b845aa53942ac414ea99e8458a629c5320ccf672332f2327ad65fa1128b27b1b275462242ee7a771129e8fd7a99c559273f0a324e7b1b1129d04f246767a8a781a2d6e69))
(k 6 8 0xeec10fd808fd4490324c49a8cc18ca0486844bf48d4ae6220c42c9b0324caa9910a7a8b74d61a27a48e331f233033d444cd5fab1)))))
(br 80
(br 130
(k 7 12 0x4742ec950d1091b47d4764a869d4a485dade1a3e64a9d40428cfa103254e888a3ca313ab73061a0d2a314649ade3a8911d275014451e0d2809b49d60cacac9314ad25848349b49193793a574d47493c3672f5)
(br 142
(k 7 11 0x9322c4597c45926770ee30e3218c9b8ee9330e567aa3c888f54c88acac99c65f2830752951e5b8339169fbd532126b75488311e937c9ac459ea86a3620619d868b25e834c87aa335d10661be41947518e230d4788f5bac44289d29c6745845d0d37b992f23cbb1623498d12213370ce84ce484cbe324dc4cd0c45ce5eaa3)
(k 7 13 0x12f0c35190997a646182e9b49d9794711165a693a1754d12b2dcba9d9787d5345da7546f906723cb746df2589469788dbe4a5c44b11f288cbe562b2b14bc97be43e6564265f4d8cc541742ecbe2a2328492f8ad354a23284d35624ac811f4418bb519b49d88bd427e364796e4552342d111128c9065dbe54645cb71471b147919479391b9cc45630d)))
(br 81
(k 7 11 0x6511124e6b192241a6233d21a4950d32891c142c647119e841c34349f3251119ea6a98bf5134721a415119e9112c6320c14267b051070d3f51339034c36c21031a5113eaa67a8c88510d9e9fa6924d131d08558a0a24e3b01202205119ca3af5)
(br 88
(k 7 10 0x43088cf50d44a025311e23d825bc0cf510d3f6464347d21a1133d464fb238887ec750d21a8ea2447c66064cc1f4ce2dcd3237aa2c45a12424a60faf533822e327d4780b73f8c9ea8f2324653d7a99dfa232fd27a8c9130d2fa45bd58283)
(k 7 12 0x2367e98335049aa4d25291e7e8695bc743a92220c9185a3a23284a04c12a53e30449adcd3113e47fa1609f92a3cfd09f20d02c19a8830e649922419a43d52241c2c47a7e221f4897ca1c49a06225ea24d033d449aa53e2263a7c90d23c47a7e22292690699e9f48b87ca1467a393f51d434c63a897e8474b30d247013d4918f540c81a66938ea256e43501131434d2891024490d34bd58305)))))
(br 122
(br 83
(k 7 11 0x46ca51d24f0510d9ca8c8e92b43486a260a2c51d8c8a690d9cc145891f1d041cde9a21b059ca9616c113e5898e20a58a0c939589f15b82962838689d4349522ea307b95a3a86ac63213e27a9cc7d070d85c4446962488958e858a0a8ea470f8688ec3e06b70894688728c8ea54d222e81ca431d064fc45022244451d48e7f1922e81ca562fd)
(br 91
(k 5 7 0x12311d2ee0743097a3a938b858c761a4a43dc7606fb)
(k 7 12 0x23a8289988a541631f94a0a3ec8f132778ec0c8291f88c3488b1d172528891723b030b1256232b052c158247e230d4188289588cad1720a50c958ec0c9cc351f2722e29b2f5296228d2f94824d2a1271797a64c1206a38e8b1132588992c63a9513e7d92f23e562c69b1729a2563ac70952c65631d177d858a7c58a0e3f0d88c644bd8e1070d31e6e0831ae06a33045650663c463f0b)))
(br 125
(br 80
(k 7 14 0x2652920663a1b1109586c744c853a1f0345cc79489e94b87c0d1731e224bdf28a8f914e63a2f11868b11822747188a548b84bc44937ccbe3b1914b7c8f911f1d8d892c750d0954b8935389f10ac34350f3d88aa44be2e45d2f8189125ebb7c8f98a89331c254f612a7731852e329549be425526254b13dc0e3a4748709d8ea542071d3dac61ab7)
(br 88
(k 6 8 0x14954a1427f038691d08b8ea3e331104796e3ac108b81adc8191d4450d45c45e6a94a3b03448a5c0c88cfc2068f9fc5e32fd)
(k 7 11 0xa90a949c6c27ce223c7154c448e9f2294f98cb04b726a8b9039489f88a3afd1fa5b9fe46c54a06fd9a8fd1fb03949193f41ed659e9faa91528ca7c5de7a2a489a3c36222ddf28705b9a4812ac7b88823b475ba2c7e9f28ea227b819113f41194fc45fa812221224fc451d7e9a4e62a45491b1b11b8eadc7cb051108d94a228ebf52695)))
(br 130
(k 6 9 0x18279b1c5189ea163679aa4548ee46d233cd4944c343b845aae5095e891527786d0c214938d854a1438952a12bde6224869c5832b)
(br 88
(k 6 10 0x3cc40ca9a1a5640ec21b495236a9428850b24aabc95a870360c74858c19a88dc263b0d11b48e7e246c75789ca52894663e1659ca5247529a1a24a1c6606fd)
(k 7 11 0x23f0b7e8849528d7988d304449522a48985bf44f95242d02f34390b3044fa1686bcc49d1f85bf449881c2dfa24caf79a352a3f4579fb0b2068d51cd42569528cfa1532b40e7a5291f4fd2b23e9ec0d1a23e2350b3592b3f21652b1c8589528e3f037eca4638c1818b73ccfd12681a35521268913749aa52a26e8fc34a1c0d471d))))))))
(br 122
(br 74
(br 76
(k 7 12 0x969037e8ef85877cb42ec9f8fa32fd8bd648795d809017ea1a26e8fa1cef17687a02bf21a7ea9e160e64d94641a7d2f0fa47dfa86ac62f35020e3e91a72ef23f171072bae9357e85c53e5dd153986c445fa1a8189fc3503ae9037da2e40cf613f0d16e52d3f47c0c3f4ea47c5d4e29c93a2e7f14e8ba6e571d)
(br 88
(k 7 10 0x1f69ac350b45c7d893b2cfb4197f110bb2994e7d89b0fb91a0a8ed0cfd3788b2ae8fc5cfb41a2443e6a3ed014ae46063d75072b8888343c576232b8b8551ac26c8fab89ba190d40d7e31d1741d763b19)
(br 136
(k 7 11 0x25751408aecbc5dc2c86a7d1d3090f2a2578f72b0c7a1a6a31c295072ba8c749319146578fb4f87b22ea32bd061f6779d5424cd7e590ea28d3e2053313f1722c57bed068914a544fd8b87e9d4a57d93d3f51d09b918fd498e69f1477e9d54e79)
(k 7 11 0x10d43d332bd0b10f51c5c87a1643d398689f7ea9c45cf24ad0f406323f423e7985cb44ae5a7ec66b2a50cb81a4a8b9f61f4fb3d87dabe560f3390f2fd538418d620cbf14c649cab27952c744764a9994e21691a1a8ea9d173c89ca051305))))
(br 82
(br 95
(k 5 8 0x23e8ca9c85c244188329d3f0d1063593e43d024260a20d253ec99106a78ec0c27e2246616ef)
(br 83
(k 6 11 0x1df35091a17194469a6d3f51d13e27e223be16872467e827e474d869230fd4fccc77a1b2b8887d3f66a27c8b8eac4536124ad5d9c93a1e5398e899a4e95ce61b05)
(k 7 12 0xac92b23cfb18e819ac8397a0a4bd11415df5d256445de27d0331caecac41bbe5e4dd2b25a84bbe0a6d083a8c349aa9213502809051462065e2568b58c5c45d628582b9f65eef4185b858a0e2eef5d8b10ef99a1223e2f05117959de459177dcbd3e9b)))
(br 78
(br 130
(k 5 7 0x14f033bd1719645c2cbbc53c34d240a24858659644593e8f9a823ca195c449fa5e95c95df09)
(k 7 10 0x8714ea32fc27ca35389f29d7e9919614e65c0c9f518ab94f0314e690a781a657f1d0a743427c8353bbd0e49d1f4351711f9e9179a95597a4eef518999648f91d14e9f93c3427e4eef5fc444dd498b91d43d174ad1645c97c252b2edde23e8313e49e228ec3455d07033bd7e13284cd451e462664f0d11e24f198ec0c4ad2788bbd96b1))
(br 66
(k 7 11 0x435170ef4d94e5fc2c4d97e27b0d5383ea1aa72fd33350a129cd626c86a9cf24344cc0d7f1d0b73bcb231d064f53e45c2eb1d0d3bd4212b0d23cc8ddf3d5384193f0d3bd7f1113e4cd0910d2049fbc913174d861a12449b50d5089e88f34869449b436c744193e4e4d244c354f050fb4353e099424fb32a7d7e2229a9f51d01a516837791d5bc354eb1)
(k 7 10 0x14f0331cef0a751c5c5f88153c2c28d4e10b51bbc51a5e890a714ea377c0533350a318e28cbf86a84d24cc7450932408a728cbf86899272a30eaa70bb448eaa177c444d90b1549b538a78190f136a78b8438834ae2e9b222a74591d4d58e14f1720323045c063291845a9e2f3528e5d8a795c45deb1)))))
(br 134
(br 95
(br 82
(k 6 10 0x69256b1162bb2667d94e9f17629e030b1322753729c833e89f5083baa4aec652b1d05bcfd3785a3a1373709f398775da542d8ee839992b107378482331f3990733107371372b53bcd05)
(br 74
(k 7 13 0x16f470a77984668a98d949f10b0b4c963350cba390332e324d43bd1c4dadd331d12b49d31474b181851196b154c143b96e1cd4e16f3b51ef22c49f4753a27cbb0554f86358cac95a7e4eca18fbcd0e1e68ecfd2785c443cc839ba4e43d2b28af34754e13f1b1432713e8ec7e4a43c39d1df6f9)
(k 7 13 0x535e64ad1f49c4f9e6265068513e34c962212741d1df214ea914f1114eb73ed0923e938693e68e26450c96695bc963a1948199632cc47d14758865906992a85da56b13e88332e3b331322567d7cc947c9373e5e70913e859e632ca30aa834c9f2a79a91d12b3ce628e8ef32d53330d27cc948e96b51d1134a9e0a9d)))
(br 101
(k 7 12 0xaf2a4a728cb1111475460a99aa14596468884c9527d4266a6558a749e92529d024c89baa4b1a6e998e88e89b4fd9c43cf62209b8f93395d9c4750f538a751d377dcf5f22a49a9524dd24a2c64a391991bcca290711077ccd0e26d2b10679cf66ef91199bc7562950a999a4a618a9938f9438af2a4ee08758ccc257474ddf3251523cd0f4da9d2a1dc7993e43cee8b24ec30d240a9d3b05)
(k 7 11 0x8ea0a475629525626d6213695ce60aa508c936a55893d2943ba325ba651116ef91f207ba3c0c938ea9d2afb1465894e2224464a40e6aa3176b14e813f41c4536b15285890a3bcd47d8a34f53e28ca52728cac507111463ed7610ab128d06f94a88bcb503272a104b62ebb98a74a50a727c83ab8abc5cee3e54248e2229cbb1128381a560aef)))
(br 126
(br 101
(k 7 9 0x7d92a02a920249e322a493a8e4b031353fd4626b0158a0aef07d92be42a64a3ed192528ea0b25819190bb94c9492c15de9d09f538bb27d1d9292723b2523afb0b19a9259492529e3b1f818a9222bb1f69f1f68cac5de1524f93d4754f1f05fd1e367f88352ca3afe3e1ff1d9bc95f295)
(br 95
(k 7 10 0x4c4fb1de476067cc6494a0a8e9f32513e3bc8ec0c819de7d8c8a93bc26b1f539f64d64b0380a947c9f67791d3e63e4048da22ef222fb26a7cc7cee4fcab94e7fd0c85a3b013bc53976518a541c7c2ee228ebee0695)
(k 7 11 0x2224453e45d038ea548ea464758e0772162ddcd3258c7e6a2521a63a58c7e0621691824cf2952c63ec70872563e47cca50e330352c044153a528a54f93347c92c5d7648d352468fa960220c88a7c41a8d0523240d2380a954e4a454cf48925288c6491851c06527c90581883889349ea622dcaba94a714a53c8e0214f233ed3e45d115d8a5419dd2aef)))
(br 130
(br 119
(k 7 10 0x13e9d13e9b2fc257094e97f0324a8184fb0d3113f25658a394b47c2423e133d08196a0648d97314ea24197234451640d11538a745e62152236527cdb49ca5331252a592a5444529369094a53a4ac1d4bb54a748ba566229427d29529b49c9f220e523fca3cae128d0752ed52949f215594a8f2b84a764aa11861a4a71565494d4e54252b0e461961a5428d2964b01)
(k 6 12 0xee2867729d2795aa449d5253c0cf908729d27819f2a112b548a949e069d0236536d476562528d49e060bb2aa3494a071d548a3a6f1d7ca542a64a0eea9658639b4508c724b2b8ea554f01))
(k 7 10 0x31ca91378ca569523240e022330331c4650195cbd4246480a332b16e4d9431c632a74abec0e3039283e9b4479429f256818733eaa47d87f9dc3bc0eba958c88f2851f494fb24b354ac4ad1e4a92b24f7314e939ae4a7dc0e02bf))))))))
(br 122
(br 96
(br 124
(br 125
(br 91
(k 7 12 0x4d9770f0275431d9ba5e0ab274eea126e1e12148a1b374bc485225dc5c2ed361857f0fa998c4de428e890cdd2f879255d82ac8f9ea8673132561734b878495429d2e68e21e954849cc4e6e13aa197a4c2e6869ca2e9787731ca72e68f03)
(br 140
(k 6 11 0x5da744ea844093f4bd26ad0f697a6c8787327454e067b20639a3e7ea72961534894e6723e7e20c32e969340e7654c47d2e5644c831cc47841ab572256611cd3a9397c5c27699c7e3a2771f4fd5ac7)
(k 7 12 0x1030f1573731c31d3f470ad30c81878ab9b83bc350f4e41be1b2da391144d8e09ccdd5e58a549d0a3a6e63ce447aecf226f214e60a43d1796ab6a27f0bb25b6b8b8bd6389fa9c4f6a64e6a247482ce6bf3714e3bd1c55525828f24149cc866e8fb1cf6244ad31d174785715a4e8ada89dc476264192639c5e5e21a8788f3721e2b66e25b0d1769da39dc4fd4789b1e869b)))
(br 95
(br 90
(k 7 11 0x979012066f1347c20c87a5851d2d030f0819fa3f030c28194e28d250de409847993e6f0b13741a26ef080c0e7e43e5a2970f23b139b86140c7397adc474de47d254345465a1ec8b20e8b0f25b01b58a2c3c41a8b4b888435de8320a869cca198e8e29a96a1b0f21a4e91f1d0e647c056f27)
(br 132
(k 5 8 0x40d0f16250cbc85c7c879e681cb424562ad25a44d0b92879a266140c73978a5a6e96c2e3e9d)
(k 7 11 0x97c0c4f94251c23d6f1d4ec9c8c921368b7969278692740cfa514b4cd432c844d523194b53a23e93a264f16f0312132a5a3ccbb8ca76ba990e644c555199fc7eba1579ac7e0653451e9b13222122b726a275d26e8c89d509193e851c3cad20e1b6b93a9ca5851cb74ec760a11e50ab6024dd2d8f8a993f27858cb24e9f89919169a1cd485cbd1f13a9a9032723a80ade0725)))
(br 90
(br 119
(k 7 12 0x14793c3493a571121213a47cac0e50e55902ada589f2f4ad06f2066641a760b25133aa861a3cb749e571909f2dd2a20ca327cc220ca31cca3c9d3b2d22286a0a23c8189911416cb39119273254b61628c2aca39bce52d8f82aca3a5c464f01)
(br 91
(k 6 8 0x14b4dd016393b132ca80a3c44e72273051270f21f139383ce0a87d14499e70d9589117a8ec049cc4c5351d9391695bce6ea7)
(br 133
(k 6 8 0x2e457947370a39bc4c52e4e8f8872bc811426f9ba0c31d1749e264b54b8f896c04819ba3c93a4a4fd1f8c91f87851c3d012b220627392323791940bce6ea7)
(br 140
(br 49
(k 6 9 0x49c5c9015091f37057926815697249d1f2b11e6393a08fa8d349d5c91731d3713c99c0c8890249c9d5b130914348f8b843ed6952448124e6ecb)
(br 35
(k 6 10 0x2549111e43c44398539cc77309223ca4c4a8fa43596b109524572284916387709f8fa0d3a23e952744dd135087d53b1d265d0b929ccb8789ba2ecb29e56226b932c515599994d9ba9de681)
(k 7 10 0x79554baad10e4c93e31d26a117281a4e40cef2b1722e69a2e6aa2e6a24bd3f4dc63a6ea12e6bb1f0f6499063b8d61266b5c863a1c9f18e9350c4cae8e62669bc4c49cae9610e8bcfe06127014764e8f0a8a3e2e23e6ecb)))
(k 7 10 0x2e42aca324e0b371062e5565194b4dd0d26e4ea849bae5271310182a2624e56204939ba3c5195a5c8a321a639425ca4c1e6c7499ae262234b4145ca1a1430563c4c584c7a5c7c82cdd062571147495c149c8938ecdd1e55)))))
(br 85
(br 86
(k 7 9 0x1633714647927171059b90528e4e16337849371df578b94c22e93bbd461df1108f96a056226f39899f431c7723e3e47d177789d10a8f146819bb0c9aa7209f20563338c93924f33829130f289a049323e6ea7)
(k 7 11 0xef10f86c4c7791e23e1b0511f4dcf250e0a2de2677a844066e8f909879054f62e9b1de4da4209f3d4750d8996247c89c361e26e93d348ba6693cf51d24f0d82a9c29e7a3bd46126a11379ca9e26102a7589f48985dbbd464d94e9d))
(br 80
(br 78
(k 7 11 0x29ca3a1cb71479292f49e7a87953969279b849985091458cc46f647043946321874b49cbb8792546495aec9b91d4ad1e7794f2782d945d8bb49d375e851e4f3d4389baf54689895a2f2d2872746422e53d1d076182c344d9055d8bb3083ba4c3b8c237a0e2e2dc429769b176ef84831cdc9b3bd1631d2b10f372565dbbd864f49b8c3576333f44d4e5d)
(br 99
(k 6 10 0x23a4351d829193e8499071310544d2f419e7375e9841df059294e44cfa23e9bb0d5a2273924a44e724e52790cdd7b0105364f13106ef828a7216c324e6e75)
(br 92
(k 6 9 0x27b0f4b50d0a7808af30ca726cb79e9748c8ea2e8c34dc49cb78b9865d9e8b724cc327c8b9865d968a2a5a6116e45c8b93cf61a95)
(k 7 11 0xbd0a33e91f45d2114f275e9bc21d461e7275397428d133ce7a26602b709ba8c49e8a96a730544cc249c9b94e27cbb29e4f6b4444a8fab70b742a4e5d9967b0d2223790318d6e2727504996f399bcf4b2ac2828b749d399bc745bcb44e4c29ec352a202531de9bb0d5a8f))))
(br 130
(br 55
(k 6 10 0x9b2441ac4ad2736a3a8f24e95c354e850c32dc65a8cb9a1853c9d1712753c751e2f29ccac53c9c958af28d071786a542ed362dc475c8ef47455d27b2cad1e1769b2ae45e56b910679a9e1a9d)
(br 65
(k 7 13 0x9d13a51a3c3bd1f09126136b1204254ada6a4e1a55d1f1709f18e9b429371724795751c57cdd2786ccc4f9455454d86c5d2a172470c749d728bc345ca3d3a612aaa1832e8e40c5e1a2c49d47a2c77a1e0b19aa548691e9d24e6e23c27632938bb0ca3a4e3bc4dd8e47aa892a733f13e9cc9c93cac8ca4e20617371139f96b93bbd1e15193a72ad102a3a6a93a74939337793585a161aa7)
(k 6 9 0x13ecb10a9b2b4568594d8569cc816589b2324cea2cb868b12b51f1715a11751927376588ba6ead47b0c428e624d8e3591722e77cad2724e9ccdd1e43ca8a72ad3ce1aa7)))
(br 135
(k 7 11 0x9b186a71364654e29cc356a041472753851a6ccb8bc3445ccb29cfa2143ec5c428b13e93b090c3a18facb09d849173e89d61ab449d398f93944cfaa79b85d2b44dd87431135389f61c7d7249c45d7693ac42ed8649d4f3d2124e52753c4e1a83)
(k 7 11 0x24e5c8a39bd0c2651730cbb5cc7c5153796a3a8f093a2ebb58c3415d58cdc58c5cc74d90d204c710327093bcd8f13539f45d89ba2eb12ed3647d2b30c61a557228c47c4d4e9d24e28d1e24d574ae2e44c8f14b44d0249cdd0d13a40962c73e8ab94b63c7c24c8fa5c5c4e8e7376189fa664866f5d23f0308fb088f63a6e86c9d4ead))))))))
(br 130
(br 132
(br 94
(k 6 10 0x44d534084dcad8e9b9ac3bd362049fa254e136812759632ca713a9b98e9b1619bc2c2764aef41cc4a3a6e9284f9965e5bbec4c477c0c3b906bb4e898a4a9c9858ea1)
(br 119
(k 7 11 0x11e832045596a4cc8352cb42e48153841cc5565a93d52831d075d485425d102638a72fece15663a96aa2acb50a9cf656a547852a3c9c8759baacc7509b44be424cc8340895c46aa22e92a576331c5f9072f2c8388b2369bc40d4a104659c66a2ca0d1e20c4bcc390a14a3c0cbb50a7426e838ba5659cb222e9baac294da18502834785292b889b431c9d61c8542ad)
(br 99
(k 6 9 0x26d4a2e4eb2d0a58ca164d861509b44d94211f3541a069d0aca0d020eb315548f2ae6a4dd138581fc8330ce536ad)
(k 7 11 0xc64d96e851427da749b85bcad72478b94dd36538c32c5196582c50b53997310b19590b56a3d031712f7d8b995a2e0bb4ecfc568bb4ecac97a9b178ca162744eae489a3c51e26ab10a568cb56c53c4d3abf9aa7c51e562ab1751e262b49d45e324fe1623c11348a767ebf0daa727a4eae56f03))))
(br 140
(br 78
(br 142
(k 6 10 0x8b27e9f1964f92717f3f8188363964554499449fa6f598b95d49d8e50d3f819b49f822e6f47cdc1451e50cfd43ae92f49c50e4f0312f899967dc5ea29526e1467e1dcb749e870d)
(br 149
(k 7 12 0x12f4dc4be96c7031a0cc33097681d5caea4b270a2a0d3e22c8ba0d6220d875b1533d9364983d9634b0f64f9635d419255dbdc40cbbaca22565112e89522c47b1c23d8eb92a6aca229aa9cbb288b529d021eefb17281a4e834f89b86fab90c658a1538556ba6141975862be9aa0c4d9bd6333)
(k 7 11 0x99a8b174fd0d4845162e4dd3386a422c5599f9cc9fc0c9995749477b0cfb9f9237ba4e30c41ac47da7e2ebb266123abcce7e13e58cce2e22c3798f330bf4594e9f17e65ac64e31c27cb141c5c5f91731d068b106c3242fb97d5449e4244c50cdd8e8181cf034554485d761af3)))
(br 86
(br 90
(k 5 7 0x5c8fb63a5459c3d93e5fa292513e9797e720e73f45c3d93e85c36a281)
(br 83
(k 7 11 0x25495a6e9fa2e8131c3688363d54409722f283639ac4f8ab20d025152a25647368752ac8377a3ca2895272a8a8a811b67efb08939826693d6d37a8a0cc2162408f41f73f49d37a8974f20bf3ee7e56e4e9bd44448bf4097cdb0d)
(br 97
(k 6 9 0x27c41bbcc70c74391e5582e48f30a7c47b1d07351064ad130d1726387547937434c708f31cc239d150695)
(k 7 12 0xf74dc106954789f40cad031425151eef0b1938af26c9323c41a7dee27c409ecef0d1364794227cb120506c724e959de2058e2e436a3c4797e8108141b1cc3252568589b23d6224c3bc8f48aac8a1de65a7c9b2ae95a3ca111e86937436a211eb127e8a8330c5c1233f5162e2ed3927ea2c5c5c9032b26695c35ee2733345c589333dcfd8efb))))
(br 134
(k 7 11 0x3923b510de28d06890a7369161e48b26841976a11e6a70f24191e9f309447991729cfb4fa04799762fc83474f3398832bb1d3cd16b10a74591e4f9125448e9e68b1cd2a14e9f0b14fcacf340ad49992b49e7210e4090620d175d5884754e32e72a1c9c5f92745d9656d4f334dea2a5)
(br 142
(k 6 9 0x1560daa547c5c52957030f729b270b15864f030ea5889320cfb32ea31747a5424d4214e479366d528b54c43ca3c26e774991624d06a13ed2ac7)
(k 7 11 0x79a575d2ba40ad4b292740de62bc6f20ca15ae72106c3808b2cadf6950f327c89408b70d63a9f6730f62fc6f8593e27ca28f226509f61ec9f28b1d2a4dcc718e9f0c779c2d4a2027d98e0f68593e8f3aa54779164798e40429d8f39858539f6c74fa9429cb53592b479397da069a6d)))))
(br 156
(br 92
(k 7 10 0xa789b1c49d4299cac99bbcfb14e49d6a26c4fc9cb74a893ad4a78192312a5accddf3d24a31d0b3bd6a3bd3731d867dcb48988395823cc2839290b3bd4e4ac3dd3f4342c4f91e55bbd8608363c9d0b13e47bbd6a26e27def437dab499a562d4a7938774ac2d53e5290f1bc8353c9cc249c8b256c309f93ad420c9f93a9e7a1de773dcb710b3bd5a5aa9d130d)
(br 99
(k 7 13 0x226968619df0b21713368fb44e3a0b5898c37dd461a3bcc31de835ea843bd8627d6a3bd56ad22620cc21426199916294b77da6c49c9b42e6e142bd8983dab5de226a123d0b156ef5a850bbd8621a5ec9c9b26f0b0f685986ef53890a1a8e913256a29b7d9e4619f620d0b3bd6a20c8b5e877a0cb508f77b0c89bed5a106ad17aa122ca8bed3644c80ad699c9c9bc2c20e4e95a2644d0d99bbd4e69)
(br 134
(br 68
(k 6 10 0x4a881568af27c9b26ea15eccc44c8f93a165b8a32dddeb526e77b0c3b92b7b91d5bbec9b95b93a2657e5630c7796e8526c55cd49bbcece42c20d3745c9cafbbe66a7)
(k 7 11 0x2ac30a8455877a6e8b18543330a123ccb938ee2856eb51ee2966ec303da6e6e4dd2b7b91d5bbec778ef32e4e0cb939ed0bb59133bc7789f65c9c2849f30bdc1eea3379981ec95de61e9b13d3d88327e6608340a7ef32707b99bbc9bc2d4e4dca7256f77d9e4518a323d27528851f6a54d88b2ac8f2d4bd5084dbec3dc779de6626df6615693f43c9bc2cef08bb5a6623c712b6a22f4a51deadbcc9d4e69))
(br 85
(k 5 7 0xa71f64d91d538fb56c842ddf62a7273ed4f03186226939b54e5a8b526ec329d5aef)
(k 7 12 0x3ed5b21079538794a89529d6a56bbc24ea73c8a744af42952a32c9b0f393a16a75e89296aa3186ad77cdc15a6109f569e666458cb0af2dc9a5287b5ea6cde3bd6a1bc5e90b56a0c2f64e77a16790ef3c9ad4e13ead29c90a6cb77da04898a74189aa4f5330c53986791ee93a7e5655c29d425a8df2714eab96e284ad29cb593d860629c29cf2951465094e6d0da40ad4408839294e5a92361ab5de8f)))))
(br 92
(br 144
(k 6 9 0x12f494c33ec618ce22cc33b96f4314ea99862865bbecc34a88b52c348b827def437d84a93f43156ef6189b3bd4ead08b1bcc32c8831be1a08b5f94f27186ef5086f2668b30e862dc30c9f7bd0df69d)
(k 7 10 0xb593c3450cb73bc20d3b359f88687b27d3a839388b98e86a6c0cc3d93e8395c9c2fd3b3599d7444d8e49dde55477cf62e14e5bc8c3d9764193f2786d146194e1072716a2b64a61a5656495274b58e4ad2727a9aaba96c8ddf01))
(br 68
(br 136
(k 7 8 0x1a4c327c4193e61bbc3ee4224ea78b9212bb2777aac908cb44cfb8b8a732d13136fb5e92727a98c5ddf4524226b47546661de20d4f479389ac5c27e7f234ac4d5513f85da7d3733106898837789f53c9ed30d)
(br 128
(k 5 6 0x4d88b53af45e9de730ad1b5de8f24248c92c9ddeab)
(br 144
(k 6 10 0x77a6e8b30c5bbec7d8bd2b4c39b8a99866f1dea13ed3a29cef3ed572526e6190d4dd4ef32a61375313655cccde136b7458559dccb256ef619372dc428e62750d5dbddf743)
(k 7 11 0x4941f6954e9032b0b7539f6659760814ea9c41b2e4f171963ec9aa4ecba9c0c20440a565a48d17164692053aef26e2ae8baec53c9d371de55d4e20d976f4e97915a7321f4b22ebb1de6594f27a2af4619f626e8323cb726c8bbbc20e4e81a9eae29de70d))))
(br 172
(k 7 11 0x4d49b98e950b545ca785a0463af48ba564addf1118e77a57011de32cef45a2e26df627d1d26cef538ef4dcab31d87211034acef4e8b51965f94e9d2b50226f4321e5da6cef5e91731c9fa8aef88895b1cef2f60232cfb0bd379164c46b539f69b23a1029b2857a156c356845a6cbf32d3b4325a30ca7568569cca1c0cbb4ebbe4269)
(k 7 12 0x32ca72d4ad2544a9d456873659271cd4e63af43bd4e5a89b568a75e9a456a6a14ec75eac412753b1de6136aba1c842568991d93b1d2a90c043bc77a3c9a9deab26689899a6cef958ef93b1d5a1dec75e8958a7939ec29e4e1314da6b3319653c9cc24cd27a8a7e1b11)))))))
(br 136
(br 125
(br 99
(k 7 11 0x8330d1307954490d7d361cc7b2c6333301eca69b4a96226c4da0cc39589b2dc26e662de731d89d1c4aea317099d756220c73296c34a873109224b99da62837e85323c485067b4dc7c92a6223b251478ece6262842735f418e63dc64318a64784a9446515b1915a793da6e66f7)
(k 7 11 0xb71fa398a14e95627efd5382b5374525e61ae420d722e5fa4bd434da7dee48d2f172955bc840ef2f4d96e29cb709f329429ba2af4a59625ac8f17289cbd3644cb15b84ecfc97d454b25e2c427cba27d2ab99fd7461d16322e458ceca2cf45c95b2f7ec5c3da5617e4cd2358c654e214cb3f41ed2a4747b89a6c7ea9c5dade8e1fb3d44cb18b917073232775689b4663a13657e327b4fccdef0d))
(br 95
(br 134
(k 7 13 0x12147c264a74f94345c9c2dea7a3aae51e4e0b7278cb3f49c16e8b2167796ea79f947939a4b928e13ea1164770b7a3a17499f832ac64e99ae87ed1c7ed5d2799c8c22ca39fa3e4fe462ec29ce65dc7c4749f39bde6650c5768699c764f19)
(k 7 10 0x13a99424b907ea7532849275cd542e889a9d5a2af332648b29d3b1917213a992467e84ec4d2393a9d3e43cb392f49cfda1c8d1721119859552aa20345a5a8c16b492644cae6ab43938a3c9ca3c9497a4f19147264a790a5e2e44c94e9d93d5626484a4a9aaac9ca58b49a68b25149464994e9191273ed2493a65561cc7f22c855cd7646ef))
(br 135
(k 7 13 0x464792d45a8f227eb522e7998a9c45e3230d173c893c5d6acb13f41879539094dc7c29d0a939762b7178c849d3e3b89aa4f554662ecb24343b785ed2c8b865c5e8b275a895a5461a12b7af5429d1174d9174854eab1164bc93c84f74f94328461c7d2ab9)
(br 140
(br 85
(k 6 8 0x2c63e89b1c14eb1939ef0d15a5d893c4d3e2968344c9b21a0e69f2055aa758c5c1cc9daee8a4c5354047ba2ebba58c328cf744e722267b27c808a756ac64eef)
(br 65
(br 134
(k 5 9 0x45c811398f9de9923e7792b47cef5391f638bb4ae2e18495b2cef256a793ac4998bb4e686f7)
(k 7 13 0x113226f70ee53a4f2b1555893e25423e269f176aaac68a4aca15544aa5f1f5cc5c42cb15daaa2aa9d11652d13539d456a04554c22557693ac68aef15a1429f8b916538ad2ba912868faba9d1738fa549781cd753ea15a8ad2969d1732e6b6d2e3e956182e495a69fab527447d134ae664ae2e298aecbc9f257655a94e3dd2f1de8fd2d86ad4085d2548b8915394b61ab562c7))
(k 7 11 0x2964764e950b94fc5c1b5721d47b30d3aef12652d8625422ea29c9b43bd754ac726624e4e4ccc307bafd76564ccc39c9e6918ef1e6a7265463bdef0d14b4aa4e2269f102ad4ae2e14b4e586b92022c4812753e2055b4577821eba651e45391e6d15a44d4e0ef5d508a59ac3d91d2a5d0734aac4534fd5c83693a475384796c4794e4756a058e23e2471f4f9e68123e79a8c8ebdc4f89f79ac61ab5)))
(br 145
(k 7 11 0x262ef10b32d7a0b153a0c53a7c53ab5df4522e1868f27c39a9ddeb914e4f5fa1729f15b3f7796e44c8eac64f0d1de25449cd2ef0c64390b84af53a255170c39e93b210750eb5d3693aef5c842e2649ddf6927a90ae61aa108113f138b91f24f1329e1a1ee73226589ee850e630d0b2121622e53a3d6261d2c6194f3913e58c9ddeab)
(k 7 10 0x23d025b88f47dfb1714ea2af485a5e2e64e2e461c2c5cbf63e3f4b142c9ca931d8983d91e930d2b795b1c5590b39863c0497a56ad2ac56a568f619010d255902ad518a730c34895588a323ca4a9d02284a329d7b4514e5191eab0a134a5e47b1d06ef))))))
(br 142
(br 140
(br 99
(k 5 7 0x4992a89a9c1f47955a6c2543e92f45d74c21869580a844d50655852c35352554eb1)
(br 134
(k 7 9 0x2ba952a220c7d256babf039cceaea6a72f714e5b9425a8cb12aa7518458ee9d5f89ba5699d5d4d4e5ee99127918a72556e2947dadea2274b50a741a9420cc22952339a5429e4626ca7528bf5ba2ebab1)
(br 129
(k 7 12 0xbf1425fa941bd2a49d7e9916a2fd162d4bf4aac48997e29cb74a8ad16a5fa55636108f24c838b96e1b54e29499518a120d2a32d6215d4967eb714348c9c338ee5b8672dc774cd5c45a6a528a320d32a75fa748f9f6899132c55a26ab1267135391f125a1c9d7eab)
(k 7 10 0x41a6692c9d1305a9435d80cdcfb2747ba4e9a8a749cb52fd3a29d569f07d9429d2e8cb518fb0ab9aa9c7db2d6214658a9429d069d2ae99a6aab4f80df533a8b0a0d628f10630d4225647eae55e6a8358a752b17))))
(br 156
(k 7 11 0x24a23d8631d3618f1310d999e54eab2c291a6e44d035580b789a26ba29667378687b8a1cce26564f744cacb0e173763a8426453aae062969bc2d136391316f3d43e1ab509b2dd56050d1d56b7819370733b94f4708f4dbdc5a93d22542b7868a3c4c8994a9b14789add8efb)
(br 128
(k 6 9 0x14ebd16a4f892932bf1272dd620e6b74cad6068f0f749d3e12593afc93a9e06ab0c3069aed666e29d564dc3f66f595256ac7)
(br 144
(k 7 9 0xa70859ba86c32870d1174d94eab21a436663f4794354e1032ca7493a670d4cafc49d8e29d3744d1222650e069d14e81b1eb22ad32a105b9329d9785bc3caca6737a191716e4ed498b9ee9d22ec74ddfafb)
(br 76
(k 5 6 0x2f45b84acde171714e55ca77e847a8445acabf5bc0c255362dd422dd6b0d)
(k 7 10 0x7d95631d428926e558ab3ed8e7916a1fafb2847e96eb54490d1f6c73caf45a84de6b575593514ebd3c8b526a29d7a79ac8cb29c4d94eab206bf1438596eb516e2de5e2dcc7a1bee92b10b78b8ab8198e2ba42a6d0b2de1a3f49bc8cb75e8aec5c5a85f996594ec0c509f62b4a75ab1c2d53a63af6b214eab0b729e06bf0f7ae8bd276a2969fafb2164fc86afd6e7ead69269))))))
(br 94
(br 125
(k 5 7 0x86a07210651ce5e32ca77e8f74bd6f0912f5b92f2dc9bbf64317)
(br 90
(k 7 10 0x2970b1462653f23247012473921e868ef8b8ef858c780889a16c79c90b3be12a12124e509799093f433a035310986a7c3f662b19190f40481883404f3a5c248fa1e206469bce616a724e8b884a7280a8c7ea9e46cb)
(k 7 11 0x1132730d42484c5c808b7848b714a5bb1e730b2025b4b742e124261a564349872125e4bd6e85c253b23109329090a798a4226c53c2e12659b91f26432cb24ccc426ccba5977094e8c342461a124d54ef321317868cb29c6592742d4f370c36589bbcd4f2114e32e2f0d3c88bcc5214245beb21a4c3908acd2cbb84a741874790a468bc35430f)))
(br 88
(br 140
(br 154
(k 6 10 0x1de91bdc55ddf1721a29dde52d571563bd3a63a1a838bd54ab9ee4bd578bcac254ba28a55bbcc73e84f97e8f2acc756c04818a732e2f0f)
(br 166
(k 7 11 0x2ae1ebf47c809315dbbc2455ac72bb0d1f63dc9fae815b6147cfd2781823e7f0349c20d1e55d75de2ae53ab44aaed2b86c8c9ba0647d37868a763bcc13e52c35064788b21e8125641a95360fa1e483528ea8b07320d4a9f127418a320e1e815388f1cc6f0e6b50c743656834a84889b23d02ab13e63a1a246612452a4ed2b1f70f40a0d5b17)
(k 7 11 0x40c9f3bcc71e68118e43cf340a945da1631de69508f2ca426390231c815291740463bcd2afd05dbbc8b05941c5d3611f17206919574ae2e83659233cc79d5d7e9d10b53a562fd2a30ca70c253c2dde25ef363881102ab15d4f98e4a95d40a0e2ead18e31caa5b92b4dcc7978cb4dcfb0fb4ecad0325e515557ebbc29cb7778ad3ce6e93c364765)))
(br 132
(k 6 11 0x9f2049ac349b93715740c5d1e55d0b1166389f22e46fd5393645ddeab16e435fafb0f307d859df4d262fd4092386996b520627d0316e23c8b7e839916fd21e4fa6cb7abc3646435e6bf)
(br 144
(k 5 9 0x65b0c65c5ca722eab0a72267ea1a99ae865c3666265e6bf1367e94e7b96e13753bf62efb)
(k 7 13 0x31c3bc3f4b7a38bb93853a4e9f77a644b68e29e4eabd26470d26a818a7869e70f1367792353881a9e1e26eacccc2050d3ca9c918872dca7819de48e1a995f891a7d0f5ac2c2567a2d4fbaea5a26e4d94e5547965c3e6a4dd2d0bb4d95510279538409e5970f16efb12a3be924cad69b1708f97f033bc5ab1e163bc4b56a8f0bf29e0677aae4701))))
(br 82
(br 154
(k 7 11 0x8ba6e7525a3bc739b8539b5730125e4bcf7958a779a7430c97997179b91714ec35ca1a50c42cc38bcdc4f90b494c3a18c38fae4226a74f9870d41c3c4d94e7788f26c89a9cefa988ba3ca76189ca048b31c23e1280bbe16ab202406328490343d19406a640509978102b9436cf092ae65a9d3e2122331f53a7de629c77c24818f33dca74fc6616bf)
(br 172
(br 133
(k 6 9 0x55a6ca723c8f9debf2067798ea103594e5fc0c424daef92c0415aaecdc8fcb58f39053a0d5a8782056e53afe063cd016392f4ed3f26ea594d9fc05df19)
(k 7 12 0x812e492c050913f1925e15b433a897c66ca8092f50d3a44d3750cfb7ec8423f017e8fb5bc0c5552b8c92548602ef1378ca120a145cbc9f21ec39082dca7908a730e32b98191325f1963bcc97850cb5de2d5fa12d4dd43513bc7dbf64243c95cbc4192faa89b20c812761e48cfb20cbb95a7c5d92faaa1e1e49595b0e3317))
(br 140
(k 7 10 0x3dc3bd322072b40d948492530d2b0109f30eb68f87d9072fbc8574bc95a1e41a7cc321e13e8330e5681a8c5c6390d31d3e26e8fa0586f318e86901779030d647b1c80bbc79a730d1c85fc0d0d12d80bbd325750343c81bcc8fa0686ce5030b)
(k 6 9 0x63bcc47d8f0b45c2d656226a12d6168ba470d081c7c31cef61cb6161dec391881c2e4b011234bc97c5d6e48d177e92d7790302bb3989a866ec726e17ead2ed0196bbe1709))))
(br 76
(br 154
(k 7 12 0x2e50d14e7d0a73beaa799769d12a5c8fa27c5db2c4093ea74e9133de1b0f07723d0d8987745c868faf74d8ef4848593f1353aac0f353a130d0f38ca54c24843bcfb193a84daacaaa5ab917247a5602233033bc459472f05c90689964657e90d779032ee329f0fa4789f22e621eebb8cc2d3abf)
(k 7 11 0x11940498a268085d9eefb406329517e4394e938bf7e8bf5bc0c4e63213940c734ac6602ef21e419762d53e232951deb53091923295b2c344654e49ca7202b75f89cc661a0b78caec8687d558b94dd0d509574dcb75ace49ba5a1f4b78c8b727ea791c05df0b12a5a8a1142952d4c22aca13a8a12d6124acbb2d45d8f23790695053c3c20d3e61cad2a612267b88343d2b4a9d63317))
(br 95
(k 5 8 0x79c2d21539e456ae42749f13e85a9de71910b5393e3e95a27d0b2623ecbd3b09)
(k 7 12 0x53a7cc30fa0ae615693a4f9871742c47d4e2b5ee23e77d5cf729e17390c342e6e30c3ca9e3ef30c34352a22d1732d4645d0930d5a48513186955c83ea3e86c6513538ad21a9b32c47d5a2b596c311f569194e61aa73cc3c9ba26779ee1e54e226a74f88f29d8643d190efab94e47b0e2e23cf70c329d5a29e72791091f4a79cc4e16ab))))))))))
(br 92
(br 136
(br 90
(br 119
(k 6 11 0x50d563e51e61d2ca5a0a898f744d0549c9c52ce62fd4b6184ca92971ee63d7d272f031d275f25e0a30e972b1325384c9034b274cb4b8854587ba3d0b55833a2c8f618a18f747c549c89d4bc7d3f23)
(br 126
(k 6 9 0x32c27e268f091ae92325f4b408c311e4fc8ca6c652b1f276256521175597bec97850d072f8995d079a5a04a6841b0c93a5a563e2729512b297db1c29b1f24ebf266f78c9f617f571024fa9e470d)
(br 133
(k 5 8 0x23e89d2c44cf61322ed2d1e213495549395597d455a47ca5c9e9af90bf2731f3de3255e470d)
(br 140
(br 134
(k 5 8 0x11749c4091e4c92731c973dc7c29c978fa4ebf18e8ba4f05266f7)
(k 7 10 0x3e411e81638c79c825c953496540b1c958919784ae2727b2be6a2ad25694827e2661c5d2b24ef9a8d348291f23e7725c20e3e20c9747c9d2a20c93256c311e47d3a9f02eab6a24ecbe2e132348f640c9c177339f89fa87013ce4f134bdf260cf74bc3591e38cac6191e57cf64e65f1f23e959053de66fb1e620440be51e13a8397c4d8f5d))
(k 7 12 0x7713a973dc89a0a7bc348989f274ad978f77db1c29aa8df50523e47a9a9c83d91f4ba89552a32c9793f138b81ecaa3cd3412a7ba8ab414347eba5d3da741ed1e9c89d89c158e2fca68bf9f8a69ec4b95649ab4254ab31a3ea220c24d2a8f2fd3b4b7c84188531cf64fc161b27)))))
(br 78
(br 125
(br 97
(k 6 9 0x13f11f2b4bc4f98e3e44bc8e9f28ec73fd0c9789531e8b190bd17aa72167e12e9f97bf414541c5e0a27c63a1487a5cca0bb2ea7c5db1c4baf4f335)
(k 7 14 0x1ecb712f51d2e6307b4b94731a7e4855d2ceb1ab745545158b95d1674bd4656950f6398831ed2ebd0ea25c8f5d87527e18c7f17e8eb14184bd1cf6c707320c975e8329cc3f52e834fa641053db1c3daf49f4189aa7ce6a722e7b8f729c7e99e8e19441c14a14290f3dc285627b97f478a895c5c28721aacbc348f64d96e2fcc67ed1caac3d2e8b))
(br 95
(k 7 10 0xa13e4bd0835ec24778ee4f89f5d89392e9f41a648697a24e49e1a834fa9c25d2a1fc835e9de0f7398714ba0c8a92e794fb0c9388694323a392f22a9f8b7cbd3f90a132321a91899a1c9eaa2843a9214cd0e1e8b)
(br 130
(k 7 11 0x931d4692c4bd1ec4191e50a2c44cf649d3ea710f3dc9ac5d9621e973de8677b0c50a863be2e1de9728516286cb256ef6187b27c77b0d4f210a15b86193e5922625c838ba3e6a2964bcd52f25f1311e5555d50caddf09)
(br 135
(k 6 10 0x30e2ecb4ac459323dd874314f1f04fa57212c6aa2c49904765b0e8629cc38fa5c27d4e23ebd04d48e9765a7d86791166194ea1)
(k 7 10 0x23ebd254a1a3e652265888b90a1355256848ef2f54e27d2b619e45e936538959deb14590b3bd86a11172550d30ea249cbbae9251ee93a2ca713e9912a2569625576c309f93a5e22cc34a91711727589ef5d41886ccc6190d99d4461a2f450a730cba5884594f274bea35d09fa2a652f19)))))
(br 72
(k 7 11 0x1571729c7c9de639744bdf65587d9d5426d1defd22a7e8ab1b4fd4588ad3490847a7cb18bbf5f69520a2c482c252e5f955465321630f2fd0518e7ec647c9deab538103519794d545629520a1cc632328358b1c486aa8cbe5f6ad22e4c8419168bd548b916798789922c7912345d557e1df0917e8b828b717e7b45c8b508fd32cb71365b9fa950979a8974d8935b848cce5b92f557ecbdf6bd)
(br 66
(br 130
(k 6 8 0x1de7b1276392377a9c97bec436864ad2377b0c8b8b15398631df61deb124ea727efb1ee77b0e1b2111625f134addf09)
(k 7 10 0x958aaac62e48479868a712f2c6aa8b77a5c30e428b95d30dde30e1aa1045d561a22661d552377afc4b97e459174ad2123f09329173c8f71365d50c3c31c90be4651867ca84da2bd0922e9fa12632724fe42c709ac858e79568639ef21868950b141a2c34921588ca1ec533cb1dfafb))
(br 126
(k 7 12 0x2ec5e92132844af6aa22cc329c4f95b173bd0d286187178f8b186af4f2970a5254caaa8a730c8b3c8995dafc3bc58c352e29cc36390d2ec86a2cc75285d92f170c3638bb8ba3c6397645c58ccd2f0d4ac644fa724e52a1b4795688b28e9525e22e8ebd0f2a88795eab499a5e45893089454b1bfade839da7d2e11ec31479a8a79cc4c39858ab4954188f61c7d8e14ac722e8ca5576fb)
(br 132
(k 7 10 0xef5dcf48b93e7798e6d1136387c962892652e31c87a4689a5cda8284ba7cef2564adf6c73cab447cf2829f61de791365bbed8e1f6811294ca841f695ca5426d1f61eccb3f887d9d1f85889a5705779e52ebd)
(k 7 11 0x25d0f3ec558af22df629cfb29420a1e16e897daf52f550a5252bd43c94bed2e1ed76a10f632d4a3ee1a17e65a2c49cf6a712ec318e4bbed7a18e2c52ea7176c313e4d97627d5150c9b6390f17b514bbed5a79095045af5322428b52d552e12e45d561e25677c8d425545ea8450a54a1bddf64acef45c959de32e2e45e1e45df66d14e3bd8645d2b7dab45391f29c61afccb3bd2e7daf4f315)))))))
(br 124
(br 121
(br 90
(k 7 9 0x2a9294ec4c569254ec14494f613e831ecba49c8b31cde534569292ed45030b1512444fa0cba2841ed425dac889c9d1f0914eaa3374bd2653482a2c8fabca695a57447d34bb5140c640d71325f1523e35c66a214b8ad84568ba29c27ab45d899154a57f514091517e82a274512f8ad46028d)
(br 132
(k 7 10 0x85a144e90b429294852e5d2270d08d26a5691b55226a190c3c6589d13b2915f4d96e9ac866e2449d2149795894adc97c2d3589c14a3a52235299b88d9797625ebd20689a4a44e5e9ba35222841ce6e8f4353abf)
(k 7 12 0x8797e465272dd422357608d4cafc2848d539870f15b194b889a06bf2bb0f2a319143aec1522045a5eaa4f4ca5091b0f15b0542c842bc975691f4bc914692f1968b30c4ed6251e26a787861a5c53a457f1521a11f58c5535061a0c8da188d8f943218788f2852f10625c638f94321142951164c986b18c8b1083a184188326e666194e5d50c860a4848ca0c20c738fa9c4663e47b0c4f9068f91e50c957e9d)))
(br 101
(br 90
(k 5 8 0x4042ea4495a1e80a0412f13a89294548c8bf8a87789d452225b0f80a34ef)
(k 7 11 0x2342362ebb0b245cd6264c3a192f7da5c8b8952355e2b4952352f151622429756c2445d7645d1a4251711aaf8284191aaf7d8814048b92d0ef97d54b24bcd622cc3a19437dc852e85113121aac5e322652542484c4d7e22e8d12122d179788f5525a5751743878a8c5c5451aa399c455514692f8ca5c4a52da392144e6e4850997addf691))
(br 91
(br 72
(k 7 8 0x22ea11565f9cc5360a26cef97a4c9fa5e4965703151848a74269a4151992c4c4d97e44cde234ab10f39afd1622cab1623be42734cd0c9ba8e26f13a692140c9b98e862126340c9088d2f45da8a4e5efb)
(k 7 10 0x25d0f1434bab44b9427d8fb2be1e142bd8089756c5450849a5d0f46897a5d5b091094550d7d8a722a96a42fb569094861e43d051164ccb602851090af2ec954216550c960a28f254bdf650c993ecbf5691320689bec4c8819ec8b7dd0e1e9d))
(br 86
(br 151
(k 7 10 0x8313b052fc48906484934bc5c2fd3a4848ac644b97f2d48a648c891968af107172b24d6aaa181b60663a8a5e42fb1f623eb14b97e3ecbf162978284993558a5cb0a14a6839beea29146c2457a120ce57893278e71911f15a892d455191153d9154651349d45224b447e5a8ad4602b5)
(k 7 10 0x414b52fc2460a2457e24485c056a6b09d5f89ba970126e406970b5ac7c102b52acbf4888297f2d2769b9539fad6028f1224dd3f908c714b90c5e3223e4166f219abec4b8bf25a4d5f697909211217d9872d428c74dd4719c20c7390a5a994884c9871926ea3bed0528e48532971f64c91561afd3a465715443dd1c92a5b011018ca2a96896a3e93afc464cf13a8a056b43))
(br 146
(k 7 9 0x4b4469761ad224ec640ba8397a2646ad413e8d5d93a49c8d5aafc48976a38ce13b198b89d53bec5a93a488175429d0ba4091a93ad65625a0de9d8285d5aa442d63231e3e4b62e4146f13a9393a857611b151222ad0b2d23225e8fa165d9692d46ad6028f)
(k 6 10 0x44d1aaf09f1cd1a9112e7d9065fa74b516a2d4da51cbf4e92c4e92e5a8a6818fb2d4779f647a5ce62d44853e9d419743684ba165a174ef5aa042e8915e93a203193bd6a93))))))
(br 148
(br 121
(br 134
(k 6 9 0x2867290c1429d0958c8c958c72de0b3f097619234654e285515ac7c22d51909fa2c47e986a507a8d848fd4258e0c758c245fa275120a3f4994bc853a21242e72a15456b37)
(k 7 12 0x11316a4ec1515226848b12128d918c35f842cdc9d82c8425d6a2dc8c94755cb782a745568e1dca7aba365620b4713222d6b27659198f8a1a5d3f14f1f5fc0c29e168987ea572f8c8fd21684a26b5242a19b93712b4792150a760ac7))
(br 126
(br 128
(k 5 7 0x15b3bc77a3c40e3240d6b4317a2ec84a5dde264c3232a78198e1024945f4ac0d6b1f)
(br 93
(k 6 8 0x5fa345f9177bd44132bf819de9122e264c38fa46424995f8c73dd177dc849998647e2e3dd177d919779193ed8eb1)
(k 7 11 0xef50c9196b1f11f4be0690bec6385ac7cfb8193d1f6f78684598e31d1afb909430c32c62e81c7c3dea231cc390846c8c4b98f2d58c345452a45d0d7ba5e21a54606970a63db1d62fba3a0c5fa4617f033bd1e12342d7ebd3bc5a97f03a184247348d7ebd3bc5885591f4bb1c5c2ae2e17f654c858c8d19538bf2556b038f88aa2c2dd62063909ee8d2c6c7170b1c5d1abd0a5c7d4e5ba2ea3c0df691)))
(br 101
(br 94
(k 5 7 0x45480c242c4bf2130541917163477da744b913455095f846addf691)
(br 134
(k 5 8 0x9713b052d44e56a51cf749e422949d0e2b5a8845a7562832a215130a5562bb)
(k 7 13 0x22eb51052961224f0345d6b3d08b3bd322065f9f691405025889930d1722efb4a90130c58aed4a20493c0d6b2d12195a0245cfb578a8c5d761864c9f70345c4c91661a2e7dc850a1031710280c0d6a12d4c8975ac0caac5c8bbed228d1de3bc2fd1623c0e86176ef0b181a0a9aa2c58a551e425132465ac5c24e5bd557e919131214cd0e5b03257052c82dd62910bb58a55f69d)))
(br 91
(br 72
(k 7 9 0xc717e50975052543bc4cc0d7e4260a9d1097785fa2ca78192f2862e2854390a3446a0a22b254257e1ec6f45c4d97f0950af48198e4e45d1634d4a8458f6b1207054e845c5cc722e22e5f03468459268d1ec40e4284cbd7afb)
(k 6 9 0x53c4c81a42fb10513aa192a2e24258a342cc1446a4a4165ea1848f72c44bd7b092124be426d12f90a14a39059295142482c850397a75f72b22691a0a968a7908819de852064adde8d09750af61301))
(k 7 10 0x20a85216b51012956a6d2122a25dc5c80c0d6a2a27bc543ddf682c2440ad58e8d05f9eebb31d1a4260a9d0a1216b536848c5c8bc0d1a17f034e850cfb7b97e915e848c5c84bbc8bad449d0b819df2d2724aa422074748a343ec48afe06778bf3ee429d212274915f9097daf65e99)))))
(br 130
(br 144
(br 121
(k 7 10 0xa1a44555164dd8e850b22448e2be4a51c9f31e126186b53ab45093512b53c9c61d0cf24948b2844be4a2c6674348af416246d1d2e63937538a730ca3ccd0b0d26e9589f1628b30e8624e6f30ca1a2c63916a7509474fc48e333726661d0e1a9d)
(br 101
(k 6 10 0x4bab4bd0b15691a204952355e29480a568d0d2ad0fe46af52e7914a469010c2808d32f30d2e20445a028d5789558a143b93e30d7a13ec3a1822e8627e4a6512792cacb222c4bb0e1a26b174ddf69d)
(k 7 13 0x1372b3bc48cf29f95e43666436d6a72569b87977b0c63879102af9b9197bbec20cbf3589fc65357dc944d835c24c3958975f85912717424c3778af25df72f0ce2ecee20dee1a4b14b85d93e5f9864a59c18cbd4bcdc39906f77d8f727587431268187da3672126426469b06b5552eef10991a06bf2844592681bee5e0de5fac481a5f251ee97bee86b7)))
(br 132
(br 88
(k 6 10 0x514638fb59d0f4bcd44b8ef31d2b47d249688b91856a041f68b4293a56d265eb704f917354e97acb2564de32f3)
(k 7 11 0x24b3d1f655d23494b29d13a11ac73bd5a40de62b49d2356e494fb5e842d1f2513f4de163ed1a5eadc8987795892a6abd3593747bcee2910f317a5ab2cad16e659e66b22e95aca0c241ab4f385a3c2de7215b3f51e4afbb8891a32f31e68b2461f6912b65eb70569858e81c96c281206639023bcc710a8109d928919caf56e2348cb1c4f6570327a9caf5e6a1))
(k 7 9 0x22e1ac8f539f6ad061ac55a18645ac596256b11170d79a7413f5d4e8910af9ca055a27256a059613aa140c2051e50b1c9cc35e6b5056a9c5689b20d7b2524a4958e77a167221463c9477996c3969252b51925a103799c88f15e9592a342328156b1c9c82ad032da192365bbd6b01)))
(br 154
(br 144
(br 121
(k 7 8 0x9f4bc4c89b12e9f32853a7cc33cc3c1e427d32975689f30d1f4ec641ed7a47c4b9ed322745e932979785ea5d86274bb29c5e9024ca5d3ebf14e8484593b378c91340d7e26e59187438790140d1909761c3e3e8d)
(k 7 11 0x9d06b489764ea34276324dc91bbd1f4691f202ef4b90f4057e25df72f042a364aa18a1a3e831228d22e8491f3bd32971324257abf0c340e2e4bbee5ead2260d641ac4c328e998f9562ec318e655506b127c4f99c819872f7d94391bf4938a52028110197a64405654ca444065e3f47961af52e0bb35aaa8d18697a5d0f11a588c3adbee2ecb))
(br 128
(k 7 10 0x4297a468ad30cf222642a3479878ad0f353a34998cce425e914c9872d23e2ac25e3e93afe162fc8b17e2af1f46c944bb0c2be3e11a7947a9e46fd0919e42f5fa659e71313791afcb226ebf15a4bde71904bcbece25e6f2335825e5f1948c63c4d1f09)
(k 7 11 0x31d5ab115a468cb22e7d93245d62ad96a4417e994889727cc718e27d332f0fb8bb2d629d10b96a323f4f3468f35f89f15a7e9e647c2c7d95a3edfa79a342351979afd22226799134bd970f3ec122bd26e8d92afea22f4ad11995a3cfb09d21b0f8bb2c6384291eab8b8215175591bf56309)))
(br 94
(br 132
(k 7 12 0x3cc92a5e9b92f4dde6bf11f85850c952179c3cfb2161ee4ba6ca4c2e5e12e589329b799962a72551425e268fce5fa25e972fc8997e35a344ba856e3f43ccfd58a0c52522bf0b179a727ea5c44d37359fa928489ae728db89012848997e115b0a34a197a44799967eac69b23)
(br 144
(k 7 12 0x4bdf6ad32c879f63ee5eb712e25d5a4beaafd22622686d1c91113a38c32665e975f8a124a8d30c5091a5888d61d1c5791611697275365bd661ef3103359427d87dcbc61d0d5a3ecaf8c3a189f93a7445c9922e4e0d67dd846f469174da5d962843592750a2d3313a46a4ea77986b2fca129d1728697bed6e09ba2ca745d2e6b0c31973326697aac3409fa1a5eb229c672dc97aabedfb23)
(k 5 10 0x48c2fe4afd0990812354e3f5869709924ecb2dcfd359428b10646abe4715)))
(br 88
(br 132
(k 6 9 0x9d4ccbc90bf431e322347ea2e46f30b79b9962953e3f489adccb408ad43d193cc4f917238692f7791726e8ccbc9bbcd8f4d)
(br 144
(k 7 10 0xfb1f6ad1f62748ba1b2c9b9222dd4e3dcb745451d3f4dd16a7acbf47d9372329b9ac33c7c9fa7620e6efb7ec5c4c9861429d1328d22afd459f625c7ea0cfb18641c3e2e274b70fb4ea644c9867dab49b9f6fdb2cbca396e7e8b75f8b726463a9c8b1172f8c84fa64a72c24c9fa8b9183ca5c25cb74289b3cc3426d2e4c9862329ba0d169d26e4bd2314e45cdd2e5fbf6b2f3)
(k 7 11 0x5348bab45355a2b6463bcc79783cc35e7150c71963ed6f17a6a445b85bc364611586cdd2721b176592d57445cc33ed5a9597830d2b0331c117595466e99c35e69d2e2aa8ad245de13a45984798684bab4275064ba7c998959daec25ca54f922255774d8b92f40c9bc35e6fd0f38aa5a4650b23e4551977c8dfb01)))
(br 82
(br 166
(k 6 9 0x117a8bf4778a15d8f3458f363c548a895a3c86b2c95a1af3a8ad416a9f25eef1e67b91997b1ce21de995091917f233bc878f3172167b937979e6c740c248a9e67788cbcd8f01)
(br 144
(k 7 11 0x9b25c97a86ad07dcbd164eadc6197645877d949f12d4c9167dcbcc34bb2c12f674dcd630e8630ca78692f4dcbb7dbf45696e3ed25658fb0c3659f70f9789ba5c4192f4b9ac5d93e61a5f1f18e4fd3b4f976fb7ec5c3093253916116b746422e46fdb284ca5cc71fa8b9790f31c9722ca74f90f3f44ec6586f3)
(k 6 10 0xef22ac716a81206868ad0b547c9425d5a5dbf62e06b23e5ec723f03435e7512168b896a665e2156e4550d79a8431e16918819df238a881c9477cf56a40d0b23e77c8dfb01)))
(k 5 9 0xbf3dc954345abbc77c2c4094248c5c1d51544c8c96a879432f8bc247b97e858854a88ac8ddf01)))))))))
(br 132
(br 80
(br 91
(k 7 10 0xbb2463ce6ea327279ad4808931ee267790f404ef2024be1e79c4c809e737518ef28c690d70b1ed6a81048e269bbcec214794a5697c4e221ec4d97e26de66d92a744bd2b77835d1d3f899f6273131e63cd4d0d73989a4e6ec7)
(k 7 11 0x9d1fc4ea6cef1372061677a648684952fa8c4c95a4aef1062270b3e4899072f4dcdc4dbed8ead21e21686c3c85c8e3e25f052732324697c3e2613a86c3d015f88aab50f404a8a17252521ae1686ce66e4a492a730512980929436733777a8c1de26538aca9b2386913638b11eca30c228e728d1463b92f29ab13e52e9b0a592c2e6ef3))
(br 95
(br 72
(k 7 11 0xcb28c5ba6c48eae19e8e40e3e831965b891a3505518358ef674c5e647c519653a1465bbe45bcbc7e96f230ae5b8b73bbcce73708d2d53211fa5a46831cdfa4dcef659135b89f9df4b5195728ccb2de0729)
(k 7 11 0x7e91a4f8879e43cbf49b93748e1af31371e70d3cab52e32cf34eac4868799ad0d1f4f240c8694e7ba6e6126f013282c4779237ec04cb37055d62fd91891a27474dde70d203294b880a2b371e63ce2b0d203295a8459947716e30d2f0f1218687798bcc859de3cd2f3e50f2c90b3f63e26ef386a0d3a99))
(br 101
(k 7 10 0x26a5bcbc1e4fa12e3ccc53a122589f4a88f3319b84e87f3cac61b0f137489377e8992456efb094a5ca33988ba0c3cab44daec45d069d58c14405323ec7d488a2c3d1712280cbc48cdd124dd177e91741448cdddeb5)
(br 86
(k 7 10 0xf320e6e31df69123e8990b1fab19b87eac61a23f4511f85cdc79a6b0d8792f12e31e22fd7d9e42c69a9aa8a408f38682dd233715e4dd468104bbf5630d918b1244448c225d62489cc5b95e810c748be5f68d044883a8a44919e6b19b81f66e545f69140844cfba8a444689f419114bac58f05)
(br 83
(k 6 9 0x7e885a4a7ecdde60e6b55ba2443e8a1e529518b520a91a3486c3ca6cdde62349492398ad4fb7eac459e161e70d1e69d468971464ecc485c7c235e65bc361e13efd2ddf699)
(k 7 11 0x244b1264489624cda43cd624c9942456e1e6b124546123371e6519770d4ca348689bbcc9ba1a992dca221a89a6eb726ef34b844562a3162f313751976993284dd2245cf725d02a324a436264366eb70739b93186a651b0f12263846a45fa2447baed322649ba4689a5e91097a46268d5bbec4b88325d622c47ba6e4dd2e91518989f63ec7a1dc7325e5e915b82dd2258cdde705))))))
(br 124
(br 90
(k 7 11 0x4ea84bf1545397f0b24e44488c9d7e4690d25443506bf77a648094e4457e44487a02859de6524a20d0f88a7542a321a4e913639372a258a354e4dc8d5fbcc43d1721e8bd44e61768a86fa8ac61a435decb19622280a2d7e2724dde6a71454e516446a2cb44839afd220ce203374a67e65126c70ee438a5bed133da7542b7)
(br 78
(k 7 12 0x3cc99444908939e66288a9c122b73cd3653c140a29b88887aec91206a75bbec92a2212ec37988b3ed6e43c7dc0c5ba22a328e8891586a0ca391f88b0d32bf22e41537928a710f5d92197bec82a6e309f64165622efb5da3b255b84ad4382a1e49d0f44e6f21798538a7a2c3c5bbee22a1)
(k 7 11 0x10515a5bbec4a57e23494addf6990a322e6ea119629ca18797e32e5232cad2866e445f63cc223437dab58e7905ba35f65f888a9ccb3ec88afd6222f0d21acb23e86a9cbf14365becf217645d46799e4c750c54415462fd6e2dd16484264fb56c54f228ccb12f7dade5227e9b24c8b226f32dc8996e4d87d56c144455a45d375bbed8e91)))
(br 128
(br 90
(k 7 10 0x4e50f132a48a316ea132c65a9e73232724e59705051916a19c88b272b714efd448a324a8aa72a11ee45afd33370b7508f30f64bccf1144b1c4ae2229cbf5b87bc9d0365885a649fa8cb731c5196ea7206cb9c8cb262bf47dfb29)
(k 7 11 0xbf08e30ca735c1432c9baa9234691f5fa6426ca7519e64c89cbcc990a730e724ca8e6e186a394a844e5429b98f151425f90508d2844195f059ccdcc714226ca182ca64a43c94a341ed2f8aafd329109b32e52618812bd4e29cc3265294b845a6446848cf7329847b916974c92548ca57efd))
(br 136
(br 80
(k 7 11 0x117391323be727921e9cad420e4214e61ce5465d9224e4bb45c5bcad6b291232fe66539f620ca33cca2aa27ba5c7b879a2aa2bb2d3271de939e7395ac34389de44d6e22697987398289b2ddf6c722e7d92742c2ee8aef5a94e42cef618b710f1debba29ed1229d1730c912ec5a9f685adc4acef828b77d9ee529d)
(br 76
(k 7 12 0x3bc61a1658a9c3c9292a92f30d3acb11f3c8651e4a74ec3c2ee6a5b9361e4912747baec9b25eb7908f726cb78a84bc3432a6c30ca5a0d3a0f258d1d2ea77ebec24e4bc35fa49c3fa5c25e1afd454f24888b0ce83093c34fb268e2791163f4ef25ca2c9d06654eafc1dc87bdc86851916b138c9c97adc86bbd9624e2de9277a7448a7f291065152e27c8393c357eb5)
(k 7 11 0x8b9169b2b4a70cb4ec3c32d3b051362b4cb48841b2d3a25dfafb0fb30d3a1869d20aaaa4652bf1de82a1e25c7eb1df61869d0c34ec3c4ebed9621f454547dbf54e2b47145494a1afd244419967d8a8a1e8361a757e7909d5f8859fa731fa93c34c753841a7448e8a9997693c3596256a728e7ba2e7e95522ebb93b2e5232c22de6658f63cd0b21afd39a9d12b5)))
(br 148
(k 7 11 0x2d48a96a9922a1df1530d174e91d2068aa457e11648d869d828bb7d8919f71540d17176f72269589bc561a819238b9152edee8d28e8e977275ab2c6594e22ecb4897647d1d22e2ee1a9bb2d6a2470d13a5ac749996a915f865a7465a2c1ed4e7919691136539962591740e8f1d22e65aedf6fd)
(k 7 11 0x43cfb45c48881434f24ec8c3eca73cc1445d367d97e1371718ec3122fb569372469d4ccbc08156c147daecf22052230c38bec22e838790d5f84f9c5f6994eb2c284cb2fcf24489b32d164dccb2fd860c7939e54e13abf13a25d4786c3c4ea1b234cbcc5390d4493232cf232ca722e53a2415b5986a651a27491c357e26f6918e4893b5523427ce226a91a5d5a7915586a648691d63a25f6fd))))))))
(br 96
(br 126
(br 95
(br 129
(br 83
(k 7 11 0xa5c8c99a86ff232b3894a3b19a1898a3aff4a69648d35474f923329abc7c2e4ad829198ea024151113182943889a48ca031daac9c3ee227c91d8c88e9f319202a52b47d559051193ed3e20cd3113e5722ab11868a1c7422d6a4ac06533f)
(br 91
(k 5 9 0x8ec9d3f4344fd325ac0427f234be02ef02c87786cfe037344c2e48ed4e5efb)
(br 147
(k 6 10 0x43441911414a4aaf354fae4928f95aab4928a99257fd0e331d0957f9219a8ef4c4244b9458df19828495567f93b198e8b588d549a92a5553f5253227f1d9288f0ca23a71aba2c65a1d6b01)
(br 171
(k 7 11 0x25eef25e49647011114a5354c6470d05ac0646404f9aac7c4c441ad63e23e7e2345593b1d0ba2acdf0544479a3a99296671923280894c044ac65321564a94a2b4ef82c66662e4ab2329d1f2ad1de23e0a8088f50e32a59299c8c9232671150e1a2d525163353e491a6b0d24a2556b290e6358b565bfe3e87)
(k 6 10 0x992ac80a944763286a0226486a02a52c9e73f23a7c94b1f3fc899de8f9193bc8cc7e522525466b1f1e73f8690111177905444f38ca7491879cfe230d262a1bfece87)))))
(br 101
(br 124
(k 6 10 0x4749294e43ab49ba3251e1a0912b4e7574dc5691a2a4ea4fd1e4b1b2960fa86c968e11eb529e6f1301d54e952790929d3f1f)
(br 119
(k 6 8 0x1f646e4a8d1f64de4aa50fb99a4f0524f110ad9b8870d246a8e4eff2228087f1dc3099e8e252612a66e59cb54ce4f23)
(k 7 11 0x10907553a122aaa78f9238083ea9480a347592aa427cb14e8939ff253ed1a24e9f5288b11958a9c82c94fb4ac8449d3e5da027f9374cde64dd4712a8ca13233fd6213f092028d2c66a176950ee809e6495768d043aecf34a8833ba96521ef431164f89fa1c9c458a74fd1c798ee459274fcce230d)))
(br 136
(br 134
(k 7 9 0x27caacd41f7554f853aa5e66506953ab44c8b729cf64f82ec83aa9f5620e64ca7cf93ba543b85dcb519998791e719539477da943d9162950627c4fa8c34a0cc20fa4aac47990648d1f4f9a4e6554ad4043289a34a7e4eb5)
(br 119
(k 7 12 0xb252cfb490fa274b3554c64e16e93d5636a31554c8828ad2e6ab275385cc9d1b5ad0c5396a106a72ab1b0f6b92c8bb51c2e96b553ec4c4aa42938952d6960ee950b198972b50b23eab6bb2315f0f73f4bc274b998d1e261cca3a6c80aaaa3ac646fb)
(k 7 9 0x14e4ca5484ab4538eeb90f3177135cc0429d5a274a55c92a2b48f9ee3ba55f7210fa4a95a5c8ad12a276671d8c89929e021949d1ec4e8f6f707b1d4e6a712a2e55b217daa43e96a2b45aae6aa15a7514e3ba5446e5e93ad632f9)))
(br 143
(k 7 11 0x202ab2b4e624b295da34234e65da9458a522b2b14a64220c732ec9aa530d3ba545284269b238693114e4c90d2e56b019aa7c1628ea553510e404eea5b383bcd5212428ea6b011fe8ec64ea23b551239aa3a2ee528d92aa49a856c364a4d47511aaac9552106b50e6a74a9470b9a3d545ac644b68e9ac353e4349ec244fc948ca74848ff928a79aab441976494e69510d2e50639ad4eef9)
(k 7 10 0xfb89a1a8c9fea510d4a96a20279c650d52ca4808a7494b5899f71d0738d91b1ff433ce3246e1a4bc5696b370b9aad1c51e4abb89be47c8f9265de3e47cbbe9627c33bbd762267da7d0d14793be4809fe21aa59492182892c6c93c35f2ef348829252dd4aef26e7fc348dbe43ed134f8ff779197cd2c1f7213bcf997aecef2d)))))
(br 125
(br 86
(br 136
(k 7 12 0xa2bdd1722f2f2aa98a322d4ab31c3da9d133f2424844ecbeaa52ca3c365a25e9d14b0d9e88bcb486ccc4ecbe8b6704fd4f552e642514b90b997c6482cf62e8198e2e54586d442f44e93e65a28b14a8c743486a7a815a8b12073d52cec2b8835383c87b95d06ef23317a288f24d5d13e4794e732a63628a9ea5aef40d215583d91e14e89254af5513f2bcc58e75)
(br 130
(k 6 9 0x54e8e9baf45eb1c48d1da3c0c49432d4d7a24a98af52d6384dd7a65c95df090c75791765853cfe071928626c939b8ac9733f15e49cdeca45c53927376589b8b98b98f4b96897d2c53d0e0721)
(k 7 13 0x1192028cb1d2118e232a7b2ac490a6223663c8490a4b01ac8a2a0ca2a3612bd12d4ec1d57b550a9106895ec96b21d53d196b18cc5c19c3b9ce8e7ba6e2022c6134717a4dd1f17af72c48ca56bb232958e1273b8b812ac7a3cc44ee2f198189bc8c7ba2e9ba4c6393780a96431d)))
(br 83
(br 142
(k 7 11 0xa9899f4529033c9035ac045a94918f013ca542960245c3998e794aa6c22658af6aa3c90325298af60a17a659cc9325303207052062f4e646d26794a8446bac745c31d29a3c0d6a8924681858cee2f19)
(br 130
(k 6 10 0x4fc952e491a2e2a67e419961733f818c30f29f4a89fa6f315ed544c57a13a951129fcc44c4e654ae622163314a60747)
(br 136
(k 7 11 0x295071908c91b809cc5cd2c4fe321667b03528734041cd22c3136136c7a59234cd4b27b2139a069f4a9e440ca92e90d263555e93d27b470e6a5a070152839a070107b8193d47c91a3f012374739a7c98846cf7478087348b0d2a651164989f2c50621a9323286a0cc231c812f486cf44653e9521a80ac4e6129a5894c05633f2662c6624f4b194d1e06b5)
(k 7 10 0x4644d9869513d80a329091981a94196024c5214f986bd2aa254b5988b59e8a6cfc1cc6f4ad5632b113d4aa4a2c6aa27e9dac633171862d562163173bc61a5461963034882c52139a9651e06a50c72f562b50652d57a40c730e681ad56247d4761a560329))))
(br 92
(k 7 11 0x4aa6d19233172428c92153602a522e63a062947b152255de81996020af4ac5cf75d881ad49548ca409f2ed54ca2324da0c40536207013d9861124f1cc8b94763c0d3e654a81fdde81c054a25e418654fc5ca593ef70f6275061953ec75ac448b98e2231709d88bbc5bc0d2212d4c68ec715e4c622f74f890bdc4be428cc5d7705)
(br 101
(k 7 12 0x65204735e8bd2ed3a4a54a2547b20abd2526554877a072927c415de4a6069d33d1c94a0a2f63b3714a474bb4a85dc461a22443525a39dc8ecdd7a2eddef711d4488923b494f52a25b0d12a44cf622435250655da3a474b148a56524148d2c4a9aec556969da44a9a969dc763317)
(k 7 12 0xb732c4488c1494a0a2c4bb8fa344453e14cb72332f5d87747d2344602a520a11284c144cd7729928832ee1a0e72f1ee5bc8e02bd20a9484893eb51864f99427c86a52b18b94b26cb17b98e8388818d1eb711e41b1e0623256602a50c781a428cc142dc5b98648a960247d772913e27c5bc04ca5a91f26cc741c44ee26d2509f448b72653731136448399948388c04266bb4dca57a95)))))
(br 101
(br 90
(br 129
(k 6 10 0x15d464750147c9c8ca3e4751f17266a388ea035747886d1d5e771e67c8ee0958fca67a0f38fca5114488fca6021ff113e55a3cd018ca1c9293350e3224f3d21b47918812329d3fc8e9e680ca696a7)
(br 119
(k 6 8 0x45d232332715a48d3a87162232b148a028f1494488cac4f94184f4d31126a96a969bbe55a0bd438bd93c8e02a3)
(k 7 11 0x949f48f1464991f13172569294ac7c23e958e91111dae92ab1aac641ef1979881103094066a20279cf43ce6ef79482328348d02c31a62220c8ba4f3d42479c65630d053a2662089c754e899291749cf386838ca48980af452e265c82e68f051464752b3752e4a3ce1a1cc39cdc21e261464993e3f4b568475fe7bd0c8fa2f3b22f3311f4994647d2c2563a79cde32f9)))
(br 130
(k 7 12 0x7ca9d0913d47c5c1114858743569114267a30c4fccc4aa0e62ef11d448bb5c891aee5252c56cddf20ff14d764fa24b91fe9bab6623e47c90344c7429572bb379473dc91cdc2e643271377cc5d07251337b9439388b3ce6e08b29de7377c8469331628b41c9e06091ccc8393d55de06f9ea661073d0b946cceaa4cd378ea3e2f19)
(br 140
(br 70
(k 7 10 0x15749d37162798f3948aad5d373ddf23dd038eccc2ed0394a3a3fcf74ddf32508fc0eae3bdee4a4f34764ec32b20a533a8c955d84edfef9aa89da6ea32563a1069514658d542c6ae3dcb17f85530c589ccff4ac751e1bcad5561b17)
(k 6 10 0x61c451d2c48b98640e3a45d6230df2ad0c38888192977ccc77b0c48c5d623dd370811d57623d0d2e6ab177c893c0c4de3e1d4b147c5e3a9510922d624fa3a1df27618b130c4a89547c762ea5))
(k 6 9 0x55448cf51347c2b5525cc352510d998772b5862e4a9112bd20654c764b311179ea62266f32ee1a15e54a54a32069122ebb92ca49a886972ad1dc94a6a6561894a1e4b01))))
(br 119
(br 130
(k 7 10 0x27c9b129418f94a536bd14b4fd3381c648885bcc57a09f5ecc54e892527ca625d89f1dc4fad45a91961a0e224a5312671908f8c8bb9498e8381827cbb44a53315ea54619334f8c34cd175d84fad62213f8ca7ac329cb512398a4223e333381ae45e4b988a4226a9ea9c9eb0c4fad4b22270927a99c0caaa3245c759ec451ead)
(br 90
(br 86
(k 6 9 0x204ef0907320e4a8c84d69677a48a346440a334b8f82744f8bd2c34c9e5af92962869f30cab2b84f4d2a30b6349cebe1d4619565186347d2e924f5490fa479d45198e869a50711)
(k 7 10 0x1dc4cc0c4faf5191128c93d2ae48c653e18658c34c741c444dd4b3b8831de32f91035897a2f51b09998b1e2301044ac440d63019193d27a80a244f5132388841a06b113e5894980c4632107337ca9c46586156c3888539dd197c847916a52642658711808f9444446964064677080c8d039a9032967388cf447c4a8f240d2e227cc653eb9))
(br 85
(k 7 9 0x7ca0c9127cbb04fc34ba44632a713e8091324b238f85dd144f977355ca3429cbb86a322220f2c391a9e021e4f70eebb5ca9447e4648491a07195886194f014266a13b7fd545193b7bc943dc793bcd5f22ca654d4849195387ba74a33e91e7529622ad)
(br 140
(k 7 14 0xad1174bd3647aed011f256923809767709b2edf23fcf945d462b3174a5862b2ad406471f101a69fe2550194c0c5d91153903102f90a73ac455a22f4d4a45dbe44348f28cbb31d3213e5893b558b94b31d8711063ac65288c0c204c35d9dd2a22301202869dd4a83)
(k 6 11 0x1465ea0c910ca5ea7c9b155329fe48ae461ab48f8838197a27d72132bd4dcc42f52a5c9232924a4a4ad2e5221369923ec325230a0654c94ca30cad10d92a6d7b01)))))
(br 92
(br 137
(k 7 11 0xa522f1113a3dd2af91037c8bb176af1771f91a342468ba366a4d6227c881ab4bb14f0152aac4660640d193e64a1dca93e4c7848831228f8b9033e4a52069d53c1445c43526f3a68638ee81c066a26303828538ef0d1474bcef03106c70794787b358ee12780aa25518e5396c9d41a7e2211e4dcd62bc8f29cfa930ce539ec47e962329328f03309034ea0c4dc494f74ba395112661aa9ddf2b5)
(br 128
(k 6 8 0x2644fa06a508fc84f752aac8190d2a66e2a44ac0c19e469f23224a61a5646778fa348f91112752cf4f78684991ea507b20e6e106958fa658e2951129c4be6a1329594c7e06b5)
(k 7 10 0x9b2b53d484f711f4a95a0ef1f5d8252a6a54ef1f798f72528892745df2950a73dde6a541c642b4bb5285d95aa5909eeab26e1e7191f2ad8f94e26a3ce53370d64a8ad3b9114fc7c26f351ad0227d4aa79e842d2924ef941cddeeb5)))
(br 83
(k 7 10 0x11f434c781a94bd13e0f258c7d8e8188f91f90a26c711f8cc0d4aab14749e268fa6e2c61a44c49d2c899d489a948c9128895eb163863d2c52d8e75063ca696253498ca9431d29a59298cac60626e4dd4b94a5442ca58739bc752a1eca5a6e5b8988196c8b14b8fa6e7358a257ab5)
(k 6 8 0x17a88aa48fb0c0d6bd9b90d8fc2431d0358892c0cc78ea2319206424c34f89b63aac44d1f4f98e40c47b1e3a40d0d12a47b1e22b5)))))))
(br 130
(br 125
(br 91
(k 6 10 0xa12f45097b3327225e9ba855e11a9b1ed7b1326e4acbb51c86bbe6625443666a12e65a1769b5e98c5e88ba3c8e9225da754212280a35729304e91f2f51d4251d7303)
(br 163
(k 7 11 0x15b1d4944a9335c95b1b23a3bc5da73439289b24e361393dc4c4ea4ee6a117e5c95a284ad2e51a13aa108346a86b92b53626ca12b4399b456a1b3315a8377cb44b5454f87b4bd362a441a66ef50c49c6d4e1769d11641b1d424344d9271b25a92b1c928a78d9cd5abd053a7542274c7569730302e4fe9528576458730e23b95aa94989ca5a99c3432c6c96ae53e11d4a9cc39aa54ecb)
(br 139
(k 5 7 0x96bbd1925e40e324b5df3d21a4dc8cb2d2a27a8ca44a5a5f1d5655b51)
(k 7 13 0x233595ac5ea0613a611cc40abc3696a5355a2e53b038c84eaf53627d012b249ab552a71422e525435014d85d204aac852d4955a2b4a18cb1c4ad33266bd5388c95b3363bbc24d3a40cbc13a63a8441af53621a63ab4b9578c31ec8daf4cb538832745c9372d12aaf0914053620d4ebd0ea41b2cde32c4d99657ab5022b4509728093956aa44851b56d452737))))
(br 119
(br 94
(k 6 12 0x1172848b98ead4041cd36518a728cd228d0e31863418c72582ed3a63a856e4ad1737c944b527208ad9988b9bc93d1d070d)
(br 101
(k 6 10 0x1194793626d5b332662848123e4a84cac2346f4d93e479861cc8123c9cc34da09547cf44793e37c366627a8f4350717)
(br 80
(k 7 11 0x24b2d2d463ab44b57244d8e0f618c7b41c953a2267b8690d21ab931c974707b898651769d5192707b4ecad860f70d159abc666621a9d31d065d1722e65a868c723d0d5a85d98ca320d1a177191770d1764ac9b2ee6649c852ed07254e9bc2341ed769d5189fc9529253398992b26c86aee66b7)
(k 6 10 0x838bd167a952564ce7ab90ab2c91ead127a291749d335cc348ba4a1598b88192a3d435692b2673d50d7226a5bc2e024dcc72dd570d3270b9abc5e1b2d))))
(br 101
(br 134
(k 7 12 0x5a8a72d48e2d89b1dd2b378735fc6c57539928775a89b0b65faa54f13272474a8ab6364ade7370933b8936192b252694754f0f09ab0d258d9259585795a1bd5277135429532b99bdc26f4512a20ce24cd1b1da89374ce3317)
(k 7 11 0x6523d170a74248f9ea84a89514f5028dab4949179eae497854c6e8e2a4a3c6e6e0bf8dd1c8dbdd37041a046f4695ab9a1823690d1d375ca348493717f1b26eb93aab66b250ad2867729cb54963611f251860df4392c6dee08f46ad65e46cb987c045a90e2b45acbc3bccc9988f5acadee106b92845167a1be3a5a9334ad1a8f8b850a343dc9347c742ba6550bcca8ab66f19))
(br 95
(k 7 13 0x93c950924eb50ad349479295d14641c9d6b0d24a5a90b1531b1533726eb9c9d462d5e616b272369385763b27abd0c9b854e3b2746eaea33ce3229cb51438da172503191d2ecdf7114f614a6860df375cd4727868a28b5476bb3724b3f14792c9e26a108eade4a23c872dd6a4ac4ec754e24a5a94f434ae4e106a72d62703)
(br 128
(k 7 11 0x86c9495b0c0ee4f91637a0caf92a342bd1ab521a5091e4989320e5626d371729ba0caba187b244578b949cac50c4c2166a44c8ec9d268f5a84991f370b91268f93cad86ad1e62866f39849cdf1d4995e1226d4750d509190852856f1d2570d5a8832bc2a5278691e93569270cb2b11b4a4ca1072739d0c8da424d96e938a118e238de853495d8ecdd7aa7)
(k 7 11 0x49c96a6c8da1e7715a79896a155d49d073713a3cc9b24ead42a9c1ec932dd3a16d3743d0a26653bccbb16e3cd5229e4e5da74de253250df174693514f275a88baec5094d4989329eaf2741cac8b8932dc499068d84841a754e15b2710649c656a17384a346b05d2dd1aa126a92a7a94c355e4a4ad24a5391e14f4341a741069d53cf60713))))))
(br 134
(br 95
(br 90
(k 6 9 0x8d22c4c91a832261ee1e4f84f9ede63dc65cdd46ae984203377f846d1e363cc4f8ee8d8f9cc458e641831a2c7320c948c24ea8cd214331a2c4ea8d4327)
(k 7 11 0x284798bb49e1e968a3cb52b7d9941f4ca53a122ae79c24ef3509f2ecca5093f177477d832972bb96c9451e122743b997099a84b51b010a19ba5a9d92ab43dd963b8658ef0f1963bbcd525d91320cbaa5aa2a864e43cf34741e6a91ccee49d421cca965d154e1df4516ea3c6c20e8b3710b47d7693cb64a1dca3c4c631cdf695))
(br 125
(k 7 11 0x2a499a56bb4e48b94e4e56e5911d569432de568526e95a664ad2d4cc53ce4f6214bd1de862ed6e9b0ad2342ed7b4532895d151d1ad0a2a53910f5ba7288d14879174de731d4acf4889965e91729ca19dead42839c6453b2d6a256419f499a362d6731d4aac49fa8e51e3a2b4a29478da731d9b91d04aa6cad888329dd9626ca92ed7b479989b2142149b9ca542856eb59493f0c24e6524ed1e4b13)
(br 90
(k 7 11 0xb710a2842566e4dd1331a4e4e85849c4d1aad127418ad4ad1e26b3743cee11949d07371072b7b893cac2151a7789ae424a9abdc51cb6024cc838c8f728d2d0e69d56bbc24e1e9b83bc3c3ba5683073a8ab51a2b5de28a8eac430bde32cb)
(br 135
(k 7 9 0x428c34a88556a9c538857b8a1127619578ba0d2ab91424688d24d52132bb28aa93284d95c4f94e4d9950a14f350c324dee58a155a464f7172549dca71528c8f741b0c11a932728330ea24ed578cc5d2acb)
(k 7 11 0x1ddfe1de6a11eb11fe9abdc9ac4d0a3dd1349ab492a8a08549506f73bd3a44c61a4af7272899ef2b1722a66693a8a32e733d4a87f92651def2556a843290a2b45d95a65518ef13a80d9c2dd732b0b722ebb49d733d4a83e834bbd4658ab5572d1424d5721627d14e61cd55a2ec99bcc3bbbc4de661cc9f2ee2ecb23a49d3e32de64fd275da84779963dc40927175d8ef93a0d2b19)))))
(br 94
(br 125
(k 7 11 0x1552d47fb2c4689340cb55b9369503dadd3a63a84508ff31eaa0e693126ff46ab44d8ef4a85dbbc5a92ab750893106808734aa6c3c91b4abbd5b2d093568498f72144d4e29c89d1d376596527c8da5e4a9cd3614e40d2ab55b88da227f9ac51d3e5387329d3640d6e950c746e8f13a189b13f1309e2444fd150a11a9b20d7628b1145d1b39a55df25)
(k 7 10 0x31c49d4e3298f3792a841f56e1f4958ead450c92a6dfe49450ca992bfe6e2b494cf5018796acb10616d862b480995464ac9f2dca332c20d3a951965b83ec048351cdd6a0c220d3a80a54445093190621285a2287618569175da026551a865aef))
(br 90
(br 146
(br 95
(k 7 11 0x11f42d130c647ca132e264054642d134198451cf632c65c4cc6227354649bbbd0b419372dd474b11942484cddfe27e9bc6480adc80bbe368f9cc1ce968f8d244c1b6022763aa350c9c55c5688746d566a23c8110329286ff8ca1620319938914056f03)
(br 119
(k 7 9 0x232833ec4ca307d51b2c266023dca3b2899a68c318e83232a33a88328d3aa11654065a32d1a256a11dd3a95039a7d2a2ac23e969ba0dee11c4e8ea8f18e8332c8493785863d2e22c34389d106a12969bb2d46ad)
(k 7 12 0x2368f3513a95c9d0b0ea46a1657423e2e7bd2d27a693a2755b1925a47d0b4dd1a2352a0fb19235ee12f81a174b1038c88fa5cac42c8d216c7a5c7c564f728e6a3ddfe0c72749cdd5a49c4a9473753c0444d0156835a844989353a556e2dc9794d9fc4c818b7a593a958cbec1d4fa3fd5a9b8b94053750c9ba86ad46851a53170c22e480a3a8fa5bdc8ecde32cb)))
(br 142
(br 128
(k 6 9 0x1bc31d2647d2c5bbecbf05598f4b569035f947256b77dd8c296af23d962dd4e26a8f3fc7fa8439add7e23c81c6447a355a5b0950eeb75387724ea15f88d1dc9311a851422546349c9d5b37)
(k 7 10 0x32c5fbec274937da842a28d898b0d45f6ad09340d2a2dca5bfcc712a9d508c73fca70934ea55134bd5a08a9b8734e9dc4793a23d5a5b0ea7f93aa15f830a068f0c2948731ee8f3fc94c0e9a154c31ac739ba547fab59719))
(br 128
(k 7 11 0x25eb7106619461cc93b0ca34abbc3392f3b88fa36ef23e979ff1943b2c9ba164650ba58ef4665eb911e4991a0ee6391c93a5e5198c31a34fa0ef234ee54cff444c626e77a3e8763d2c4787b63cbd2227c9312646a5572ad23655d2723673a288f9278da6e732a7034887340d72bf)
(k 7 11 0x7fab45c8275265fa856efb051a8e654acbf22e4451e63a3630ca37fd554223cab0733ba7c4fcac4fafd722368b8ff88d5408e73858a38bd255aef10f5b92f2574b31d7225f1731d5a1d44f106610c3a5cac39946ad7785569681c5c7fa1c97a97376595d1726149c2b5fe730ad318e75328c948734396e9bbcc948cb10ead7fc0d7f19))))
(br 146
(br 125
(k 7 10 0xff27ea713b8fa7ec7186499ff371264a8cb899131cd7f47106115261cc933592a89a6c8891197a6e4e51ba39ff430934454e63a5e4ed3f7f83ac853d296958bc6420506a198628e4fc7d118988d20c4692277214cb4a9471cd7eef)
(br 95
(k 7 10 0x234811d4658e6452aa234d64dcf70e6ff49d1e23493a3c8750839a172d8f94c1d465a043a9ae322064747eaaa711e18d564391a4b5020cb7f9548988f7f863204ff81d74818e72d3a91340c31a8c81a0c409cd3a7d)
(k 7 11 0xaf4d89340d1f010faef13735b2c12681c04ef4794e4dd273bc9bb2d860c663c04ef3ea0c639fe3fd96186c73fdde1072727c7fbdc51933618c741bbccb8c81b64e931eeff22e28dfeef1217fb2e6ea113718e3bbde0230d4344c93a6e24f654e542a31424eca19bbdddeab)))
(k 7 11 0x8d88d2fdfecb10a2fe6a4dc23e6ea12ad870115246ac251cc74de0245cff31e3214e9b9cc46d3749aac8ba6e8f2669ba86ff0ff998839da6ec7aa901554b2a029e8ff51d3726ec7aad7c31e8e18f55888b17fd0d0a2329d155a3c6c49cdca68bb1ceaa9cbfd2afb)))))))
(br 125
(br 91
(br 73
(k 7 11 0x13d236ad12f22a96d1d378dc0446d2d809334b6230d15a508795d84cc850a404cb25aa88fa43a242c92da5a856a5499417c1544b5d9dc5da6d429d109578569ec715487b4e9132271514b5265f05489150fa514d61ad1a25c67328e4a3c242032f4bbbd0ab9)
(br 49
(k 6 9 0x116cb10f40552bf0bf4592eb90a91e4912252ead0ca5496a6393a4b861212a910132ad4910ee48a1e9d3da840c29d17284a14b245436a5c84a155a5d92f25492a3697c15229b)
(k 7 11 0x15a488ad40456a03679785c95b53879de7b10a5790f4e9254151548a6c24b4b4cd2f4daec25f0fa88a943e8a4de4215a65cde2a4c5474bd76142112972a5971d18e1e52e54ab44484ea25363baee6615a508592b5729731c8a98e4ea6c879152a5728b136bba194c5c9761429d25ab913a5cc3c4e8895ccbcf622ea706797afc5fae51703)))
(br 101
(br 84
(k 7 9 0xde3ca361728da4d3e112b091d9ea4d17172128d91b4252612280a4d167721e9ba062142da25860ca4f4991646c475127526286c3c8dc043cab4e6a71438088eab53d082d1e530132889404aaa2a82ab4e6242ad20256c157250d3b2624565347105a3ccc56cde1a97)
(k 6 9 0xad8aa445c8de2e52611796c34ff5d8ff15b2d4945f95b1548892a249308358bfd6a8d09f92849ab49f968bf8a88709e33a4d6a0cf471538aa5b175d8569cc94a1a88a0c39a36869055ca4d2eef))
(br 86
(br 84
(k 7 12 0x1152125789b8b91cc6531e8f0917263cfcf72524a10e4bc54aa31d210e67fc54f3430e6499732f10a24d1117e1c6a347aa8aad461a4844de03518283fc93a9cfd471364858f4392892d0c4b90f334de2b1b)
(k 7 12 0x1052fc9f29cc72ec31d77151060738ad0dfe49a342aa82a5cbb16292c248d897142c7a1c54da454969214b52f4342896d0c4ac6c3997225b112bcbd229b0f24bc63c451b4883fd37a196155636971378da5ac712e58a14285114b9e4a1a36918a8c727ab124b1105f9ccc792a4612ef))
(br 76
(k 7 12 0x1372d080cb5de9317e4d9de28454c04242a7398a961bfc4d9de938e8a93bc9b28ebf12e549362a527138689b0c7245371328ebf8ac6c2fe2a28b0d1515161abf5491b31d0d5145dcb450c553621a2eeb68084d97f01aacb45565b1577c445397e7f85fc549114e22d7e9d388bb0c25dc249122a9097648d0d36484619164fd0e53afd520cf150934a9365f9772d05d98f134bd362ed425fc25df25)
(br 136
(k 7 11 0x145454f2a711249458c353d404ca5caa4489521946392f2d5ca6c8d91b97844d154e4552d29b1b13e5dd152a5cbbc6393f13a25ab94352f670855c9222853b4731d362031b4344b93a5161aa128e6389ea27472630fa2a9c4ce8a31e4a2fe2ab9548a122ab92448a89f14e4bc768aa90a12e52e539094b428627454568e9d31dde7b)
(k 5 7 0x4864a2c61a50e02a914e29d1a2bcc7242a7548809228d25d36b91262462629d62ef))))))
(br 95
(br 134
(br 84
(k 7 10 0x9bb0cfd16b30cca7ed54659e656c149da6e948ff150652263a948889eca332e624a487cc4a61fb3134ad428f1b4feaa455014c66f2519626f2b798b0994fd25622e6ecb2561766ef35893726ecb2dd2550882bcd0f98a2345)
(k 7 10 0x3cc26587152aa799133cd4e4b43aac49961bf47e86596ea12a8b746cf38ac2412a32985fa84a2a4550950a8c4d87f61a122864a30c44496c964e8aa0d321944962a4964ea1518f344492a12a15ba742c5fa12b278883f4e6952859622222e4b27518809cc8a92ea15b86f1dc9f20287a1c46c54889fe970889ed861ec6f1ad46262fd445072711622a7951add32b5))
(br 128
(br 90
(k 7 9 0x4a45b9fe1de1cd6f558d88da666f1d1377f89bd56371512246c48adeea142ff8885bca4988ef2deab1b106ff4ccb4474a5cc55247c5492d30cc53246c5196f373fd4249c20d96ef0f633c2c39add2325)
(k 7 11 0x1050ff50a8c4c9422644c9b5731516e8888dd5532085c6d11aacb50524e77c558642d272aab70efaac545196e2e67f2d92a44194444ca61c6eaa045d3572a10b75cd562a12b4fd378da9cc382851eab751ee6d24e4ddee1729bc7e7e27e9b9375b839c768f558dd7446eaa5cc564aa9))
(br 119
(k 7 12 0xfd4b4a48b9aac548d91b7e92b8a893bf60aa70fd7fa1607fab6867ea44a18a88ac9d2b0a14ecb622c30cb28d4223652e232d13a58889d1d12fd98ad4888589231556882a457211d9ba8d13508b541663090c2508186629918651a856a0ce5b8834ccc451a853a4444fd1b8e89d4fcc43d8872758647546a1548b71ec8313a7fb0c2aa677f8712853aa324e4b5097f81f4df558d9cd2325)
(br 137
(br 78
(k 5 7 0x53a4af31124892550adc24ab91c5e62e5254ca0c4a879a4a6f1fd42a3)
(k 7 12 0x3dd2325212494fd143095189ba9c56c2525548b7262fd4956a6513284850d547ecc447d47aac9552495222452512f3116ea15a898bf4a91534b94d9607ed566292aa492a4536212ad16a4ddfb3116a84a844fc90d1eab2551c6c16e998a8a77e91526eafa8f058489720a49c226ab474fe4a234a1849ec24a89798ea9b5484b96f5505bcc60b0916e7bc9522b9))
(k 7 11 0xa912f2d08d9ff312e4c3aa8972444bb0d2afd186849558d8a910e917f87ea5d73150ff96a2a54848a62957ead4309fa16e991fea15a89b9eeb915a3dd46ff1427f11b7ba6c8183eab4e6b712da384fd1c878f8a39bbf52242448505a3c6c3ce56f71ee454fd8d8ad18691112f384cdd5325)))))
(br 101
(br 90
(k 7 12 0x111244b147c2463efd1375b896995dea107d12d4151b77a24e63f496bbdff3116e54896a127346cff445120f79ba252226e4dd6e24c8777995432523a8291f21eb7968499de5bcb42268650c163616251cb48ed2dff01236999291632d16337584ca2dc87894c3e02a93b820d775110f0114eb107925d42b712e58850cddee82aa6570d)
(br 130
(k 7 11 0x12501f4de4bd0d53012a27e83ce6ea18493342458c5dde2a49b8ef8491b1e73754a864a4847b851e4b438daa60265131549de43c5554354c6e02731433bd0a4047d0aaa1142379c41c6634521e8da6e2b471999314cd37126718bd45530d21248501429317e93d4941ef4344c8443d162846f84cc446d8692c0552b9)
(br 135
(k 7 11 0x234a1252286371313623650dfe8580cb43fd5a44d7250c2a58650d16b980c5450d364b9173c92d404a1ac50a0bb25d429b142b78490901c54689d44ab55214236025088da8c549592b38a6244d4258d15530d)
(k 7 11 0x9707bbfe4a91065aaa8a0eb4586886bde4aa90ef1de5ba4449916518f728cfe3cd4e5baa64b091de3bca32a61a20ca927aa6a4a915cc544d9de255255b85b9ef2b1ee9b5c89b0ada194b779174dbfc4dcff45e96819954645c8bc342de4a2dca9a6e2eff5d8ad26cfd4a51b1367eae42b63624d722e6622e54222b1b22ab988bbc8f8f78d987011012b5ee0c2955c9291845b9de7950c352f2d))))
(br 119
(br 130
(k 7 11 0x10d14c6521a2764aa709d4264a24b094e6c2a125e13aa11ee9192a6c61a4a8b858a161a4cc93b0d25638b931e2a0fa61a869118ea1968b128612ad1122452a244b131d5a06fa4a457209b4e89f5cc4e62fd05a9524e89b27576892e6622a4b58093722e84ab44aa744b95ac70fa1cc7d4b8deb94881732b9998c4893a2449d3d8c724a9d5dc4c4b4caa325a84a7224a47509b0a7484ae4c797a4d42b7)
(br 90
(k 6 10 0x4484b96e89988ff46cb7488b728c890de3fd0699808488a32de629d11580bfe96126992dc80a8e6e9518646d2f25f374985865ec7418b9a562028acbe6e935b88ecdc8e97680cb546a1)
(br 150
(k 7 9 0x202b728c51a4448851a462e95202264aa9f522ad1fa255224262280ae42e6126183cb1c97aed321fe9721abb1944d92f41986c756836a1222a86a6e666313a4e515639735d86b4ba4d6e4251d2ed01149436124343fa762e2764a9b0c3425fe32ab546a1)
(k 6 8 0x455272f0f749c6c244a992841986c78aab42a49d9289b8a94513b2543492c251549adc45612425fe45449e3b254e9254555a13a7bc948ed1492c24caa3))))
(br 128
(k 7 12 0x92c848e86d92aa4186ad63c5410a3b9069930d720c3495fe639726d1862dd729150cb42b49b43420d5a284b94dc5532122ad618a90b7869437f9731553c3c4292244d52244a93e88361856b0c4d8af1069b4289b54c957218e5cc5463895a87215ca144fd460e645d0d6e22695d1d377992b047286baaaaa33728e5bd0e36a953c145b9135488ec4cf3152a3226b79b8a325693a6ef308939ade0ab5)
(k 7 11 0x1fa9522a7eac4f713a4289b2232b10a136957ea0c2c50aad4bcb4588f78d96e4551f79c3c2dcf34e953050b72b4f38a9fa152a710b091363cd4f1587892adc49e4b1b3cc5b9e7452360e242c6d4f15037a464a4cc4ea9e62fd13156814c7ba3cc5fa0fd26e929124aa129731798f3244489e6a15bc260b13))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [] [104, 106, 102, 107, 105] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
