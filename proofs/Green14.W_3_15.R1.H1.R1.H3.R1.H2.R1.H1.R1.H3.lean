import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3`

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

def rootR119 : Nat := 0x2000000000000000000000000800100000000000000000000000000
def rootB119 : Nat := 0x7ff400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 126
(br 103
(br 93
(br 130
(br 153
(br 127
(k 5 8 0x11f17210a81a2cc154cc45485faa5174902251f17a49315e8b725e3f09)
(k 7 12 0x60c9c98a6cc305d24c5eb262e2b491262bd9389b24a98c9d03091626489f48a122dc8fa5d174d89b106c32322de3e0694b8892da6cc38bc251e26cc316e23cb717ac911e832fe2f0939d144d88d2a586f10399163386719a34c9a58c10c3ab99c24c9f33c9cb627cb5234c97d88d116b126c2272d2e9929f1164da4d7e11a42a045e531afa2e19c7bb3c4c424b6318857c86345c9d2eb9))
(br 137
(k 7 12 0x1f4b511a40ab43e51ab92de47d351e65bcc6964f48393c242e52a12e9524e8d8f85ca548d262898197ac113e44892c24c9a985499343089a4a1264d4c28c7b41cd25491264d2d562243d8331ed12326cb675c94b5958f2d)
(br 129
(k 6 8 0x35c6b85cd26c73d11a608932aec731172618b96bcb47899228a9717c98d8d722e4f131d872f04691719a2841cc68e112d72e6860ff41c667b27)
(k 7 10 0xf925d1749c35cc39a8a584d9ae89a9d265a2135318e3386731ce76322e23d8ec38f91d4c440c2423d3661d14619214b51111a26d0b497bae65efb12147572292b930d8e13661d146084f99ec6b90c14bbfe3e1fea2a7a1b53da596c36a3a23d5a519bc9ea9623ab9a1a5e4ef3))))
(br 125
(br 142
(k 7 11 0x1394b42dec62dd354e6ce4e5631f26224331206498ce79ce53a50c53d8eb796c4ca788ad3e6245e6b1b04b24e9e1965ecd6ce2c5130cb5fa2667a384aa4478a6d6e1269d23624d3b13255af3321246434c265a2de3e4257a2744b91e24d3b1f2c60629ea4c0496a225e93517248abab549d6e372f)
(k 7 11 0x4bc58a5f1947c8497297a6b1b17a97a8e2f51b9ac4c9ca5a46d639a87bb24245ef3547c9aaf44a94b9a97a2f56f2d8992d11b3526abd6b92d2c496af45e899968952c4bdb19ef3561c5c0e71f848c73dd1f28622a9f2c6c7175c91b6b8b1096ad4d24f13a4e5313a90a4c5394b52b6d2f62651c4ec5ca1a8eab618c944c9b30c4d897899af1b28e20649a2d2e21592113338be935aae65f11))
(br 120
(br 142
(k 7 9 0x4ec2f4f54ea322fdfe254b7146d716c4e946978fccc5a8a92d65e12eb55f8f517a675188090c5590680b1c968ce5592f1f4a85cd0c64ccc978cf4712f19cbf1f0ce3da864a946d74ec0c8085597f172b264a5c25d2a45d7eb9a186f2ac4eafc5aa42276b926d3a971464a8952d642b79886940daf1b)
(k 7 9 0x13b12699276c926ad709d17e9f9a992f526a28d7ac3064c851f819352fc4ea6a47d9321998bd27ac9049a35124c8931268d5ccd636ff27635c2f5866ba8c8a8ff35e2e2e4ff296d725e3e959989525c4997e4c5354aae49a9315fbfe36f9))
(br 100
(br 137
(k 7 11 0x17e9109733893378f6b912d3fdea27a8d274855c94b4cd2d4d9647b87bae63624aa2a34b58c9093dd1ba589126cb92f45597248ad45c93685969ac99844a5e364245c9371ba58489dcb917a429e69b96c7c7ba363dca4a8a3de6b1b88897d148dcd6123cd390f58396e25de70911b7f9353dc46963fc2dd3b46d1418e8dcbd1d4b93e49ad6324ec274ce274c78ed9c4758e55ade5a7d)
(br 127
(k 6 10 0x3eac42c63e4860739103b2a3e06b6389b5b91f4bbcc8358cec54e361632710a88c6c4bc7de73d23e45d2147e9620c9b13abf10a3493a47cf54dac6ab33)
(br 122
(k 4 5 0x26658c75112864266717)
(br 92
(k 7 11 0x46d191434cd97171631fa291747e6a55111a1a3e0cba187799ac43b877a18b4a1248b2cfabf9a87d50c45d7f5547cca9d11b7b9115f899c7d1b45c8bafd3623c4451746e868fa5d628509f2acba103a78f39da5cd61272d4f53b13b96a4288d0deeb5)
(k 6 9 0x236f71968d9f2bf2422757f1d09d9983097a4ed56369b083478e63dd3a1119e9cc5fa4e361524d92f4e97432d1f3eac43e87d4eafe664ed4f49c4d9193ecbde709)))))
(br 140
(br 90
(k 6 8 0x13b1d2371117a4ec4ecce3b092a68d85fa763a54d1b16f137ca4424c38a2c80913b2a06222448d22a81275f2b90a344e3a46e22d71033cc7cc6d2a5f898a5c8324e2622c41916479f562ff)
(br 70
(k 7 13 0xcb2274d24aa68b1a29134eaf413b3b0b7a2d957a17295a6bcc63858a266ba7489b1d065f8a3c0d3b18f13379331af25156952fc6bc4d2640d3318f135bc7463a3646c9d5e85893a60d1460a557213b333cc93a771b28b13489aef90993a9032f52a46d137c88fc0d138e9270a3ac64f0327292c4c2dc972e47d58ceecaff)
(br 94
(k 6 8 0xea54cb14bd029b13ad722a3a92a9112a5890228d132c68a7f93344c58915899642452a58a3cb2b5d3a83)
(br 74
(k 7 10 0x88d2c2dcfa9b113888698eb1c4798e7f88f1f53ab123e5c9fe26c588d2ff2e62247c899dc6932df2227112dcff8ea5c24f110b1a3a3f1d8188ecb6260e6f944636ab081a2626e367fd34d21969b206ff3a9032c496a071d1e689c44fabf)
(k 7 9 0x7b9d423691518d77bbe412e559a5471d11e2069da3d06454754bac47f8d720699afc1be265fa663a1274bd7e127b29f626758896513189bdc41a8c98afdf22068f30c196594188f4ba6c81841c0d7e206899ff39559f5629d)))))
(br 150
(br 124
(k 6 10 0x18e93a3ef3212255724bccc5f8ab2d512254b5095ac91f9ac9ef22fd3a47cbf4d89512a42bdc3b9128faac47c8fa2493de52a50c937bad44c52a5aafc4b8935fa75731b)
(br 136
(k 6 11 0x10a998d8994ec4c4089534a6cd72061ec4a90a3dcee26b90734a8a91a43ea64855c89f0fa994eafc30d134e889c74c34aaac46cfa6b88ea4c9f13e815c90924281a26b935cd2b5)
(br 142
(k 7 11 0x69112bd1ae48a64b91ae266269d04cc4d3af51722dcd2951438186b35e363d51b51890a031b131a39592de3f034a854adc4a9a44e912b2a3e9989aac51a1214627a24fa55dae2064aa2651226406765d5c9131966b488895e856489add565c98431cab5b8ab51a24d2b509b4495232c81a368b5c880a54b53484ac6c4d5313ea7532bf)
(k 6 9 0x8525489bd45ca268da76425e60919cc4cb913b8ba27094082ae269da37174ccd484a2644e2e44c3cd1e1cd3b0935d6abd))))
(br 95
(k 7 11 0xf50cb448853d6125c89d2e4ff226f54ccd47a8b96591b799094c5feb11358da6246d96f90998d92a46cfa1eb311fe8517298a747d28884c6cb9262ff5ac444753a5c91d4464e7982e65e274b93fe4f1d0ff93c46061722c6131713a4c57284c748e932262f542562ff998ff2c42669265cd42e49949a062b2a9162b92666965c744993165be42d5fe0e61dcbe7cae498a7affaba2e454ff93c463755)
(k 7 11 0x424b942cbc9f12284844e7665c5d727fa34849ea44cf3212837fac435e721af358490946de616289ce5097faf42f612156697a89ea62419a5fe22a9f5cc442f53a32d1f4491f2673144dfe3fc988e6a19e71b23620d3b1348899c5488a2a8d86b89cd4254f78da6689cc572f9))))))))
(br 81
(br 141
(br 107
(k 5 8 0x12d0815acd45a89baacf15bc740a94f4d296b155622b3713eab2044b9562dca69565f9b9a56b11)
(br 142
(k 7 10 0x5bcfd2f123150819a4bd48b143ca1240d329d22265846b2d1113616e7348af57e2a4972225e9cd6b37152998b71f25b97a974d8c51275fa2c13b275fbe44a87325d8ab748cb45ba06235965e8b732d1116ebd4dc8c3e53a2556e5a89b12a4dbe57af1)
(k 6 8 0x5257e992f424d7e4557af90bf7c85bafc9779a6c2b5f208d5bcb4256622dcfb1979c4c5b8bd798bf09e9a5e64fad6222b49114d9388fd2ce6b515548afdf309)))
(br 101
(br 145
(k 7 9 0x9d81ac64dc748e821d3b3905f9c9e57a224809e562f5065469e22c4812329d17af1438670cf338b8789564ece4465394e87d78cce0ec30f128a78a2d862c4890795ece5ea13a80a72810d31d2722b2f12329d2faf52327)
(k 7 10 0x619ef170bf2d4c388a0a2232d414548d2f18ec9c618f513f0930d7a5884f95b091e256b0e0a30c568bd2b60a21c735ac25f209649a5c82a321868b275e32708d24ce6464b5478bf0bf194ec5e3b3312d41c48a23270f133d1e3b03))
(br 129
(k 7 12 0x1866bc141314e4d6bd2c453b0e464e54730e22096ab58ec3060c95024c5e2d782d2c4451d4e8619af05475e28b18615ac358863b0e2212761ab45ba460a17cb72a62249925a69a1bd451e0e0f2952658ec30bf8392e47d3f5ba463aab)
(br 121
(br 99
(k 5 7 0xa5a4e52e271923a88c8c44549bc96223485b2843c4c93c258b05)
(k 7 12 0xf9444bd222c5849eb4b10544582629115ab5c2f69602349abd5bccd3648c8ca0a91d6c88a474ba29cc2c511918b12f632444b72f4b147e0a222f516a17a45c9d0709246266978fa6c47d116096ad79ba04458bd4d817b3793c244257b190c3186bd93c46968f07ca225ec24f535c7a9ae8b5a97e16b1f2f444e225ed2c24d1145c9e329d))
(br 137
(k 7 12 0x9cc8c8886b5ec64489f3050bda58b397b390f52f6726b16e4ba6e4652e0a2d5f35305fa7e22918bf7c8a72f488c64b59c9ae20c7d35cf617b1923abf4da741371d44632222ad1062363a9b9182a5371d26a969f24dab60ac713e47d5a25b1d4449391d6397cb709fab5268fbe4fa22339475ea52c4e53323474f905b96a3f054892d18b051f2445055bcfc42434cb60a7cd2daeab)
(k 7 11 0x11d11f0529645cb6f120a8eafc0be991a44885f25e028d2c4469354ca2218a998e88a9e563277a85ebc45f13a7889d31cbe11a8f204829ea17d7af135d2c4793a2358e3d480af5e29b0692a60a3c5ea88a2c23e227aa0e4464e1f4ad63aad8723))))))
(br 99
(br 121
(br 125
(k 5 7 0xb29653ec4c5a95a21d3a54c248884cd94ca4451b3dae45892d56952c3)
(br 69
(k 6 10 0x6494b8ca0a91a9c2d62282a3291ac491a325b893a0a439fe975a91932505538c923488a144ee3224f11a1a5d63651193254e25d624bd1d11d7aac56b01)
(k 7 11 0x971622b4992c6ca830fa2c5ea7f9056184393ab52b484ac41929d5c88f3155223d6a939d96c3e8c92767cad5731b0f5415194184756a64a0a935489d9a4c311b4b29683538a92c49d94b93a268dad52e6b1924754b8285b2cb3b13b5cd2e3213ab2963197f82c6322752d64cee0625c5cb26367b)))
(br 97
(k 7 10 0x26d4b08fa6d5b0511f56a96ab105a5844d331d415570308d538b1458f114e832348f4d903088a5a95399174355c8c1628f8f856c7e0a20241a5441a744d4a1a7f6551e264fd3923e3ead888256234309fab60a58a3e46fb)
(br 125
(k 6 9 0x8d32536b91131ce1212ab70f6a92b536274b115a2748564a6d731116e548c95c9110e71f8492d11a8326e27050b111b55c4cfa16222b114ac8d7258d1b11b4aa0b2344d371d)
(br 129
(k 6 12 0x695ac448c9e22dd1b5ac742d5721729d2d63ac94141965a4b60a1053dcc53920c82ab44c53951cf24ea36a1c744b9323e9394eb25fe32496992254895bc75eaab)
(k 7 10 0x64bfc485269b1628f81e51b0511f4b63a9546d372323a2b4569155ba0e321333925b1d4448eade4647496a3ead8293f52d2d096ae4a9429ac2155a549f42de46266971f64856992530a3add0623e969a47ca727d568f52744ea5a7d64d2c8e892a5b1f64c6d5713)))))
(br 90
(br 101
(br 75
(k 7 11 0x93b2464c8c93c444257a1eeb91ef09648c94260b530ad88899c260a222b9425e64ed273d49993346e7b09649a49aa7626af3193174147988d9acf764ced727aa348f8ad276c98d8ad326667980ca8799c7d1b84be448893a76b94688aae50946cd22348d9a52a1264444b2dc328b234a4ce71b0ea348b70b234a4ce73311a3a94354d27275f839ccc938424fa9399ae60b1d)
(br 123
(k 4 7 0x23c4991e4ec2488bd40fb56c15113e526b9)
(br 129
(k 6 10 0x49e22b904eac646f50f12c5119e85723448cfab19c855d1c9120e62ff127549274cd3a2c51e41d4725a4ea02a3a3e58c9d564e5474cd6f1d)
(k 7 11 0x1271d1922e60a589f22c49304f78ade3a8b0b14189d5f883559334987f9228f79888a1c82a3a3fd1a8f17e9319288a3aa1aace61a48d13a49c744566e48c2bbcdfeb145c9c7c8f9399113e423e7ac97f9113e449956c95c83c93b22d728d2f4425218b9fec90ab3992a5fbe52211a48aac3c4ce13a771ace6930fe4593539a668aa54098bfcea5baa5161fd26bf047916a93eac63b1b))))
(br 85
(br 129
(k 7 11 0x1212c490962ff22658c4447a8616e91898a4ab4c95c8ad24a49686c924298d1dff052761fe771e282a9c97a1a363260e20e4bc4ca1c14454d295568acc147fac51e116ac9a4314fb9dc840b664a467f051224bc4d6f1d)
(k 7 12 0xff0b1479111a56f1d1211ce3a7f8b7a5a5c9691d8891d324222c945ac5eb272126bbec16f4b4bc4c918c916e3bbe44fc44e6234ad2129f35c6ba12919fec91436bc467a4244f95ab93246bc449ba76918d7a19271d90878b5d1115a48be4499213486988c752a192ff588222711f46b649116b92d8ea5e271b))
(br 125
(br 73
(k 7 10 0x40c4b9ee81a7464848a5de71b13325e82c0d0e4cd1b33834c45054b84569f052c2404c942c45eeb91e613b90a26f34b833ae47326e8cbce662e4a9a1c97c45ee12e39c4637090ce5b8672dd2e2de0645c45adc8b99c1d4b789a5e371d)
(k 7 11 0x6b888b5dee9f0e24e86940e3a11940c143a8d31d445ae2f440c1458c74799eea5c46129709f82992324811a448d1b8aa7e221339b9728ca36f314b79a37118484566e81c1426e8d9a52e10a8ad0d1b4fc45ae0d32d1153ce922a434a5d1588c6c4b91e5bc0e3a8b))
(br 121
(br 69
(k 7 12 0x126888f547c9c2c49d8ec0c82a3a20cc5097939f48f848b14741636593c45ea325194151d445af371027c99282a4613735cd3053264240e3213f230a49a6cb27889334063ab90ea648b2c8490a33052429ec44d224b094851946a3a286691f562ff09bc74b15492e4bcb14442de062d92658c760214946ae50935c4bb2435d3f112c67b1b)
(k 7 12 0x4266e9712e9313e26e7f9ae872c52e49c212d74f8d7163094bcdc21cf544d2e27dae9d0b14bbfe964dcb7106974996c2467325c84d2e4e4760640d726b0bf16d6e0b95496cce0fabf0fa488f95c9ad2f1b))
(k 6 10 0x89c740ad325732f8886f16c97292bf8ec6c8d96e16f217f88db5c34bfe221434bd92b914e46bfc46b5e0a07d64bfd6216ef12c43a871469925892f8ac6e3a8b)))))
(br 96
(br 85
(k 7 11 0xfb1fe61c8c8b91f445f62b4ff11a4455a4fa034b9194b89a5c1230526af54464625e261cd231863992f1112e56c15972708d11acb11a9f12165ab66a18a9f8887313ebf44df31b13d80986465fe594c38888d20c17c835ba449ea325cab60b03)
(br 101
(k 7 10 0x9a9e680a343cd1a9d07f133829f2974a8f10fe4588b82c9c4ce6a4d5e64050591a5d1a1fc48d0e975ea7c4f8ea30c619fe8d82aa4828415f67f4f8f74d8889f254d3382c2480a22242692360a50cf326b337cae52ead)
(br 97
(k 6 8 0x47d03136bd17a48cff1ee81af51b190955389f1368d5c86f2355211ab911e7b1ee9b56c14458f5414bd998bd41606f115a17220d3b112f5eefb)
(br 121
(k 7 11 0x40c236b77c88da6e468d04f96f1b8897afb081a2d4e49c8b4f88d4cd3705018a3aa9cb727e22738da06bf08d2b44c8ea469dcf59a8751a4568814a875b29ec4a87556a7e222228fa372d04acece649ecb197c873204ff22281ae42ddfe5ca34424d7514e65c9fead828f50958db5c3ece649cd79b93a832263e52a1ff3382a6d7a97)
(k 6 9 0x23646f725c2e62235cb982c0c6b97212e7ba6d7a0e70935cb912e2b6668f8975ea6e0a206d72126ba0c1ed4b4b8bd45456c1497a55ee4546b93e958da6e22fb)))))
(br 84
(br 130
(br 129
(k 6 9 0x799ac2b4b6a71862e43cd4ec3a59ec1475ba4d72fb1722e51e1a48d4bb2c1dc25a5cb78e89fadd2264aac32d8630d5618ac30eb1d7891d3cc852357251ca4a8e99bccc928665c75fe8b)
(br 123
(k 5 6 0x478e7091362b526b915ac30ad849861f69323572cb)
(br 69
(k 6 10 0x8519e4e8392741c91ae483bc48ebfe66c304fae4c3938649723c58727919373c4b999b2c2e67e4254511ab999bec4dc88a42a4bfe7e3164e2e458bfe8e136348e632cdc3491ab9121a4bfe66f3)
(k 7 10 0xf314b26cb65fb0c4d8b949bec84a0ecb027e966b619562ac5c9863fde649475849fd972725a15ab9296ab898b92ac7310962972937d8732e4ff2669b172937991d099a4ead3ccf22b499c765ab90b90ea7399c259697))))
(br 100
(br 98
(k 6 8 0x6ba2c4cd038e90935c8dc7526fb12f44d2626e8dc2516f311b39897898818e69923c977f91b44daeab)
(k 7 12 0x17f33659e709156d7212808ab17e734ed144988497e733fc6bc6de608b5fbfd9624c9b32d5a07b81a1cd71968da6d3b2509326cab8984d9334b926cb1f62ae27110e64e93b44636f3849113cdae0fb6517e4b835d9516f316579a6cab1362cb2345b2dfe7505fbfd1635d097d87f93384a2de60938bc24212b14791b42516ff6583ccfb84a273322e6bc6d3685))
(br 136
(k 7 11 0x172589860bab93da145c986951ae5c987150936296e24c46d16b76b88da067ba4d726199424679a6d6224c9b0f27b8eacb56879adc4dac45ca3acb4a846daefb62a5c8188e8eb134d87527c49d038ea55962547fb1422d3e9d6189540c2149b9d5371b79afc6187d26cea206b11870135c65a362c51648d132c52e48d2d2c6071d4a88d9fc970e689c24ff13e45b0c1cd138db5d8aab)
(br 142
(br 129
(k 7 11 0x22ccb1162548f65c8c31519498b912a62cb5194588ca469565a5c5b986658b732d2af10d66292d898ac95c770fa48d8a47a868b0d2974a88d12b1958aac2c4fe4589330cce3142551ab92c52e12a62a4cc36b86716c8b0ce45a556efb0c54545bbed161227fd0c12343b293f91a644aa629fadd5648ca2c9d430b3c8d165bccd96bf)
(br 141
(k 7 10 0xbf3ec55cec5f96e79901558ab1564dafc559e6b74a8693ccab62cb444d5644df61014693afb454559f6955c825d22fb62a4c4e8f106f34937214a826eaa4dd434cde27516e489fe39a357e1369523562cb)
(k 7 11 0x4b4909629730c55c4c48d2e5fbcc2468b0ea4a89b58a5cbf799233c4bf6184ba6c2dcbf254c596a2c4692a25d6e35d8a937d9151232dd2e952c42e9674dc979188b1cd6ebf65ccc2c4c54587897e8b61923558f111a48d2e55a54b10ffa184a8ea8b91afd9727)))
(k 6 8 0xc52fdff0324635dfeab1563c481aae464653935dfec313661865a6c45956c391891a744dc6de646448d1a0ab3ec0e3339045a34978cbcdfeb1)))))
(br 78
(br 123
(k 6 10 0x41ac4ad2225f8235728b25e9b91b0c8c849ae5922fcc988b2c5e89326c4657ac3192b98b82c4fa4dc4c44d2f56963091234bd3e0e632df55ac309b30c935683891e4a9cd154f88564ae622fb)
(k 7 10 0xc319649d0361af48e992474c94588dc75260f64dcccfb23a4757e91a2d8646c8d84fa5e46bd12a5fc749a9fe236bf8eb25961fecb2441f665d9642c91164988b5f8cb7a8cb4ac7606b90bf4c840d32bf8e85fc6df235c65a06ff23692c7592ab))
(k 7 10 0xd27aa3c8e9933f0d75c98a474f94ac6c04d9a52b1d5b88ba368d2371d5c825f1b80ae48dc757afb04ac756e3e464c148288b4ac757212b23246bd20a64aae4e2f4c90bf5cbe45f8ab2dc8aae52b1d8db2c4191b1928b53812d014ac7464c155703))))))))
(br 121
(br 128
(br 96
(k 7 11 0x1866ba3f490d32ee3eb91ae6192755c242acbb7a8bb2ac9b93b5cb4e3e991ae848f530cd715628e6f1f1569bc266a2eca3186958caf42648da4e5da7c5d96e5fa357226434cbf4c927559a446d567b09bc6d7e46d1f69a7dea2dc9f15932a8c7d9a627e4eb91f6c713e2349f9ec6dae18e7acac55c9d8711)
(br 145
(br 99
(k 4 7 0x4e5034c9114d5922aaa684bc66ca8558ae4cd)
(br 105
(k 7 11 0x2425f9cca717e58a5c8188710e4aa5ca72c67626a2c4bd4aa5e3ab913e5f84d946b92acee26ca327cce192b92ad0e06523532b93143cb254e11a23a9d2353223592b923e5f9462737759cd6bd4bbd48e89f0d68ea5d7a2369f25d62cd)
(br 101
(k 5 8 0x334b91732711d559722e5522c49eae59a49c58a1d3b0319a1e55626693a2d724745ebd53a97)
(k 7 11 0x81a7f5948490aa4628952d536a30958e91d51ae41ad2e324b1818b12263627f21236b15489b2e4ab2aa9ea7e62c6d46f517a23e9b22e7e22c449729b81846c0cf511d44af636cd14626e9fc4448af4e62ac9b8182f6364ea6d2e23b3f26a8eaf435c0d72234bd2a41ae36671672dcd662a8c3d89d4d91b35a5dea40c8d86b5caf59abf))))
(br 75
(br 166
(k 7 13 0x2f4b12dc9522e8c88d34cc908569ac63e46c9fa3669c7e22162d39d88d2f44ee225ba563ab904f96e958e8bb2fcb746869cec43a15622159211e225f69b0d34a9cd7b090ab648852048d3257247d1d5eb5c1967dc756e1a6855891d22f0946d7acd1a62fcd31532d8e8659e499c262e4b44e57a648cd5cb4e3e26c5b9a64b47c64b5c64866a356e730bf398bf2ecb92c4be6ba7e36f5)
(br 159
(k 7 11 0x484b70b58d93b90a3f5923e96af4908c797b254124e34e3f3513b49d7246c95a36c72fc5c97ad37a8b92d49528c876bc441aeab6385e97273699555f88fcdc46eaabf2432d5b86baf4931aeab18e8d89b9badd6b1d)
(br 180
(k 6 10 0x24e66a12173192328dadcd39d9417aac48b858cee32bd02e56b3b909093d497b5e3649c5ac24f58bb242d4bd6b94b17a649632746deb11)
(k 7 12 0x34e3e8dc44889961631f12ab296319485a73b11b34d625eb341769d8b86497ad38f9118dbd45e9928883db251117a5ad0636d71594ed62465174d57a05c936bb5acbc5d9971764c2463896aeeae17ab5126bf35ccb25ab7999451631f4ed371375e9cccb698bd126bf19a2f6aa7aadc126b7a2a24a092fa4ad6371d))))
(br 68
(br 159
(k 7 11 0x8f15c8764946b508b5a8b551aac8d86bc4451c766e2c4d764846dae8ead4a091f8ea8d56b7206335f6bf17a4451f5c8b166821d92b52e48faadaed31418d92b3ec55b5c32562f5888b50a96baae3ac7)
(k 7 13 0xbf05059a64ad4a0aadae282cd24c5f91d5a941669cd6f1b1565a9673357e2831b1455066f1d5ba8c3b87da82493362e2acfb5baec2ac9bbee3ac70d7506364ec28ceef533451956d78fb4c23aa0add465d8f535d8e177174bd7e2f4b116ea30cd8b832b356ebb0476229555962c77d8f51eabb6485c88da15627d2368f19a26cc92344aac572fb1925c97ad70a32c57266c7da74d))
(br 61
(br 159
(k 6 9 0x4458aab0cd5691b1471f4757219a7721d622228fb5d56d30775187ab247ac455228d9abf0935c8d7558f51eb115891135d093d592c7)
(k 7 11 0x4eb24ab81b0c3d4c58dafc5fb347d93346d7e156b96ba8c3248dafeae23eab10a46afc4693ac953aec4766e998b126c62a7c3d57a5897213eb166cdc55b5e3617a35c675ca545e972a30855c93961a76b18fb4c2229d0f588a55561ae848855ca75922332f1727a99b2b172669ea3d4cda7c6d62c7))
(k 6 9 0xab24250636334b3a8e3abf1625597e3348e8a32ae3eb93b90e23e88a3aab6bb4c8d8ab2c62234c6baae3ac7))))))
(br 143
(br 105
(br 75
(br 88
(k 6 8 0x1592731d09dc468a324894e536ff04a92536555fe18c56c14951fe98a14be18c7b15a4a90a4b9dae42e60a3fe423fe72cd)
(k 7 12 0x4d8997a89906b4cc844753e9513e4c913057f8ff2659abb111415fe7a8d73353e222f533532c12228e8aba7f1d8291a04ecd51d359249acec24a770533532b905f518d72f2b9828b94c53966882bfcf5272cd5d86b254988d73fc22ae6930514d56505989599cb35121733912f9ca3235cb9aca553abd12335a5e4f48982879416760eb59157056b88ccbd21113057f855c45eac9))
(br 96
(k 6 9 0x4e94944a6ca317633546990775db0c2b8265ea3d4eb21113053baac828b94c8991194e9744c92a829cd86a723228e921e4953989dd64ac9328ca5576265591124cc840aa899ad259a9f)
(br 68
(k 7 10 0x12ab12f43267a338a312aab3b8b14c4215633b53ae45e9922b2bd98a421567914e5a9772114ea388bd44be7298a229089f1de0a4e482cc562ff0bb24c4c5392ba6d7a4e4ff1dd620ef0514d9c84dcde62bd29ab14fb345c8cd27d7a20a88dbc444be50ce556d7)
(br 145
(k 5 7 0x146559dc4e56a5ea7c3fd56c51462630313b394d86716a9b102cd4fac432442ac572a7)
(k 7 11 0x31430ceebb1867aaf49c986b109d2143093a4297d3b3bae46297a5cb5c2429cac5363351e40c8523a9dce46197266a42216226d3b84ea6ca30beab6bcfc3b9ae3345c9857a11a4aaac9f0cd59d3e675d94e35ca714ebb028cf7554cae40f65dd64ee4bdaebd4e888a0a9f20aab13e5189caac9ca8cf2bd14682a658a13633ce4619fe5c99a5645193a429ee72772ae4d99a9f29d6331)))))
(br 93
(br 96
(k 7 12 0x469272e5462e59a12e3ba366244ccd157597ccd45c92751c44535595e85151b3188bec226924c9495e89530df32d1fe25eff3a830d7aa3a28a6a845ba344fa5d2b1909f7d8de408c35582053ecd0814ba543b8ce27c894ba35725146687b22573210992e4ce51553312762369aa2c65ff05)
(br 124
(k 6 11 0x771bc254b93b96eab08d2d45a93329b274686fb1c14c95c99c82a4e255872d17230e5a1275cd353d8c9354c53d26a5a87725d2b5987a748792e2274948931227351139ab242d69b195c99b1b)
(br 152
(k 7 11 0x26aacbd41ec9f4b94244d1a1dcaca5d629d0ce29ab78d82e69b2725d3afb28a2e44b94d46bfcce14625d2a58a7e3627c4f99c4f9627711a30cf6a71626593e974ec641729f2acee5b84f96254d144bbfc468b166ae4cf05061d642aeaf135e8b712e5ba55138e82dd53452b6b1aae0b2d)
(k 7 12 0x11b0cf0511ba4a7246c672768afb2730f22e5256e45c8eade267acb4a4a3290a364844d8992c5727fce53a1325ba3c44aac4ea6c0d2ab15689a48ab9cc4c64bd65a9705e9be324b60a2759225a4ed5c4ea9d5646c9d1727f8df051425b9564d9eb2d172668b9334ca3357afb448ff11a66962b91216697222697a4258ad5928cc6c8c87b648c94d8c95ca7455d6e2d5922f5367acb52f4d))))
(br 101
(k 7 12 0x9b9f6558b133662112414feab60c9c4d813e675cc1552105255729f60833a6c609729f0e6b7668a90f93f89b33b356213e952c53b0f136235055b9525351d5a88f1fc47936672d42a4a126e82887919e662cd5893123c874e9830312a112b982882c756a43c5e84fcc60a7c9e59a234414955c99a9f19abd6091d17a64ae53a97)
(br 97
(k 7 12 0x10ec555cfc5390e43cfb3fa742ae0621ca7879ec879f6cd20a14e4ea6e1e12d628a3c3d1935d3b3110e0872660ac56bcfc9fa4ef95583b8992c4c543cfdf6a310382882c0d5626c3faae1e15651a071913621d570f3ed3ac1)
(br 107
(k 7 10 0xa724c2742b28982b060633519112b5326369b23626c88c6e6ea313a0f69f8284b1ec9f6096a25e2260a66a6d7a13ab564a5c5aa3611d4e93f2b4eab54b85bcfc20b3f5b84f4756a892748893f8293f7cb1546ab)
(br 81
(k 6 9 0x136730cd7d8b14da042c5360ca892c5f6b905e85f48c767e0e6438be65245122f4f94758aab0a7224c57c9621cc87a253f0b10ca897acde231b)
(k 7 9 0x49aa487b34c10b53363608981b0491a1e8db353667093829054488ea24f95a87ca06ab415821128e9f2b5046a2537051f30f669cc7fa36234a4af5823e460a36bd6689527e609a460af55617282a24ad27e1ae36b527e8db35264fc2256b1b2364fd1b66a6d6297)))))))
(br 98
(br 153
(k 7 13 0x698f530d46bd0f6c941428cbb8ea3646c5d99a3fd531da6854c767e2658291d0417669c5e9a334d391ce45d96210ebf0f6c314666ade7e60c2419ad31febf8d85b986a3236bf0bf28c9f35e3687b4d7a30cbf1fed35882dd4666a8466b4c1dca78d8cd13e3da8e6e5b9febf8e845adc609a649d76ff82cc414673848b543d9a6b90f618b5186c916e6199b0f5d88ea8c810a784a1e8f23a9d09f66c6da6f9)
(br 158
(br 124
(k 5 7 0xb72ac5b97ecd20a5f893a4d1155a8c64956bb2128788524e2e4acc335e22d3)
(k 7 11 0x48cc14dcff1ae2fd76668cd699831b0c3669394256a334ff425a6b10d721e93c255610f49d4660c266e34c84aedff0509d5f93f1af1b2373148d560734f932bf1411cdea84aad821fe9911330e5a51e62ab5d83da828918235cf6991fe2aca74388db05ae9f1317fac495b0da63d42acd2c12361a55646cbf34d62895ac4443d1b5b8b1186849170f71b6b92b46d237aaaca76984e8f555a2576c9))
(br 173
(br 93
(k 6 8 0x1130f227390f9425398ecbc5b8bd32612475ea619170938d87d55adc4cb1e272d063c14bf096b1d12ab898ab14ed31121274f4cafe361eb413e48dc761f31)
(br 105
(k 6 9 0xab96c3c19a7ca64399fe6baf466ac6631b14658939558994e6464c55915651d25094e4f6186a71aeab26ea30e666a4df31d0ee5187fa4d7e618a36b91b2972b5392314b55cad0f11)
(br 99
(k 6 10 0x19b1b12d51c4c898cd112f544d0f98895ce53184ac4157318990933636f912f19a9389923988d74265b05044a854628d322256e1ae424e6a115239cb428d12f5558bf19a39a249bbe5271d)
(k 7 11 0x43912a912d3f9413e50ec107324d7e5b82243fa657ec10fe399aea955c6c10e6b96eab4c6262ac55ade461ae2dcd755c4e7e0ee5baae1e1f2bd0918e91d7a99a9922244532d70738882ad32d733682589f2264f91813999a898eade36a3))))
(br 124
(k 6 8 0xc343c43d6e61a2cb5937187112f696a30e66b99a4ad86d30d36194566aec87a2249e121474b20a5a9428b2ee26c7)
(br 136
(k 7 14 0x246ab18e5dc4c918d395afc2ae4e958bb156519a65da24a998869bd64626e7fa64ab60d041fe5da252363845b1c5dbfd822ed92304a314b89b1cbb5b93f3049f9832b1056bcb434deb23176699522567349ca99fa46296872965da4ef50fe39bfd8341559a49683fcd73d556c795a467b0895a9462ad31050a2e462866284a1c116a12ad12f5639a6b112d11669cae7e43c5d946ab2fc95b4e62c3)
(k 7 11 0x12502a64a7ab1e264158291d048b8619769d0bd51976ab045ad47928562c789ce463946549765e8bb5fa463353717661af455ac61e0ff176bd1aeabbb9a52f1ec69881c8d8eb182cc42ad925e925588bd24ab14485ea0a64c94f605da255628cbb978f6225630598855cb58309))))))
(br 153
(br 88
(br 124
(k 7 11 0xabb345099ac3092c259223ab98284291a4bae63213abd87aec2f5362aa7725d9a0b541526cd30c8dced0212e98a6cc34e9311f4930894baf484a3246d2398a1572d30876992308769c5c4fc3d9a212b520a87b351e23264aec4991943b4d72cb)
(br 152
(k 7 12 0x82bfc26e06137233fdeabf1ea4d85fa1e9b4eb2c415fec320a8796ea321241451d373cc3d0947891a1e795c98620665c3c478879e4975cc156ecd20a1dcb7879472ddf616f1b3fd42274a3ae4a3bfd7e13b4a90a82ae51b3fd2ebb1964766e4e5194e8aba6c3b92ecd8d82ecee4392e9529a8506729e8e32d0f055c8abc74abc15fed3)
(br 145
(k 6 8 0x11b4b8cd45cec7f9161feb5335370315215281a6d3a1ea9b4bafc3d51e5489c9e48b66881c85194eb2c4b9397f8cb26e9f25d9a46572d3)
(k 7 10 0x212cb196a90fe5bb34a30ce84a36bb0ff90b4c425fe5b89d46c8b9ff095d919277092731d3fda6970b72a63a8d895a6e334b969c5e7219b1b10a19a42a5cd382ae642243051973734c659a65ca36fb26e908a73d6367b2369b9f6a19ea9784d342a63a17e87b0c6692eb78490512ebf1feb70b966b4e433f))))
(br 78
(br 124
(k 6 9 0x7725d36bd0975eae45a9922561e2d447b2464a8522324934d88cb24935caec8b8b92f632d710a22ed35e94b28d42c3)
(br 100
(k 6 11 0x6999687043ae5965d9af21212bf09b35cb94851213b90ae4d72425f9af094ba344492e5f84bc65a614384a32975dcbc232b969919424ff5d9ec4250f464f6c3)
(k 7 11 0x91ce45a8cb35df65f8bf35d830921e60b0c6586992f315d9312a4bb25d7e1af3f1ff3161c742ec5d9af1b9084bb4cc326224cf54c52ebb2468c84b976f598afe3a99097ac891ae44f987598785da8c81afe3a26f1748c2b31d30d2a51c3e722d4973eccb21ec325a284974c61e25df6bb1822630f61a8c4492ebf8484aa8e8e861a56b33125e186a3acb045f8bf4d8d35cc8e32bd)))
(br 93
(br 124
(k 6 10 0x2131709b8c89f11eb7878c14b49b3352e19a9f698a764d1428cd325d3634c51c3e1243c4fb4d9b1b12782a1e27c4fa3b0513e49c652e5a825d0a49a65a62148cad592b9)
(br 96
(k 6 11 0x32e328d9fe1fe8da1f4921eb9143099aa344c4f57f90f1ea50c6e6a992321864f9434c51b2111a27d03195c9ff0521e8b9fe09766c3c1dc9766b4c3356efb8d88146e32bd)
(br 152
(k 6 10 0x8c8ab9fe9533444a36374121e8c9fe16e4bb3636bd0952a43a9ea9905bbed2a43dea898d84ba55721125cafdff1d2329391d30c16d0249d269f5c8abc7445a1269c85ff05)
(k 7 10 0x4663a22ec984a3c10a5a91b0964ae484a3b1b3fc20aff909418d84266a8d1ea7fd062e50cfb8ea244484bc14d37f92d34cfb8e8974b4525fe5cb4e2e16a8297e699272ddf68908badd1e414c95c9fe9784844b245089f1eaa129d12d31125aa7a970cd5bbee374d))))
(k 7 12 0x8d972b709b3e61ec30bd8d898af572bf022e630f48d6e43d8612eff1331b5f92364aa47f97e6b864b5d2e7cad45f8bf4c903284b55b841c150f618ff26cd723287b0d7ac118630d1e0f54ca6cb53046b9eac98d86924c225f2b51127c93b3d4934ba3482898c1435cf4c37ca1572d3))))
(br 158
(br 93
(br 141
(k 7 12 0xa4a7c58c6b23cfba48b53042452e9898319226828d0ff8b87f9ea5cd345c91331ab8ab2d4609128d5b897305494fc442e4f64b87b1194256a972b91911a5f92eb911a8936ac410a7aa252e254668ea3ecd488bd58209340d2a42d044a90b110d32feaf350a29691af598a641628f3ed121d44bcd658a14f51624ecf535ad52ec9)
(br 127
(k 6 7 0xa725e424a5b4e2e2ae4e89121899358b83ec665e20aa6c649dc264e9706992f3b8c9578984c963194164f31)
(br 162
(k 6 9 0x1d48d98c448991398a5e93c1445d274bd2ec905fa746196e9596a2697826d1a61cb62e12697105465268d25a49aac4eb264ef9)
(k 7 11 0x1ce234b8bc243062ef514e4b98296c4c4b5f240cf560c9c908c134e2e21e64956f93048488160a5e4eb90c944845d3f112358212d8899245e6b1316264c9d2e12f2d2331310996c5c879925592f277ca748894b297470ab9690598d5e2625a245f7134250593927424899ea3d47593a5cc13e62f61))))
(br 88
(br 105
(k 7 10 0x88d14abc6c16a7d9b91721c8b9f55625c9d9f6370912b8893181b0c8b89327c978db34234ee5390311b114b87d8288710e8b25d2a232918f28714f12e53d16468d9ac8889729e373142ae4889264fc40d0f232469735888cfc4853965c8cfa21442c444ee3291c1662ff)
(k 7 11 0x40c46deab71037a9fecb0ff45a363fe063fd7e07f5591ef507f55c24ff65a240d69b8d9fe4244e93684a36ff5fa5c848b58da067a97211f0511f0f3ec45deaab61a8c46c977aa060f24ba6c838791b7d88f116ff2131b5a98613e48cf947c3d96cd))
(k 7 12 0xbf0bf23636b721e2757ec30b2478ab6b83d46964b5d2eb51564c91b2d56e43cab618b56bb040c93e6126ba4e56192f59190935e2e1eb23b78c308d91c444ad86f91867ab268a0d760a7c8d0c17a88d5c9ae991ae7ab2636d3)))
(br 88
(br 99
(br 124
(k 6 10 0x1278788514b22d06b589ce45ca4f110ea48d13196aac3d0a32e0b3103090a8b3e90511a69a157249d87192124658725)
(br 145
(k 6 8 0x2aca30fb429428b146459f40f68d8888b4a890a6299828cb28c46a2c539ed0ab913f4194641516cd)
(k 7 13 0x113212556232b2132510a4a986849ea9092b30d091f684cee321553d6232b1eb259f9ec899278482e4f5a6cae220d6234fa3d543652274d908cd92a247aa064acfb2ec7b8888c8a5a1e8d20cab34e234549672444216771943c3c9421730f4e97c829a65c8872e6323361e6d6587aa27412274d02aa352a4290f7ac451331)))
(br 105
(k 6 9 0x5dd14ab24a1dd7681a74a293155c244ad315585710a819fc88a06874eb0c8bb344ae2248e729089dc8c3ebe6324448790e33a543e6328795588a1421d214cc1662b927e089339032150f0544662ff)
(k 7 11 0xa930d3a9b07ca628f669314eb2c16b1165816347b2d9b31879fc13133a6d9643cab6196a0b791cc52166c0c1eb375a92340d9a3358648c988cd91c0c5493a5cc3d968b212669722622864b0f3ec92aad86a30ab89a5e49d214951214587c9d19495f213a5c9fe879f68d09b4eafc1dd454967244aae62bb)))
(br 124
(k 6 9 0x50905464df270c392c5c50864ae45a99250b1c516329d37849a757f1308f2289b649454d5315c898943091872d639354b51928a63cc53b0f)
(br 96
(k 6 8 0x1431123446adc4891a44850a9dfe1f7094653abd0bf5c837c14d3222bf7fa6411abf8b88989a5a11b139886b20a1d4d6a71414491317305469de4eab)
(k 7 12 0x1ff191fe2e4ff8ccbc829925f9560fac94ec4c3368244e42968ff44e5e48446c443250590a4e3fe5e96d269a8913231d42698348f6952f55644d0f4684ac45050da8d1567faf4c218e7fa84829bd0f3ecbf2427aaacea0d2ab28a7f9131ed56bd0cd639fe990f5639fe5047fc147ac44da31cff4ca351217b0f44c34d7b2f29a9a8bf44e228d26a43d135e91388b0d3b31)))))))))
(br 97
(br 124
(br 153
(br 105
(br 71
(k 6 8 0x14b3345c97ad713e5192b57b144650f4385ec750f6b8a317b5983a742bf2b15f2335a9c7f8931444ccb487a0e3baf52a24c49a64bd66853d7c9f3260abb)
(k 7 13 0xff50aec78a9c508a17fac43dd362650553ae43fd263fd3244d154751722a8ed4cff3c542c51422c5fe26d72bd0b94d9ee1feb13b85ea74b9438c527a3bbfc9d579ec2ed621729d1424297ab1438c507baa8cd62976ff1769d5784992c4e89d20a66a15e26b13a4a90542aed4f070a735e2a588879156ba148aaf57235c22ed742a9cc57891d24445a7c4294249b5d3aa3))
(br 120
(k 7 10 0x3fa8c5e85e9e59a1138aaf582a70fe458bd2c645a8546c522e49905116c550a5a4b451542c15eaec0c916d72565275ea1e960c95ca14939e8a72e44594e5950ea124c5d87b3faf62624cbd0ba5ea8443a4e8b9176b96d469d)
(br 100
(k 6 8 0x20a8f1457b8ff23d62851454091327dfe21f2b47b142e62623cb9828773fc9323d624158abb067458d61428729cf627b2311f2b0732167a7b5791945c57d1933c4c4187547ac5769d)
(br 80
(k 7 10 0x31432deec10932de0abb14e498952157662a8c7b96243d8a2c465bdea62c54622eb19553942576810b73160a0c5848b13168aaf43a3cff1ee8382ed467bd162e0bda5d1d1729640d7c16cbbb39ee05db2a3c87a5d4e324e5311468bd253508fa5a6a19d272beb2a8d0345176524ba40a6b538789b0671ee8af714647d2e469d)
(k 7 12 0x29cafa468f08f5e8b165895abca323c9ba985b1465794e479ec42a6d3b0f15e2dc5b94ec1162bb12a62865a54e6afa28414fe45b34163534650595996af058d4e3257c93a2f5382aed1e7f845e565dabc526a6bd4b42bca5af4ce3d8b3af4af24d1e2ecafa9c653a83)))))
(br 145
(br 123
(k 7 11 0x1069d13a9f1325093e41adc578518674ea867223ea72bc5c93aa34889110e9d6489d1824ea7cb7a59ac56d4226502638ad04f50ce4a2b254b4e9ec5091110ea14e887265055c8ad2649d15a5153aa163a2c5091521572284ad1d58e28a8ac451f2143d946a12f53a9b)
(br 98
(k 7 10 0xcd0bd788a113ebd4e84f9ac8ed6c2b33927d0f1f55a8c8e87706b1ed3a55a1c35a3d7a2747b156a31928f88b4c5053d08727592698753ece6b62223fcf19ecfc8ad148bce6564f49e8649f6735b1179cc7d56af)
(br 88
(k 7 12 0x10f51b2c49d3a10664a3d0a20c8f66abc458cb11e5153aa1518c928419b453c9928f0f69d57842ae4444bd4395e9d698428ea8b63d1c658659e4ab1564ea85461164ea858e2f433a85a629c9518e4e9567d07b4ea844ea3d5f15055cfc4751e559e49d5184e8f27b13aab639352c73d1573f1426489555ce55f1f)
(k 7 10 0x358a2cad1eaf15e2ad8f1f02dc3d82519053358e2fc9fac72b5785ca14a123da71507b579392fd3d17e34cbfad8a355abc28e8649d1ebd0a70ea2bd0e6710e5ea8e2649cc71e28728abd44696a18a85591e3dabc4394ea31363d83da1ca355b1e3e9d))))
(br 149
(br 93
(k 7 12 0x34ccd52c3f9270504ec4d42335e255c4790ab1649172c513698b716e3c4c92851f171a67889d5099e97471263049d13b178782059a67699e2093a8485a19bc33cd4b71068b9355164e9382c545b91e558b75899a29693aa66f3243250ab922eab82c7c2c51e5c953093d351f0541849c4d0f78888cb44452d4a9a4af558854b51722e936985889b5ca143d8511631747a75933d)
(br 105
(k 6 9 0xcd52c338f153cf4285e23363a88828626f152e8e29c930ceaf9eb148b8fa1625e94745d43451425ebc41aea742ae4ce51c579f4a3a4d1f15)
(k 7 12 0x98a7ac517252c43afd422fd2651c5cd357b1504d55682c9e3e444828bd78c9c2f54e2f4cb3fc3e2ac1083829e25f8793c4cb4551f87b345f8c9414a2c3c7886b21e78a0a8f418cd3c57ea79e8ab8f8a7274a294e4ea8429e1e828a721d1778a0c21cfa8baac0d69d33996bf8a93d4149e8ab9cd638abc4a29533c67b0f10e838f647aac3d89d33afd8aaf)))
(br 137
(br 143
(k 6 8 0x8726c3d9369d31c639310f7354ea849ea721ecbb1624a93927d3aa39aaac14cb652cf62ad5e24b4b63827e96afa1576c913f52d460de855d8a313ebb5598f05)
(br 123
(k 6 10 0x142bb1315dd4c286630f262d30bb93b2450a1e1432522251d4331698a9a8b27648116c92ee8b2710a88cc6329d0bb64851d0ad398ae423287a74751a687a166214742b4e4ac7)
(br 138
(k 6 10 0x51d3aa114213aa187cd418e87275422ae9fd05565f8639ae5b18e5195e8717652e8e9d7885e89d50d1da725050d2cd6274b931c284ce51bc51628d56465052ac3794633a857727)
(br 98
(k 6 9 0x3c54622c45bc4ab5784e9e3476984eb24f120a649e33d5dc942ac87bc5461af4b1fe4e8bd78d1da6156951a6990ce9ca8ea121e2f5e29d5dcc46490f4e9560d655a74af156a32b6a3a2de327)
(k 7 11 0x22e4f192622f536215170f10a5e8c750d2c9aa624947d4c44e98ea19cb4c274f15195e223316995610ad30ab93abd633d2320751bc7b87a75424c452d3b25789354944ecc5a649d35143251ec109509d64a8564855c9c3c52688d0c7895634d0a4a93ad710a2153a34cab88cc67abb)))))
(k 4 5 0x19ca31ef2d066ac61e07f87a8def43)))))
(br 145
(br 123
(br 125
(k 7 11 0x12a50992af18aa303dce55e17ac10835b8f6af17a30a8c48b268a8109b6090510b112c42faf546b912a43992828254a68720c4a9ec56a8d620af4c942c93ab1c9a97a4b45355b51ce53111a5ed162225ec54d48c88788d14a29ed929d)
(br 77
(k 6 9 0x234bd1e46994739147190ce519172f43c9063d5428788a748f842afc8d0798a89942b4e2234c8f97ea35e91f10b3182ae44e8a14c50e4c8611d60ac7)
(br 69
(k 6 9 0x53456c145894357b24a288cd154223264d16229d10a7a88d146d30ca69a2b4d0f54e9a68aa662221f311ad1182ae4579431624ecc62226505143a2b2542c7)
(k 7 11 0x13914ec713e418c953a744f94e4e9325cb045c88f8eaad28432542a7638c94ecbc7a8812e5822844c5428363adc28c9d9c90548851ae45e90e57a76022a42849140abc53a759208d60adc3056e8118254ae49a97a40433a9c5fa0c2d8ce9f888bf64a76966b139ad99215ebd264c9408c90b1334754c8adc7d1b594c58e1eb01132ad10e8314e5783aabeb2a2b253a7b))))
(br 98
(br 87
(k 7 13 0x105122245e22b67d9571d4144051eb13cd644e9e255855c44b10d651a188b28eab83855c7455c4478c14f6a9050d6cfb3a8792a489a05562748ba0454902ab8887b3c52b12a47cf2ab5e8a11428f14228e8b5488f28f1d3caad6339044e8a8527483a44aca3c3ba0e43907999ec78a2eb623c4f67eb1a066b22c9ea067b9587b2dc4893b5b0f71f7d84e9ec2727958a3d56c9)
(br 105
(k 6 9 0x15678a8c8b24455853c0e0a5882b557595e9e429cea558ab88843a84ab588770d6558f6875ece44386b4788f9467723d5623c429dc873da64479620b1459dc8711f3ca3d561ea88a3d4ec9)
(k 7 10 0x11e4154e4cc0c888ab968f113243aae1e29e06a914207364aae1e29e069d1923253a11d445033dd1d564159a12d438ee81aa40ee7b5496ec978a2c1e51e0f2bd17e994e9030d32d2f5e2404ad202096bd2c63a23eb12f55a791474590e22d3ea90ee4fa6556a3)))
(br 88
(br 99
(k 7 11 0x1571115641abc29e7229e32a112a66a062562301019d0a5145956157398e8649ec64a2c51aad5e0f647cacfb81885254458a37d88b368953da644aaae2347156146fb16c51aad0e12c9f9599ca2afb4791d12a2ad642d89a475452975956931429e4af0774c92ad3079234ea1f4a297c8f64a74f71f)
(br 87
(k 7 11 0x9520c79232197179ca8421542c9041a5495a64d665864a14993d9071935b45bfc21421672cd5088ca2282a147daf42f9013db34f264a3c0ce51ce54264864a1e5649c877d81acf264a3ca3a66832728c92740d4564a1d9620c1d672a10ea43b24f69d2723267a4e5414f543809394548ac9eb608f9cc5c64a1e3e2827903cd651ebd06b438c93d9069d0ea4390683855479032836365a568eab)
(br 105
(k 6 8 0x83a2c458b95188b28d5677067509922f44ac0c855c880c448186b42b253a1927b28d568710a23435a157241d56a7)
(br 81
(k 7 11 0x11a155433908ba868b190ad8b8875e9e4828bd12533b2c19d7a2f4cba2c651a47443843954b3395088510ead21e3ee3abd3ca3c2160a11f29e0aad1f687af4f2b91270f2675e8a12362e26c2c8cb47a3480bec9c8ad8ca850e9d21e3d49d808ada8e13e3e8728e8f9dd5aab)
(k 6 8 0xb714e4c936672b699a2c8187ad0d0745aac0f52899d1621ef50f633c0d0e9d13632d1e14eff119564673ca3e0620a8f1335bbfd16cd)))))
(br 78
(br 100
(k 7 9 0x2bc28b19509071ed5e22c6b0ce9b818bf21c8ca42af65ccc8899621cc729e0627a75578cb29703928b796f56de293abc2bde2cb9ac0453a0629da61ed1713d3da9c2227b898819ec81b2eb28757826e5e871368f25e2a53940d4bac9ed8f1f)
(br 136
(k 7 10 0xab11b0f055ce47d9573f579171564ca9da62b58e2ac55a643d9364e4a955a1e1f1f0a5a1ca39c8bd9787b29cbd4a94b10f34d0e53ce5eb010ab3d6720af3c94339408b94e57a4fd4752c699172f2974d0a77ace43ccf53315)
(br 142
(k 7 12 0x204b237d7c658bf579d451903978a32feb2bd2642a4478f665abcea1eccb559325722a2ac33af6032720693c1c2057a4c8ea075264d70395851af53608d3a97a4cc0caf28cf634c9955a9c819135083ec0ca19092d40e021322a52f3a9ee3ec7)
(k 7 9 0x80a668f9e434e2eb90a123eab142658fb32d5f179ca0457a068f91f3a898c7d0a1f5031ff1f8a83dabc45e6680bd49cc7e6a99232465398a8244af34e721a739acc5e3e273351270d6f19a8959cd6602bd))))
(br 83
(br 96
(k 6 9 0x992329993d5783c537334f6063346695b198fc144f60a559024ac441e6b22028abc53251478ccd1540632bd)
(br 61
(k 6 9 0x27a5c9e303334819ea8fa7aa30c23ab1c7892b819036685fae546075acc7d8f3f08f569524f48299ac722a3367af14c88ab3542af)
(br 54
(k 7 12 0x2654264abc4c8ea64b4c2e6066689117b015189940447942c96985ca0679172671e2cd10178972a323e80b1cb74b19a818cd4158e698c734caf25833aa440d3264972d328a0bf4c9933d7fabcd72b099414ce2f499668b90f2f15190563840a227908d88ae44298e78a65a69b1434052a47d070c99e881cf6b22cea5d053d80a3da6ab)
(k 6 9 0x3248198e6995f2b2ac48992534ab8089510a2b4952160a6922e55a04214810d6795188157af62a43))))
(k 7 11 0x8b27cad043c0cf578aa447956c108f5691f23d56d30c92a5364c92a8fb1c2544a91ebd55854b3423d56264a963a563a2a49964abc12746ae4ab608f52232715703548475569520e5b9113d62e41d2755a34468ab4aa6420478a34ce96982bd5189522e4c833a3d7aa31324692a41d1e43aada63242b2915e8f528e83c749ac9d2aab0995ebc55e6b))))))
(br 127
(br 138
(br 105
(k 7 12 0x1623a8af2fd327b19a8f15a14475508755894b1764dcbd7a1764d91651304628c5a68af7a9ed326745c5788f1ec8b2ee670725e1428b099205729b11f56aae260fa8fab44ca7445ac696c7113475115089523d562271d4443a9354bcd305569132329ca634b5e882a4cab27572d7)
(k 7 11 0x40c578af9ec4c2da9a31ca1142af588c12bd7a2c433af4ab81c644cd1647606099a0cccab162cb57afc5e91d176505ea9909d2ee965faf6663d45dd3431d331d15e4c576bd89bc42e433aa64e2bc8e89322daec72ae4c696bb8993d5e4af484305773113da0860aed1f98aa4304bb98ae4458835785b8853396c835dd266617ea9304bb15a2a63a4bd76a70bb2d891a588b5fadc97b1c9fb5e0705))
(br 96
(k 7 11 0xa58b6bd0f252d422dc1469a746395e0eb4d8192740d330a9264e663d2e0a2e497c65a71f17a535112f5034692f44de244d5613f131112f5ae264bd33cbda62cabd4446bb4c22e6b96e8da6931a59192a68b058f91311a2f484a42a1a585ba34b70513e23e8d4c8495173faf6125cb4e66bb)
(br 131
(k 7 10 0x2fcaba0a32af116264854e55ed3098bc55734e26bb0b1cac93aad5e5d8579eda6c5058c155e459215041653546bc4526d6abac657c157618a504d63dabc789628b5f9211924e899415627b1628b10547aeda733)
(br 152
(k 7 12 0x7892b82852cea82c0cf6a71035f90332d5632e0ab124e12233c1606c52320ea339af034d48997f1d78a744c9562ae3ec711f1570307b4ec4e324749a8997a98a47481a653b2113a5ec4de211b330672de668b4260abb2b613e4f5325099c44d4217d2ad75d87b31c289564c91f44d7ad74e8a5af49f2124caec133136baad8a1dc41b1c214c54c97a266260c58ea0b579999d62d3)
(br 61
(br 166
(k 7 11 0x34c0b6758189ec0d9a324849d58e1d55ea711911657c865622caf142d3898d38f882a9cf19984299a9910a7a8a782aa469a567abb081c865629c46b5e2634c670ea81a9c69a06d79e909484d314ef19986bc0c2e5aed325e35d0a3ab263e9d0af95a3e8e90507d4eb242757669a66422ec90a56af34e22c5)
(k 6 9 0x2bd03226818eac922681aac13257898991d632d30af64a0a1dda620b0353cf4486be78857a9e0a1dda7331053c51d446060eac9414ab5787735da6c5))
(k 6 7 0xf10b7050af82cf41e32199a741d4ab64921698a0cce0ab110534c90b24d615ec915257c16562229d23d56c5))))))
(br 130
(br 138
(br 92
(k 7 12 0xa48c12c597352dc29cb13c933110b63787d22da6932423796e818a3305963dc519e45d9ae8b1aed34985d9829988a5429cbb14ed33999612b69d26221fc51aeca73785f16cfb1ae3dd766f26641e56d3498652fcd34c90f31cd32ed62851173dcbe52453cc61e3dc8b9ee6b9fc428f26ba4da6bd)
(br 120
(k 6 9 0x15a24d355e899a5648b14438a72ee6abd34d246288532cde5b89b196830eaad2ae98a4ec549aa45e97629cbd9a96e263330bd98cac4d90a63c4d2699)
(br 99
(k 7 10 0x1272b256ad10a2ec42ac56e0735d906a1057cad069549c649f955a0a9244d214c495d266a25e22cf798aed6e14f2b49c29cbb42cc622107131062626d69cad26990c19785dcc6264fd277d8509bcb7263110de41a4e56a9)
(k 7 10 0x2b4bd0795684592669508932dd23490915b9072bc99d7d27190fb49a220bb2f8d641ccc8bcad6ea924e49d2b888bd2c6624c5114c8a124429c93439e4579175da669224c5d90749d27538ca3c2649153895244a94385092349464a9378af17648834b4d5b492666a1a65db5c54933270a4cd68a93c5e22ab))))
(br 96
(k 7 11 0xbd2b6b2f12e431d324a8bd2b495308adb284ace7452b2c72aceb1f087a06ab1e2559d55b3d1352128cd141bcb73ad351e1251d51a7729d5621e8d5c9352dc1d6120968dac96e8f2624c55245eb2f108fd653546ae6661d45ca549991735c2acea778f8559dc8f1be061af0f8888f3c56e8d9eaec998468a5ccd23598f8fb938bb32c88bee2e3ed8e19688a5435cd65da3572f7)
(br 131
(k 5 8 0x90848b265af117634c8caed1e34cb108f69aed7234c8791669b1469a6abb78ccc2e666f7)
(br 152
(k 7 12 0x2ed5678cac2a49178c4c0a9369e30334d4e0a988a06ab152f1628992dd0f24eab0852fae495a7c939cd773d14e3c493aeca72e8d32ec789726749c69a9d2610a58ae48188d5d98af15bccc5395629cc53985b9cd9a14e62a4453c3c9f156d75187735cb7425760a35cb5c39a9da62849515f4a9849a9265b9d58f1f1465d8bb43d723ed8ef7)
(br 61
(k 7 12 0xb731c5c8cd78887ae4af31ca98f92b2e4f110f5ca8c78abe7aa719a444649531f558ad21443b4d7263ac429c8fa1c69b5d56053aa49164c4de2c50b13ed8ef725e9582be272b9e8bb2e42e62677113475e2a7062c4de2b799855c0c4fd6e6ba8caf1926bb4c8490934d724d52d29cd755869b5cb739aec5d8c2485093a91d42562c78f9ef4d)
(k 6 9 0x21cb71ccc709b78855d963e2568f222ab21ef19ea9c424a93263e4258eb1045ab4a110e49aa5e211ed32a46ba8d56c518ef7))))))
(br 136
(br 96
(br 78
(k 6 9 0x8fa8a3dc46aed4244d0719232ab22e7b8874f656456070f1458c832a1c8d5c85dcd51508729e96f54cb4c8a9132b897d162e1948d11a4bd069f7b91f3dc98c558efb)
(k 7 12 0x875ccacf22b4439f5570f0811e55ad30c745d2afb04f57255cae1e4ada64ad2f7d94b20cab34c97becd70109549d2b879a613e791155e91540ab556a724e8786113e4bc8bcd55b4b6982e64253499988b997a55f6f712a454455069540840ab4952f45b93e3ece645d4d47a368a07f23e2e45a1e8d5c889cd5151173ebd556bb))
(br 138
(br 125
(k 7 13 0xd728e34c10ea934e8e7f2ec21d2af71ee156195325eda41e57b55a3a76630f15e698bb34e8e6b8bb2bd6e2742869f211062555650ac58f2b11e13a3ca8caf4383ca8cbb2bd6e4c58e2a7317bc7c067958fa9d0a33cae69e4f456d5e51cd68b17)
(k 7 11 0x40c9384ecbe0621cb71172740c55abe56bf0aba3a2e7b9174e813a79a38a72a451d0e53a74c7a5cc6062e41e4fe284b15dd4c2ad62c795c3c9f86394e29d77319784bd4e63c7c51c5e962fa5318e5c99c17347a5a3c5c89963cbe56d3))
(br 61
(br 166
(k 7 11 0x146579a62ac64a767a34cab09d285a68cd1d7634c7d9a621ca764a7452e8eab628d31065d8c529d929d7bc4c62862aae061f69d14755b155e28e8312da3aad76156951f655ac50163cac8c8274f75d98ec9a58b72bc64bdc4a93ac77d83dd92fb0a3214ee63d2da71f)
(k 7 12 0x11943c9c8f54c97a44d2b255561f687a748f2644aaae7ab104eb25568785493a8731df610ab118e9d69c7c6497e0c92850e9d7d89921da647c40ce74755b147d952515a6162fb63919324d30b5aef095150efb4ebdc31d4e4f42ae7a951a6f55d8852548718e997b8bb156a90d35c90f3ecd33dd8e853d5620a7a59ef1928e7bc3cfb18e6992f43dee8314e63aed3a44cf72fc81aac8189d89b4d8b31))
(br 54
(k 7 10 0x43c69956556567d90f3ee7ab121e11f4b698c711e0caad51a1df71f09d64842c4da628c2e50a9915a90a3e2765e872f5f6f7192699f63244e95251becd3438d33ed7a47d2723e93d4c34d1e35d474755b144b52a7a93a2ac69a15620b75dbec55c3c7ab4e7a09d63976fb0e6d38f8d3058b1c9d4abedee146ab0a184b4d8b31)
(k 6 9 0x43cd34f98e9d21e559463ed1f639a6b109927a83162d342840b1d3abb11f0994ecbdf6152428833ed2ac71473393e265769d89bdc5f9562ae062c4ab1a5a6c5)))))
(br 139
(br 96
(br 154
(k 6 9 0x1964088d284cb4e88d5cc3c276962e49d95881274b95db4c34e3e8a94b8082ec4ca35daac5259a1d45259abb0bd16eb25ca76668a8acbd48d2b24caf602f1)
(k 7 12 0x8f9d4951277d9e3153d43d455545999ea7511e559eb3d5d9ee3d62b4112b8ca5a2327524e1374999c568246433693150d33ee2b414081e23a8bb3c4734ecceaa0335768f3a8bb106734ecce8b1904a899aaccd1f4ecb48f8f747d3a80c96b2bd))
(br 131
(k 7 10 0x8d4eb2c2c458de239afe56064a757f336591531556af09ab3513789132751913ac924216626f1418abd1c359632b55aec284c59c8831dc538789d4cd1e2a13bccd7655c3c5092e843b3673332931517e66c0656d3)
(br 105
(k 6 10 0x5ecac2f50aa9a824e8bd5c9e32f05ece54940899788bd5c99c5251f0814d8d6bda585c903390b9a7cd5f6a3)
(k 7 13 0x5d8f54d99733a09338e8508cd3ccae6b0f013ea332e92bd2c4f22c552524ab4c8b1146bd5cafc7aa3a26d465d94d4d49ad253a26a5daf52f0af4cafe56f10f1938bb2bcf749e9a16f214e493d056229220493a0c9d7a2bcb0a9223ca12bd022c43c4a14e8f36149c9c47d7657ce63a0cb4ebdcb1abc276961327fb19457ba8e6afb))))
(br 138
(br 120
(k 6 9 0x12b0a124e4e7dc847acbc579267ac4c4eae424efb17b2b5f863cad279085398f2b978a716e9b31e2699)
(br 125
(k 6 10 0x43c4eaec3d91ed304ec3d7e43d9a8999c2a606518675d92b57adc43d3a2e5a6d70ad2c4a1698988659cc0c23e72a14e84aaa447e729957b1c2653590899a09415268f27)
(k 7 11 0x99638af40d524fd4713093a74ab5492b2ad322f57220693aae82bf063c4ef27a95231c63a8c6391355aa4819965eae6621724ea6b13a4857ccc5bd5622c45aaeab0ca3c88b1eca350a76d61429b2ac27542bba9c4e730f15a4ad3a147134092b5e881c852f13a63957139c8a327283d4c95a26a9946c74c87922739126b12aa9921e8383ca549d6baf572d3)))
(br 131
(k 7 10 0x55a8c5f956af11665c3c8ca1e28caf55c0c2be7266a561d49581b4c23313418579429d11f0387843d3a57c4cb096303558f5284af119325564c5727719a8f69aec6497e22e1e2ec4ec4c84cada615f1315f2b21e96a424b67303558c92fc3255eab2129cb4eb6c50ab4be0618abf15e2649d6392f2c576c9192243478197666b4e5701)
(br 152
(br 98
(k 4 5 0x1132fc4b606ab1622acf24cb4d0f)
(br 143
(k 6 9 0x18e7918e255772d2d6998ab31e270f12d81a1e28cbb5b98efb1562ed0331e3251c6bccc51d5f518d73dc4e1e7da744c8f5254c228d2f0a72e93f134e84ace562d3)
(k 7 11 0x1568790f9687b69a5431e1ef511675256878753d43d91e958193989a7489a1e21f395e9963ed0f0f6d38190f7aac44d8f12a4cd3d9191eaf143c5cb4d76464f143cd3196bf11378a1e40c7a97a1d597475f99c8790f3da9caf91e4c89951b5d3a27443d3a751a6953d56333)))
(br 159
(k 6 9 0x2829cc4d2b212485094e94158ccc34caba4a731f2828c850aae7246656466062e4f1172b1119878ce464f153a76663251943c40d3a4e51958aacd38f93915ec92fcd31398993981aad8a7b)
(k 7 9 0x12d206315a7471a67d85bbee072f0b1242589bd760f1abc058e464f13ec558cd2dc4ab1df70181cac4b57625afb639195152f1f7391ae5b89563cb60644c63cbc89ce5a71f2aa2c5ea628b93c4ee34c4ebc68e2fcf1538bf3c56f33)))))))))))
(br 100
(br 93
(br 124
(br 137
(k 7 13 0x4da144daf49aa4aaf0b7999330b72ad6b110f6af09d99af48b96e85bc9ac5393a46d3e559171269d13e49ad43d926855cd0c1d4ab27522274ce122bd5b9095145ba6c7fa450aa1112157254889b245354689324a7b4e8a726c9f24c2253648add6a1366915f091fe8da443d926b942c7c224854f85b8f6a11e2890a73da745b8f617d3e49a155ec5)
(br 127
(k 6 8 0xd30853162f3311f2f484a0e661443a97a6769cbc9e85cd7c5c95f559985792550ccd3b27b1769ac41968d9588da258abf)
(br 92
(k 6 8 0x4f98c2c53da2c5c9986b3d91e23c4cd2f359ee6a9d266699262044788f19e3e898289f11e937bad423ef7143938a3c247bcee3f054989b1624ad437ba5c34d2e6f0af8295558a4e2e85)
(br 87
(k 6 9 0x3dc2668f82a2427b4582824ea72b28b1b7b93b12647a370921e8ba3647d1562850d38b91b34c87ccd625f91707b24e8b1b7ba74113053dcbf95a3641666c5)
(k 7 11 0x2763f1713ebd2fc47869a3d6b0509f2e97f27069a37258b848913055e88d2c424d1e895a93a9b10a4688518abf14595bdd4222ef72fd3a12f2dc8b9268fa3cac4293b3d1261268f46c9d99c7d3610a3a97b2b0ea9ec5c23d423dd6f530f73da74ab46d2309)))))
(br 131
(br 127
(k 6 8 0x141256284418f69d2aeaf899a7470bf84885a492f2c6720fb55127aaabcaaa0aa1908508fa7aa368333)
(k 7 10 0x932dc5fa26ab16e46e7697c042069db091309d899dd5621e9d3d455ad5734724a8ca4e50d3b8e94731c96bc62627c4ed26855cc145062650d6334c52d3e15e6b13a7755857d5d2713a389dc6c506569dd8c5ca124d5ea9dd0c2e69695b4e020499f5e3130974f9624ed1b090234e6bf8d9e2f512d09d4fcd4b22d5053e90547ae66717))
(br 75
(br 173
(br 127
(k 6 10 0x3d96e18b212fd0531ccc444852bcf53e942525214e63e27aa2c44475134923b2115657d058b13111485124852f10a7ac4e72d3)
(k 7 11 0x1132e48d84296b2f5ca4c7a8f51f626b713b49e42588b789aac2d56213a992f4b53165e2c4ab8b7a36ab9f58b13558909633317a7a96a46d8b135bc744ce3a84887cb50934cf79d8ab4be4e2ac78adc3392d5bad62705057bde361123d5ee63a18af0855c93a1625b8858da6d6a6399832e127d20a5fa44938cb9dae42fd12af498b517285156578ab4e8b97b94c788855c9266702bcd6895588978ade2717))
(br 180
(k 7 13 0x127172559e3132369d865a76b90852d48d84bd44e88d98c8da4d0aafa1842ae442c24429053eceda64ecb789c5c46da63d4c589bfc9da4e9793b54c5c95e7a8af58d0c42a42d38bc041f4c53d6361f44f8f69d898af2e60a2744ec4c5153aaf0cb46a0a24ccb5aae4a191e2868d5cbd62ef7)
(br 127
(k 6 9 0x11b11b7a91b3d4af62c4c429ead312181921415a64853989c7c554852d642212853d57e82835a7c3495e3eadc789ee260f7212bd8b33)
(br 139
(k 7 9 0x57cac9ec6c93a36236f528aaf29682ae5ef4313647d3d5784bcd658a1572d316a3c5ea0c73b5c885212b74d8c517e58a144fa755f3318a2e50a0f146bd4c507d4e97285299670509f53f531e25c92c5ca4cce3dcab3c56f13)
(k 6 9 0xf744d092e48fa4e23f5f89aac8d91b0faf72971f89adc47cf723eb15b8b1172f74fcec448b7468fa2ab2f2dd1f5a85fa267d62c7457913424b94285bc4c639e29b1264093344cfa42ae56b05)))))
(br 68
(br 173
(br 127
(k 5 7 0xb1cac16ec59ec6c8b9052fd4e5bccc7a9424e8b731ca78d8539ed5f1309b1ee5e31642d3)
(k 7 10 0x2e42e4ee9323e89a4e53aac46dea89adc8998a19c5fb1d2646c5398f1355824d6ab12764c91b5e8af4b51b55c4d6f1d091484f18e8b55c8a724cab15678ade270517e8d855cd5f63dc4d957050ee46cfe4d98ea618c474b18daae860f5538bf4d98e663ed0515eb117257afd262e49b136578af78adc3386757a4c298af5baae2717))
(br 127
(k 6 8 0xd30c590c0d2b24295a5f130b71ee26828672843e95ec590ccc898d39091115e69c860b1f10a8288f16e559f45594e695a85b9adea13e578d31719c7a8d257add8b3d)
(k 7 12 0x2ae4ea2abc6387d55c4c7b8ab5aae48d863cad1b588ab89869c7d1b7bbd44843dd6b1f5c8b9938ab2e4f189c148298a05ac14b1a399c2c5ea5ab1d2618a8298462a753e105486562be274722682c7d5611f89bd4c50fb1f6694dad56f1d13a4995613b134d823cd2c513e9d08f3487b96339a2a155e09f4ecd50525e58a1411334e3e6f4d88f5392655ad572236b10af55c4c478e64b572f73c5eb17)))
(k 7 11 0xf7514b94242dcfa1f53a559731316e5798e16f3d3de3644cf78fbd42e51a4bd134e82acfb132c5ea184578ab3e8baa915e9d62c74849724ec78c4d8b0509989a7a1d48997ef5468a11093d5425d1326b2fc5493e5bcf50a4cd1327a978839999c578eaa731d3a4748fa571104c99cb73ec858aff)))))
(br 105
(br 98
(br 85
(k 7 13 0x1231324590e7c8994488bcec4451dafa2f2b2b69dc8c4e676536af1f4b94c8b94e6b88ea7ab11aead0f5a5a3e994bc6c438974b5ea3e6127f8932649fa829ca5e3b070adc8676838ff4760641c9727ad78d82bdaf3d23b47898770f24eb5c578fa978f84eabc871fe579ea97919ec7f891abcd72363ebfe7a14b95c443cc8d0e35c91bfd090c24bc760a8f)
(br 87
(k 7 11 0x58a148da5c27a8523e5614c8f9d9f68711120f0520af9959073ec215629ec6e2e46c82a3e76930a648c973e656215f613d8b8854bac6369f09731821d1b9e9cc8fa7af12d95b12f330978dcf4d6ff20aa38b144489be44b91f78c14879d92544d0523e998f125eb72108723e979da373d7f8a394c35c6ca38ee1eb398390e14c6b4bd6e467b)
(k 7 11 0x2366723c2268db5e5e7b2120e67b7f87b9272f11f3dbfdaead1feb120a3de461fe7a974873dc21d1e3fc92c250af95a8854bd051ea3e5aef708f4acb67d92313b133da1d7a214870852d8853dbfd629f25e49a4621c8ea4e0e13b489ae934b88735df2a7)))
(br 123
(k 7 10 0x25ca703ea153e4ba7443b1c58a0e11739ab447af52e28aa12c447ad5f3090f94f95a5ab5c48cf648d3e13f235abd41ac65a5e2e2223e50a65a746b91ea708b1acd742a5d0e25d072771112f172328bbe526b9)
(br 128
(k 7 10 0x40d3b0caab2d455a764bac47a8b9236f535e7a1eb2b4391b47d1d10e4bced63111726b8672aa1d48535c6c2755e515355cb2d2e474197354bc260f1707d23d0e2156221cb129c5792e32d0e7d10e3d9ac3b92e5387b23d0e215633b5c86b24a4bac63a1e2af2ac1ad5e4f94b559e45a897558b52aca73ca1deb23)
(br 143
(br 145
(k 7 10 0xaf2ac4b93e1e5135584f8f71357ce40f24baadea25d724f54528a1ee273957c44579fe514ff0f67fd2d593c89727c2f4f69b9787727c974bc3b92e7b89a744f85ca3d56a714b536268e8af2744fa14558f697a289b25c57a163227c4e96a9b0ce27d96172853dabc5787b5ca5e72b1)
(br 75
(k 6 11 0x3d4ad2f49d09a9ed3b13156b11262f4b14f889d15534ec9dabe753d55711093978cb4ed564fc142e50a13aaf2e597170559f6b64f89b0f5415724e57a6b2ad124e562ff)
(k 7 11 0xd73d51d41447aac8289d5584690ab920aaf1563fd5e5ca743a90ab1a69ec2c49f9d8932ac53ced7227cafaae2610a9f2adae24c89a7cadaadea156af15e4f99ca71e255b5e0a2ac42abc5a956d714e26cce65ae62e0f5215725aa6c9f0854f8853dabc908f59caac2ac9babe8a2d64226c3dabcab9cd6dfe89)))
(br 88
(br 158
(k 6 12 0x1114dbfcaf20ab921226dfe12e9d212855789d052d1b88aaf174b91749a15726b2461f2ff2ac9f8892610591bfd9616b395785124c15e367fa7d0a7d13e8493b45d5efb)
(br 153
(k 6 10 0x2469da2e4ba6c45d0aaf0b54f93609784a150e11750a155e8110e10e7b142974d90745c9722e1ac7d7ca155e9d09321d179a897828972328ba4d0ab92762155e07b4b9d49cc9445e7292a1542ff)
(k 7 11 0x1264f9f4b916a9b0fe338d6af1093fd4209d3da6cff8885394c4e90e639ee762755e4f18e898c74250e1114753a7b3e5363e47b0fb3b32c4e64aa17f972610a1919233fcea474ff32d6a4652182c0c5c9fe425261f5093fd3e27c93246509ec50b2c7f93a499ad5e85)))
(k 7 10 0x21c89a6c7cb5c25d234d9aead09b7f9aeb507b08bbe50a874d8f94988ea4632e2f352267f919918571ae2e854bae43d9238e9f248c87a2ef906b1edf3134288bcf43e62e7fc4c3ac852eaf17225d5e6b93e1eb233e45c9e317439211172b4b55ccbc23d6b054987cabc45d2e919f2b91174b88dabcf5919f26b08724d7248d5e7aa3c445174492e7cb5e7aa7))))))
(br 101
(br 123
(k 7 9 0x9d172970b94ba4c47e768dadc4b825ea6935c839a5cb757c144b8935c85150599a36b757be42e53a21d5e0b55c8a97aa342d55e7ad044144ed155e2f49d2d6121269d414b55cd4d2e073a989ec254599abdf317)
(br 128
(k 7 12 0x2764d5569d12e83ad42bd568190754ac42ad3abf12708739a06af449534ed2f111273388739a0e548851cd075785ad4c5594b4385a9567a9734b35d0c8da4c7a97227d5e2bcf25f8af2e49d43ccd2f170b721d3609b23cce1ed16f554821d6ab94e810e9d9a8875aae42e4f146cd6f54b88f21cbf16a8910a5a9ac49d3e2fe3a9d2365a90a4eca940d274eac55f23)
(br 88
(k 7 11 0x2368f93622deb231333ec1c08d9f526f9848932adea4cd1b40c46d6e46deb232668dbe53640dfeb50ab91a12157238892326648e7248e069b5a88f3fc5153b7c945918834ce2e40c837fa8410e463e5238d82ba3f237fa7d0a20699c1c54945428ff9396328b03a3821e736340e3e4650327c7b99c8d3aaf)
(k 7 10 0xad95b4b90983c5c4855e2e44ee42af4f845a06b9103908ac96632af43c8c91a0a5596e40c8da069b23a975a9234850506b5b835c0d5614d0343ad55e2128da5d262bc8711d3fcfe8189f2ac7b1ff0357d3449d268e9338ba5c4b9031251d68b3d57c8d3b1f))))
(br 85
(br 98
(k 7 10 0x11b3da0e22e46a91ea40c8b1121eb2340c49c4cfa975aadc5496a474f9458ff17a4985b46e3f134bb5c2b2a2a3a89498f646c24c972367b8fc4dae24c970811e6464982f91e814bad491a0627b1b20b03b095b40c863c5030be978fa2423b2340e4289a856eaf)
(br 128
(k 6 9 0x49cc70935a9625fc6c50d475a9625fc0c878d79f88ead431d124bbd6361d4b581c441cd5e2d417e7344abc978dc5c242b58e9720bf8e8f69d11d5bad55e2d44397e58abdeb23)
(k 7 11 0x246f52bc3d87b91b1c9195a35c972c56a4ecf45496a414b546c476068d896a36b544add2e2371307d4b9f23c444e369720b0344add5e475050a1a067b4e88eadc8d91b5ba5d6b4d11d89cfc58852d3aad2de26f91121ed6221c8e9fe7b4ec8d8f1f)))
(br 125
(k 7 12 0x24c3153b11b42a06b70b116e792758b1d18a7bc155e3dcb7639ec5f96e414629114284797311475273b12646e26818b508da4eb6c58e890ccd0382adc3dd0640434a8af70858098a2c64f5b49c5d5e1728eadd8e892364e87b9ed5e26d1b2068b3dc2160240cf1629457b8f140c47ac442c0536163333dd06af5b893a728b47c20c7b5791d4dc04414f62249da297216e2dd0a8b89bdd8f23)
(br 129
(k 7 11 0xc589a2282a4c47d36ff2462748b48dfe48e02bf0f61ec4bbfc82a4c4e65e1e489274f7238f8535372f48e02c70c5908c58984bcec62abd625f863cac579af01888a68b99fcac6b91f579ee0a16a6b9633323a2bcb93d64648d1d2c4fa6bc04163114155ec54582c647330ff15f054491d414b14b8b191c7c6b8972d63a1ea7d12d979631f91c0536b7)
(k 6 9 0x3c49d08bccd3aa123647de216a42bc4b14b8428f946d2e56cb578a244bac55eb7078a5eb52dd123e52653857a3689275fec7)))))))
(br 124
(br 85
(br 143
(br 137
(k 7 10 0x2bc21e1e10ead48cff29b1c5b887272ff2dd8f4b21f1b08710ec58790f09d91ab58e02f2dd2a89274275e2c56ba8c5b82de9709276af8284ea453b13b312973d12222f5757ce5e204ed7e629ca044f6a61ec539dd64af87b246a73527a9cade1ebb)
(k 7 13 0x4b48d0d724de2968ff2de969515eb103db5d17a989da4eb910309091224ded7a195355c57c5c29b5cb749c146298e0ff4b96e24e912e49aabcb7acaed2a2bcad2ed6249cc72dd471b0955798e2369708e9cd2aaf31ea623a84a5cc7a19264748dc248731d46cb0cb4b85bc754643c9cac44fe3a62add5e4c4ff065abd6251c758f23))
(br 138
(br 137
(k 6 10 0x49cc72dc9398e5b9f463b149a96ed70c749d325685da9c5db5cf621cd7518af28cbb5ba8434dae7f8579772b15f395b8a334e46bd06bb1cbba18c735c8b15e6baeeae5b93f5185bad63693)
(k 7 11 0x3fcd317a2dc2dc9382c5d5e55c1ed7e82aec82b4e3a1234323e4e2550534daf2b046576b917e91938b12be9bafe3a0935f849d063327091a0c9447493a457f437fc6c6597a08f4a8fab11469d26e95a7ac5578af9385fa7aaf163a2aaa34e72bd1a663b2dfe0c52754631d62828c75f8bf2bcdc63d0e3b23))
(br 158
(k 7 10 0x12357b2c65b4c5b9ae9189da468f69a9c0b7adc3d5e28c54e0a58abe2622249c24ff10f91a56af22e2228f95b5da6c50a735e1e4ee2e1ff2716f0f1094b4d22dd5e23cc535d27170b70e71784884a55ae7fc46564ad271274311124d2a4ecc457b144e94b0be49a575749d1224a8d9cb5e26bb)
(k 7 11 0x7d2465babc21e2657851932c725624ca39ba46af8e92c57857c8c9cc4d8e2732311184cac1f4c29c8e71d699d48989cc4c89c758ead256938bf263137f9274ad1357aec4ada649c8e8a398a243d9465bce626d7))))
(br 105
(br 88
(br 127
(br 93
(k 5 8 0x4cc3d94313113476664cd13a399c98aaa4667a8aa5c99c1caa8a145672998889266732e7b17)
(br 79
(k 6 9 0x1973752ca59963342db16773d16b9b91545e960ee9921d3b236bd1362dc5eab330612994b3385319d16264874ecf62228cced9747)
(k 7 10 0x21cd69724c918f6af32c28e99c5d6a48d335ea6c21cd62bcf64586714265985361ac3395e9b1f45792e455174dd5419c7b2aa574da86727527665843c65170cb8b8cd8ccec2bcf713a387b32c3dc4e2a44c3ec544dc5e66830995792e14299459172640cf33aaaf5366589b32cde2842755e25d427522257a64f617a4cc6d271d)))
(br 92
(k 6 13 0x4449315e7d01e8ba46c5c46d1d262bcfb551114392731049a347d9a89382a2a5911a3e92a8ac746589b8b90522a5910b313d8bd10b114ed0f0f09e9ac4a92f551be2e23282cc526bb)
(br 99
(k 4 4 0x9313a49abc8492f4ee2687)
(br 78
(k 5 6 0x3d9468712621d464750f3da6c4292e0f72345e2a0d71928576af)
(k 7 14 0x93091a5cf64c466d553e19b55498b510aaf26226c9727c358e293aab344994519b554f9f4af33022337aac753645d5e2f4cb07daaa4d9b150b54f8cb4d882a4c91a0a46e769f28a5d9139c91d25624e0e6594739466664e433947458a8c59ec5d5e48c62976519371718a3e9174563632d3b1469d997179ba7c8d8314cf2b828c58ba4d9a2bc62c4497cec4e55e45e1228b1766b2d0e81)))))
(br 94
(br 98
(k 7 10 0x14795a369f13e518a37892b1cc8f84a1c4f93144c4fcbd76ff0f67f824e5eff5d845d2f378f649aed3a2274b1174291d4ecec47cad3ed7079416120f29321c789557f90c24cf3094a9455a48e9e4f14e92545d231e27fc4d0aaf)
(br 123
(k 6 8 0xa32469b0cd26e6e9f0872453a4644d9272b5c9ac3d832e567384a8491a76465156693b25f1109b9d6772584a3c26e5e22b2b4989d2228acdd3ed7)
(br 138
(k 7 11 0x919ac8f12f23d5549a1eb91234b897a4e6e2aa6f09baaa4e2f1d05da66aa12695c5d233594748c9347b3448d2e43c4c495394d97624eaa24633a36af3588710e9b46ccb10e2c8a6a7224c87aacbd3621e9667508bb28e9b99c9ba4d1eff11d4e895a5e935c850aeca5a6dfed7)
(k 7 9 0x174ff0594f9e2910b2b90594b91342abc91887d6523438877f9269b05b4f89b7f926d711722e5d4f92f1af174988ecbccd13f137f850c5c49cac335268f2262548f6691357bc4668899789f89bfc4d9ae1bc9f1ee2622e899dcd74aa768ebb))))
(br 98
(k 7 12 0x15f130f189a468b0671ee8e3365e1feaf1fe8bb3666bb07fa857e5a8cd22a88a2eff5dd2c9e845d9a8116a9d3c4445175dbfca63fd13246af3d91d1ef1143d1f3b0b59b93d455e210a57d144295ef129857c5c5fcdc57bc4ce0e643c24d7126cd47cac898a357842a9c77668cd26e8babe2b1b)
(k 7 12 0x1f49566c547b93a212a12749db354ec11e22862a4dc9d7bafc11ecd8d93a14d26f555263647c7489a224da3644696ff25649b362a21e8ca2acd274184754d8cd9da3deeb516a2bd3a4d5194f44ce2e45e568dd559a226f146c5f93b32d2aff276623c4ff0852d515a6c4cbf1fe3c433bfe8e3fe2a953dd424748dc244a9097bcec4abfc9994795a369db351ebb))))
(br 101
(br 88
(br 102
(k 7 11 0x9328c28d1f33aa9233fc3a90a8f41c6416e28a7957c8d3616d3720d3e45d470f28a27c93246a3988bb43cf72357208b4fccc930937ba3428e1e7b9bc879ee8347851c8d8f050af91917266b78d8872731751847ced1b232830f741cdd26b5)
(k 7 11 0x7ba66b724c8703fa4e66456369b3fc45e3a10f17848855ca8c2d51e2dd178d9fe09382a341268bd0d2abf5caec2fc8d5c8937fb1c99847ce6465f887a3d0643c7f91e8323228c839b85ba2f45878ff13721e2a82d1646a142939276871339cadc41bfd6aaf))
(br 91
(k 7 12 0x10f10f39ad484a3a476a691a5cc70b543d059989cb3646af11b3fd6a63891c155e26f1b20a58e1f332668d90eb1c8d9b1504259a979984b91d5fc5636931172be8a5c8cd2bea60c75312b4659a938d90f17305212b521e4f4618c856ae60acd99bdc2f48ba542f439a353657c148bb368a2bc57bdccda985ad2dfe2842d531668c75324e360f14d95e950813c5362555f0511a8784bc6d6a8291b78b3666bb)
(br 94
(k 7 9 0x11b4dad44393e91a5c8d99a10f37518b93351b4ba4c46d6a51846d26a35c8a3a7c45e36932364bc8d9a7fc544f91b5188dc5d3620b178488da4c8d8b1d1de29f6694b335febb2221367328c2e546878b9054dcb91375ab3526f7)
(k 7 10 0x4bb341fc91926976684ba5546b930491946af02476351a55724cd1b3fc47d2b23578c12bc49a367fab48ba465f92eb966c543fc5f89d9273382ae51a45c9b2bc4697e9d830d362eb93fd2a2369322a8fa1e8d91b8bd0c82a1e4b83bd7d0f25c5b78ccd9abb))))
(br 93
(br 91
(br 137
(k 7 10 0x8d11a993fc4cb1c4e4829e33d8f86f15e83628ff272f16b89916aff31c4c8996b92257bc6f2451ee8d8c70954297acd0ff989a69622cc12bd4b3dc988a18ac6e32284cd2bcc78294b22cc118b1b2bde34d)
(br 153
(k 7 12 0x579af1910928a2e4cc3c8c90f6ba6225b538e83592b2d13d5262e5ec3d0584a3c1ce2e45c66af63226caf13657a3c8babe738289b212669cc23d0650abe1f4516a2bc5aa6d2e28cb114522b361f1b0bd4151d4d850b1452d0f16e3e956b88b3045ec6c8d9831f66bc44269623f2f4f48fb35e2ff)
(k 7 12 0x13d5790545ce61177bc645791e39c1527450f74989b334af0b5b192da698c4d9ae8495e668af7ba4d0210f84bdc5ab34e753117a5bfc4492a23e892156a2bc9b508852242bdef4d4b8a991a98b34e63352623ecd1ee54c26e3226d6b4d8fcc5471b)))
(br 79
(br 137
(k 7 11 0x2841c6770f0afa6c148aa324648c9c6771b17e2fc5514d409960a29b1923f050eebf4a9190c119e3e49c151a1154092b4d5aae48da961434b5f94b4f455e5f158cbfc2bcd60eab52f66226caf508cd2bd8a52c18b3d47eaeaf12a1edfe40b04b612a5e9ac5652b1f15ec538bc4234488775c8bf3b878498bd48cc63212b1f24c8f97a49a4447eae4babde29d)
(br 153
(k 7 11 0x8bb34b92bc668775c93a28b171e25cc145c93b194689b10539c24ff5090933433bfcb95ad2c0815aae4f19794b3c5fe2bcff8b96c8b8e22d4b10ee8ba4ea34ec3c7889528e362755e46c25582f16692d47d170d65553129cec6696a2360a935c85327a14d2a66bc5fe97)
(k 7 10 0x41c43d052fd221024ee1e5fd159a2770f08d0e69588afc4a91a348b70511a4091eb55cd0c8b88f7b9053dcde254b1334a3a0f052322e60af7b981957262b34f74b85cd0cc51ed7e932324b62e50c49ad50f9d8a6a96ff23243def3b8f88e97252dfe24d9ab5146f11421d51749afe2b1b)))
(br 94
(k 7 12 0x8abc49d1e2cd13ad707ba449b35ea619b158d8f189c5c15e84c14cd28a25b09a9bdc8b8cd2bd07334792f212f72267b95e6b8a348c653a4544899af70b52259a978d91326c89abc8da3ecd78a4c4cd394c4ce4c4de52c398cd25d271b0de49c4e3220c9311b2666731926951268d8a799b343f906378af49c4de2ff)
(k 7 11 0x42c14bf20acd22211f4ba059a25cbf5c8834cd1b578cd23e2269dc151942ae4df17047b3447e9ab90b92be5689d1c4d95e47d73171064b96b3b8c89b2bc424f76695e8f31c4686f42ae60a930935f8989424f55f1322e1bc979da4e32ff))))
(br 81
(k 7 10 0xf73d927153147ba7c1834b78b5c31505143154390549b1c454f7a690e2c487c54f7a98b127f1f1ee49a5cbf5c842bdc20cfa50c5441516c563899a971f15e53927151124ce9a43b15e2b710f3149187b9bc9348c557a44cb91263157b154f8bd14f1f172f71ee25b0f8fa246690a2bd6ab122644d22143378ec546695eb190919a39cc61e4dc3cd6d338eb156f1b)
(k 6 10 0x7bcc446c9d8a9eea131c2233145866abd6212eaf24c579267d126a18a92312e63d2c4c53dbc90e4556253c3e3e2845fa325151ab929b1b21e91b1deeb7))))))
(br 127
(br 85
(br 138
(br 145
(k 6 8 0x63a6456c144895a6906b18ea74cd0465a7c638b1abcd34f850632c75685798ecb9cac434cc79c85fd052193858ce5731d)
(br 129
(k 6 10 0x1a498af44c68e51cf7051373dc4416e5da667a1f51b0b5419773188d0432e322be872bc7d9c90631d5a5dac427f050b74198a731d)
(k 7 11 0x21c8ea0a589fc93a3a4752727c939d60a58abca0a3a58b1c15a6bcd458a227d9b8c735e3e41ccb8bb4c27d7a889311a7499a911a0827cd778cd51116e6ba862ed2669d067a5049f143988993c54193c757e01f6e7415da4c4c696d358c6c2e6720d73d932d39a8d32e57a34d350f64fcc60a1733513e2e577314648c8a147da7395888b2ed4b0fad3176569af1b0d769a373da08d3131788d769ae63b13)))
(br 143
(br 145
(k 6 8 0x4153528b1d14552e064758e27da73106392ed358c644749d57889c758e27c65a75a62bc52cf629b1c65b4d6339)
(br 96
(k 6 8 0x23298af51109f88a060bb4ccd45d93f1169c841dc9727da678c4c65a86262bb8982a4bba6cc60631c9714d5151265c5da705)
(k 7 12 0xc729682aed1b15e8dc4c9c89ccd58e26a7b6bb4c8d9054d53989844cd4899633969a5c40c975b8975a87b20689c755e6393e46dae20719213055d815e894f9dc8ea72c72968d836aec3cb149d3db5c2249da97395d91b6b8c54fa5da74d0c72ed1b899051965dd345b88cd5d3b1d8195752c254895d8994fa5cc713a62a362249d132c53db5da731)))
(br 98
(k 7 12 0x89a37314850915f111055058e0734cc85a6ad18e506364851b69b5c105a4cae22909111a66223652e5711a0aec82890d06362369fd062631caf9193f4dd2369c74090a634b60aee260f658c443dc851d818d727c448898888958888976819f44f9cd332120a89c9489c75a7470d3a0869c2434ad45d8b58d8996991b54d062240ca925c1a612bb22691a12af246d382825d3e56b4d633d)
(br 158
(k 7 12 0x976bad448d5e40c2726b91abd961327d27cad69ac41a713222a0c6dae2dc829ea5b9f48f163958731a5418db5c2a56e44cd36b9ee9a01ad5e499ea898db4c8da4f0307ad2cfa1ed1b6bc4d2e16b1b13a2d49d2fc44235ae7ab4c1ea89a085ad04bf0311b5ba4e62bb)
(k 6 9 0x50e62c72bc18444a634b63c4c13ac798c0c485254667e9886107756d2e0ed306bceda624f05484c10698287b90cc6061ae531a64ecc4c10609fcaf3584fb04bf071ea5794e6b9ee26bb)))))
(br 88
(br 105
(br 93
(k 7 11 0x898b999c54899354e63e232a11271f23247e72710d23e8932d2996695541573218a8992070504cc7d332d90590d5e62672d2445720cf4b9cc5c2bd19aa9215084ca766227c90a2424eb7398fa5c264fe4e52e132a12bcf611a5cccd2707)
(br 79
(k 7 11 0x3142f4ce116671ecc24dc7d21d0a4bcc457857659214c5399987b26c52e329cb2e3f23266445160989fd7a5721c17b399999d36098af4ce9b2e6266228f9ee9614d178d9174dd3111f91ce49bc659715)
(br 86
(k 5 8 0x1431524c11790ae45ea2f398a9233ba6c4983d93715509214258a276b90bd9ca6e3e97)
(br 65
(k 6 11 0xc54fd3111231cf622c7b07b89a7681a6c46676cb9894b32e0f47105476621ec3dd2e0f332663d89cabc63a2c889315ea6ed62649722c4c57a9b09750a229c9ee9610e49cdd9715)
(br 58
(k 6 9 0x9722e90a228909b1ed2e1962649d3dabc2e2678aa6e8f1920e4cd2f0906b20e21e2a44b2c4c9427b5783b9ec47d9a6b4b85791f33c8c2aa7f2b8b52f4ce32d0f1525d3739)
(k 7 10 0xa12646692a509963dabc931161ac8b4692a296875e8a10bd8a9ad1f66a5c23eb94a9175a91f4c4972962650e44c5437c8d7a9b0bf4583d9dc8a96a574d832cee63cc5071731549905116990a1669ecc54b8819424ca2c45636ad9969323ea3a6e918b98aa6c8f97a6692a26f0962a5ccf1d))))))
(br 93
(br 130
(k 6 7 0x24c98c0c54973332061733390a2c4993d4ce2a4ce0f6312199a0e11341465214babc9892e4c66709)
(k 7 11 0x1394c50727284ccc8a90998a0c2990646d269da2e2275b19a3ec55079c88f4c48ba767d54d0444e224cc88c4e6224d1b17298a1333aa8639ec931271710745cfa98aa43d666142579ee261b4854991581a6682bf276ad89da3693282a98979da3ea3c0c5ac4e6215f1383849942578af13aa1b29315ec4c46e82a3c0e2b19))
(br 101
(k 7 11 0x3351a50883912675a97e0ceb52fe3645443a771925705256bf63a4ca38bf4650563a0e4148b92782da457ce62a830878a84762a9f8d88ca728b47d8e27c35a0ca0a329cc549cc7d5f2316a82a3e2d4c7a384195a871d50528a98a731f91941247394644668e870875aaf44195a8ec162b03)
(k 6 10 0x8b23e971524c4a14592ebf22a2dd2eaf20a6695e5a862a0d2e23a2be72b54d93f16b3148c91a633307d4196b1545851e628ac6498a2b056385acc5234cc26cb98ac757f03))))
(br 94
(br 93
(br 130
(k 7 10 0x2328a913450d344a2a45667491091a52a27c7320d3244d334682674595c2497a5619ad3426674918269cc5137926242444a13319984ccc51915399d262a5b21219cb7a4899c244793f1960949839195262b63)
(br 105
(k 7 12 0x9f4ccc4a5ce4a5c2419c97a9c6422460a2a44d1c4c4ba6933a0e4e50913f191ad2e1314651e4b9444192e455366724daf2f0fe4b897378974fc4c10960a0e4e62a7f1268f1128a9ea975096908f4bd4d5e2128cb04a4ad28912a4796944c553ecd)
(k 7 9 0x4cd134ece4a6a0e98c2420c609034bc7ca9a5f154a824d2e7525f156689d3044b93149841adc98a5ea71589c648aa7252e322331511549a44455822dc978d8ce699791f46d1d4e43ac659a263194e626f1)))
(br 101
(k 6 9 0x11b4b4e9cc9346c9c8874ec0c4989541452512cd4fb4c499054f89f3344fafe362723fad44397e9d8182b93943a6c8f24c4e62e0ce334ff4b9ba7da715)
(br 105
(k 7 12 0x11b49444d3e8ecc48ea961ac9b89ce41ae9d12e4e512af3590522612f39464ea489ae9d20aa586744c33cbe722634b415ae894dc7c35c4e51d4ba849ca3aaf35850a5cad22e9f1494fb5e3622627e973909f8884fa1ea699272b92329c9062aa5723e3a6ba74a492f4c6d22969f05733cbe722634b4bd056ba2435e0a21cd797a4d37150734b95e498bf4f8af24698a2a9f2d88ea5c99abcd6c5)
(k 5 9 0x25645636b7236bf23e5f91f5786092f1f182232751a56b151395aa3282b5c8aafe069b))))
(br 93
(br 130
(k 6 10 0x8d24c83b1cac27a22caf3069a97ab83dcc460c7e971325e4f62a11ab19825b2beaba5e3f03262a08974c460a353250460cc55212f3d12e549128da4844d345355546b061333)
(k 7 10 0x254338be34c4c8a907455521a44aa27110ce8d44d0446a626089340d2e0eab52221ee9a8d206262b50d295888854ca5e7a12641c4c81a274d8ac643d59a4544192f3d13189a362273199a36822722662b13041a244ca3e9746cce3af1))
(k 7 12 0x8b12f1f15ea6a0a16b413c5052663b1523a4ca0a35c2d4bfa0c75054d857c163e1a48916ac122252d3f8291d4166613fb58d7a5c162a8b5398a4753f27f3d2221ee0ac529a82c7c2d536476371549c0c0b566c75054490348c20c935ac4481c162acb)))))
(br 130
(br 85
(br 138
(br 145
(k 6 9 0xbd22258d0f2d254d1c4fa56a3c6562af147314b113e6b57c9c1ad5e5ea3e8cc4c173474fc57d0e431d)
(br 139
(k 6 7 0x2e54930488963a4abc23a58d0d5ecb1726b89b8d79ad8d5e50ca1d064efb1ae2e458e931d35e56d3)
(br 169
(k 6 10 0x4acd323ef1257071491271995abc638c7819a6146cb40cd32ed733113f172d398858e56af09395b4e931d15e3057610ec12bd8f131825785db04a08bb8cabe262e4449622a5193aabd9727)
(k 7 12 0x89d048f93f81a264845cd26571d0af12735e422e58257aee561622e63a10f31474d73ecada631c1af6321e628cc9df6232af15231cd23d9625ccc431e925cc76061a56916193d0440d0f311463c881cad3531d162d25ccad5e5bc3a9f5a7491426b849a8caf9388798c662747))))
(br 143
(br 145
(k 6 9 0x21c8ea5c5c9464b9132e61e43c8ccfe3ab70a389a3ac712e12eb12253611ea74884bac4a75cb4c27e225148192e54c656213e8ed658aaf)
(br 96
(k 6 10 0x10313ecb03bc24f18bb4c0d2ad69a9c276328d2971dd7212257c24895e9092e55abb04fd655e0eaaf21c439a612c5)
(br 152
(k 7 9 0x2dc96a13531534b91d2c58e51b2c6382fa8cb754d76fb12e6387b4257656d4b2976b18e6bd4d471307b63823c7b96aeea6244bb0bba3a349f963a3c756f031038794e2c58e1edae2ec399964fa5cc735ea614e8f32e76d3)
(br 159
(k 6 9 0x51c4c44546d714644d1d81adc1b4a48ea89a394e147472767b6391d4ed2e1134718a3f28c629edaed3)
(k 7 12 0xc5a9cb41eca34ed8e5d87565c24d31ae878b723acb4b896b5d460fb5c8b76b94989cb46292b4ee93095d853d1c4b4f6d769a24818b75195e638cb2d484b1c8987350d63659472de06af3a93e49cc724eaf25dae55c4cb5c4b8f6b903daa58aaf16f3dc257613e1ed77134743ac244b9463db5c25d1e25d963dceda74d)))))
(br 98
(br 132
(k 6 9 0x28ea9a24578d2c126e4867e11260d1e4efb27a51cc1928448f6609a65a51c28daf5398c4c444934b821d1e893068e2634789860ced4787a2ed3)
(k 7 11 0x4590f5196e0973796f2d5d90725da612334cb49351d8e49d4b2930f16254856a8c2a62296b04d2c713ed343c4c87a4689a4e23a49d1db0a24a9152b10f660834d64a991b1e8eaf13250c57d4c34a3a93448bb484a0c9c90cfdf60f2a30d26d15e5d9ec971762ecde4c4accb69689898890f61ec89a3c4c9892d4c5130f45da6d7))
(br 93
(k 7 12 0x1536bcaca18fa16d539896e6bc4c4b9ae12e7d4c4b735e770f213271ae6992b20e125791334c47c24af4b9831724e98846c9d821af2d34c43e93091136992b44d5f072822e632244af84b048a4b45c9aed32bd0912744e122a4c15c844d2b699b5ae8d095a2ed7425132131d4491383ad69a41c3061234c935c95e1edaf2b1822dc53962b998c0e4347)
(k 6 9 0x1aeb530443d1748d72d32062a4a365931424b91f5a649d3f25c87a3323578a928c919232a5962428cc8e06af0a31b6261ee1248d5ec708d26c93988c720e61263033eb4e8eb1)))))
(br 91
(br 93
(br 120
(k 6 9 0x43d1f058d131d4868e2c7318fc0c21e8d475362248b23e47d12c166ccc4b5ae4ed1f578475124cb5c40d3344932cd2be9b13)
(br 99
(k 5 9 0x4b43dd158c83abdd154ca6c2c689a76b18c889a073122a89cbc41883819272b12f3b4cb3509)
(k 7 12 0x11f4ec19a9344a132b11d51e56476770304c6d2a4a6caf1f698a92cd4488b244609ee9b18224abe325349da2699a5c4c54d4d95e8914e4a9062668d4d95ec18487b95eb1cac659ef3b15e9d8af7da4c2be324ad31525125361333152334af44c0d1e41cb1cac8e95e3054d8491d418a9224a69830946ccce745)))
(br 101
(k 7 10 0x474b92462a6064c54950666cd25651d454f64650666af0a9334e6136cd818b943c9f10999a071d4b8a6ccc8ec0c88c8d5f1f0cd4245693e234818eae52e47d8e930ad131b1c3e762348308d6697293958cd2e666f7103579314259a475092a487a067bb344ce2a46646af4788184fcc6667909f99a2caf5c89da56f745420c6d19e569311510f31a3c0c668a9578955cc8d8eb1)
(br 125
(br 99
(k 5 7 0x3c91545a134747c4b62657845a659a84b144c4669723ad1646f7)
(br 92
(k 6 8 0xa32bca4c0ca4ccc4752e57832c75471f1464b95e4dd474ce2a932065195eb1182334af918a2a8f23458a6a8e5ea7d462762b69e9711b3145526f7)
(k 7 10 0x6bc0caf23a57c7c57a4c28dae6688fa255ec51124cd03628af224c51ae6693357c56924ce1225caf04f9e55f15099b059a57a268a4244ae2aaf262a4b35ee811624cd2e2c44496333578b116a6688ec555e93818cd4244cd635787524c83244ad66d15ee8f)))
(br 129
(br 73
(k 6 9 0x12f4cd4717e2dcfc5c99a2e6264663a2e53351e62b113b4ae420f6f189a3ac50f18984c572979592f4dc7c8986bae51618f2f4d8639315ccbc8995e4c59a5cac4639495cc765715)
(k 7 11 0x284d70fa47841cddae8b137514b9a3a6c4746ba633719b4511a25c2292a798eae43dbc5371f1726b8b935cf619b452266bbc44f51ab9458cd08d66982b923a4c53d13facc7e46f14da9c12279224f60af35cf7370d744cf6f145b14336622be322628ca2acd19a4c51d5aa6d1e51d8e1313cb348b28d72b1))
(k 6 11 0x9722a8fabc47d9a335162c52e47d5eb922a8fbc4c71224996244858d2d3e8ea1e47c2fe669310a5ea9cb15c898c5444c7c5097ac511f5398b0f0a1539268f8cd2458b3378891a3e8aac445b158ea3)))))
(br 88
(br 99
(k 7 11 0xd31214c57303103698cb07ba387b4c92ed39da1c1f6a36697208b20c8f8cd1ca3ae5960ced315b459f6a31198f820d9b192e68ecb43865b34538a329e8e34e3eb90a3b363251e42af3dc8c2e4418cecd6584552a42ae4af698af2ec3348aabe8f2b81820e5645d1cbb89857a124b8833db4c98a0ecb1077baee7693)
(br 92
(br 105
(k 7 10 0x29c66a8c4d5238f838a05239d8852b6229712e84a4247d2121f31919bc26cbf33881a3e5ec752e1dc5f95e6711f8ea5e467b17a3e9965547d20665cc4ce22281a773187a1c21e5621d1647d2b17633cc59a2b4850fba790e8b0ce569768e97c908f78c91d98b365e17ca6a2acd8b87da5c8e8f75dcc67693)
(k 7 10 0x3ec13f155685f43d7a41cde22e91a6ca30ce7ba4c8790707f98cccf29f6689527d5ecb099a072145a1219642afc7ba5c7b9966f8b8899bc889112047b4ba553e184839ee85098bdd0a6f234256a1a76f742a5d26bb))
(br 71
(k 7 10 0x7ba4c0672da7cf79886f1ee938cb342151949abc16d264b8f7090cd2bc54c751212754d1c6695f178a8af8885aa6c41912cd04999cf766aa662147999ee2d4a98ea6c51646af1151ee8e3dd2622c9399ca3abe46cd8c89f24d170879d9ee12cb)
(k 7 9 0x43e627bb344d8fb2c632def3166aec8992b08744cc59ad30f724e95d1ea61e622af07ba6d7644c790bb25d37536994528acb28b6957c643dc9b4b833a5c7ba993111247d2e0ce4fc7e6353698891534fcc59709))))
(br 93
(k 7 10 0x3051528e939ee9308d378934486f24e2b17112a98772bc28cee35cce19e2b5349826d124662b2f18224d121ae24e3b498ac5cb6811123d866c553e21289498c513e4ce5e2a75b24d338ba2493919978a2a3b498bc54b68f08bc544ee3e89a2f593491d23b794c498c5532f1)
(br 101
(k 6 11 0x334a334c6684fcc5729718224d9a2d4c134d362e50924c8743d1d4b87f3045ca5cd34fa2423a894d83ca4c498b54793e89668cd126a311245d26d35cc545a854d8309335422e61e12e49ae55af7)
(br 105
(k 7 12 0xd714727cee6bcc41cd5a595729704c4ceb94d95e4fa24439720874457226e932b8b84dbc53e2bc879aeb927d12224794c51d25e4bd5a525318eae44ac87a39498bb345cb5d27151024782928947a7d9a27dae2466f09199d0f4da1c9fa0e8aa4d72f71495789dabc4fb5c95a9625e77094789f11f9dabde2c5)
(k 6 8 0xf1454c50b98ac0c4986127e8aa4c897b8931464993ef75cbec11f4555e93818af24cc511549bddf6d7)))))))
(br 94
(br 139
(br 105
(br 138
(k 6 11 0xa0a2451ce48d9f67915535a3ea49e215a7912697d56222569abec6ba7ae42aa811638f8d6aaae67211b4fcd6922eccb46c40a366b26efba0b345c89f668b997b5c55602a09630fe40926cda4a731d)
(br 145
(k 6 10 0x9f06f4d95621cab3582e6728ca1e66b11724959a334d70109d2e53651bdc33996518f14d8a315eb155878c4c9c89b32eb2cd4fc7c2ad0e4e55ec5)
(k 7 12 0xcd31466ac4424cd5098a24daf330b97d98af72220ceb913ecd9c86732e131f1098f9f6335af0128a9aa565560232c93284c526a9994b7d98b011722e5f662bdc2aca626c733389b51839c248ea02b913ecd65c7e9a971ae13f130f14fb341dd9b335d8a2c24669124ea7cab8f827ce745275ee24acd1763353ed780b0421d96359565d91347455c258a13a6b32c9c97221e129399865a1c9319a6b3160307)))
(br 93
(br 138
(k 6 10 0xa99ee4e9698dad44fa56999494aea70f292141526c71d35ca4b366a146559274114666d264efb0a38e9eaf1)
(br 96
(k 6 11 0x1ea3ece6f70e6cd10166a12505eaa319a51895336668988ccad334952da988f46c7dd14f197889a667524a7aa2682b70cd478cd8789d4b873509137d8f526a46666cd44de29f08947e26ab)
(br 131
(k 5 7 0x972bc44d2266ad4336662762719113579ea4cc99ce53566bc47a89cd04b157857d1e26ab)
(k 7 10 0x14b1ce3e1cc835b847a6d26b50af89aac16e55c4d01349018e90166bec6296a879f621e7d99a7313b13378b525a8d8cd57bed261cc932c45bc4d575b2123c59a7a8f52bca324dee2253313666a122adeaa313a558f55bc4c5195e2259a93ad8f1084ccd135ba6c3ed627b8b789abc7d95347901426361030178b369a97))))
(br 101
(br 123
(k 6 9 0xa0901a6add2f330875093a6088d5044092d888de5bd4d2e731ea5c8973ed0ea316a24efb8a92d29b191727aa347ad052e93)
(k 7 10 0x26d0f0bf8091d8a9cc26d2a438e6c123e9988da7e0226c48cf29f5887dc55261129b22a9339b34a99264fa3a2b30947427e134b21249b363e3d51d069a488f46e822931b49b362a4d53321260d2c24e36bf1825c9590d3418db36029723684884884b35258dc042e63715498ab24c8d11549c742e4be43933304524f31593a7d3a334556329ca6ab913343c1c5cc5562a3))
(br 85
(k 6 11 0x11b8a90f5bad4c124689a5c49e028f92716f638a849a243992701456360951ae0262d048aafc93ac64689abc524b98a9f62bcf5162b991a26a3)
(k 7 10 0x8fabcf71333dcc55b8f73148e86b4fc546693e4998b0108e9ae2a4cd2f24c47666979ae0262ade36a320246e2a46dee2bc809274762b1b1726692e49c95d162af7498f70b97ba7c808a0c9e2a935183368289bdc8309780a2a51466d35157ba4c7b9263c58aa35b829693a0c7360c042bd0649c55aefb)))))
(br 93
(k 7 12 0x11b12e44dae7b8b1233131366bbec7bb4e8e19c773dcd797a4c698f71a62c68e34dee8f4d8225ee50d2b1b44c89b4d5e28c69bdce69f097bed0315f13146979ee47cf789d4d022bd2f276f74781858244a6cd73d4455366b9eaa109b1cd12b5102424ea1ac63448f70d713579ea978dadc44d09069c4cbe897a84e92e6091f44c4c8a88f4b912b1579090f64b869a135b44c4daeab)
(br 105
(br 123
(k 6 9 0x1aefb9ba3e89a7c4253e0c147a7e3f3b2b64d89f26e9b7a8ad5c9372e5af2f13626c9c9467b1369f7a84da3d7323)
(br 138
(k 6 12 0x48c59d3e0ce4393ea143e8e20c4499c8da7e5f311374c8aaa644b9e55f1d0ab48c43cbeaa246972ac97a628725e933cae424c9f3384e4f64fc8d2e2962e57f23438224b93392e9b21e5ef5236d7)
(br 128
(k 6 8 0x1dc9712eb90f648d1e4d4855ca1c2ae7e9193b48d2f1d35c8da5625cbf282146612b6628d6979ca1e46f5)
(k 7 12 0x186627f1dc6716a2ae2684a1c44d234acd60cf23aaabc9aaaa21c9342ae4519564b8e612b44aac4bc8d5e0ea9b9572b1570f4392f2adae1b489887919ec1ea9d439ae4ad5e89a3b144e4675780aa24d5572b13152e27233a6c4da5cd79788994718562771462c4ea56a5cd75587aa747aa2435caf449e4a30894b8894dac53e15e276af4bac44b8975c9366bcbd271f))))
(br 101
(k 6 10 0x970891e62af50971fe3e2dd7e40d629b2024552325e4e81a1c47d3647c8aa032740d0ec10795c891a7c97246878f8b93d6020f2f521c2c49f3cae62aa31014b856a5d264ed6ef7)
(k 7 11 0x11f16a4b97ef709b3056e6b82fe028aa4d5f0316a42446d129b1eec15b844c044be02c13ddae27c93049a560212e8962a2a276937badd5efb172314b99187dc05261cc91a028aae53e24c7da36f72627da361e4fb5cc542e6367dc0421d3239b156ea30a3a258a808798a94625c8ec547ac048aa02c120262a8c54c89c75122262a2241263a9580889a258aaf5b880c6d130c589abdaeab)))))
(br 93
(br 85
(k 6 10 0x14125646dae7aa347ad4c4f6363d4af35d47958b5316772110917d1b7a88fa255e4ad0947dae951ea6ba8c484ea2252a133390f6534d289628abb5c5f1124b9a56a12e69505eb13)
(br 141
(k 7 10 0x732427aa9a890fb1d662a6c7c89a627abdd1510f8490f2647da1e8912ac14d9ae7aa34206967d93b1eb5f0f58babf5b2964adf74d448d707334bd62ab50512325a9d44b58a99898b525481ced172067516a47512634d8b13dc9340cafc4d5e43dea97)
(k 7 13 0x12e4bcb1a6caf7d93b8188c9477dd36264ad130e65a9064bcec992123dd5e5b2325a8c1455f76323e52e562147ba542bd2e50b14b589d36a6810af4a96a7a94b0af35d2a58d4e5635c937d8d715eb181a3c256fb25c428971128d4a8358d2891d56b310d2879f7154d834caca6c4c95c3deac7)))
(br 129
(br 138
(k 6 8 0x43cbf2acfb246af12a0d2835a8588f2b53a8fb43d733113228d5628c1e4ea4852f34ad5364ad5f1d0ea09b2b89b34cdd6a8789303cabd272b51df6d7)
(k 7 10 0xc12d51310a46ae4d710f246fb57913047a6cea41cc56a28c1e572c7142af23a57ad68eb1147609475a85a9a4b10b19d889286561124ab1d5747578b528daec51414392a31431ad56225c892c68a55446957455c895a774d1369da8253857a54b129aa3a3c8e3a2a4a323ab5305af01))
(br 125
(br 123
(k 7 9 0x8f46c4a96a20d1a3ab1c28e8a8d8a328e9b63c4c60953478a9cc43dced8f0923e214938da2615a87cb539a9896a0c939d93b085b195a9cd1646af04bc049ca8aa6a24b14a844c8c9b24c32a8d0a13e87cc62ab9)
(k 7 11 0xa5a369724689b1c14ec689abc254f62e4af15f1d32a8c519134b92b57a4c46d6a46d2e2e5462121e573476391b16a4bc7d5eb112e246c729a8e90aa35c8c128dae3049310aa30a9216c68dc8d5f0111b31e26306120a6a1636a36b8ada252311231e47390938da5d5ec52a631d4631ca38e84e5471f48c2c6a65053915663c86471d57846cc7448c758c8c4748544962a32a6935c88da8daf15))
(br 101
(k 6 9 0xaf91a54a989cabe46b509563a4c4a8af46d6a4991d3d44f646af3ac542fd52112f55ac048d84762b1b5a88fcc4a9c55236388322ab50a14a9155ac8d5eb10975aa1e15a7324e36f7)
(br 137
(k 6 9 0x25caf46cc712e5ca36504309123ad2c9c8c23ac8d8ef716229cb1a59397b8f71eebf5c8f73158e474d78da8c15b4b8f856a5c3d8c734d2d8aab)
(br 141
(k 7 11 0x54e3e4f4bf8a8d72fe0254d8a731ea568f5809014563a9322a4758a1e4614f4bf80c8c1adee17e5a9ae2a0bf34932f54258a29c54d131f1ea26e62f70e61a4997a95ec587842ae4918995f9565a89946bd6022641f47a92a5a9acc591c042665f158e855a3e2ae2a8921ea722a5093255b15aea3)
(k 6 10 0x21e1367557bd45198e4ad5f1d0a3b1982578c11829731c2b221c752aaf3ac7c474f58790f60a9c2555e1154aabe3a0953aabdeb0104ca8dea08fce4ea8911d8a9a55ec5)))))))))))))))
(br 130
(br 120
(br 101
(br 103
(br 90
(k 7 10 0x93549925d91d07545aa4c981bfc4754934895976690ce38a4a8d475121274ce3a9764bd419cf747891c748d4593349cf749903558c91a4454d27c9f448e025da349389345c752eb925e25e3e4959211550af422c93549534bd2f3d95825e7b030acc0e7b2714d3a96e5352549cce3b09)
(br 94
(k 6 9 0x1fc6199c8327c324c19992325f334f84cc9395c251d50a5c10795bfd424ad334daec48d0161860c8dea4a4f98e8bb47612a3)
(br 70
(k 7 12 0x23a8093eb928c25a9ec9c5bc0cf71019ea144ad1d9993d1d64e7bd35721fc4599c9382ea4b2733c744964e7bc0449a469f61aa44f880c2c99a0651c8d867f8559d493c0491a7d72c108f9cd724ac4b96f334d883cadfebb)
(k 6 12 0xb929699aae42dee1525d608fa216bb176c9968c128c90a4abb7a864aa495aedfe192972c2bb13ec15c8b7246b913640c49c9e8619eae92aa4a305191f4ac9363b093392aee3a95))))
(br 93
(br 91
(k 7 10 0x7cab44851aff04951a4c9ce7626686f525e29a58e632f8185ad349711fb1cc6764554d3e42a8f245885a365b3129b0999a6c9da064568620f3b1458a92f4356abc12597a668fa24a1a66975a8975692f1124c507419273b12f51e630312547ec620e7396ccc8792e7c88d44d0d32cd)
(k 7 13 0x42455e172d2669dc748d23e85b34668132973e63ecd1ee1f49b97c24f54984551f4da77570cd4bcbd074f88a8cd26d069312a468fa519269f859034ad077faf44750f4c8970ff3da0ea912e4752d44a7d2a5e8ff23a92a4d6ac9))
(br 123
(br 97
(k 6 10 0x49c5188d54ccc9987f2bc6f19ab7a1c3c43d52c9107454fa115a4a8a7524d421462425d459264bd6f1510f3f99af90deacb0686ad)
(k 7 11 0xad142284c2809094ed5a870ad43c2c5aa0222ab9097a5df30956a4c099cf63e871f22432f49ae52e1f24acbd97a5c485274290956a4d6a3d5523e50b57b2443c8a9f2ad84854a032142c92a630f7a895234ad15a4850f46aa44851a6492147d5a87a5d721ec41c2d0329a42e2b4301868a7ba1ab55e0f956c7c9488992c3d9ab7))
(br 73
(br 105
(k 6 8 0x2e63e9741d5ac90ad4b90e2558ea384ba4f0147e76ab0f94c63a19cc905f97a5e3e4bd474ce2abd)
(k 7 12 0x19a8482b6124563b3761c2c2d4a344a0e1532857a56a8c2ae12b58a88a91f0f34380ae4cd15a6497b0923e4b6033b10656a52808ad405932f4bc9c1863e59b2d172568c35496b093f81fccd61cdcbf4582fe2a7c85fae60ebd11d9b9152fe4e27cbf83b0d4608fae43e63f0956b2442a7622a794265ebd023b2f96c7d724b59a84add2f330809b49721315958f5426162125c99b332021ec6d8ec2d6ec7))
(br 128
(br 53
(k 6 11 0x246af1863798ea910b5796e851236983fd2393aa448e4e83a8d8625d6e8d1235bb34578cd2bd6e2bd92b51826984f8855bccc5593e27e47274b92710ab920ec321641d2791b3546bd)
(br 63
(k 6 10 0x52c63a4f5328c45446b064f430f595a76d3042d46b93365a3fc93bd4cd6087fc7da6bd20e5a9435795310e4fccd2e25cff47d0769b2430616306668785697a66b064ec3)
(k 7 10 0x31c4b98ec12bc638a3cad2747e8ad310b5787d548af25d6a28a85abc9756b246393b50c5c99b23878b933666b7041e668b5493343d8257b0c618972d55619b0f1526692f335b8b71a6ab1565bd0cb22dc2acb78ead4519a66196e8d16ecd47885abc83b4c2af0b5195ec3324fa25cc911d4b95e66ade3e89)))
(br 133
(br 68
(k 6 10 0xc3324558c333839ad4cd5bc3c438a9619922d44cb356f0310721d5648d1d43d86a308e8eb4721c3ec1d5643c7d0aba866e43d57a1b3586484b53345ac748f91fa1a3a66c3d6e2d592af)
(k 7 11 0x1331324750f5a8c146851ae463c255aab04fb344fb066681899a1d46bd08f26d6a57b2499a1e26f0f7c843ab62a2b52b15b33129abc3d82c30a93058618639adc5bad4cd06761b061e2acc3266abadc2656ecd2d421d86c181860bd44ac243c931b191584add8e2470343c5596e61d5c13e6196f5784825686b78ec555e75))
(k 7 12 0x28caf05aabcea4f8a2a4e849d50f4749f4baac5c8af5ab243996a0674dc3c9f668b942440eaf1d09f99b352e0b58e99b2357adc578a334c41cd68fabc9755821e6697286af5b88eabc8eadd6a4bcad03ac9d0fa19473fd5aab25683a4e4d53ea384da7c4f95a87979febd14608f3749c871464595e7d09993d0cff56b0cff15)))))))
(br 131
(br 93
(br 137
(k 7 12 0x62af45ec552509923493618c12bd7b29126558c7565864cc66de56f2d19a57857d2d3f45462cb556454639a7336193f334af5bd34334bd988c7998ad17257d34a4af62a2ce5596e5ecc6961f43b906c303f8ef5731d568113256a4c6383d8ee91a5ade5b0b18a2f66692863b0c52e16b7969451332d94bd494a9a174994a57a1b49da4a9117a4a89531522b717a31cfa5ca665ac9)
(br 133
(k 6 10 0xab9689d8ab499f40e69949cb424d568d98ae44a57a25b4b20d6ecd0e63066624c7319e5ba0e5a1749fa5a9994bd49084d53f57958732af434fd564c47a97a5911a6088d4ccd506c3)
(br 157
(k 5 10 0xad1333116e2f2b6a253256cb45b97ac199c5c2bcf5559923266725)
(k 7 11 0xff2f48baac6491717d266682f55649d144f89fa2c5d5e27c0baafa3aac49b3dea4fd6327e937f8ab48412757909355142bcfb5987c0426449ab6432917b1561cac648c16792d2f4564839697ab76689f1931708d5193ecf7a85e9828322ed308d549424c95a87b1c45eb243cd37acd58653492a34ad0a5d2490d951a67a84b18ba4c9829088d92bd48aaf5ff33))))
(br 105
(br 85
(k 6 10 0x2b49595b1512d2bcbd2b6a3bd6565349aaf43d9872d648bd22661cb55ac515e5e8bd46a4293a4a968c328ef59593549c579eb2114d525ea3d58a29ec335cb64701)
(k 7 11 0x214af24c49891122569ed8aff15a5395e3147d4b4ad49843926a925aaf358b922649ab48098aaf3db24628af4987ba1cc92fc9307ac04de49a8c629418087ca1c9395abcd618b132022bd8b233daf438a4248ca9808a76486291f23093315523254a23c9356cccf6555011ee49ab5162bc35c04479525695ec50c78a88d315524555e56a4c4790a6289298ef54688f3155a28b2928b0110b3366a9e56c3))
(br 97
(br 133
(k 7 14 0x15b210a166a4496858cf53a8f544d3555428a52b59a1ea96d6583331494b5154853e2421be5b595255a64bdc96856c54accb5221f44c942cd18aab90abc26e9f2b5ee4deae24d5921427c91a7c8c4588535afe66a3050a4c8f22c90c044788f285262acd72d52901126c93d4fa14d508eb2b468a129d9a29c89921ac9d55ac7)
(br 149
(k 7 10 0x266a712650a5a608f52842859aa7879cc9f9273583d4ba873fe6649d264b53367a2c3589688f284ce45a95262668d2b494a02cd538549428d12658d1e525292e516a567b1c2f4cd539262c6a529c39ac645a4e2a08f3147db1a4cab9ae02af)
(k 7 12 0x1222454642afc18248a7dee2f4910652465a4d4a4cb57b0151c8c1472d515ee89887bdc2b6f5215eea917e91a8c7a92648eb6c7999ec13f5b2b64e8784b64e6b808a110152b1d9e524908535497ac065b5b515ee0ad93a1f1531626284f515a969ea33d42c71ee67a147a97e27cad25a27deb0191d6c5692643c49ab5422a5eb6b99a2c629274b60267a26ab)))
(br 85
(k 6 10 0x63c048798ec524e4b58ecf14b49d2510f459473109da2e1f2913e569932d62828d7b314a52b4b62b132264c47aa272d55d464847d2f489a96abcb55e4b53b3d4568c996c4d8f0b)
(k 7 11 0x2f431696116a73161eb70f75f92945458d22abcb5215784b522b715e294b996b258e17f2d27c44d6399af4898b95e99a4c696262bd8a8b92bccd9084991262a449898a9f1eb0196adc152699697a305330bd99c8d292032d7ab3d470b)))))
(br 96
(br 97
(br 94
(br 161
(k 6 9 0xa51469910e35bdc518834c883529092955a7f0fe50946cf12924e99be55a252a5216998087f4ce562168f15a872162da149ea629aa661ea71351bc9a8de8f5088b9ef354c88b9ef351bd1abb)
(k 7 9 0x12722a4d62f552269384ca9e566b10667852c3d4e1e453a657731094aed1a2629aa52bb41a844a606455012ee661770f4549ac5e56424a585a3c33c6b22b554f87f5687f95894a848ba349a9fe995d8519763fca53fa66032f))
(br 86
(k 6 8 0x10a46cf44dca427c7b7b92915f4111f3d859d452885a965a2032b0a5a1c2d5e7f095a168f5784f52991a1c2e5099ea3e06a705d3c89697542212a295e81a3cea40c94a851abb)
(br 102
(k 7 10 0x1369f43c399597aa072b25655e1f2908996a6229c20eaeaf95844889a08a3286634387c2c98a4a4a44c4a1a5c94579434387bdc40c774d8419349aa627513185ca53240c5bcccb3c4d2b10b7aa07311ea57d0d12263794248bd6422a172950aec2bc969a54a1a457ca51301)
(br 70
(k 7 10 0xcf21f0b13e1526724695a7c51b5d9e28d3342e0244d251dcd724b1722685add772d21e06763cacd767943495ee4c5251338bcac3b96e94c4c94a630b5da8431c4a5426767a1e26ccf6b8f71dc95b5c43e7e99add7703)
(k 7 12 0xcf2570b1aef719f2d256899334acd7918aba9e1f3d24a42d039489192b99b3c215aef7019deb3340e570b15e50c5501a6820c9b2b35c47a86abc2c4ce46858ff011318a855e124f9fc479066731e56809296bb3e5aa5)))))
(br 85
(br 161
(k 6 9 0x87c2c41a5687b145a91f4a60640c8195f0b4190b8090b314bd2361eb714a49dea1d50b81b3c8b85d2f55e0ee8ba35720d2892f5eabb)
(br 146
(k 6 11 0x14b2d034bfc69a1d8a47d294054a6d14747cff29451e5b0962847dfed38099e5da3421cf9528a72ee12ad)
(br 171
(k 7 10 0x2f4b90d25ebd4629318b85c94a7f9ea758fb4c19f3d93a524c45d95b411362ec757acf63f031724b52b4f61247d2b4b5eb0b0fe11a898f8b7294bd2b54e15ac78592d25a7f9a41fd1a4ba949ea5aaf6289697aaf07746ae496bd57713)
(k 6 9 0x989a717207270f52bc8f8bcac4b62a15ac78597618f3f52c7ac9c81cc442eb32d62c4c1d4c78585ca34a53d59e25b315a4a912d40c81bd4af85d658a2bc96bd60323))))
(br 93
(br 94
(k 7 11 0xcf11ab71154ca7d1342c27cb789abc8991f44d6e5e5018b8a185b349888d94bfc3c93522f312268fcf532f512e16d4e27a98c243dd024c62e8996c3f898add070b4d8a293555133652ab294059b2f2162356e067d64d2a116e997a88d29c42d4e99216a112d4a532b76684cadd5f43)
(br 103
(k 5 8 0xb999c7d0342c4b63e92bd48f839c7d7222e8fccd0b4d8a6c0dfe40dae8d)
(k 7 12 0x2ae92cb444d5ec525692a3e5c91f89a348992d4d63ecd0f58591f14181b5c85abc5047b8fbd67a0b655e169b2bc89b5e5a40caf29a96a846b95e7aa258a29a92cccff2621dca11ff1f9993147e061430b89a6c535424952947e06d74689b137332664cd36771294dc0c99840cafa3a6713a69ea47c51cb52914e20c8fd2d473185a24234a38f84688d225471f98a5a4ce4a4ed0b94a659ab7)))
(br 105
(k 5 9 0x13b7b81fd3f3b47c3dc0cf562a9447d36404d620ca32b426e3e808832aa9b8aa7cfebd)
(br 129
(k 6 11 0x129314bd0d74d9ee25e8b26c4f5ae3361e7b53848d2929d1f6b9ec978d746a2d8a26283129abc3e16b70a5369474ae662566bcf5255a8f528f0913d3d84c5594a9ec8d0d723a5b5d46cf)
(k 7 11 0xc70a787adc6282555ec54f97a0f71f0bd879aea70832255e7a91627c284afa5b5cf6c55ba8c63898bdca6aaf3343c9495796c056e20c4f5317ba7d01678af27cbd12d579310cd57a244a91a2bd12c54f9314f61e0997acb602b711f2f61255dea80b3d470b))))))
(br 146
(br 93
(br 103
(k 6 8 0x40c7faa4a309b99adc206c98e85bccd037f9ae4a49996ec97aa54235ea13ef53fe663fcd7818a1c752f1ff335b946b5)
(br 124
(k 5 8 0x44d172668993b44d332da7c5194244d3356b0c424af89adc4b52a5a8b52556ec9)
(br 68
(k 7 9 0x3d4579fe7aa3ca31351a69fbfd322268b9eea36283394e8ba8c7ba659ac31312a91ec90913249dbd6060c54896ac989861a451d424cd998b196b1d2427aa34909ea1336381b366212f81a66c33142268d7a88d849098ead49993381b369ab7)
(k 7 12 0x30cc91929699a9922661a8c16b034ce3a9689966adc40d1e47d291fe8d4c8d714e7f88b24dae991ae8f9f8a11eea327a3aab49e8d731d267f92998a658658d2d2524ca2c2353d3c94154845d953d4c8f594cfd6e6d2424843dcd74cbd5864cc9d99b2114223552f55b8206b71ce127aa267fa559244d4354d3311a66c84266c32dd1a66bd462b26620b7548ff4cb0c54b148e83d84ab42356e4cb369a7b))))
(br 97
(br 98
(k 7 10 0x1a48189bc2666a5256225564cd4ad319aaf14a818892455eb70f93c8da1b424e56f9848932bd4a295220f27b48c94a959aad206426661af1348c89a662b50f35e076b4589199e8d22444dae7b0b799869294fe678cf6ba2c4fa02295ae6ba587cc9d1748ca533d56a3)
(br 103
(k 4 5 0x11d94a94246a9469011ae8eca54aa3)
(br 123
(k 6 10 0x43cd704898ea7919235187ac8d035ba3448e1e29c892656ecd051bd50fa19ae1063bd0ca135d1648d6b2034b3593128451b5d36a512626e0652e861d54248daead)
(k 7 10 0x234ad112cd0f62b4eac70ad3a8a333513090cd2b4859188f3a88f44b4c28c35e46d34688495f4323cd756cf415f1d5290f27ec7212a314a91b4d1a27f030b28508f21e5642abd5a48c87a46873d59a4ac4de6303052d561269ccc1acd726e0629c33d5cc735e573f49ca46999a56853a8c29e66d30cd35cb456abe4629b2b18e4cc6d45bd464cb43351e0cda5a9c6b91abd4b01))))
(br 105
(k 6 9 0x4a58e5f8a32b58aa5126294a32b63e2b6024250127cd71232468d0e234a95aea314aad62aac1ed5e0f624d1eab4a849ca42ad128ec7d4a156579758a474629ae7b23e62a955ac9)
(br 129
(k 7 14 0x63ca51f31447d5e31d5ac91462471f63aac2bc51c75562351d4d91d55c19a6d19a918ecfc2ae631f49866cc5091373f0cd3d8ff424a4a9aa5c4d1614953663234dccc4594626c8b16d9b291fe7aa3a8487b48daf3d5388b146558d7295168d29a66838a7f09126cd568cd246a36b9927b6288d12346a6c2947b84ab5eeb712b63884cac8d4756a1ae8e88d475528b23aab5b91d084d2d8a5ab5d46cf)
(k 7 9 0x3fd1d33c35d1d3d56f0f0d7628f535d9ea308ea94b5808b728d2d62abc14ab728d8a5391d28d9ec718e4a463ccc43d5e63c7d6e31c25a52b158ead0a3b155e24d16b75594b43cab05fccd6e55a4c0f6d7a592387a66a714a22c35d421ecf957d2d6e0f2d71f3091a4a3a3ea555b154713)))))
(br 151
(br 91
(br 93
(br 102
(k 6 9 0xb529a3d92e7ca341765242df291252244933d92e24d3344df2ad06f20e263e63e4fd4b29c8f2ca7ba0e62991039091f25a90d844191fa5cc61624c629de9a131859353289)
(k 7 10 0x51cf45a91a58d7b3111f4f63a29b3d15b4984ccc47e128e8b52f490a3a8d98c0c5696a50a16514b52f5931311547dfe8489e8ada4c261642498c7c98c849499e98c76061bd0b16a1366f20d7a62b26269114d969099fb5c5192d489422624c53d8e9742253d4051d54d3450a06994692144d1d2267b0834989950c555ac3))
(br 129
(k 7 14 0x596629ec2c225371f19a336428fd544187ba4484a1c51c4cf62949113133cc5529236321c2c68990a46cd44d174712966a1223e9b2929e9d5ee26c8b53884a268b6287b226849729749ab43da162b4c56185a98b4d4b45cab5162630b16a4bc7d36c91454d93147d2628c8b2629ea3e9b5399f1d)
(br 97
(k 6 10 0x48c2c80a5a429273310a7a9422474958d0166bdc8aa162630b122c5554d7a595547501999017ba8c809ee554c9149284eaad40616c7)
(k 7 12 0x3248b31c1ec294d64dc74d7aba66a3131b18849eab50f558e8658e6291262cd4995519280ad4f711f330bf9f9ee9345898c8c4b48d5c9224049966a4d8e42462a94cd19b5505eb154a2f5723148966a7c9893d549317b8a0bd462cf4314896697a9ecc6c62f49498acdaaa44669577ac05470b))))
(br 81
(br 97
(br 145
(k 6 9 0x29cf706b5e93d315223155b6314e2a59f1d05e65a6b6294e6786b27aa4a6deed714b3ddea3dd7a5956114b4cde434d265b01)
(k 7 10 0xd70bb85cc4cf1095ec5427d1d17a819eebb988a12f62a6f080ad28933e66176bd8a8cf1225da02891635ec56173518e5f9a64746bc4cf640d13458639af135d880a251585a4c5f8d7698d7406962b51d404d73dcf62b4d733d013dd3644d0345845d54b1a7cb1ab452dea6691696c0616a5))
(k 7 9 0xc735cd342c5f9a658d0942d135da7c4550358e1626c8724c4dbdc48841a1d133db15a6217092c6cd26c3792f135daf447e12295091ee848bf45a451d2ee0617b6310a8f97a17f3d48977090bf27e124a6aa80bd616cf))
(br 86
(br 97
(k 7 10 0x49c543f98a49d268b1235388b62c0c4569eb194d84bdc52862a0327458c514a91c2e064a5eecd1262f495a4d8a11595a4d4e4f4c5292d77bb4c1431329b0985842d4b01454fe5248a94aa1246d77b90353b1c474ba7b840dff4d1af13103285ff213d8a122e7b8b96ba4e2abb)
(k 7 12 0x10b216c94db1c6291f4988fa94b90f6d729cc507bcad1f5288fa5d724d89712f2b6ba4d9213e9b0a54f84f8f6f74d9fc192973db142d8f622af74da4d7ad32260f649bdd2222a7c9bc7ba4d3625dfebb))
(br 93
(k 6 9 0x4b572c922613d7fa63030ff36a85868d1338f863c4c49a073161b34339ee3fcb2a52cd4b8c32cacd3dd4e1fe89a5d2d4048e986898d37fc553ebd)
(br 97
(k 7 10 0x1eb3f10b64a032d0d6294fe49a2c325230cea58588d53c0c4994313f314f4d63d5314f59280bdc29e5222c528a795c0e1627deecd03faf62a13d91a348ea9494b354e4c491b5deed312b47495aaacd538479170b3dc819a67f0f74069a8e99aa708e455012e9ee69a4d4ac7)
(k 6 9 0x8b858a742e06bf10b103529fca74d88193112d64ced1385a9526c70a54988aa957e23b1f3dc8ec547b94ec95c8c926c26c7f8ff4da7e2a7f2528a8f74da4d7ad3))))))
(br 91
(br 166
(br 145
(k 7 10 0x115296a30c54593626ccf8e8a73dcf703202568a331caf62852c04a733e3a1aec51aecf4051aab15e25b33808af1aea322d8a28d4e0f53d9174315e40436cf5ea6b14645b15317bb0c3365a7a8853d5ee4c4a14b58e214a13d4294b93368f2d518296895191e2d4d63d0a5418eaab578f5334ad0a598c76070b)
(br 137
(k 6 8 0x27ebb081b150b142bba5cc4519575d98e1ae6b24cbb8a8a331c9faaebb85cb43158e3151d13f09518afc7449a074731516106ad2128d0b5989429b25a84b357733)
(br 133
(k 7 10 0x26284ccc5784498a9f5186299b315dcb42b4852852d84c546190128662a033b528c721463a34a1ab5720af40d134366866c0c112a533606831467ba7c66aee63210f55a89bcb66616f9bcb49ea6f575193f11ac327e9b112cd16a4ee7b095d896a67311861b47b49cdd8e112528895a8f420ca350d4aab578295074715a2bd6b3d044c256a264896695e2a490a250952d0e071d)
(k 6 10 0x428c77f8932a4a4a1452cd64da8e2e292794b496b34234f296a6c4d95a2259a4c54946c242e98a50bfd77331ee50c4197664cc6664c4cf08b26e63331334ed52568a9277095acf63b03))))
(br 93
(br 86
(k 6 8 0x252cd24294b0d1d23a90a167b11a8ea265799a97186426171510b94a5a30c58e5acd19a6188127a8d39c2666f9)
(br 76
(k 6 8 0xf911d44abc1cc834895ebd2c635cc39f8d707336bd5127c92e8d131479297c92e47c57c84f510649c2d12cd)
(k 7 13 0x48b3424652bd1424a866a3a849d496a3ac94888fcf52d15e5ac74cd44890c2c4ee3b1744c97468cd095212892467b1f484849f2255931d24d84489ea26208f3d9070b94a457a48484ccd5d468a366833d22b520699a348488b1ec834895e958e86b95e48cf48aa771d0918593f89a07310c9489472d0cd85c86c215e48af424496a2546cd2522d63a90a36ea5d)))
(br 133
(br 81
(k 7 11 0x1751284c74808a50d6898ecb47aa122e494c2494a46f59e84a9635298a914065a25296a457a2032910f7aa07312032d6689333c5796a194812659a3d5032bd4a898e9245ea96476122e4cd47496a924aa070938932455011ee11b7184a4411b094894a66a0d0b33)
(k 7 10 0x3ca12549cc5090ac3122668a5234ad25296b3586f723a19b2112239c76621cc8ead55703080a965a2e440cbaa58e88ec8442ccd1a4555a2353d2b47a8a533c8981c756a3d494a5af74cc98912424992254b0366a2c61889559262ac41a4c96a524a63a891123d51d55c8c6186155a9492af))
(br 97
(k 6 7 0x1423dd0b332660f7237bd6c28caf6284690aa3538850912dc8def4b23a91a6627f13498a2c8dee8b)
(k 7 13 0xcf11d4bcfc3d5170f12162a3aaf10f4588e9aeab07b8f94f4b0389ec8b8eccc42846a7a7b8f8bd21442a2d4e62c3d471313149845a954e43cab15645448428ad4bcec266a525d8a539ee67a2c90a5225e3eab4684a5564fc8b98a4c52956a7094a948d51ce64a5fecf8e8a32624fd1fb5a4c4c5269993b90a3ec511a4a55a518b5ccd2966a9cf71ea6ba428eb3cf703)))))
(br 97
(k 7 11 0x3fd173bb147c8af5289695ea5808af8a9fc35e2644d274587322c8aabe56932563d85b668919ed4614b2b2467b57a9c1fe1e4588724d2310e1bcfe53926f9117478de339573ba95460fea557c2c9195e2b2a2c8cf615ea2c8d1619a6d25a564931bd46f925aa585bdc498f7378d729b1343cf73d8f722e44d176b9ee938a845e675925a6f22e55cf737a4df2bb)
(k 7 10 0x1ed929328c2d54e48c84ad4a362aac24df23d89da5d133e8973dc7cc5c3e4ef0b488934547b578973e44b8fb1312e25cfa29ce7090f64ad1f4b5f224c6f4bae43d92e4a51f7ca2a1094fcb71f4a52d89b5d56bb))))))))
(br 102
(br 91
(br 129
(br 148
(br 70
(k 7 16 0xa73148514e7b943314d785c944488b5388b628f7928a742ddcab9478783d9064d996b1314a71064dc2e964cd4b127695151655cbb51dee08392d549bd5d4b84cc479a4b231ee1ec9b22ca3588a322d4e2c445b142132595a4e6e0934d9fe6d28dea1b50f28ca92aea1a14991636185cfc7b8a906d5ea6ca1a3e6ba8d1226432a8d8a26d76c1)
(br 95
(k 6 8 0xa724c29d826582d8cea795cbc6288b5393f49c742a4ea26d4a4cb0c26c931473fac891a2eaa155549328b1329328e870b)
(br 65
(br 81
(k 5 9 0x8e8f6c50ca1ed23a3ac44fc8b304caa70225e74b98937628c5aaa870b2629f982bb)
(k 7 11 0x24c6289b2657649cbc499213d5127b11226d0254889528734cc2c328b610a8910aa53392b3cd2536ac4858912658a133154fd262bc859cd1227e851ee639b5624b1ae628d7216c5b498251d2f22cc118eabc26623d42ae49a1c2e7e77112428812f4c14d81cd7a892454e1ed2f29624c91a1c2d2307d85cfd5a1d5524248b28ef7454238877bcfc79c8d6261))
(k 7 12 0x90ab58a588ad7b88e9ae892969faaead85a2c22c8f21e8ea254a11639a25521cc8b3dd32cb11e23d32bb2962448f5da9c58891859ee42d763dcbb478f729c3a9694493b4fcc30b39a6c2458a2449b27e7d5d8489954ea3))))
(br 138
(br 92
(k 6 9 0x8b162a314657962931622d9222c46b9234114f2f4982dcbd3621e891d44dac5967921620410d16758e8a31313aa2c4d99e5ebf)
(k 7 13 0x98a254929aa19cc35d314494da48831129b24c6ba8e121eca0c2c518f228d124cd843da1757534e614a51a24b14644bd57535123ed26a932cdc4bd4d3094d7d8792a53115b4929b19a2898ac5410b558a625a4fba0a2455e3a5a4fb98a644bd0309b0a3c6583d9165dcccaacbed223a979628b32cc2ff0b1a684d933479074d8488f20c93548bb25a7ba0d32c7))
(br 123
(k 6 9 0x95858bed0697cc424c338b691a6e56505315dc7c6289144962295233153163c9428e95984b1a692528e91841ac6574d6397319)
(br 133
(k 7 11 0x4fc8910618a734c8c529ab08929cc65aca265b3129a4fcc135eaf190ea629254485892b44c950309162628b13154a4664628c368be9914a4c996770ea3c8755aa6e62c7112919434b447cd7448eb41608f32864b6c31d0e645889116755fa6662b9)
(br 143
(k 7 10 0x28c1128d399272b18e14d8ea25460ce57d3526fb0b5234fb98860ae54e17323588b524439d1443cf339cdc46ae5129b18e5794a18d1e19d362469b04dd1af398833a369a730e6af44b2c4788f1477db1e62534a6a3c49bfd123fd82bb)
(br 153
(k 7 10 0x22ca69cc43cf691887d052f60ae45551648d09304b6ff1313c94d44a3213331639134850916c837faec849211e663c269a4ad135243fc8f92c25199f949466465a487dd45ca2d3f28e79c2662b10c190a6224a73849313ecbb1ed8e05dcfe4b0929a41c85fec5)
(k 7 10 0x106899894d8cd1426662c723a4866e0f652c752142424c832ed333163b1495831e9b498e89b98f4d8c8a5908b90b990d244798f199181251224cf284a045aa8a87a3c3c921b090a4cae449a462949965b1e62b1)))))))
(br 123
(br 125
(k 6 10 0x2b41268222f6997982895240c244cb64611aa0a5e7911a5250197a2519a2a3c4b54525aa2a2e462032f2468b32e662674d0ea48cc485c5526b91330b14290157c8e9ac7)
(br 97
(k 6 10 0xa523e8ca2f330d645c8c32e66918ad10f5293248a0c8d858ad3d424e8656a1f0b32ca43590f23536419194948790f4dcc61616c7b22c45a628326e46c7)
(br 101
(k 7 12 0x14546cec43e630b13187a1620f2931d311623a8c28f95a0c8ba3e9891516341a3d1f2c73195a169312b4be2a25f699487c8938ad5c1328996a630f5c91525e8ad248b973314a44ae2e87be68b430ad2c4f240480c7c478e70f4490143df28c854a34548c3070c2f910f265252b50250c54c94ad3290b39da6521f2ad15b4b0f647c3c133318ca0d8e22480a3447c3c0eb314dafc1ae0287a5d7333)
(k 7 11 0x5fccc57a0c929cc48c8ccccd621662b924a99a46c717e4195a2528aa625b122bf5c98e9304be2a5ba18b14550616d262b46323e9320c5785b4991941a3c488f92d90626d1a73a29431ea3e449ac4c2830e649a365220c41a4d8e24c378732bd074307d49b1e16bb))))
(br 135
(br 93
(k 6 10 0x448f350df256cb444abc228b60e77916d0a569e47c91220c46b0d3347b0430d136092183a4a23c7ca7e469829b1492da5de72918689a664a67641d3f9288f0cb94a5de6c7)
(br 101
(k 7 10 0x515292822e66294c2c47899d16861f4a284c9cd7343163514e28f8a8b9099a18a52666273858972bc265635d6b630c8da29ce3e890af99820c5b99a3f49136418af47d547a18f314a426c8f218c763ad88d27c9b09196d3e4d9e499abe8ab1)
(k 7 10 0x44c31e172508a8a72c666b94a4f64a4448ca26442a24e62c4895cd0c4266260a5263c9616a314e11e58a144191eaf9992b26e3e4c559494c124a734a4c785b0c19c793041ccf260d15364fc99a3ead96c9986716d458fa6d6216d8a28c418c1519943e58a4251273146b931c56d464b498b0506224734dca616f3)))
(br 132
(br 99
(k 6 10 0x1333ec5ba6a6c419464fd492662b6174d619e6116479073365ac43ed0b518a579b146588ab2e568993f07ba6a2b1d22aa69d6163e494a5de69316a0fa93588f90b68f568f34bc99d352ebb)
(br 93
(k 6 9 0x58e3e58e2ab512fa58c19091347d2f1e73f518ad494c14bc3e4b697a3440a5e67292769f95512f491f6304892ed3666ff)
(br 81
(k 6 8 0x23e1128335e2afb083629122aa476aeb11e68eaae8940c2c55c8aa7f1d85860c2de7291f627e1642de6b9)
(k 7 11 0x252f30b59b893409730b0a6d5e163ed1e3ed0225a65a0cbf9494913f58982f33edfe25a9b97f0b0ad49bec7c982f332d733319652c93798978937fbecf317227c7d972f944b2e669723e7d8a5ca62647d296189307722483ab94d5a9cc9da86a5a7f2902da4eaeb9858398c1949435cc2c7f91e23cff41b0c449555356225e525cb2c8e972475fe2b45c9ff1da6bee66af))))
(br 138
(br 101
(k 7 12 0x1454a494da4fb15a2a4793aae44f8794dd290794989f44ae666972165168651d2b28e89a58479732b1321325ad25414851337b19291f285899449cc4a63a1127cd368a8f112588eab999abc978399e68a266527faec3ec20d5f6b4bc7dc2e6609945ac646c7)
(br 87
(k 7 10 0x1f29498e8317263a6c52dfe52d1e18f3308999d2c549125898f2b41b0c24d7231d6a3e5191832941c2c7fa8a28b332581e68b2b089a2858d25ff33b4aec4aec64ad2da5844c05211ff493e4809f2c19993325a99d052117699d2686fb)
(k 7 12 0x28cc74cb14488f231d32bb18e3ed4631d862044c9147fd8c3fe664cdf65b5dc7c5198e079b4bfcb192912fb1d14c7b4cad760bf3d8bf45a8c56a52535febb13f4b506c78993328c96aaf2917e51ae4c78581fe4b9e48ba6ccdf6930488fab95196325e60d1485ca499bfd76bd)))
(br 99
(k 7 10 0x22c5a8b69b2bc859f62e4a910aa535c0499a16404f34ba4c26c974883aa5d5a12d3e93f3aa5d32bb0772028551883295233392912665c644bae48392e9945877146619e68524e7e28cb51f68357ac49485b14645becbb24d32c5)
(br 92
(k 6 10 0x49c2c2c5f665a0e132bf448f33ed833304b49999b2d124984c8e242bcd62970855888940445ac5f63046f2c4589129985a8c4992eaf)
(br 127
(k 6 10 0xf312614cc17992f535f73313f49a3e24df6972664051f658226674d7dabc4b8b1cac4bced334587d88999a5d5e2027a95e35d272b1264bbccaacce7e12e46a2582bb)
(k 7 11 0x9314645a2451ac48f95e112f399beccb1012871d5189321649a2c6ba8de6162af6592d0be3ce766bcfc4babc57b05772904ba25e6049c767ef380895a0f190c146a257632c79a2499a5611a8979c04adb166e3044fcc195a46c323ecb080b06ae2bc49cfcc1a1c2c2be1665885a0d7707099448974997625d2341d162250b2ec5f92e939f86b10a8fa24bb60bce5273)))))))))
(br 97
(br 99
(br 121
(k 5 8 0x2b4a514b0114210a81a34a152ac427e6f4891a23d32116479e4479bd5a162469333141d42bb)
(br 131
(k 6 8 0x41ccc6b12310733589237ba2c2668f2668b588f52bc338d6a153cac4fd4e27e6f518a52b445562a145c2c4c8a329d1a11ead22699a650629222e52accac4bcff41ccd42bb)
(k 7 12 0x29c24c8b58c75011224691550aec42c41c56aa4a499a469fa9cb14563a0cea12170308b50c56561422d9b4419ed76991ee3dd033d822d620de8b20d76a18a8a7465494064623ca152ab4848932b55224d234c88b3dd091265da573f1332306f85a9652246ad2a4a5809333dc8f8ff999ef3f2163de6a2ed273115a47a9419ca31ec8f81c8d6325)))
(br 127
(br 138
(k 7 10 0x2067b2068b06753aec8189bc0d1649ca75d857bec93a2e86ad0af3d9332bd164fc698b1a4ccd7707116508a19414ca0e9f2024fabd124043fbec4ce4e7daed1e2447b2024c9225b0999e53247d1248aed4ec12aaa18833ecfe4de0649cb114950cd68fa242649f9b9fd5ecb)
(br 132
(k 6 10 0x2565dccc7d9164a453cccf625229e667b3ec8b52ab49489bccd1e23c9f1fd8a5dbcc27caf448a594b2c4ad4e0d68b87b53ccd76c1)
(k 7 12 0x528579a66b2ed831f1831914392a8aa0c042d91641cc15d85b1fcaf65ca453913a08af29453b042b4bb53d25198f93748c79cfc53b06530307b9992924f3347ca72ee5e0f73324f2b1761625da851669cbd5a2028b2468fa02af6581968b52c049fac4bb798af15f012665795a27d42bb20650a9d8222c95abcd305f9072b57820ceeb145ccc4cd424cd0669aee0f21)))
(br 71
(br 138
(k 7 10 0x2b65da56a714942543171327c836d86128cc9c579195085d9a49969c1c5d8d34c845cceb1658992858215f2b2ee0e450f67d8d328e5e15e891ac69a4637a9d8234c6b15e2bcd39acae0e266af1124fa8d96871f6978116b152cce0e15e891fd822644fa1e49a843786732926a51461846f458615787f2ab6133ac59737)
(br 148
(k 6 9 0x34c6992737be44ae1f07142698a7286bb37b0493a7e5798243e5a3e4569267321e79a241bd6228d26cb84cdc1e73f48e063ce12f50cb939233ce0629da629d071ec79a6e1e87)
(br 128
(k 6 9 0x48c1132da18f9a08a30d6d32ec51b2ea63e507304a5a28fb25a8b9bc9c32d07968bd12344962f52669bd664b0f)
(br 153
(k 7 11 0x10992a9d1715e5dc9c358e657c8c9392b83c3c29cfe24aa749d0757884975275da0c24a6b0d6bb938929ad4e1acc583b4c2bcc134d121f260c9d1726b075d9072b23d5f28cb054e1233ccc441d1787d25193e5634507f6588b25aad1f2af24b096287f2bc41a2c7919629a691846552c256337)
(k 7 12 0x25e79c243cc79a24a52565db0451976176c16994579cc42ed83191f679be64e132a50923ca7e892b2c111d565121a7574ccc40debb538ad2450e3ce6f4913760c66063cc9ba943a865d6512c11e652a47494c437be61e4dc304cb2b606305a7570b24f8fb56976a343e131f)))))
(br 57
(br 155
(k 7 13 0x32ca52bcad17e0def332cc15494a20279a1cbf518a326443e173521699c8c47d96a557a241830121257909569830bac8af9a85190979c2c79bed4a7f10b5192325284a945790606584a94ef435692b56d0b8384f94b0b40c3e55a1dd0352c25e6c503d9f28aa464a445c254b435687b42cfb609191230b838611fd0f65bdc42616454f77d90b4ae4a15b333dd9693)
(br 148
(k 7 13 0x5390f2b14f2306f528878a8a584c2c24c6f29616f710b4386721c51a9e062b6120a585ab5ef250a78190b7b88f8a3284ad85a1c8aa4299a9c8097685bde864ac80a56a52066f14a29ca137c2eaec10ee24d0e0a553e16ad43deecb13543bcc5697e2854e2249957841ab4af17ea711a1772143cd2a19a8518f75095a8729c45abe464fcf742ca7379332663594f2142d4b07)
(k 6 11 0x3dc48ca534c548ac8452c0455d4390a02998a755d178a933287237bb04127178a8930938ba96022848fa2e87a95eecb0878fbcc14b2b4ce0214e2928ca9666a1266cb8a92332dee4cc99cd57707)))
(br 155
(br 81
(k 7 11 0x4051521e8ea028a9bca515e4f915918476130b19643c7cb5c54ba4c4fb47d4a890878a92342cfb9f95e32ca584ac48793f22caf8a92920f590fba4a52a5968adbcc43ab612c511515b098592f7d843a164765299c2419c8756c559693)
(k 7 10 0x9310e3053f0f0a14393e4999c2b52612249ab50e15b0b4fbdc32c41b053e11549b2cc15489f1967da4d5a1ecfb529fc3dd961c45d216f305d8a9eecb0fec15488085d99a16f332c3fb054a0c2f71423dd27a1a4c454ba529fc3b92d93a06c556a2c45523116a5a1891a7ca1295821ec8b1170b8388a91f44a7c21691a7d1258a8422c6744a9596af))
(k 7 11 0x60d2c60cfc41d5e17e8520c6753c8c418fe4594622c7ba0e5ea511556996146a73de5e930ee838ad7b848ab42857681b054e27e849dc60a9d07519bc285e62a596428a741d46f510f5088b568cb51845a84af32c53b0449e02a324e45ab64632c7cab52687))))))
(br 121
(br 93
(br 79
(k 7 9 0x989f24750780c9c838989f327478428acc7d830f1598fa032740d1441cba4c5828488fa5d0711f37b064212e9355449cc501262a688160c7e4eb904ee023048d2e63e9726707909250999ad82112c190c7c5160e60c064eff)
(br 88
(k 7 11 0x129848f587a3c3184ccc487be49643cf6c724e83850a24ee43d07113274784a50950b2d8e2aa47ec24291fa6c9d094ba041e51e24e8f3395749cfb23e2634593b4cee0ca4fe424fe132926689855d12b2cbe4e13f18a148990ae52e4840fa7b84ced1312f2763a4c41cfe479213d8c7498448a13dc852eff)
(k 7 12 0x43cd383a4e19d7e41c509a637c9d1e12c6f2052f2924e5f8498df291830f23e2147d47eca44a53214bae4938c119c5fc1caaa92286528f9129790bfc15b3792e47cb61e41cf90de6589f9becb319390722c2860e98cb45685f19c6f1cd2950cfe42c70971f260a8e8a425febd)))
(br 99
(br 88
(k 7 11 0x14725cfc7da8c52b2c1ae7e932624c5f2126798084ba4d413fe528b0f2a4929528671e66291c0c85947419476583cccd0b51cf70f12351926086919eca30d64ecd73d96a939f897285290934bae451e469945c842851653c8194347518cb28c4bc6950a2d4a4a52e4c47110626f279991d85d3465a7e19412e7e8d3d885994710e232ccb3752c952709)
(k 7 11 0x4b4b911ea90ea49c2c1ec7ca2d5a10b16e627b54b149891e0cb50c257e22c459d45a894cb436c257e93858cb0459a6924988b65c843d9261531d3e50b35cb60223d0310b0f644cd6859a65a12246c2e06a310b9690b0859ecd22172538afe12930de50a2d8aa5))
(br 105
(k 7 10 0x43a94ad242b90a35c9495289b5e93e25c44af433ad44852eb949c7c2e5460c18f8f93064f45112998c193bfd3f0108f1febf5284ee12ff4fb144383dc84874b84b9af2110a65a1d262933340425e931f1264b8cb2150f29408871474cc7943a6c99a4e8f92347dae09390a474943a8c9191f49a1211f3888d44a4e42975c81ae3b9ecad9f69390a3e972124cd1f90a7dfeb1)
(br 95
(k 7 12 0xe651cfc9fc0c1cccb4bc242265a818519849fa668984887819eb2aaa1e06a520ea39490313749a8d730b07fb043d8d649996534499c465b04e6a54b83ece6a551c0421737518a314a51ca61e216a528c3ba4e06c5)
(br 101
(k 7 13 0x972624bc9c2f44dd7b0f49d1e2950e1825cc3d3e1729f17293af52e0b94bc9d271f09f9b86715a609729f879292e6070b1724a434ae52e08f183294ba9456982126975ca7e4f010475f2a6cde1209390ae5161033141c425025c923266a547a2e4e0f2b91dc67212a38f6988a3cc52991929149536670952a3e0606740a7c2964e3b929338790c667a3a3e1eb1)
(k 6 9 0x23e85841ac653031720b645c064e9f17224e522e6022133714b296289f91fa09372e6624fe530313f5cc84a38a7a049394c2562a3))))))
(br 94
(br 101
(br 79
(k 6 10 0x22493a12b11620f2339332da25a62c5464250f11260c9c3cc55768f11243c174f3333f896c0499a4d2e22a85dd41be2a58a6546b9119455095d897c55a6ff)
(br 93
(k 5 8 0x849ee93a4c7322e2c69749a16810a3a98f63dc368fa3cc54f549a3c4c894a931522a60c2542ff)
(k 7 14 0xb93fc4d9470b08599cd31cd4a4cd420cf0334d1d43d1e40cd30cf0f4d891c3c8fa1d2e8905cc3c5cb4d36102b52952e3050b22e859ad47010fe4792e0e6a114a5099d0e42e1e1729b0e6a580bdc48e1e3fd23819ee20621da67f4d86f1a684923456028751ac48488ec266608358c542e602a325280a5e4e4050923e94a032709780ccc95a5f156989722b4911e6d1f28ac05ee93)))
(br 93
(k 7 12 0x10b24e9311742d8273142518a33062e115988d725cd33de52991ae2dc952614660a0f2985a041ee5b3d89916c7a884bd663254989324a1e60e60ccc448899291597b4d3e8f1198a87aa3e4a34c998c71583894a84a9a5ea723284a7d82ff)
(k 7 13 0x1ff0309381cbd070939489b8aa067d849a5251e128109f83ae616a30937b894a1703024d1f2981a6e4a0e67d87b42e069b60b5c1729b27e2a11543cacd727d1211533ae5263fd6224c40972b15189328cff1262d2939487b48e0221caf1ee99a7d128f928f728c4ccff44a7d8204b5470147a2e23d0e12eb17f9ac919ee0ed3)))
(br 88
(br 101
(br 127
(k 6 10 0x2032315e8334c418a569a469f0d352a4c83963498c72c2af9189f11f4fa950748da7210af31c8fb4d4b09121a3a3e91c0c2655e31d1640d1e20cad43857c8c97b4d3e08645d0d2715)
(br 99
(k 7 10 0x26681a3c2b4831470197a1c58d0921d470b043b1851e426f21d4628e99a1ca3a026f49c2b50137c551614d479ec12e8e4ce029291f406c28757c8c8097624af74193114238a9441c56561ee832627caee763dc9d91da6c261693)
(br 71
(k 7 12 0xbb12b48cce43d8c43a2eaf13e4989f24d1221c9f041994ce938a96320c8b10eaf5284650157a1c9f91c9c33a7618e2e2bd2591c3c49c8791c0c5189321e7628d2b09393c7493aee5e14715127338bc24418832565da027b97857aa6638b897915a3a0c338ff0110a1845f5aaed26f7)
(br 92
(k 6 9 0x246af087999318188b2be462028769a6c698d34390745485c2485a470f37a8c9992743e4622a84a8d0f37a7c455764243f9e6660fefb939330ad8a9fdee49c872421f52f8a9fda693)
(br 64
(k 7 11 0x24c69a7e6249603691a649ca42176998843c8e9234ca548e53030d34d86f5195e0f942891d255b454fc3c20ca15790b1a7174d85dcc494a8af949bdc9a8f9a4a621064fcc64a55499a7c27e671da6819c3394c5ba6a244955e47d46a523af913e1469f2ee4b31a984d9470b0f93fa4c52a1e5309)
(k 6 9 0x91abc106495292351d46871278487c9fdee21da6932460a641a1d4a15a875184ccb0c864652abc84a8d3e0ad27e12a307f56bdd2737))))))
(br 131
(k 6 10 0xdf0b1213dc5c98f0b3d933087a66799aae48aa1e814f91329222caf90ccdfebb1fe428358f7231213dbfd5ed3)
(br 146
(k 6 11 0x57c0c81a6c81a8c0c5959ae7b42d26207232068794d43cad84a470b51b1c35ed21ee1242c9394849d6942526891ee7b478859ec3da4d8e2429923dfebb1234389f2edfed3)
(br 151
(br 105
(k 6 9 0x49a3e8107b24daeb90de438bb35cf61f52647c6ba4c4546ba3f2144aec8aa429f7fa643de9235c6ba3e9f8489394837a5c6b9ec24e84a147d9c52e935c83da5c9f12e6ba4dfead)
(k 7 12 0x7dbdc849097da8c3dc41c0d261093dc0c80c2d46c7042a7d0bb18819ec9392e7da4e7e0aa26a044f8f6268ca8911a3e91e32849995722347d63d34378f6858493340c48527378934bae44b9150d749c851244d3eff07b3e9060fa93b2b1cab8935c89320d8ef74c8ff1fe9324e505298a85ca4cff90d9420d033d8b92aeb4ca4a4a534549bdd5abb))
(k 5 7 0x40cf7206919097da8c8586f25d7245d1e49d15b2823e6a42e52a2a4deebb)))))
(br 82
(br 127
(k 6 8 0x97cac7b22c63bec40c35abe2a3ed252b52612641d5e819ec24e5efb62b4c6998e2bc69a4e3e13ed32d44fabc6998e938a83ed1263c846096a0d6835789363c9e02cb)
(k 7 11 0x7d946ad146c118242d46bf0a34989328e1683b1c62862cec7ba158221462abe0ed315709731d271f15e63c2e1240444a5263c2e1e14693146bf3042ae9321e2e859cc60a3c91a1642d26c78a84065e870c6398af1bc87a2c5c15e81418e70b0e64dd6a6387356a4deecb))
(k 7 11 0x2e45cc2c89a0e226816086096c9318333479152448911f8aa644cd0b9695e17493cd5eb070ea1d5222774344d1f4091f4051ac15caec478812564667691a3d82d3085c2442e6f0f40869aed1e1271f42c5d891cb60255e170f0979a90b37933498b0a247591c5572cb)))))))
(br 96
(br 94
(br 132
(br 93
(k 7 12 0x42c9999e5b9432de1644427c6f8b88d5bd0cf3a29cc5185b2356e1ae5b9785789b46adcf31ee2dc34cdf174dcbe8a14717146cfa98830d741d2c41d4e16812c2928cf0d27b1be521ccaf16f33a291725699b3c88a669f2868187399adcb64f499a25ea1ec732bd331025ba0e168f06f48873a28a72448fd16be5792599bfc1cd1a4883fb0c519cc5ba450624a1fd4543e86890b716e832ea455eab)
(br 103
(k 7 9 0x35e5e9713344d2e42d337ba6c5393e7f93311303478859f6ad2167da7ce6c308325d4a19c7f25d421ee9b0d297568974fb2c1cd2e10620a66979b91949dfef30a120c6b2168f4893e25c8d10ea114b85a3d5a4dde6a3)
(br 83
(k 6 9 0x10321eab10b40a8c95a6685bcc42cff819e6d725685850cac50b5c95d14e652c7acad0b4785b7f82b4f336c0c36c3d56c3)
(br 68
(k 7 13 0x8712e4cd0e4cc7313381a1e8f61a84479333dd42879e66186f21da623cff1e6a16ba6c44c46a5f03206338e70b4d9e6b71963dd33618d347892b4dfe9f12287839ade1616f0b41aac85841addf60ba30c2d5620c50d3e87aad86af)
(k 6 9 0x21c1ce6e296521438ba9556c335c698c31868f196ab418c32ad5f1514610f296188713e951865b9ae8d398a31a66ba6d0230c4da6647b4c878c356b2cfe34c911869f1a661b5cd6f7)))))
(br 138
(br 148
(k 7 10 0x678aab0cfe830a3678c33fab50f21e3fb5c2ad86176ab898fb30cbb2ae4e2acbb142c37fa441f77956845216aa197074acfb33855ab461aec65887618c35dd568745266a58c320c61c3c619a6d7b783f9872b35c6b986bba185d946cf1335d9a6ff0e635d070b14e5284d50b0ccf31)
(k 7 11 0x35c3ee2f4513635cc3478d730cb73990755899aecd77fcc42945dcc50234c50a1ec31a629c7f618aba6cc35dcc51e40416d77317fa642ad4e0de40d4cab3fd7642c30e4e8f3fc81678519a7311965dc9c5da0424576ff978699027f9566b1febb83c6449d9e32cfe55d43a2843a6ec30d6699f65dc9d1e28c659fcbb2bd56f9))
(br 123
(k 7 11 0x4f444d0519127b492735d124f5f248d351969192369c960235c69bd4659a62eccb80cd47a9af3da9a3c4659626cfb1f701618c36bcdc659a6578cb2ee4e5d4359967dc04bb14b3ecad43cbbac995860ceabc0c40d9e50e16bb10e3f8a739b0c618c352b4daf2904a4f93099ea5146f5658a322e9b27da61f6a1abc22622f55d89f43cbb14b32cfb5686b3ed3e5d9cd8745)
(br 129
(br 148
(k 7 10 0xc333cac6195f0f07b2630b5ba44d70ce29513418676190f55c36b0daea71ae12ea56585095a670dad715a8729d86216912b546cf1575651226ca13487fda4a1cb48a30cff276a1b5cb614341b5e16bb)
(k 7 11 0x1411693c8ff4ccc455cf4559ff190ff98a7a42c88a628f3fd3223ca38f2abac86195eab3fe32bb2468881a67a8fac8d7494ff8cb3c23c7a913a3aad7630cd73d616244f5048a3c7361957598fa220c313361a3d4223d3626d6e2dcbb42d572d0a7a99fe16f0b55da66289))
(br 135
(k 7 12 0xa59491ec3186ab0f9558d794c2c6b9e626d9624e9f6985790a8f6183f90ec318657d2ca191e8fc9c9755a244a5467994b42c2165685a3d862962db0d56a719644aa68590b13e3789f88bd41a661a25eb454789f13d4f8c32bcf534d649ea5af90914c54520f596188fd655e23f414c4479254d527a1a63692221b663457aa25562bc6badc9aa2237b0c6bc2e52bb)
(k 6 8 0x1fe9f24eab1ae1fe9f11e8faac30d4616a891f291559ae4f010ff4b91e1127aa3d56515330ee4491e914f92911e9f08961aae5abb))))))
(br 86
(br 103
(br 132
(br 101
(k 5 8 0x4bcdc9388325e561f29799d544d8a343852c0d334bc7c4cd2efb0fe4187f9d50ea1)
(br 129
(k 6 11 0xda41bdc739f867a3ca4a3ac32d2564567e252f317641c9667551467f8fb638519070b2ec99bed1e49c47cb5574d2162a6a3408975c88d146811a43996a754789718693a3d573d)
(k 7 11 0x26cab08f4bd8ec328abb252a30bb31e52f3063a6d422865618651a86161467f98ea179d5c142c395894a84c535e2618639b1cbb083348929a58a50a8e164545dcbdf610e419a481252f90972ee522a49763a85e72d15608d23ce6c76187312f335d8bb102438ab3dc4c9e8a936c2d471f08328586256830da18f374bd06c37d843ca4b9146ab186c78981ed2e4f9d42edfe63a85e711)))
(br 129
(k 6 9 0x2a42ee5ab91567f9470eb4f0ab3ad0d732127e99851cfe9a2acb99ec6428cbba1a8e9f86f20c41b2c9e869a1aae4e18e832ae2632cbb091a1aadff29)
(br 123
(k 6 8 0x6bbec44572445aebb1ae0f643ca441936c75089b0da514c741bee22c304a494d16867d9cd8626c99a5d72cb)
(k 7 12 0x39c1d0b3ec7fbcc445f64cc738f87549c850eaa950b0c7f98630c5d99661bfe4230e223ec4bb2c4ce3e41c4bccd97211961d5f632e4661c457224f3314aa110e5c9fe2668720e4ecb8c80fb4198b6134cb47d987112661468725e8625df6cb0f6618831ed2230d4a22693a0c85936619968734a865232cc3146d705cccd772718e8fc4df315))))
(br 97
(br 93
(k 7 14 0x84ab26f0d749cd223e579423492eb214269888abc2d1f49cde2bc46c7c3a94347ca134cd46f0d241d1b11a29cc84909514d24450f40c9484b99c248a11a348df0985a3c4183686d3491d1e23e2e40d093b8915387783aac28290c7c3fcb4ba0d723cd22ecb51f9a86bcb4acabe4bd437bc7cde23c47c1e22b91338189aa67630fe406674d8a94523f33849110a68bc7caf156a72567db5e42ff)
(br 83
(k 7 11 0x1a669256426166f1a6a50ffa192b42d1eaf21e1ec5ca8a9b7ba2a23d0627a6ba148f698791b5571118e484750f62dc3d721ec9ba29fe49cf71730f3781bd729b698a5c3d2724e10c5b879b5571f11e0de738585c8df4b2d89523cf631c37bfd3624436a3d5703)
(br 63
(k 7 12 0x6bca41535963c841172db789e8439af4b94cb4e6194b931d522e48f42c248f8b91a4a99093745c5caa61e1970f93c048f84dc7e662161647c1bce65cd0d96514a6ab32124297c4497a23297dbdc1d6124d5f29491f32cff34e66444cb222fb10a88a3d060d28f1e422e12949955f15)
(k 7 11 0xaf11a216167da7c2347b63a6c514c77d9428321e11f3357831e9b1513e1cd1e43d163e10b0f0c75484790e6d398ab9cc8f42c248784251e43a858e1cc8f29aabb1d5f150d7459092e50e4251f03858a298e830e63ed06952163d9961ccc750a1c859457da7dee75))))
(br 85
(k 7 11 0x23ec7172d310963c2c2e5a618f0985889a1665973078a9fc1a622818918f83ce0683d549da3c4f88f36c7da6a722a1a5fe2068a86996ca4f95283cd03aaa6b6f1164b90e42cf339d643290b52879aae8d21cd32d84869038cb46994a945287723cd30969b143b94e103479074b9a5fe20c8f45c9723e50e06a714307488468d2972068f28647c1d72bb)
(k 7 10 0x7dc54f728c49d8af32122e4fecb133315fed30f340d1640cf74d8c55183f94e9b28c8089722d4e12d46a8c84a5a8b62bcd8e3dc47c4dca4d24fa9c0f6ff848a728cff94b15a626663a1e7b8af859d596a5))))
(br 70
(br 123
(k 7 12 0x9db4c404c2cb0732e57669a7c47d0351852d5781cc445d774513130b1d360fba2a6c8f1cc7d94753606c78484d215035cadc35d763ecbb508a31194a5ae5caee060a39484a4ce8395a02a514380976b965b3c5b8d7519762a4859f665a8e6e3ecd72ec1f6d751888bed3f3714228e021acfb4f9774539854a1c48cd67d976242a2bee229f202879769b5c903232a143c51b5d8ec3)
(br 129
(br 103
(br 148
(k 6 10 0x7fa2cc314228e639ad461b5569122628cab84851c4d2752a0c939727f8ff61aec216a52ded212ecb2ee4e285314f61250c35d75fef31765285b2ec174b7204f61031f44d232dd2d46d7)
(k 7 10 0x8f2eaab31c63855b14f22ad136903db1cff99aa479ae4618c363898a24a97f825cd2acccd73212629f879b1e664fd33ae8c71fe619ae52cfc5a90731a6849d06ab2e67b191479095351e624cc7f9573f9282ee4b532b20e66b9234b5bd865a28c419ae5da3c51d06ab1259fa66ff106c7a6851a3cb90735baae7b09))
(br 93
(k 6 8 0x1fe5c8b93b84cd12a128d1ec311e2e4ff4b9470daabb0ceeab262848835591326cc335e5247d330f6479ae4dd35feb7)
(k 7 12 0x878ff79aac438ff79887879aec31ae1ecab25a33a6e624cd7235e12b71725592b43d694a419d3639c24b95b85ca1c671e6b76181cd36b7172c36b854b0c5c9ae1728b1328f61adc197234398e09e2dc256eab3ac2c12979afcc7528458e73b44cff045a66621cc8b296a394b5c20d8e216a339c256e28ec7106b7039ca5e6ff10f31c3b96e4dd8ef3948f384a9556c5)))
(br 135
(br 93
(k 6 8 0xee50936f308f4d9aeb710b47b0c0ee37a7de623e88a7d86b91062dd4223c839dd721429f23d86ab)
(k 7 11 0x146b7132ab156a58ab9382dae4ab54b0c658d3172cb47d5623c4484d9a451b2d1e47d56610cb3fa3ea961c04a19e6428ab509092e56e2e596639ae15996cdc42a3c48ca1d650eab15732cfeb931d870b16e2dc52a2d8e2130b23c52d2d79a16c75189f11663a95a647c94cb42793d14734edea9cb4c24bc24969f20ef3d84a9556c5))
(br 132
(br 93
(k 7 12 0x47cee2f4523eb93ccff09f11ea120c7fcce4e50d352e48f3fd118b9aec30e64797244d0620492a3ca3bee661027fcce3e23c45e66ff50b3c284fe8b92e2432745d473b8a6a432745d061cd8aab1334d94530d3347847e6745133a2d8ce60c5b19cd5630cf311fa6ccdfeb7)
(br 103
(k 7 10 0x8b0a950b1c18f2b968c728e3e256c750ccc2054628d564ad8f131864b4a19988fa7d4663c2c4b84b96f4d9998efb25235c6b93851cdcff2de93835a8d52c75084590b51cdc295f6731f6810a52dd8a50b1e5af3)
(k 7 9 0xa32acd30b73fd3e28daec31865b89b972c399879b0cb7518f32acc31567563c2c798f33fda62524ec34a2e5af3638f33fc3cd46d734d3e28c519294b5e6c75b839adc41b1c1cc694fb4c31d2788850a8ec70c2b796bcd56c5)))
(br 105
(k 7 10 0x146c30f33baac4f911618889ad1f5588f2e4ab32e7b0113e1a4f952834bfca555b1461899b0c914f89723c369dd56bb1e64f82acd6cb172618799dc9d8f37fa5d571f80852aad8a11f4fbfcb908fa7dfe5cb0c4f88fae52e20eb93baad772113e799ae35cb91522a572c302450f2735a3eab8086ba76a531cab6287ca7c0c3594451e5cb0c27c8f1dd8623d075caad772d)
(k 5 9 0x3ccc305bc7c55a85867512b859f60eb5512d559522a5432b618a94b454a85e6cf156c5))))))
(br 150
(br 98
(br 85
(k 7 11 0x2644445497681da4879772917759578a92ec63c0c91a3e8095741cc7a3b4dea10b21747418d38795951de66d849a48190331e56808c77995910729116478f43b906479b4d218e69cad0143ea61a72b1a70fa08af10679c0c43c3c43b1e16a5)
(k 7 11 0x9bb5cbf2ec698831ed2f42d7ea521e6ba7c2688b4bc7b1170b52b1c097a2d4b0935df614ac7799090c7798c7819a43490345a948484791755d3741c24459066952c2d46cf1095d8a55641470b39c266e35c2164d4ca45091033d8a340c425e67385a965212244d4b292269901ccdf0b52c258eb7))
(br 82
(br 103
(k 7 10 0x12f42c22cd2142694890ac313119661c0572216d794c54639525c861bcc85b5e53031166593630c9f18692cac26df650bce6610354e1661cac45942f33687d8799cccb2a65bc0e160e6939b586146471dc671e697348e50709)
(k 7 11 0x99ae4859e61bd86c70b94a4f95590f2445ca7c8335d863cc2e62a20ce6c3808f32ac4c4732b29f9bb0cd70c335e2a39b1e160c331e564dcc331de709156619af0f15643d870136929083619a6731ae619a6b91a645501619e6c710618e93b0e022bcc785aacba7f))
(br 90
(k 6 9 0x3ccd3112b70489e6c7405153f90b44aac6389f7d84fc2463bcd03459963d434879a24e70935d46112f52e434883a16832ea4556cf)
(br 74
(br 103
(k 5 7 0x30c35e5230cd77c907263335cc546395244cc30a59ed46d79497303)
(k 7 10 0xc72ec454fe8585cc55966990179881102f922a3090f2e90f45502b95da7c2e8c7378639762a2bc73266858d34cae5122644cabca90654c88faae83b4cbab98084c8ba731328f1114f8ba4cae576c3061c55722070b122579036b9872908fa5d3620d5e8114630c81a1e8b28d3217f032eae51230cd72444d8f942d4557a0436a3d76b7))
(k 5 7 0x8f5da7c2e4c7859355db0c40d0f85a025dadc1070b5b98e5093ecf)))))
(br 54
(br 174
(br 82
(br 123
(k 6 8 0x32c19ecb2dce63ec3e5193ab2d1e831f61ea9b11947b2d9f2b0c31f6a39491e4951918669ca58ed7)
(br 129
(k 7 12 0xb71868f252c716e63aac5f5567f855c7c8cc2d8e25f4710b30eb23397f2b1428fbcc91b5e52a7092cfd2f0aba9cf6128c8691e66bb0c4ae126bc2e52cf047aac97c844ae1725848419172f18e5b9e66b9ec4ede66bc2e52c5)
(k 6 9 0x25269252c31eaf91f2c508f9a65262c8418f2b618ab256c369894b4cc7798fb1ead3252f362863cac41916f319679cbc4a5e622cc795b0d9e1ea65a8ca3abc4ac51d1e4a276f394b1e1709)))
(br 85
(k 5 10 0x40521044b3cd23d61703094a24d2908890d329818449a419e85cac92d1cd283152753ce12c5)
(k 7 10 0x1af2914eff31c539522d54611351c247abdc4a94e50c0cf62a43fcc781a9ceacf063becf31633998f0b849093d420d5efb10b7aaedee2ec7aa127fcbc29c752ed2a1430912329629ec4a50623cc7849417a9374a5af0b81adc2254253932485521ff211329484ca3cc713329acc0c246f580bdc7f98e14ef32887f98ea71fe42d8ea93ac252ac3)))
(br 158
(br 85
(k 6 8 0xcb3d442ca752852abcf562c3c85885986a75290b4a58b0319e21e79d2c959e7038588f1fc3ce06a70c39390b81b3d4a1a4a914e3b91e43a958b09)
(br 71
(k 6 9 0x14b1bdeecb1ea65b4c3ddf63dd7629c94c2c7aaec85c2606b728a24f2981808641cad4acb15342d4b0384b3c5387921ef926453c252a10b398cf65c2493a1e819bc35b4d4ac3)
(k 7 9 0x8490981adc8193635d46cf0a3678cf658f310b0b32e1e146fb13641b2dee1ea65be5a63dd3754e06a50cf30c799576bc2e062067da16a50c31f2cb52d15ee32c5fbcc3cc6b98b3785adc35e16659e67db3c4a8d3216959f68352b0e1273)))
(k 7 11 0xab11f61956a72ec3ccbb55b14295fe315572114a888c518e7fc7d0b98835d4b0b8c88cc2c5b98655aec8cb3c3494ac5b488fa1689216a531430ca5539766798aff90c0c137033ec10a81a6df72b1457aaed6e26c4d996a5678a29cc52a02c761bdc5b98679861b5e3e0eaab15663bcc81986d78588189b7dadcd77b8a72067d8a1798a728daeb515625f474192f79a959f09)))
(br 158
(br 46
(br 85
(k 6 10 0x6794f0314f0f2065387da2ca3217036788357c2447cfe16f03146cb4187f57c5433e0629c7db3e1257ad42bcf58787b2530b0a352d7606222a5222af8a885916a50a334d0e2869f57a2612c5)
(br 92
(k 7 11 0x16e4f8b7176f3878b733e06bf34c1fccb87a0629da6a506796ebf16e062dcc31874314ef387a148199eb513261867b2cd323e91a66c37b853b0cb733e075d14e2fd3610e37b0c5fadd2a32c8534d4a33d6b09)
(k 7 10 0x85a946796e18ab79d8cf2ddaf0319f271e62959e5bc246286bd5dee30cd78a84f96e830d761bdc619fc1f6835287da7d6acf16e16e832fc5fa55e6c584cdc87a063cd3e22aa30a310b519e69f84ad59e18a429e70f18b034544190a5ac256e81)))
(br 82
(br 85
(k 5 6 0x915399f0313153c3c5391f3f8cb418809ad5f15)
(k 7 10 0x22a2de070b20640de63d4f369a9c698976588328d6ef7103458d751822d3e979988b25e4fa5c6590b54e06a341b3c42e12444cb8a851c2c67986cb7b85bc2e0632c7ba06cf7d8c33ed5e51432e3e7dcde66730d38aa0620669a6c80b2dee13665bdca787851bdc518ff15216538c332e2b0f4c87b99e3dc4fb3d96971361ede633d96bf0a7618c379b4e66b9))
(k 7 13 0x3fa665184a7c84a045b8c321eb74cae42bd864f85d83e68b0f1770979a7c53915244f535d46cf0f743d03515374d841c0dae3ec41c2cbb57add02102bb14387a2acb17687bcc379334fb0c47c9f99b3c47e1e7ba0642d5e40c81cc46b18679c7e66b71963ccbb5f8f369a65729517229c9f20665ae59e425035b8579a556b5)))
(br 98
(k 5 7 0x1fe9f2822d53eab0a39b8a563bdc52a6303085952a56384fb4dff210cf6b8ab08355a654b15)
(br 82
(k 7 11 0x10318655b1c84972242c33cd8f331721845798e758487581c2c49c509ea8f997338488b20e06cf0c332cfb39885184659d5724acd763bdc428cb30def0107f2ad069583fb0e02445015492735c28d06ab1a68195eff31e3207f9987dccdfe9f19e3f9371972755a0e1315)
(k 7 12 0x8fc0c5cbdc26c9f849fc1fec3a0a6227e133319e5bb1c5c8c71ee7f98ef5088b0deeb9ae93131c5b861bdcde30da6b99085c9febb0896b8c7858a1b5dee99899bfd76c3061bdd727f98eb78488cbfc518ff31d6e27cd7266ff31d87098aa547b8ff698a7136f75b881c2d155586ba2c5ca7cf51f25ca559eb5)))))))))
(br 132
(br 121
(br 93
(br 103
(k 7 9 0x1290b52b52eb91729498f470b98992d49521a493d4963b3f0912fcee06b5aae5294b8b52345aa5d8f2f0472fcfba38b91729b3fd2e26c7311a5563aff5b89715a50bed8f3306fa3a96aaa9a9e93f11e3792f3d8e87a97a65d2c9ea5e6727)
(br 75
(k 6 10 0x1134bc87a5e8f2e4ff11396a5f4904091e7fd8e5e9f8ff93c74284fa2151a32d5a2b63b29162648755b84fa449b4085ba14ad9482d4fb4d2b58e24c428fac9127a6a7d72525ff33)
(br 124
(k 6 9 0xa29729491333d1c89a5e4a61e43e66a721e89a66214ad1ea8d94adc8e93b6283d8e7251751a25e99d253b4b55ac70b9a68c72e68e28d1d18aab2e67a2345d214b0ab65327)
(br 68
(k 7 10 0xa69f43fe4abd1723e8a15e8c5559dc28cbd24ab0aad8a51c5eb1662194d33fe9b2710a5a89b2e44ab0caba6a3a5249d9427aa235b172559337fd351a3fc792155b5ea9c42e9642e8e9988d4a4ab8788ea668f1ccab3fe9a2668ed1437ca446bfc39a168eaae7eb7)
(k 6 9 0xb92c676898519f4b91ccff33d1c26687b0d1a2ad455e8a2a548d186851257fcce9aa701365b0fa388d24a5fd366629ab19d8951564951158a34ad3167ec7)))))
(br 99
(br 103
(k 7 12 0x10b12751ac499a6a40d6e1ec48a4c8b5c8f540c534fa81142ff12e81add625243da174d2172554a3430e564ac6f25d161bc5192d39cde1614288a2df6a50859473fcd28d53845c7445a354a4748d1f56228c8ea4d52c507d4b89fa66977d84b4d2468c55963b2b49841a6f4d1cc2936595a5d16b50d21294ba84aac0cfa23ca1618872068f206a326e7385861c4461cb5f644462cb4a494f95c0cf6ad)
(br 98
(br 82
(k 7 10 0x4b56123b5525a8ed249f8a99d8a949e66116618591c1b55a1429da072912b4ee8e26f034ee1725ae82a4fe45cec4ee17498e9740f75b1272b13b92ab661ae81dd5a8b2ae4e818a323aab24a96a3a9354d3c22e5a26681c952d3d8fb24b2b25a92ccc36ca55b469277c85767e1be77292762846f2ae8f25858adcfd3b266586b7372769fc2e3a73)
(k 6 8 0xe70b10e49526b125a1ce52ab11a85839c0d0b5b963310732a67e11154cfd627b11a24a8ea84c211a5092737216b7398932ae4ef9))
(br 133
(br 82
(k 7 11 0xa32441d4932e9b4cb1ea2ac8b509266592f4dd3f4ec8ca4a8ea925d25e9ba76cbae9845255d24b4d26e9f8b71be771d309375549f93f4ecdb5d94892d34ad1b455e6e24e7e2dc6f9dc74ea730e251d319289332c24cde559d45fac69aa928e1d4b1a49472ac97afc8ccde9b03)
(k 6 11 0x75559629509358a3418562ad26e5881634d4a858d351b03073a6aa6621565b8baa12c4ad29a56aa42b63a2b652739f9b4067508e22ea34c216a56c942ad1a56ca4e6f9))
(br 88
(k 7 11 0x15b3b0f94695a8324a56c7423438a94ad9d92556d579f8ae953250874694b1124eada79b41f55a25e939f57b24e6da68a51f47c94a4ed5d2a5033da34459033d9273eab69e06b3ec8b5292549cdb4d5ad1c468196a5aac963a32cb547436c941b4b5459f608b36a959727a68294c24ba843dc0c52b2d5b33)
(k 6 10 0x2acda950e67c86b4b89755a34234f93693b4fd2513b1cd6f49ec292cde3aa515a61856a3a7524a5694d8e9854a1568d2b413b38d74da2b73b8ea9652a7)))))
(br 105
(br 98
(k 6 11 0xa3cac9887aa94f99ec9c3e54e5695221d6251d270f540c8b368f548a9c478e68752ca42a6624cd2721d4aff2ae224a5a3a1e51ca39b45390ea5047af4939ebe64eab)
(br 88
(k 7 12 0x12f28f2b0a721d0a4bccc978d721ca725e569384695aa71e493a8c51a168e18424d4e43c9c2b57a970978ca4e8599ae41b64e4c68eab1ae4b88725e761ac9393842cc68e4948ed6c92cc666ff04ba963a3fc9308e359f6a536849c9436913112151a25d5b29)
(k 7 12 0x13b4bafc2963ab907332d2ead15a30d1e1268d1271d5c8852d4c9256730a55a94b10b2b61a3c7c94912f30cf942ccd1d52ae42d4499b64e87aae7a2b4a512b3690abf32455e56998428daa5a5b0e52a7)))
(br 90
(br 103
(k 7 10 0x2671912ea5c4c215162154614b95c452e0fa6bcf64f3708ebee6623afb0c551c2e6e7325e35e5642c6b8d74bcae7e21c739993f233334bd2b8189ed654d1254b6969592b52ccb9ed864e8f2564fdf60898e9f29765893d3449e9a8d24f3d0a565c7516b907f4989712e932d8a5841c867e977d89ec9d962674d14f3d03ea4eca1f6068d07d9eac45366640ccb9ec7516ff)
(br 98
(k 4 5 0x39adc6baac1cd6e24ed755a2424ab739956f9)
(k 7 12 0x2e4ff29a215f2b72068e9035292b0b9819ad7e156976bcf41f68a4754d32d1e7f85fd1440ca39b8d7479574da38a51f4bf32c5f9967d8a36bcdc8786316e064b99625dae8f0cb45a4e26c8b32c5b818b735d2eff0d73692eab9eac445a0621cbf5187a94d42a2ca6c0ccb35d1e32c7c996930a55b8a5659d42068ed356e893988727a3e526294ea28c92a9a7324a137399669b0344adcd7558cb35d730b)))
(k 7 9 0x5358632c8f11a8ebfd6333047526b79f85ba3663290892fc44ade7e2b32d0ce4fd6f1d5287317e6199455e6e4396eaba6c2c529564c442cee3f87755cfd86c5266256b7478939866524a7394846a2ccb0bf2dcc5b2cadfe2349492e4a4752dab572cf)))))
(br 101
(br 86
(br 103
(k 6 8 0x40a845186f2e5364dc732e5261d4b90f6348ea734baa43dc5c8e733498875183a964690de49ae4348593a9cd2eb51464ac5cccd264b87b92f2b16e4bccd36bb)
(br 138
(k 6 12 0x45b0c5c98eb712f5b8af618b50652e6661ceaeaf10ec7859d43e4d3142c7558af116a9619fc25d460e6b75a8ff45d2f69a4c3fc99b1d6ebb1a620c7fa2ca6a1d8eb1)
(k 7 11 0xd331c40849b24e6266b763bdc3fcc75baec558bd535722dcbd3987394849d4cb90f643926bd2523a972b77b976972ae0db031cd8e0e64ad1f49d2f94a5d261fe85116c75892f0971bcc2a318630cc2af0c2c77ba941d4e60eb0b5a8b16388518630ceaaf2d45ca529731dee26cbd2969993363add76f9)))
(br 94
(br 93
(k 6 11 0x33c88a5d021462edd44996e24cb71be5e851624fc451e7d0b74b9534cd9e19e8106f44ad434cee33a151e9b1ee858a2ac26f8b99e514a15b9cc9396e49e2a26d9eff)
(k 7 14 0x42c678559fc932c4cf9390b2c48a9fc47b3e06093678a51129b2ca3dee16e55a2439a4ccf4b94520649d2623c81a259f6107367c963a12e933dc4788f2052ecf6485587385a2455ac61eb5055cad0e45cab43c7f8ab3fe3e9f4491749c3e8c95c8e69725642ca445e3a1f5270871cea71795c552628c9322e9b21c889157fa7d6222a7ca4c3e5268f43c1729725e8f52b25eed3))
(br 90
(br 142
(k 7 12 0xf925c22e498de975596e890a69cd032068924d4b0b16ebb27a296b67c9271265b9f240d2752a3cab31e9ab111229a7d4987131cff5889726ec712e69c5c3ac9d562563fe862265f030ba31c859ce9b335bc544ad2f5d849cf64e25697adc9ea5e58d571574f95a5c3fe7b2781893a944de9a929cc0fa9722d4a5345d49ae666cf)
(br 100
(k 7 9 0x23dee85cc4cf04d24dee25d7617649be4a58584b9359f2d12e698975d8529f28f12e45df2b97b897c0c25d721d51f3367847df267a3cab58d34559271cd2611ef706b479270b06747ac54a2dcbb2a697a4d2e0e66d14a4ba0c21d1e5c92539ccd9f3d)
(k 7 14 0x1fe85a244ba7a93034d263f8eb533e62a40cc785aac85847bdd0b4490b25c31e17150e6f949adc3fc4395eab11721a3e7ab10ff4290b12f53968972247f9568314a559261a52e7d0ea1627d21658a95068f9eb3c5596e112b707344aae162948f0daab58c3c0de8f31cff3e8c73fc7322a4b9f56e27aff1cc4bae42e65e2e47349cffa69f59ebb)))
(br 82
(br 99
(k 6 10 0x3dc22cdab110b454da934b485c3c255035592516e23e174d58854cac24aa925e771f45492a5f3313b37c2d271d)
(br 105
(k 6 9 0x47c5f88bbe45348599b241f52f1d5ca4c5f845cbd92f722e45d274f89ed4d0e4765221d721b4648db3d475feb1)
(k 7 12 0x42cc30672de3a19c44ade1627aff085d363a8f58864a2c1bcab8ea3ca6a5e1c63a976789eccc6d1870f29a3991ec97baa423b1754e6628487aae3e3247f9ac49cd729206518db15286618c9819471f11e8e82dd17419b48f0c221cda65a6ccd621473708aa3b4d9bcccb4937aec3c2dce623d922dc47a14a9418478ee6d2246155d5e1622e85aa68316e8587361c3c23e2e8588b61b25eeaf)))
(br 74
(br 93
(k 6 9 0x8f2e43b9727f8ff444fa8e88f10ab90f6c7a6ac413f177c89f4bb240f92dd153612e7cd155e22aaf479157f93b5358eb7)
(k 7 12 0x1d5861fe67475621d4b15b8a6ac592172b7262a6b25eea919224d561b43fe7a854945c9574d58b4c2163e47c7f96efb8e8b74b88fa16ab21e95b0c8fa169f18649666b77c91142cff26e7fa2226e5d446568eb0c4442ed5ceaab2160ab55d070b95820e17571722ecce3ab71567fa7e2aaf0da45526534f72628aa4d6e5351d11da69b562c7))
(k 5 7 0x15ec933c2dcc936aa49395eb103dbdd0b648f933c2155e5dcf4266bb8b8cf93d35627d))))))
(br 91
(br 93
(br 166
(br 127
(k 5 7 0x4bc97c0d3b11aa4a4a7d84a91a7b136cf224bb33)
(k 7 11 0x4c48ccec4f8595ac4c4695a42a6c476868f95aaf11f999cc4692a137035a8fb25e8fc0c8f91798cce8a8f0449f28aabd2a1ecd70ea7356844d1fa29843d96cd7152309cd1a1645d16d1d19f0b45489a16d727e226de735aaac408ea4a89fa7641897999851a1e4754556a4cd8613b46c2d333984be0685a2644e66cf07385a662b441aa6767b22699c54fac7))
(br 136
(k 7 13 0x950e68d2f440cb687913519f43fc49b5caf30c3e95a509ce562ca30dee5b81a273f2967a8abb1839ad4f54848b9fa245a95a2057a5896357d1a2f4ad5793d44c89ca4ab02dd8d2681bfcfa972c616c9ea872f8185e95a811e455ad4c795c5435e56898949f5622b4d716a479f65ecf)
(br 146
(k 7 12 0x23d8a792143aaa4639563b91e911ea255928b129878612a45692a812d98e2b489a06ab488f413b51d5663cb51a15691266735ecc4468911cd7a3d4559fe3d9fa245a8f52970b4ce525589fa8f134cd8ef929627e595494f6c693959491ff3f0b59fb5e062acc7898ff1fe63a6c7f9ce66cf)
(br 151
(k 7 12 0x9b35c16c832e969584837ba446797a568bd14e4192b6112a53a148aab52211a5ed84852b5374515a4292299840d36b517a58d066190b11d379076317a2e96e0691b0895214bd0f6ad103379923dcb67d05b8194999a6cc3a2a3c4f5339f885448aec0d33031906919ed8d2e107454cd4b8abfc23a952d4489135aa36c22c34719e7cd24ba23f4519e7cd255ac7)
(br 85
(k 6 11 0xf67d252bd08aa540b639d8e2ab58e8b52444f63e949158e9257a2447346d848e848da6161ae2be173f3d90b475298a9741e4914b91d42e2a1cdf2ad)
(k 7 12 0x44d3b2b48e95a7d06718c5b8aabc2d444af4921f3174ed0a4555a7311d3e8f95e91547d3b0f95ec5d0a3dcb4a5d155681f23d96ebf2b1314b5230b1867c92e2f663170af9e92f1f04bd8e2b1db0a3c095b0af49242c7b122f912a5ec54ba4f47ca2b2d23457af50a4ad1f161564e70b05d8582ea3d692dc54398aac2d22f925d5b29))))))
(br 99
(br 133
(k 7 10 0x12d575471035765656d244695551cda25f491573b26347528308e7477c855d259f2509326c73368fb2acf64ce2a0e64d9ec39b3c40cf68aa544de2a67ad45198681a963a0f6185370304db3cc23a9cc96a5e99c555b4d)
(k 7 11 0xf68312a469066b26c36a6214aa958911294ad8acac4b92b2a4975898a12e9b2ad9e20d2b2b456d362b130831152d9d5362344451b310f67bd345ac55264cd254c51f1928ecec4c51549cad6207d2462b2b2633b2762368eab6288d2b45a91b2b28eab67c0c9da3e2968e4558a4edee6794747c51ccc9da66f726e162a51068d99b3e9afb))
(br 87
(br 133
(br 166
(k 6 10 0x35c40c4a985064994655c8920641926b547845481a9506752665196a8e9ae8939cdc8a95ab90ba0ba896b849a275714b210b6295152ead4eaab)
(k 7 11 0x1372e49b9062c2ac9b55b2906121e8e975125847136aac5844ac766e20683948878ea612b25663a9497556a512d2c31d9b8a316c6b5c8bd1b4750818e9c48e97556061479ae0da489465d2aa6181a0c8e8912eaae5315112949020dac34785497481946b498556254d72964a6668f26e999cc2d8bd30aadf325))
(br 97
(k 5 7 0x4498b4b12962cac47c939594b7d92b45c2b4f635dae668f2967d849cfe56474ad2d32553666ff)
(k 7 11 0x2c5151627cca46492eb918a4952947df2ab2565e8ab8f8c90fa56a5c8aa0d2625c8323dee25c8f3fc64a8eab629334ac55c7c2b45d1c62a47e9a932527f93f928909848a9752555b163a2435d1ae0c6b595cf438c748e88ebfcdb2525636c448fa6e47d35630309394a667b85e95a7b963290ff99c762a06d58ca51f3dc40e57158891547c479727fccc3251e5cbde9afb)))
(br 90
(br 85
(k 6 8 0x458d751c4c49896d0e9a50c22686738787320d470b07316e3e28e7362889d1d9e3151533e3a1d489295151695654a67c948e8cf56d361703)
(k 7 11 0x428934b888a2a8310e937bbec25c5b24442cb6874983eac489a2b2f4746bcdd170321e8184fa3b1535df621e16a30976299e4ec8fd351533e3a15a8eaaf4956433eb32508d24c898188951d36167311625c9d9364550649bddf625ecf05b4390b39a4c33ec6588d78591525e95a16cf8ea2c0c72f4750b449154991d58a6e068f12f1134d9982dcaca59629991d8a88eccd2b67a2c5391d4985b58a6e06ff))
(k 7 12 0x22afb40c7320627d0f858917dae47d829c2ce614619e8d49bec5254d859497db0d7224c1754a8b0673d847ccc999748a99e91458a724ca699e8d2dbfc3d87d99c974991d2b433cce8d4591d5189329d1533cb6b914a24d5a24ca58e822aad4994f2b6194d24c94bdc45b3d1a12644a3441a948aab467c9441d36167323a53439c763e0e68d4985d14b251063ad36164748d67aae06a9)))))
(br 136
(br 105
(br 61
(k 7 12 0x1314a68f1315ba39530da8ad2e7a44d530c52f53f4b98c7c7b97631cc51265f93e638b931d0eb110ebda389f21cf711e5ca5cc7649af2f0976489892eb104f5fe9f4bb16ae17662a7c98a9a2fca943ac68e3240c2a556b1456ac58e204c708fadaf4638bd47b25ef3b)
(br 82
(k 7 12 0x22e8fa7c3394ec320421eb14392643d86b9155949315562a1369f8f83392e3fa0cc91f69f9ebfc3152e579152bcc53f89726c97a2d8e08f9ef3b259367d9fd0a24c49ac449cbc49916c336ab418e8b5693e87a8c7b9fe558c53fd1a0f764a1c64a4e5e324bd3153e256adb1462c9cc729695a9d868f)
(br 138
(k 6 9 0x27c1125d4fb14ad07d518ab24c9f56ac428d1256b0c4b936479462b44999ca35886ba3ca3618c309b35e569321e5e11f49cce97bfcab10a3c87944a3d3ebd)
(k 7 10 0x29c28d52c316a1528f62aac55946bd0d751ac42ed1a2ecd75a88710f5b628c551851a345594b51b15861ae87a8d6227c4395e54d5b558854fa3d7a890bb28d1a6289f568499563153ead64851a347b93ead588791266d1ee47d3e851568f28d7a97))))
(br 93
(br 61
(k 7 11 0xff4b8618b76927f2143d4e1fe679565b1864b557211870f6b8c513f61a344fd86ad63cac988d792864bfcc3978c73de7635cbd324aba18d71ae7f48435e8ec795c0c6b867a5c5f99e64d1cd75c851d1d5713)
(br 103
(k 6 10 0x8f3ecac5c93d7f84f47d49cad034791351ad44f858a05461872f12661cac589870347af447893a568f28c49cfa4da0d621e450a144794283618a2d7c24c975c98e47d2463a0e5ead)
(k 7 11 0x2bd0a5089b35e5e9308bcad26b1127478b5a99f69f206ab0834a8ad3c8a120d0ac30937f8ff6185794e4fbfd7a0b65a85b58a4ca2a1e9f15e628b54992781aac5e98ac34788d18ac321e4564e18a7d2368e8baad46891fe2c43eaf45cab4a3498b52068f28d56053a9bfc5ea8d3e97)))
(br 97
(br 99
(k 6 10 0x4a4f74b67e1f6f7a69b46ba571513f4b65608f949ee6d64a9452a7e4ae3e3edee8d06d8f89fbedee8a821c8f2867efb24a50cad9ead)
(k 7 10 0x9bb5c97a6e5692f4ddaefb06d339924a4c514f1512643b3d5a0a39bbec4ddf6732e5eea908fa2a95112c52e833a2b2b14f0f324da454f71ee8a8c94acbbc3e7a5d25687893649b54a0679fa2b2b23e94c3d7a29c24df645b1414273629ee7b069948692858a116c9284c2a52561a4f750c555aaf))
(k 7 11 0x12ed751aac044c9daea355abc0a5a3a8d56156ad67b1c0a38aaadae2261ce96976784553e51b5c16a9397b3dee35cf7578b10f6ff22a3d946ab089a0d5acf63bec4adfe648648249ed62af3fdae25cad0f73db244986495b3b1272b3dac58e1462af3b4dd153148a96262d1cf6c75585591ec50b9959f6ad1164995a15ab99784195b2f47ad424e563d8ab56b1c5156a5e98e55aaa18e7b2ad5a6ba8d9f03))))
(br 86
(br 151
(br 99
(k 6 10 0x40cd310b518819eda60d73dbdd76b120669b2458e1623e45543134d84792d524f74d96c971423ea0d76cf047c0d1fa68bba491533cbb9694d0c9a6c7c67a8552c3)
(br 93
(k 7 9 0x24cff1f24b88f35cf62e55312f4549bdc37849a3df24b891122d73d9febd0de4782ea9c69b5cf73db0c2d5025a41bcccb4a8af70ea489aeb54789126c3c96a40cb68f25c174d73dd1a5a88d4ba4d72cf)
(k 7 10 0x173034983dd037da4d6a297031374091f0b51b3c9497229a7b9ec7fc541f6935cb3d52c31ee2e5624a44fac47f91ec51724f91ef723e49a0642a9d4a3141af294998abd18a4ad26c917219cada4dfeb14b8c523eb10f729e3e6b91ec304091f634d8d72daf62ad3)))
(br 161
(k 7 12 0x8a92eab09f92ec949abc55a8c52836bee4e142fb8a8fb194329ed5214e859267f992731267fc5452d15479fe21ca7399ee7b05d3dd224acfb26685a3c733488aa167bbecca214479166164839b14f750a955ec322e122f910fa9ac27b858d712749ae4146b9378b935d26f758887ab2a735cf7037c2d1e1bd72f9618d70399e54e1233f43dae7b24e0ded729c8ac5ce65abe493a2e1d4695aa5d56bb)
(br 103
(k 7 11 0x9bc2c4ac47a8e060e7293fd86a90a381a1618a47c0d56b50ab8983253661aa48f9ce164ce06c712631d3625303aa84cce68d073338ee930ee9126e3e28f2b18f3326641947275093f27aa6c9c2dcac418c70e727a6858c9cb7332670b4787f484a313d81a5aa4a444792b7fa145594640d0b47ad5aebb)
(k 7 11 0x18eab0ff24d5e638c77bb0c6397623e629765d1034cd8a40e52733dd862ecc92662ee7a7bb0c63ac69a7b053a168f29685b14c910362a855e050aace70b11f93b0c42d864d9570363894a7aa72c4f70ff2acdac51333dd1e11e63a6cab8fd35a6a50315570b6388589ea532b2aea5c2d1eaf216c7618498df0b11eaf90b37b0c93a3e85aad76f9))))
(br 81
(br 146
(br 133
(k 6 9 0x17b3726eab11d43e5255955224f921e8ea966ec31564485897b477caec4cd4b538832445a99eae7b8f79bb3c30cb13e45db3d1a33d8a31455e6f1d25262a454ac7)
(k 7 10 0x85b5937374a48ea1ec713e49cc76187a97b2731d9ebb296296c3478c36391f55b4c6797635cbb94867d1c5898a67b5ca3aed5616262aac55b3c20d9ebb63c4c5d95629cc50b163a7f1d35c63912bb618c713363b151d16ad71ee6395f16b536baed9f03))
(k 7 13 0x116c548b4c5c98f0b10b8a97224c4fac41f72744c7da1df2bd6998e08b41c0d9f470adc7da617263b0ccf8181f29393893a4d2ed330df71d0d30f750926fb588c710a49b4d86d7186252852057a11ecf06196a37a3e2a1f48f678910de9b4baf4922342251e63b0c10a810ca8f10244d06c746b3ca28f79488f4a4ba206c2bd5085c99e5d0d74091e63a3447af5f2bb))
(br 105
(k 6 9 0x55a54a92246488d2d4c5558c51564cd3e895ecc42ec2d53e55cee4e2f4539773d17b2909f5ebde562f4c327e66f913b10e4ad8f294984f656c316aab5386727cf917a8723a9697ac9629eea5)
(br 93
(k 7 12 0xc95349fc752d09997592c516261a3462855ca4c548af42d556235864cc53a8e7ba1629e663d1262acff8198699c9d7a89093bd44f64ec9958bd5bc4f89f4697a2f5225ad2e1624cc327e66f9042c9cf735cc72d5264f4f56192f52e1609ec9cd73f98e8d2f48ea166bad6062d4a38f514254bfe4e63a3493af666cf)
(k 6 11 0x7cabc5299e0a6cce6e37a9526c716a23aa563855b14c712755ad59f0310aa5a064fcf907c9e44994a6d628793254f3d0a524cdb29958aba96f92eea585885a9c46ac49587385a958ec3)))))))))
(br 138
(br 101
(br 90
(br 127
(k 6 8 0x5dc0c24cb75dd8c9188723ab781a2c2256e4051d5591958abc8e843a6c935e8ad4051d5592f15643cf44d90ebd10138a227d47562d3)
(k 7 11 0x878ba16bd0f9a2a3ab733c588893e56e176b70f743e16a59884650197962a59385894a5ba2433c6d1754aa91a6f98ea3c07d43abd1d588f94c51d5bb1c81911294175527cc765a08923e230f49c3f91f1d69887c5d4340443cd27c9f444c9c7cc755eab0fa8e92d1011fe0ed30d23aabd563dc294937bcad012ec3e52e14349cd2f749ab445c759eb9))
(br 99
(k 7 12 0xd32bc5dbfc2edfe6d08b5c95f1d11d6987557aac4d9fe5144cc755e47572b70ff5d854c74b93a83fb4d5614648d1628da6b91a6ff58ab41fe93a6701358993e4851ee492525c91d7c98436a3a42cfaa93a87ca1c8b13153d0f4050a52501a69f44786f535171d10e34d16ad5883686f8e8d3a988b34e5f2b25a8ec2d26a5)
(br 105
(k 7 11 0xa5049c5d7a7308ea6c49d26a55ea3c8e84992b1e485439f44bd26ad589230852b52e51c5c3f88580a1c249f28b8ad978518ff474bcc23ca4d7ab915e8e86d12b43e0eb94757a43d1d5288ea4e9756aac474a0a628c9b56222e4864e9f568ad28e8eaa40fa9f4755321087589b54a27cbb20e2929f3cd14439b4839fd7aff)
(br 93
(k 5 8 0x47af4479531d056d156eaf1070d2a6ccd1d1361bd261e52ead67ae45ba2e93897ade06ff)
(br 123
(k 7 10 0x47a9450e1e293371373ed263f9cd5ac3045d2f42af60210eb130c4b9f69356ae452894c3c53e52ad6181a5261bd865bab572a910e42d4a12b81a87455b8a50619487914269a2ab49ba528088ccdc30953295699586af)
(k 7 9 0xceff2ac47572cf30c5c88b61adc33e5a20d164752e23ab730c47e3aff1164bb3ccea508b9b96e25d9ead28e51d0e28f45474a555888cdd861574714a2c47f4195b377f82968a47c958ea24368838eac56eaf))))))
(br 136
(br 105
(br 94
(k 7 10 0x12347aac14b534788955a5327051a1d0227c79478891e557310ad12656a1652214494491f49d2315647b0cf34509326562136852648f619310ce47c7d274f8bb1760f2bb4fd2e5eff12b3f94635c9230c7b878959fca343cf2b9)
(k 7 12 0x4bc5a98e418f618a7b568c54fd2c2b45aa7e3efb0a535d8e7f8b909f4293216d213dbfcfa25e8ba469387b3cae424d72d7097909264fbfd5ab118e08fa993ea6c9c4fbfc4ad12d76288793e6ba8c4fa3d6a41d2711e2c646d70978391e81bfd5aab08f21e6ba8d124c8ab3fd5229ad727c4f863972856b97c9592b6ba2c22c9b2aec70f52883d548f47cff256d72c649ea70f18e4ae4e25f2b6ba2d5ac3))
(br 129
(br 97
(k 6 9 0x26ed703f94e7956abc23cda35d2a15e7ba5aa14287f25a6d2155ac71372e4c7338c529e1e554fb19e49a855aa92ae3fc7f9e4ab9fa5ebb)
(k 7 12 0x292a1ca45b9567dc8c1570f156af2ecfa5e9492bd5a2f4ab1163d95acfa7ae42ed7a51d56224549ec41ac46396a9b2e4459724d9772f5b8b11a4a92e59f310bb31d621462bcc73dac646224790933cae498ad494aed6e4a45aae59ed7106116b72d4af31d5a6b816d7a2c4b79ecbd76ff))
(br 125
(k 7 12 0x47c5cb716eaf12e58e2eb90af1565c91f638bb0c30c47aacb98b8cf2acc39fb5c9aac60ce9ed8e3e9fbfc152cf146b752891add5e2462634740546b716acf2ed7228a5d952247454dd4673146b9618cf30c5a8b94a4c351c8daef70b751aa633c67d14d79186d0a32de9f2d19e3f92d808851fdaea50a950ab586c7)
(k 7 11 0x1532d25a398cf45956a50d25594245ab4679635b9535e97227c4caac33c9f3e8b156ae64e0b94bb3cb70f625c8f58aac31d2925cab368f2936b92931c9498e8321e43d7279132174996297a1ae7956aad86bb0b16b8af12d3db5d8e22ca2946549cc54ae4419ae23c8b1ed4a1326d083284d261142a956b1d8723))))
(br 131
(br 105
(k 7 11 0x9314b3dabc5c9fe1767d172ad1732b49895973170f65dbfd5eb1098ae51d49d2624f0124ebb4b44a68f1328ea995351e3b2b57aac2ad8a5694a2574d2b41ac8f5295a5dcb50a2ec8e8ad479315c88511eada28a52a4a6a158f2b498ab0a4bfe66bb2d615b49a9cad5ec307b52917578579ad0e21c35976c3478a491e98a4c56986499ed722bc31926bb7f8878879f50ea30f243a3cad12911f49959c556bd)
(br 93
(br 94
(k 5 7 0x5babd1342c579456191d85a3c89889986a385aac6784bca53112e418f267d2666ff)
(br 86
(k 6 9 0x13f94c2c67c9ca2abc23c9367885a4d56b918e559722af2985c4c0e72923c45b1d424d45b9274510a50b1d0655b0c122934b84cc844595f29aa867a0e9252626ff)
(k 7 11 0x30cb90479e5731d0f27d119a6a84152c71565bca6262acc74a586534995ccb442d566194d1756e4a4b93fc36aad32af15e0d313226af558ff252a11575095eab61b1455831e26b73fd42173131fe5d1fe23d734d49ad45c849b1e2620d8644dfe2bc31d06c30cf89bfc61962b9a6863c4cb90c789adc6397294b0e5a85)))
(k 7 10 0x2ac4b428e3aaf55b1c28d721562ad5b1315e898cf284af5191349c758f0b26e2b57222c26516a10a9a6932af0a949cb422d262bd5625647616731328b50a948588b878a4d352d95a1422d2b42d0a578ab149465628b08f22e3b0b50ab58ec3)))
(br 151
(br 105
(k 7 12 0x4763eb10b94a63a4a45290ab96bb0c10e8fbfcb90da47c938eb1d622e4ff23c8eb1d861fec3628b90fe5391ec311f23e98a4ca94863ac752a64819262e4d718b032331f588539aeb931c63849ae63f2146449ca586ad2322b4a39486b976ad7f8429364bab43c85f56a8d720d735d6d4b11d35c929b4ac35d5a5aaed1ebd)
(br 93
(br 86
(k 6 12 0x12908f31df290a529b49c2af0b948cf0deb763c4c24df26390b44c89a4652d710b4792d1bc54a528ca858ec31ee3c88f26c9712e9367986b927a8f9198992948606ff)
(k 7 10 0x2c48ea266b96acf08f5092962b0c4d9861ee9b40af45c863c0dfe23cff12d41b1c479fec56189b24461a3c40cce538892269f4bbfd7a991038e9ae2d26d245862448f09b47ad461a14bda287d47489cb48ea266baf6520b58ea6c25c6f3e86f48c4c41b0d8e2f51f0bd80cf45352f132d29ec0dfeb7))
(k 7 11 0xa50ad94972cf0ff4c9414a55ac31727f921117298e820cfa8b529453fcb91727fc8429d172956adc67826e628f13647516ff5bad41370310b51ae56e6b86bca4a9146b961bdc25a50b3d5a5b88ea2d4612628c93a395b1335e1625626e3aa52b52d262f78190135c45c748ea5a404918c9721ec931ac8354adc2a5069923a5b8339169950a948192d4185899e7bca467c644d8cf43906a950ab586c7)))
(br 91
(br 166
(br 99
(k 7 13 0x15ead3e46195ea91f224695d3d867f854d2417649cfcaf22e57193e6267d246549037f896c2cb189880984992a586a5206899f6a482be66fb44df220c49cfc33cfb2d2bd531d1265795240461ab50ab9)
(k 7 11 0x474891e41ff693691d51d24559ff212423e94a15a93a2c642668fc7521448d71163ed5e4d9571da48b144cff0fad78cad4464579872b15e61ab68a30c7b7f8a0aae3aa907ccacc3a2896a8c56c2c54b0d72f708cc2d13475562269b1523cb0c428ab2b4f22b552afa293f29223f1d4c93d5251f549690b53ecf4fb44ccdfebb))
(br 93
(k 7 10 0x914b5310c342cf25a94948c742173189890c2d4113185a82893e5ae2a4f92645789948d863aab2927ca2610a569e456aa521579874515a618ad2f5036b86b8328bb2157c0e3a23a7d898246af132aed70a3abc761729)
(br 123
(k 5 6 0x10316244a52af2162b4937d85ec2d46b92522b572c3)
(k 7 13 0x224f95e95eab0409fe6d58a1628c8f92685a463a3fd1d24447526589e43c922b91727f9ae2463a89a08b95145cc7642091498d7244852f5127b2c425d2225d1624e5612293558afa4df71d42e520ea589f47f9743d96285a942c6521f44a522ab3fcaf2e93233c890de559754b1d0af44cff3d8931763a85ab5522627d0d798c2c2ae4223caba4c743fd1685931063449531d55d056b03))))
(br 93
(k 7 10 0x8ea8b172266bc2c1bc973dc795c88ba167b8f2b96bac493929898f924248ca5ae10b37a3c9723a34a422c6b57ca4d72cf12e12f6314f1328290a527cc9d2226434a3ab51e5720f3490479e4d25c885d252361123296baac939272e5296b9297b91342c33c5c238b933c9c5ca52d706f5ca8af7498a735ca2bde6ac3)
(k 5 9 0xb92bc2ad2167ad428afb5c8a36b8f942cfb2523cabca91f2a4857bed0b9499422e9254ae586f7)))))))
(br 144
(br 99
(br 86
(br 103
(k 6 12 0x2acbb0559761465dbce52a140d221e52d4dc74266bb3ed030f6f33c8bb3ec5dbce7eff1363ec9b1e6975dae43c84ad1a48c0c852c8ab1e63e0f28325af37d8832a441d2d3486994a4454a1542c3)
(br 82
(k 6 9 0x7dbce52809fc6190347d56a73143f8c353829e46c328ccb1f61e6c91264665a2d6226c7340ca3116859367db0dee85)
(br 131
(k 6 9 0xab176b72bc32e46859920fab1798cb5bae40fab14588b69862b4d566588325e9fbcc20d43335dbfc4cc8558842d6c8b7b94e29c57942612a4858584743c4ac8e879e4ab20c85a6622c8395a8576c3)
(br 75
(k 5 8 0x12f48c7d97669bfc4bda6c92ac2e56240d8a26681bfd76b72526b8ff2e576588854b4cb3ee02f3)
(k 7 11 0xc335d2d1f68fd14234c247e0262aa44ccf7619922e4d758a14808799d4c5398d730d7630cf331479aed222349b16e91308d32dcf311f5d9eec354835d46b11f6c93cc8fa667bb0d0b3f16e4bd4d6188542c5b986f73a81d50161cbcf310a214f6d753857922b7628538fa5c8f47bd146587d6187ba8dae14e7b5ca156323)))))
(br 70
(br 121
(br 103
(k 6 10 0xb5162791425a8f31905d5090b290f21c56a428a529cce16a429a52949ae4539474fcd608e3b8d6670d6853a8771727f9ad6e3fd3192887126ff30d42a9)
(k 7 11 0x5c835996a952ac4258f634c8b1ed4a34ca51ed862dcbf0a97f9ec5ba5d760ff3daa454a065090b231722a54acb1ea5354ab558ccc295422854e05d50c1d7641c29d4a918591ae0e8b1773f4b50a05db6cfc49cb45285d4986b53b4d532909fc1e3a1721d5327332e6232c12242afc6f49834a15173b2c2a6c754b0b))
(br 91
(k 7 12 0x4dc0c4d9cc91a0ec32064b9079488ec1e16932564ad2610352cac61c3c9290a91308933ec4c5370330ceaf7142476167d92b2528381b3c20df620e06087230f70324c54a0d9643c20d0a20d532b20654c7586b10998196a3cb1441cba1533b7a8932449da66737f8cf4d899aa499c1d86bb)
(k 7 12 0x34c5892b14f1d2ecf6c3216152cf50a8c558d32edfe3dd0b1ed8647c5dccc2ed865299f0306b26e630b51c947a9235c8498f72b528a31ea2a5fe7b5590f4ac95a952361c446787fa4c1fe8367ccd763fcab698a12ac34d266794e4182ea15773303394f3313242ca552264852665d106af99d772b61891c74b1a565d8998eb0e170725623b0b55883a46ff3d420e8549ae419d0a54a9562cb)))
(br 62
(br 131
(k 7 13 0xab073508737aadc08f3f7fa4c2ddff331fe1fe39aed6e5587349cff498b799b2c559337fb4c7b8ab62821b2cab58c8c589ee2ee56404c920c499632b25abb99b0c22d0a29b335893f10a7a96a96ccd764b45352d42a948ead496bd602f31563792d10b490a342a5b4b0f35c9874d9885b87337cfe3b0b)
(br 121
(k 6 10 0x27ea50f6252852d54b0b0b54b94d0a1618d264a1496a6662bb0f554a46152f52d52e32d2d126b527e4586722e9a96a154b01065a14f629ab52164612645ad49f8c945a154ab1)
(k 7 10 0x2ec34cbb3dac43db0c4a5013dd2634cc354a9448ca561a8c618c92a4853d89690a5aaed2e40c50b0d4a11d5aaec7b90b5a9d4308f64b88552c045a94ab10992f91d4b96ac5a6adc85a021ac9312e4caed6e10b35927015292310f19d0aa52463d8a952d3562cb)))
(br 142
(k 7 13 0xcf91a170728a9dbcc91adccb146799015b8a30b9918e6f32dccb54d347996e838f314281add9e1ed0733d525d2165d8732ee024c4fb54a6432e9a196934c8cf1e67f216659a6932e89329cb728c509a69181bcba39cfd2385c1c12b39a7729b087729d32284baf348a942953234d0b48e0e2bc51932915bb1421680a94292a149b3cba2c5965342a6025d98a24c9514291679756eb5)
(br 150
(k 7 13 0x3ce52c333c6196e20eab20ec31ea61ade02216c90a93db0cfe192b92dc61aa45792b61c1d260996baacb70c92684cc04f2348a941cbac35d85d9e6f52e42a60e2ed01518a979b0d9e95176859e61aef332d563d56e2e59eb51ae7987dbcc6ba0e3ecd779a44648f579a16520f6f31972f1e70b05d54b0e02a50a95296ec5)
(k 5 8 0x6bc2c5a9a46787996f01428cf5aae43a88f996ff8083db4d8a5a83da1632586754050aa5))))))
(br 105
(br 85
(br 131
(k 7 11 0x2a41dd727a9fe2555ebb0bb5688d0914ad76ad2c92d2942c5524ad768d35ca41b55e1ea1fc9765a5a8d2c91d4b43d57661a34b53584b6b6a3c8c2d5276595e7a8f596d2c2be8f2b3ec0451e4629a56bfe96c5)
(br 121
(k 7 11 0x2247b0ff35cdab1123358ad6b8a725cd795ca43d68e4b8f516ad79188ecfcf532e4f010d73d94d448d729d4a1327d2346b9fe48ab52e098a9b6356d867708d30d4aa6a62a714a7a8a0d6dfe9713f619625ab5cdb1f)
(k 7 10 0x46a0255e3e6d294369ae7b23ea39fe3d94aad23ea30f61728d0daad5885da568d1fe619aead9487b56d2962846a5c5291a6d14a1b52ead28c7f8979d9ee3f1107d448872bc3f90f3136a520ad9da5e3e2568fa2f4d11235c8c56a5e02cb)))
(br 127
(br 86
(k 6 10 0x7b4d93e4bb2457a3ec30d72e4f66593f41c9780883b0ccb94a4c4d92740d1626c9f3c91f4bac425e934b84f92e49aa461a44498c94b9b4f6c50474b8659270735c5c8d2975893f41d86bb)
(br 101
(k 5 9 0x2a53f1f16b0108d2553ebb246528a58e852a0f11264fa06749c9c9498503126a92ed1ab1)
(br 121
(k 6 10 0x13380aa44b835a3552bf09780926b913e80ad440d1f24cda11649a466d528bf0b947cf649a5d1a10e9b27c935aac44485352a9f112a91b4b53387f8384fa544ca352ebb)
(k 7 9 0xbb58a3494a3ea509dd3552c50c311ab111abb36846ca4c514b1f888bf2e454b1447552474d736ac46b87d2452e36aee5e990c530d525794b5888eac51631462abc2352eb111d5888d1f60215e49d358aa93d858ccc9994b36a657707))))
(br 92
(k 7 10 0x21c97a3a935ab2c25cde3d926ad09383893659231ec9756ac4474d74a94a4c87b568ad11a56aa6221ee404ad99a2d2b2ee0ec309924cb18e94a264a53e88929c4b8a725d26b114e9112988aa51a1ed0747cd716297048cec8b4b94aa7568a708d8fa956af3)
(k 7 9 0x41c7ba02cb0b529453b0e3e29c64aa4b5186ad80bcc32d078e8d72bd5a2bcd720e5195a65a956217664a4454976f535c2768d4757e58a95e632c4ed233dab45295a15b2b83b0c20ec3235522351d30d4a474c9294d714ec356bcce729))))
(br 123
(br 92
(br 86
(k 6 8 0x4b926cb1ae12e935dac424ccb54adc42c54b2cbb83b0c53cd77d8a1bed864d8930a1d65268d126b56589588d1bc75a1a4d76cf)
(k 7 11 0x294579465da1467ad4679860c965b3c5489941d46c30bab74a85d93b42d96c95a84058628c37b0d6e4bd0b30d96a91461932f42d96b552cb4579462c57614aa32165dc1d8624c405f685a8c87a024048554b0d6e2fcc91526f25c08549cbd2eb50c35496aa5659f430c81a167da4d6e4045b895a870167aa5961495354367b2c50d9e61c1d768d))
(k 7 12 0xb71f656a0e14591bec20e87035babc3d56ea3025eb7419273b16ef55483e95ab757b2c3d56228683bd56e35d9ebb1f62bc54a94cf65cdc42d5e5d885abd9632c65aa4ad216bb6790b29465a06f5276295962b577455b83dc8d0b14288bec8095acb056d0df62950132430ab596af20e889f6658fb11a56b2e52a914385aed8673))
(br 129
(br 87
(k 6 10 0x1ecab3fca1a66b70b78592b15b439492951cc57f82dc9b8b795b0e531128e8fa1642d5743bba94858c312b51cfab11565b92d3db16232302c59642c3da3ac55bd1d5628ebb16e65c7c5bb15ff4d)
(br 93
(k 7 11 0xf32dc56a4e17dea2b5aecf0a9264fa458c930cb7448f328ecb2de621129944458e3ef32668fadd2e0ce4bbcc29b2751cd2cb25699adc3cab59eff05f25d3225d5a51d43798915b8112c3a6c7c7fd1cf21e6971eab72ba3cdeb4796aac95a8632446bccff998991fecb23a2249746bce6208d4bbcc2a51a4bb2c499434bab59eb9)
(br 90
(k 6 9 0x2263e62a16b71f665a3acf0b17997e3cc4ade68b6789326c4cd2b67a2d6e2c45b916cf65bfc6b8a565845bcc2352ecb67ae4a68b18f887858a6a831f08952c2d6e28c9392ecb1ea7f9438eadd9eab)
(br 103
(k 6 8 0x79b0d1d1f6ad1860ada19ce3b2904ba959615751e3aa55baac4ad6e30d1d0f64ad168d7995a2dc4ad1a4ad478ea2d96ff2228e9430b78eb2cbabcd1a1e44b98649cb55ab9)
(k 7 11 0x4cbfcab25a94bcc5cc2ca6972216ab3fe4a889235685c8a77fa3e85cc4a51fe156775288faacffa6a25e6c30ab30d12294a3bfc42d473baad62cb23a5588b5c9310ab7fd34a6a3a5ca530b44885cc47fd35261cca6bfc4695ab9538988fa8ebfd62b7)))))
(k 7 10 0x5bb2cf31e6b920e8883a9122254a57ade16798af42c1fd1b0114657ac596ab13b50d6e618b7325e615e6badc83b0c16f3f8e986f39487a90b6b95f4330ca1a4e29d8622c2668f2d7abcd5616255d0c83b0c5690725d1a4c51615a469dc979fbcd72bb)))))
(br 150
(br 105
(br 84
(br 85
(k 7 9 0xcb3cc838f38fa4c8885d83a3e1e71f1e70749891c951118e93bcc51e56a58c32d6470735c042bd1e88898c9de61f42e9dc8f83aec36852a3c89a8c899ec3db1e222972315e8ed1e0e11d52c9c9f11f619dcc721de6c5)
(k 7 10 0x20f2906b7b89d9ec9f62898a7d7622292d4d2f2233b49a3c4450713b94cbd26c71125da022ecc53241ed1d62a9652202930479271d24a9d9ed4ac563bcc5d90780862c443b90ef317653d8b07948449265dc1d7220f0124a88a5280a4d8ec3))
(br 72
(br 121
(k 6 10 0x1922f4b505f6b92eab44c7c30d5a5a92323a7ac1c5a4f935c9c5a8d6d747d57010ad6193e529326481c586a5186ad948a4a52a563b141dd313e64e264569931f4b8ad2ae0ebb)
(k 7 11 0x809ee62c8c4ed274498a3e5769f20262976c318ac708f4488f5d8f980aac5c86bbdcbb11d4798ec5a48d72edf2047af4c362a9424e3aa32b6532f0458f62d4d72330dee48c91b0c52d4951ca49ae46ab808c915ec328eab5d8c331c89a461cd865dca58b07))
(br 90
(k 7 10 0x3e432c43c1d257ba942bd020935788752a251ebd0f7529012ed36204568f965ae44050ac723a7c8cb26cbb97a3d2618a3e4a5309768f4fb24659e63cd121f29322465923838f9224d7799cc3e596112d77991d839860211151891b5de6839a46b834b5de68915a23a6147b258a0b983ab46ba3d76ab)
(k 7 13 0x14ac311e5793ebd0d797ae45ca922f4b998883986ad324f394a4c0c988a0e7d8c963b0d4a1f264865b2652a535d7a0fb61ca4949ae61b255a41c9793b35e2283af44bd2e41c7cb2d26c919228dae4450756b0d72f715e5681268f9dabc4fb5d7a48c91c4491c1c48d9683b2573010f94f8d72bd7a1128f20f296188f10247abd9230d72bb))))
(br 123
(br 97
(br 99
(k 6 11 0x1cd032ec2471198aa42dd76445ae20f31445727c848d6f314459248d2f41c7da9691c44f22dcf94893426efb889231925dc2e0f290cf569233ece65d95301)
(k 7 11 0x1031848520283abc5689f8890b87a02a914628d5a3d5762945d8a597ab485976b72165dc1d2247c80bec87cdc56c2c5dbd5532910f859f60f2ad658949f2ad1970f21665b24838bd20e3dab68a795791142d7643c87cc5011f71119648cfb888acc2e0f29549cc1a5114a97a41d5a41d221bc65c3cd74284aa8c850f237ab57641c8d2ec5b99683a230119683a230f0cb50cfb67ab552b9))
(br 101
(k 7 11 0x13340d6a2ed8eb7216216951337cd156eaf043d0340a256a54880902b567842abc4a6161ed1ea912f42d1eb564bd442e52649457c8f95198e49d032028f101308519850263be44465ec95a8c94dc8081be770b64a1f2931d52a50852a56e2dccf2ec3c9528fc0412e935ab265e10f54adc99b3d1a1471743c45d924999eb57c8c910ac72d4a92ec5499e64bd45da1e64cc616b9)
(br 93
(k 6 9 0xa35aae48390757849a168f6baf40937ac2e0e88b24207115c9077aa4e2b5116bb3c8190347903638914a45351241d4d3c9927cd155e42c2147d859cc287298590b81a3c5092254b1deab7)
(k 7 10 0x31ccf16a63adc41cf90c983bd55e20ec9639ae93042ae56e43deaa31ae15e63c459228d116792b2227b2233b0c74dcc4858c7958c764bd43265e88ae56f0305ac45ae35c6bc459e15294a9411291c4444d368aaf14a88b1c48d5e29a97c8d1145848aa5260c29f29f0151ae56efb))))
(br 129
(br 103
(br 136
(k 5 7 0xad146b52a45d9e62ed47770a95c9ae7b0c75285ab245a952bb5ccbc4a4c55498ec3)
(k 7 12 0x2a46ba8c324a9928b51ae7932431e3aa9a6adc20d1d3248eae56a474c32e552cb123548a5314a963bcc30cd72e55a4747aa26810b0a263a42dae8f0a56591d5baac23a972b596b95a85bbcc8f29a92aac5b95ab954856cbcf316e5690b79b158f490d7519435b94342d5a16ef530c48c9c5bc4d0a44c44d6e56a44f3639272931d15b130cb64a3a44d0a0e71d1465dc4d2756d0ca1bcd5329))
(br 93
(br 152
(k 6 8 0x196c90c74894788aac5598e88b0c1872751d1e50d2751d5651d8ef30894d91123f6147854bd4b0a4a9155861a14b51224c89554d944cb158eb7)
(k 7 12 0xf31294bd6f13444558c33265e92861a3c4b986ab0f527ab0a8691938f54bca5e6125448b5314859ea89a4a3c4895eab23a30cf5798af35e87295b8d71ecf32dcc31e65ba0457986ab192b988cfc5b88e9eab7112c3478c91367aadcc316ec5638569e65bc7c88d1d574d))
(br 98
(k 6 10 0x186ad24a30d0b11fb0c74f294add110f3558f31e688cdc5187779aad86a90d744435e17311268f23a46992ab5bad43d8ab1695654985839c2cbf216ab54a95e62524ca4497a9a89891989e56ec7)
(br 133
(k 7 11 0x152c318e7b18630cc965864b2d6a32c54956f363cc4799866b861cbc94bcd8ea50a4ab294aa4b55b85b9ee9a2d4d731d4a1e6489565cadc5bad48ea4a51de6c798a4c659372e5291e42969294ad22ac8f92a456e14af310f19d4acb1964dde6c329a92a6e123435c8a4ab2f394add523cc43b2cd724aa494d9894d24b319badd6a89)
(k 7 9 0xa5798ab64b2c5189b32ce61cd56b70f36187b0e6cb1e692a9aab5baa42e4ab30d96122c34a4a6d056eaf18e23aa94fd6e30caf0fb8ead4c7a48b73ce620f68eadd1131c2b4b731e5e186ad14ac9888c779aa65293)))))
(br 93
(k 7 15 0x42c2acc312735d5661be55a2b4992927ca7656d156f430c761830e66c798c9451dea16a4cb257225313558af3d46393b94c4d6e2bf2b50d3361c1c2b753959871104f96f3117a89b4952a48c33d5f23e592888792dcc3568265ea618f9ae8c31f291b2d0c2b49924626265eb5b55883aa44c90a25d0b56a46522a492a62912921924c98685246624d29256e27290914cb158ef3)
(k 7 11 0xde55be5970b11f55839aade6286b72463e686ab0af1cd6e79c7d9624a0de7149556b70735b839dd52555b2c21d56f385a241e74932492a22d755b142630b48d1141d5610b4895299294524f210ea554aade6c7)))))
(br 90
(br 123
(br 92
(k 6 10 0x5da7c7d97669a0e34d5a23c9742c529034ba1c1f31f49d113e94556a4d96c9097c0e22222fb49907056cbe07115d82b55d97c4481a671949d96cf)
(br 99
(k 6 9 0xd3126cb0d324e222ee0e126a565ac4699268395ac91eacf24a40d2b7aa6225685a06f5ae92b2333309395aecfb233030f9222754dc8e8ab7)
(br 71
(br 162
(k 6 9 0x4dc8c91c4519232cf0fa4695e5299efb088a1c64a4d4a14a7ca4c754fb4c24c81add3641d117aaec1f56e2234d1122256e64cc488b3dea1f2b75790f2bd1922258b24214c98bbe54acb)
(k 7 10 0x95a7681c947ac5c13e6169a07230916791213ed332d927cc9c7a9ae14b11698d75d893a9498bd597530d332d4a125698c919254e329333d96a59385e99e52c944f99f116b92f087a95965bd052509f6989f91c45eb5d))
(k 6 8 0x859766ba8c6b976ad1625354acb15a5188ca2d6e1061ad5eb77d90724ea32b5a62b5762027c9f4445128ccf44994633cbd3252ef50f98b87cccd2b5babd9745))))
(br 129
(br 180
(br 133
(k 4 8 0x659e7191ae143a4bd5312bd560da792bd8f25)
(br 103
(k 6 8 0x1e692bd451b5c97a4b13097c4d6e2e56165a4b312561fe8b6588f116d792846a2de632cf349563191464592b117274c56297822e8695a4a98bfecb11)
(k 7 11 0xd73fd13114646496e4457b3105596f2b48e9a98b14226b732e623cc31d4b4d8c9454c46b8cb5598e4c5fe6d18e7f8c7a6a9622b115679846a5e8b2266b9fe97cfd6e25eb76283fe4a79aac559fe4c632b75d88cadcf31ae8ca3c659e6ab0d72eccb988cb14af38cbfd633d05caed4656923325967993108945977134645898ac73fd6f33)))
(br 162
(br 103
(k 6 8 0x11f44c2dd3f38855cfd5b1d09fc4d235b8b1c8d973127e29a8b6583e8b147a2de71924e48d2758856ae65f11)
(br 143
(k 6 10 0x156ad057a1e462a519325fe4c52353556cb26225e2ecc9a6cc5233ca7e504a6a4c31ac55eb71561cd364fd7648c796588929452a9da6f3)
(k 7 10 0xf308d458734dadc11ed37993125e8ecfd6f3d119446462de6223aa4a628cadc48e928cbce664fc2268b5b87d324a965cc51116e2a59632c63aa54b19a3ac488a322b4559ff1124ef3141898ff889498e83e9b45f8cade7e192ff23c55a8ccb22251e260bf478cade62bb)))
(k 7 11 0x2e467b2c4795633d72f311a588cf42d5635ca533d8f2512642d56518ab658ab2e431d4b0b79864aacc75b8f31565ca2c5ccfd9f1d0a565858a168fcfde61e442e3a2bd3f8fa256f410bb2c50b33d1e4dc57b1c67bfd6e14ab133d96162a51fe46a3a23aab266c73fd632313d7fb3de7190ab3fe9a22523093639fea5588ab2e435d76ff1ae35d4f239e8458ff9fd946b9ff3d1ae7fac45ccbd9f11)))
(br 135
(br 162
(k 7 10 0xb720e88aac589561632308f14f2355c7e22d31f29e9073d4f924699d2493c45620e669aae3ef3097798af5b8ada0eab25699adcf98090705798d1f1708b529362147c9855eb711e2928f52936f31463f93669888c8cf957aad62cb1a61117ac1d3e20ead445562671d3d41f60f135b8f927b1d0b79fc7de6bb)
(k 7 10 0x1493e63aab0d7918b728e85a46aba4c9415f0b2c4f931d6e34c3c95f4310191c9556cb172286f511ac792a3a23e97a08b9177274d42ec75f2f313e5b88fa4ecb065c7e76d3559271731f798559724fc0427d7223d56a718e292f555ac64711))
(br 162
(k 7 11 0xc952b2c27d4af31926594179a24838f57989f3ce3e9ea9c13e7d3d51e569968387cc651f4f5e6bb1f24c51f88a0e4f49321cc72ac49bfd96294870c78c9f27d79ac45599221de6444f344824c75f20718eaae0f01)
(k 7 12 0xbb404a0b14559fe808ab1128f5daf44ae228c92b496674d196798529e665aacb9b08f31625d86d49b2dff3d0a58c89f2adf23e4b92ad460ab479b463ac41763aa3d564ed264fc7c3fcab44a470188852a4c29526ff23e2c32380aad963fc88a3eab31c2e67a8cc8c4f94e58a942f4858c85e9ea8f92be5e75d)))))
(br 84
(br 123
(k 7 10 0x33c2470192b0c5299243d8667b2c2fccf2dc93b2d4a21ea52349b9927d176859233ee22659cd8729087b2d4a33e4e32cb7495117aa3c43c5b99729193115291111a52c958614b257ab1c8890f65899b2d9e2467db0c998c387b2d6eb9)
(br 129
(br 86
(k 6 10 0x47e7ec307347e7eb71296988cc7d3f48d8648c30cb93da464ece73f5ba9c4fd6ebb0b921cc31cccb94ac64f519444f24642e52661cac5caec88bee7ecf)
(br 136
(k 6 9 0x4fc98d1c262cb2de8e5d84bbccc92db470c945ca59e7d065a96322dccb9897610e8b0a743b4e528d14e32d0f589315d99f3d)
(k 7 10 0x33cbb0a533e531d2524c494ac67a4a51a14a718e8852468d11348d0b3d4765eb714a2dd761868527a8ea9498c8d62123b1cf48d0b1a94e31d67b2c2c4cf4291914e67c8d1a14a718ebcc18eb7898f32dc5b996a58f834e8eb133c5bc4c428bb176b714acb3386d17658b2da71f9888d0a52bd6e2bd96b10bb14a5791b2b5b8b165c7c474b15b8a565b3e334d)))
(br 135
(br 162
(k 6 9 0x1e683b4c16ebb658c32ee0e31c892c4bb0bb9f85da35a72979a1453a3e186a746830e3e890c346ac446a9da62dcab30c1ec8f2adea7d1e649dea34d868d5dc4420ec3186d3539072dd76ad)
(k 7 11 0x47d0b8ea8294b2c85863a958a1565c98e7518eb13168218a5dcfc3d91f3694ad394bcc528b13158e3d6022bcd323429cc547d8f131e71d0ab578c769a9653251625388fa24b111aa76993f32431cab36bd57711))
(k 7 10 0x49c64498a542ca452847946ab3fe032513e24dfe4a50155b2c25e3e25e020c758a963225d2312665a3ea594bcc3e89720d1a23e80bfcc33d432d62a536c444760e246850b18c92b4ee3f4d0978f92652c75e62ac9f24cb10b1a6a345353d4752631d62a565858a945da027d2528f97680a3622186a720ebb1924b92b83a4d5b45))))
(br 123
(k 6 8 0x2ec5daf47d9862631747d763ed0322ebb97adc6197611ebb5ec1c499075d8bb5b8bb679014a494d0c5dc1d86ad)
(k 7 11 0xad29cbb15a5ec1c47c935588f926ab5c8c923e712154e13e855d8b090abb5e883aec9fa0e9356bcc30d4e798ab4042ad7a47cad2154ef36983d60e525e6bd20e13ed379a14809e62de0ead5dc3c67929224989132be52192cf2263abb5b85b95a44aec94b4e5e13f4280d31da4a533f56aec1c4852b54e465315d89712eab29c29d8664a9453926ad8fb4de703)))))))))))
(br 122
(br 121
(br 105
(br 128
(br 144
(k 6 10 0x1567d13e61a746193f41d76265728d1861869d4c8bf2ecc30fe4baac369725d956619ac2657661c7d1b290ab2a4b93a838d551a1f45d89fa74f60929d4b85c97e751725da2cdb5535d331d)
(br 132
(k 5 7 0x49c4d64e11e6bd3636bd0d731e3646d2e14d16b4b47c960ec9054986956491b2249741d1b29)
(br 141
(k 7 11 0xb94e9825ad545ab5c889115351a2adf213f11474c99e9e4324bd3d864ad51a2f53e8e92d16a7d0bd2d6b28f7ca541ec8d1829f889255e8b54b63a4dc5f26d277ca8c4b4c12f44b9829f08d5abe6aa2649da5a1ce6e9f62afc5d9822d6725652529a23d557cce57acd)
(k 6 13 0x2228d296f90275f2ab26455a8e235d1825a9355054b51af53d47447d7acd1f26487caae464a4cd8f8b513248d52bf8ecb42f5225056a156639ac469325ea3e4a29aab1825ad64cd8fa3b03))))
(br 98
(br 132
(k 6 8 0x12f648c19a93526e55cf5f32712f649f2224f9294c19ac6c4697a4dc2951a4fc6e7b1114e6188d55849cdb3d4b54b29)
(k 7 11 0x4bd3d18ebf98a531b146558ada8cbf8e92993c1c0f266c7e620792d67b398e89ca5a549ac2965abf17625a9954b36530307caed3a324c3538f955853a2cadaad0e141476b6ab46d462ed1d5048d97731176f95f827e362649f5dcd45dbe59b0f0c310e8923693be44f63693ad413f2743aa68a17e9ec6d276082ae1e872b6938d78da8e7311))
(br 93
(br 131
(k 5 8 0x1250ab469332104ca86423364f2924e334c326a7ca74ff9292d2fccd9484e95594a82ff30e4333)
(br 135
(k 6 10 0x3e59a8f2fc2757a469f23049ebe53f271f288888cf6362741f29daca545653a8db357a649472b6a3c84adcf556770999086d4748d1329d98911608bf4f5f2a7)
(k 7 11 0x49c9891d27e4e2f4c94851d24266ca52f1b04693a77182a713a978f84c93e46c7c52eee484c12d49fabcf6362d447d2e2649f60c864f1113d4f9924692e27c2f4c999a5cc10bd2ae962ae7a66be64f0904c636bd4767a1314aa4266c9c98ced3f9492925b5911a4c5395e8c14ccf4a0a52cd4863f03)))
(br 143
(br 136
(k 6 9 0x274c113eb513e3055613e9b2acc153c3cada4e09d6097a7b2349f8da8c4688d5288d29453a75862956a2243d9862a4894fa758321)
(k 7 13 0x98a531b48413a8ea42b90d6bd4b852c851b2366b5382d672a70b930452ad67a6b1928e9e45e9825c96a9509d2e52952c845eb35360bd989e4b53045493a29d2223aa75aa544a54a60c855703066af53e518bd2e4262bd6695d36484548bd609dd56136cd48427d8219a2ac9b9cd657a774e826c3caae4660ce460cc4a0932608b952c854f0f))
(br 148
(br 78
(k 6 8 0x23641e729689b95593c1e42ab10740e7229caaa5c4ba4e421268d1ad4ab9043a5c21d970790907969550d7070cb4690341cd72152afc2aa6b284359572d8392126ea3c1e06c3)
(k 7 9 0x84a0f2f21283a5446a4296a949691a4748d5489536992ab1222428d549094299ab9103484b7a07095299abf08d5491141e721528d08d918619b54b031864754307908850d27c986979b4619933d07c9ad724bd8646c9b2846b5fa3612a7))
(k 7 11 0x1332105fa66424c5239cc74988b930c5cab2a59084bc8df307043aa4bd4766213e4393d21eba66d65391393357b317cc3c4e8b91869d9092511a4ecc49cc761e49c529931b25e187079a9f217f1ba6a361217f230e66bc6c8ec0c5ca36043aad6b23156f9478609931b98c3c7c99230d1e23c938f9959ad7257d0f0b5a69f32755860a7c8d25e4fa94c98dc267aa7))))))
(br 102
(br 95
(k 7 11 0x2e5092925c8c584880a5c792e6828d1318d84f9722349f4e9febb908609febb31682991328482661e8dcc5098590946e02bd0c52ee2e132bb13a4dd32c58789f24c51a6a9925a1229f18a4ca8e630b0d65bc0636f92060ce8ba0e8d205461f29b13649c0c8d92697085cfd262368d62a8d6e2262ee0e9d06d9fa461969d2ee0f030f67ca2e1f2935b9134bc6d3329)
(br 135
(br 93
(k 7 11 0x79112c72e41ed8e46c9741d3f350975ca36990f26080f28fa3a6b3112f094e84bc248b9354b88d5bcc636bd09d46e4228f214961228ec7079acc6e62b127251d1731c1331713e58d64f245d1b1b9884ea36990b993a369f9a89f2dc4493256d4f5bc6cc705d4f91a4ca765af9)
(k 7 12 0x56ce68da09f29b0469cca320d130b08da8df2c5236859062d44c6b68fa5d36b12663d8b7079989f2b126a7ca75360b113ebd988bd6083fac4b728df33785b0c12e47c25315e8b5274b90bd4e9729f112b7858929fcb71253ca7c4f5470a94e8ce8d22e9e945a39e6628f58b2c2de1662842cc52128e85c9562c7))
(br 90
(k 6 9 0x40489176177272731b80847aec2dccb44cde12bd23641c9190183c0d1b92844c6c5d952ff12e83b1e4227a970cb136d718e83c969b3784ac406b91ade3646c80ade5a2ecc54b612f9)
(k 7 11 0xb111b58a8c2c606cb16228c51c04c5146b1818c5122524c551c0636b704ce36b1808bd4a50165828c6b80c6d6e11b7c8899f29d4caec23693948993e5295d8a0a345191af980ade5a9711f07f27e130b5e881a37314a52112e0f72951c2562212b1099a173784a8c42e6e84a4223e90ac6822c6530361885825c860e0ca41cbb4d84ac58e18e37ca441c9794a6576a1))))
(br 99
(br 135
(k 7 11 0x27498a8288a3496b249692d4ebe49283cb2e62117210f725aeac446a3a2342347b4a8549ed7ec95d89cc743d8479e576f903dd66122fe62a54e884c951d58ccc475464749aa23475588b2ad4a4251d58b149c89cd76622ae6a18658a744e89d2875d84a964a08f5288f88aa46195b51ce63a26aac94a565f29d0a528eb28914652b165b0b)
(br 150
(br 133
(k 7 11 0xa308d558894a9465fcdc292852a54b2f1562ace60ab9c9762dd5329468b51565fa75f22fcac9cc495565faa54a33cab0f6a9295930923a1134d33d1a2acbf474aaca451d562769321d7f59528cf17e55a959303)
(k 7 12 0x4b9875984a951d3e4469f246d1364aec898c9476061f2a12d43e8d62d512a50bb7ca7612cf097a949ca128d899138eb1465956548c35d94d236a533c9ba869dc1e0656d3b0c383a9497c9e12534c9272a6aac519165d8a92ed57071925ba5c28576cf116122369528d4755661a96272916e5a956102ab2de3a2adf223a7ca5c2527cc6e9647642ab23a929f2bf529090a597c6d9301))
(br 132
(br 155
(k 7 10 0xb50c57c90116a50b3c2555612a735096b0ba69b4649f2326165886d20258c6d27a69f42a455949558582ae529c9745899e85c9485c46da1566d33c2fcdb0b28a2671b49d6ab1a6a345591a18646aae5242c55b0e222d4bf2adf2484b521653d5665afd4a15d7c8a135eb252c94a2aaab6c45629d)
(k 6 10 0x1579d843a96672909311a7b9d93317729a7c6c24e7d26695a3693a3562234514a91b51b295f80a7528a72c4f73333d1b251765894d80c6ebec9))
(k 7 11 0x26694a349d16a9c93a94c2c9cc744e6161396bc2ca6a228ec05560b124cab9bc2c2c6228ec056a21642d013db0485a02b512611a7b5489724d6ab11f2129a7cc537549314d582ab5f94503eca5015496b4d13985a035d64c6c08b5aa95624449496a5fa9450883b2d7e5aac53a2a53520f41050c1e6e08552c0d130bb32d3b075fca40ab4ecde53114685292511504156a14e99e888b516a5d80cde3b21))))
(br 96
(br 135
(br 94
(k 5 7 0x1865596f0b1462ad86a713147d869d06f1ed2e147312269ec9d5623f5944c3ccf636bb)
(k 7 13 0x3e68a05f16a9b88a7c5f9115da645fa963623f0b23ea703cc453e4caed72236988fa9ca070b23e5aa9c4caeca08bb889f2c555cf430c5654abf2ac4ca26162ad7609955d058b2d10b96a4230c5faa6622ec7b0a584a730b1566585f5da7c539392ed5650b0e6a2ec5faac5d9ec5390f0b1764f50b0eabb5fa7c90a3ec38893d4d52d17e4c844e6a5f55aec28cbb96b0df29d))
(br 141
(k 7 10 0x97156f913213b014b54a5e899294bd508c51033d294bd5ab5c406b24069a27ab58885ea5c62ad53e0a6a2546a12729ead4accb61642cc512b012032d7cadc274c54f90b4c92f13b3326284b149e86d0ff2da6c044d8b75184dc5cff0b528808bb0e6c59ea7d0b8889bc453513796c2c294b796c05f2bf)
(k 7 10 0x85aac9ea942759ef909d4b94655af4267174854a7c92188afc3169613eb59e84f54a5ecce2e274cf446422ae4f370cf31433d2e4bd0b5fa7462a16ab528cf2ec6b97693a75f32d1213aa7a9689ba4731156accb4678cb1ecc34ec854a0b728e6f39099946a733e47314257b03)))
(br 93
(br 135
(br 141
(k 7 12 0x4b5112731d11158911474236228e9b56f3f26a2a6221cc9b1592267b4f8b8889934f1326483d9e57a57c4f97a4cd6e3a7308d325129b538b12f4399528d4748e9b56f311923255913f352760ae8d2c537112b6aaa731d9e93527627cbe4dc463e972722bb314b6161dd5922eb199856e2289ab3394b63ef9)
(br 92
(k 6 10 0x16b3d0b14694e4ba763f111f29a8b12353d93c244f88b275324444ba75624fc83cd49e859ad8978fc451b2105d4f28d9ca425a84c95b46ce53b1d)
(br 162
(k 7 11 0x2d4c327c5a8a93aaac9e8b596be44c4fa226adaae5ac9055c44fab11390de79a084f94b47956799a84f6beb39e47364884c5d2727b2d7c861c249e9e44267a8f0f99e92147eb67388a344956a147a0ab32513d47c44f2039cc62317159a3c9612bd1315e96223422f5b51cf26f08d99cd5f21f33d47c7c9625f0a71ec58a3e8e8f9e6229d)
(k 7 12 0x11d11b354451f0704f9cc9ca6a9e98d4e4f43cce5354b48f2bbe413f1f88a5c8ea5a03fc248d2764a2365b478388fa4f390a33f91e5f96f2d7c91313a3e65b1f4b8458449333d4ec844c69709099ad883a645fb245fbe686264649f33da7cb6faab))))
(br 132
(br 150
(k 6 10 0x4ba0e9d2ac285128392e0bf83a859e41c975bca441c10a3dafd42579485096b4b4784b8fa912d556c905f94647a362e17ea19495645d272b25fc1d3af9)
(k 7 10 0x839cd6e8d1272dcab46be41570733cb73eac41f273156699293d93af45599e7c85ca144da74839f56213a25e52cf20eab2663e636446420e67f29e99a8e535546afc5a850afc94a3655ac4fa16aa725c45d272d8b94bac48d8e6bf4690744c988a28739ebe667170f64bc6ebe0fea711b5089524556f933c5c89155c1c5e917a293d4a522999275aa5e96c9))
(k 7 10 0x2668d90ca44ce431d2722146d2868d14755c1e4227e83c948390758c847fa7e83c756b41145162b592a52c91565b85fa4cb712751cb755d044ec9b49a8e254a35bca51a20eab09d4b9215bc744b93f5b8972dd47aa8a912e9dacca5322fd932d)))
(br 90
(br 135
(k 7 10 0x7ca3aa0a8c2b32d4389b20d470b0a38fa7aa714625d3623d1618c9b08525e7a8b8dac445839a1d5613d88a3a8911d9b8ab46e72f951b14316361fc529f28385852a744b8f925d3ab14dafc3e61614a4e9366722c839f27f1119191d7ca3d62cb)
(br 129
(br 103
(k 5 8 0x1091239c8a723ca384af492a4249612b125a84b249c93b32d394e9fe22d731d)
(k 7 11 0x41e4b0912eb121246d21237099e88d9ae0285a944ea162951648c44a544b912c91499ea42a511d4783fcdd4a2424f9192eb14d88dc8c9091d80a9546d7084a96164744baf44bb244ba960248ca541c27642536128758b2c8da3a22d1b9191d14e28d13414863e29451a2616272bd12d4ab2421ca344d0444c76021471d62822d1a2267b2547447dfe8dc844f66e9094d8dc2562b7))
(k 7 12 0x2c50b25c4de16a324a22672808c529689296a5162979ec6c529072022973785a9485be546296b11633322f014b8338a93f8e6a53e45567a978dafc2c4a508f58be45e9927ca5e661930129ab193b2c5b94d23693af428e7b11448b120258b25114bb5c35e4a4b499cdc58a4288d2d162173721697d2d462c422e7aa5c45134b89686491a7ca3e9761296b90459973da6cde4ecf)))
(br 100
(k 6 10 0x14584a720849ae96c32c41ce12bf94a349485fc6e6207f61c7e7224b330e68dc042c48d3f8db2984d34858939481570735afe022fd8b2d)
(k 7 12 0x8e94acb0a6a5a6994828d4b2d858a30b64848929d0e24ca751ca51a4b49fa8e3ab714b10e51cde522173726e7f21d562431d87b0c4693aa685bc864687ac42370109d92865d665b0b5292508d276cb215881ae024e98b2d8e8a2c6c29aa52dd1b090b2d2d555294591a745b8b74690725d320e73b52cb652bf))))))))
(br 100
(br 120
(br 101
(k 7 10 0x5d9a64c52927a83c0636ff0f225caf43854cccb53599f2305bc3c4f636ff5d85596b0367817a5aa5e5e6b2fe031d0b741e3612d3fcc6061d51d0ff3d879297b90343c4a844ade7b1b3dd6a10687a54bf25243d32f71065fc1c4a441cb52a5f9eecf5d9232fc94bdd5f0b)
(br 91
(br 133
(k 7 11 0x4ccc494929b6a349892957867ce423dee4aca5315daf447caba7f295d92948d5e15257ca5ee27323879311225a8da93137238dcf44a95219ebbab893234c510733d7695488cf1368d0cf4d8a1b3d569563cb446d6a55d3f8997e236b519e8b28620d0f9899ebb15667b1d2b1d)
(k 7 10 0xc5579013161e43cf72bd872325221f239e9018e854e7aff27b1d5dc6c538af31c9ca36972ae3e48d297b8ab628a6ca5250db2d06d2f48da3652ff06b9ca364b51ba686b1331f9fc7577130ab2ee3e05da36372914b98c7dfe1368094e67a1c67896a6e3e953de462528fc4cbf2622373194a0225aab12e9b2ee3e12eab13ba1a3ebb1ae8b67a563b03))
(br 131
(k 7 12 0x94a5a2772d63c2c6296a2fcfe4b8c542d5e11396c2d8eab1ee42d0f57913024c8f96a9453a365255c2d8ec315e5390131556405fed3125053a34488da7b94c4dfe46c92d2c4a6da2666a44cbfa6cccb19862462617e9f99cb62e2344a9ee89af45493e244c52ae63a5556554368ff5933c8d0da954ccb616bb)
(br 141
(k 7 12 0x8ea5a95808ff18a2d54f239eaac29d36558f74990b42afc859337f8958b8a1c2dee2269725254e7a9888927a6d538bf23b134bbfc20639cc54e2450f7bc2c7b92e3dd13174caec89895808156d79ec064629b3d4c43153f2722627e7f4cc6d29a8ed5c3c8d6992167a9713d55b5dfed3)
(k 6 9 0x21667c0c9983f94f1d1263fcb6062530b7bb0c0a74dc7e0689b4c5f88d618c3226a55790114f1369889a3444d1aff45c8bb3d7630c48e02d310f45c9da66ff33d1a1eccf4aaed1f25)))))
(br 132
(br 136
(br 105
(k 6 8 0x8717a2f6525b4bd62cbc1ed760db2912f4562c4c6188f4f9561ec975d861a34a55385acac9bc6d273d10e618c38988f32c65a1c9f14a549ee76f7)
(k 7 11 0x1b652c321e36b2c5887d2ae262ac36a4e162867d3dd0b65895885296526d61abc8588dac45b99f3d558a6bdc589ee67cf596b518630cda15549c2c4a65685b0d1ac707b4289f2c56a07330e1e950f6a2a1e8519eb59e85aa4cab1569f41c2ad135896acf0b654e1e7b3e88ba3c39adc5a8b730d8f0705aa1eb923e2e44d6e970931ccc33f8c3878c3639ed1a08f3cc3c4a88f2acf34b3dc3dc4d7abb))
(br 133
(k 7 11 0x14b31ca515e52d7663be463b3c24d8e162c73e57627aaf2ed0b1b12946d764a4bd5792d63863ca4da43c87aecc718e6d988bd2ac89962af17a55aecc77c8bb136c767adc36847bdd4a0fe58be47b91ea533d6a1334b62e5ebe4cf5d88bcf4252f7968ab9ea955ecb)
(br 124
(k 7 10 0xc55bc4c0bab13150ac311799b2c5b91733d96b522661b1c5353d478bd2ad1b62b4c9ea3e958bd33e6654cab12263c4d6e2545c98e8d156bd4b60e43c2167a12b3d2f66717659332765b9338ba3462af636bb)
(k 7 10 0x2356f0314244ccb14258c1cfa09150c1c89add1a2dc7ba26a10fab142aec2dc4f55f1b558af618cf0aa86b48cf54d42c6c9991b14d42cce6a948c344c61cce5b075d84bcf4cf2c49998608f9ea9562af0b1479262621b69a8f5495e16b2f4bbdc9992e1633367aed9717))))
(br 90
(br 101
(k 7 11 0x3fc4b5275590f011762ac44a561628b231459198c91aad630f11d58858c759e4b4679631d808ab16ecf85c0c14a5152f432d28f80a622bc46d1f31859534bc6795d5c8cf141a1aa74d2f4d347c9c4c53749c6e22f7)
(br 91
(k 6 9 0x44496a3b0142c898a731462c4d562366307d8dac4639567cc4d770f11b11b98c2c8f9318dc4576f72364d88099e95559317f92d1565ecc49ca5acf85835d1f4492333cb0cb6029544c67ac63b03)
(k 7 11 0x9f2ae7227c85aae5abb10e404c555b4c88a3618f1b4d8c733e063dc33d0b639ff0706f858b14f54d7f82452d7ba5e2f1b5d827e6280bfc62a02f912643c1c29a9f62a020d74fc6e7a27def1169a14918931570f3de1627620e9f39a670f222f75d829e470f0a7919f22631f0bb98cf5fe2b21ae7b2312af980c6c475233597614b96c05570710e978ab21c27c932acf235c6e7a1232953f3b7bc45a68f)))
(br 84
(br 123
(k 7 11 0x4286d4cc6e17311a632c91c2cda21f3132c938d93163c44618659870f48c43e373d858c32470b948c3186699ec46d7646d964a5866d137619fc8dc3c5d9861874d46b1e233918632e2e1075d89365c6c5b90f5d8a565a3cc706d5b8b79194911e4c87f31d1b5918757838c315754c92cb52ca6172d)
(br 129
(k 7 11 0x131263232461774d1768d29b235b99729062c8c8f90e97a2729a6ce494a3e89849adcaf98e55d949fa0e41d77294a8c344d8b1d0ab31d766285bb1e0220e65aac2fd56c59185d9861fc915592f4ed8f07063aed2ab717e4ab2c8398b23948c71235f9ae992729197eb72022555694b2e172d)
(k 7 11 0x89aecab1018ea16930ab30e161139cc745b9871111d45c4ac2ce618f0b45e66445873141d770f11b0949ecab96c1d8a0a5c1d1b35cb60227b0f41c628bb31673138e8bb24e8386bcf602535294753d62c6dfe44c62a1c3165e899570c54b94f459ec6c538a743c3e22d3)))
(br 150
(br 105
(k 5 5 0x32c7bc3c62c4c5d957070f75c901236c557857c05f285)
(br 99
(k 6 8 0x42c67a165d98633c49c2d57071135d897a2729679ee44cf70cf55a5616b704dade267c85c96e891ee296362ee0f2933e1685)
(k 7 11 0x16e55a44a516ec506d10abf809072dd8b2317f0b12341d8665894a4449a64c50cb94a94113359ca828b90754d5794a1616f70b78985b972226b741d56918e8ab2fe162ac55a2e7ccf44c956bf157130cb41d3e494cb8b862c1d5622f1b20eab4c9e44aa1646e2e85878b745c87894a84948e65c91e993691b41c28652cf48c2deebb)))
(br 156
(k 7 12 0x8e9073fe2616e55a545b90755c4c5b91355be42de970b87aec8390b46c33e3b035bb1c4f423d4257af616f70bb8da1e2ecf723a7f85d98b1d89a5d321febb3dd960c589c74478ff57956bd83b4c2371f33c4dc2cf75b9a60c5a6c4c7f90f88cf448e2248d2985bdd5e2530343c87d2c889112a70b87cf43fda629aff81a1f13129858b6ca45093e4691b36d14c72370f88bdd7685)
(k 5 8 0x1ee22697a4b2981adc3de1ecb1171175dbfe621768d1a6bd949f31b)))))))
(br 124
(br 105
(br 138
(br 85
(k 6 10 0x1e43cb04919ec18a5e9e67a0da3cd7e5612e6bc8c4457727a5a3c123629e52e63a271b0973c85ac8d0e4ab2c8da4e2727d35c9ea362f47d9cb1440539439ae9d12e6b9ae46a3)
(br 97
(k 6 10 0x5398f1314f230da5192b48d1e48d4b28daf25256918a527a66a9ca1338d731cf61ff332a6a6cac66c8d1e13a53c8d46c104c8a343ab73d52e4619c87a3c43d2e5711)
(br 79
(k 6 11 0xcd32ca2cac275831309d8994528ab595cbc13abd2d64a2f4bf2d62219a8f0f69d6094665c8c978b532e462645e99ac199bfc938aab36464e45ed145098b4d1263f92e53d565f1b)
(k 7 12 0x1ae13a9ea1e2265a37231ae889968dbfc5f830542a09d4873f823e3ab92aa6bb066624e9bc74d751811e65d54eb1d35d8e2aa875acbc2228f2aacb9589b32c899ae7b1559584dd5636939785799c4e6669711ed7065d1d1e6b92e6f13a275326087916a9b4794665a1e4626c5552f1b0ce112978daec97976a59278da3c3592f4041428799b5d365db04529375ab2dfebd))))
(br 128
(k 7 12 0x48cbb4e99a0b52746ba5c8d57070ff1462f52da5aae0e28c4e946ab16a296ab51af62327096b06766185d9572d8389d95727021d3ac13358655cac28c51af6a62548709d316b6a355c8e7210f2b156608439469d09d3caae732388c3c60939668de335260af9cb35fe28c968c162afc91a7696b353e314952964ba6e93a8d571b)
(br 98
(k 7 11 0x9789f2ad831311d55c1c31ca308f28d7b454e96a60c4448d5617e51a74b5888c30a39caae0e48c445399e93966a7c9eaad830f0bb05951ce4b5305562729d10ab526ac13353e22612e53cd59a9f99939336531b226978ab60866b0cab8388d0a397a8abd0a54dc2351eab95cf62224c51a52ab15b97a7e3709)
(k 7 12 0x139306230f13e619570910e5a98246c66a36c14f8a6c24cd61830d470f11d7f8a3304bd15ecd4fc6c4b58648d255ec1d3b330ab89939334ab4b60e17a91049af6729d126cd8d866b0c83a369384ca483a360cd94c6dfe51d274444ed1e658bf88c3d133fd1b4f909445132230f22644ccd99c1d8627284c4c84843d1b098891360cf556bb))))
(br 135
(br 93
(br 91
(k 6 8 0x9e8a331e62286ab96c2c18717a28af23cb109947b36a72b23e8ec4c335394b6a627296d4ce6122469127315396a629b51a271b)
(br 97
(k 6 10 0x4cd5335cc725a4d4559334ad1f39539438b89a8de9d6bb04156798f8ab1153c8479e49555af43c8798ba7657110b11e4cd95a6707)
(k 7 11 0x1be62cd47637171968d8a9d1d1146e16bd18288844e770732cc14468a05fa744bb358343266a3c1c51c45722030712d4d6af0b0e65182ed6667178da7c85a0e1c451a266f1134ea17358d89aafc8da4ea344d822c4bf12a5a9ae1ec99399e460839a9cc712ad73d85aa5441a7a7947d4c85a8e22ab)))
(br 101
(k 7 12 0xab2dcc722e91b34a39fc5596a13d2ba64ab2f49e9d582638bd2e45b89f5e85196e8d4ca242e53e7566c2c5a9234b57e12d55ad47f518c311ea1adc17b398da7d9b011179e98e17b4510b98d751d223155a895a473d26691c5491cd44798f312629ac6d9ab1)
(br 97
(k 7 11 0x41c1563ccf657111112ad4a4b50a2ac509571141d3ac709918b395b899cae0ecd0f26693d336160cd4794622a8f5e9e42f47d8aaacfe2229c9e4b923cab156bd07995b354e14f39227153352d11543946ab1164e515439358991f4cd1551a853ac1)
(k 7 14 0x1cd9a63a26b716a48d8263c44182668e70b5bc6c22b2347d6e45c98a7217b394b6028fade3627c4c84e4cd3050e6519a449ce6e5c82659b310c55ece52d8dadc88a72c785a8c0e71114739858456229cc2c952162358aa322a62c4d6a25a9cc0458c7c8fa8c4e5463156f130c55b8c546d1113b3951c2d8e18aa30c52750e4184e67ac5275470b09d3144ea87155fc8c8fa7a50539273238ac4d82ab))))
(br 132
(br 150
(k 7 10 0x31c4f99e55b0424d5e244cd63adc182cf4885ab3c5b98eab9c8bf2acaf4fa8c5599a1572b14255c2d5e42d8ec31178a8a3051aaeaeaf0ab48b1e1628c4b91551ad59ecb099c1e2e17f074e899c1d722fc1af2541e66a3678a3618952d4a33050755855cac9498e55c2d6ebb)
(br 95
(k 6 7 0x26f0b19652e169111515b51b16369f094a8cc7859292163362a9f8dd542359e235560399472946c6eaabb)
(k 7 11 0x8fa8f130a38d9570b0830fb1351b3c5596e266835892b67b2c3797a32c4ea8d9e45d2723d562254d2f48f19a7311246aad6ebb16e2bc49b1c16ebd9ca8e162163692b4eabc2730b4eb1d8647c5b863a36b749939115aa93ecf51c2c2f6726792b58833512b7106b107d499533991ebd146cf8ab2d6a2dccb30494a2a9e8952c430d1e5bd2e168dabcc709127c4193f3985a8d5737)))
(br 138
(br 90
(br 101
(k 6 8 0xfeab2464bc7fd2cfebd14699b3c9794a558999f562c71330b78dd2d7a4cd62bb122449610839bd35621e45b92e1223cd556147c6d7acd)
(k 7 12 0x30452d8eb711e608af1271b1134d922c75bc2c4f827c6697b399bc2c1f53e80a3a8b8935ec6d6e2969bc2d9ea3085a46a314d505239cc4d82ab14b2c51116252d571b47893b3d1325b0b17a4f896c9d571b51845a4b131572b11154e562f6731b0cd858cd8dcb56ebb))
(br 93
(k 6 10 0x25458e2ea31461b56f1315324d1b236b74a89318e8dadd4624c334a38dadd2e16e9555cb4494a1cb6161432589849ca449cb636bf)
(br 99
(k 6 10 0xcb03ece51d5ba2624c5b90e4e59ea385835e970b44d86a109328e160938da16a565afc4e4d78583693a1f49d4892d57d378ea8e364e626ab)
(k 7 11 0xa3051a94bd91b2c99a262dc4de16cf51889ccc4e9aea361a8489a3645c80adc4ea7c4de16cf51848946a565afc4b83faf49d4392315785a46af49e7a899232472713a1fc9d96c6d7e1221fe7248e027d2f493a6e2730b96a469d51aac1ac49cb5135b8b71721ad7a5bc8d9644c5b95e2449f51c2c17b010818ba7d471b1465785566e938db2d7ecd))))
(br 141
(br 102
(k 7 10 0x85a524e602a317a5b962cb06b8081ae72bd65828e02b72668b8a35baee5a9716e2ec4bb2d7a32cbb05eaec915b9232ed3f0b9882261618e02b796ad40aaa6ea34fcc44f9332d858a7132932ee522dc5bcb602bf)
(k 7 10 0x42cb50cb2ed6ab1080a8e5a202635aadc1ec9ca8d3a5a88597680afc859768090b404bb4ea8e5aab0cb808a32ed4207d80a8c80b2d6a31449d3717b3980a8d13558a1a6a4f9770b24b015f89f0bf55a744e97e5596ebb17e32cbf528bf5b9232941fd4abf55c065ac1))
(k 3 4 0x2268ba0ebb))))))
(br 103
(br 120
(br 133
(br 81
(br 142
(k 5 7 0x1314f48b11a1ce872d0cecb0c32f54e23e9bd658e53cbd05f244ce45a656f39)
(br 148
(k 7 10 0x19e5e83afcb70a14eaf45298a2757a2f50355d6e830ce55822cf742a648d5b909286f70be4bcf75085f5b99d7b39272a594b4594b16f578495731cabade5b011ee9685f4e8a1a67072dd1a19d073dc41add7abb)
(k 7 10 0x4e6032310191cb44f8fb1513296834c5425e9bc56129f4069aa527252d1f5d860c254a0c1accb44057e60c2539408c322f630fac1274f71763de732d4ccd49a94b9885365e91a62992669ba47498a9374bc13a40b066b1747e125c5372022dcce7bc8e72bd)))
(k 7 9 0x60b0c5c97e5ab2c6089a94ac199a2c1171d5b843a75962dca5272bd60c0c17b3983996256a50c34fa72bd6096af7055ade5240e3ac714d8b9ee45cf75e894bdd964552d1338aa62bd2965fcd4ac8837b97f298392d0a126d7b291594e63a40c3de9ea5a868394a556ebb))
(br 129
(br 142
(k 7 11 0x4bc950932f4c32ac50d56bf4e8d75da6431d5647d76a316a6393909948d0c519232d5589da7e35e86955d85aced16b71562729722d6a2648b19d462242acba5197e590ea2eae42ecba518ff5fa653acb)
(k 7 14 0x51c1d4d52852d473914628d97315ec8c22cab5b9962645f890cad862fd570732d3a4ac23586a72ac55add8e32d074bc8311a62850d1f438be8d5b9860ce35c7d7b390b730d324bcc35294329684916c530d1a3dca5c257b011865bb5d4605560e5f4ec843e8a34ec7c1a4c390851b5e3e8d2f57729))
(k 7 12 0x30490a2e0f271ae938809232783a8c8e9173dd322f5821ef293fe0e13260bfc0a339cd51a26441af5fe13b2128cbf94c1e66bb17622ebb4c80676ba94bd17af780c8d461ef23176294bd5194d2f5ef176085fa7490a9491bdc1165ec0646a312b29652c72ee0ec32421820fac14c85f4e5015ea8e461334eaeca394849c9791af44e89d5d89d5eca62a1464eaf6121465ac9c5f96a5dbfe3acb)))
(br 90
(br 136
(k 6 10 0xd20bb34d2d960691ce96bb28e1625cab28e471512b6588326ea385834aee2709023c9d41d2d9685a46f7)
(br 142
(k 6 10 0x1134856ec716e2e5964e49c89cc8557070ab3fd16b713a4e556a327214ab94592725d394eb2e46272a31129c913092c7584d2b70809757211e4592eb952b2e5b03)
(k 7 11 0x24635cc7858aac2cd781d246589f85c2442dee256cb12539c2e122566b92580c2e07591498a892aec85b2dee083cc521419ae4f52580c8e0629acb24a52c419af37a6c2e12b109728d963fd7648d0b24715405ee42c65c8d0110b12ecb91ce60632c4e546272a39bc2e12bd)))
(br 99
(k 7 10 0x22a84cac88982ab109214c16194609151c55570b15630c80aad4a21646aac89a16bb0915d90b40c89a16a355c1c15691468915d93b276bb2ae0628c89aec44c9548aae16b7948bb2ac4e4695d91340d3955a8c44cd22769cc0ca4a731348ade3b2d)
(br 96
(k 7 11 0x1130a528e061471140d9723051ce44e57a1464daf53af715952861ce57b03918f709d5ea8c519112730b7bb0e6ea1139a5a2642d23202a55187928c25d2751c8e2214685a9451c46121472304b602a31172191a9606ab04fb2d0b84898c2c85a4680c54559ff034c8ab40c5190380c2c4060684b2d4a42c939eecb24613f23aaa02a310a2acfa4eaee22bf)
(br 93
(br 150
(k 7 11 0x2844a922ab048aad2ab721683907848ab274b98e8a103692303558391225d13a48a4d430721681b2c89a1235c9181ade528d0b74d61628cbf44c0db07122b75584bb2d074ec0e3a0da4e86948c4c4e8da48c2c85907122b789c5411cab2fe0e227155b85b9950a41d3a32d070573e91ab748c0e5299)
(k 6 9 0x41d1140c1971d81c847f8ff5884853a83a663a27405f83d553a999489d42e23150fa4e89d6589993b94c1d1a1f458a762309))
(k 6 8 0xc31732d0b14453613e5b22283a2c9b61c8c85891b0d0b8888b83888d1d96bf21642e5a2044e50161a2c9b22a142bd9cc2e46a3))))))
(br 127
(br 120
(br 94
(br 101
(k 5 8 0x9d25241e370b107306370123a41e36bb0b2a3a9d3f8670ea7f8d836a747f6997715)
(k 7 11 0x335152723499a9726294a024a51519b01938abc749ccbccd4bb4c559861ac48a02ab69866a27392262359b295dc1c1231b49833c0ccd2bd8641c94c6c83a369d1064fc5501698539b48999a972620fe46906cd94a2b075da6414eb58190306b559271b4b91527a9cc741069185ca55e4c44f5138ece48189320e27295dadc8084bcff156181fd3f15405a612b314e576c1))
(br 82
(k 7 11 0x24b6d16e455835d236468c31a642d7e61a64b94ecd41a6c30cec72dd1a20ed311b85afc9293383b0d3b29216698b712681b1c304fe1af334591563b0c30cb931e2ad397808b27da733a3c5495ca6262bcd31a68323669a7c99a37015fd349789983fb4e5ec30938d9a6bf4c822e7f1323f031371b2265fc2d6f1d)
(br 91
(br 142
(k 6 10 0x2ec974bc5d93f4893f63c4c46e0244c98c6d772108b24e364f53f81880c6d034b8971562372135a3e895789cc4c25e7b1b103949211b5333f5d9031571363a549e91a29cbb9c846ce51348512b5)
(k 7 12 0x226bb42c8dc0480c542ecba2ecda668c547d0b23e47e42bb4051b411766393935cbb36881a36752068da5c4a98a40ccb1ecc32af0b3aabc55c9fa366d4aaee7a244498ea9521646d3f49889a5c835da659a1271b25c1426785b1c3363701206d7081ced4b4590b9f856d266d126918daed1b29))
(br 97
(k 7 11 0x4a67a9d3342848997ea9334485333aa7652202d314ebb0a794a165db1d1b071294e92923a94a755ecb30485a5220c998fe9f8a9154a4d32be7a1fcc125e8390780b4c2d8fe90abc8aa2683aecfa1ac7f29cd311336a0ebb46897c85314e46b88d1ae53cf4d624c8322d7f2921642cfe4bcbf99899c1e43354e8bb4cc53977210755788199d4e2729fa67075dca59a99)
(k 7 12 0x314659829d4e4628639762a57f4d2760e27a9515785a7597290d31573faecb58d80e29794c4c4058a4d5135db4c85b1e0e31d968d0b555e362871516a6995e4c5234e9dc4552ac765c7441e026084e92b150a59fd2180a167715e405a707658818699aca735e373d107aba5411b292631d8d8d383c84252a6c6d2e0db4d83c4d76274c113a8b1264eabc8d91383aed7e99)))))
(br 105
(br 94
(br 138
(k 7 10 0x4755e6b2ecab15610766ccd760feab2ec61c46961a45a8f33d1af2f0f25096a4fb36368f2aa21cbf336d227c9ca22bb3c8791b44d93e7f169948cd9caed429925e80a22a4933111aa91113753509fc438ae5593eb59cb0413a4fda4b61e4da1564fcdcfe2028919a19c574788343ce56acb)
(k 7 11 0x19a9916b1113a6694b559770715644576c111d4e976334b580b2c13260c7e72264cb94c0c9489741e724445dca42028f6b9012652e83ce53a0d744a0f395a93917649ca44b93f01668bb2731f405831b))
(br 82
(k 7 12 0x1112d446d1162b04475324450746ccb0cb9ea3a46c4c89120d96bfaa9ae9d9489f35c993063e1af29224a90a98ec1c548d74753a9912e5593ec162c84a089ed0555a48a127652494a5c1c17f47908c33f96b1132d064451b32d3e46cc125f116b94941d110bf368b93f90790a649096a63b2e3b15)
(br 97
(k 7 12 0x272949772530455833446a3aa9949ec62a02ab0eabb8398226ac14bc51d762ee97110e64755266977074cc8413a669d60e2863a062a866e6731e221ec66a3c898b99799c578ae2fca5b34cf3715e106cd5042bcf6459774d99c1d3315)
(br 144
(k 7 10 0x80976388839ad0165a346291b5d8c53887f24c80a35971d09d07d4b9aebb13a54b14f66589d12ebb27d83110d71dd3a1dc5da5d1a18a5d9f48d12e2ecf646d3e9d9a87725c60a2a9f8891512e6ba0ebb3168220e25cd78daec25e3683b163a99)
(k 6 9 0x41c2357680c451d2528ec0c62a22276524a511809294051a13988c7c2349d9cca62613265a744ca3a46aa488ad67b1b1768093ea086d2765224e49d76504eb4b88a3b15)))))
(br 129
(br 95
(k 5 10 0x216cb12585832d5e66a662a5e8b710b4eb2c66c6e529123660962bb242484b55b863c55971d)
(br 90
(k 6 8 0x4745b996bd11e5b91d65ac42de3b210539265dadc21e165db2d7b39176608419768eac5960af9e8bb20d624e51a8ea256f41)
(k 7 11 0x15e1d4bd60b0c8fa2a2bcc185adc5b88aac5964a494c5465c855e11e2456ebb05d922b70da48b2e2aafa0885a2a2ecfb4160aac14e339ae97aa453b34484ea2f4ce2f5216bb05864548598a914842561653890a3562a90bd9ca162f62a90b043d8b129d16cd5b9211394eca51519a48c2d9723)))
(br 102
(k 6 8 0x46c50562237395e97ebb080a7e362f57e1418aa42b15ab2c177293045797699508af5f8af31cbb0cb1969957afe2ac3)
(br 99
(k 7 9 0xb732d0730432cc1a1a27150b12165dadc44d7641aae222eccb10730626ab093858b75d8b165865d0d1355c5682b522a484c146d364842531b49c5596099c560e0fa938daec4988da4e4224c41a3b438ab2d621831321689c5485a2a8087b08aa4526cb94c6d56bf)
(k 7 9 0x254b144c5b88daae22444998b785ce57a44d332a562b52528891b4c91b2371307d83ccd62bf1562fd271f69a4049397341528b51565f96b0b888ab22655996b5273235e832e72bd1965590b4bd7b230998089f2ee6a404bb88afe36c1))))))
(br 97
(br 136
(br 105
(br 138
(k 7 12 0xa31768f51c1f5072f10e63817a79479fc47c3e7a28e1b49d1567db5a66421fc4cc843590ec797cac47946484bf2b826490abcbda3a24ce182509525ea2456d3e28d4b80a744fa028795b51b150e26c8f2acada8dae264a50ba35cda8513e9d538439ac33a6c3393e4bd328b13a528d7509ec2028713e9913ebdada8def23)
(k 7 13 0x13a9b27aab1393067b2b0fa2e51a09f91a968d2ec5daf4404a727e47394e8a526431d1b39548a28b9275372312f41a0247d774b60bdc2ed5662862aad295285ca6441c834acbb54ca441d7654aad1a24c8d107a3a46ab07b419772911a15253cac53d2d061cd3e182a714f075da653b2111347e9a3067a62889a3f4d2573d5282ee522ee971314a83cad1a1832b0a3629ef4b1122968f3caed7b09))
(br 135
(br 133
(k 6 9 0xab639ee9d0ab468f721cc72aebaa912b3697a2f4639b66231cbd52c244e5312e40f29d4c97b377b8ab63c544e89d438439f42a50e9d5585089f28cf33711543aad7ac1)
(k 7 11 0x45e2ac10fe579526087b4548ad1d174ebdc1174e8bd3c887559fc9e97255a9d822750147d8e18ea118e8d20e0c73da762a60aac8a8a7c56d65c84f48f8bc56a6639e5772b0ab9e91547d7a1e4ab11e55af54e29c4394eab2853a28a21d3a7b1722653a8b172296874ea6def23))
(k 7 12 0x4a483aac5e93a2c51d04599d0e85a758e1aea39182f6967f12380a8c1fc6da3aec4eb1d565fc5418a6d2f441a755e63851a742432b4eabc94a2a29a449b49d85b1d42217555fc24848d78a96d146bd9c8a908b9ca02538a348445d153e9d0a946839b057a0674397b394ea864626ea92468584c99e9665a7454851917234ea7c9bc057ef7)))
(br 133
(br 120
(br 96
(k 7 11 0x29ca32747509d51c5c21ea34eaac9e883668ababa7d8a85199c7f0fabb9685b1b47f0962ed467d14696b369a0af80a7a405467d2663fa1e1166551a748b91751a1ecd9aa64aea821469d9a9019687f3dc51a7c456272b084a9315a3a565c9d501a6a9448e7284887d042069b0914a9594391d262a48c23ca120613179a84f99abb176a313d28d1e5384ed0d0f0f28e8b965879fe62bd)
(br 131
(k 7 11 0xf7132cd1154b5397b85ea0cab5d9b496a5226516264cd5dccc2f64658d572665a264bd8a89d4a40df5794cb6025d88d0a72249d91a646693a1f49d334ab4c8f755d1b290f791af672a3101528ea5583ea8480a945da728d33652c7)
(br 101
(k 6 10 0x4de3aa31465493b033dc559325ec3c274af334f728e5228e3a8921e57843a249d51c8c4e90f10f9eabca30753fa1ef74c90f3dc3390e7ba8d7b15)
(br 91
(k 6 10 0x51cb5310a346887cc59a0bb51cc444cb45794715a6a6418f392ecda1769966827e6da6aec5d8c55198f3946ca46384c9b52325a8951c74a0a6296a3a18f01476522bc2af2d80a8c8091d3ab1e9aa5)
(k 7 9 0x8096c4e952670ce274b6f722c9a94a4c5152955229d9a7f2c6534992f62a1573398e13b4b4262ea512d4c97b238089bc749489ba4d354c929534abaad02891125393a4687ba24a74c93729cf75ec8e72a3)))))
(br 135
(br 96
(k 6 9 0x21d172ac4567a2e65a6685dcb496a74cd9aa644ca2e55a9450830a7a2bc5099d9a8313e4d5425b09d50a8e6e4f443a8d56bd)
(k 7 12 0xcd2e498a2a96a3ac722a668a931e3a18eab26e5c956992622062a91af5473907f35ca5b48892fd23468b1478f745c8751852cc498a2aa31418aabc8e84cd654aa90a1a087319cb70994ea8e62cd9b89d2a44555e8f10ea3558588b746a1c52aad8f25132558a52ad5e4242e6831509b1fd3b317b85ecc4234b10793fa64bd98cdd9acb))
(br 95
(k 5 6 0x25a918b78ec0c8a8bd849094e899c0652cd24a8a97241ccb4e883ccc849378aa8d3ef7)
(br 85
(k 6 9 0xa328ebb0bb51b1c9b8529b6965d86393f37518a565851a94bd60c24479012ed3951851d574dcda8f176a36093751c48ceea926e43b059703)
(k 7 11 0x2dccb28c267394e85ea524ece546f71465b85bce46d7bb3428e2a84828d7b3923b2d4e9030a557977090bb4c8bb5bbdc48d32cd11a3de468e8a5a6576a394812ab730612af1325b8bd1d5830309cb353213e39936bd60bdc206523dcc1335323dd7a8ea8e6e2248723a5d88d47436aed6e83ca45886ba24b1a6a3a4e45b983093a83693b150db092728528c9691d8aa12b794cdd8ea1)))))
(br 142
(br 120
(k 7 12 0x10f48e7a9d29448e068797e1a6a72ec9d8988b0bf3f94e4ec0cd397a644e66629c4b69a52ca4a694b338985ea4aa6ccd2f48e0640c09b4cccdae53c8e02252a52f4998aa8c879294054644d8e12da6a7f135d828c35a2e27154054ab70a928e66147232469d81851cb74cc561ecb)
(br 105
(k 7 10 0x12340c13b2340d139c853c0c585294dcce26d4f1597a6489898a47398791348d2f8aa8c43d3a2e481ca45da64948a346932a99684e956c5172548b92ad1a4ad374cc044a93a5087140d4a4e4714690313a4996533299090f0b94cc84c728e2b07)
(k 7 10 0x55c1c558b7257072ad8f15055c1c55ce62a999392dc5198f31455075dc3c4e5295097e51c4b521a3c1d5616e83cb483c3d7643c448a3559073ccb58e25e65855b1e0f2d090d1e0e20ec79cc3c83997234e899b2c98a421725598e8d9cc3c2ac55a664223465946ab9cc8c558a332c8f8cb41cb794ce51a2fca3a0eab4ccb55303)))
(br 135
(k 6 10 0x26a8a84d4f2a72ee7ac1099a2acd3dd960ab5dcf51527aa520232dee5dcd419c7f9599655976bd60d0c7b85db0456583014565628315404589418aa02cd14180bc4274f14dbde4725)
(k 7 12 0xa1202bf17e146ab60977150c1959465d8bb32c28d7ac1558a3052c0596af5fc2422a9aa760214a5e99a9b6093335c29c6b9288a94a60d2c5293560a6e6701519072ac4968f4b04c902a3a5c048090160a0f2b57853652b72264c5355eb044b52989a67075dbc432d7e0a95b901519ac5b9469b918b716e27525306034b0609f6029b129a6836a664a60aede2f7)))))
(br 133
(br 91
(br 120
(br 142
(k 7 13 0x9b2ae36b50895aabc22419e068daa487a368aa7ebb20653e3650e1e4a4999fa2c1ad128aabe7a2ec5aaaf0312da1b1ece9521e24d6abf15e4553f5d98f1308987857c5cbd11657a65298a88914b291129996894a6f1509b31d124a4992a4a1a6e8946cb69a4a5370992269e1368daccc4988892655735cf63605f4ccc4b1c8c4d932156af5a83397c7346a2672a3)
(br 148
(br 93
(k 6 10 0xda1b65a9512220d32cd1397b94620d320f6ab96c3da8d2a52c0f639d0e965b12aab20d22bd27e31e0e3344d99a899b489b1c83a8e9a8d)
(k 7 11 0xbd23683b3466957518bd2955e831437b91620c5b57875126bd126459eecd488cd12d4a98a669743de0ebd17a62835af446a8446b14cf4d5185099a75050cdd13a6a358f392ae16d9a12639c6c4699b034884a86b5ecf44ab355e18aa1d345e8979ac42b1444d0e9b1b08d4483598b4d52d5d4612a2ad4b2d3358f01))
(br 94
(k 6 10 0x8795e51c8c51a3e25eb52bccd282a6a8e473923e306724e419d6a51cbe9b090b5132af286a3918a397c54304b5246068784a92220d32cd5d91b305390be36a2a8d90f2ed8299081a6c254731)
(k 7 13 0x40d0f4fc349133104d9b576488ab638629a49ca25472d028dee87a03230db159e8af0dabb18236a8c4044057e931068951a165a4b42265aa346889091819ee5d94687cc59a09b20d824699a5b19a0e71b22cf7454ea5d9b44f85f226022ed391132d4051a1125dcc59aa3a6a641335d4568224628e5f1516a6394731a689109951c044f8a380d340d2a362d665aa5))))
(br 135
(br 136
(k 7 9 0x31cf717663c544191b2ad7663c244688d20d76224bb55aa4418e64387ba257a314894542266291a2a9555ad4558bd10eab91855cf4bd41b04368fa468a9454c14c85ac747d234424d24c91ac511abb559090ca29d0255b057aa3)
(br 142
(k 5 7 0x1492241d5564caa45197f2d1724ca9298c544557663857a2444a648aaf54739)
(br 94
(k 7 10 0xc1022682c1b4851b06932509966881aacbb334a360cc42664a156c124ab5a48c198c54559762245d9133d5a855a1d3d608b51731510255b05467b8bb1cca3112b50899ba0d9b390c1989659c82d4c155d964b09)
(k 7 12 0xb53048d88715236aae4b09028c8792ad42ae4aa944cb45a925849254c59ab111a10a4698ac7132bb96828cab4c962af13255aecc78a896a2a69115a192d2364a89113395a85a64a2662b3d146629772d60828d1337051a3512c72e44566e5ca659b41))))
(br 90
(br 132
(k 6 9 0x4f44ad132d2aa3dca34fd349294b15e11f15419af37a6ac446d37176ab9e85dd2c1a62a20cd7448d758cde9b110835384e55eab448895d8a69b446cce29acd39a266ebd)
(br 141
(k 6 10 0x549766bac4bd123449531d2b28ec04a6835e6e91c55621cd4b2eca597191c557a2c5154b63b4926e91c44888cd1774b14f230d666a257b39)
(k 7 13 0xa3246a5a6e55abc4b556bb13626e67498b15d89143956c71825a418f6946cb45d9af15156588ab51c75124b4c114a58846cb69a5e92d8ea2431d62a998892a8296a3a8980889096a1d12a524a5362ab127655c769227655c7491a969baf6730328288a62968bb24a8ad0452cb58ef7)))
(br 95
(k 6 12 0x2459b1b1964586d2821164d933154fe529166875405830304b573414a522f70998a9018d92942453c9fc06531b669292e45f26e062525cc55234b5eea3)
(br 85
(k 7 12 0x146a9052cb546c11225192d25a94d2c48a5a504bd4a511a5a5496a8d7624488a54a5c4c4b576a363c546397620d4652c4a92552cb44f4b94a94715488a529a8e94d4762a2bc8eb1e5a9505f96a8d522f462976a360c0c608910a5aa92a6d5789563883405460d736d341b491579015190163a965b09)
(k 7 12 0xa312918a859c952f71221b494a46061cc9c9b44a536917b896c049c82fce6531b51b344a9ee25af7578bd17af76091d26444c2ba0d2a7bca576177151325ea3aa08992f67248c57c54629772d94c0c122bd9c8a1ca65af71024e66f095181b6129314d4a6728ea8c52a3a2442351d4489ca358aa30da48a4c41d1abb94cb58ea1))))))
(br 94
(br 93
(k 7 11 0xc110728d2651e23151ee24b1555a96b522a0f3356093926215d9620d834727260cd53a28cc155828e621e54960cd63608aaadae7bd0c3d8a73de2a1ae793dd83531eea388c3c4f47b9ed1e4f899a2641c543de2acb0fe8a90f12a7f98b068e1467b9ec55a661332f95ecd418f746d470715616c7f39847a56664191751b066a46c7bb2c51a267bc1d26f1)
(br 101
(k 7 13 0x2fc1e53e43c3f90ea355b048d80f3314249aa47394ea365ca7e1e21c9b09d87a7c49a8d7ecd1ee8791b0ae43c0c22a8fa0bded23dc4d87755c3e9246d031570f9c84399b390a539c3e12b50933366e304cd4189d5f8336469f20e938d85719c276468781848d3ecd13ec11314e52a2629f6697e9d8788aad5ee091a74be9f1ee83a4c83a468aa1d46f1)
(k 7 9 0x50a6c23d56af24687b349c91184956b512f13acd22248e7222682f75084e50e9d21e819ef3713f1b5ab0412957a4de23c4cd3d824526af09357bc497a3649b353216a27def1526e87c24989015c9019493743e12cd22a528f73d89f979334bd31237352672983bc546bf)))
(br 132
(k 6 9 0x2ec92a22ab10149956518c7103a6ad4ab6b8c715541ad597371265d8bb31cf61764548bd366663d5596bf11113a2ae62cb41898aad470f)
(br 138
(k 7 12 0x43c63831cfabf116b59b8a32d64618ebf48d0f246b58ed241e55e2ad7663865cdc6595e6b90e8f1764592643b1c92aad6a28c63972cb66d045d90631d4243c9d2ec49b1d7e13a875a85d0b543daebb1524eb1d571109328d8e5d9230d763a755610a3e86f4eaed7f29)
(k 7 10 0x17691a4a88bdc65852a764a263258e8a313a832ae230f156475262374d292a0c94a68d743c45ee23b1b2461ae2ea3ed32524a48d5643b2e064c51d156cb1572510e55c461eb514119663a37315a8cb919310bb28e632504fc6cc798b2e1ecd)))))
(br 94
(br 136
(br 105
(br 138
(k 7 11 0x28e08f2b9e4a325687a1ea6ab0cb23cf28da7c65936aaa722d6560ce870678da6cd73d8b546d261af1b4fcbc26ccb28c16a9b4794622597410b528e725ccbd0e19c33a1e80a1c4e8ea62a5cd712e4d946f73d8991e46093a3ca253f23)
(br 132
(k 6 10 0x2769304bcf54b0795d9eca346851c7c51b143daeea6ab0a326e726b89c9aef74394528cb549cbc1e51244d76146616287323dee9f)
(k 7 12 0x7b49c65a0c3dc3c3dd263dcf6bb11f08f3dbdcf29f1235192f49c3fa5e362bc1ee46a321e1e21e51a352f4049325e28e467b0f691a7def3909313ebb3dcf24bc2ed1eab21c4d926f744ad424e87a255621e894f83da249f5d844aac51a7e020eb2354c6bcbc26ca3918d7979ec3993a4ecbb47a7deec1)))
(k 7 11 0xf709f0a16088ac256ab78da8c47e1e8991b08fa25155bc256a29d0145582ab22a1e501156b18789743c0f29f878a5a1d6a10e891e4a355c558243deecb05596f4b3dc2356e2c557095a943274274798a89d1e583531820f315306a6ab16e7b83ccf4b109f60bde761ce2e4240e6b744ad435cf6790f2c1a98973047b51c6e1ebb))
(br 101
(k 6 13 0x91c0636cd18250577151595a846d762469f26ca358cc427cf315237016694120211b3ca8d769f60c3c1334fb061f09093c56821414ba2b015f88da8e1ef7)
(k 7 12 0x1093c4475012aa3348d80a3a930c578901669157ba7c7b90962a2a948c12aa46b34b504bd0e52f180ade36a3057adca3848455298da8c91880a3b298dadde24550160aac3dd1512b5bc256a4945586f20ea699b0480a1240426651a7e6b096096956c9ea8d3398c6e1e098a6a53e52a3252994b9334c4525ef298ac6c4989a94f94a8e361329f99a270725699a2a04c8f3334fb36622669f9ab05e2bb)))
(br 93
(k 6 10 0x4ae2a1568d848c77b8f74541ccaba9cf418a89a9d34b122639a3636b50c7a18c716353958952c51d1835308d7b9cc25cb59ea3a46a8e370f)
(k 7 16 0x1467d090c762a8f94e4858a1125388a9a58b3d60c3ca988aa4d8e2032354d8222a952348ac756a3dcb123ac50657bc8c306a68eaac3ea3abf0f73ea3aa11561a41093ec553e29d156bc5cab9e834962d727e9a8ead48b956639014e50f7ba35471b23623655ad61216b471426088d51ce5ef1321e1530f7b91508d5888d7bc3d8e46c10e462a68f0f4044990f31d1b44963152021074387bdd6acb))))))))))
(br 124
(br 102
(br 101
(br 138
(br 125
(k 7 12 0x1a691857cddfe859d49b92e63a64b1a46998c7a1a1c224938dc5c23673126d35289321d4624c8dc8d2ebd0933f8264aeaf1fe8f9b88f8b8d329e85a8f3343853d3945c8c20d32ff63ac445c4788732cdd4611e4a9073757b0c1c54a10e4cb1c8b08799906970a661906af448c72bc46d399194799a2d6204cb1e66835d8a9c6d26b7)
(br 105
(k 6 9 0xfa47ad449a8c379551f5363fd321f5261944bcfa4beaab93fd0eb1043ccd1b49961554b248d1b3592f3fc10e615aa4d1ea5123147555888ba6e7d8d93712b5517a3f9f5fe146bd2ed1e9f)
(br 90
(k 7 9 0x9b9d487049cdcea3dc6143d84519360c7173fd1e4bd37498f711e63d3423d473943ac423e569189ba4c8f15a9c9ce2e25691a676118f3943849a866720c23d364492abb126ada6adc54d6e127395362e858a30e6930339f536b716e2247d49a5e3625e8bc6cf71558dc74a58b724e6f09479febd)
(br 95
(k 7 10 0x97a4e3624e5646cc79183fa645792ea52cd5423296aaa938d8af28d1b919ac3de56ab8c797851a7e367d18646cff0895e90f3aae53e06324e9e24ec6b93fcc74c8a343c49c6c328e6f712643b1d4b43)
(k 7 12 0x4a4ff31c6b1fe8f16e2de6e30c7d2de5230cb748d1e2dd8e2dc5bcdc588ea5ea3cf30f028e369f2944a51b569725ea4e5e10999a4e2e1761c54d2650f44ccd432369998e47e32931324ccd65d8c74986b8cd4d6e236bd18e7517221e6394441a656e46d635ea264697)))))
(br 123
(br 154
(k 5 7 0x43c8787521d6a24d7f0b0938da328791969ac45f9e22be1ec3)
(k 7 13 0x11743d1f21e5f9e2c30f187885bc5190c394c3d2ab723223d4387a9442c99a5d0f465655b843d0256b0c30cafab9222b6664ccc387add2a2369326685863216938d901a9add6a15b1742c466664651741d2287a172921687cdc80a1ec72b22dd0b398c6405271b52cb44056e26695adcc38c899af529286c3878b530c61a6657835ccc935aadc1bc9369ac4232855a92b304715f94330e1e69a962f45))
(br 135
(br 88
(k 7 10 0x1364dd3e4789ba7c8f32d5463a529ba949bad42be522ab399b929146b923d0a4dd4b3d18e1a6b931c8f11e798c84cb0cb9187293fcd45193e1e4b54d91e0fa9b236578f28f3888da3c61a2ea30d31e6629a88f8ca7d0a1e4b526e9f0c79198618c6f8ba8e7345)
(br 93
(k 6 8 0x69ae4c71e685946bd10209b40c5cb97992d4d51b3c6169f1459584d95e8315a4c9ce6618c73a19454a5e6b7)
(k 7 13 0x27c5a9755cbccc30e64dca618d2a15e952967a12e95194b58eadc2f5e29b8f317278a666a3ccbd264b9968bd17e37a6ac3948bd2dcaca862663e7da545bad48daae31e86a50af9c929ba8bd25278add0a4a54b3d0af4fa522949f798c717eaf4ccd5124e457ca4579574fbc42fcaf528af618f115eb94fcd4eb0b1864f8b55b90b29e9d9c54a4a67a095a2e7152b0c38ade8b01)))
(br 141
(br 128
(k 7 9 0x266fb1621229f2c4ea1c54b5529245d2f4eeaab504ba16b5498854f85e8fba7a144d84dd8cc626d7ab55b8b742c3796e4b9c45ba168912e63a4d4b2d0af7f8bf49919126d3589192fc5562ed34f8bf1f71712f4e6be7d98d6f45)
(k 7 12 0x4b8789a64baf4ad14abf17eb794a4c25c699f717499fe078a24a324d2e45da7334f85a92e7dccc24d2e78ca56ebb2467d9335a8931558ba7da6b10de2f4912ec51a7d1217a5bbc463afcb549849afc5aac49b8f1aba7e6b0b))
(k 7 10 0x9f8baec83a4701052e5e958b799c657615eff8f894abcbb31c3c9833309f13f57519575798e2769f26424c4dadd2abd5dcb616f104996f337d8ff2944f9275513799c75a658c4b98e2d56f33267175d893176bf3c42fd4a4c55558b4e521e3291575195e5d98f2d85899adc52a4c24cb79988730d4663bec51824d2aa35e85da556ef1176528892ed6e294b116258d3344adc4b9339b9f6938ead63f09)))))
(br 121
(br 150
(br 93
(k 7 11 0x1a651e1e8f2fc4750fa18938fa5c45d0b23e16d1f0f4c884a5d6f2909742a6a22ed3262aaa5e6609555602972fd462644ea7c4aaaa4a69eb787c6c838852de360cb3116e4e9c47db0498aaa9e9f627da6858b8b713a4fb045e9354f839a8c9b5ba161f4510a4e847becb7568fb21532c70bcc3d0a1f6b742d1f17a49847d056f018d98eb5)
(br 128
(k 6 10 0xbd07f52b0c2d4fb52b1c2f4b58eb4c55493a8d7a26e9f5a8aba6ea310249ad44ba957e2246b24d8e3eca328a4aa6c514c728ab5af8bf12a3051a97ab85056a9ba79ac4292a53ca795b1d5aa4d6f1b)
(k 7 11 0x236b721ec316e2957e698bf2de1293087a9427e1e35c9b8baf5a66381ae2ed33ed8624ca55fa740429ce1e894a45ac6d6e1595694a948abcdd122b4fb262834ec3d8613b0f26f1b5f8b72b424d7ea52d58f0b)))
(br 135
(k 7 12 0x314c734c4faec52851cf745588c542d7e1365153d4fac5a63156e0f25c93b1d13a85cd4aa84ece471a2ac4a2add767716234cb76297631cc318ab708f5896ebb9483ed8a85adc628a327d62d314598846a04b794aee7a18ad30de42d063cb0c4d98646d3ebb9aa1413747588855d8b118669a74bb9e861ac43796ebb8eaf4225368e85ba6c1ccf24ebed8616f290974ec742752e6189d4fcd5771f)
(br 132
(k 7 9 0x49b1cbb0c75288db14bb3b90b236c5157949298dd55265eafc30c47aee4e31cc39a88d98ec506535cb7498b75ecce3afb12746d3e5a93707135d27551733d588162938ecdc24d4a4d53f1b628b109214a42d54c558a4e52d3)
(br 141
(k 7 13 0x2969f23e5e9bc8fa5c2671d5ebec808808aac057ab5202267015ebee3ab7101047c7602935a9017db1c26f1d4d5262dc516aa9394a162aa9327628c2b9cc1b47916c529ceaf553ed265557b1d80afcafa3a0775894b490b1aaa4e5227242926b127658858b14fb1375a8791c56355498b50714692b555ec7602d3)
(k 6 9 0x28c45b1c5dad44752647c32a8d8628a5cd251f11ebd5d98efb093588c52ed3e26e9f5aa0e0935dca51d2960d74b3ec4faee925ed162ed3)))))
(br 97
(br 131
(br 150
(k 6 7 0x10669ccc31e4634e570124648cd62b72345bdc266af69aec5f9331ee5da444cb1c429125da8de30b)
(k 7 11 0x176f10a35894e5db4c4a5a629de24a5330f645bdcbb8c85d9ef1921e79106519232467b4ad0b53bc428c91ada5629d76d39aa14406565d8f7135556565dc3d0614b2921642d07357890f31487cd4458f7918c595d157e425394051d246999ec4e932478c5258a2bc4d72b26a2549d2643a9328f9584e91e7fcd666bb69abc2eda62ee1e15e519a72912b878b169ccc12287c64f6f721e7888f69aee8abd))
(br 96
(br 105
(k 6 9 0xa708f53889a1e8baec8983b95a9eae852024e847a75772d04acb6027b95523c43d1e9d5d89d28ca3a6e274a393a3e2abd)
(k 7 10 0x1273dc5e95e2ee4e4cc94c2def572022bcfa2eca7aa8af2ed1e1772b42eae16d0b13abba1826e3e8114e2be025da3cf30f21228abb93851a7416f0fa9a8abb968bb28d1f14645d275daf428d2a4dc3f9474d47abe2afb06f5e8abc3d5e4247b94f0f123b289f13eb7abc2d0a214a50f742c668a10b43d4e8524685abe6a2ec9994627ca3abc2e5af1))
(br 91
(k 7 11 0x28d27153dc22a85b1e5afb0bb8a87da164ca2456932bb9694510b448995dcb50b0f08bd16622154594a3a42e5af112d25a951ef45428950f65da3c448874a58a835788fa1296aec8f8c52254542c3c8a90ac722a2548f87abdf61949ea8a852528bb15e33915e31d0b7b8a325af75f88f91f84a5abb16352d4528e2aaf12d2be2ac77d8898a78c92956a144a6268bb15e34d)
(br 86
(br 161
(k 6 9 0x1351772d09ec2d0e4790b18ebb96823c7b3acd50a7911593887a2a859fcbb0fe1448aa6576c796bec55d0a8e8a542e5af1)
(k 7 10 0x26f0b07f4c90f1f0799aa5a850872991e26e8f3d895d7d2941abc4790a25296c2eaa43d0b102579271362bc44764e49c43c3c43b1c5da1e1958e8f13a1271532a8e3e405151274398e42a74638c64c842a3e2ebb17645d46939688a92a1354394c7b4e83ac048aa3e9d2ed1e790ea43a0d5efb))
(k 6 8 0x63ac45368e47ebe8b962650a70df0b428bd3298af105ec564617a9b878554d74b8b858a048b86f53a7462bc626035a055e49c5df6d3)))))
(br 105
(br 131
(k 7 11 0x5396a850ff9aa5a3fc871ee523fc7b21cf162abc14f233fcaa9013598a45d4621d4e3fd7745428a290f1711d4a4f6ff57ac410f232584e9ee2765a8726694a031708f8ebfcd612d5155f233d8478af31bfd76bd)
(br 96
(k 7 13 0x999ae879ee45d4e850c58ba3643ca6c64938c597c25011365dc5c8098b1b095a9c7faee328da0216c9eaee2f574293d11746d7680d54d70a72ee3280a3c2167a46e6ac59d86ba7445e8a78a364ed1ebb96a7c8a9ee1ae9d3dd362468ba754622e8dcb447bdc4792346e5b012aa6b91f154f8ff0f13fd1baa88ad1cff47a7d76bd)
(br 141
(br 79
(k 6 10 0x1277fd34990855396210b17988b13e8bb29d1e0998ed5d3710b1762ccc8b9174ec7d276c524eaba472d428bb02b927379dad48eaf51f0114e2d4bd4793749caac5d4715)
(k 7 12 0x29c45526bf0935392b29c9d9484dd27558aabc578389331d49b14a29fe0bb99862bfe029729d0a099aac5c4c9553dbfd5e1173fd15aa9173fd8a671f6bb042d562f0149ac48b91e04ccc5558ba4c8ebfcee2aab125a8ea752e514515268f11749d56522d52d1fe45d2755808fb17645d275528c49e462d48caaa977fa3e2abd))
(k 7 11 0x1ed3aaf2263ed260d66b902af918fb8bac489835d2e2e13635a7646bd10a454c54f9194251758858bed262267da74b113b155e8bd0bb7f9e2969ef1917a2f5e3132724ce3a3dcbb96c5c2ec7d07f24d727fd544d9768f5ec55332f))))
(br 93
(br 91
(br 150
(br 90
(k 6 10 0x14d1395eac68591742d650ad40c569b53050ebead22b4d99a16c71128a844a2aa3af95f07721515afd8c8ad34c64cd0b4562e2c6854544da257b1b)
(k 7 11 0x11a4891223494a44895190f4a55a65232859f611f5328e83ccca1bed0b8788918e87a674f097488975188963d8c94a2e27c736097b458da148b90f13987beea621e7bd4d1e42e5254cfb1f69112f3309b54cc70f1551ad3147cfb32a8e3645c8ba0f3309b999471b23e20d2258c9b5189b99c2de29518e4cd5350e1e084ccd1f5331c51c6d2e21f3953487a3d1b1024894f4cb1df715))
(br 138
(k 7 9 0x6b23d1f095578735ea0c9491311f5313347af51f9c85151ebda1c3c4cd19a6a2e58c5145c4a92e2d9274d8f8ff11f52d131b0f28f5ead48d92b049d35024cccd5e28699a3c49a671b5e9332831b1fe8994649ce63efb)
(br 142
(k 6 9 0xff5a8b55e831c0499abc448b580af636fb2862f5298982d672bd9985eccc57ca6370f236949328b895578879f645c9999a54409128bad63e286b08794c8799c8e29513330ad57af1)
(k 7 12 0x1fefb28615e478e72b9c885ce6530f2868c898871a1af6262133344c632641de1729031c3cf2bd8f857c4c1ff0999a2611b0b94c7d8af11268b84a94d42ca411e41a14af2f69b2b8c9330c199c5c8ba52534715ec4de222e24e9b57404bd133af97a21449a36531926645caf80bee3609b99c5d2911b31a5218c7311b39d5e2e850c68b88525652af11794af61f45))))
(br 94
(k 7 11 0x3ecb50a304accde2c12aaa296b1b4fd641cc83858f61834528b0f2d420f0f998a389bc53f4709d3c546304a2a8df62028aa7c9d854d3a8f3991551c5e366f1158c9f6788b5226f124efb5184abc45188ad351eb525c4562efb8da4c2aa5389347c6e321294ab0423b1724e668f7892f0894b89347c6df6ff)
(br 79
(br 141
(k 7 11 0x4c9468ca5c4c926bf2d48aa8a13242a5e6623f1526425e3285489194d52d5a91f45d47631e25f91907760afe8a21462bc66625c9392e6912a629dc851e296c5d4624c3491a45d02a31624e58a855ad34998935f89329a9abfca2cee3223f35315e247499cb42168a4cd1f9acee1e9d23e2d41d6aa8fbc50faba2a3dcaac5c0a73ba18998f89323d5e5b0b)
(k 7 11 0x1192fc96a3e89bc449e5e8b897bc478c2449a76263c4991e31785a8c9a9095fa3208f11a8ca167745879351dcaf7894321f331e30b96c1c47d17455722e4ff2668d8c93b2e423666898b7cd52d516769d42e1e21287a4f3b14385cb57e11f51c2c3b917968ff4ed178fccca2c4de2c1))
(k 6 9 0x4562ea30938aa0e42cff12e932d6371905798e361bd4623ea385c3c4551b8b91b7f9194bd173fd091471516a8bc6d26fb))))
(br 125
(br 91
(br 73
(k 6 9 0x35d0922a29b1f968ff84a5c8a88784a2c4c8a7c569aaf11d6285dd5f450b53392e6345c2165abd8085192d5a9012b4a34d23a48a64808b51e63a48af458c5e2b1b)
(k 7 12 0x12e1ff4d57ccc2be66c708b25cc651c6c2be72968514bd4d98c57a8e361e2af1062bd472d8588dcbc87a369527a8ea8e3e2651b1474d1471f23620d2ebd0994594653506af8aa2487a3642884a368aa5c8da8e3e4e44ad33a68a31070f9cc555eb113248d5e2644569aaf41811a84c7caf9cb1c8fbc44062a8ec6d46c5))
(k 6 9 0x2b4c12bc6095e18c84a2a872bd622c52f45d26a324e127158d982236990938dc5c28e6f4e88dc0526bd51afc96915404ff8d87fc6c9ca3685a8d62c7))
(br 81
(br 133
(k 7 9 0x46e5a8d11a2868396a2b0f29a224a6a73159b8bd101499132d8dad443e3e24d7a17b094288721f29628951068996bc487a5a25244cb5e2c704fc5c4989d16e8dc56c6999684989f4ecb44f93a8dc557abf)
(br 141
(k 7 12 0x8ca4d230af91a2e4541acdf015e84de13171178aa44555378bc052622e931375ec0445d261ac7d5ec553ebf1e28796a43d1d58853c3c29e1e24d7e555e31d94a3e2669f43c87ca44dd2657c758a12b4d0d6bd26e918931ae5b1d2322d4c64650f18abf948bf43d378bd160247c359a43eaf48ca4c585094987d5eafc109499634d3e86b408892063a45cbd8089ba2e932bcbd9cad62ab7)
(k 6 8 0x7b5393abd13e8ea4c8789ea74c5295e2d7126c70b131483ca61e21e30666a72ae99a4ca6b15e214d9496aaf17e932f62ab7)))
(k 7 13 0x46cc72362bd62498afa73450f14296b4d7b8b50b5579267d8a8f12d63eb718e5682366687b5d8217e5ab1e363c45ebdc47de23c50b0f1065a88dad57b1529a358b516abd16a41a145aabd132d5b8bf2b44d5555fc6c23eaf04ca52837ba14c5788a6943a09061555ece41f55eb2aaf4d9bad47bafe2a10b3331c831334a8ad08e9126257a0d0af1122bf0af9b9170e657af63621d8eb596add270b))))))))
(br 138
(br 94
(br 105
(br 101
(k 7 13 0x12b058d565687a142ac9395bc41272f3f9014bd3c58a1e48cce24c07d5897e9b4989b979fe6e1372f4b87d16a938bc7421e5607d3fa7c9325c4991ef703fa4e568797829e959f47349a5c9f099d8656878bc241f6a5a469f246878b8792d42d46743ac49325e3e9fe6eff)
(br 141
(k 7 10 0x54d5f2d34f08f55a5e4cdff4d099d25fe8988f8e9132fc93a2a749184f8aa99d269b97cdc3fd2e518a35592f498bb28d2f4781cd0ac52845a9467d25e8f4fc9c25c955d8d63f89327c9b97849ae45585b4f96928b5549abc9b5888e9fd7e49c3795549c754717)
(br 136
(k 6 9 0xa34245ccbcff0d623d77270b123a49a8e6efb047b0c5c91e87358af474f621c7b27cd70f71d4d835a3c1ae4ea355c8c6b90e2e4ce978438b593d2c43a3a6bcbd1f2b)
(br 96
(k 7 11 0xd73c4ff0953dd3e3fd2e275af6b12e4d93e285861333fd2dfe6726651e265151335e467b27a1ef2b4ce1217747295239389996a3fd2dfe8f10944cfe514a54ea8c358f61ed3e44d464e52b44cff27cd74d8d71366bbfd772f)
(k 7 10 0x12327a7bb0d1d42455c4c1e29b8ea264757226c34aedfe425274748ea6d1351cbc7f83993b2b528a52ad4651d2f0cf233dc619471bcd24acab52c9c99bfc9389e9ae5dbfe664bc9b8a11e4b543d1c939699b90f5395c251f25)))))
(br 93
(br 127
(k 6 9 0x12f49d134cc20e5e49cb11232f8d85bc951b1232f89c649e93d44e6612f331534bc4c89899174cb9ea0c25d229397bc44fd1b9491b9388f106144b5428f2b746e66fb)
(br 137
(k 6 11 0x24686a346d2f051b0ccf27c7b1bd3a50de347091419434b9428d8890831be869155808e7b20e869178adc15697a36918c8b746df64bd1b0791b47148adde293)
(br 107
(k 5 7 0x1270499e56f3321e304b77dca41e49124d5a88848a96790f248a556eab)
(br 97
(k 6 9 0x51c47a23170ce1a4889ac4e961a69e51f2721e2748f7d911558c178cf423e1e7dac4538a12aca1bc4fb8b847bee4ea3129509e2f7)
(k 7 13 0xb74cc55c6c8892b4cd6efb12655892947a1a3c27cab7da8d2f1463dd2f49c6d23271462529b9789b4be368792f11ba1a8c5bcf5e21333cadc888a38da6c37a36917dc744d9472dce613645154951335ba5c39936b52752916e45e16ab968cf49c51893cf51f471224488da54a342899abcf2b77d8f728c7b9d44f4ba34a54518b79995e7908fa17755b8a327ab797a364bc50cf70b56a45e309)))))
(br 96
(br 97
(k 7 11 0x7d957271f67889155abc20d3a788a1a1d570f10e338529426b4781434543a761e10e6b5787910eab0f243bc4ff4b14e57855c3c2b686f13fc4c879f69189ba84fb3c6123ee4e0fef12ae26a3027d22519cc438a326d229d5087d21e56d0de2f7)
(k 6 10 0x226cf0a13ed9e43c7ba84fb6b81f52eb789a6c848f1898a5a6e788f18dc248cc4d9ea32ac4b8ab4b441a3699cdcf13f8f113f370b52866e78b3d461ccb5256f17b9fecb))
(br 90
(k 7 11 0x8dbec8f0937da1623a93097a4cfa9f8d89ccdd1b11d8dc4d9ea309f84a3a1cc78a4c24e6ea3126ff859562fd4b28df623aa33fc21d4649906f121e8d946ab89adc2232d87a367f89317e1629b24cce25f373fc6c5592a45d7e0d2cf21c8da4e5e970e64389522e33e6e7d8ea8c126f195bde12cb)
(br 120
(k 7 12 0xce7ba4ca70f27f0cf51cbc898a6ccdf6578a19f7094748495e4a5ef1351adc5f95e2dcbf4d9562b49ba7c6795a535494fc9d130585271733c1ace6b748e862aab0b3e6f1d51c6c16e7348e9e254bf8e87badc3993343a4e1221ef72462669348cce4de371d0fe4dd9e4cd1f4bc8e95b3749c2546cb)
(k 6 10 0x10b46d1e5194b46d135baac51afc126b78d8a388bec2457e274a116e8dc4d360a188a758665850c453926c84b2c5fc2c464a11224fafe4f1b2465f89d87c4d46f7))))))
(br 86
(br 93
(br 85
(k 7 12 0x1ae619f635e871f1af111f6859a425cb7849fe618c350daf4b0d79a91d35d6e1cc5b96ca1a36698f896d5d0f2134b888b90dad749a546188f11ed750926b112d8b91722f1b8e8912e4fb938a1444936ba8c9c96a1ec8308b6bd0d422e49135d2713)
(br 103
(k 7 11 0x11d49c2e8d228e3a9b0c7519eec335c46e3a939334d9726ba5c93a125c90924e899fe9111eb9a5ad4509726b91f1a448a845ca4e4e46dfe122a189c64424c3a98cb4cdfe10699bfc33b0c96b5e962e499a371d0738f99649a66ff126d74a9111866ba14619aea132d6226ca1a0d1f2862e4d73396e8da4e26fb)
(br 97
(k 7 12 0x8f0c523e7231e8688899274f30f2a67f92745c94b5cc75191d46562147297b83ac954d2870f89a845b93a1fc912ddfe5351e50c7f99cb729a8fa58af22e6b836d364e8f1fe94add2a50c49adc3c90a8f5889c99ca6add438988b8a6a3e4f6108f50a5b2909d4090ac751bec264915b8b716e47c5d4d102a30ea4c94d49529a1c4c50e52f75084b62f4b3dc33c4d5e0a6b5cb79f8a1314d7abc4ca1bdd26f1)
(k 7 12 0x35c49ae50f12e8b83f916cb0854ba4d72444848b94ea4daefb2a64994b8594b3c6664e53d4cdf643c7f89194bec1269199bc5ae23f4d2523dd8f2d29a25a94c2d1b2969ecccbaf116204e5d2674d31bee122372f1439782663f339ebc499c3c9ca6635d621e4f19ebee3a2530f126f13ec7dc2c1a56a264932bde247c94a66af7dd3626b7))))
(br 99
(br 137
(k 6 11 0x42cb12bc57a0c0fb43a1443a856267a8c42d425b846df6a167a6c50d4d2bde27d89d33c28e161473910a4ed0df6871f6830ce48d46465628b0a34ea6d42c32728d9464d451c8cb646c67a8d42ab)
(k 7 11 0x7fc2ca196e67beccb0fb1114ec8e9e93b0c1fe84a1d972f026f0950c2d86f71061af232855622c7da748510a4191e5591942d2312748eb655d0d16a161887212ab1f63fd428b65ac44252735c84a1d62214af0ba3ed0b3791d40a84a711d42542b1618a11ae35d1d205429d1ae2863a84ac5561431d42c55b0d9ea3))
(br 120
(k 7 12 0x5b24ca514652926fb18a51aac62810e5d84c2cfb12e579ef1349adc535494b4a6a86874e89d3143c9fd5e14d43a14930b0a17573cabe7a35c45d0d57043e86874ea8493a4c62a9a2967b42c5bababe264a489d3424dae508d791c9424cc12d92343d17437b84094a85109474ba4258aa112392abc89a1613b657da4d46c310e21d8630d1d3fd3248cab10e21d5e7bb0cea186a33dd26cb)
(br 123
(k 7 10 0x146cf19eb5849af0b1465b84d9271967c4c315430b654c85d0d114ea6e798782d8f64db049b8e624ccf40a8c4a61e22c9b226489ec45936a39186799ca385a7542c32322866e4a61e24cb55c8c333d2d2d612cb)
(br 96
(k 7 11 0x3ec1fdf6a31fecb1363ed4665a9452d46ab050c6c89a5d3644d5610f093fd9625a2866f0b26f1b1432735c0bb192ad431351b3c938af7d927558a9a0ca991e7910eab87850ccc43c3c6b9331430f43a74cf0a9a048f3c865a1d564b4cb2bc11f17579e5f67fa5857becab043975429d093d2d42cf29d463ec28d571f1f6af087a1ca34ea8626c3)
(k 6 8 0x1965b86293b4b44d86a10935b81fe5b4b61bec0cb97a970912655c4d6e32d2f44c4b537858ab6583e94d554d34b8da8d9eb5))))))
(br 78
(br 81
(br 73
(k 7 11 0x1570b09aafd225285f956c78ec6c22ebf8d85fa7e173705caecd7898c72ee37190d751d2f898bb858bf17e9f1174dd7f1d172bb8dbc493a3a6b89bc7636d313749d8634c93aee8e2371d49e2e45daefb)
(br 87
(k 7 11 0x6b236a5083529ec7da168707b3ec5162f1b69a7c226d3446b6272a147c7b0d380a726ba58bf44e1608750b1d170879ba2f117db0c3591f45df6899098591f44e6a31e461aea528a6bc8e4a17f1731e3627c87213172472710e41b1e22ab)
(br 80
(k 7 11 0x9cc250ec72ec43b5c6b89ba6e1612309476364e4bb35c609366b87b1bd771989b3c9c91d2ee12304bf13937b1d224388148daeab2267b87b21c7d608889827d5161e1bd250873d9753dd1337ce4a4a4a9c9752222e8fa670949c29c6799d0237c4d76073b2a6a91a1c9a845146467b087488cf1f68745e125d21221c8ba46679ca05ae34c63bec639a7130fb3195667c463ac3)
(k 7 12 0x42449d76b935c8e887849236baac16a6097f678591d8d9aecf0fa7d8f71ee9f156c72fe8624b236bb0c8b8b935d3e11b3ead59e424439356bc4d563ed8618ec31e255b5e471f0cf2ac8717f1b3ee1227d7218eab2fc27eb6d310e8bbed8711020e26c734c4399ed7588d335d7233d762ec1bd76fb3c48893e6bb4d8685))))
(br 96
(k 7 12 0x3ec5ca7cab27ac31725295661cb455ad40973d922cf5d9862731355c7c6b9173fc9125ab95d9a644cfb1ee8997ebb6793d2fcff21e91c4d5648cfb1571f10e4acb5865b0fb6386bcb5a634cbb4f889bed9e2941654b1917644e1e63bec44e6644cfe55e1e14f577bbc46b9f63ecd73d91ed361a1426c3da457607f1f4918dafc3f90e3dc4d5610e35ca73d87521ccf13087339233dbdd86a1)
(br 136
(k 7 10 0x5fc6d23558bf15641ac5f6c717e2fe96087a5cddf62e4195f650ac58e43c339323dc8deec31725a91d18f0917e5aae455b0e5a2e4558f2c3878cf22ec3172b11fe1870f31e3a5ca644f9265150f31d1761a3df6bb13e2949f9391b7f8fb61891c74ff1ff2f1ff1b4c891abcc30b19b92e63c74439628da5eff3d895a4c5aa7c4390f3c887a5b0d1ed3)
(br 141
(k 7 12 0x2bc5da7c1f6935dac4508f749b3c34d7231cbb8f8c72ec2ec8baa69abdcc748afc3dcb15d98e698bb0fac73dd7eb9498bf0b12fd8eab15699922bb1764fa664e58ed357a644058e0c757ac49f698b94647f8b126d9e8b98efb34d7685)
(k 7 9 0x31c1434b638af78b0c939fe588588eb191fe8bbc58635ca1926f7142952c59ebb1453fca5c9d862bc4bd5395a4d4ad31561435fbdcf1618c317eaf15644de2127435fa45763fcc311eaf256a56985f878c7d2d17e935caec5cb4e5e99)))))
(br 90
(br 142
(k 7 12 0x2bdf65da36b109f26e9369cbc8b95e528699771749845e369311b938a52be6e3ee2ed3172bb4f889b4d56093444fb1b67a8c8d84b576518cf99beece25abb978cf2ac4cdf74d89adc2bd5633cab4a91722eb7146cf9789b9d5172dcb18244734b96e9ba4e36cf5f867bfcab272579365b25e999337dd342dcab24e9e2dcab33c967f9175291b12655b4d3623cff2dcab57cdd62cb)
(br 150
(k 7 10 0x6995667b045588752b2c5d88da2e257254bd0ed35288d972bb678a5a3c69976a355c9c4bda625e8745d9614697b4cbb4f8979ef531263dea621d8f0b2a663bec3dd8ebb5b93313751c2c5bbec28d0e20c999ee919b972cb67869a8cb732d5709)
(br 166
(br 62
(k 7 12 0x23c21d06a3212cb1464e52b65aac11340b052e479265593746d13518f714b9cc24ff65b3c4d946067cde167dc24ff2571341adc22f1b69849b4d1e49d1311f8da26cf34caf518859f7093fc7f8a38dc4d6e9f)
(k 7 13 0x2bc5da8c21e12cb084ce52b65aac2e51e519093fd96cf11f0f749a3e872be261f68312a97a26bb7f829699d56164cd967da0e12b70872bd465b857b04cf2167d976b719ecb7f89326c398fb32d0ecf236899f624caf44ccb3ed061cd76b722626c7328c49946bf33caf8582de3699d2cf15d9272fccf2ddf611b3ee6f1169a7e125d))
(br 62
(k 7 10 0xa32dc8babccb0cf22693156af5189b28c3ee1289a4c91a26af5b89794b46d9f0912334d6267bfd97391a6658c625ecb438a30a344e72af5b843946cb5581472f849fecb67b0444d465b95e658b7236659135b98c97a1ccf4286325e871fe89adc65946cf226ab608cb247450d397bfc1574969c9e235d)
(k 6 9 0x65bfc51996872267f90f43adc2eccb7f972cf127888af2c4a344e4aab047996750d3479465b8ff65a1e8e4461ea5)))))
(br 98
(br 142
(k 6 8 0x17f1b0ab51bec2fe362fd2344d56226b70a1558af5ba8df6c712a5090f11f2bd6efb3caec4c83cabc6193955a8546294ab1625098622d3)
(br 62
(k 7 10 0x2168d88d9ae93215e2a305b9ae8524d4644ca346d56c714a1ae6951893a8c89c7d56c1029a8558a7e3628a9ea944990a29b3751ac435d27518a358aae22d31f66983ca4d235590f3ecab5356e13ea309345d62534a34fb4c4049fa68a344e72ab8d897146bf3ecab14a5892323c6ba4ea355b4e220a37dadc89a7a1845951aad82af)
(br 54
(k 7 12 0x23d76538ff34ca11ec52d1169a3d5ec318e29b1169ac42bcd30ff4aaed1eab1096395e31dae2029cabc91b5d5635d9e156d7156bb15739157111a6285e34d61a8c30c41c243eec684b5d46424ff63849942f13ec53542c31f62851f78b5d760c7a6bec5352aab0bba6a855eb7111156b75798e24c49c45a62ac9317e2472546da61cc92a232355abd46a5)
(k 6 10 0xa331c5dbfc5d9a63ed46d71a651b0c34d3e608f2af1263047916ef157857946fb08588b4c57842adcc321ccf51bc6123045fabc57b4d4b3d))))
(br 96
(k 7 10 0xfb12735e6e1aed35c95655caf47ccb2ae324d17e619965798e28d2f2333d8087895ea314241b0c88b4c69a1ecb7b90b1fe8bbec978ff88b4c329e2c317e898832bd469eaacfe7d0c7265f66598631d563ec28d7e6bc2c26aac4be126bb4c2bd2a1ae7d51b0cff2d)
(br 105
(k 7 11 0x24dae5fcb4479066b8af9e84dd1e29655b5d46c331e5b2525a4f8a114628d7e63a4c2657eaf8ec6c1568f3f98e5190f1ae8ea8cc730861cf435d7228cf761cb50a3fc4b947170d796a1c43946ab0d7979fe4990e55b1c28cf74c956c336c4495a1e4f42be2e559b68a28e6d31dfe22e9f1331b62f2b848a32fcc72521d5299b98e8bac63acb)
(br 99
(k 7 8 0x4bc65afc508cb5fd1c6592788c3c61a222ad46d71ee80a5e8d9967d10f6598630c24d46ab9390b32e121571128daf2d25a28cab32e4628df632c518cb5f98c518935fa64266368989351aac8a2accb236888a165ac48d92365afc4a49965cbe6f1d)
(k 7 10 0x11f89adcc332c65afc5b8494f796adcc31868509f1174de371d5fa4d46f118650885a8d7e23c89adca3558a12fc5fc2cfb16e51aae2214689aac245325588ec5d46bf8d8a1266fb1fe8ba16bf17e55cb4479174b92d508c35fbdd96af)))))))))
(br 98
(br 120
(br 146
(br 137
(k 7 13 0xb64eb5ca690e14242d2daeb715ea51424295e648a12bd4ad315e6494d1ae57c5d6ebb03d95a5baec5bb1ca3508c728d1b4995e146932be7a1aebb16e56b1c275aea38faac508a6a857624c458fe53a153a27414b4b3fab55e28485049a85ae5d9b45792652a743ca1252ab546c3)
(k 7 11 0x518af35d76296af2eca33dd8615652b0452d866ba8da7171335d9a634d4a126bb34d5e4ac7bccd87070cf51839a768d15e9d252b727657b245693a8fa7aab5d8bf0ad57cf410aa3568934eccd862944bd474ed3e529568d2762aca34990a57cf5a709))
(br 154
(k 6 8 0x6191f55c3c84c2c3fca52be16c12163fcaf5d9a610f579f427cbb5188b2ecab87a75870713e2755628d9e146cf0c15faacfa2ac11a9f34aedfe304a3192d35290f126c927c3057e4eaad5f1b)
(k 7 11 0x146c32aeaf091addae0a35ece5870f17a15e42b0c4995eab0856195e3eaf67230caf568af60851a4c51a14bd10aaf5bc4c6192747d56678a9a8f132530b5e843976bd978fb2ac1e57abb126938931c652146bda1b0d5a15f0b0a3859f71f0bb4997a28d0a57c4d6e47d0b23f2f4ec37aaccf10e3ed5e2bd0a1571f46add8309)))
(br 132
(br 142
(br 105
(k 6 10 0x13b4bd1b1fe12aaf38c1c99a0e27e369e8bd2d65e8f14a2545d23d4214b2f0e647956950ab3f98eb130847986a10939eaac1f526b13c8735abcc5096a2848d25f5d308ab294d74b855cdc79bee4ea3)
(k 7 11 0xadaad7ea321e2759249e56c316e88a36fb19e139ada8d562c458aac58c3c39afde60554bab4b70a545bccbf16e4cde6a37db1c19e73518a3272b77d87da4d2717e7379ad48d91b799454ccb516a27cc317ab799d7d923cca1a222548d1e5e73d09f79afe1e17a35d5649d86a3087aae7a35e5eb709eaf64e61bcdf6bb))
(br 158
(br 105
(k 7 11 0xa72aca515652992af13b3fcab3caf44e556a3095a96aa295923fc51aac398d7559b51a09f30c87958879da3c10f3b4fbfd0b1111a52956c1085538a529ce628ca72951e22e9306b8e68d9bc448baf556f3)
(br 93
(k 7 10 0x7311aab0f34e9fe2b4f328d865b92b47d27558ad11a3cadcf30e6a35ebec478bd51a8627cc311e51aae2223ca9aac46ca56e111558bd3cb0de70f0e61cd1a23cff1fe47abd0a24ef310f88b0c88abd3ac9)
(k 7 13 0x8fa22c921ea3055c8bcce6ec98588f09c9b50664a1eb721e9ca8c5bc4d5644479047cad0f88aacbf12b3fc45cf28f56925117a5c453ac9618c3156a32dc52d0f95c45f6af17e1ae9f33cb77d8578f3aaa943ccee28c5bc3c679e72734a3556c1)))
(br 146
(br 105
(k 6 9 0xa152d1c55b5c2854af314e3fcc718ed758843a3cff1ee734f831de66d13b4fb054a1266d55a348d9e6294a128e2be66794791b2ad4613749abc7fa369ba7c8da8d0abd)
(k 7 10 0xa33cc4e90b4ad5ec314635c5b946bd2755e27239c2d8eab1e606939a8d9e2dd7647c4395e9d2b55642c2b4a385aac5598e39bce6eb510b418b528d3e1cc5754a39b1de60e68d5dafc7999e558ab2961e54b4eb0d5e4ec730ab1563dbce9647d4b618ab57a7452ce611e792268557af576c9))
(br 86
(k 6 8 0x63bccc32ac30d5ec9094a8d8646d5e46c9d63bec5d93b1470b558bb12b42cce94abd870f10b5589324e8da8c51a1c8d9cd9eb5)
(br 78
(k 6 11 0xbf4f91b67a8c15e9f51bec578af64aec444f635caf0fb43e1689ce48797711518a30738da56bf44d82ab1f60ab57c3e0e33cab88b0c21c735f8679cd6a24c55a1c7d9565fa958e2632730d76f3)
(k 7 9 0xab28c88a36af30446e7260ad4639a679869a148dabd461a6a52ad835d0c72ec55a8e221e6ab28cf217423d5679c456a1aea30874f94e21d62d30e6bb428bf1e667a8c39aec50895cdcff46d3ed31a6518d38987f28cbb1e6735faad828d))))))
(br 96
(k 7 11 0x9f2ac2ae2627cab88d353d11f558d307d8984e9cd7eab7f95e142f31e6bf34d4a101399a628576bf16e28556af17e69a964b1b1ae89976222d722e13b254f622a569bdc2bd3e2fc8da16a334d4a2fcaf23f13558b72ac1f65dd156e55abc5d946d71f6459466996915f4b25d2755a967b0f)
(br 90
(k 6 12 0x3dc79b1cd31a6871070854fc6da6ff1ee04f9567d2764f1115707698ff3243fda6931469f2ae36af04f95640636af236ff699ef251fe57847d7413e55a8d5f2711357ce5a613e5b93955abe1f1d)
(br 78
(br 123
(k 6 9 0x35c64aec518fa28d0f6bb4c9a9234d54245d11284bd699114d592c310f898bd222a569864a7d762470705da14a31eda628c7b91c458745)
(br 105
(k 7 10 0x4fa3a80a8c4bd0e4789f40547110ab809770722e88bcc518ab8388527b1179c3c2acfa1e47b21e80a8cbd2d251a7c89b255e27c5ea22f33254b1b0ab4391744d0f6b82f5e7594f442a0f1306fad86f559f6a31463ea3a444bd9ec3d861172f41275b51aae3a790a355a8488a0e8db255f39)
(k 6 10 0x28e02af2022fde6a511328c51c754555898cf40f237b0d4630cf39e837b0e271d15641d114f83cbcca361d15770f)))
(k 6 8 0xafa2cf487b1c31e266b8d75d90f32586f70d746888b5cc32be7a18646d5f455e863ac48dabcfad3))))))
(br 94
(br 150
(br 123
(br 97
(k 6 8 0x5149d2164268657885d0d3abf10b399762165da8d3aa11435699613b2332d0b2ee0ef124a2149d8886b2ee0ed3)
(k 7 10 0x35c2d4bf848af6ba4c33e4e3c4cf2fe16a312621ea35c82251eb5049bc55a87a8e12cb03ba4e3642cb71e24ba4d5e42d2b0b73995f5328c5a90b27ca2adce74384887aa6245270b6baec1369d888979471744456e470793852c9b4ed0b11049a162ecb5c89f1ed07136a314249a5e28c95a4c878bb2c24b2b49aa632c9b2ee5e13e9ec444893e5dc96768f84925445aed3))
(br 105
(br 128
(k 6 9 0x49c9285ca14b588a0e870ab3ec79986559ac8da4e4ea309d929275aafc839729d8932ec7d20e8d9ac8dbee4e6b9073ce3a95)
(k 7 11 0x12242cbc65c247d9462128565c5ca2a130723a17f5548c6c35e5e4bc8e91d7da8e2e4e61e43e3643d1b8392f43c26cd797a3630d3135de71707b5c917579870799a7484a221e69d2ae2e2d423e128ba6cd79788f3c483a7445e4a60cf4838579ae852d62e0f199986129304ec5d3684b243f8f33993d12729479092bde20eef315f074ed1d2abb))
(br 120
(k 7 10 0x212cb18628d96476372913d46c529fcab856a94ff095189caaf0957c2c8d8a385851c1d869d20e26e3626cc3608b746ccb4b8cb24e2563b1b2130b51b3c10b41d46c3328b70978da6c9c90b83a36af14628e725691751cb760c252abb)
(br 132
(br 93
(k 7 11 0x16a2d65e8910a5d5594acf415e7944895154859e85bcac88c3c4f5e71739d1442d2a16f0b518939af2515a929e654d6e104d71546188a567aab0b520e6bcce4a44444517a2bcc55c967a494d724a495e69b9790728b110fb4fb044792e4c4fb1228fa2bcd2a49c3ce2e939cc1946f1e51ec30de9b51a745b9459788392e2ddf685518c33ec28cc29314d7da1610a694790b55add2b29)
(k 6 9 0xcb30cab1e612b0f1f6a361a747d92e51b3c09743d12cb8f90f1cc4ea8e1612e39bcc4bb2c85a8d9eb50b7445f619255ce461d2cbf1254ea8e16af))
(k 7 13 0x176af10b2ad860fe9524ea335d3a146cb08898616bf5a827caf42d144d8b7578a2c4586156b76b907326ce09b2bc30b5d6f5305ba6e373322283b0c8e98646c9d4dbceb2951e627e8e5ba4e262b74d83c933ac879888de8f61a8d770f)))))
(br 146
(br 132
(br 105
(k 7 10 0x2573728e7f8b530ca3a1e622673751cc313365946875087fa15aeb10a5a7a8f939298385acc43d8cea12665a93d64a3e8e52d690934788f7fccdaebb1864f88707b9b95c73509ae1766bcbc1d4914d82bcdd3e5dced1ef7)
(k 7 11 0x55abc2de66979454ce264acf32274516f330ab47c8f5ba467abb10b0754f51e245564cc3ba0e9126c47abd3abb64885a8c5b87367bcc679eecb11e23d3a51cf72dd3651c679e7272dce6bb0895b85dade3eab5ad2c618cb42d461eecb0737bb0ca310b51aad8223e6baac2fe16c9578cf1264e5470b19ef323e2c6667bb2d6b37))
(br 123
(k 7 11 0x17713176d726ea28619af2907361c8c6598737608a326c89aec5db5c21c7b608912ed46c34ea845188da8d3abf1226093a0c326e6e21c43976c394b04898c326d8251a754249d1e22289b05aed313614b1b405462748f698871a68f65976b5)
(k 7 11 0x57d2c4064ea3177130b652cd60d6559ae9d15eb55886b0932d95652cd68f35e0228a911e69d2d46bb04274b5888b52763299a7a256028f5d858bfd071fe2ed398388530457ce62f291fe3fc49abca347c0636d3)))
(br 120
(k 7 11 0x8db2c5ba36af23624596d32123eda655d53295558da8c65c7c618c346d46a72362671b4e4b513369a36a1a95469d0b58d91b6584a49d4a96b1b51b3c5b8d62447d8ff65d14b5978388ca234915aade2613ab5518cf27317197470ada3a2e5793693196c90ad979558d86765bfc4252f7d8ff424418e29b998489e4af899298dadd2abb)
(br 132
(k 7 10 0x10f3248dbec27291196244795bccd2a146534ad99a544a94626e5f457d823d6219547450b7326722dd5a28b3d88a561ebb1464449312683a227b32ca35883c963451e66593d47a5576d31764ccbb6991f87851c7c518a365b3e6e47c4bac4cf24e0e74d586661614dccd2797aedf6b5)
(k 7 9 0x192950b73ce265193911b649c52b451113252a28cf34468a9d0a75b89cac59632cb73cd132369b5dad4389965183c8d64a9c57627afb1f67b0a13ee4ea30c3519194a9119ea3d3a0d6284c94aaec2868a146a135d2a9d9c847aec6589d5193949cbb47ccc93c056ad3)))))
(br 90
(br 142
(br 120
(k 6 9 0x55926569172ad462ae8bccd6e65aec56849bec8baecab5b8a72244e96e55aed4624cb72ad971f0a125e938d82fd271b122fb5b91b518ff42484ccc99c6d96cf)
(br 132
(k 7 12 0x2dca334c23d6228d3e2b4d3127a6bed265baec24cad5d84eaede665844aed6e3ee5e12d5da7c5dadd4628c5d8fb49bcc49adc45d465babccb58ccc5b8ad156a30ff31956b75d844a54a312651976b165c7c0adcdd26735192d5d8bb46c58ccd960e66392b4ecb4adcdde61631b31c911629709d2e65ebb1cdf6cf)
(k 7 11 0xa14b4934cc499962bd625fc04658fb58815e9d4fa2ea332c4f962f39988f32c51d7447855abd47271565fcb602d316e4e5961469f12d8ba26b75d8568bb51a7c5d8cb8badc2c54265bce6616eab1465596e79aec5193958b2e3f0f)))
(br 150
(br 123
(k 7 11 0xb733c5b89b16e67a8cc231ccf42c2c83a22648614f9464ed1721cc913b88a7d0ad327620e168b86998492cac9dc050e45d3b25caf1721851e87042a3d4a2149da2e975ca4d9221c99a6c99aa6af26695aa663c256e12e9121c428a1a9299a4d2eb967b2c23d3e5b885c948dc9d9e23cb74d842a4c4990b51a7c4468632ca4c6d0749b3d72bb)
(br 132
(k 7 11 0x4b8e6cb0c739849b1c9b0b12231c5ca7cb726aec09727e965f9cc5d89765ae45d92f79b1c9acf14d5b839adca565863adc52de651aac28ca5658871e6a35b9cc85858519ccc70b751aad76042a0e22fb2ec4cd2e5db2cf30bb858ada173779a8d9e8919e156c128c27c83519ce162172f2fc9388f3ece6cf7986f24c99a7ccf25e55ab45599e5c936a30ae838ad23d224dbcd769d)
(k 7 11 0x2741e6bf529565bc0432cab5cb3c679564d95e1270b0295e69393c065e3cd7ec70b732ca3559e61e6bf0a3558bf9da26162fe023cc859e6bf4e88fbcc9b13e55ae5770f20e7989f3ccc23cc9b156b95d88713b21cf393a7c49e2249e0e49d2a51aae02d3)))
(br 132
(k 7 12 0x10b21669d1c52e1649c8526d621cd9ef313e649e62dd7667869a7c39b3cea32cd326d625d1563390a4784d95679976b71e6699768f2167989347d76a3448519a67993c851fe47aed628d136559965d99ead047e36cf518569471f55828d9f4b8590b33c67a4c67a85e613e67a3cf303ba7c3baaccfa59cc6492679a6d769d)
(k 7 12 0x1e66b2ec898f383ccc15e9d47c0434dfe34e26079b1e76a52bcff858ff2942751eaf808b1157131965594689b063f1b0d34e98e2dc2ee26cf488bb32c8f11e9f1234791363add362baa2b2c9f28ab7578d3030a3e76cb13b69a264ee175d1365189369a754af71965d8f72ee2e17ebb7f8b716ef70b74d9571f14d5baee26f1))))
(br 86
(br 142
(br 120
(k 7 9 0x11f89abc44cfb61996a30ab31ca38f8c357a9c2ad924cc4ce264cd472561a7428e5244c50e26c33a93b2672f28c9493a1bcab6b89caae3f1392835d027fc7c55cee55dae931134ceca21efb44c4ccce7a213331f6a189b99a267194add2abb)
(k 7 11 0x30cab1562bca161a74275860f35b956910d755a752b2d0fb0d76191f55c3d3a0ab4e93567a8e5ac70c961875275f60ab4e8f346d9ea31f630cab08f28eaafb32c9e26652bcc8fbed2eb16384ea8c55a542ad463cc3ce7ab723eab4a8285866b9549aa75630f0659556230cf32ac8da66cf9a86188d5b91f559549d186799572d4abed7709))
(br 120
(k 7 10 0x61ca596a311f35e261af130d789a133d61a9c226425472922635c429267f0ba49a8e133361a74638a15b99626ccb1974308b1ec9b8989b8ba844d88b0ea2853b4b89b5d86f71298491f14b94b5d4d8993d47cff35c5093b5963e13b396bc4d562133312624dae534a99469d50c4d86bb)
(k 7 11 0xb128d1312a518ab89b04639ae0bb60b5e321af0b18e619af2309b35d274dd9e216c713b232173761b0442cc3638d722e56616c34ecb542f71760bad73dd8632cc328c30cea4eabc28d9e13d62c719e25267c2d8630ccf65bde6e44c4e99ea30b18fa5ac711f35e7abb5589329c859d44ad0b52d869d0ab30d624e461957274eb1d9309)))
(br 120
(k 5 9 0x4ca4e5ed328cc32dc236d311b49a8d7e44ca36196f2918e226ab5b855b1ca1add471f)
(k 7 12 0x10120292a2287a748fa02222a3093518a355c6c5fbcd3b2d25e519271f68dcb57e3cd4e1e65191e8d8a37da4caf12630caf518fb5fcb53ad30c91925fcad866591146df64a4c31465f8bf58b2c2754644562fb12e7d8b112e39afe52f3638cb4bc4ba4ea30249cc9779996518e2bf13d4793d2fde6a715e5183d9d44bcee222aa93285e665ac5a709))))))))
(br 120
(br 94
(br 142
(br 101
(br 103
(k 6 10 0x2845c9224267a971233249ec252eb52362ee1646c8daedfe2ec9707b20d22b781a547d84f96e91286128181cd271b21225df73340d3a13a50923095aafc8da06858931069d135b3a4449a8612a3)
(k 7 13 0xbb176699472de06cd0a3b0cb781861a761e40d1b7f89516abf0fe4cd1b9b90f3b91b43d39338952d56ecd28e173109f668cd236b516aa38092706b93a7c334954f99c87946774ec8c4e9768f8bb818bf87a029713a699722449d848b725e5e16ebb2365d87f69bfd2a19c3e8fec3518a324438a743e8b748c241f5464b9220ff473fc934eae44b93a3fa657f15))
(br 91
(br 93
(k 7 12 0x40c81a2699bfc14648a56730b099aa91b5a8ff137133367e6d1134a91333466a56167b20298901a683ca13330d71b23681961556672f11f99b34514b5a6c4dfe2d4408f234a5592970993c9460863d8c61e54641a44859f69b4ab3c46d4650e7a244ff9787920e264bc8da8d13948a32872f11b4cec240cf61315)
(k 7 12 0xe70b0da9309b85c3c5393149c0c8589ec2d014544692a89aac39a4e3617f0b29c4fcda9333e06b51564cdf635899a36fb4984189b99a36fb67a5c55aae668d60955590666a267585889a5c8da271549abc4548ac06367d80f65a99a945a8953d8b94262aa70b59883d8f2b94262a938584a49980a131b0954d94a4f41ed7e41d0d3948c2d9ea3))
(br 86
(k 7 9 0x4551310b1097da16935287f1e43f94e57ca450c262aa325e7f897c54455f6a3498a380b4c3c83b94f132567e1bc89a4c3eca1898751e52aff4b92f44c951f646d438987d99d1b51ca44bd3d3c87951c262abb)
(br 81
(k 6 10 0xc324f231862b69369c245d94a67c0c49d8614ac3186d34992724ec34e976fb2121269721e49a9652296024262a4c515115126a58bafe164259f1b09d26291a9d8643d035d93148e1616b0342d9f39)
(k 7 11 0xe64aad49b19e27cb5979392d41cdfe87a9c64d5e7a25cff66aec808cd2b6abcf5fed304ba4e060a549c0d9e17e66ccc52c0d860939f72952a2a9314a2959a9d6989989d7fa03350f667a544f5137fc557624c7d936cf14a4e8ff8a83fa5602d313d9a92a8aaee3699)))))
(br 138
(br 127
(br 93
(k 7 10 0x4c5498da0f3516e83ccc237199a91b42e5295069c7d960eb35156358f2a729a97122a6ade373d0b8acb4999a6225c5ba36fb94c4c4d54d8c8c14c4659833511e50936348973ed361258441cbb69535321a641cb72eda6532f)
(k 7 11 0x27d7e534af236935bbec5b95e25e8593ebf0e24049fa6a16b78da6c27b0115f0b5baac8384fa5e899fd82226c12270757b0c5a85a923434e855b04a3a029d3f84f96a6713e9ea5e7f8db2c2b49f89857d2cab838ad0fe45e669f8d849afc80a1c8d9fc46cfe9f65865a0c4d8439fd969f1964dab65ed3))
(br 133
(br 132
(k 7 11 0x872fc9f19e830675fd1c3da96bb13e45ca35dc6c285464a54d5dab44d9460ea7f142f728d8609b33a54508a1144814a9fc0d28f4088f1fcfaa35db044f66e5f89f24e364dc875197628c5d947351762d4a195a4deecb1ee4a55e09b20ec69109535a7d461447b1d44a9a44d8e6812667910639852ecb433da4576b7)
(br 137
(k 6 9 0x30c5b986f715760a0e2456eaf15e7b9063dd070f641896a627935add3e2845f56a8c26519aba6627dee28698a054e1fc8324e0e1069b0be3d89941a456ebb)
(k 7 13 0xbebb25ead41c7bb2c52843d327f21e873eb044294a10ea126c7b9426b489194bd752927920eaf21ec126a43e52f73ea8c46cf743d965784d4be3fa7cad43d46b918228ebf6587317e6596e918d8c311e5f96ecb87841adc49cbc97b0d7616ea50bf83867c1e964bc17c675fc1ec68d96346d6e911072f96e9f25e2dd36bb0c360c3d4731)))
(k 7 10 0x285ee84b2cfb1ee41cf751b0c274519f6123dd86bb097658cb938a3182f761c8c203096789f4056e04fa8d7f1b558a2a62b71364c5262dc9f51c6df60b77babc3dd824be66293358d92f25f33a6c25760fb091462e60227e131b15384856aad730717226c9f2b4a68ad4daee132f6983ca12a33dc7d90e424fb518fb50deec10d35fc1c16e0269a563dc50e9b09212932d3355dcbd8717)))
(br 150
(br 133
(br 81
(k 7 9 0x20e91ce452c642dd2a2748513ea5a68bb2e53920f19b298b310a53155a48ca5b1462ade7216ec141cc55dc4c29ab73d835adc3f8c34e9175dcd58240411d0635adcc50c5a4a3255e6f35678478fe40994cf13e33afc678d662add4b09)
(k 7 11 0x4ed4b1b41c4db3c83b0c8d909819097bb2c618c3678cb14ac33fb048da0e41cc161891a6c5f8fea127d963dc935bb3450d8283852add1b227074886b314930cd838a560b0eaeaf1862dd9a1830920ecd9a8839331fd82cd16e6096183c4c27cb71fd83092822dd07b2cc52a226b75353107b89c1d8abb))
(br 139
(k 7 11 0x10960a0ebb08da8cbb839f6cf0a5a6bdc1a72f46df646e0e15a9b46c30d5afb7b851b0d9e44ccf28a84b0429e9589c1d772905db061228c519772f2531b7d835b4cab15e66aec6986b999355db0e0e9d16e5185dcbcb784834abc5d861a95472f1471b7d85195eab12628caf35956d32665195e16e6b0e27f89aec5595e699335db0e0ec5)
(k 6 9 0xf731440d3acb09f7b91b07b2fc1d3a44d1b15e55c1d8ad323623651c0c81b2e4e0cb8fc0cfb848a3206c14245197707618a30c351c0c6184ab2c8da9428596c351c1e46cf)))
(br 154
(br 133
(br 81
(k 7 10 0x4e48399e528a560ca43e90a52c642729f4e89d80a1eb90c314b634e9392bcc194b3483a5227cbb8da1f3117e0ce32b0d1b5284e91a5090f409944f90ecb0e66192abb608bb4043ece5291023e9062b6b1883abc065e53e731714e5262e9bc6d9f09)
(br 101
(k 5 8 0x979075f99b1b033a6cc313ecd60c3c849313050766aec143296684d88750b0450b3e12f7)
(k 7 10 0xf726266aec1fcf71ed263259e424cd1eecf5dc6c2be36296af558f761841bfcc31862672941b35770713320cfe09f99c25ee43c7b906af12a99bfc58d2f4a90f7bc245787b53845cb6734f8a741b357613ef728697aec1e4cd5d8a727def570f7848cd3de527f0a76689b29c9f7b85b20cff3307da7a86136f72521f632cdabc3d86c1)))
(br 127
(k 7 13 0x2ed0109799b3361919405a6026e2e9f69a66952668f9578cb348ccbd76c1048a969d101a5aada634d335dc1c4999e5589d2449f6992912f3d16a4c9832f0d347a0e60b35771b10133e1211acf8d88d9228fa7491c05a6304cf41d76cb)
(br 139
(k 7 11 0x27c2449f84b3cab2364054667bec4c8536370933546147096793b4cca32bccd838af1ee4a84fccc9d51c24a194627666cd60aec9491b40532405464cc46ca484c060e0cd25612bb0a195bdc1f6130160b4c2ee022667ba02a533d464cc95b4c99aee0e33c4e85d93650cb69d84ccc43d4e2ed4629ca4aed9b292860eea11f5365dbdc5d8a5a870f13733438bb26dee2eca551c0582c3)
(k 5 7 0x34e02cb23630c5a92751c8e02172cb2ec32d465db0e0e0bb51c6e12cf))))
(br 158
(br 133
(k 7 14 0x9908fa6e1294adc4c93946d4621d476588525217e9b28c938dd549cad41d536519765f5bcc44a83dd271b5f89f6590929b19286aaca44a8a343d0b315b9ec1d44053651a54b55b89f21e1ae36b765c8c4f8a727ccb09f43d014dadd0a2044fb2c808ce4187b232835d87120546b74ab04122b75d82fd227b579134c54608fd95295b9ec51b3e12c5)
(k 6 8 0x5b91b51c2467c8c13ed308f4baee3624c44d1b4baed6e658b70ad2dd231b16e12ed315b298dc258aff))
(k 5 7 0x176b70c37b976c1177073fc1eec1619a62dd070dec15d860b0cd332c8388d60aedff29))))))
(br 100
(br 98
(br 86
(k 6 10 0x3fc7d926af1232d49755b5c919039287ba07239687b20627e5b2325b075492145d0b0b750e42878a55165a52e4b2357b0c4be064b60e41e2612655c1cf720f258b909090abcf655c95fed3)
(k 7 11 0x57b0c4ed337faec84b4c3fc57b5d56424ff5d89ebfda6152cf2fcd30245ff3d69abd0b1b1766998634c90b0c6990f61a755e2bca50a7699768d0af6986b1ed86559769d928af15ed310b5490b57b0c8593a3f92e1fd215792369aac61824527132bcc338855b0c48abe16bb96c1c5a95e2ed1a0c387c8c578af5dbfc8489dcc57657c2e7a12220e8d42d86bb1230f30b48abe5ab7))
(br 142
(br 86
(k 7 11 0x956995e639ec6999697186a51566184c956c752c2c25caf2d6262d452b4d2a931866b96a4b9a626c4b91363aacd38f9135792112f4d8d3529296ba5494c4e06a726630e7e1a681cbd1321f23928ab32d6a23cfb1371f32c5587b24c89a36ab9f89b23eab91b5d2a9d)
(br 90
(k 7 11 0x2ed1b126950935dcbc3ed0342d261b49ea5d7625e0242c5593f5dc7c9313b2168fa02ab4ac0c9090b24e26af448bb216849a45dc7c9309122642244d74ac0d9eb70d64a90f46d5643c55c052e1fe85956891569d9890109755a76461febba6840509abc6c2de0624e132f13a42d222a49d7fc842de3650c9d8188dcf49d7fa559ecb)
(k 6 10 0x46d2f04e95e3398f035f91f4cc81a1e9d8990b2fc9b19e5fa4caf8d863c042fe6669bec6997e29d861ec9b63c0e5e99)))
(k 7 9 0x1450d340e5f091ae8090353cfc698d332dfe34c80b2e130710f1866bccd3a18e69c7c619af0310e3d87ba2abd4f231234058e47da6a522644d7623e83a02ab0d75ba5f0315ecb918cf23e16f1f81a6c48e3e4f59eab1334f56e33e3e33e06bb2468088941d762ac9d13a9567b2dfeb5)))
(br 103
(br 142
(br 82
(k 7 11 0x2d4c7819872f09325e4225d039792f61830e072f638fb25d1b13a8dc0d7e991216384ee03218d87313b90a2c077286434355b1e1625e8b12e45c6c22e42c77d86383b90639d0e425faac85a5e0a92269b310892ed0e428b81adc91893426364dca68a9a1add1f858ab083a1c2c53e622fcb7a1c6e06a3)
(br 90
(br 101
(k 7 10 0x1032af1b49c126129709780823d3ab98195924c13c7f49ae47d84cbc11b22e06a9465221fe8b12749a7572bf1192a4d6255fe2028588b819ac955ca341471b8595922c55d599ec6c28f6145ae6060bf93a2c9ec6dfe25d271272f26649afc0fb2749a8e1269)
(k 7 11 0x6bc0c498ac9275781c6c2e63695093849f62349381cbc48a3e509091fe84c6c8dbed261425d098a4516bf818d72445dc7c931af03468bb46c5d9170b1334ed168dbec2ae7e29aa1bfcd7458accf63703103122fb97845c0cfb5fc24d2b723e8188da4d033991f40d0b46cd21164248b1234267b1b46c0daea3))
(k 5 7 0x12a5f83eec2bf5ca12cb23e4985c977211febf28d9699)))
(br 98
(k 7 13 0x1aeab266c30fb6b860aadfe20e25b3985a8d860d78daacc30c346e16a384a3435d6e5395661861a9c405fe619aeab15727b3946c4944f4e241adce70384885a07394058623709109a58b78dc0daea346ca4818ab8d83797e932ac40d3a45b0e0e156c75b92f42c91a168a9174550941becab6088fc8c27e0e4a53584a02405af1b083a6a4a24a9129b01236d794c0c5360629b2d34c2d46a5)
(br 90
(k 6 8 0xab0f78b9fefb137519430b1ae5592b35e07250fb6ba1215c4eb2dfe426162acfb42d4a20e7fa12ab2ec7fb2d1b35)
(k 7 11 0x1770710935d7628586a3212c1146608c11aea3618c10c335d42a35dca44d52665893246cb5c894a6b2d24c51a4e7bb2d8630cbb47c48976cb7fa64518bf12f5fa024f8692ddaea38d848d8f4d1aea6b047b89f24d7f1b7d85b983090c14184893ebf51a1420d82a18587b8f797a644598e7bc1c42e5a31d42285eec124685a8d86a5))))
(br 97
(br 142
(br 82
(k 7 11 0x28c5095ec715e3ed0b45d2614e85abca12ae99a4d9b09044a8cc7858949330b50898c2e0644c6692335c0431d3231e52226c748444a8e9b0b57adc2fccd849092129d8184ad9aff43c87c4c13acd9fc0e5240e03252467d8ad0a34d4a499143518d328d1f0914663c044a54669bed2634c4a612c75089b0a94269b010a331d264e86f2fcfb44ca6072f)
(br 102
(k 7 13 0x85844a8d76a11969d2524a4caad2060ff43e528ba85035d891994425424a50981c95466596e8d20640ca192681cfd23568af2b5967509fc2eca2255e4cd3f0c75d8891ed2353cbe0648cb708985abd963fcfb1130b9a85095f3f48c5d95e65c3c9993f94c0e4a99)
(k 7 12 0x1269925e2e5295f85fc3d371fe3a93587c9d32cb0fb25303405464cd032524ec4e4a0a199bfcfb2421e65f0315e35e07133a92f43c97a42ff1395397697c0c5d93a29c50aeceb130eb0b9f9330a39289957a9c09b9ec0d4e80913859d6461f72115f1309315e999086ba2c174debb0b2af31e2642d0951d0c34c4c9470142526177291030950cbc2a4993f87f2be4251b2e2aad)))
(br 102
(br 133
(br 154
(k 6 11 0x5397689142a51394494aa3062a8e5a31c29dee638835da6496aaea350881252a528c224bb5097e9957c1c7b94641c43d323aa255ecb0a39699616ca325343579291768d29542c1)
(k 7 11 0x146c52321035b8c18cd350a1134d96a64a5aae968ad2868795b3d087add3250d5a274af2b4a7609d6ca40ccb41eaa1768195eb720696a8c1de0e9e8eaad62ca48489d8c828c7f97a0f590c118a44a8d3e56d362e107412ca4ed653250d0110741883cdd4356d5652a5))
(br 127
(k 7 11 0x2650114a4cc945390912b92b142428ccad5f015285dc6499a7b254cd3493a2e83841cc184ccd4e25707628991338bb05075dcd422d5a15a9d18ea742856d6d2b4984c8d356a4c2658ea7508a3a73131014e6b72307b569834b13d9f8c1a5cad5e24a60cac494539274d3d89345ab606099a6ab4b725613260d2e26af2665689fc953211e8d2669aa660e60a8426444ade9a60c0d7640c264754eabd9729)
(k 7 12 0x28c4b58ab730429af792a6456a5e2ed824acbb838b715e2eda7070af285762d936c1ab90f21e9b1a687aec5ba474b92891136ad20ebb96ca499849b4d0f28aaf9484788f92abe021a707494d640496942f74d87bcb480d35f6a50992127da8d123dcfb5287514f3314f0f136f721ebb6080d6a769a672b14269aee0f35)))
(br 98
(br 82
(k 6 10 0x1fd0315a83b4c8385fcacab92abc2b5a60bf95957071f6b72b55e20f2d2fd4b15eab0a5ab67bcbe5afb51c5c5792d5b929569292ae5352957c54a0871ac956948469a501a690956cb5470b)
(k 7 11 0x1ee7fc9448d465b8a37b8d3266bb838b724683883d64d24e512a385cb487a121f68913944c2d46142bb2bd2d26687a745592145d0b5d8ab2ecaba5b0b51a360f350a72acbb0913eabc2be264397e9d838af5b88b4b4538fe9d34c91a0eaf10f85a0e4550757a1d5a5345bcf448e2643ab4ea2ec34d4e29d770712d50adc4b60e2471369ab452e4a3ec5dc1e5a40d3520f2d85a8d1b29))
(br 138
(br 82
(br 133
(k 7 10 0x21e55a8c8b956c115e2bd3a96a6444e5a146b956d042dc28eab07428978af5f947554c91343d822bcf70fe49a8d5b290c141cb745842c1cb7305ee21252460cae26756387bb0490add5e194b19f484d55462bc57bdc49a8d5b4d)
(k 7 12 0x20cd64d9f64ac9b3ed2657a744995e28cf794ab4839f6494fb7bcb43f9076987dc855e52c9b2ac5bbed4650c9b0b757bedef4d07d1acd73ee42899a65f8aa9aed3484bf0c745c4cfb49827cd7a695ad329a56b1d423ecbf1294968e484fb56c4d5eff))
(k 7 11 0x10b10a42d470710ac110f428d7215255198210b07142c11ee7fb2ceb292ae96a9a24d2d2be6a48d352ae852bc83a4c579460eb477b80ff31a1cd61ecb858932ec92abc2455ecb7fa642ec8b34d2642c90bfd5e1fcaf6590b14257996ff196b9a68848fe53d2c14309a690985a8c4e899aaf6d28648d9617130fba6a16f71fe43a262447d7ba647f9f632d275150943821d4257d3d23899433ed0b7b9d652ad))
(k 5 7 0x10113d4068252bfc48ca551a2614252d2dee0d399a8b4d1426ba75ff29)))))
(br 127
(br 82
(br 142
(k 6 9 0x12f15ecd08fb4d721571304da4da72f63849c6cd329aa1a6685c0d7e991260fe90a4da6668af20650a6cd320690a26ab63ab4638c78f92344c8fbec55c2d5e2aca70cd2fe9a17f4355c2e06b7)
(br 102
(k 5 7 0x46c47c35d272992c0c9abec2bc8da4e5226b1b3063e0f635e3725050a7d83090d63dca58ad3)
(k 7 12 0x31d5669c1c69b0417f1b44d5635cc72fd1f15631d5b2981844cbf3d89f8d8ad35d56c569c94568bf26697a52c718e9385863a84af0915fc6c638c75691b6bc4c639062752256c2d562bc35e265fb04266c72c620e96afa6adc35e262bc4ba4d7f1b7d89d107306ca44cbf3da5f4d01ae0f4b5fa0c60a7c1727f31d82d703d9f72923f2f6397215f29629211732f49ab5a715)))
(br 91
(br 142
(br 102
(k 6 9 0xa6a0d12af2860895ad354f032367d91b06b3acfc1acfb3a87da256b4d85a4c63a0616b1b16b4d44840d1b3ac2d0191b2c7d8af2731f4b89325c99a4a99112b5a689921689abc84c0e7ebb)
(k 7 11 0x2bccb15e44d8f0b29c46e2a1ed5e44d2e9326697a2640ca11ae819426d9f91f27a3ee4224d1f28626752652e3ec8f9973d253138aaec81830855c6e7a6d25c3ec7da7a6984c55261b489a7a4fe3225e12810fb8aa7a695d92115e8c953131168cafcea2ed0b11a34c84558af408d2950938d90b81afd12b5))
(k 7 11 0x42816e7abb92b3446e0247c5da370156849a44b98a863aac399222272534aed8a4e44fd3d44aec9940445d764cc959b4114e2bd260af89d35761f6bb09365a647da12758a84698e2b456cf55e9318e4b95eab0911d55a2bc6915e8912ead2467a1a47324a9146aed8a46d3f1552354e1af4d49c0c4c89957b2c42d062d9134b92116c2d92f3d3a93240c9946aed9b29))
(k 7 11 0x182405968d08fa7abb23f01a08950d33058f1394ab418265ca42fd5e65a653a32c65d04499972956c5434e4a34c5d9ae5ac6c84c1c4697ec19a86bcf434cbb9ec948094d3a8af24c690d28d5dc1c44cbf3a976c122643ab652c517e265962ec49cc790b2d6a2d440e7a1431b9091f2846bd5c6bc6e26bb2069090b47d2945626c71a663b2d5b1d)))
(br 142
(br 82
(k 7 10 0x20640e522bd034ca2c818af8b86b4ca8c43d0345845a5489a24809ad8e23e81a254644d210a3419ac909d55eab10322eb54d9032d4af55823d0c579ad471b0e63360622666cec9899b03458b522c45a26ab638c72d483226ab57841abc44cee157433ed5e81a25474d)
(br 90
(k 6 8 0x24ccb42411aa724c569d59a0e4a69a4117133355a754d9b457884cf4ea1573d157413891b26c3aabc15e811a67b09a68659269b146668cd44d3d57a041ae7a2bc5c67a93669d67289)
(k 7 13 0x206578b90f6af908c72be26750ea1d4da136c72be4695196176cb2be7a12699908a12be271509113f22d3222d5a6d0fb569ec5791622d2224c49a9c19caf9ed5d328912232d034c89111649ab48d8939fa64da24c913dd54ea4e5310af408d2891312250234ca498c5c63a36579164988195f4347e7e236459273b47d0332e62919d48daae50449a9d234fcda32c4594663aeb41126a727f5744a652acd)))
(br 138
(k 5 9 0x44c24457aaa55ceb0956ca410941a8eae56863d35422147b9224d29b0944e5a44d5ea5)
(br 102
(br 150
(k 6 10 0x2e431ca344a5451b142b50a23e404d7655552a2b58a18295272c546ca44192627caba0d1248cc122428d554195a5dca52a99044c844ca44c74589998f014d92914da392980a248ba9a94b1546a5)
(k 7 12 0x892e487a37011233a9212062ae6b29c2f906938ca169a991225690f24d3229c934684195a878835dd940b69328cbb15e519aeca8110360a352a272914844fd765791f60d5c65c3c8093148a1f7510343e63553a8ad11a5695ebb15e56a4c87a8d8b29))
(k 6 9 0x18309060c252a56abe52177130ad4e428e0f294885190143b06128d15e21c4ee0329458af15ac7558556530951a965ac5)))))))))
(br 132
(br 142
(br 103
(br 90
(br 81
(k 7 12 0x479254ec652d1263484724e671613991e9752b2c93ab65dbcc35d76295964fd2755c0c4b4e64e4b7559574553929499aae2256e739bc2c5287d49416526b73995557d5758c2dc96a90ab34a5c50c9c12d528aa4ea50d29287d2256e7322a50b5e6f1b)
(br 101
(k 7 11 0x1f71b49c40d4a5c8fb8d84991b45aa52740c2ddf6bb2ecbc1cd3a488912847da24d213a9bccd03529031271b3584ea0c5ba447da6e5094a4ea2c5da4e932ec841269d11b39a5d7a26e0e73d8da5cd249c8309d3e89d4189dc9c4f537a68fbb0ccc48c6ce69752afc4582ed069d0f37f8c94ea2c999f649e6e8f3e83fe0693a2d4ab1)
(br 121
(k 7 15 0x1271fe294b11a6767da5c349f61a4b19db1ca79fe2fd111623998eb711e4ea967685c0c12e63a6f2f484bf25e9097e5b12e639ae76242c706b9fa669749c2dd7f03958b715239897b1c732e97f378d85fa5c4bc6df6930d624ca525a7da6e5d9786b284d70ba6b9433729a8d98efb909112dc34942a5142ff58a2c358ff588a111f2f9693b25d7e17b334bdf6bb)
(br 129
(k 6 11 0x2ac0fb559271b41e4224e5ead14735df62ecfb9790711b6bbed628f18e284468ba0b6d758a3c58a5d761f71b18e174bf3e8c734cec5fbfc7349858a3c1f5931b0bfaabfd1618a7dc8556b7)
(k 7 10 0x6384ecd2889cc90a4e36ab12e4988b5b84ad334ed06b7638730ff19c975ba4e36fb05ec6d1108d4185b1742eae5272f0fb4cdaeb14791120e46df7210d77d883468fb49cbd5a4bcb146c95aaa969f7632564e5f68d8fb46e5e23c9758d4c23cd73ee5e1aefb908a158ccd6ebb)))))
(br 99
(k 7 11 0xa32c426ea16186b28497798fb1564cd037dade421f64bbcc509f6c35890342c8da5c42d033eaad46a51e6519563ccab11185a8e5a162b713945bcdf6c512b618bb96852b0c52bce32649551e7372aa4a42ea754262cb44466e40e9e2dcf39dbee421f411e41a85873705093a6511e555d88323c47906a161c6481861cde2220e762067d30e72fb58837906a1206798a185cb45d9e6819254d4a585c6546ad)
(br 93
(k 7 12 0x12d196fb11a1428d1a6421428d28a8a9a54615649479d14d2a302da3c978184d4b72da3c9d998ab51ac63222ab72227528b2f11a28a6932897c44eb2124232e66b17dab41e51e4e8a1518a1244796489d25e92a4411e79275634524a3ce8aa38c84795a5b9e4a2cbc6594747ac5f6bd)
(k 6 10 0x2fc90a3264890a4df651ab4518b128c51b2d2e484a355992156b77d8a2a6648b2c6596eab12965a362dd56a35fa949d9e646cab5189322d9217f112b4a3968972b5f6c5))))
(br 82
(br 105
(br 88
(k 7 14 0xc705ca36638fc63d1e9a51cad32e5293196536369f09731d5a49d973b0975688324d971715e40ca731d5a49d37888579172b83b0c4ba0e27c649429b2528ba5c819f68b5684f98e7545c499172965bfc95a7624c7f9b865d1455d4231d97374ee5224e9f0cd49a067f12681a9c979e8a731c9713719a9dd54fb498c76593750d3666f3)
(br 98
(k 7 11 0x11f3ecbd03da3d863edfe25c8b64ab5250cd27a8f7f8978bd9ea3d931b2365147f31e5e18625dfe25d575b9097e51c44324ff8d890b24458e63351ec395c1c24cbd9e8abcde0e0fe5398e519849e97e7322249aa449a6e83b36b6f3)
(k 7 13 0x19aff25a88b0c9d8819224bcbccd5686392f2f888fb5189e94697334c90ce93bfd96334a1032e7b558d91b32df6ff08e92a0ec315a41ccb359072a52ac90a35c89ba3ca106b909475563895a767340c50a76973357ef394888a8465a5e32d7e46c5ab2d9aff0a156a2283b0e2a931292373d47d5a4f52f47866a5f1f0d64f5568f25707618818bf50a77290aa91eb549cf5e6a7)))
(br 99
(br 121
(br 133
(k 6 8 0x284bf2862fd0f9f8a322c5199a739bddc7d96a508909cd56b715743e8655e6e152952fc9bb36764ed37a689528cbf26e28493aab367e6f)
(br 128
(k 6 9 0x4ad9b2d23266b2c24e5d335261bc9765ad425a5d9093751aac658aac0e4a32c62aaa93093aaa5aa366afc2dcad977a7a9acd96829ecda6ccd96fb)
(k 7 11 0x3dafd9b2d09d9ed7f3717455946ad07b879f607766a4d7e0e651a4ccb4b8ad4967e4dc358f665afc116cb58bee9b33256a18ff9990732c7b9d8ab0bf39d543dcec5fb2c22cabab996a19b8cb1ac970f6658cb1ee76bf286ab9692d4eccb8792d4ec58b2df729)))
(k 7 12 0x47c7dc544991b12b0312aad55b2426cab81943256934659612a5899aad266b724ea1b2df6ff1625193b65892c3c51bec65afcc9948932d50f19639becea2dc2867340d5a0e74340d6e65c84bf0d644a8d570b15f99a3e8590b878afcad0b162ad09bca616b750881c1c58a5e8f20294830a2d62ad64881a23210a190ab41de16a35592d2dc8ac45f6c3))
(br 87
(br 97
(k 7 13 0x85c644dd8a8590b5b9964a50f4de4243d622b50726e4dd12cb66a842b44eb2e4241ccb58b2412945ce72b8390b5181ceb72b22b4342ca6a521cc778bccd96bf10f4de222fd038388ad5c456ae87d0c484398d73d1deaf0b40d9643ca3c0d0b51aac0a3adb2e4efb)
(k 7 10 0x81c1c8b93785a8c4b96a2330b216b551881ad40cd7fd36668316aa37d88590b81a5450d0385c841ae16a355adc2671722e45e425fa744ea2eb16483ee2a1ce3f5324e2aabf2d4c9abd0c8aa3f037f90f324398ff19a9f419473716a11e399d506b70e6518a945507172ae2552139a0651aae16cb))
(br 102
(br 97
(k 6 10 0x94a2c4ccf345cdc1ce6651c642dccb81927196204652174396ca4859973751afc79a0612f51cca8f4dd46fb1363ce167d9970f)
(br 101
(k 6 9 0x14612e39cde674d1f64f90f28c51afc51a7d7a40c2256a735bc2c252934ba063ecbf0aaca6024ea5e6642c4b91f2987bcc50824d17277d9035f88b24d6aff)
(k 7 11 0x4dd1b85a8c5191b3fc714b881943293f8671fc7328d121331c4ee732369ba8c1cce2124519ce5297498519270b26c24eaa6b12efb4e81de66879cc7f10b9b86523636a362bcc47c5aaf49497aa3858a37d8ff2d4bf3ee0625a6b25a3feaa4b4fba6ccc0d67da8c8b4093718b0f39c2de6b7)))
(br 90
(k 7 12 0x85a8c29e668095213a58927334052e0ff46d77aaa9c9dc1e06f322a22a8b25df607385c855642c87a9c4f5334bac5e623e8aa24b11e65e88955c2d461468909b5fa9c7f9f6b181adc79a1610347a744853d3ce4e932e8ab2069ea3cb70935e96e405e6908c913af39ea5cd60ce454e6892064d92e9d1173fe4e46cf34ba4d7e24a935190f1fe8b28c45947151ff271e65bc0d62cb)
(k 6 8 0x9755b2432d9222c7f0fea3559f6c31462c632445f6b707f558971744d99de64cc7f9366725d964cc3598af342d4607396a256ebf))))))
(br 138
(br 94
(br 150
(k 6 11 0xaf32c56899d4d6ebb1964cc2dec2b55d840a85a72f1965bafc0d6815f834aecd32fd4232cbb07f27d965fc2ece42d6ea311230c17e81619767da16a306149b2c4b97651add2acd)
(k 7 12 0x2b49799a8f28c4991eb50b15691e51a842dd560c35187f9276165a859a2228f28c25c55a3ceaad0da9987f962ad32d113f87f24d46a1698224a4a7a9385adc85a8c47b4c4a8b1126a312655c4455d34facb5acdc5b8bb568bb34c5ba8e221965ba54d33343392e5ba8d4208f7fb2c06944cf69ab726a12ea315e6b92e8f09b2bd12b79ec456afb))
(br 97
(k 7 10 0x4452f0af65946ab2162c596bf13749d46fb0a3558af146d358b149b89ba054622d624b5560ea7928c194a163ac5f612f459428125e750458da93aa8f250ac5a6ad14627255465a6ac66e142a35f899ab4a3698cb2dc102519ba8c4e55a5bb1df6cd)
(br 91
(k 7 13 0x236b533449899ad59633445d623a8891d5961b4731d45556f57c5d265588945cab51ad617370c50d2b52ae0608b9bad45aa8cbf137a69025fb36172d15e63976176799e850b1d622bc58b1d8a216639ff67040d0258abd2615e81146694491b0d2ff3188f26c49a0624d5e89206973a86b17457a044b9a5573d5a858a4c204695aa249998c63a664ccf2224975a9d59afb)
(k 7 11 0xb51766996b1116a69ab46996acb20e65afc658b52be6e41ccb12e9b8f24ceaa4dd42ad698ad1a62d4c755c449394363b2df6266cb15a156af31e2212699ad499abcc7658cd15ec72d4ab51cdc6b8a363bee16b1))))
(br 131
(br 98
(k 7 11 0xc957aac5b97a17e912d45bc845fa431b64aec5583d96ebb17e15eb751e42ab64c0c9b8b72ed6a2c4a3558cd87855c0c0ba46b1d567328c5591abb5fbcc51a1e5d864aec4855622c735fabe5651cab2fc0f69194956c981b0c5889316251aacff5e8ff0b595a369325e7b16290aad924bd471379088f1cd2223c73a2cad8625f452561ecabadcdde6d3)
(br 128
(k 7 11 0x5d9872d0c7276a2aede71916230d1ed3081aad8e69b246999615581aac49a0655676bb34c9db2d9227ea1aaca1a7e9d8e6b717e49cbb3e9720bb2128cbf39a4c58b2de6b5196698b72d4bf34de62fc5191a4a91ed361b34818c332ca366895334a314719325762c4bf28c47b35a615e66d8440d5e66c956abd)
(k 7 13 0x2bd03066b0e56d30c930cd39585165abd23211f2d5594569b0cc981aec6982c54232e1e96b1c4ee1ebb12a51962d379840d435dcb50f17649962d361858b4c58c9440d8e23da6956490f2072d3242761fe069528e5a30e1ebb11e25e2fd269130d42d35e8cb1970f142d30a169af487a5ab712d4dd2a4de4a2bd030c75d87b2ed0258a84cbaab0d9b29)))
(br 75
(br 121
(br 90
(k 7 12 0x2f49da4e4bd1746d0fada7ebb1f62ed9a1febf27e47adcab4d8ff46cab6bac45d88c9f69e9febb2757a26cd724d622dcad9f8b72c52d17e58cdc4996e58bee9b331022fcad4985f9336b9257a6585bc0c49ab67f01)
(k 6 8 0x34c1a4b780b1c96996bb13eb12664cd374ed4d8090f2674d1338c9f64eca293a9b87d6d76bd1966b8ad808a15d8fb12b96976955b8cb0fb43e7abb25b015e8fb0ee594d72ecd332d5562cd))
(br 100
(k 6 10 0xb512657b145685aac4c55bc0c2f53b2acaf62855a54c52d51e122c51565ea9ab55baec478a12f458a4311628792c45389dc7d62951624ecab90b155ad317a16e4f8d2bb4a8359569d0fa38c056acb)
(k 7 11 0x4445d87b26c9cca5a6ad090962c58888db4c498d288c8469ac55aab1f64983c9d48c91a34a55762ed623ed9a0ff5d9d4ab081bfd7699866bfe3f4d5a81cc7555c458ab70b7518b728d1943d765148da8da643ca6b34d3133a6ad59629ad31195d8b169ab423e99ad5f6b77f8bb16251b4c1461f4d73cc3d764ec35d6275315a616e519970f176fb5acf47d83c9d4b1146c569c7e22bd)))
(br 68
(br 173
(k 7 11 0x444cb1463ed9a28c55e6e879fecb5aac42d4cd4787da1f115d8fb43c7daec0cecd8d90b2ae1e2ac93939175dad596bd055c458a32d9a05897d2eaae22c514265b366e0cd93b2c9399aa37db0c4e55612b0f18ec55d93718abf1765198efb09f62c3d9a2fc9b88f87b2c53aec2fccb31ca39b89b87ac45d98e32d1187aad6af3)
(br 159
(k 7 10 0x5f95688b0c6185f956c5156b585adc5e8b55b8b531556f306296ab7858bf24a5ba22c50a192b35862ac31542cd0935b851c45ae99a020cd4d8e6b785ad5e7370a3222bd11f4a851ce5115a8484e6ab62ade1619a5ec943156e88c2d860a91467385adc6190b5bb3485b1c30d8e19a629c5215baede70f)
(k 7 11 0xbf0795bbec515f6bb0c72ede66186193379a8417a34c2e5a955f828d8631c639468d5ba55f6cd09332ca39b9373fd561f6bb07daed038fa6619b3785b2d7a0a36bcdc162cb9b8b17dccc96855b5cbf28cc79bc2de64cd1f23ea4c2c79a369995709b668e76f85cdc4de162bd030cebb5e93d3341a67abb7fbed6eb5)))
(br 61
(br 159
(br 102
(k 5 8 0x42cbd0a1a5443ceb5531616b726e4ce325f85ec961ec31ae9b8c78797ef3)
(k 7 11 0xd787aec639524aa060eb0f5dadc9b8758c863bce1ec314e4f5215b9ae176f30e60d32d5dc846ba3e5dac58eab0c761956c90c3878b7559925f85ba8d2f464888955bb24539ae478b7519621dca72dcd74ac3d76bd1ae4e511618bb5ba6e2dcf34446194642c88bcd8f375588da230b30c63bcd7e206273291424eaad86af04ae435529e222f4ab5baed92c5))
(br 102
(k 7 11 0x3ecd3063becd358bcc3cccb99b0c618f342d620bd2deae63c2e32234a15f8bd0d732ac5a7251337d82c5e661d55a67517e5d8998fef311b5f9a6a35e9030938dafc85bed6e34cfb4dc5f9a69bccd8695)
(k 7 9 0x19279186a318e81976b10bb8c8c331df60f236ac5a67510318e51c2e326485dcbca31866bac5a725216808c92c4da137034e824d92589b5a64652d1569d5d847da6c3196699031a663c7d86c954a542dd566497e7d8889e4a34a5010752549e494c235e06b16993312ac911fa2c644acb576bd)))
(k 7 11 0x79adc588753ce1ec3186c9216799461928c98562ab0b7a28ab2fe4abd17a2321d6ab0b5b863ac50f2fde62c4bf08d2849585c3d86cd21614e3fd630313749937588b19d84dd273d5e866a069b22ceb0b5b8a310b3aadd5607d126cd58b1c58956d71379e8cd3a8934cd0b58adde6b5))))))))
(br 94
(br 121
(br 102
(br 146
(k 6 11 0x35e1619661c1cd799a742ee96b520e7fa36bf1062ee0e8dc3c4cd1283a028d8a1295077fb4c2d60216f0326b0f0da41a8e16564808a54e8c334ccb5888f1867f34c5b9cd124c4d3162a13dd366737)
(k 7 11 0x236d33ec699f6aca547f812eff69c9d0f46d9430cb77d8ff4dd1b5f9a6a50975d93926693d366e07da5d77277f82ee972c69afb0894d92ed78dad480887a25019b899d3565087a0d8642d7ea54ecb427e1e43d866b85d21e8d8977da157e11f0f0977d84fb4e2eff2671b5d8b9147370b56bc6e1735))
(br 105
(br 98
(k 6 11 0x46c5f9631105d99c7b25e8f5082da14bb1ed3e23d1b518a3d2d3d55cc44bc9ba2e64cf4fe083338f7375f86149d46a51467f850aeca34789a9e4a325a929fd5707)
(k 7 11 0x1870728f312364ce62d70448feff97887d165a2244bd0f44963310fe47c1e4a2b6893049708f285ff0710747cb4338ee3d88f83c966651c5891b3fd3e55a24c1122979eaeca6a7625cab12e60a0e952fc8ba4e1fe6ea39a8d70a347c1e4b01))
(br 93
(br 150
(k 7 11 0x97494aca2264b148b9593265e45d3639ad43ed5a3ecb55193661830cf289192c521e0f30f88a2f3d4790f45ce74511e49d17b08acc1e4a6090f49d173981bd4287a3d8643d1725d369d28e0c1494d23d90f4958747ac90716f0ba59470c5ad947a1c3c8ba16b79e93d42e26ab)
(k 7 15 0x444fb14ec910b4bd1e5391313e5351a7d1a52e2269749d9e234692760e46d2f2361ed574b6491b1134bcd64a8ab46d46c133c59e7697a5c8983ba74ffa5c1c4e8b62449b4bcce3210a4ce9b2712fa3b3c978ff93a5df618283dbc4652a51a26232a399d149ea171b87cd48388f67855a4441d227b0898d691508a2c4d2f4db3d920c92752307028ce6b54784da7542cf8c84e8b185a24a3c1e1f25))
(br 96
(k 6 10 0x13e51b3c8599e142cf51cdc1acd729c6bc04a589ec6cd6cf4b850a749ba36cf51c6485855a9d0b61c3c13ecb30cfe51956146ab8089b25c9f1433ee1e50b0c4fb5d3a09d4bc4c42d6e50a8d9f2d)
(br 103
(k 6 10 0x7f2362157e35a5c8d9cc8ca6e85a36a314220c9323e061426589d7dafc6b4b8939acbf398ad9aca142d472d0a13f85b91e8324e0623d4642c85a3c85a366b3989b89f4ed2daf25)
(k 7 11 0x28c29d3e449cc41e0243d1285236216663fe02971128087340c4da5d3b2d073296861cd432529a9e851c960222525039c96068dd3616b70979784bcbe025890f26f0329616cb0b14d9562ac5b9572d4489d24f014b4274d658cf52ed7))))))
(br 133
(br 138
(br 90
(k 7 12 0x24c6ba6cbb12f52dae499771b03ee6652e069b2adae2a68dc647bbec998cf41d2d768f0871fe694d956c1081bfd1b0a6cdd9a734d8409fe5c63719073818cd57cdc7bbed2623c731f6a5bfd1b5d9630d735a061ad5e5dd2d1355adc9b9378d94d0e641add378188f7b92d3ed76cb0b79b9372ad062ad1b0b6338d233ce7374f91b2ad76a3)
(br 95
(k 5 6 0x49b2c3dc7f65b348d9113dabc9287bcde8e3dd3ea3)
(br 125
(k 6 7 0xcb16ecd3045b9969122252c41ccd6eaf16e2534348823d82d729ab799aec3390e4dca17b8f72ed6ea3)
(k 7 13 0xcd1ae4784091e935babc2b96e245febb09d33e6ea31961967f608cb669672a6f74bc2b9ae4bd4b3396f33252910954791740913334ae7f5d840a3ccf21cb716e83518cb33499b0499922bb28e3233cc332c7b99661b046189f65b345b96156e72a39ba84818fe1ae8f11ec114b41889d5dae1271948add5e35c48adc2456f195d92d51cabc5c57cdc3c9225dadd46ab))))
(br 146
(br 96
(k 7 12 0x18651a3c5d85b1b536d71465d8bb14aa34789d13a816ba0c418e65185da765a35ccf272cb0f7338e6c328e6ea10d2338d6398834dc1fd1e3993a34d2dae13781a1cf765881a0ca3a7280d2c4e50167cdd46b511f818d615eb716e57a1e968983fcdcb751aac18469439024a48f2056e659765586b9965da54cd418a5994205290cf11a5a1ca188750bdc9ba52cd618a70815b9844eb344faed470f)
(br 103
(k 6 8 0x61936a12fc9ba8c4e8a3284838c850add92bb1ee398878188f20c106d71cd1f4b5d92d2028dd2c9c87380cdd46b5)
(k 7 11 0xbb2ac5dad432d9a5a95ebf19a5797651896aed4213ad725abb5591b2bc80a8d7e7b0b12adae147658781ce0687adc87b2d124dca32d4bf16e6194f6592951c3d9a1ec18aa128c9d2acf72d14ea396e0e66bd0cf70f5dcc428d7e146184915baacb4a1e518a362afcc957865c3ca116e29f0f6591b4dd46bf668a31ee818e652d0355946b719a518a6a1e067b94987b2d6aa5)))
(br 154
(br 96
(k 7 9 0x33cc3266bb28c4cc915d89d335468312951889ca5760eabb28e3232c39b0ca39ba844191b3989b9cd463dca365ad4a5a262ec4049d9b8bb8bdf4a151aac8d8f7335964cd76254cb0aebb196cd4185393ebb5186723ca12961d4654a850d5d9a8329651aad870f)
(k 7 11 0x21ec310f6b99eb516a878c34794a315571fd0f3dabc33c7b9927bb488f19ccf5a88f1ee1ebb126398934295e668b5464478d73dc3d771b0ab464a1c3c246327db3d76ad12633d8643ce63dd0f21e399eea50e6cf5a91b17ef7083528a54fc3d9a1f6891eecf5db2c55a32878f73357e20cab21e13a857bafc42ad45f906cd5281ce36b54b49ca371916a80cdd9ea3))
(br 150
(br 96
(k 7 9 0x16f654da3466a220e69b27d6e830a9aee8e28c5da845dc3e220ce57a0ca30834091ebb5ba5423d465087f146cf18640d0f65a75062bca32ae879fd56a5073274b74d89b206876581ce6ecf19e9d518870a335add56b5)
(br 82
(k 6 8 0x20d9abf15ead1062ad4d5a8a6aad5e2ad290cd1566180d3546b721e648f740d6a40d3343d9a3350f51b2c5196a5843694687b155f11)
(k 7 11 0x26687adc9f1336795a4faec44512af0b94a4f667a8c5d90f27c9993ebb2bd6e2fccf172b751d945f93a32c1ad46b76689d5945bca4399af1113a55d357621eaf176cb1761f6832ad5eb744a54156b70f620cbf16eab44c455e2ad112227b5d9112dc5b8bb889eccf51b1424d6e10e9d658bb1032ed1e334e61ce6e4454d55adca9893ada9a40cbb88b2d122ec4eb2c5b9399ba8d9eb5)))
(k 6 10 0xa508360846d956e52c3c26c57a956e6593751bec3d88792951adccb46d0a28c87b2d1b4654abf1765187f8519774b8d8930e6899bd356e2248788141a9596b5056e1f111e43d94ac957976c5)))))
(br 127
(br 105
(br 138
(br 90
(k 6 8 0x1f69307da56369f26c26cbba9927495114f8339ae9b1363eaee5e8f10e979564fb044790e4f53580976cb)
(k 7 13 0x5dcbc4f976cb1271af1b4fa145a51e80897a3dae2c55a6d11e4bd5a658b118247a0eab0339e53e58b2c10eb19c9ac41ccb8baee9627d0701f492bb22a5e364f488cdd1b7dd142ee5e4dd962c52f8d88f1628526e9799b6913e4795a7911e0d7076093941c9ca1d96a1a59fc4b9ae1acbb8389e96997944a993e7911f4965e66a851e1e497962a15684b91e4394b3fa858333))
(k 7 12 0x534c98d8c916b4d19311478a5568a565cf425d769d9f62ecd78d897aec4f5763353d2dc6d1e3145da552f0d29bac462a955a4a50129596314bb16b01177331771b8388ca54cd05aa1e970160cd427cbb4051e4059627c6b93e5dac48f252cb9883592a66c7cc55284a87f27d9abb13366c058223c58c6e0f25))
(br 93
(k 7 11 0x22ab732c73083cd53d95a0c2996f3324ac912f609968393d8d85cd3da996297c6e2a46d0725ec109d58b3e4a45425e6a41c97a6ad59b190b7444cf25ea6a22979e84299e3346324d2f1b19e2d5ae16cb54bc44cb9a865c9c2dea62c5271b13d334795b8630c635adcd78dcce2afb)
(k 7 11 0x2dc4d91e33c489066bc556f031ae33cd78d849c6d6efb27a20e964553d3989b1fc2c4ce9319e4a97e738d91f33c15c67a1e731581b2c15664ade061924ce2ab77d8ab256bf3ed86af06bad62a558ab25ea5ad48ac0d964658630df6c116e22a46d1549addf641c50b04fb61893126b517e7d833a4d6b1b40d96cd)))
(br 139
(br 138
(br 105
(k 7 11 0x142ad07f40b0494aec5cb2ca492fa98972be0e25ea15689b25c8730c9f2ad8254d972b0c14d946304a34383f8d64dcbca36189f10ecb3989b28c5192b4059687146c35c8c141c3f8d6a323e404d6cb55d2c54d5f2d89f24e6e404a11564fb5e9b1b)
(k 7 9 0xcd80b2c65b0c4e50151851c6cb0d342c29f39c457610e8f10e9d111a99cc58aad96b51465785accd960e649aac27d6a50a8e373713ea98a6a7ca6a532f9993317694a235365806760a0ebb99a85872d))
(br 154
(br 97
(k 6 9 0x2bcbb13ed332c5687bb4e2265a94518a346576cf0ab579195d8bb4ada7071764accb2ee1e2ec959770f46873275294dd421424faeda650ca1d2ca317651c4d56c1)
(br 105
(k 6 13 0x13f1b0875893ecb0b127cfe4c4c58d8f72c4c519d2f46d5a2ad1b519011ef2f27d969713e97a944052e518cb438b7b2c57cad1b4988d15ab155c1c558cb28c9b27dee2369f2ad76c1)
(k 7 12 0x2b4c10f74d89493acfa58cf8da8cab09f60a0e33d0730483a962b4c128def1312e4649f83850a8c519628f6789f60cce8a20e51c4d0f3265218252d47135589ea8c51c3c4a8d612b434f51ec98daec6791b4990f19287aecf7a190f3dc5d99f1b51867a6c2e52e8713a6690f325769f11967ac666cb)))
(br 150
(br 97
(k 6 10 0x43d02a3927290d3266bb83888902bb60a545199641d5e41da621e9d33d8214689a5ec12670744577451428799a3dda6a50d32ee0e256af156d306744aee22c5)
(k 7 12 0xad3047badc5b982ab14b2ae72a320e27c0e70f9ed4e2227c4a96ab713f072b22244da769a94cbe6625e4bd9ead15697b044e9562ae530712654d024e956a32a653556b789aec53666097ac99a5dccd3e19e13ac9304cd99a5ca31465a92b4b89764bdc5089d4b89110acf648892756abba9b2c4ad9626cab13ecb44883983452ad762244bd96a57b82ed5a5199697305072a6a594855a8c55c1d8ad3))
(k 6 9 0x21e4a51b698b732c6596e973052a21ecb2fc6089f65a36d3528b70bba6a6ecb29b1b5a8c328c2362246c8f2dd92bb1568db4d8b3d))))
(br 136
(br 105
(br 138
(k 7 11 0x2d4f728c51ac47b09b90f4b26f3da98af25c8735d62ab0e628f4b2967ba6f538fa4e1533ca3c3eaae5614693d4e369f0a39b87bcded22567f2967b9b4a396895df44dd4b47c94f2304479e46d28d42c308da7e4e11e5a99cf70f79ca8e7b0fe339ee9f4d91b6b8bf1fc3fae4518a33686d508933ca3d8651547161a3833cc6734b1425acad0f2f)
(br 98
(k 7 11 0x2367b28c092b14992f21d2e21cc35188d8891ee6f5b4fa14142519566d98861a3c36aae0f2509f448ab27ca343c55847a1c734286baacdb5b4683689f42a5c23c97a5cdaa564cf421cda07ba7d0a3dcf651cdcca26e7b39830cdaa110e894788f1ec89a8d572d)
(br 146
(k 6 9 0x44c479568910755ac4305af3d182498a69ed6216a93aed0f29687a6e9f44c7c619ae4ece64bc5d8c14fced1ef71ae2c50e10f2b4d736ac5561626d1ee8521e5da25862633b4ad2729)
(k 7 10 0x7da14a510a5aaec25e4fa5caa25c23d3e8941d0a2256a1932f30c9f13e64a1f3d52bdc2157e46d462ae51a5c2b55622586215272910f3d851b0c930ad30aae0f475890744c41d625165e514b589d1c87cf57632c8f24c93a7c89a4e3ee6ec30fba989b3ecd79bcbdef35))))
(br 93
(br 135
(k 6 8 0x951eca3146b11824b9af532861cd461ee9ecb525a9adc46d5e399460534a8fa97306a69f28e95959a1a96306a6c3)
(br 125
(k 6 10 0x47a246bcbc23e8e6baac33946449824bdee28c9a8eaaf4ba7c5191245582c325e4bcc3a288f35c735ab3c51c4d9af2f9684a8f27bd4e2ab7)
(k 7 11 0x28a5896e4f9567d0b746d274f99e7305b87b9f4f7134be8a19f3d5a87b0af41d3e678ab0f2af1ccf73519f25a5b2495a5e1422dd2f437b89e84da5e5e26c8f25def0320e1ad6e10230d3a7b7bc4e8a2769725e89a8489a0eab3f8479564d8ab61c0c6193a55c4d462a6b70b7a9a3c54d6eab13a9b0b7959cc55b5d6b2d)))
(br 90
(k 7 11 0xcf13e55c54518b755c4c19e8335e7a2ac26e5e8335e2b0323e1af2d7b89f29681a0d9e2068dcf54b3dcb135c519ee4dcb735e369f8abec1039ea96b78a9ee24e21e071512e819ee751ee24e8da4d9ec9978ab0ab8aa1c51b3d62cb)
(k 7 13 0x24c649edf6cf1f687b0c19e97cd59287b2c6591330c56b2e5a5fa1e30c9794796a2a9f0a561c3df6a32261eeb72fc5b8f73db260618a8aadc8a89d629ec9f2c5561ec455aeab27c4b58a1e4a327c7bd4e2ab77d88a98b2d04995afc316528fc3c56a563de1efb61abc8188fa2a7bcbc51b3c9f658a33dd8647c51c555609f659861867f28d571514644d034bb3e5a23e2367a7bb0e1e206cf1ee51c55f6c1))))
(k 7 10 0x30cfb12b509f664b2c999375097ea318628d0306551b0c8f942cb968b725d157db0481a66899135b8b7519334ed1f15a609075196f135089d214c132c89a5e9a889cb62aad11b8aa8444d0a44e2ab77d88323c7326a44e4aa111310b255ba6d92bb))))))
(br 102
(br 121
(br 88
(br 146
(k 6 10 0xacc0ca6ab2d725210f031fe66cb10b51cca56656c70c71ae22c93638348da21ccb3365d366eb5142a38bb31c32942cb94c3c99a8e1af4d8d85ae633741ca3a0e7707b4d926d712652a1e5241dfed3)
(k 7 9 0x26cc30f6bb32c52a3614b1ba685dbfeca3fca565bec2074d6b893d35962dcd71035b8976bd36361c5277fad4b28c594842ca66209f8da148dad69a0d694a36409fe854b8819972946c3146b94bfd4ad3))
(br 82
(br 148
(k 7 13 0x62b0c61b1c498c56198e0f6cb4bcb41ed8e11e852858642d970f12d35820c6b81a8c2866e8b9fc51b1e161464dc0c2ca144dcbd0b06b26d0ac3186cb4e842e672d0f631e164cc99b1cd35549842e068324c30cd60cb2d85a8c5192d639ed8abf02e90b2b5f834896b0e6e8f1261cc671ee6ebf21d8ad3)
(br 133
(k 6 10 0x8794681afc9685ac0c50ccc65c3e4a0b581c969a17e61c3cc59acdc1ec935fc6c18abf18aa19285192632cf6bf3ee9a12b1ed0ebf3ec5fb166ac7)
(k 7 11 0x13e4b4f69731c65b0c46e9a8b835d665a26ccb16f3fe0e639ae4a08d42926969ac49beccb9aafc32df63fd1746d7e32c2367f98e6baaafe4a1f6c796c0446d7e46da631e5a4dcc713a8d98ebf1421ce6e8db4e4a116a10ad9a51e7f89f8db4c7f8738dafc1c4a32367b5fb1e6ac5)))
(k 7 11 0x11abf21e6b90f28d7f0b20e60b145aa5a8790f3049741eda41cf64f55b6982434b83afc449824bb4dfebb21e5f8c18598a3ecd30817fa8576c312e42d7e24d0f0c74a8c762cb51a11e62cb4cb05bc0d5216f0320546bf18a5495ad311e638c52ecde2edfe22441e5abb40a858729)))
(br 127
(br 88
(k 7 10 0x9eb2c49d968abec8fa4e92a2a4e52583b4c6199612ead2ab07126aa942cb69ca411b49c64fb5d883abd193ed8631c90aae6395749e6ea110649ad4528c721e2afb6584b93e6bd6c27d4a1e4691d52ead07b578ad4b83da85770709d9ec7f21d42455264fb2da735)
(k 7 13 0x29cbb839821075db4cfb22ea14088b2bc5b996bf0c1548bb508932ec329d55ad394b0c10b5aadcbf8194d0831ed5e45ca408357d36168198f1915e5bafd8642c49a84859264193e2bcc780afc80833c6cc749ad59624e22d6e830c33f92732d26ad045ccd6e4859663c0442d97357d8ad1969f0cb56ca42b51b32d2641c45ab427d42c13ecff1509e9ed5a41c7dab4c12ab1b9ab15a6a5))
(br 133
(br 88
(k 7 12 0x267154d98663ab463a8c5291b9a89cca49cd362acb117518b716e57a8e36033a4cc7a6adc49440d074d40a8c1474d9c906cb9bad410ea16594624e362b4a31152aaa541b2d3a2dd724d44995f4d63c644ea36196839481968352ca64a30ca30a113a8352b2e6b0f07b8ee3dd334398ecb9a8bb31ca32dc4dd5e5d9ee63b2e9afb)
(k 7 11 0x10f25e316af3717e5a8cb87c6c5a88131d0f2513b45d0211262ced8f2d0a32d451c047d9555a9d66e2fcb58d8fb63d344a8ea52899a6c63a8d1a15581cac296064b5470119651c3d7f29050b2d124dd823ed17146658569961f701519945f9f650c566e63d354a2eccb3042bcc752ab4304819ca562955b372621434b55d82284cb26e19cb7a5c954b0f21e10aa55b81075599a1ea565afe52c3))
(k 6 9 0x5f9a632c56cbd0796a94698a12fcd352d348792b34e6f35157608ad10740aec57cdd0f50842adc2154acb5f88ace4ad177071760ee814db05a729))))
(br 98
(br 100
(br 150
(br 121
(k 6 8 0x30cab2fc216ab41d6e2748f67ad44395a0d68f528618f6950da8755b4c4bd1e4e86930d5613a55c1cf6bb)
(k 7 11 0x15707030d1e55aec55b4e0f1719e33d5a2ecaf16aab33d6f0b0a5578bf15eb713acf8183dabc5b8f7030d733d6a57c2d561ec94956a913a256872acda28f2b2ae0e1a4710d67b9b54aaf618b716eab13aaf0c39496530d5707152398a94787b96c83c853a559ed762af1313e6190e9d9cc2950e10f3b7ba3c1b51e3d95a1ec8f52aada711))
(br 158
(br 103
(k 4 6 0x24df6444399271b55888a9c938738da4de6b5)
(br 75
(k 6 9 0x2971108f57c6c45d5e5b89313e8b956274ab2d6bf1313e3dabe22bb08babc8ba16362a48d2b421cfe850abb28e67b9b622d3)
(k 7 11 0x2ad6eb508f8881cd2688a9cab79b4c1e6ab039c2d5679add6a2ac94956c3186ff2522dd570b57cfc122b7276f344576153113cda60a927622bb036ca49d618a9275564947dc451b7f849ca44793aab85abe7e7b023d87112b55e1864f9cc4f91ea90a98887379a4c8d88f88abda6a5)))
(br 146
(k 6 9 0x48aec30c915da743fd5e1cc97a2279a75773f1a6a50a7699293fd7612b61abc4791b498f655b4d5a15ec313e4995611a7330de652cf6bb4ec1c5689327455ab56acf)
(k 7 11 0x88b4c55aec2ecab83abc3cd9e16b116987329c9741d768d1e610f79aee0e0f639986bb2bd0a3dc10b070ca309ed86af15e13e7d1ccc3838514fb134bcf721642eab213daee229d04991355b3d6a14a83b0d5e45c79a944991e39a363d8b555c1da6ad))))
(br 136
(br 150
(br 82
(k 7 11 0x3ec4ba0687aac7d887d4c1b50687c2d56af02b4e70b40d1355b1c819f622a81a1eab85a8c116fb2ad822ad8e0d25fc2d46cf0e627d0f4e95215a87ca495c5cab5785f9ef3745c56a1f2915aab69b0c5f810f0b55adc1cd4681afd8204fcde9652e4ea326e4dce6bf1563d93e87699132fc5fa268d1528193b5f9ec2849b8879faaeb2898875fc2d8ef3)
(br 70
(k 7 12 0xbb05fcdce6c10a36998e225075a8a331cbf1a663a1d82ab06baed1e1ad1328cd712e369073890334ad4308614385fc3ca340cbb34b055630455982a30d751c0c6094b42d46f31467baece625c3de067986d306167363adc4e8a32b4ada0e3ccd736aada641d2923cab27576c3)
(k 7 13 0xa3146bf2ecd31465f885a8cbb5090b3cd6a254ad2d485a2a81976a163adc7b8af28df62a57e08321cce3d946a90da56abc3991ebb508af28c3d94647a8436946a9146ad69b0c50847a8445afd525a8ada96f340c9bc2d462d47d9e6a163b3c6786d2b58627f591475316f4b2262b5475785831d830b30e6a28c79a1695106870a321d1687851c0c51aed6e40ca3679f6caab)))
(br 158
(br 90
(k 7 11 0x8f12627c9369bfc1a68f7faac1aeab44835e367310eab60bcc7f8fa2065dbfc5d8bb8b9e71b0959767db2aacd224cab4fc3ed26891569711655b04ea1cc819775f3cc25ce61263b9cd1234aac448ab34cc428cf3398871e6730e6819a556c146adc818698d86ba8c51c2c1ce36f39b8398d2ab1622ad1b34a8c4f90e398ff1ccd2f3a5834a4c81aac8d9cdf6cf)
(br 70
(k 6 9 0x25df62749787aec1cc9f28d7e2fd5643cfb28c5290e10737398a326e732ec51c0cd2ab5bb047998608736aac7f86d55ac6620fe51a1e3f21e29c87799b54a27c43aad82d3)
(k 7 12 0x9f0fb34d0f2ad76579468919e146ab43d86a90c37d8c33cd7e30e1e9d1e6216a56192e45457a94c133c4ecff5b8c167a5df6087b0c52ade7e22cb78aabc4baec21c7d5b8a340d9ec155861abcbb1e6c1186a30ab578f32ad822ad767d0f34f887678f3528cf295869d5f8c11523aaac54b0c0faab8a92eb10ad38845b0cda1ac8309f799f48f1ea95a755)))
(br 138
(k 7 10 0x146b109f42d5658afc6796e28d62fb09f58b4c27d5628c51c2d031eefb678ab256a5aaa51afcfb61a7430e6a0935a9567db3c3dc8711e43a8d42c32e8519eefb1467bb4d4a156555f6c70a5aa88518e8350b4d62ad)
(br 146
(k 7 11 0x10f5b8bf7988598556c721ebb0bb5b887a06b72ec85afd56c1052e630b5b8a59830b559e6b514b294a3a9707798a3aac28e0e8561b4c216bf5584fafc63a1c0e28d5fa95e62d45aa1ca567857946ab1064f9e6bf1e6558f74694b0f61a742de06798af3dd86305562ac55c1cc114b858a32acd2cf5a90b14af3878559373dc799574761c1da6ad)
(k 7 12 0xbb33c42c3d60aac519a6b118e156b531c5faec528c155b4dfe41c851565190ad331c34c5d8e6bf4f84398ea30fe39a1ebf55b042ad8244ad5e61123d90742b4c69a1e55aed868d22619efba28cf2acd360841da6b10d383b0ccf429070d2ab0ab24c733ab3d6aad14b2fd5609f5f9cc5598e8710f5fa95e62fc63bec5f9f67317e7da959e2ac559ed0729441e1ebb21e5f8cf7dbdd869d)))))
(br 88
(k 7 12 0x156af15a83b4c619560ad7db1e52cf1460a3679ae8f19e6bc6c51aad6a1292ae37154945a8b52fe3628d573d5789ca8c30ab421ea535d1a33d5b251ae56c558f0b049c1cad559864bc16eaf49c6df635d0713e252d74b89755ab5a6ff10f35c4dd421ed7ea563849a06c7253310859495956c1da62ac8d97e6ba247fb3c3fd299890352b4e7af3)
(br 82
(br 121
(k 7 10 0x25abf20611a28c8785aae5a4b4fb6787740c50cd451a1e81cb57ec1085d65428790b2069d2068d5f90f0d2fb2babf0ab6088b21d5aa19a835a8489946fb03990f0baca26ab2ca46a5e3d855946a940e16bf96b1c5684deba930e6a125e9da965766f03948285835d146ad9a9270ce1872953c0e7a2b42fcd2c115663a2e31d0792d645598e358a95197e43ca65ad3)
(k 7 11 0x83abc83b4cab156226ab30c6095a2ae0e15641b057f0316e60bee52cf23646d7e7d8c708351aac678a331d56bf928c70a331d5631ca367c946392b5593331d0328d9ec196855abcc73066a2fc45901519034056ec10fb10395a02ab5babc404ad96b1c518bf28d870f94c2c2bd03558b73057e22a63adcc17d84a67b1b41c9ab042eab5a6ff))
(br 148
(k 7 15 0x15b3d1a681942f30ab18e60bce1e7d8ad50adc9e844da70756b0c438e63684dd4f50d5b52d0ea3cb503608f331c9d276a597ec17f88392e911e687a5ac71560e6a39e8bb28c438e6ab968ab7f840c73519572d79b056e1468925b070aba06f39886d14e569468517655cb60ed3618ad2dc5f9033cd0b96a8c40cd23ec9690656c0ce6ab10b2ac42d139c9e6b71e651982ad96b1d9e8d)
(k 7 13 0x236d312ead1a7072965f9a6c10879febb83851b5c9b9fe1466935c738db4c348e6bb6087728469896a1c731a58e5aa244b5766998f0710e2270f3493d2fcee0c2871cd42c155bcc7981429d79aec79a8d12137799fe55b4c3fda62ac87bce5abb83b0c2acfb63821cd750a8c898e6ab608ab1471b0e61cd470b236fb0ff428912367349bcd6acf))))))
(br 138
(br 136
(br 90
(br 103
(k 6 11 0x52cbb12f2fd260b13eaecad07d35a7c9eb5d471b0bb4191b04721d0656cdd470b2366591e32e9613e85cf4b13dd0646cf749beca5a4a8d86942e5a2fcb1958872b4b0cb65f03)
(br 91
(k 7 12 0x11baad2d252a64f8fb46d62296b39b617370588589f4ea42daf0346e6e32c2ec8ba8caba9c6c3dcea51d630308343841d8cea55c2e962c6a9c7caf9572b0aba9c6df73d17642cfb49892a6f4d3490b3ec21e174b4bc479f6f73aab431c499ef537d86935c34a4e061cc559a5764942b58f431066b927370d73687bd4d06872ae172d)
(k 6 8 0x7dcf5a665a1c65a1634d3ebf13e858b1c2e7aab2063ecbb22e43b4c8b90ecb08365aae7a1554ea1c35e7aab13e6b94b1af3792d3616b1)))
(br 86
(br 105
(k 6 9 0x4bc3691b0939bca51726e83aacfe63ac47b8ba28cf71654a21562534ab3c92b0b19ba4e2ed1f4b4582966e8bbdc63ac542c3)
(k 7 11 0x14ab710342d9e28cbb31ca1bdc36869205474b6190316e67c2c5b99e58b2c2e99e9784999e5d5188720c8b5892933deec39ba84106a163a5a28cbba5aac63849abcc72ecf75b8bb31c9bbdd9e3dc43887518cf0d252ca5eea161825cfebb28c328835094328cc325683aab1d62fb))
(br 78
(k 7 10 0xc72fc5faac5798e2bcc75591b42d035f8bb0837fb1df6b1206146c12c4bb5081f53ea32c5562ed1b0bb51c2c53d7695c0d7e2ec2c66ef731df6cf1ee2be9628cc75d8c7418f710eb118f2b15e639ee839b896cf445d27658af2ed474b5589f15f2b5f8c717641bdc28e6e6384f994837bdf451cce4398e51c41b3c877ba85f6c3)
(k 7 10 0x1550859d55e2bc7f41cf4659861fd8263a84236a34f8c79587f28cc7206519f6aabf129aa8af31e5631c9f15e5198f55a683fb04a3156af9ebeca38b1aa8bfa687f9e87d93f4d26f3d61b4c608c3579a6638c110b51adc1fd825787f69b0d062167da8c51b4d3f2d))))
(br 82
(br 127
(k 7 11 0x19661b0427aaf8593d81aac4f53555855abcc78589ba7a63d36071902bd0f4d8582dd074d81881a96872c596b523624606202af31c4e9230365afc5782d441ccd5e63d356e53499afd82254bf2c63646c8d8c393abca1b1d96fb20e6090732d064f48d98265d353e15e2e4cb49a54508a194ac55ad3)
(br 133
(k 7 12 0x23614620d3af72bcc7658ab19650b3d823ec63aac63a855b3518631c137039bad4ab3ed6e0fb60b0c40e6eb70cb2dd6a162cb08f58add5e26e65b3cb751d55060a116efb99b04658cb7d97ea3042a8d9e1cc42a8d6eb51427d8735aabd3e4ccf71fc7d942cf156a31f650abc658b150956c756d3431caf32ca17d8bf15aa13ee5652c2b66ec70af51aac5b98efb15e63afeab29)
(k 6 8 0xa132c89cb4899968da061969d30656bf182658b18dbec162b53dc5f96aa3658af2acbf0a71fd8247ca156b4d8717)))
(br 88
(br 86
(k 6 9 0x4594623c8b61a8616c706d28cbb31e17192364e54d81996196c77f8c718ecb85bec8f94232c5559650ca5fed3)
(br 78
(k 7 11 0x284bf0a6a8586146a18d830c83a5cd5960fb419ae5da847dc0c2eb2e52cf23226c93126af5a8af1365a956d78d826d4d9ba841ef3950a068327c24cfba6a06bb5184fabcc30674d9861428c99d0e930999d4a18c9337dcd5970b0fb2d4858d899aecc38392f1395797663cd47d8fb40cc7418fb5dca596ff)
(k 7 11 0x6ba8c3eaec51b2c35e36658d719ea332cfa28c40d6e8f2ac4d90626e06d71466593731c41a3d6eaf0d78192626e832ed460eb376591b4dc22cba2da3c45926c75b9f46589b3a82aaaf5bcdcab418b76b9b69b0b1376592f19735428cb33e7235c5db2e7aff)))
(br 148
(k 7 9 0x65ab47d8c725afb1763aa8616b71f65f88b1ecbb1766ba8d4215e979eea13ecea2065bbecd31767ba84699f626ef7509d55ac31f625b13558bb5089695581b049689b50aed7e12d8984196f2d7bbec42d37186fb6392d5da855acf)
(k 6 10 0x13d274ad0bb31d4245d46608ab34cfb18e5192f7fa2ea156b0c8388dafc41d1b4e576a15198244c50c6cfb13721443a85470b5a85d926b521628d5616b0bb3cb4fb0a35a89b1eec35d8c363a855acf)))))
(br 90
(br 150
(br 100
(br 103
(k 6 8 0x97c0c2567d88aec1ee8f5d820d22b755c2c4f44ebdea624d3340e5e2ac9d1ee8f85b2c31c9d418d61173725e85a7422e5e20e26c73e9ae0bba5a350b1ae4386b48cbd1ef3)
(k 7 11 0x1265b8b75d88724d9606d9da4c9f69bdc69893659760a525697a9b2d3b1704bcbd962748f25e23c9d4687d2467a975d897023cd6975b9a625d768d0a18d697659762ed8f2f80bcc22eb74999631de61969d558578937bb2d4b0b))
(br 136
(br 103
(k 7 11 0x40cf313f53e0679cac106b77d97611620c8b7dcdcc77986bc0c6bc4c44d8ef308920d8f2bb29a47d90332cfb418fb0a340b2d5a6b8b913d3ea04639a5772f12b8992724f2b79a7c5595726ef317695957032b895c0c8b2ac3ce6ea33688755cabaac518a339cdd070b)
(k 6 11 0x2346392e6927c304639ae89558c752c2c44840a5e7a3ccbb26e9f9764fcaccdde61568335c9ebceae07340eb33715955de65db1c21ce65dd4e56898586b21e892ec65a165da068f2065db1deeb7))
(br 121
(k 7 11 0x10780a7c44c2c21c939f65e31e16cf2025d90b4055625cc72ec5fa42730fa8b67a346399632cc7808ad91625df74d1f64ec8b63d9418e6b3ee9a8d1165186b4b86b93a7c4ea6e21ca31ad1e1ac8b63cbd9e16eab08728c51a06bfa68519cd03accdc9089308949d3552484bf126478d75981b1e16a5)
(k 6 11 0xab92a2444d345d85590e5f53739a8e162eccb17660937518bb28d970b40865881b0455848a57036594725ac840d969d1469fa6c2d4acf))))
(br 121
(br 103
(k 7 13 0x296a74597663cec14a4ea0d930313acb1768194d446962358e6b0873a86d58965207012c51a56865946a54ed5432d4a2943994b3d3588d2954631c85a8ca5c0ccb438852970332c52e0665a1d628f1031a6221754a27562a1142274b181a22d7)
(br 82
(k 7 11 0x103206b12070142c5f9a66394b0a12e8d6d311abf11b5f9276591b698a140c36b2d8eb199806543c0e67372329bb1e174d18e8592614e839ac47956c781829b2758ccd0b65a74274d62acbf32e8606358c0c4fb4c8586758b2d1f3d)
(k 7 10 0x7f89b5f98e28cab26daeb109bc2e224445b9a74d468558a32accb9b9a64dd35628906988849a7592214932967f91f1146869a1d62276359762eccb4eb241a665d350eb19981cd268d2c46988d39b260307)))
(br 127
(k 7 12 0x699268d17e2ed1acf19634e9a206859a74d1a72f2e893a06cb34d0e34c5361667b2d7ea51768185799f37858bb69c4432d3b5d89e92f24e81a1d3acb528bb15b0312220d3acb21d9ec90c935e065d907698bb14a67b2d3a057b259669a9440d1e6bb3e7ab1)
(br 133
(k 7 11 0xa59d443956a6ac487a9a26c5dd35628927a52e9a21e53696ab3ab046590e31c3998e459379eadccb9d88327c2ab374188528c734fade9a27acb1128094b2a5039e82e9d69ab755a945891b5f88f4eca11064790e11f5739b2c479ae52993038c8284b16baec3990152a36a311b23d4e444c95b9aeaba58831cc809334391139a8e6ecf)
(k 6 8 0x11f4f5071768f8ad44d037b8ab32cbb0ad2ed1e6bc0e7ab71ee5d8e69594b898a5847d2d3b654f606cf)))))
(br 103
(k 6 12 0x2ecc75545d98e42d468f17651b5c5890b40cbb47a0c52861b1c308d2bb5882053b11968a326651894ccc9328d9661bdc4d92b61b1e6ea12262c576445132c58e18f0b51aac498ab0a989a6d8ec9)
(br 82
(k 7 9 0xf73fc55c2d86c11fe23e1619661c2d4264abc47e521e685c3d62186f706145ac542404398a33099650c2d561fca7116b121697a2622d626164b1c8f82acc2c9539ee1fc6531d6213e63ac5fe2529ea9c638c750ac5e6d3)
(br 96
(k 5 7 0x8d858a12b30f34e5210b94c3c94b4c539764eaae22c3)
(br 131
(k 7 10 0x87a52bb3dc5d9ee15550c0d0f1ee1b48558b4e52c30b15d8bb5585db0c4a542b169bfc15661c445091eb15d824ca169ac6662ecab34e020b150b1c65c3c618c328562d394bcc659334a58613a95b0ccb5784ccf6c3142ab638ab4cc5392729405a6c9)
(k 7 9 0x3ccc32c41e6a15b90f61957111762ed564a451d76ab619fe0eebb31de630c3fe063fd2961abc404b179b1d921630b18ef315e5da8407385d658eab23e30dfe18f012ec509aeb179b4c6598640c90bfd5e28480a3c7fc7cd7698d327699bcc99a3f0363b269a7b)))))))))))
(br 102
(br 121
(br 150
(br 82
(k 7 11 0x8d98f4d01ae367d9cd7e25cbf63c748587d97e8d98f4d0b77d96a5f98f1da4a242dc1ae36c74b873274c70c55198f1b5f8c305196a4bc6cd6b723609735c6ce64eafc2fcbac78eaa45b860b2c3495ac70d2b74b88ea165913383a068594f8d9ac60b157f29)
(k 7 11 0x54d144ba460a296a6b54a5c9292a5aa256f1b0692a68e408a6aee97103549453154646d2e8d5bca4246c52d6921a55220e816185dc1c949022b45da54d2971294a96a895bc74448b4a253a11f69ce45aa266e214b51465ace636bd))
(br 142
(br 105
(k 6 9 0x5697a9741d230629a6920ee9758862d5d3f25d26524aaae57b1b2761625ab5e7e9193f83c0c8386935d3e1ae6523449997552d56321)
(k 7 13 0x54a5c20c7328d6e31cb74997b3f1ae46d2763cdc4dc65ccd3faa85aa5cab92e5b8a49ac25cd6695285c96a970909ccd2a54982752eb95ed5428c39a4d4ac58d84ee0e236639a446ce64e98ea952d5606bf0b5658d72665cadcc7818bf18e5bc0c5b9aebd8d8bf35c6b98e4cd6f031722953a2958ecb90c8c659335d98e09765c8e4e29425d6e9312e6b8a30d644a5d6e5daf636fb))
(br 146
(k 7 11 0xb7058a8dae4a56f032062a63647d6541c35cacadcc781c8d6218f595293f16e6bc6d7ab517a46d4a46c51452ccf2931c94d554b033582a4518cf2952c0d8abf1529489b9af0346c24e3f3f48d07588a32d28924683ce57ad3)
(br 158
(k 7 10 0x2d45ebec48d625eb4c52c0c58881adcaa89d3054abf162d394c842c4bd2dd6a6988197a5aadc528b95eafc0f6b95e8a324c9f0ea42a5d62d3aa85aac45ba945296a2d692bd7d8b709713ed342ac44b858a5c44a7da6bd1f6a5162529395ead5af1b)
(k 6 10 0x975bc6c8d91b69ac406960afcb5ac8ff31c6598f590519968e12f1f7f907ac865a6b4d6321155909412963640d1f27e29b1f44a0e1dcaaa4c8da151f4bac5a729)))))
(br 127
(br 105
(k 7 11 0x8fb0457c1ca2a2a928448ce3ba4c42a7c6289ca534542a5e362aa42a5c09d3598b293dabe0e27ca2c6d2341c49d3e8b89343c5596b120e23a92a74919829f6585dc1cc113a4fb2e2a2ec9312a4991eaf099a14c14e939214c1a6a5c9ca7e36bd)
(br 97
(k 6 8 0x256af23414acb57afc05152abe9afb0cb9186b22c57b2d7e15e52b2cc17dc9c5f8bb31ca6996569829cabdf715)
(br 101
(k 7 11 0x31caf16a2d5193ed061074d91849afcfb63a947d8af91ac4554b59197a17e5a906af1f691a2d4b271f6838b59185ac8d6217e9f2d57a24d230b731d1657926fb15731d26bf152448a946526b552c6c919f60a922682b515e24e36bf16e5798e24c339174193bed4a10e48d1e49ad49190649bed622fc8dad57b15)
(k 7 10 0x31d7f1b18e5897a18e26641a955f4d2464182f69aaf9993363c5418e922f51d0892f55f4d17b1549c6d6efb1128a88d8c88ac75f646d151219fa0e8aa0c2dc47c6d26b523616e8ba36938abed620b58da2b192362dcc18abed7abb))))
(br 133
(br 94
(k 7 10 0xc12dccb0b96585ca6ca35b8a6b2c91c945bb06328d232b50a52dd96bf16e65929608b712952b2c94b065a275370d7b4a4660ca64b0f1ae24424537231234d844a6ce70f232a35b844ce56a0d69b0ee3d8b94a4d6a327e57a4d7f1b)
(br 88
(k 6 8 0x17263c64b523a5c98efb0d792a464f491c756b1b1299284e98e6bc96320b79fa471d4956b031395196e15ea38d852ca59622f590cbb4ca494c8e4b0f)
(k 7 11 0x494a69730327e28e9a40ccb91c6c3061e1d4c55f891c6c918c560c0c42a4a60c3c26e7662cb51b2924a81a364ee5a46c4ee0687a3725ac828e6f0317f1b31e9a46d332470328c1af1981a0c35cc541c3c51afe52a517e7d98e4ce520cb5287535d12b512651afe364a54d0832fe52a50c7a6c8e071d11715e638bf81d354a40e3a0b732cc181a34658b732e06bf08d2be4a15e65c954a60c3e52c3)))
(br 97
(br 142
(k 7 10 0x32d270a347c0c91a0e5152341e0719065c8d5e32e4e494b715224f61359552cb2e662570713695adc5493a2ab332c92335b2e06bf18e145a38795b92b63d360628acb17b239385355e63adc5864ecb8abec102af2f52d11629e5611b2b47c0e0ed3)
(k 6 11 0x24e7b9273de463042753e14a9d1255194ac147b2e1e8d14552c9b5196e49cf714b451467b8a557ca596bf14a29aa5a29374e45d945579ef4d8abec09caf62b4b3ed46146bd60a0ed3))
(k 7 11 0x919ac539262e52935afc8a9238d92616e49c6d1551bec4b8b7305254561e4548aab29cc6d6a2b28ec6c8dc55f6bb09748d3a608c14961e2d294a32a52d5257b8608754bd543497e7da949cad424eea5a9f71d0e65186b91927258d85fa74246825aa731b29ab98ab2c27e46519552d59627d8241e3a20f394dc87ca449c6e4a3044eb2c4e93940837a55395ca8e2ad3)))))
(br 138
(br 127
(br 105
(k 7 11 0xd25ca641e48718a27d6a7d16ab91a697112371d08f95e994e87dabd1f5684dcfe49d3a62d2e22c32368389b4749e9529c9f59641d116291b11d57c1c9ab2c1ee3e22ecb1edf64f44bce637114e88da4c7d97292a371f2d225c9f3cc44275214f98ecb56ac44b97e23a46d73553f9074e53db49391a4b9476662229f272b14756abd)
(br 93
(k 6 11 0x2f4a0926ab05ca3a79176225e89c9f562b512662afc24d1f5897a5fcccb38cb8e8c12828ec6ccb24299add322b4cb1271b588589874b46d1f8893d2365bccd7afb)
(k 7 10 0x53416e5797f337d996a51966194b4ddf7111567daf4a0a3a588b1498529328e962af918ab618438b1568b14eaac164535412cc8d4abf0bf21d4a24c9d58ad596196a523e88a544cc9998699a68cb8ec848899655afc4cd6e8da2222c50d39919069d65ac5f6c7)))
(br 142
(br 97
(k 6 10 0xab0a332d072dd7e32d0755aa42ddf6bb222485324b55a518ad09d58c45f6c709b9ec63a65625f8b1cdd2351890cae0ed3)
(k 7 10 0xa928cbb0a3919f655b1c3c83cc0cea4f556b516a2acb50cb46e2e5bbed760bf274a3248c2b969af4659565f9f625455a8cbf9685597b2d0b73c97afb5d814aa98da8d230958184aadca391a36ab15a1529588a36fb6386bc0c2ee22498d712646d4645a960611e45a9596a915a65ae56acf))
(br 136
(br 97
(k 7 13 0x14b18e5da54b13dc2ec4f9367d23e2e304f743895936872ec91bdd3a7924e27479879465d869274a5a958e18f4f257470af3e98aa2cde06ab0a92f4c51234bd46a2a7606bf2469b87f19cc12bcbb3dc8ba46a30bb958874d4609767ba6e5b0f1065c8692e55a1472d2ad4ac7a781e5ef1fa2bec4794652e5a22e3dac68a47c22e9727568a2aa49962828cfa5cc9d7ad3)
(k 7 12 0x40d1b23e8bbec8d8ad819f616b1b25f0326efb678cb2acad25a56bec5492d609232ac6098efb5688b2acbb13efb09724e5ecb5ab3c46ccb3edeebda7ae42d5962ec5ab2d235c8d30b565a94658ab69ae57b2715628df62064be367d5a8ab1825dbec55855946b18d88b2ad4a2acbb5cad59e25c5bad425e36bb112fb176ab11b2ad62d32e57ad7))
(k 7 12 0x30456b1c40d8eb90a32d5623dcc123655a8d4a5eb5c46d7a16abd65c9c7d8b965826596c1162bb35e9a15b0f16efb09aa74b72b4529354eb2df6f71963ecab52b044c84995e4c94b9aa8d3a1f6af1471f56b4d862fc60aac51b4c7d9394d48dd05a6b918246d76305a6d70cb196b51f6a99568daec65a36d3a0c9d7b17))))
(br 142
(br 129
(br 90
(br 103
(k 7 11 0xb723c4bcbfa485d90c6cc724a1568d2f4e22ed644651e32ce2588cb3ed7e5188b0e31b908c91471196a949da7e96896a2c96a8e36d7046d845d0ba4a8f31147890aac935681225d90aac96a3c46a5c52a2d96b9)
(k 7 11 0x95afe8a5265af324296adc648bf859562e4d317e9735de63243cd11496824465a8911651956a55bcfc5597a12ecb6485f9631146d2d237215b93f2dcbd0976bac497cb42acc7a4c85e723141277194b56e4859205fde5034548418ea9aaa924668aa52e5e707))
(br 144
(k 7 11 0x12eb71565cb3cd315e3eb25230c748d922dcbb31d9efb0b79186994755c1d862dc8dc8c57c1d921f6991f6918bf30cd796992a967b1430e0e57867aa56e0ba4caa4916384c98ecf4b865a64a694f525332d5f879aacaac6c55a36af12d55b1e4602ea2d6e46d8ecf7d8cb2364ea64ad05d65883aacaaa931b4caa45587f24c55a753256b1d92a5)
(br 150
(br 95
(k 6 10 0x51a54910f3639222dcf3146cf0c75598628d9e799ac67bed52a51924c8f20f33889551a944cc7f61a655219ea30e2f32dc9f91b3ce9ea4a6522c5)
(k 7 10 0xc719e6195e2ad8f1118e33ca54ccc754922b70ab679862ad5e5d8a1aad8f07052a5d9e2956e3ed862f45e99295315762dc4d94ac963cbc48d07618956786793a955e8911e43c9229918667aa58a24479897678a3b0c2fb1cb70cf5b82fc2d8f6755aa54aa3))
(k 7 15 0x464d35694a34cbf6199e3ec83b0c234797db3c4a99ec9107619113ed9e1867b33d92c5146107618c77996e95196b118622de667956a38c9117d883b0c0e265aabcc28cd67db3d7e15622d9ecb64a95520cb54a942fd4b19162d31f64ae3225e95afcd383b0c978c32ad962c52f56b253b45))))
(br 105
(k 7 10 0x35de63ce46b50c9628ab2f49db245e993235ac6c888b1799113cd2e0cb58bce0e152b10935a8a93d8b14bbcc568c72a4f63152ec98dd1441d86152b5798b92d415241d32c548bcc83b0d7f2d062a5d62126c54c89348c91aae0e2d5960a39ccaf95b15861f662ab45a8af62c1c41d6acb64858927451723ccd44bbec6590749ad5e721)
(br 144
(k 7 11 0x149798af32e46ab216658cb1535579afc8d9e65793349d96fb1f60d22fd32f34b87d946cf3cc4c8735592eb754cb425c57926a94cb24126997f8ab3ed9e12d4c9e56ec50af14acb918792ec1a4a53159e97968c30952958743648c929479879286a967cb452b2df6ad052a4de61dc930a549bcccb2e855b255ab5)
(k 6 8 0xad3ec79afc445e62bcab24d929d123628295e6bf3268aa90a925d4a33cb73265e5fcb418d6e5591124d9e445e62fc57996b1ae8cf2fe5ab5))))
(br 98
(br 150
(br 97
(k 6 11 0xc9889762acbf24667a64889073cc9385f83a8d563cc9928c799fd7ea520e44488d3cf6c954c0c3ec4c83da95522467b64a7622f72223ce0e41c51c4646d3)
(k 7 11 0x51b4c17f0394b3c1569923ca3678cf7b881adc559462ad2949e06cf608ab3cd8ea50a369a5228cf75b93b2fcf71a723649212fe16af2062ecd35e888b4d92222a3146f714a5496a44547036782bd4a67c0cc70bb4c94a67b06160b746a9a88a8c5594ac740c51b4de6d7))
(k 7 11 0x1ff0b22291a0e6082ec9983bfcc990b4c34d9267891a229d61bdc35d7a41d9241d870f079afc2a54a3fd5eab0acaad4a1febf94b063624685b5cc3878c37b8879562a57e64a9485abc8796a19eb564b5c579118789d2a57e918a928a9d64b0e0620e48d92af05ac8d922068dcfd2379b5c088d1606f38393991b0c60a36264c990bfda725))
(br 94
(br 150
(br 107
(k 6 9 0x4450b3cc859e6951e65dcbc2261630d8221661b0485aed2b0f10b578975290b136f35a8a51114dad50e2bc8889129652c111264ad52b03055ad6222ac326369579b4c3ecbb34c8197669ad622f7)
(k 7 11 0x19f0332c24d3a51bee22f713a35b4c28c55b062217e295f7117b9a63dcbb0fe5db061ec30972ad4a16ebb2fe1e17eb52ec2fcb5888bf85abe060f65c97f113cda633c5d9f65c94a3256b117bcec69846d465abdc294bb12252a8e530367869a7c519560f764ad426546c165a9428ccb7b88569ae4919723dd4a28cab29582c38884bd965d98630d470309526aa348b4de727))
(br 96
(k 7 12 0x13f332444fad435a8c1cc9d919195a8d713ac369bdc938d312a5dc2dae0ca254a3478915653a55ce5870f2169192a518a335c28d866b8d741c6430d0b43946ab22285ad60635c2758723196b57b8254a3479594e90311ea355b0c8597661b5e1e13f591364453ed724e3dd0349e22c33fda725)
(k 7 13 0x85c942acaf48c0c43d764e8cb4bbdc6b9fe2c4a343d721173fcf34b8a3918ff30e0e550cbaa94648e1eb94e90721ca33dd221af230ff35e46156c33fe0e9192b4c3fe0e1af39879117b811ed308f4dc0dae67d647b9123fe0e67a44579ae28ccb7ba964ab5)))
(br 90
(br 150
(k 7 11 0x2944494ad733ca09026b94af30a91ee89528a56b88198e448c754a949e94ad77988912f42e067baa44fa1632dee4ac49cbd0b81ae455972146f752b5d9f11043b4c65bdc4393e55c8c5ba0f0b578859e6c7127819eecb528ab34c43a5ecb19683c2c40d9e19e559268f5d84bd0f03126f765832cfa4291246a1da7115c88d96f032ac3de22d30ab2958e26cab69bcdaec9)
(k 7 12 0x206f333dae282d37fa346784dd0f5bb5cff46881b5c81b04cfac85b9e6679d48da2c4412341eaa8fb4dfe15214b519361b479276b2f381c8c246a381b3daeb10a2b4dfe48c90a07075790f34d0333daec911b3fc51aae863dc33cf3b4c0d1a3cd3a43cf71e64ed4185c0c33dee33e060b78590b79c0ece42cf319e79c0daf3d8c8679e7033dc85888c0d9e7fcf55243c28acb4ec0d92a5))
(k 7 12 0x222c148d870f0c3242a5638a360aac30ca563b246080f29d0bb34b06220c1889e4c957b0e1e7b857a8ab73cccf03cc468a60b0e0603cb062291b0c4abfda68f04458230646c387848d867fb1c11a52b0d463cb055624258bfcac8ff4458256646c3698af1fe55986c71fe91b4d931f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [104] [106] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
