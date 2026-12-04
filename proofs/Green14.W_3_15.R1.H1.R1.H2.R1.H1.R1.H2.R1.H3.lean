import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000005080000000000000000000000000
def rootB110 : Nat := 0x2082000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 125
(br 136
(br 105
(br 86
(br 127
(k 4 5 0x2c40ea9758af40eb6555626c7)
(k 7 11 0x4bd7a639cd2509325d7ab9087ba58e2c57a9b17a63897af445d3a9f11f3db1d5e17a59ca44b44bc866e731d28f31d4a15597962ef0979789758af4c75ccec7797a11e9f9e93727c8da6eef0758ab1dd214b5d07392af65e12725126b5137499364b9d431cd23c8bd27cc744a96430908da4566274bd5789c9dd3606933acd37478b93bc9b8a547972bd4b93f2aa2944fe5a75b29a40ea52cfd1e4bc2d8f13))
(br 92
(k 7 12 0x4fc4e9174bd1c4baec619624ed3f8789721c5319c7b1262c47b4192361a39943394a14f0d126bd428ef31c75244bb478f68920a0ce9329c97978419169d0ce931169774cac9f98e3be8e3890d2f50a2f4a3acc3494797bbcc7478b33bc9da661d68e4861ec73da6c9ba7240c8aaf68e17a96d2d5153612435ff07)
(br 88
(k 6 9 0xb327c9720e9b1163c5314f93144d6646ddee90bd988f9106bd618970fe4bd1c59ce6260654baf47c97a9b7fa644f907578ff207474b96627699a1e97d9c3bc1c46df277d1d367b)
(br 90
(k 7 9 0x17a40966a507741c873da74869021dcf6424e29f095a04f984a9c898f93bd03438ff0ff5e9f2c34184190ea50779b87ccdd1b43c243bc4d669925e3e4e67f94a27c6b1e58651d3726284cbc619ff3f43899296268f)
(br 94
(k 7 10 0x48c4c428f621e5e9b0f61ed224d439c95154cabc31cf14ca623c495a6e97a628528e1e66e97a3d862144be8e9ba3c44b1e129f09b12e836190f978ff3c44393eb307397a6c7fa3663a250a20e30d129120a43a7d1ea5)
(k 7 12 0x8f03a9c4990aaa26767b63abc3da621f481d1d3989acc41c77a6c4dc6cf15d88d9e49fa6e8da5e87236e927aa5a5e46cc7a38732166f0912f9e8bb4dc4c10a39cdcf14f839ca53797ced660ce8329c47c0c485e247a7c429124d90547b1d86a5))))))
(br 77
(br 99
(br 161
(br 102
(k 6 9 0x46c8a8b92b65b070afb2c3c099969ce1e4851515b2d8384c94e7f0b15a46d0a2b49faae6af910229d322654ac3)
(br 137
(k 6 8 0x15e2b5ff4b24218e965dcfc244be272479d4a6594f9418b9294ad31ccc244bb619f221a852eecb1b)
(k 7 11 0x2b4c312d3aae47f90b552e2a51fe9898614ac33fcd420e627f8b96190f4feb28710626f0b988851ec1e54a996196308795b2d39bfcb1b0ece27f3105714e7ec3aca544f8f61eca7a15862b4254a539c3e772121e10f4feca9aab4bd988751575512daaa6a2ba69b2ab4bd7f95529e399ec349024d4eb65135368ea9f5c88d9b4910d28509f2ee7e8daf586e9)))
(br 128
(k 6 10 0x14f12d46d86ff2569b84a9c6722954f96b348d94f12266cdc6f99b3f96c4c3c8a3a6e85acd23458910d2952943ca665a2cc479bf139f869594c33e63731)
(br 150
(k 7 12 0x2a8ca3aae4bd0d29d16620cb34e869073859d5720ea5ddb50b27d4adf0811a444e16755c97a52a3c0f2b34a87499b3326666abca7a8e87acd3a1d26d19a55089419944ccc6369d572224912557a7b0cd579665e834a167552a643683694c7f3a85b1946d4c8992f52219a398fe4a8cd299d48393ea53c887a76950ff44d2351c39c2eaa3fcaec4eca3a4958a9d49092a46d073ca94d2ad)
(br 40
(br 172
(k 6 10 0x99047a047b2a8811ecca2668f216df0da999eceab9125748859087b82af4496c64567e1d4f20f6651d55ead2669087f9f8999ce1241c8f37d16484f2a5)
(k 7 11 0xdf4ac7499b2519b3126a9c8cd4e489cc6ca19b2508f99c4ebb4726292d2c2b5052941a50a52d96529888722acd4167258d3f1be3dcce6b4f0ff424c3829254d47521e8daf48dab5d29089ca7e5323cdf28f1b89d545693a1569d2b4aa3a513488bd276123a42ed023ac4d722150515a2a8ad3acd46492256c959b51))
(k 6 10 0x17a9110f4097a4c9224955a65113335321ed7a2bc3d9e572334929b479569d4096278a6ad3c91641d5e950cd8491641c95b7cf2a5)))))
(br 111
(k 7 12 0x27c950959d52a4c89922c9f64abc4ad4abb041a04459d61a14a9721da249535266751353ca953eb9096cddf24dda20ea529e418d2e3b92b3a9764fcb425a95495f21dda27d998d189ac4544ea4f9222548292a6d214334b9a89d6b21fc9f15e75968cd809293c4204829d53a1e54a6692d58cdceeb3)
(br 87
(br 61
(k 4 7 0x13319a68907236d75ecac899dc3c60e6ba7cb3)
(k 7 13 0x90c1c1d6b22c4754b8d143449cd66e6b92110675133869e25ca7c5e8b94fa4e0e7109512a688e72f3e5262cc9516668d94334739b9fe12acd8dbe49ba362f5732f3a8951e4b94fab47891324a9acbc1f57a68ac41ccfaaca54cd1621f5594aa2622d9a5719a44e5e779b897af495539293fcf11629999b0d3e60e4bc0e67d869f25eac4498bd39a544fe1a7cb35ae99))
(br 93
(k 7 11 0x13d4c65f0f2365c8b95691b428bd47cfc06942d0c588b9408e95294c349868f9f8951d4a511f2d10252986319e65e970e9529622545ea161a2f47ca1a852b4249de3613f9788510b0d8da1d7225a9f9b51346d3347d1c45a1a43c47cb47c9e54f6182c517213e496a7299c359a484f984c1c7797a1de5ea3d622545e9cc5ea3c3997a77c6d5ad7)
(br 75
(k 7 13 0x14341a2cef10a3d92f5687b214a587b444295a479f20a54795b2d10599c265e0cab9173093daf44193f8987b23e66266f93444cd0f95a7423cc62b45eb5ca73f11e29a2e861133684e9733f43c5e9f2ff41834a0c791d47799ab47f947998b94a4ff879ec9f85eab4988a74717ad799a3e5ab11016897a7c8710b93494a852445eb5e7e2421a25eca4b9b3a567b12a5c94a5ea161ec3)
(br 135
(k 7 11 0xf90bd2cd3246d5a910b33355a9d1865c84965f0946d7a3347759a144987fd0d623457213f4ad629526e2157252b449f6185ca37470852b4da78cdd667f1124f8853a57220d6259a2c9084e8aa3ca55f213f2134572071a1c84a1a5e4c52a50daef9345620ae4fa54b125e7729c4a962d75e833509979dd6673)
(k 7 11 0x4f83361a90c1d7223c278753cc1d6217a8735c4a90e5389f6b89bcc4ff588855cd0c5c9620f25899b3759a3e7e8b1de1dcef13e6e3bcbd2c5ae2cc9ba8e48992b1458b325eb926289ac4254f948b0c869a2598b17cd1c287210733ec34ef58b5cff1b)))))))
(br 119
(br 93
(k 7 11 0x12931d1b0b1688970ce4bcbc569e4b118e4bba69eb929e978e94be8e63c245883aab49325d7215a8f31d1b4887f1d26725c42cfe4bb1d4b1325e2e5560b99092f8da154a588589fc9712f3a9628f1f297a4d5ad7)
(br 99
(k 6 8 0xe94e92b52ae47f889cfd3b84ab41cc34ba5137f9134888dc4c2b6870b52aac4aa12195221220f74f3aa75721234f14b64a8e655291b25a910e7090e63fa955ab3)
(br 129
(k 7 11 0x19cf12373104ea36ad0ceb3438bd21a4ead4b32ae8e2b458c34ab4bc4c338b32acf64951e2d4b3978ad29e37092724f95a4ed4e2568b4b93b078cbd263d9168722667a3ae427d7a23c8d91e8b5a92114390a4d722629e9e562d7)
(k 7 12 0x2c4a1ae45e87fa2684ab51e8322616a5ccbc5abe5263e444df21aef13fcce2951eb51ae528a535d1eb14188f2122547520dfe50daeb5033a14f152acc2868519c8f12ee934a16b908f5c9feb145cfc1ed72588e92c5131727f9ae8b0d73267a749cd562b47caf43390956ad4958a7aa9139c9e2b94989114f4f5233127a978739b88527a912b50f0944d671b))))
(br 126
(br 104
(k 7 10 0xbb097588c7569768715b090c73a92f4e92f44d3226e639a52a07d4f94c4a9cc4ba2e831771358abc4b915194854c857b1ca3a7eab4a863a2e9fa0c4aa7c2c6630f4eb0c2750a2747b1966a11e4bac62a2ec99a7e0ab9)
(br 99
(k 6 10 0x15e1674f61a745393126a9ba627715f4f4ab342254e0f7054e93eb90ee4a8c32254e52d1318695187311138590f61cd4caa50b95650e4a89fc2e262cb394c446cf685cd59aad)
(br 129
(k 7 10 0x14f0b1489135cd846b858d3d733314f5c93d6694f61c8c29ecd9e866d0d170b930cb1a3c4e6b1b05295abb2ce2615abb2cd9a2b33d14a4e53b4f618aaaa2276734f2b5732f101a795a434b94b84f5873f1869e95b2f53861a7430d2aab2e4589730da38ad2e5af31)
(br 134
(k 6 9 0x3eabc57b342bc9c9beb389a7413f3313edf3d9122cc8942ae45c99a25cbb0eeaf334eab118618620d5f4f588a7cd59a95)
(br 139
(k 7 9 0xaf28635d728b27abb25296a4c5654f59cbc2555e4bd055c8b1abdae9f12e14c7320d5e17614d074f2b57229e9ea2c47916b3668832bcbb89ac480848a949957a1e27aa54f93d25a43c66c6e7aa522666cd5022c6af27abb29e9d1ae879772907fa7c6d2ac3)
(k 7 10 0x2bccd27aa51e2912363f9152e4f146d5e45a1c789be66858c15224c62a2bccd4acdc988ee4c497c241e54a4a90acd9ea9c4894a6b98641497a2458ab572122cd15e978b922e7e878f14fe368712f4fe6233676a702c5bf134883fd2cf121edf529722b49366cdd6735))))))
(br 133
(br 99
(k 7 10 0xa519a5283c9cd3eb917211e4b9d4875694b20f432273f52aec4fd3b3fd2a4ccaa8771fd4a48cfe2647d374fc546264dd3f2991f4dce6ad66aac12a9f0fea526e9faad0a12aab4c93752c5d94b3f47b0c3c6964ee1e1153c51f4b9b84394c4ad4a44c954883f90ead6699c2b5228aa3e7eb3)
(br 75
(k 7 12 0x16243d728b172669aebb17617abb9fc4c4fd768791350d5a958ad1725299abba78cb9b8772eccb22daf33276a190f16a58b5c3e4bd3b93ead999cc17a5c962d7999334adfe52e3e4ed2b4cd43878b5294ff3346fae53314f21d72668cd7fd0c7c9552e4b12ee1a14a5ccd57b139fa0c4569e9792d48447be69659c5310a4c9dc8f09f254f9418ee478e458576aa853959c67e13e5ea242994341cae1ec3)
(k 6 10 0x26e8384a99aab6b88710eb39fa2c8497234416c739ba7d861325297278a1c344e645cdd670f10920eb94f956df29e2ce5e29441a567e30c4ab360e22d5150d0f4bc958a545d3daebb)))
(br 154
(br 56
(br 102
(k 7 10 0xb311eb11392ed1ec309f916975a84e91697588c71164bac44792af9236c3558c7186955785dbe4951765587f91d4f3db1d5b4315621ea7a5695578a7a569527295a1e9d598ff46c4e9728dcbc4fd567f8672bc738dbe55a93)
(br 92
(k 6 10 0x61a443a9629d18e4084eb444ea2d629725e87a42344ad1d25327ed78a92f35e669f09125c9d618206839da1e45a5d622b72143d03075a78adaeac3154fc5c1ed5e15e339ae754f8754e8bd27d5a93)
(br 72
(k 5 8 0x2b4af2cc57af45d95e2068dc4d672f113558935796650c932655af90bd6ba7c1e29f2bd7ac3)
(k 7 11 0x46c0934a9cd5a22d62ff0e641926274b109f3996649a567646d332034b4e626af11b21eaf4a90f4eb0c2ac49ab4b17f94309f9d9cc31d3e830ab4ac4c4a8ff56a4d5e2d42bcbb4a91eb11564f8bb49ab5ae2bcbd0af4a93eb515e5d8bb47ac458a75865528e9fa360e6ad286b17f82ee36b16b887a36b510f58a758731))))
(br 63
(br 97
(k 7 9 0x3da5444a744492a335225d0b34e88f3356a23d728112223d3a43d1b4fd2a25c9d2544a88f32a465a106952444a93a8f8bac49f8bb90a3646d0347a942bd2a236955a8e91e435cc2955291740cd64c53e99)
(br 137
(k 6 10 0x2074f4dd3f1660b98dd1e067b08f5a95a5c8ad2bd9628f0346d3f598cd244b9172a55dcbc668c7818ad24636f92069f89fc6c6bc0e868b83b967551a259a2f392ec9fb5e5ab1)
(k 7 11 0xe91ec414e995829ba62e9f1666fa072f08326eb396903a18831cd038bac49ba064bcb18d92f21e4f9165762eb15ccc451e062e61e9f89b8ad8bac49fbe6c622e7327e9320c6392f4adbe2c67eb318e8bc0e9ecd2062b4af3d824e6ead7c85cc0d3e20c9fa2f03176968bb9f95e8dd0d62d710619ab51a2ad2e45c95ac73d84e92a66abc9899ab5048d2ccd96a36ad7c8a19cca1a0d62ff)))
(br 127
(k 6 9 0xb911663a9409166b1d5a4c4cd5a899a2cc75c9ec2628712acd5a855b1d5af90674786699d4e878912758e3344e9727b23d2ec3)
(br 137
(k 6 9 0x28eb303bace8ecd13f478ad278b92accf0309ca4566df1862449d5989155b1c33447a4496b5d625a88f528d73357229448be463b355a97)
(k 7 11 0x19d224ab0c25556255665c962df14e5c92a29c95879ec45d6231d868f07ccfec25c90f19e363e58ead18e8192f286b18d8750b145c6ca396297c0d7252c97a8f0343c3c9063b90f3f22ea18ad49c6d9a0a53387b1de36910ca9d0cb818918d8cb879e587310678193f3345a8895ecf5164dd2f4b80953354e8ba3c6c5888953c3cf62068dac445a3681ad452aed9646d0323673266972363e5565caed5ad7)))))
(br 63
(br 161
(br 97
(k 7 12 0xbb11b47c5c5888323d2b2b2895abe43b45d204995a8f94848dc5c275073f4ad624854a22a4cc5d5e95117579761725320cd79fa1e9f1f223c5894a839f84fcdd175797611f178d89927420d625655e952961ed113209f4cabd2a4e9722249923d4ac7)
(br 88
(k 6 10 0x4562e731165320e4562e81a0c4a9a24348ab4573311f22ac8f8191741d16cd27e4fe365d91713a8dd1e071310646d5620e8345bfc57a0640d963e4959e28da5576d7)
(br 124
(k 6 9 0x66aac63863d55254892d7f8cb2edae25b6566ab446cbb4381f5314a90f4b44dfe0ff95d34838837fcb59ab5)
(k 7 12 0xd112eb518eab2b463abc35d6a5d95e2e44aabe1a296b92bc89cb49bcfd0f6884c68f133344c68e83ae446d6a5c95ad78187f8969a59aad1562b576a513a52ae441899558f6af63d9481881c4c81b356a34572172ad0f14aa95764fd2b177173455f2f18e2baad34422a714852622a9fba42e8eb2129905485074f5c840e0a4fd0390ae5ae9f))))
(br 97
(k 6 10 0x655c881a45624c90f51d3719ac74ec9431d3a58c1419a63acd3a5ca14335665783b9ae7d10f9bd6562950b313c7b9093f46e1a4b5377c8bb52c9b9af0f46e56b5)
(br 88
(k 6 8 0x20cb3aa9d4918df5994781b34ff2424867e81c4c5da1e4363644c839f88dce491a3646e9f3d4fe06d7)
(k 7 10 0x14b1fe669af2b167370ad5d847b355644c8759cfc8d90331e9640e8e08b40d72930cda3ace567b2262e606122ad4fc1ccaf4ec244ea6ecd2e5672f0ba3a52f484ea4ac95a7f2318e1d573038485cc0dae9f095a7e9bb35562555e2269d1374ab35664852b4bc4b6cacd35c4de4297c4d5a1f509166cd44d6af9))))
(br 87
(k 7 12 0xb921a90ad4909ecb115d8aa561259da7492a2a2b5ae555152df05a7ae64220eb90e69d2d53386a7c5c95661890ab434a449d41b1c434c712545506b94f8868e65cc945cc144fc552625e9330c8348af4486aa25e484d258a5c9da7d6a2bab982849bfc9e8732ad633b8ab44558559628b2993346c5893f211ae5d1624faace619a6913a9f498bb10f1b10e31cff39c3d8695)
(br 93
(k 6 11 0x2fcacad2ca97874c553e25d634f13f4a906479564b927130ab929074a883a549f5ab0c4acc712ac33e5565889531d5acd256484953e55612a8725c818f92e67e935688f25d62d7)
(br 99
(k 6 7 0x121495151163d986555254553eb922a4fab40d2952cae97f8956189d2644aeca951f225c73b2ab59aab)
(k 7 11 0x989e49da269d5ca0cab0b94f82e4cd95a2e938d82749f49ae45caae066712a4e8ad498b94f8244a6a555649c5e3620e932ac55b342e53ed7819cc868cd0f966b5d5613ed75a8ab10e6b9054560e9f5c90721d628b0d7568669869d10666a2d6212b99c35031175527e688854590258c544867e27d2b34667055c85320cc3186998ab30e7e670692c5fe5c9869d1625c9214ad9a4ac4f8f7216ba2d6a97)))))))))))
(br 126
(br 130
(br 104
(k 5 7 0xb15dc4c9f95e5d962c326658e2e2ee360be45a062ab92368f89f19e4709)
(br 88
(k 5 6 0x1528bce44d6a245e7294d3c37cbb12e51cef03a88b312e3bc0c2555e69c5e7313)
(br 72
(k 7 12 0x8fb0cb912315f139c8b923e8db3692a91862ec33abc2ae164693eb914a4953ec3a4847aec4eabc41d3eb920e3bb0e731708f5d847d1ba4a9453a7586455254e5730323e2065e08f53e6a9ec7d2f438c347d2f5391b13edf9b884c8ca4c6dee19a61d2430e7a1868f3bce62eb3)
(k 7 10 0x64863a74955783aa75664a426c9f918c794d7431d066b93f355c952711ae668a533466aa58e0df4ea7cc959846dae31e12a5335761ae4fa17351075d9af29252929175d9036b89f94d23213254fd857281))))
(br 148
(br 88
(k 7 11 0x45c59a9423436a5d7656c5441d0f459de5991543c4199220d2b0d578ef52cec568a943477a1b151762a61f354d90f52cc42962e2555e698b327a951673187847c5d76c322a3dc57b243dce6ad1154aaee2ef5)
(br 64
(k 6 11 0x6998ec31095984aa95870f15652b5c1ea6bbdd5659b2445465548cb21c953a54abb0f78b98e174f718f0726e1e53c47d0ba790f4da0f594bc639dee95d92f3ddaeb9)
(k 7 11 0x3bc7a936c75c84ab1d5a09556b1c4255ab34c84d566990f7126af5989b63ab4a9649c43dc8a976ef31d725744da54399ef35568bb2b487a368ab5d520f74d986b309b21e6a26a1a4614aa6d8ead4c8c7176ef1762a5af1b1662ed8f0b14927f0b30d66254733dd8f0f52cc45984a976af09545576d75485da0e87a16950838bb8599d2b671865dd2c3bd772f10f59ba54af1)))
(br 139
(br 154
(br 88
(k 6 8 0xb94f95a11f3f46c47d8d23610ee0bb2451f61a78b4ac28f7abc4a78b93361a1d34f7893f50d4f08f4888f5288f20c715cd1ec339)
(br 97
(k 7 14 0x9d344488f57885f43da2b90ab3452a4bcb0ba5720e6953c53a81066984b8ab2749e5e20655999c81a36cb15932a3c58e3625d1e774891b0a3ac69f53e92808e9788e94199c8f2068794b43d2ecb40a94669d246d22788792be0246c63acc46d2a48abda299)
(k 7 11 0x5dbc416648a8a99578bb2cd4b01044d76a91ee1cd9a2ee26ab1ea5c99ab34087aacd3258487976f1166639770152c2c13a91648af6b891344f17a9721e4953a44785db0a44a298f010d34a9d2f152a7c1726732e9214a2ad9a5cd2455a362b4f55ca46e208327e8da4572e9b0841ae5a23346b99abb0f54a9d247d9aaf069d665e3d59a13e5374ae5e22acd7176a51763995a2a8f12ad2258d4aa2abe028d)))
(k 7 11 0x19566a94b45492b391167b89f2ec4b976c396a047492a1a72f0f54f8d327d8e5da565af108125eb34de7b0104aa946197257c56720f747a944f976f5968548ea52ce64ab10956195e7a848e72c33d56246c30cbb489e32d095a283391ea2a56023a5e215e4b9165332c8f58ce54b4d1254886697657845cfcf7225569122a52ac6722bccd10a4bd1b52cf46b88f2b48d66c5602c9))
(br 133
(br 154
(k 7 12 0xd3122bb10f59976f510f59b34c31a62b4bb6f8d39f8c31e2a9ace1e25ed30e62e506df0b93c5eb0fb3a1c4067e9793f34e3e3c4b987a5c1668b9f84d996732621cd9ab38785295ab369cdc19b511234fa1f3158951247713250f59bdc22d2f5d8989ce1e7bb5c2b4c90d389c066e44c56b4c2b663159f8f5494528c32cd333187852accc30d32ccbb7a986951762eea22960313262a8b363ec7)
(k 6 10 0xc718f230f791acc25e9bc3c3c65a34cf798cfd663c50123e87887d742561f490ca69cfeb33163a94254f5aca628a8f510f9b8f57bcc5156885ca7c83aee1ab116648d152a32563a1ac9))
(br 100
(k 6 9 0x11329d151569109d89ac420ec726b03668f71665d9564db1e275123615d388a740d158e2061b090af3dd139a9133362b01)
(br 88
(k 6 8 0x4553520edf1139aba4929139ad4440d079d8912ecdf0b6f789ce451cbb868f79acc47b9be5d8871bea7818819be870ad6fa9e2a13eaf40cbb869034360f59)
(br 154
(k 7 12 0x2e419d4e63b0c2558ebb1ea5ca7d01046d5a9b27280abc56b3457a7d8e44c97a8a48abcf5598a719ac761a642c71bb09e225f1b989139c9033dcc780a94538a72bcc3488af31cdf18f034553e29ccb0af41936c7568c75d8f52c31513f63c4e722ecaf3de028d)
(k 6 10 0x3343a58e40cc753b0c30da2af1ee186d14292a7aacc40cf19c8c78485398f039890931d038086fa44f1404a93bc78a6280b1c808c798c0eb2a5))))))))
(br 116
(br 130
(br 132
(k 5 9 0x40aecb90d314252aee5e5445dc2e7e34e56b309b4093a2669b4ad42c709b42d02bd)
(br 138
(k 7 9 0x80aa44d9624042c6733f54846aa58f1322e598bb46c2b2752366ac750b0c40863ca43ad242a51b39508459664fd3d620754f96663d242451a162b327cc73acd44fe46949639a93741c3392e639a74f95a06c2b9)
(k 7 11 0x1231662a58f1303fd62912ed2b5482c52e57cacbb5e847e9eb9107459564da3eff11b1363ccc948b331e7218e5c553395c89baccc71225da02a92f49a8a19585f2857620522b91015998e5eb0e8a24abb054d1e733f1515da6e4e433aa49787758aee8f35139a98c309b48a366ac7898256722c66b17048ce57224562a90a980af49c8a19a8a95589ca45014d846936a161b1dff1b)))
(br 118
(br 144
(k 5 9 0x87a9452915568699a456c54a587a8aaf30c4d87b9ec699a5662ce1e54d7713)
(k 7 12 0x2f42068ac745c2cdee15d9a8bda2bdd5a5dc4c5c94a4e4ce544a1569075dc6caa8a152c3c98a1e05e953518d8b32f4a97bd1d0f17a77aee27250a913634d0eb389917113b0cd459956a15788d26cd36184f8a93bcfa15f49468eaa10550f6339d66a1f4579168d1767550865176550a73f0ea41d771b22c2c73f9a8b1cfe468b91b1de9ad8e8e6740d84598ad2349b6383ad25de18e7511a8b9acc57315))
(br 148
(br 82
(k 7 9 0x1670f2ec958b39ca1e3bd76a121e418ef5dac46190b5987bcad1717b074184daf485ace1e0ba22ca633c2d075dbc43395a5d8bb6189b0675d916d312b4195a0cf6741d770ba2822def0b9d9392ec56977451de34e6e87d562721)
(br 94
(k 6 8 0x56937132e45ccd42bd7656a1641c48cc2ad2ed374510f08b41ac5fe2ed86254832ec4ac3d5ef10c34c94e578bb43d3725)
(br 88
(k 6 9 0x3fcc326a8aabc928c32be2a08b5c95e832b66b172266189aa2cbb1069d5cacc44cff4195a12eb944d76ef)
(k 7 11 0x2bc5988a92b0f135455068d5789734c41d1aaf09923506c761846dde15d8e9b10720e8da6d3563b0d76a1098b1d367f88aa6b2157ab44598e9a921106a115aef0fec78a863a6d07166499063dd5631d361165954f50c552f2b14e495370f085a5d561872b0c78ad3d07508a794d252173512e83994a1a42854daed02b9))))
(br 154
(br 128
(k 6 11 0x26248aa4c30c74d9fe0f12ab1cbb34d861ee913fd52810af8fa2e7b863953139684fabcc38aa644b44dcfd2e44d7644c96b0d8e3c4ff579eebd0a5a7f177889727ebb15678abcdf909eea5)
(br 138
(k 7 10 0x2ec8d9bf371bea71324acad46b1c0ce2e51669a5e9e2ec334c3b8a5e7e34e6f0b11a58829a7c5691b558d312e57d8ca68d08b9fa366995eb15c857a359a13eb918e57a84668b194d72812648d9a657ac58717)
(k 7 9 0xaf0eab958987171ee0b19da62f18b8294cd55bde17251be7b8c75d829ef15294f5ca7c469726692f52ab62e14a559733f0d361881186f1528972cedf5ca7c55972ad12a4fcdf19d4a19d2e0cecd2e43b92e3c4cea5b3aee1721)))
(br 94
(k 7 12 0xff45c136f131c33916ff878ff8d850dff0f186215ff1b9e8a915e54bfe5b0111b4d9de10a103455da6e46256246b8a05774585c240c789d544d9534511a2ed374d91825cbb40d14789025c843cee439e4789026722c3c88330cd240a5d4b4d85c84848af2a4ef8b820612bb26e8b1454dbde1725)
(br 88
(k 5 7 0x45c4dd0f256f78587ba1f598bc94549de4fc9741e1611a8b12ed31a6c328669abe2f15)
(k 7 13 0x48d8e59c24878ff96a54858cd8bc948b8ef2cc8116723848779373de570b0af2e61f179290f42d1742421eb33be1643c69bc62f251be7b8bb838cd1867f1eeef0819e9865cb4e2e0c32cde279176598e427c25ca68b5c897117075d89712e9561845c5cf713a4ede267599a46589741c87c5ca6106cd2569dacc9fb0cce8185c869aa5)))))))
(br 111
(br 133
(br 65
(k 6 10 0x94a8a43626bb1725e96a17aa55da1c334a51fef95a84ae1b3508b90a95720a590ae44092b4854b0915b131297c91589bfd7a9710d0bd27c8ba2c857266c1c3995a5a88124268a9572f7)
(br 57
(k 6 12 0x13305694b095da1c0ff96ac4b57ca1a2c453d3eb92b6425ea5c2e61a7c89f33643070b94f8bd5690d64bdc2aea647e46156cd3fe662e490ab48faae76564529075cc8455b3686c7)
(k 7 10 0xbb12e3dc808ad9fb1d3612d4a535b38339fa1c23c9b9fb1d771310117a7cab41dd5b774b85caac9b1729f2b4c97b8cd136204a566d0c2ad9aff47c5c8cd559135d89a9d489a0489a95373f6382e53e8b13e1533364a6c90aee0e53)))
(br 154
(br 124
(k 7 12 0x11b0ad2c4ca2ccad2c4ea2c49b98ead2a8b14e91b4ac3c4351ba2abc2b4b52c61e2b4932c636ff0bb588ad8182b58f038f89d163373fc438ad90b1e1ef5147419662c531878af31c87a069cacc81aae3e2c44dec64adff510ea6495b610ee95893569514dcc636324ad43e42cd)
(br 130
(k 7 13 0x272a91225091f80a349c9234f992809c40f6b32c4c7488af2c59211ac75d81ed52af2ccb111ac79ca0313202404a96397a24562ff0f626c1ed36a963846a2c1c592a957838943391478d9554e65e915992111359ce562cd0af2ccbb8f8bb948c714f239c82ad629f18f392ee42f5)
(k 7 11 0x2bc1772d2a70f11b3989c342c55e4845d95ab15c8ad12e56ae46896663a6c9babe271504cace7211ac7568c75dbd4167137a8af22697ae453b361a1452466eaf14e4393e29f2144d1a58ae431e72b0b362b230b52e61a8a9157891514b13808b92f4a71725e94ec732c31a2cae22a4accd868b589a6466a26813d8f113989c34b08c79cc550146887bc40e62b4754d93943d174368c5562ff)))
(br 84
(br 130
(k 6 11 0x7c87194a031b0c92e8e321243391019095992841ea631c48acec62469f1b29f2148e72cd1398d89e95663ce646ff17618f25648bb9489bcf60207b5787b4e9ff67167371664db1e7313)
(k 7 10 0x485254c45d8af4c5930d113808c986bfc2c5763fe1e176b93fc689366488d5dc4e1b2925e4be1a5561e049cbe1a24e0f4557831e5b0f15598859d1e5b1b16aaa9530ce45c0d07a2c8446d2b12b59d1c59cbe025144acc5930d6684acb466c346686396c6dfef9))
(br 77
(br 124
(k 7 11 0x418e70920a424bb2be5e2bcb366c347a99a31c50b2464926ad848bb1921cdeab11269498ead83c8418e7a9092d4858e0eac72a7093d5763c49919a979dc9099ac75984cd3b3125aff1373fe5a90bd5630f1920488f2955398ec9988c912f649cca3acc9ba8e9384854cad96ac5fe31c80992af075968a1ce60ab112a4287350c93aa8731e65aad0de4998ea3acd9b1b)
(k 7 10 0x8db1d0d11342489c558e86b2408b98c55a2b11922c45da948ab26a62b489a1e773dd6615387a1c7a88d8ac4c4699215a6952c858e11a52c2489bd41f4ad58c55a2132b308546ae48997222ab946aec57b261b2911b3b9ee1539cc6c5d993290da13f5140c958e27b1b454215772968815f2f808cd9cc6c89c9464ca61a15e27d6641cc75da8427d6641d76a50bb7aac42c59a84b264305))
(br 70
(br 168
(k 7 10 0x17289c3432445976bda2c2484a1aff23651612868569cca2abc57962cd15af590be442468ae6aa0ad6397a20cbb2b5a3093e68a17656c8456c2463c4deb29090bd6662531f4197a3d5135d8bb5885da549f126f91233fd430d08338af55f05)
(br 161
(k 7 11 0x1051f22be023fd059cc3418f3991a0b1503268aaf2e61a5662a7a85895af57c820d5ecd04f9cd5e55976f582c845d878af4b12b5fe3454a43441af55e16215e832ecad90c55722842be0eb93e428576d122a89b1deb29)
(k 7 12 0x11b1615c4459565db46132322691cf45664682c5486866be47fc16368a8af334b141647390bb56867648aac269a214a53d5154bc8aac6b20e709156cd2764395e2b4e6f57c8bb1064cd3739abe0b211165d814e8b91a1c55bfcc61a2ab324bb18e7c9a2ad39a26414528fa31cf73990f0918ef51eeb90f799a56af44d062bd0d15ebd1135db452729)))
(br 63
(k 7 11 0x31c1ea9f588f544d4b211930d2028690d64962ff052c858e3d422d63156885dae61b291761eb2158c144bd031270790a1e117216690f12658c6dfef90bb64962324b17f859a747aad44bae4c916a9912144deab19489793ebb12f6692f89acc44e0690ac60a2acb32aaad0b1126ad90b3441d624bd0341d5a4dc9d87bd41270f46d6a58bfdf351)
(k 7 11 0x45486b244f88357af48aa1a5e845c5562ff16217256c5455bd58e3d425c8b58c55a224d7a2ecff0935eabc419565dae61b290953449f5784f9224189f49abd7a32490a7d630511b5695658824d5a22d63217a8ab2c59af9)))))))
(br 101
(br 84
(br 107
(k 7 12 0x13513d1de1e83ca44bd211ff133de6b0108b4a4f146caf23639ab66a40d1b22c46abd9215e7f26a91039c5d5e8d23d63150f74c9153dd1a0e2b5194328579ee553ba34979ee819a8f7242af64892a72255319a9dc5a88d103a3a7699a3ccb611235793f0758c3423d7650d0f40c89a4333339174851643c49aee5a25a90a4a9a9cc55c4d5ef9)
(br 127
(k 5 10 0x25a50d538a9cd13056a34b13262a808c9828c92c5137cc6c29c4f54eb139877899353e5270f)
(k 7 11 0x6781a1e7bacc7ca5c45d1ebb0818087719c9ac6df2912428d845c0d0f9a9357b88d99c9782a944cca622e8b5990d20f1522a80c5c9290f9abe4e622b3741c9a92164c5c41e2b290649765e909174abe4809921075da845dc84ba324e225c64a9c90cdc3494a48d1b1741e7305a29290c98693b2f25c4350515a48be4de12264956f93bcdcf7121404ca20b393253a55c5e26af)))
(br 133
(k 7 11 0x869f2d724235df2ad04094b212556a1ae52a555a2c4c34f93759c3c1030d6b835cee735895a09e3bc3452922129a9bd4e7175590f12242b248492f7a9cd66f72264cd0f45dea53c4392f2f84890a540e69556884a0542f9435aebb)
(br 70
(br 87
(k 7 12 0x1e31521e4187341d761538aca48abb55a514415237aac487a02a5325164553f21106484948bb2b64295399052c315236456723d61f214066b170ca3c490b24b13b9231772983c345d8979a8b12b47fa54e620f2120e879ff2945d064d4f52848911729a544892e5d9de26f9)
(k 7 12 0x40c3c92b0f25c1a2678da1e2033581a948b88299c7f8daac3e52243c48bdce63dc6b8d761c6c4c5354bd237a9af033f916b107aa26979093e0e655c6c8d9ff01688243177aaae064cc399ff0f40c214737fc6df2ad23611b56a1c40a4440a36a58991341d0f121898e7177a840e37052544d636a52067cab48b9f23c882c0d178dac5aebb))
(br 63
(br 154
(k 7 12 0x2428acdc8a94735e274b0f597a1a0b3569aeed2c626f722644dee48daf03166398f99b8769f2ad2ecaf059d1df2918985a92258d1d8615a58be5fe28eb16bc6c6b8992c58611b48c4c58b0c56bd45795a50d62d77c857be4c32c5ff0f)
(br 161
(k 6 11 0x588af8a917290bb89bb42c5ae2bcb17ac145a9133fd630d02b5ee5dc4d1b9491544d1b3ddda0ea4fabc57a8490a367bac60ad10a12ac6bac60b03176157138187aad46bac4ad8789ca4b134de36f9)
(k 7 11 0x4342ec97c0e127fb243d4c990899688bb21e9986ca41fe61c6da22ecd7908f746e1a4c5230ad7acbe06ed0b32bd3a1ae9f50c14226565ae98c8c87bfe1a1772144cff7a82ecd78da436d242f50d18d92f819f60ab104aabd379094b25f038986bca496a534722683a9b372272f87861d352f1ff071622b50e488b1618b17fd1e36f9)))
(br 56
(br 154
(k 7 11 0x56a5c818938daec2ccbb2ac559771b7ca445696287bfc22f031ff0f5688b588b15dbd42448a9f297568f55888b10422dda40962555a8ad2c576d710113b1713a678184f16a678d8b52c61ec313e254917c8f943c50c147ba1f0d21f15ac88d9154150fb3b443d9628b2429fa191f4bc7fc3cf78089927c2b27ac3d32c31164190f7aac62eaf)
(k 7 11 0x1930125287bd49cc144f96246caf4ac54324b17a88bc55da82c0c3b62a828f70f72ee262be2b671ef1794b443268a4ce522d461a267fac5a30d16a5d84eabe0a09f56976f530c568a15db5dda15f151af0515e4e93e45bd563212365892140d0f46d5a24c4a62ef508f58b5d76f9))
(k 7 11 0x2c47f9ae73192569226b93c51d866713a4888bb0cd73991629d1735c9e11361d1ccf03095102d72954e2952630c7fbc4f54e8a723678acc7cab478ac522294d72c5170f07a9e291598d75a848b5c45bd562f710f7a840a9478a364851b40a8448ac5aebb))))))
(br 131
(br 105
(br 127
(k 5 9 0x3c45ec24266832b57b151630d04cac65af91179cc1451d334195b29)
(br 124
(k 6 9 0x20c9109649aec4e65245e5a4e6424f50517721a28f124a90a8492ac6b2c30af0ea2050abb508a14856b092425797611ea12049cc856af5)
(k 7 12 0x78af4242935e962b9090bc69a43515acb0c45521619eb0b24214ac70bb38af5e20e256c843895ab10b15dc35722c4bd4842bc4e4e2bb216b30d14e638a55ebc586136bd16a2ed430d17721849153c42e4a59c97656c844857252846c855ac77aca4122bd38929484458a563ce4489392ee43455c9154842952a2958f39618c71725dc85eb05)))
(br 133
(br 93
(k 7 11 0x4a452440d165609522e8695d8e53152466b96f618d730cce53d434584186194a6717252a2e53430a16694a2e4a53c8cd294cf45b1c84979021074bac8831f27356cb458a0a434f920c7c8f938a2d9a14ac7162d116294be5ea484f915258c35af33)
(k 7 9 0x4149b09127e0ab920abd11e3a9221e28abd53eb11727a9ae434f1418f14846bc342a4ad1528595ae448d16bd4dbdc284a5244414e69f5c87aa7cc91fe66c8c648915c8f94855a734d848a6c90a7d86c7))
(br 84
(br 73
(k 6 9 0xe2568715d886bb499ca4f99dabc456522d52525e8724af776848ce49992b246365dd160ab922a2667bc35159487ba670d27725455da4a52d2ab21495f2d710599894bb5153e49cc1636ff)
(br 93
(k 6 9 0x39dad231214be5224640e5e8776823d1a43a160ab905891a730e26348e521298aa1a8d21a96cbdda4a50d495f2d7)
(k 7 11 0x414ed48d3b33433922ff0ed415721ee8bbb4f96ba7c529da35ce627e46af1054f8b13b457be5ae1253eabcc7648d713e6ba2c828f9669337fb1cc610d455ae64ca48aa5a7b8c986bb44cd212a71b64c144f95a6b95310b2149592f9399451e32548464c346493f0513e64a14638d77885455ed73261a992b6469b)))
(br 77
(br 124
(k 7 13 0x121544929ea7fac43fc39b35624b509192cd56c6c14366a767a9cc669ea992b2669ea7158858a427356c3c429324857a1932156b1c96a429493b0c990d4ce6498c933436ac466a6490ab44a5063992671a8abc92895b0d332a29319a3d652335453d643433884a51b28a7ac8686a14288dd1ced2128da4d5abb)
(br 144
(k 7 11 0x2f4ac87bd0c7bd657a64a146497a7aab42e4fe578bd3258e2e48a9eab115ebd1623d51a4a97abb388b921ebd3245c94a5eaed0a15e5daf46494ac756ca47b8bd0e69f57899d658e1ea669af432f44fae45cb1cac89f48e8649abce21871b3dc5e8b92a2c3acb1c50d23458c38daed0b05)
(br 134
(k 7 11 0xf7948494e2f77693346d3982ae4509e219aa13c5322a323414399059ca2b2938abc82a5e20aa1429292132f38aec192af9984ace4738783996d99b5dee1c5762ec8b2be2a4cd1b33471918a1aa31b19b330579eec73982955272753243aa2dfeb1)
(k 7 10 0xbb0f776a0ab90bb76bc43d44c976f19485d9631b8285895f298aa542ee5210af7085a4c6e0a0b1949fe8b252af8a8bb2461211657977291ff1578af48aa4a7f866c9466c26461ea8a9c4f11ea8a9e36710648d5af79489ba671528a99ca48dce42848192d460ac7))))
(br 70
(br 168
(k 6 8 0x424f531cb10d110a8b31e52b916233a1e2c4ed8189493982a9d8ec30cd415f24e4f18687ca0a732aa64b3642324ad1eb3918ef194abc2bcad7c850c6d21828af256a11f268ab652bb)
(br 161
(k 7 10 0x58e2f391fe414855c89f15ebba282ee0ab922e82abe730d1767b8f79ca663dc4acce6b977058dca4ac8ff3b495a6705a48a117657916b19c85d98e2555ea108f1fc8b5d84a9755eb194c544197656915253450af4989345977055c88299d0f252c71458d8a5b1abc33a3657aed860bb45c14f9668ad48c7b98e19c835795a1fc8b116af5dca45c88b27d5e2e4a15dc1421c735dbe5eb21)
(k 7 11 0x1059ca569094520b39918a794ae47b8b948606123a2ca494cec415733963a0c3fd7a20b1b4548dca482c8572930ce4a61e27ced81890cdc51507292364ece58ec312f849058a93d51466be450c16421156b8671dc8f61a84a52c68d8d184ab652bb)))
(br 63
(br 168
(k 7 9 0x48cb91fe27e46af2467fac4579f22e490be50548d3e48cb93d494a46af58a0c849ea5787aca4ed21e42636f95a897bb57293252484d140e5e1eaed4153e1ae7aca505588f52bc4a91eb125249ab5f2bb)
(k 7 9 0xe663882c8572485ae9f14a3496220b214553eaf1f26b8a527d72589293b44cc5cff1624cc8d5e8b15e3b476a5243d217cbd48dbfd6a13986bb49c8d727e4305237295ca4c1a6524b457c345295f219793e0f5949c494ab56224294bd44a54256b5df2bb))
(k 7 10 0x17af71631b272af15e4f8f95d8f93fd1715f059cc34768af12aed4143fd16b19cc540ce9322e367b98e126ad1723e5ae6189549a857621c7b20c5e9322ec8358a2c6891b236f14557a9357ca4285762c51648cbd12b2912a4590705578bd1ee52d151cd5f051766b986f94f8bb2f41cc8b82ae4948bd2e49d82abd2721)))))))
(br 86
(br 141
(br 124
(k 7 11 0xe6a726a3f9214bce73731c3bd6a24c26e7349c86aa3be4b090e621d261cd62ff13751c98a8e94b1eaa31c4d92347928c728e63a6c5a9474e449c844996224cff50e04aa1525d9745dad66287063a8e5db493731c89a88b331e72919ac4c90898a4295192854d9de1273109b6492f5352721aa8b2a4c9b3be5a043d0c9338d844dcc789d452126e1cd4e2649163cc66acd)
(br 118
(k 7 12 0xd70f79aaa7131133de6b312624d627150ee4690e34cb33d9264c6a60e268942ff35caf9e8b94c4d77b85a9dcb314b515eeef0bb6b8b37bd4e2628aa914a4d95ed197ca4469a64d8932355e1362a4bb43cd6260694aaeca9a6daf21)
(k 7 10 0x163232caff0f64681fc73a1c5d6218e31ceaff98cd468a6221cd7508d73fd6251cd731c639aeef89ca45e8ef2f4d1a688d9194d978d32cc5ea4c5e9de68cf4688d177c4c498c75151b210bd3468b2f94c245799a121a6c2424263a6d92cd918c718e4f552c9069d4e5a26cd39eaf5ff01)))
(br 151
(br 132
(k 6 9 0x68921346b2a516669a46acaf41ce425e92623c7359b24908578e6c90af34e42a5599310c3255e88d2d4a568ca424abb4deb22ccbba39256481c5eb513bd26f9)
(k 7 12 0x5497a81c4d311ae57871346261ae898bd5cd44d187ca434d4a2ccd343d5e0c63989d49c3daf21098c3d3e12b94bdd0f5989aace2e2a224c732666a69cc6061669d1671709d76c0e42f515e5d84b8e7338584b9269d4a6264b42ccf29695e7326a769924d4ed5986b99a7ac853149a746ba2698ca61e262a8c4c7a99a9d81be47b9264b49ac3cf7059a94c990a074539810f3589c0d1f01))
(br 161
(br 138
(br 148
(k 6 10 0x3c8d12c4a19988324ca19fa5c349130e2d75e84a97a711ea5c8f3212851a1fc871e562bb1fe5c93643a5ac714221c931ec91a353b2864210649a76691eda2af)
(k 7 11 0x27f315ebfd231de9f93f6385db1e464fd0f17abb19a39b1c12646c857aaf8bd64638b15d8af0832c2809cd5e8d19a2ec835c8e6b18b93f43c8798f21859310c73da16991525e95e4fd3163a344bac5ff351534a8ff21da240d632b33f988731aeab13f7ab1c398185068d63abe42ed))
(br 124
(k 7 10 0x7fcb4669af2119a0e6c70e649aedeb1718e13563cfd7619c949fe1fe6727526970cd2450611e534db1e671310e6ba8e92a4219a7add47ac849ec962f0312639864a6c3d64298a4d3a0871cc9b90bd40ba8390b34419371363849a7e4ece4336021cd632d14e31d3652d2639cc5ff0f)
(br 128
(k 6 9 0x12ebd31c98a6a31c39af65b0f089b1c63a942ee26bd9686488794c7352b1e430b12d639ef230f72bd923fd314869a0c790a947ba064855ec9a282ee16a50e620c7346abe6b17)
(k 7 11 0x7795e2f5173bdef1321e2a457af627251766b8329fca2a355e35e1e8189d2ac9b2bc439aebb89c843fe1e26b0f4f9298b899846a0def2943c21e73989333de530b45d8e1ef178185794a20d631718e2342bd1a4f8bca45d9174f90f1071763bb642f5))))
(br 146
(br 124
(k 5 8 0x1315da4299c2c638672bc48b1e67131763993785839b1c48a42bb77c2427ef535e6b03)
(k 7 11 0xb1acc2c3be2658ca469858bdcc743d03039bdd6290c5e6a34cf721e52deeb3099a96f752992c785bd42263db1cbd142ef948991de284916382258f5990a943358ec90736397648af6170909ac3d0343831deb3513f177b850bdc40e6a69cc47b9523dd7a81d46261a6578a7530e64ea063d4ef34e2e9f21e9d9ee42ed))
(br 124
(k 7 11 0x7fa071f15e18f217a9ae7f8a94d59a31d293fcce35c669ea98a747a92d66b1c96a66ff3dc3c5a8bb77c5c3d91eb284ba74af2527f99d2a31d293feaa545ea27e87a74ff0cd4e95ec71032db0f4e887a74ff579ec1fcaa48a3c9f95663947949337f99e6b13)
(k 7 10 0x1033fc0d31ed42f75984850a8d63ca43fd2a528a544c87852b1e26ff9ac047f9a63fd9213e31d454699c468b958c5c698c73d8c74689734d62ff9a868a646925a579a67b063972d312aaf90a3421e954d8899aebb2a8b3255a6b194c541ae68c3e52123352a4d11a24fcd398a562a10f69bd445cc769abc579a64fcd30c73aabe2a54cd38794c7a869b1d5e2bcf54f99c2be3e81869aa6f5879ee42ed))))))
(br 141
(br 76
(br 124
(k 7 12 0x2f42390e84ad44990169abc21e12b31a64da6a2d4b32bd2a16b012450ec316628ab32d6124050957cbc488c39884d88769cb43a923357fac44c53587848cd66e09119c8f698b13fb0c16c4f5e9629b0752449e4d4ceb3a387fce448c947fa1f29092aa53634c9b59d1c3aa1e2cc9b48cd58f1315e5589aaad1a2d5de0ceb5548c70935798e7524536cd)
(br 118
(k 6 10 0x22ac91a649864ca67aff10f86854d36bd344b33265313094af53655b5c4a98e254d75a87122cd326d7a3bcd326e638917ba6d6731)
(br 148
(k 6 8 0x18f31193132aa9e8bd2ccc39892b4bc34bfc43a5ec333854ad4c36bbc4638989926ba6c95b4d7a1665398ec935ddf09)
(k 7 12 0xd7131262cd6482c5367d335316bc344f58631ca719263a6d9b15206638bd6b9031672f3de630113626d9b090b1619ae2b7356689ab0c23592cd8a8928f798d342c586668c398cd5e2262a2b2457895619a74d80c5c5e8cd9a83a8c348cd4a4a62c98a8a9cb445cf4136bd0e6a99eb244c57a0a53f8e69561834469c5ce69517a859ed360226216a29d0b4d9eaf612ff))))
(br 66
(br 124
(k 7 11 0x2ed0e53a4c978b34398ec92621fc9b908bb45d371234f82b0c167051672f9b869a845e9769ba390f21e931a74753c242034554bfc50e4a9489b9892f9b821d36bd126b51421dd36bb0a926c82af8aaca539495a6b3a3848a842468e5daa418c872aaa2a4a8154a6c4e942489474dacc4d8c948aad8f1315646853922b377863aac31d22b32ed36cd)
(br 130
(br 97
(k 6 9 0x545210c745ccea122e5398e34446a84cf2b17a688a731ea214e8d34c9ba48b331c959ca4411b3f26d8e34e2ebb2862f6a2d7)
(br 70
(k 5 11 0x53af414e6735d020a499cd755cac9b50853d249b4889b68ae4478d15c913508c74d89b285aebb)
(k 7 14 0x50cd31fe2ed72a92021dd76648c77f8771d4c94068e2f5ae9b16624cbb10e4ac9149d3c09348d4501345665dc4d520ea7721cf72e46baf4439aebb4d848acc812f45ed45a72f1215586397a86d84d1287211215297b014d863976d129f2118e7fc05521025ed849c97b01699a4598f731d36084d4d4948acda62454f1a347103a3c4c63bfd527b)))
(br 118
(k 6 9 0xb32ecbd34497a6c3de5249529a3c4ca2a262f4c99e9398abfc43531485364c490b25562455117b3125f215db5c899398a82ecd798cbe1a21f3f16d4acae522ed0f35e42c3)
(k 7 11 0x22f211ff0917659c04538d71af0912f84a63014d88b2cca7176425ae4253180a6eca4062e1654dcf498861a9e7b09455febd0b318e9b98a2a2429b84a2e11554a6c3360284aadfec90b930d76648a1176ef898ef0da5e9a3471de1272b5ea42a78482ce1ea513d5ebfc599a25eb0de329))))
(br 124
(k 7 12 0x12f2c44a5314d4f23452a28e7f22ebb58848ce4489774582b0c64a8e2ecb59789132450aee0b091015a8c31cd62ff1764e49ca44d39b85a966589fc5a952d3166671224daee8e122a128a12347928919a848b4c94a729b82aa58f13059a445a967011174dd3559b24e61669140453b25161622c4914dd1d175d8ab14759aa444a9cce29c59aa58ecd)
(br 130
(br 164
(k 6 12 0x7f0b3a78b366aa435d765e8f759a6c84b4c17b092e4cda39ee334b9638bd6b9ec3457235d768d0f713654d3d9a7f85ea6daeb11a61227f9b848977358b86f4d4a5638671355da349b1fdaec3)
(k 7 13 0x54525176648bd6bcd48194334e1a26c779a89d162a5235533905d954899869118e30ccecd9a8a3c4e4a40e1221b37808bb9490d31c9a8c986d1434e1b4f3fe735f27e2ec5c89b58ce61a2ed7a172912eda244ccd1a74f3445d93954a6d8f3326a0a15dcf45dca44899b35b08cd30cd72065ec264a244d73fc24542c309b48942324c754b36726d))
(br 118
(k 6 9 0x3fcc317a5d986d710da78346730d619392ecf198839aecc36bcbc649766b90d0d786aa503a889a9debb35e53132724952264854c35aef7)
(k 7 10 0x1de295e280d341df31668cd808cd8ab246b9861aeb10b1b0b0e2a0b1b1b342255b66b0c979860ef6158b5de33517a5888122e6bac426daebd1392a73154b262a27abd8489688b2a67abd80bfc1cdde6b8ef344bd5d90930cb10c74db2461b5c51e6a7798f138a8bb16a3bd6261b5de329))))))
(br 76
(br 151
(br 105
(k 6 8 0x11743c48a1f1315e2449ace44dc3e26f90f911e9f5a89cc4d0f59bd4858c38bbc42528159887a8eb57c833cac98c3d7b09)
(br 89
(k 6 10 0x26c80aa41ea73858429e4429dc3babc3b9cd364c4274ee33c4c4389ab4626af54c3c425de2748099d53030428e70d98842a9639c2dea256a48e70b3be12f7)
(k 7 10 0x999097ba06ef1aea90ee478f54a8cd5490d44c99c25deb50f14a8951e2bd344e21949554abc3990143439c25ee1331ce1af743d621f32919a7abc45ec249bc4c9b94e7b99a4cc999cdae0eea1405930d57a6c8485ec24858b70d9f84066a86bc50957873205090734a90268bd44097a3d5a2f11370d878a8a3480cd606c3)))
(br 88
(k 6 11 0x45c6995f2904d9fe2661887d655e2067f21e7b9ccaf6b883136d766c346690d047a466b179dbc44d859bde1622c4593e59a766af50f54595e45d136993f13ad734e06f9)
(br 123
(k 6 9 0xd717b0f21e89a76ed1af230b3868ed5497a690d78693935e261669b4ae1e35c296b3a3c4c579670f769ec35d0f769433d62e9f0bd6b8c72cc43cd740922bd849eb0b)
(k 7 12 0x1092128babc8bb4c45d866bc0c47d3f5786195f154258e4250b69833c7e061369eca4849eb0b87a1c17a59ca61e0fe339aef945e064fd0f35d1757852922ab2cc48e2a43d5e4a6129b10f94a6ac309b64c2ca3a7248be58e21f29166619f34745c859477cb1da7132065789b638c7618a68adbc66ac38b8d743c212c955b1e16cd))))
(br 123
(k 6 9 0x419a70b17b1721626ab320c4d53e58bc62e910b1172ed8689abd47aac62e17a69c260b471da82848c5d0558ce4529723bc39c35035882161a84a6d7ad7)
(br 105
(k 6 9 0x25e6b0f963c4c9791544e7e0a9509e29f2466e296f9454769f313a3a1c51ce23d5130bda3c252305)
(k 7 12 0x13b3d62eb1335050bd9ba8e6b99a4150b3d5633309b226a99f8b133515424338f99fa131309b84c168e434424ef134bc978a18999a58bbc5a9425897a44d533f6b889bb43e5eab10b1d65631518666962f18baec549de0b1a8c15ae1af3d1761fd62f51ea61a624bec2589e3358bc0c8590940eb242c2a5225ebe62644c45e06f51334da17098283dc159ac7))))))))))))
(br 133
(br 116
(br 97
(br 94
(br 81
(k 5 7 0x41c27ce54066e8f0979fa0e9b11a3c5324de023c53ebf)
(br 75
(k 5 9 0x78a7ca8a8a4a8ea829451d5e2475cab124225657889114091d48447c9e0208e8323c34a6de2a5)
(k 7 12 0xceb309b9cd664dc6c23d3edf0e55288f295ae5f89559901286e5166d74d844a94225ae9f2ccbf9389f6f9fc11e7719c78c1d6220e8326d4a2cc83a6c9ba0e6ba963619c52c743ba2e8327c2ccbf8e9064d94a23cbf4fbc67e0a541cac24283a2c1dbe8b14583845c1d2a23cf14f890a36a2c1c4dbc54abb)))
(br 82
(br 114
(k 6 8 0x11b1666baac8e8973ba328f0773982ca5c14e6e7347ac424f619a8d749cb194bf44d8ee848b1948b18e8a1d343389b25e873588bfc3992f4ad354852e4bd765254510647cd64f01)
(k 7 11 0xfe4792f4d2566b8df1fa9780cd44250647a0e6b86f9dc9b35c50d33a6a3a34cdf136418ef29a2c1e428b17641d164b865a5c7f93848c14fd4062e0e6bb28a8b28c55a6b0190a544d439c8465a572724307a2895c266e424fd117215c869cdc51643070979fa4e12e770f245a0dbe69cade29f08bbc63a4750123a80a567f93890a6ab2c748bc0442b5e36b3))
(br 88
(k 7 13 0xbb22c9722a4a85f88f3f4ba8b9a84aeb3154946b88f3f5233540c5c9388ea5ca30f13baee7e0eebb8d8a128c3ba5c41d76956984d97e4790e4acef3f2b3171458ecdc99c1d170d0678d88e9af1b3f91d1237ea2a78cfd16b326e43529b59450831bc75558e629e7547a466a2549b9192711e59d3c25e9789a3e7712e9b7e89b1dc11e5d48c44a2ca44b84b9dd1e35c974dc75fee5)
(k 7 10 0x95090c1d16102bf4f92aa308122c9f8f19aa7d3222efd4052aab24e4d6364aacc6f9a64894645c8f1dc8db5d160eeab26a9f20e3c53e24f0d8289f3c66a750459a70d83a6a815d94f1dc6b91d0bb059fa2d66a111a4d8970eabb50841d769b176a14088111e7517e6ba3428b07408d746a843aa0e10e4bcfc2ec7599c1e1a9b4587f23a6b8811d67e8b59840cd49aa3441e469a9d45dab249c759ac153eb9))))
(br 89
(br 132
(k 7 11 0x14580922ad101569222acb9509d42ecea42937569374ec4451442d25020ea910d7428e693a053a564510d743d0a5da0543050e54e839c95273a8a14063a46e229928a1a443a8c9f4450a0e723237114c90127f0f2ec9928d02bd0a124487a069a1ca9125681ac89fa0d498291b4de22285114863a5149184da06434d0ab9fa4e9bc7602a5)
(br 76
(br 107
(k 6 9 0x23a92a6a4c51d4d52539852ca5114d5171b039ca5fb0f1319a935868a58e90d4dd291234914b51123a488b0caa99acc64af7)
(k 7 13 0x404e513772bdc72b4c699257b9154954d444808f734c809cdcb3593925137a7b943dce59b9e24b20229e514e7372634b7b86578cd47b8f1a7c8c78c463a9123a51a361e3318784ae6a1964b311232168a2465bd2535a59352de9f1d7ba6c9881a66795bc65224f2b09b98c3e4a46c95bc62246c39c9d178091b237011422a662f72560ee910ee67a7bc63aa5))
(br 139
(k 7 11 0x54a3c428831d4fe45a8482a743dcea4ea7c4e89d87882a749aa56362044eadc3792940a6b1b45b5c2564fcd502cd23a4760a0cd459d43994b455273a8731fa789fc8b2eac47b9ae808d745a066a91106a58e629af112b218a67f2ea4653a738796153c4769e7f26a8e9ce361075d2634d4d51d7b92b1223c50b1d6989dc3c53e36d714f9f8f18787353e36297357bc7516a5)
(br 146
(k 7 9 0x6bc3ca8c9c40887a454a0db352ed0f39562fd0d75d8a54749489094d4a8c9354c491d2536d78dbbc5e9524e9423951d35d620a1a7b5d02244a9284bd11e26349475362d6a2d2522b13092b4c4cd17a2969b95c8352b5c26d625093552c7516f7)
(k 7 10 0x257294849fa1e7b93f032adde30f3dd4b3127e4d4a57bb34204a5878a57bb5c8a9119893f958cd1dc33a1d7672855d5c8d8a578cdc0799fbc54ab78e88e9499b8a4a9652444a598c6dae29494b34e514a296522a33752e6ad727e5b8b19a89abc48dcc52152c75ef4f)))))
(br 93
(br 132
(k 6 9 0x14a9f040a6cd78295a47d1b2aca692f47e8a8152b94286b22856e4ec75226b9888339464ce5e970895594540add4aef09b8d9114785ba8a83106a329aa48efa2a6d02bd)
(br 111
(k 6 10 0xbd4187314a833bc7c1e2a52e52741cac548774ad2152b2c398abcad064390d5ba6c3c8952a4bda88812948691f059fc4c2966614a8348e8a28ab9868408f15154a8348e5707)
(br 146
(k 6 9 0x43c27ea3271525289f1724dc34e558bf42c5112428da944854acdab82050d58a6ccd11622e42a55b8b108f58aa441a428da9499a428da85aeef)
(br 153
(br 69
(k 6 8 0x5fd0c87cac5bd3c4096e2e56219c9723a94add4aef08105394a95ded70815c97a548919a682a05424356244477ca4a6c854b07)
(br 62
(k 6 12 0x204f1089c154223c9b1a69558c341369fc554d475624651d5290d50d494ae0aa90a8c4e0a292a6a8a8383af42055252840c1542e51428e898add7a20c5bd145b9ae33c556246478c754aef)
(k 7 11 0x12941435c5ec1d0620a5e9d4b14dc8ca6919828b1334b994a045895226d7a23a8f1029b72adc2e4cd44cee2e52e938b16bcd44a9cb11136415422e4d7588d72c4a522693c155224ea535dca2e25bab2751422865281172488836bac48e8812165247535103298ca95de6f)))
(k 7 12 0x11d03bc8cd378cac94a224541764669a55630d28a48e3623aa578af48893f94833867529cca37884d94a7328e36ef11d5e91d1032952b94a189b958295e3318784a5e290a95de2950f6b8f114a2c4a55cbbc40b5c5c9aeab1aebf0d7559cc5f8b74d8a128a9b2960f2334e9e8b)))))
(br 81
(br 94
(k 7 10 0x132ef0ef4191f0911e3952537c80c250687047d3d07808ff1fe78d163a444a2bfca2a05ca7d2021f480a051e0659fc4c84bbc205cb1912139667074195aa50e5a993321c39667071caf745892c6d090b725e3a2c5cb33778e547480a3a8b07123a6572a647b92f330ca4094530c267e9b)
(br 88
(k 6 8 0x8b4744fd1e4d845a3c9b8eaa40811d51f3552a7c41936267357f9333de2626c7d09b8dc942b4b212e9b54cce3aef1fe89845a3e9e22b338395a1ee4560f3349450dfea7a0e7ba2d36e5)
(k 7 11 0x8084750152a1a9b45852c75523344252540a944c9213c54b1d7791941c8ea845089d24294a95029b72adc6680ea9986b351627e1d4819ab353e3fd092b42451a4c9354a49140b35de244cd2340fb3348c748ec140ca913366a1f42467e658ea6552bf)))
(br 105
(k 7 9 0x20e9112b4fa944a9174bc4c0faa9898ad8488b2a44191e83b954ab7085558854b89712b4bc5d020834b8975bcad074584ae668bc743c63aa512b41d230554ae420a116f123e3aa948a122042c482a34754ea2c2463a2929182aa572bf)
(br 101
(k 7 10 0xf711d24f2348936a909724e89a946ba2e9d4092b25c424b240a9443dae8483e8e27393a75ca20a8e9f44cb5c1f52ea554adc48835e4af70f79591b49cf76ba761a1ee6f8ff2b157174a90f37d3e08f39c9c45e3a6bc6d0f1224f87795a2edf21a8e92b13647c764a2fc1cdae44d22ab9abdd52b1)
(br 85
(br 111
(k 4 4 0x1cc8f16e831524adee2756e9b)
(br 123
(k 7 10 0x8b23aa91361532b1531d52bbc528814db9440834a147793e0a73f23d16758e921204a952ae411654c7454b5ca623aa9243094964610b29099429231d13240c953541afc9490d4768a1366bca425683489ae4cd371d72899a6c479334d90645ca989a442a666d79a88b1ae9d22641a446b9cc275362048f6baa64ab1)
(k 7 10 0x5caddde5fa132316e7fa0c5c93645d09398994244ca134b89a5c89886a2f13478a94d886bfdae20c1d5722ddfe19aff41cac9b8b92462e256b77fafc1cb1d4adfed745ccc77848d7e8b1ce6e2945c99b3526a738b9332667745c2a4a613753ca7335ca2c3bd2211b354589ba9ee52a517589cdaf1b)))
(br 94
(br 69
(k 7 12 0x3dc4a5ee972428e95d9891d4c64b0f1ae4b89893135e4b43879cc2122de632b16f3b0ff3c56e3fdaf43879091dc848c278ade7e830754b8789fe831e2753947f9e295c3d6e24b0f47487b95ee39494a0e0e2044a4c239adc418a6a56bcccab884cfd0f43830cfcf15b9097b872cce0f23)
(k 7 11 0x3bcd70ff1cdaf0f08ed2c92c3e6652e26495433992591bdc6ba1e48499c744ccd48e973257baa4898d7919ee48c3c63af723a3fcf146e630f4c877c6c9aa8628b2991a26f79284ad3f91d5cd7226f7849fc7291d7b82dcc33f121474c229bde66292a2cad314bc82881a2cce1297))
(br 88
(br 111
(k 4 5 0x4b9ef1d23a4fcd425de28393344def2b)
(k 7 10 0x6bc8d131cc95a3af71e2548e63fdca23b231ae3b9ce3623c8ebc49121a4a51d729cc8eaa5ee991de8789193c50dca7321a4d636a97bc9443483b94e61ae7293c729cc475de72a444369a11ed79a87b23e3aa97b89d3dc779521d51d869ee614bccc4b8f725d0f3993f262a1a4af74188ebdc2de7f4f918abcac86a46ef1de87a3a3aa5c475de3bcff72adc1b4a58e91d72bdc48a5672c1e668b))
(br 92
(k 7 12 0x204475ee2952eef10f4094aa9054cadef2511d77c244fcf73a93e3de1e41cf743ce60ee5b8b729cfc7bc950991829686f741d0610aa543c3de864ad6e83a0c9120e1dc8f3490f23ca67599a2c20c7b9d68620e7ba0c47687214d53e11a2c6a2aae9fcad028326a22e3a7526a9f86952df)
(k 7 14 0x3dc95a5c6ba740ea52c248e903334bbbc7b90f10333399094bb94868556227535c889434cce24cd02e54e93323af1256879ae80878a0d0f35d01348f1888d7948f18ec844b8e61027399b954a8b1161ae3aa2d3a20e6b835ccb357ba6552bf)))))))))))
(br 120
(br 136
(br 97
(k 7 11 0x8ead45da1e56c5fd2c33d3d438ecd49789f2ec2fd2e2658f1d9f89f17f1d93c343e50d998c7a1c1c7c82ccc725a649aa963a26ccb2ce1e43caad3c32d464d57e2459b1d16b594fcdc09165ac45891d49d7e66a666a2662a23a31e1b3f455554287f20c5999c8b1063e97e9f19a37d2f3b99622caa99d7e971621c4675fa756a2428eaaa8537d4b2b)
(br 90
(k 7 13 0x7791e4ac95a3290bbd074189f2f52b93855657218e88ca564747495c9d66a515640d9626aaaac4952fd061df1d51bfc4b9562fd16484bf4f966b920e2ecee5455d4d5070975dcad0612ebb13ea35f8879769527c8ea4e9ba8d66cd)
(br 111
(k 5 7 0x3e60e95ac4bd0bd146c78f88395a941d61a8fa0e20e56b9)
(br 76
(k 6 9 0x29e83d550f17a59cac47d7e838b317a2f6aabf958bd256b352c9c83a3e878b19584ae6ab126abf48bfc95826d7a29566a32c426d7abfa7c7426d625b899aad0328d7ecd)
(k 7 11 0x26c4d922b1136256ab4ab3431d3647a948188daf53620677ac440eaa4de3abd51833ced2b0cf3f4dc8eaab2759915254a55d8b12f45ec545ea96667d19a50d2b7f88ea1e7fd0c7fcac14b4d5663b370956694b07998b75552b0bf48a56ff13e41d7695b3423d3e41d76aa87b95ae41364ba1426d6e755c84fafca35e91526e5b9d5624dcb752c769e8b)))))
(br 142
(br 111
(k 6 9 0x28cb10a52c5862e41e6cea53dd072b047b1d471f131908f7548b7689352de1a21a264a568adc3a92152932c7a18a512eb1162f795a6c5a9521372b27d62cb)
(br 141
(k 7 12 0xa7cfc5ba2f4308526d6e2dd27266f7a887521422ccd26e7eb7aa8f79ac3487a7e2f50d4869e16651dd499688479224cafe2e1354c89954afca7acdef310b55b89da66b7aaa6a45c2aca317eaaa2e42b7a18bf0ab2cd4a4d9466689b2657eb70b72969ef798bbc588995f8d1518a513335a58a54d5ef37)
(br 101
(k 6 7 0x5489968a8c40d3354851b45034cafc2d4c3ab8b71dc5bd0d321d4f52d69ab11664d4a6ccd521f56af7)
(br 161
(k 7 11 0x3bd3f08377a42a58bf21a5ea6c549624c94ab39fa2c5e88f4593f77ad426d7a1329b638bf17a90a1a9b45845a0c892fddf330a54184c94a8b598cd55c5c116754d859a9422cea52a6e422a4990ea9b5f89b10644a9546d1)
(k 6 10 0xd12f42f4d14dcdc4351634cb5548b926d7a26ca368afc19b3b3dca79a33f41a4625b3751852a8c486622fe1a9b99bbc4fd211163c933170d2d15285ecfc7ba643b97e7ac5d0ab3)))))
(br 154
(br 126
(k 7 13 0x1174351f0bf1dc2657f279884cafe3e11f4f19649d7f0d18e132bf93cc43d53228da31f4fd8c2cc434f513f315f8f559a649b97e7aac64e37c7a8ab66a663f552622fc4d97f319782c51e2c5065fd0e2e2e4cd172df3463ebb28632c68ace6e0639ce869b32c4cafc4e92a528872fc954cace6237ccb1a2b38fc3c265ea2cd2226d5226c8faecc31868bacd4b01)
(br 111
(k 7 10 0x244519625caec8cc0412eb1618a53dd072b1462ed4a20cab5cc7c28c87256b17f880a3295a04589dc9f61b2c58972294b16184c57680d3c5d8b941a1f43438b915595ac52e7b9192ed0143c97cad8e9b)
(br 101
(k 6 13 0x101439364ac40d27b0a0298afcb3488b12cdea9921e7b851a64b3939fe28c7baccbb7ab44405464050eb514628d421d4598bf38a0459a653a12f49e022fe568107798a656a4ac59c3d62c3)
(k 7 12 0x9b1eaef2fc2fd9ab5122529ead118e4f8c74d83aa444e96a81a057ec31de13193a44cd5f88f2fda62630f28c7a97af70bd98b1d3631c80a3c518a563a6c87a0216793a1f013d50d0ea38cc53ebf61a644dd864bcbf28da20ead12fd320d151bbd1fb189b2ce1e19b5745d771b))))
(br 148
(br 93
(k 6 11 0x37d07334254a583bd45e8b5619ea7118614307142cd5a8ef098a0ca177adc20c9b95b7c50d063e88350c1d4a16677ac4a5345eb4d1020734abd562548df2930722e41c7c8bacd4afd)
(k 7 10 0x29532ef1ea08b52ccddf4d0d193b2cdf051be56a58899bbcd14c89b1fea35e8d105ea8e66ef0d22f48b42c854b070284a545b0c9b83820dfe2acb37abdd962949b14a2949958b0dbf2b2561a250ade6e3f4df2f4bf2de622fc98a6d9626e9b132bf32d860814e932cb2631b23e98bf5670f))
(br 124
(k 7 12 0x24e32cdf95b0c5da56cd0b717e5596e9966893dac508b1328eb596185260e8f8a33f499aaa446fcadff2d0515425ab7c2d69a14350d66aa2d4a1a2c1d8628c8fadc2ee8a1d451ad495aac1d9b210a94296a17659a6cc32d4d22ec65946b53a85996acd09f28d222cd325085fa574d5ab0cba2caaaafd0f2ec2d586cb186df21e5dbf4de0b320d0b0f2ec26e1e5db356e13665820e9ab55fc3dff31)
(br 94
(br 166
(k 7 11 0xb912142a8a5ab0c122a3215452428cad58681083a0cb36189f5c8a3514a2a62854dc8c1a2694293243d72b70a3514b58c813691519d65aff09b8d93716e6f8d151cc468c0420d01b3a2e49e93074ae5a202b712d80a8e322ce9394383a0c2056e1a3014ad0742a6c87a9e1a3015bace42a5)
(k 7 10 0x5545b9bf45107a2b0c15541c1d378a8b70a1aab1b48a8cdf1074192280a665aff1232ee8a58cbb13383d262a3fd3b516322767fcccd11025289151b0c83b7c52852c9e0299968bf04d932b75fc6cdf09b9194a26d6e294b74ccbe6365))
(br 88
(br 166
(k 6 9 0x186106bb52c1c177072ce2ef50c3658c3136a56fcac66895ced4a4ae8a2dccb7ac642ed2b5ac3428cdf2dcea2843b942c35a82ed6eef1372b1065c88b50c1d4b21)
(k 7 11 0xc349c32e564f9234ad774516647cf51a620c8f0c34197577078b8951d61a1a661a6461b2c61b7e572d1438b92f49e1a778d3176458bb1ea8b77ccd270c38bcb60e1a70720e2ccc393b2c61b7e57150b516a26d17435b819e56c3659170753d93366a2cc383848c91a2d7261cadbf21))
(br 82
(br 166
(k 7 12 0xb787accef45d2b1fa49d6f490d3479662ccee46d3695aa4d11175260e1870746eaa31cb3146ef0838bc1d7680a572d25e18e599a3015190f22e28da3015bc644056631c5dbbcb35188b202d1119878d180acc9f8699988926caba0d76ef5b90f0c7a1c0459d8614cc34d9573dd2741cadbe30c4493620507431866b1761be8322d8669a860f21)
(k 7 10 0x4a9a2f5028da2c37acbcdf061b1cb3a484cacd2a2ed52fd061b451718e5b987498385b9870737eaa47c7784aa0e2f075d8559767bb7e572d09b1165a9a3435b8b9202b72ec5550ac3838117556192d5dc1c14d3620ebb418830ba7761cadbf21))
(k 6 9 0x256c319a2dcb3345eb2d0b72cdea19659c3d2b5a92b8687fafc4adfe91a6cb5549554ac751273dd665bbd5a331)))))))))
(br 124
(br 97
(br 154
(br 76
(k 7 12 0xdf34c4d996a30b5a19ae344f523d4321f1b59d2c35e6635dfa3f64f130d70cb419ca6bbfc8a0ee4b9af832867a914ea49c770ee47a5c5991e6709d1b4fed72584ba6f2b1663d51ee5097989eb0f07747b5cbab109735dfa47e068d8ff3f4cb46e1e1e49d245251ae87bf51b93afc4490f3f495b7d064dd0f4d91146d7ecd)
(k 7 13 0x6737c4da8c6f8bf5182ad1ebb24ea368a5435c49dae87accbf3891e4ac9b6f9469d0bb8d889936bb5191f26d2b6f8df28c9765a842864a888565028f2fd4623c770248ba831dd2b2b6f887a545150297256a165ad4438e54b897274ce0757ea37550a796549489eae5206d747872a3c9b5191f26c252973bcadbe1beb1a452b43c81b5d96b1))
(br 136
(br 166
(k 7 10 0xd3112388fa48af437e569d13221e95acd3a26e90a7c47936a35ea1418e9ba7cb128d7a2cd3ae521a4784f93780afd465d88dcdd275987f1224e9764720c47a5d6249cd725c399dc571be344e655d165d92e6955a543fd379592b9887d23e9ba5689a88a3274839464dd96950c23c9028f15651a24aab5)
(k 7 12 0x23d2e63d2d37aacc40b17f87328c979bd552a7294b3fc4cb35092ab315acb4a5893ac54b9bc945a8915589d26eb5348a1a6f25408a1a6f2558896a544352ab125ab52ed6410ab32ad320bb5193768cb52a27c408d32d4953a41c7fd0caccdca1a6f2527e2650f27e6ea7cc56b65))
(br 127
(k 7 10 0xa36fa373126228cba7ecb449e1a16a49d1b55a54a31461d53a2656abf988e540466aac23ea298ad425d2a51a865b4d051afc658cb348d140a54729ae3344a9a69a99558d7508334bfa6a0443c834ccc42069a4ca856a3947aa8a729c4fd1ae728832ab0f35ce522a656329)
(br 172
(br 46
(k 6 8 0x51a5480a6eb51966f94637d2e4952d35ce547ac42ed011bf2ba28df1bf27869314b525478df41d8ea1)
(br 64
(k 6 10 0x5150737e4f0d12b6fa0f210a32ec95b7ca2a6ecba68d17ecb4518872fc72a8d3a2aa5da264f1ac87136a3508e52443e8df4ed34196ab35e6629733b0a1a9b9d56325)
(k 7 10 0xa12d46f9fa9d0df5a9a44e828c8f92a858e143274fe1a41c4bb2e6e7525a49e4a2ae93c952d479259b93f11f2786ac428d07262df12298bf53a20e852566b9232550832cdf55a546fad435dfa839be9d3492b24ea7cc449d5663ccc869bf3f18e51a0e43d97373a8fd123250fd98a5a49c99d3e4a49d3f869259b9d49390751537969079083aaac99a569d4de4a86d35626f)))
(br 64
(br 148
(k 6 10 0x2c4b50e53d5621dcf541d6b571962d5bf2b20e5fb4c89946274b55f887b2c5dc1d2a2ed2b66d942d5be5145150aa10b147942b51fa955da1e177073f4cb6b8b51467eac5cb7d)
(k 7 10 0x12b08dc068b278684056a509746fa3649d4583a64fd969431af4b24f3792d948682fe7f1f41e421a2a348455a6e37906b11623956a4e93c9192893a570d2124de8a41d2b93cb49b9275f94b1bc832452b58c9453eae69a5683c86d74d))
(br 55
(k 7 11 0x8dcc4246669bc945a8513446b9c53a37c9290abb35d42196839c52528a729315152afd58ca45a93a24b054854213b0533521ab9a60d155a54b51229d34890ad482a42a12e87927432ce22ea546b9f49158d344a8fd28d3a32c97274a35a84e98e41e8b2144c37d770528d421c4fd0e292865a55fb7d0e2929457ec14262752547d86883a44e655c2aa451e28c8fbf4df257074ed35636b)
(k 7 10 0x26296a4a9927e938e59ba8c2565a2fe4a9f09980892cdc2657f1b98ad4a2a6296a4a46d2569a84938cb28e6e146bf2ce36146bd2c43b92e69a861a17e912c441a844066e92a4e7f0bf929c483b4d1e2f4992858f4d)))))))
(br 127
(br 81
(k 7 11 0x5150193c344de3f1115a40d1baa9ca80cd45a99280888b245aab66e2128d8bf81c7d13aacc441e6637cb54255a1333dd373744d1f72ca465a3e7788332dea16e639064bd0c88cdd36244c94057e52ce540420e86a48cdaaccc41b7e0e12a549deb537d5b2d)
(br 85
(k 7 13 0x95cb5bec91de65837d0656cc51134ad4659ae86a6e32c41a5adf95bdc888b53d48dd566232cd74ae5a15a729069b2aa729cc4588d9bc8d945326fa4499b5e6a3946f92e4cce6ad35e52b10f749e06bf03bc7d5a4cdae26b035f89fc44fd116b71ee5bb7d06cd1ee345fa4466713)
(k 7 11 0x25288b948092d72c1d135b84449bbf50748ac483aa48da0e08b988d29988ad57ed30df40d6243c95bdd6e10648bdca90b595c0d7ecb1be5f8d7394ad7b8c92b49697a9515af71be1334387a36b13985bcfc6596e2bb2da1c3c958429cab72b686f70f75bb7d062b4950ad5e8e55bbdc9a8fd37d07968e535cad948d788ac6661967ebdc444b72b52e2dcad63cce269b)))
(br 107
(br 93
(k 7 12 0xcb1973506f2fd5222d0950c9481a4e1e495125ba8aa3d5cab1999338488ba4f314b45685d5097e58c96a68f12a4b4811965bccd255886912a411c47e89599cc55232c7a882c251ab750847c5c50a670924a2348f999bd5b2924e2a4b1968b199c345f92d5886f568952b49ab35fa20aa13356e2544ce12ad11e99ac622ab)
(br 89
(k 7 10 0x10913b2509f2566f111224c53afd15a4a8fd2b522292b7162ad4e94b2d65ba22b14bd327310922c4255a445354c9ce6e2548b1164c4e6999484090ab716e9914984a62fd4ec3c22c98c25fa143096592d20452e6248cd5322849113a244a12ed645093a52d3249d4b48cd449e92a1a6e12299a5a064af716b9285fc9492cc5fb03)
(k 7 11 0xfd23cbd0948732f454afe4b437b82756e8b20c4255a4c543117375b9ce1e15a4c92525d1eb108f88af4958958cacd45ade669b0970fe4bca44b9333de6e735684189b39c3c549331dce647bdc47c0d62cb1fa1fa5896e7393865c4c65a545696ecd1114bac6664b50910a4d54d54a5b3321a9893189bf45f847aa4399068991e9158c95eeab)))
(br 102
(br 89
(k 6 9 0xf70b7a2c5c4f95a49d46b513f0912ba785b94f8dcc62e06f3acc6122021bc8798c6c8dc456b7516a2d5462756e25498a45fa29a95244aac244aad55a5705ac9e223dd277e96e83)
(br 81
(k 7 11 0x16e890c76f96aad090adcc74495b131119f8b73d4ad8fa0c266bb448814190956bbc6389731d139f886cbd1b7784459256cce6e9b09124e9f4c9430ea3dcbd111331b23690a2244602815a8555031f2ab3113f3784afc8d95590841add11969294b5be5544a4e645cdc569bcb0929a1929aaa0e6707)
(br 77
(k 7 11 0x3dc39c6c8390a1cc835ba2c40895bdd0f46e6a31e224ad6e992228d9764c55a44c399eb315bc246396e2dcda8387b98e5bd0d0739851656b741b7c41dbe4c88d9be912366fb25560df0706f21efd7b9ec88a643de5683b7d62215764dd0713e4b8731ed8f4311b3786f6fcc55a2ec4091ac92b431c776495a7b0a637d561768126e8ba2cad6f33)
(k 6 10 0x4cafc888df648488733bc7c9aa22a1c4d5a3f493c4449e56df03f9172b4cadd062dd090835ba2c4096e25622995faac0a6a0506b75a8bf558894f8998fd8baac8390d88ad52a31c8da445aa555abb))))
(br 122
(br 146
(k 7 12 0x1371372ddca64d2c50b4c6495ac70b31cc68a8d8e69cb409163a8d5a28d6a28c11ee5839cd63331064797e8992b07f58b95662dcb516ea16991f2fc47b25472717e598bf2cccb18ead269a20b5438939cc8758b951f0315a3252215647ccc47c14479561227563a8d4225a559d44b4de45a4562bb)
(br 131
(k 5 7 0x146ad2ed27068a8e4e1625097451b1c5bca5772d)
(k 7 12 0x8794d29264b509731c73569a60ff2740c879cc84b1c81a1e15d3569a656632477a264c9a2b113269acc2b4c98484fc9da2bf1014dd292e92d4a502b551cbc9591f4bc6998e4ec3c598b316ad3a6c9e6234c1ca99a58ad97c242cdcb27948734a41cd325d09d132735986897499519a72f162146812856a568b328c279cc3eb4d334d96adc5d894cdcbb16a1c49156a5e66818589ce1ecb)))
(br 132
(br 77
(k 7 13 0x98c3cdf1be97aec6f8815da1c324bf2f6622b65620b2f89a5c2ab1125f257793f4be26c70bb27e15a649ce5e87a166228d4f0a329673648a15dcbe4a4cd3f25e9faee2621e97102bb37e56b70b798a264bcdf9585ea446f8e696a96ad1bf2b92bdc2b5ee2f464ade0a266973dcc789821e817ba1566324e5518b72f45b8a388ab4988a32b8aca8d0599b24e737)
(br 57
(br 143
(k 6 8 0x43c5bb95669d05ba656651af42dc5ba264220c771468940844d349bd562228da2b52424ed2f338c74bd37ac92124448b465aad)
(k 7 9 0x1cb274bc97d9c2650f4f1322455acb127888912b5923245bb44648deadb395521cf7a78991a2b513248ab5973116a2d488992bd51851ad448946ad65851ad4649a2911ca9d17a48ab4408ad5b892aab4b4be229959cdc5d95a2ee5e146bb1934519256d56364bcaacde2208756acc97aec44937688a5cbd3756a8e4aef))
(br 67
(k 7 10 0xa18d8a192ad4948832ce9aad11b4bc5dc956a8114234450881345472526ecb5a8c732ca326eb356d644c8bb56856cc636166ad638a34e8d314d4caccaa9ca56a8e6f111425a850ace1e2d57632d1f1a6285673772842acd5ab7)
(k 7 12 0xbd226418834c889a85a6b71a62224451340a5d96b50b540893afd3e72a8c2d4814f84594681508e50de408e55bd241cb277ea22834e8811a71112f28dca42add32b30cb2268f2274f1972b648a35e869a3cab0ba8d9be65a26a11a2a35d893925898cb4452581aac4964e515254166ea35f8e51762fd13558bd51c955a5144fcdc811374ae8a2166217f3192b248d98e395259bc456691))))
(br 137
(br 72
(k 6 10 0x2cce2bcb9493c05323f5a335133888ad264d17ecc4a59a606f5193655b1e66256d3166e59393352c2c4bd72d15ef25)
(k 7 11 0x9fa8cd318e7b99649546ad146838b514b88ace4e69c045199659a224456a1474b14659d164ae515a5484fd0740c8483a4b275a94b49d3f255a2bb24272976a58d19f892ab452e4ae57b8a91de27a8c9582168a616495a9724aaa9922f5cac71119f9072dd113446f3c9cabb99a6c9f9072de6649c5992e5156ed314592bde5680859b1c98bdd9213365ca431d461ef4b59c95ca7d))
(br 77
(k 7 13 0x598b739c6c7ea22324b12744857a855ba2c2b5ee6389e1955246cf73793f26f1b43cc78887321e855ba642ee5a4adee1cc850e6ad2ee3610ac720c42acc8da867387b449b9762432f4dd8e15a64cde3627c5b95239ab5ef2521e518c918ead1ee87ac4e62dd322ec56add06df12e1dd6e9f82c57664addde12e958785697a9515a1bd92a311baa87392ac66e2b4b121e569bc878c756addef33)
(k 7 11 0x92c0c569a2a30929ad4707092c0d075d8d10adb264b07518bd1770769a3c41d465157637c929056fc7d56830d14789919c80a3d560ceab41847c9446e6a27e4a996989ab444f9a25dc9546bf0e52fd2b9291b3f511257253e872cb495d1525204524a8d3ca8ab5ca80a573526a2baa8c05ca4ae4b114c895c9497a5680cd5a2b3)))))))))
(br 119
(br 136
(br 129
(k 6 9 0x424ff156770b9599431319fa0d468705dad48ea2d7217f318492b08350d4645cc5fe970b34c828d4aab68a12c726a23c979d89720e86d7)
(br 81
(k 7 12 0x119106d11771b18e418b731d769b09d16ae5a583eaec2d50618e4bb95322d60f4b968b534472a667f13052e0eb59693122a8b265225683e87d4cca44c96b2d72bfc4de2a0c768d0c68cde5a50d371369bd3e360594b87d22a992956f4f14ad19fc744c69e4b42f6629717672ade9623e5566283091aa9ca994767e5544f88972a641ceceacc766f09)
(br 93
(k 6 9 0x972ac4b52eb91214bb5ca592f52cf235d2a1734b12aaba19cc27f0d4d921528b78493b243436ba0c639aeb325a4b45bc2696172b542468b1c52ade7f13)
(k 7 10 0x41adc4556e2dd16262730b7a5c4e12971378ea626b8b92dce71b1254c6964fc649cb4b8993191b1c3b8bf5b9430e5a5c4d2e0a1adcd7909ce360e64295aa51323fda2950d1266971363aac426ba424c242a2a193310bfa7c74192729f6965fc248ab5e3612252c9498872d2e268ea649bc258eb3))))
(br 81
(br 142
(k 7 13 0x4b5212434f2422949996b443467e9bc244861a26e633316a6894f1215fccc6394a39b456f43091acc90a2496a6c90afca4a62d15b852b458e7b9099bc6c6880e69929686d1968f72d4d19bc1c818f70a97bcdcc728a7b9cb290b1a2c66662c453d37314a6361a3334de1325)
(br 132
(k 7 11 0x92a7ce512d40840a0c20c8926d032d908ad20da2083aa977252442464ad104ce4a834091f44c86b2a5040ccd6e1a2b72cdca1a24da04a55d8a556ca498a6ea28a5132b72c28117672ca65e2dc5b94ad123e8ca5a72a069a264d124472a064abd)
(k 7 12 0xacc9412d3eaece58992941ce57f820f21acac45dca59b0d18e5b8ad4bd2541c4b89963a0ee58982447db8af5354c4569cb297f8acac44957656ca59b150ff3355a2dca511a52962cd24a83c4d76495cb1904cb448122a819037bac64a25b4d1332f0b15dc9662102a5040bde9ab18c92d0cd58ccc2c666ad0a599a5abb1324093322b25588b12ec5883ec5532b768b9652f5)))
(br 131
(k 7 10 0x494909cc1cb1348e4ac729e14a7317a3e9432344e4af71193d50d7b83a9cab729a94ac5161ea66cdc86c8d8f3311508f89c64294e689c86962549f13e4dccd135f858833ac4cd4094b450b166c34294a122e66284a596ca506bb)
(br 91
(br 93
(k 7 10 0x19a9706f4d8a515acd4bccc5694a26ca53c86494a9b908908a598a6d9a73098af61294840a6c53502558d71174394a9642434a53d4252e599b5d621629b2959a8321a8aa1225c4366696a7e83a1833a0c84d2e4b13)
(br 89
(k 7 12 0xa51eac94742650e4c43ca630913284a632f136cd11d52c84e614a8a99a90ca42964258b948499ac914a5f832a964209e9b58c75171b21242442916f5649ca4c51b28b258ebdc4c890a95ca2841ce129964a3ac7)
(br 85
(k 6 7 0x832e4bf2269704db24a1c74e71b084b951d52a26c723a21a52c843a90731a6872ca51d15a8e88b41a964af7)
(k 7 13 0x8dc8c294c9434d79091d24ac95f8e5435155888ea9aaea433112564c3494a9ad766ccc4a506568cd2163a2949d215caf7098a1acd9ba261cb4d23a90a3286a63331ca8eb4466a632591b1c84a263254d99a5c46e128a8d7193319788ea46c71928ea471b21a325af3390886b24649ae810996b91b64cc484a4a1935529667216688da4b312b486a3692b95ee73))))
(br 86
(br 93
(k 6 8 0x425210cd41ca48d88d9488f46d626f212689438e8d11cb2558d64908913457a46521243173451a156286975cd3d63351629488dac63253455e2ee590863caca124612a5)
(k 7 10 0x119484993442854a64c24246d723dee0f789a46a163c947b892b1c3fb5e46192d739c6c2c5ee3dd8e40c90b1e861ee6bc8ca1c0c4a9ee738daac3d92147464c24fe42484a446488752c84e62c4cd2650924284a1c4d636d781858c94308e72947414a9192c65211225294564c25ee0669fc87509222964325039d65322454a2648f64c258eb3))
(br 141
(k 7 11 0xf7588f739a6c7baac4751723a9296a86a32d758aec4667698a3a84acc8489b455310bf4dc257a42484b9652156598d74d97f0964891334f74863a850c70f78ea52152c935e63231ee734d835d625fc7509559310fa22e62d714f7b97f1d14a64a5e5fc256699)
(k 7 10 0xf731c4a5ea84a061cb0963acc5d835e96bb31e2631d0e072b5d77330f5ab90e6bc0d62156b52cc2a49134536bd1ca8e91d548d747606b17b85590959b1c4257a435621af4b22709559091297a92972d2d66f723a2cdae2c2b31eeab7a86ba1a8b0b36ba3af798863accab84c0d3325)))))))
(br 122
(br 104
(br 148
(k 7 11 0x2670720f2708b31e2b2b0b33f98e22ab741d1614d3eac48d25aa5032c9c739688b8aa65471d0f7588c32cd3210e63d2c851631551822c7ba154a2965350af74cacc10b437ba6c0e3434d852cca9959a8d6e1672716e59bdd96e514241d1a32c4d942b72c69385d48e6608f4a9425d96c1d62bb)
(br 142
(k 6 10 0x2944597651974711164554639a6428cbb9695193d3426c9987a4e7290f4ce6218e93a3c93adea3251495464e2a32755a6e49c58c0dfecb1324dcc796854ea2a4a8e4f07)
(br 154
(k 7 11 0x2cc0992057f274ea6e2cd8ea30bb939ee0bb2ce4e7bac5ca3dc5fc9cbb395463dd0f0b3938b387a7459b95332504eac4b3878b37b90f3990f4ac06740a4546bf146529134bcf7489320ea4099c7f1ee734eace4e5db2c638f749d665c845d1f39a4eab0e6b946828e4ebf0a32764e49c91a1ef739acd3213c4de4a8f9cc938ff24e1ec6739a761f315888f91e952c576fd)
(br 130
(k 5 7 0x22c95ac7031670f0855cbdc2fd224cd7687d445b90a47d0f4ad4a4dd4309)
(br 88
(k 7 9 0x8396ebb20e6596f27544396963f4cb41ce641d7759454408e53a85d9d6a213ae50cb4ec3c3ddca47cb3879cc23dca95c0c23ceabbacc945589bc3e9624af726f0f398cb4ae0645cab5d85d8f68f22e93aae9b31)
(k 6 10 0x49c5b9cc55c9424eab5f9663dd6f3120632e4e4adee1eeb732c08340adcc71ca8e5a28cf71377bcae4a28c87adc819ee87b2c65a9632d0739cb413742bdd0395818e8559adccb87c96b2a5))))))
(br 114
(br 88
(k 7 10 0x11f1fa83a672d20f1d09b39a261373993b357e832922731870347835d56755dc944795a2656e2ee0e267078a899133078e8ab0b335e6a9d1152e8ca40d3a18481a74ab24f533a88b1273dd66611bd228f92d242ee2e2d51722e5a839acd33435b8b397847cdc339ee22e7ba0d2f4309761c7c6185d4cacdfa0e64de2aa32ec598c22cc7b39bde4b29)
(br 100
(k 6 10 0x7ba64a10814d942a30a3254e2146c750aec4d9294a84193644d1efd1eecb4892550aac24a4cc9cf724e7ba3cab31d2231d42b3)
(k 7 14 0x812cca12a28bab44cc61568699ee51adc25d9650d4d49546b540ca441c7badd431d0978ab7bcd56616f1f11f25848b716a5856e819491f0d325d5b2d15a1cd673580a640a5907437e9972919719618519a7295b851996b511e4cd0343d9623f297eb0c2d50994adea22acc711d4ca12b3488b72b51d4254212b3fd872d0ad32e2e3f58621e81b0cb34ccd602a5)))
(br 99
(br 131
(k 5 7 0x15344d33073a5aec8aa525264aa31425694a146ad99b4c26c9f5c8fd4b54ac3)
(br 126
(k 6 8 0x45c5ca0456ca412559c3d0223ebb1364d55959c3e624b45991e44d1f61cd602a520244c84a8d5a28d1e4953626c8f29566c9)
(k 7 12 0x84a07012cc1297f94a64a6e8611eb38b8a532612ad1315291314a4e942b38b8a8a0464d7482d2434ca38f880a94a159d3612b71133dd422749111e5ba860a1669d13eb9256a1408890d326cb37ba149115d50859cad02b72c63de3a8f10248a8d4a2cc4d966b716633536ad12d8f88f9ba8d9325)))
(br 129
(br 101
(k 7 11 0x19295095649554cacc24ea35f84caccb52c68a8114a45d2f292476a327135465256ba3af758a3c849099393123c98a95eeab26a0f74c96264a5662ff0b31de62524814c562052a474958c94a2b0e0a11a7120421daeb107521e7117cb321e7798a666a9d)
(br 126
(k 6 10 0x6b8815883b9af5164c9424f5523d435f92549c4ea031759838b0c61c063e3fc5fa75af35049cd79aafcb34c8d72cd4a17e47a1c5fa5ca78ab274ff8f9dd6331)
(k 7 11 0x5988b172d43384e99c7359a645a8995f8bf23d862048f0c940502bf519090b54793aad135b08c94d68a9959cbc295724e8c9295562fcb313a6197e275661ee914c5564d13127566a54c88113264902bf2cd461435cc144d53ebf2c43dd62264b1ac66aad143509055653558aec26ab18ba4e26ab37bc745d9622b4b15fb5d1f25)))
(br 89
(br 126
(k 7 11 0x2965dc0559968a4d6662a52c4a28b0cb448d03459f82462f2d49692c911758976264816b87ba0440ac59329061116914054a2941ef4945a459245d711a67ba4f610f743ce63dd9b5114b014083b8ce93a2e184a7a2dee8358843d2748d2469a1e2e32343dee13b5543e4f311464592743ce669c053335)
(br 146
(k 7 10 0x12708194bdc939318789d22c914c529205ef170a5264c249d0f3dd0226428e4e87a9493b252225abb17232d3b0f13b2713a4a49e4a4c22dc8ea3d6b13b2939bdd634913a146a10fe51a049114248932d314a0e66f589024c5329d93840ac4a12449d21ea5a65ef35)
(br 101
(k 5 8 0x55e2ebb04ea8e461cd572704ccd4e70f094a63170d7b0c9d06122731aea6c9d561ce1ef7)
(k 7 10 0x43c1ccb58c8732d5179889994bdc22a99041ac62a8b9f9172661e4b44c99331040d162e0e6c94ad33297b8b90c2a50fe51a848b90f45ac44294939a648ca4e1a6a52665a94866a2e5681a6adc52885508879a67d4e9291ee879cc52993092d55a2d4a4c254626b311464d5ee2ab3569d8498a0227ec94d5464adee69d14a494652dee69ca5332f))))
(br 139
(br 97
(k 6 8 0xfd41c5c93220ea182a7c5085dcb53158a544c9962c5fb350a1ac899a5b074590732cfd4aa941aefd41d16404cb3f52e32e1e81)
(k 7 10 0x8f44def250817badc40962488b1244418f747a059222dae4d602fd1424556223cd75b8b17e84a506a58385fbf5074f8879cd2925a2c52d94c1c28650ce6b194bf52abb12a8789d2dc4aa3c4e8814c50a488914c4e6ab7b8ab192488a515a55b266295073558831cd6e5aa052e252831628f27d76cb))
(k 7 12 0xd313655976ad26634d864cd77071ee215562d4c34b976cb16a32d6224eb14e85dc94cb55858ab5724cc5cc3c1cccd27562f714669c9c50a4ebb1ee26c7ba3c58afcd77ea2c3dd5624e35deeab1462632765a74228ea2e9cd623dc9709d519a727156cd5fa642fd464c90f6584c9c44b99a817eb0e6a9f)))))))
(br 123
(br 140
(br 86
(k 7 12 0x950ee59c8491122d114a5c99a6bac48b891849be2cca368af4514c239451936bd3884ad145ec9562287134c44d906ff68ca44a94a1cc5192ea53368ac916641873688a950cdf4d8528c73452343286a5c944db7e26047997035897adf0a91cd36d17f89120c9b16ab36689b2ac4e8b148c94b56bcd49f8b513edf9892511edf588b341c52c945eb7d231d)
(br 146
(k 6 9 0x122b313a45936b71562c536df43c948a35eb9427c5ea2d034782cd029d24426c8f40aa596d706f947234d42cd464d51ea54889b0fa59a2c912929aa3d631d)
(br 166
(k 6 10 0x22d6625d0620c41a2d36294ff6589b0815ca0dbf2b136295662cd970f1fe16b3116654ac56e152b141c54b2d4b1d2068388192e54ad596d7)
(br 56
(k 6 9 0x28abd06bcc6ca2545e9ca91a2b2435dca32cdf324e5a2ca46692b326121174f425af051524c4bad45456fa0f1d050d6a8b6b9462a51734425daeb56592b44c48b2c8ea6dbf35)
(br 46
(k 7 10 0xa29512448694f54cc6cac909123e66839456fc746b8cda8891a2c146b9460deb1102b53459611eb16fcd49a8df26b714890935ca2a96424b4669af35515624d5a3890a94596683852b24e54254629458952c93956e24448ac4245caa51223954a6baa59761)
(k 7 9 0x68a948128ccb1ca6bc151d0a5848a56b8848fa81a8823cb352a8c4e952b714a4ab2e62c916640d1699847a6c6ba2e0e14a84b2546414a520ac93956e0b14dcac51956c96f8a541452b2c5eb7c2f51e65b5ce506fa5662308ff26ad740b249361))))))
(br 132
(br 146
(k 7 12 0x4149921e82a04529292baa2a9494a05672b026e9959c3c0e6b34c86152ab6ba26c5b966a513659b3656c71ae23e3a1669d284b9828cb28aa8cad4b0310fac86b9669d2e499a960b21059a860a15a2de569b256cb26e87a56b352b442fc8f69848afd46256b728c489f468a3cd74d85cc8456b445c91e9121e6ba0566bd)
(k 7 10 0x105599a2fd1a2cb1455988320a52b44a2c0c4e8774c92252acd962e4ab2952d129106a55097b456fcaca28d12f5456f8a2b25fb130a55987e95aa5639a22066396640cb35aa641a6b3568b332e422cc2cd22cb68a969a2ccbab7c2652159cbd9331))
(br 134
(br 107
(k 7 10 0x11b02648554ccd7a4949913247ccd629b226214a91028b4781028b54a3c738d82148b98a64b9325faab022e6a81325fa4bc49563491029ad44979379a993314cacc4c9354cc2053a54c95622c48129aa4aa29ba65662041be563baac3ba3c3a93240a5d6acb)
(br 100
(k 4 8 0x98cb6a6ac897a2b2c6f996ff0df55966cd)
(br 114
(k 5 8 0x1fa2cc8765c4c2a492854c96b25bac63a9b08e8d194a6d6eff)
(k 7 13 0x20e7e9beb91258285fa64df9ab34658df0df34506cb7f8459565989741adcdf5c84196e6faacb36693141cdf1054299a6f9d437d721fecb588971628b5ba0d372b0752e8a92850a5264a2621724da6e7550907136cb23d3758c9426d72dfac92537c6fb366a2a4df10714325698a159ae459b34598a7d355799931284b1929be9b5b87132cb98a998b7dff1d))))
(br 130
(k 7 8 0x49cd1192728b332daf2947426c68ae6422e4cd94855966a535d972b0c74acd1948a2a86a514345ae4d790c1c9585fa7d2b93863d459a5263a1569f10abd40c29281292917e840a7453ca6a165acdaf25)
(br 126
(k 7 11 0x89b94d11934919a6b93268859a64df3462735162294cd17e2442969948d4566d79ac945995a29592132b36b8ab2b4b31feb172a0e166ad3947288159b5e4b2905ba64a559856a641163bace1ea509994c958e07592ac5a22fc54b445997e9f0ea5284db1c91ae2b34c9be2c4cb2cc9ba469b68ab4163434d99626d7e14b250c7194734da64d159c3c5f845a9446d2253d3a9959b5e6b31)
(k 6 10 0x89a6ecb14659c6c9b96b0714235c558d7399529b23c4dca5622acc718f132665b94b9aa3c0da9b58ca6a3251360ab41966b732d07528cb41d2589865ad4acc95af21))))))
(br 114
(br 127
(br 137
(k 6 8 0xc718f2941c5589758bf434e5a16aa312d3ba5c26d8668b1e96186266bb2d11e53d471d9f82ef4b4db1e6711)
(br 88
(k 6 10 0x13520f154348da0e41ea31d15a8d88f434519871f7eca48e8a594847533479373714634d17071164bcae5a47c4d9434bcae6b11)
(k 7 12 0x435013247eca440d562ac93a3d871113612944536b7399116988f618fd425110fd4451ec38f82665b1b15634cd15696b118088b11199b1c2d622d383d2c1f56e8084cadcc725b01a18fd11711222424c39f8b09091f4e329474619323e92b11a5a6e6e224ad8f82f523154749692d99c460ea3)))
(br 126
(br 132
(k 6 11 0x11e16566a547c4be2611e4dadcad0911854a4c992b39b8a5414c98fd14132b34e94a568d315a59d866f290714c859a459325)
(br 107
(k 6 10 0x12280a95050995998620652accad2eea2186a580cd44ccbb30d032923697a3e9b8bb89859a655b11)
(k 7 12 0x111a7acc88c7d074045891f88883aeccb2ce0232c445014ca4a5650568acd23270b10999bacd466992e49455b458e1f421d62d15d8245a231d3245d4b35808588d35998e990bb132c796b462313093aae2225f1b2b2c7226ab4c893b2d131134cacd3a0ef110913b935638971dcc788c4c9688323c97a267726e6b015295928a50eb30d0914392e688a2a5cef1f1764bd2e1767725d2788c4d62c3)))
(br 128
(br 136
(k 7 10 0xa326eab46c2b4ab2cd3232c68acc59cd54b2717a4c859cbd595ab5c6896a1569119647a964e1a651af4b32bac714b63976d114ab596c4c51893aad321f5595a9134bc5548f97a2699136a35e84de272d08f97847c9e2651cd54ac3)
(k 7 11 0x46e6e8fc244ae5e2b442d56424bca8c7c6888fd15872d22e688cb18eb319631d6757848cb61c869aa50d741c61cbca3063a665e83c4e5a1ae6191f2ccd784d3642bd2260bb8ba94bd6b8a528c4ad2ecb61c1414a9714a26d32c78981ccc74cacc63a8c63903478d718e7726ea5a3c63acd32c397852aec529af0343c5a95a0e7612b54a44d2f4cc9d9735))
(k 7 12 0x1170ab93886c452e132c33bcac0b186a64a31a2a8a328f6185468b2f84c7c46c8db45258e92f849860c388cfc496132f3b843532c308f92a3f09438979632525686c464eb312f888d128e3a147330c992cbe122ac88a7488ad495a32a561b2c11eb19288cced358d85094b0565886a5486ac622d7))))
(br 131
(k 3 3 0x4350121b29)
(br 137
(k 6 8 0x25b011373f172809762a5930d177170872dd365190d136b95db444d4c914aad5190121a9a92f4cb2536294a9a967723cb3a6d76c7)
(k 7 11 0x2ed068725c61b1d170d1928a916ed19887fb449724a98b1e860836690eb925297a66b712e639934386a6c8b917589a24d60249ca916256c0c3fd62d1988952eca986b2c688d131c955691e5d90334456b1d4623c776189514aa922e81ab4d1658950ab66c345cc0d071f))))))))))
(br 129
(br 101
(br 127
(br 95
(br 154
(k 6 9 0x9d0a7878a98e8f92c48d569cc2755a870a35a90f4eb0c2224c5fab14587baa4b11ea8d10e7bbe5321fab1234f953840a758691)
(k 7 11 0x465112923b4d1a8c7464a3b450ee28a67538a6bdd0611aa73dd172b09d23aa923ab13388ea22b510eb1418b1569111a254c748fbe5233d1f21628b23c874a91d08b29d2ac91164a88f22deeb18c888a74b1264649da889629593856be4b17e87ab24459a31d13a56bb45395629d1647546f9468c916a42c7445d2a5abe55331))
(br 97
(k 7 12 0x9510544ccea5077345199c8fd989179aa4eb112a0d77aa3519262fd5288cce48bcd49aa327ecc459cef2b58a2c4783f9d4ee474918b889a844793a48ac4ceab12351d273387ea33312de33cd5236ba8c939fa13149e1e734e91949c132529e67a5896d2247d2349d464c4469fa4d519a3a4f3d20a58caccea7)
(br 85
(k 7 11 0x2744164e7324e89a4488992829a476a34569425a922214b53b89ca44b5689531d13d8f9133b8955384acf62ef923e26a98a729d8b8a7938a926454a3c338ee9d348df45c39902a748ac48c91744e6a1db571534f44c4669e4668f1798967938a8c75352625099c5a90d6faa656f7)
(br 88
(k 7 11 0x41c1511a3a3b27083528a58e854a6517232df489176bcd4458992d88b4187722ca98e8952a5af311162d4a902d955ee8b8c88cbdca7c6ca58f78cc5cee3e51d68ce4475352a8df2327e88fcd4da5b1cd2237c1f51a4c9154896c7c9cd5250c2466a9887d958f19ca3478aa487a46fd45a9c16ad79e85ab5e6a2ce464fd53c8d160fb1d3243391553a449ea6a91b5d52a3)
(k 7 9 0x21e7b37c939cc1e48d358f639d2c345da43df33d1da6493146a222355246c4394e84c7df2a32726b9353b5113d9357c82a662f78e87c9ae871da889f29553887294d72724d5ae571531d26a98be546b5)))))
(br 122
(br 120
(k 5 6 0x6b89959cd435e6a7e833b5e32b10995a9514844ccd5631d)
(br 85
(k 7 11 0x105474a70e650d2f572422543f8ceb1918b18e85892c5f8291d25c7699e274720a2948f4ad138ebdc469054e93172847687330c94b93a48cc6324cd257e8898b1235ee910914f962598e551e629d9ac5c3966a3dd922433532448ac64642491c85da29ca5324b1162d182868d44e53dc72891928e5a1df63b27)
(br 78
(k 7 11 0x2c4fd0a3a4e6bc65632309930e6259a4e4c440acd4e30dae2645fa7c8d242388d740b0c399866bac62f350e21c4815f83f9a48ca5e4f893d84f681599491872114335e32909c45261e959af2558c14a38bf978bf468a3c8517a18b526290ab64e1251c53ebf242ad2ce6aed)
(k 7 12 0x20b2715a589932f1925996a2355a116c958c5c117171fb234bd35528f749c9aa3293a9d7e4644f9fc649236ba8c9aa868b5886bc852549d195a893b2449d92a722e919194a932b313e3e52224ac95187d45ac493a32b5a2a0428c8b528ed1331d3e56a053c9e3305061d1c98b5cf27b9191873545c5c27cd1a89ee45c75628f))))
(br 120
(br 107
(k 7 9 0x275865a9773513386a32122a99292556458e4a919aac459899548a328e8b11ef75a84ccd44c91f2511eb558c7490a3a928bb9a91f474539172149552055878558fcd4a18f79ac9562f90a8cf5439289911b9ea466a1fd2a29f1b11da1a2d6b11)
(k 7 11 0x232b13b40fa812557e535352c72558c4428d660ba37932a95f9350ce4654e93c956223292ac44293592aa5ef1d1278e890bb51d12576c9c4487995cd54214f3512f4d49597f278692792bb449e4a19cbf9ac453a4651d091918658ed1449e2249e3b251228e91d86a3222ca12ce573558880a1c9743c4c6de80d1c8ec644ae3643c754ec9d6ac3))
(br 118
(br 147
(k 7 12 0x5d95a8704fafd3a5095a5253d204875ac244855a2545562281344aa2d4bb2acc6a5068a8e3647495569094451d55a44226829312452a4497eab0ce18d3e49522a74e833aac1ad22a713a9f11d68a3c90a3a975291d1d56a16c8299c4f9465cd4e10b3d4ad5663256839c542c3)
(k 7 11 0x19c5f8ab4892f43c4c5695613a48cac5f95b2f8489d26417ead97a1c5995691898a3a758628e7bc4e867f16a5d95a2d44aaec5b5f24eab68e2acad0f68e8ad0ad7baadf313489472cca70e2bf2424091d38ad419e8e12e33cace2a161cd41a2731467baac8d97628cf755a963a14252aec5190e24556ad8989a8bf86a0a9d0a3a389119d4ea108dcad39908a38ea95868d))
(br 124
(br 107
(k 4 6 0x153214d4589532517654882a6b13495628f)
(br 97
(k 6 7 0x26251656b11568d91f43c8fadf475888790f80d5cb7a03475acd45389cc7d5623c45a5498a4a8da4562fd)
(k 7 11 0xb117e588f72fcb1a2a3c41d467b94f5888b28ca75f892ac51e152bf24ab139c6c19e3e8b86f256c91be92a9f357baac1cab59a8a19292f4968a2d51e284990f751e6ab58d841c9cd1d471b16a4753958a3cfa4945f9524956251566810bf2655251d173dd628f0fd8b9391333526b257baad23132564c95b09)))
(br 123
(k 7 11 0x29aa949d3552c042acb3649625348d11eb129b5352c644654a14b4564c2456962598b31ae48a8e362d428daeb128e28c8b25daea98682457ea90996bad449d6a24632b14789a935494da154854955245d25265ca91558b307759c6c3191a40480d4d521165496b538ca3c246323191a23ca8898d3efa929dd52ab52c744ac958b18cc754a0b38ca96120f69d09d92ac5af05)
(br 114
(br 142
(k 7 10 0x912349916a35d526f09135d525d1a2244518d6d161a94468c3175134c8d1232915286494a910de41d2752b44e74511a53889acd3224451b5d4234468d2446cc5524ad134c493931166d154cf54b1b038a5ca35a8d14c9073454251c9735d530d1a28994644d221fc8d28d8644c48c648997f318b868943052fe4eab)
(br 136
(k 7 13 0xab46c2b65e27d7e2ad1b52c9c3e94a16b5551d0d16a59a74ab348ad2d5071662755a262875ad1cf62d459a7459a449ca6aa8a1ca597c4c4c64f0906928e7b5a95ad71564c8972569915698cd4a7c656a4bd352b24965e828972ccab8997f27262fd2961a531a7a8f194e9134c4a5a8ea7c6d4ac3)
(k 7 10 0x10124f0909d6191b6bcd48d95684861c045687761cc5fa8ca9446498c9e12c910113d80bf44f52f80d354a44c8ca02a535c2063225c995a90152b0e6a295132330964c5c4bda20a12ce727d2a268a962646425ea59ec9e1228423542bb6b9352945591952b458705)))
(k 5 9 0x2c511162888978bc4c88939445012463bcc54a1174795645d074ece48ca0f4743d62c3))))))))
(br 141
(br 89
(br 124
(br 137
(k 6 8 0xd397b1c4be9eafc9caf8265235f9abdc9a8a949d35378a913335a5847c74a2c8421d6a61cd6be21c8f0ca3b9ec3b92243a65a747)
(k 7 10 0x98d954514f350814d5ef2524a68c1498a4a414bfa18f72a269cc69e1266515c3b54f7baae571d2561224e932bf4164e2845fa65a7090fd9885fcd63e28f3549e56c322e938b537d17a194549caaaa4fda786fd0e0229b3115b358f895186849be71135205476faa656cd))
(br 118
(k 7 11 0x27b0944c84a6244477c2448dde69cc6ca6920a34c9dbbe122a290a6b47899ec3bcd39895113d77c45315c821e9e9e95aef1223990ed38481ec8769d1e272f2ae8b898893a8cacef9785690aa59083e9534f18eef519513bc4794b4f7b92107b4891e23c910a93e922993bd44a5abef789c745293a4a92251e261214e94a4ad1e5628f134ae6ac3)
(br 142
(br 119
(k 6 9 0x8510a912fcad0f7a4927292f75f95a3c67b252924467b091113d8ab1ed421fc52956731ed2229cd73dd162fd5f4982fe9a9ec45491ee5fcc49e9ee89ce5334f)
(k 7 11 0x4994b2512652b7c6bcd4a4aa280c9c8992b53d4aa912214ad724546152692c4a79a2a547824d725a9213dcbf549a4bd0a93b8a7bde56a5428671524f4bf69a4422d52d74cbc42149950899589a227b2508f58d3c93b46724f4d38489acaca3c4e2253d7348c7729cd724aa7bde62e5))
(br 136
(k 7 10 0x27e4c69e4bd4e0d397cc6ae26a7ed944ad31b2d3dae29aa1931a7d964e28635e574d2873922735a3b942734f8c8a3d3c66c9e5653cbf4ac5a94b194f5aef104cc4e722965ac4e6a25f4f132abafe6225e5fcc62a122a727691b5e7aef)
(k 7 10 0x14349d353f414b311625d9af25a6a6af121212558bc48c96598b969e1014cb942a532f1132c31e272ac5ae29c9922a9ca327889998d94265ae29eb1b5e4a28c6ba654eb177c8c13942d3c1ecfa68c9c8cb3445b5dee284b129cd10afc652268962c31a693c25cb05)))))
(br 95
(br 124
(br 81
(k 5 8 0x50c23662a18ff8fa9c50cc94967707262a1bdc408d11bd22425256492550e3a5160327)
(k 7 11 0x49453987351624e95211a2ea454f311864e88b5491f4c55671038a459a186e514f48aed622c53a4d445a2e1f4875acc41c53148c95528f0fa66931445356187d08d2a516cd26253b0e3a256a1a634555453cd46995249d173dd562aad353c952228a91262c380a643999a29c92a623de6a6f4884d4de9116a84a1d76262fd4d45a94e8bd0d26ad))
(br 123
(k 6 12 0x2343fcc9414d235d3146a3aa911d47ac46b8ff35e3a9911d56a4c86a62569051171d47880a3a98a4486b3532ab1ae7f8d78282f5232511e89d3e3aa3)
(br 114
(k 7 10 0x46aa461a74a18ff48e62b10839ae8b4e952710476628b54846a2c3bd7a9330d4e2a4849434888ea4662c955a1441498c7552474ff08b30e6a22dff312631158a3c122935e9255892f2c622ad23a13b84a3477c75226184c51aff26ac311a325231d5388d0c948c760e0c39aa049aa35aea3)
(br 120
(k 6 10 0x30e6aff176958a36bc442a55629d261a2912c43fcd2a9478bd518518715599c1d485558a93454351c9d170c333854a15254d522a70a9458a951b5d331d)
(k 7 11 0x49cad3244d5318a8c98c94d32612ff08b4e96a5694e4c5322b8246aaa329e5e122ab2ec989328b58c442651623499245462b47f9562d526993b80d6914caac88a8e4e0914ca2ca324293838990569cd22ab1724895a24532930fa66922a311142a2d4f1d)))))
(br 83
(br 105
(k 6 9 0x162c32e44756a5c94d21c9d61a3c3594a4056a27a115e31d415724ad86851074acf9395863941f265929ca9158a64489215297224562ad)
(br 85
(k 7 14 0x66a0b27202336628d1357683fd1a7ed346690548cd5f31f0b924562214e532464a44d6ef1051df1d52846bb4ef5c8f9668b14147cb364e26476a228291a85618b12329ab345899a8299c8299a937fcac078d96227c992694aa0a1cd621bf051163f4e6b1488768858ec850552848ac50523a15b1d77c85721fe8888d8ebc42b5fa46be59b43)
(br 97
(k 5 7 0x4d4fd1321f34f7e882a6afd37819e9ea33f6463b2972b)
(br 81
(k 7 11 0x1117799a22258ab4a1b25fe8e83bcd6b16bd2c242a976a963b6e6162ff3b4b9be63e0b172bfc1223edcea6a7c75de111778a972ac5ae5b1de4146693593be43967a54e629abfc2343daa69e1f49177c76e633441d9291359bc4769e2c5ae234a921307768ad162912a61cc91a7c744fd4f58b5ddf23)
(k 7 11 0x19aef0ff19b1d77a566f066c5cff073bb9ff1da18f10beed18eff95d2c2363a6b8d75e852b956237d921ff2b1e27eb5c24e3a596227691d5a992444ff58bbcb61db07162fd1920cd4854b1d42bbe468b)))))
(br 71
(br 161
(k 6 12 0x116524335f22edda6fcd45c9fe8e8ff4760b39a38515f2a4a731d838cd63d7c474ff518ff45c2b5fef91018b98f1d49d2c2c5fe1da8d4746fac68e16a688b9769c64e474954145cac456b362eab)
(br 137
(br 70
(k 5 7 0x28cbb2647cc24588b14eb0cdf11d5c95a2e454a1d76ed)
(k 7 12 0x2f53513177c741430972c14425de51dcb111ee8389ec441c58751a3bb4588bd1ee6bad4b12d8b10ed7baace22d4c32c53a3f2228ca723b67a0faf91f30937c8e9f2b526a8ca7ac3a59192328ecc46f8f992ce42d4df30e3a35e0a76cf6a6405110d38ea227cce69e404f926b112224c51176c9c8e9f2c71f307aa88ebdc2c49d61be451d8641d7656bb6a259))
(br 107
(k 5 8 0x11114b1d0fa0f132a325b5aac48e877c756282aec3fd6282a96c3)
(k 7 11 0x61d35350529628cb0c5dc25cb0527a9892f9cbb4669fe2d4ad849093357619b275593561be47e892cec7bce53d769254e5f22e47ba9452ac43b576518b128e728d15f06b49d2e723b676a90e5529db2734e3b0717a588b93fd31131978919ec25da27b2f2c622515494f4ab162379566b1ee568b1838f12c67a68d349e98e54dee5b19a58907aaa6258d5355d5521288939424d1939ef739e9c63aef))))
(br 107
(k 6 10 0x11114a729fa8b0a5284ad3793d4d4873c646bb088852a263ab529e4e53b3eac48eab4b630cc92c53541414ab5549cb1da59092d427b65a78ec848b295c2254a4cc74b15a9ae46a3)
(br 119
(br 81
(k 6 9 0x3345e8994258e58bfc3fe724255a5dbb415b559390e286ad63963111a292a8637889222ad2aad19393d4e60e1f4a57b89128492a92a7a8689142689f58f1d)
(k 7 12 0x485da0aaa629935a957a0ee728a18ea656a3b4789354e6bf110a93888b0bea542c75722548720f1311d8391c3390e3dc8f432855a930a14994a2944c52152992a1428a124d5a11669a962220ea1242a528650926ad76aec4c62214b212c63a262b17f8ed4742876555623132c64e1eca5484266228ec4d8e49452852ad5731d2624c54a5cbb5eeab))
(br 59
(br 137
(k 6 10 0x34cb11daa10ad3795f1434769aec51ede3b5111531d1da6fcd6ee0feb52e6be2e4b51daa90c754a648e2b48c8df9aad4bb37a4ca790d284436a29ea429abb68e1314cc74f93b5eeab)
(k 7 10 0x132b12842a5f2bb1da0a9a6cc53919b357caac53d8622c938e9233b449c767b071625288d5086f34d762a45c9c45a952991fe335f21734b57ddaad2125c986d3498569431d14f415ee7cb34475ee3dddab90ce639113b68ec3105aa9095098e1daa17bbfd572b))
(br 53
(br 131
(k 7 10 0x34df24ed3d7691d4242c6768b21e46bb1da425f20ca638e6a934e3a930e222a91325524251a4e449e4a91335097c8b51096493b37be4a1b940dead2a522509a2ed8e8768b123676a5335091ca2a2a976c7646a3)
(k 7 10 0x2ec3b6be15af93b50e2aaed51882a22ed122f955c9c2b4d17cb1c15b35af83ed4d5f518992d45cbb556f70ad7c8ed3e49ea6aff13520b4d7cc9cc7558f93fc4e5da535f327212688893444bc9cbe522ad76b1d471f))
(k 7 11 0x1f4a15da9429646c33245289da4d7261bb46199af92424592619b0d2b4809a27d15176992b9a844e55176d0d471d20272876a84a51f27694f3b54a56a1d762ec3e60e26af9475eeb51ee2c942ad498c30d17c83eaa49576aec3de3a768486beaaa24d17cad42d4d17c854a1ddaad518c323a88a42ed0914c5117695153ccd7cc9c2455a264a344b1d5713)))))))))
(br 93
(br 126
(k 7 13 0x2c46b11a19d628312f528929a35749d4f58accbf0ac9f4831ade20d64954f41bc50d589930720247cd7788cd408aca6b0113566a5ef1528ab395924643b8a529ef54189cd3d434ed664d51ef158c5c6b8b1346270510d899ae53cd7788b922cd177c44688689a7134884a91eb16188f92ac345c8b6685692545d528f14654bc5aef9)
(br 131
(br 120
(k 5 8 0x4652534c30c7918652d4547230a96b99a92be42a64aed05aae4cd4f8cd518d720d4b11)
(br 118
(k 7 11 0x2fc8314a91a851514a5f94309061b4551928f92a4d18e8a1849150c38aa132f15325b0a3c479114a89da4e471099388ea3676831072351b1c2fc5457f432a2a93895115188d0d5a2a259344b99275fa7c2fe4a8aaa51e44d3d0e31d4544bea32550ae42861224e9524ea16192f2fd730d)
(k 7 11 0x424929a24ad2f4ee12c716a4861224da2b908b66a130d1225285ace53d5cc4491858d242c587511432134451a4228da2c78ebd48491d13e35d6311478c921c58b5e1ae512142525359424bc84a23270d3619eb2524e24c8d8ea4b4547868933516129115acd30d8ef9)))
(br 136
(br 119
(k 7 10 0x2d4b13c445a1221276c9d56495e23b49dc258e9115a51856bb509639e2a512625e862276529eab8b522e871d12e17d272f4283cbb44bb44aac248b3d85acec25d6a68cbc5ac4c68ac51eb91622d44a91e3eac61a16aad294b15c8b129451ad5e2d7)
(br 120
(k 6 9 0xb9162cd23216a4a94b19a7acc1d4b55c8b545ca366afc1dcb35c8912d459a559b2b07b2556a5894a1e546d7)
(k 7 11 0x53c69c4c5895ad70b566d0c89aae4962e287130ad89a3c48afe4eab28614691212ad89b1c4969e31cb99594789855c4ca515a2acad38ae68620b2b146254ad5597247c4c27d72bf9390d0ad89a3da6ed26251c5e9f6262f4b1618ad24a98ac5ae295561273dad45a8d358a1c23d62c312758b5e1ae5)))
(br 86
(k 7 12 0x2c572f52a64691917335588d7295cb1724a5a847926b9688d11a32f8486d0b192a2e5aaac8b96ab92428b9132964ac77ac749289ac04cd5a9a28484d5254c56a84c4c929eb17b080bf92a464e6f1134899b355586f23a89b4492c258ef921250e3a898bf24b137a91343877a9477a269155898cbc4bd22529eb4324297cac84a42ef638ef2fc92c4c4ad13a8915495a298cbd72ed)
(br 81
(br 146
(k 7 11 0x3b4f92ac7aa3cf13bc3b52f598ed3e52f898f93c63e8711e8e820d03132fdda23af519240bb423c8389a3e5fbe67e3bc17a8fa9be613271663d4f98f91d7791d0558ebd4eda8848be448bbe12c7102475e20cab12a5f2d7)
(k 7 12 0xc312e638bf130873c4f98f84f4898496af90caed89a3c849a27286721cc776acc3c4ce3b5096391d212912952eef1224246766afc619ea466c2558f53bd8e4752346468c7de23d452aac7ab1cf11a2344ab7a9da55a8868be48ebb43bdda528f961aac76c367e23ef91866bc7461aac162d78ec35cb39))
(k 7 11 0x2f4ac93e5a8f55097a2f4729e2a934c74489591fc4f8fe7550c146896a226a19a66b1ea3d4e2699754221cd754be449c8117e2fe4e9f5c913226f55091d05d1a4815fae4a8c4d52ed2326b93545de22b2d1414acc5c0ab1beae553a923357a8a91169130cd77c8c316a2a71723b5f54b5dcab1))))))
(br 85
(br 111
(br 89
(k 6 9 0x2e495b0ca1a567f1218eaa4829628492b618a1c5c9e8719ac7d2b66be4a3a4650e2e11d58a0a8f8cbd49184e5627cd0e2e1632341466be63efd1192331da791d23a8cd3e56f7)
(k 7 11 0x16276a0b1520b190a3bd459cceff58c745c8b5668cd3e4f52728ebfd631718e53c8ea6a8cbfdef2b085234918b876ae52e26af5424c32729abe51d63866ae4b10911fb594052e3f5198bb0d1e16a5cc5c5c99c84846bb51d26af9415ea3f4f966b1d071f0738f9fe23ef905f3fe564d63ef54691d41445902b18c88cbfc7cc7dfaa7))
(br 126
(br 143
(k 6 10 0x2e4cd0e65188d2c4cef530c09166cd5e317078aa28d30cb19a939544b164bfd0526a829398989ca449f61931132538a730d3e14e6739cd59a4e46199a48cd5fef9)
(br 119
(k 5 9 0x2332748c9884893a2c5cb274c532464ff4c45fc9d4e2e5a311)
(k 7 13 0x91b0c3e6771727a9f9054e911415cb2719a4452361898c8dfe26a8f8b8b19ca8f19c274e553898c44cf6793afc889fe464f941423cbf4c827cf92c52252b954e2e5a311938a53fcb90913990142b347aafc3d53eb311a4f9f2232f558a3e2f4312e4168e1867ccc5fe3444c9a261c44489922b53d224c372be64e4ecb313a7287f9233933d0c338c31fe7a922b172a3e2f13)))
(br 136
(br 119
(k 7 13 0x44d2713f988c79587f254bf939a49f1314c97224e9948ac495a4e4ad272b8b94f92110abf8e822d329158d5c2fe4e1229d396264f8459ca91588e58e8ff4c45fc9c72c4c9f045a96428997f1d4292727cb14755b432765a9092645712ea3c76264a845ae4929169158a3c2d4c78e88b58a8c08b4ab244e916b17f897192495632731d222629dc2458a2d727b)
(br 114
(k 7 10 0x12748ac4589058c9052c686a707b6489561853a44c358cac4898630e8e12548ac4424f70593acc8493546447c5d867f85954d554d29113e8e98685034ab5228f93afc6985ac754a1666498459a652225d170ce3d91f2707f2fd1d8713)
(br 124
(k 6 10 0x7fcac45e2645d9a4c45ac75ff4318666863c4d2b7fcd423e26d30bf928bf98815b255897e91336862645f9624a9356699c30d2a2456253535669ee562a2a7cd62727)
(k 7 11 0xb944c89c9c489275c9ec0e34349d729f172a3947a1913698bf93c74a38a3c4da64acbf93b0c19a4aa3e322e4cd4953d16a3352a52c656629c890b9335623343aac4a52d63b19a1893d54264ea42c757e254a50e258d0c20c6b2fe4e6993f17252d448ba1a144a829d731d17e35966c34299c31c5f668b3618a7555fe12a5899a9d939ee56f1))))
(br 146
(br 71
(k 7 13 0x7ba44a517e898f79dae44891350b0c49d867a9ef051ee17ee593872c9dea49d86f927e47ca18d32a63e9d99eae464d3162ef539053343966ab10f9394d1ac94a768bfafe6ca18ed29467b3cee4e11959d3d2744c9a9a6548b177cedef1d07f22d727a9e222cf57c8f5728789db630acac51d3e522f71ea8eab2e5938f53347a9ca91262489e31d1e272b0c245ea245e2b19a845bd4e50918e93558bde3317)
(br 81
(k 6 9 0x84b1c2263b2718e18eed3e64e831f2324ed0894e522f99388ea45ef1319a618f98f8ed3e46892284c764e23a917bafc63a46424f731e3aef)
(br 86
(k 7 10 0x673dc232f533ac450cf732424563357a84d522b172c5c84913262bf3bc4d52252acdee2a3132c48994af77ac747ba261ec9f908f731d4a5c83dcd489b4522ed063d0c5f963277a9133dc5897e31e2743089a3e6f5886f5fc9d22f9)
(k 7 14 0x2c4cd8ec9d173dc8ea6a77048cd5f23de3a286918bc4c7b9ea256939acce23b2745e86bf1350f530d7e6699eae63866bc489bd48999a19deb438b8bf334f50c35892b8984899d7ef93b64e122b319a4d4f948afc48c4dee711132c4e53dc7691d7ba95660caf93dccd5faa43b94e06732a448ea94475eef559b4c7a94a918b117f310a57bbc4d150c589da649ee3aef))))
(br 86
(br 161
(k 7 9 0xb144d3267048a366a58b941cb358aa32ff1325a9df1d1139a9177a9352d4a724298993176691723f351325396a2d5a31d7fbe47c8953454927f318a83f94f3f1668997e5199c51cce5398f518e8448e6c707f63a9642ed)
(k 6 9 0x52c045a94ef50a58c935899cb17089cd62a294c92c632ff22e47c4c96b137a889d3cd177c7428e2a47ca312277bde3a1448f966a590bb449d66959353d433bfe3e3d46393268a4626f9))
(k 6 10 0x3d42a53d22461b45da112ff30df219cc77ac7c245ee82863bd5fe13ac71a29126a93b0df3130b17f863bd5da344b12d63aef))))))
(br 149
(br 111
(k 6 9 0x43453bfc29dfeb126a8e9197f9ee27c889e4f776ae4434b931cd62c48e87976ae52e0a13b5727745b0c15321769217c8f921289bb4769f3454e844cfe54bb42a63af75c8a73de1a2424abb58eb3)
(br 86
(k 7 11 0x1265994f1112f89bb47cb3424a84acdf2d70b159890966f576d144b94e50cd724af7242f50a7aa9af1111a9a91542531979514c63a0b27f3be22ed49ae47b9ea20c6b768f50a5a1e7b4894aed59b1c3de324645fc768619c729ee22ff)
(br 76
(br 136
(k 6 10 0x5a9625f8bf6ba2c4349d728892fde2c318e3fd6235c93b0d6a394ed49d0d1aef131d66710f15297e5a87fac516ef0b3899866383e8a735b0de2d3)
(k 7 12 0xf91da585f29d1ee76c343d4d758986769f217e6734d3d1662cd2652bdc5896668953518ebc42468eacdeec716a5493a86829d7f1d78854bbc77a9d8e29c4758e7894e5fa4c6b698f5135544d38ebc58634c84a7454c348e909295dac759cbc4188d1f248de2d3618899ea84cbc78be42a58f1d498ed3e49d0f992bc4153518ec351707))
(br 131
(k 7 12 0xa711a6993ec315229d024e97214a549ad8e9314e5093a3dced868c33b51119af978850c75115ca2c0ce639ad3e18ebd18e6baa48883e94286d450f13a549434b76ae5263b4f9061ac5f22c4c388a7476c345a986f10a8c8c68a4e3a22a9ebbe2211da194524b513eafddab9459c443d4e2a4869e2bd152c71de3be222270f76ae5261da8b1da46a9d867b)
(k 7 11 0xb91721ad4ac31e25c9866b98eb316a5c8d731c7f598b9172d745d0c358e53c567271e26395f5c833965408ea4f54ab945bbc31d3e30d3a5a853966f15288b29c29586f15cb4c0eeed3bc77a7d7227c3e9723c5ae975a84bb0d6235c5a972ff12a43d3a2752f271624a93a72c6422d72ef53857e4e49dca76a7472c344eb1c49cd73f89d38bc5667b)))))
(br 69
(br 157
(br 131
(k 6 8 0x3f5150e588c642f5f2444e58c9de7ec94778e22fcb9232bd4f8b9172bd4691914efd0a766c3563230ed548b10e2778ed54a3e8a334f72f468afc77ac61a1da52a347baa45fbbd731d)
(br 119
(k 5 7 0x3c46bc343363a58a3c91bf427ab92fd3e0a590ae45cafe3a23d3d17e9ed5c4f51933d1d6311)
(br 107
(k 6 9 0x4648e85089978c741e3435fbe4e20bf989e31d0ca50d7ef954c94529ca2e4a1a32b539459be4e3110f17c8a544572fd)
(k 7 12 0x2231928f1d0ce8b9ee83172548b18c8b18ea5c8e8d392a222a5196f898bfd0d162b97e84951958bf47ea5c6f9fb0fa1a9c5191d6f832d0d4f46443e868cc5c889f2873891d4343c4f98bc94df54911699111be46622b13e5177eacc4394e23a8f8b91d7b84ba2e8c858bfc72c5e867134e22bf))))
(br 165
(br 131
(k 6 11 0x485255ca946b9e2bd19a7aac4ed05fb3458bd4d790a4af9092bc59a11f3d495731117e58a122c5ea0e29c9f476a8573230d11c56a5885a87bd14a558ce51e14229686f50a138bb5731d)
(br 111
(k 5 6 0x17258c5c918ed474ffa1a9c1dd861eb174768644453c8c5cc769eb3)
(br 126
(k 6 10 0x51ddeb198bfc4c62282c6525111495355f8589e325599ae3fcf12ccb91727a9feb1a184058658cd52547c5c59d315f94f598870ff58a9d4723)
(k 7 11 0x7fa9c2c5feef2323fcf18eb5ca1878c755245da626a69d5c4e91d78d0d7e779176b839646ef1da8e9dea71f2d7518f73e414af16b859d3cd77bc74589f278878c76322c46bbc66b1747c941e27f34d6653c7fd5ca31358ba3d7e11766bc429de2b9232ffa19092e41473158bfddf11))))
(k 7 12 0xd72fe62908a735e4b43077ae62241414758bbe63118c818658a3dea6bc14f90bf29de27785fbc5af1192cfc30e2208f28e33116b8ff778b91eecd17ef53fc2d4b92fe22d7a18f94460f3317e6b8f52e4cd286b12fc3e57ed747878d3cd717ed3163190d73fcb94192e1f278b5cff5fd0e222c4a1acdbe3d4ff0b133ae4d70f558acc99afdfa0bd2e4b1418d75fcce0f17)))
(br 157
(br 89
(br 61
(k 7 11 0x10924a2b58ef521ae50d392bc46386bc35ca31c9d395092124cb4dde53d3d4945ac65e31124a43c68c958e09d389a711069bd6bf2144ec2484689eb2544e8a495e2f91094398e44d5227509779133d412af563ab5a6ed)
(br 45
(br 71
(k 6 11 0x12f76c5463c947ec5c31da71d2222c488bc63b1923a4bda61f25894b1714b117e88ebc48ebd48ea2301938b11e31d8cd9c2a519162fd8b856be58f1312f2c6221e4cd2c63aef)
(k 7 11 0x3c4fd3b46b9de1e29158c44899623c4d37a97e3e4ed31d5a3bcb931c4cbc6220a766a7c8999af913a29d22b17e99c4c93e14f7eb1d272f1ae21481548914946b9231d4463231cd77e89d1f278d9e4ea3042a9d723e4fd2644c94a54a4d8edf))
(br 53
(k 6 11 0xa73c67aef09f2c632688f9428589f2831632333bf4344f57e8d7868d750c6ba3a7a97e6778a649389f8b98ead058b5e1a31e5e4fc2fe87514264ea30f54650227d723e449c758edf)
(k 7 13 0x11e8688c99de3470bf3988f33c5c4391e1f28f2a24ea8d060aaf5222f13957f271a61fa69bd4b93c4ce232445e267a38b93c62e24251c7443a42f91517e89969cbd8f4f047be67221a339c4d38888f8b88ebd44bd25549fa265a6f963c4c389fa2e42a5323e5faf1338f94343c87d33bc546d725e3f4b9222f133837c748ed1d2747847c742648f10ead76cbd8eef))))
(br 81
(br 95
(k 7 11 0x16123a76d54d750c888f18ec644453e978d749df21f276c1c83a4e7bd0e8a4747cb5de2710cdaba4e44dee205aea91ae17a444f940d9e4e3c472c46321ae72c95525b2028e8e53d51a8c88e99b25548f523b273fc7a9fee53de860f940953256b8bd0bd4787ba132740925789c44451d325cb190d77c8918eaa486872c75a276a360e6b)
(br 107
(k 6 8 0x3fc1ec6b3e87d4447c9ef2540816e4a7d5487129dcab10f526a8ebdc8eb94e2102e58c88e91d35bdc8eb9552b5)
(br 137
(k 6 9 0x22276a3a8c88ebdce554ad40fa52b4492a22814189ca3aa947ac443a8e839fe21d0715aa9769ca23a6b7baf4888f78e86f2f492aa5f2c7)
(br 131
(k 7 10 0x1193f45ea3c2329cdd4e58ed0c769257c83eb1d0d8e92f17af92c47a8b12f4e31d479254651da5a463b1da2f63a7c93d5855550ce221ae58c9fa084d564eed15593c44489a286c74f683088bb43b6ab0993854bdd093964a344a92f43954a76d148c9093b4d1468ed3dd52c70bd3e99b0d8e8a92f4b143458bc6466b)
(k 6 9 0x16b2731cf725c4e9ee1e31d588f74757a4b0475caa946458bf476464fd418f9394488ff72a5e86a7)))))
(br 105
(k 6 9 0x31cb92c42648f16247c4506bf04f94e671ee8f2d91d1622f4bf76c94fd23a3d8671ed631141bbc4185c9ed2e1f28e95ac71ed1f13)
(br 53
(k 7 11 0x23a8f3bc6fc4c3de3a52c1cad1fe528ad15a6faa626445256b88d46452a3aa983868c748ec948e91d5393f1177af46fa0e1ee72c4d075491d25e8ea648f77ad43b5520a989bb55a22f357e8d709f4752eef88ae402e63b1177a9d0a4788ebbd323fcb912e3b50939a3472c655abf)
(br 61
(k 6 8 0xfd1721e63b0735c8c9fa6b919838bd77a0c6689d5697a334a95a8688f31d444ed5cd0c5e96a1da671de6b9fa88a5d7313)
(k 7 10 0x45cf72322e5fb0713a2b4b931d061eea931cbd47c4c5e91d5cb5c4952115a97978c725c9f8887331c5c99c2f4ce63a3c4c95a9711e63a0e3aef11e4c8b923c778e53de867356afc478fd2a5be4657e17a4e9528f6b88f7788d22256c644764a88bbcfd41856972670b52e4ad7797f2f37c205725696a2d57a3b4f954a3e265b))))))
(br 165
(br 61
(br 89
(k 7 10 0x4743f623311fad71256b98f4328e7b8f747824aed7bcd5114e8ed44573131f282869b1cf18ec7c3be221decd424f54e877c84554d176c7c3dd1f1da28889a2ed222ef23af55c8ad344988a96895b1f1fa2e5da7ca3b4f19aef1a677bd58f2f)
(br 97
(k 5 8 0x3e44bc751e46482bf54e29cc735c7c2e5fad71353e4ed4450e2e47e8ff51e228f4b9253f5af13)
(k 7 12 0x23aff1eb2f0b96392f3348cbfd4f430bd848b57a9113b57307172d717a1ee8f274475be88bfd6a47483bb573131fe8e8cd4247ebd65ea18ff779111f2f51f288a5f091ca50d8f1d838f94145157b090f5639e31d053ac5fa274e59cbfe3e223071621f276a1d6a9d0b54385ab952eff898409ca274e592ac44d5feb56ba8c47511479de474ed3fe3e44626d3)))
(br 53
(br 81
(k 7 13 0x4751ed71de4654e6bbfc29c7cb5d1e1194767ea77f9314d461cbd8e5518631e267f890a46f530c63c4c8fa46ffaa883bd4c344441e2661be6023fca712f8fb1c31ddb078e8fd6b9e4978f94bd1e464efa29ff0913d839256b8d12d4a716ad730d1e4bd1f24a1c63a4264707a29090fd61b5c8e9398fa9dfee5)
(br 97
(k 6 9 0x23e10b1fab85894b1f97bf447eae47e5e991354962e09a9fe2f256b8fd496261cb2516252bf63e8f1173fe2621c829f28ea3e3edf)
(br 105
(k 6 9 0x12548d7e77858bf4769fead8fd5c778ad25e3f2f02e4b597c45de12552c74ff8fa268f0f908f72cbe1229cf97a89331c52a125aa3e3b07)
(k 7 11 0x12508f9283c64a8f8bb5c3b4f75c8789f317668c70f956afdea39453bc44bae4479bec78e9ff430c7a18c72d51e23463c75bf131f2444f99288f31e3a1cc21552c718ef54265f0715a7e8ef8889918ead1ae72bf6ae3444fc5c1eb177ca3a8522e7b91d78a6463ab6861173dc87568fd4c9cc7e88756b1c42ae65e4650911349b1c2c5224fae5beb3))))
(br 81
(k 7 12 0xfd1caa92327e9e4469527d08d3f6468303d65ec7a7acc9f89797afc7887d7f88ece6323e4f13fc7fb955210eb12cca7414f91062fdcaff7ec7c51c3f53a831f28f0b598a6aff439114241f51e444fd7fb952e1faf91ff390f230e8e7fcd58f13071464a97f9197889aa04e53e4f19288fbe461bfdfad70a77a878ac5ae1ca99234bd07d9cac5fe49509769093fe22ef)
(k 7 10 0x35ca70bf35e2693097899ae830ed569fa44cef88acc29c4c8992c5fabf61829cc77ea1424d3a63ab45494531dfa77a65672f1174bc83a78fd22f256b8f90f78e9f3250ad7cc447cbf6264744d62efd11d9fa2f111f247e3a4e51d8bc941eb4f9a95229cc77e9df2f59a3c7f8b5204c717c17af731e3a8f8988eae45082e67e84a5cef1361889a3c445fa2a5da465eeb90a94987ccc5353cb1d66df))))
(br 136
(k 7 11 0x3bc51b5c2b4d751c4c19aa7a19af0f24e23e861e3276b88f1da72c3498bfcb9898569d5de9719a41d726b8b98983e8ef869317fc4c489aea887d4e8ef84c9d468308698efd18eef978ef3c4a7a8e1c535a8dce4e51c7788713a5195ce32741acc9e87fab4b12e5de1df275984b91e59cbc4b9662e44ead4ad47d1e26d3)
(br 130
(k 6 10 0x18e7ba44274a9284b193ce4d705f8987ab24e55391f4bd27599272267f9eb394183d507256ba8c18ef58f84bcd53989b7c5488f9dc9392e831fea7589722a268cbc0de53a767a8cc9d66fd)
(br 124
(k 7 9 0x41c939ae20cd383c9429e78c9d663d4cd30e0f211ae1bf353f58642456bd4c363858b5de21ea9e8f59ca8dff1f06ba8d621cb255a92f5984bcbd0715b391ee69c951e146b10fab51aec30f735e6ab34e8186fda3cc5ff13)
(k 7 11 0x3f63e89b0c93a621a71546672b1115466722b662c90a38f85ea8dde15277cbd66244c92b464b7c2cd9325898ef21261c7c6495a325bf134b8c72342ce267fbbc51e273524a84c9d062b47aacc9295b1369907125a8c4e1eed))))))))))))
(br 137
(br 123
(br 101
(br 124
(br 84
(k 6 10 0x6bc342cd331d2521aeb34c8931dd2b99d944c499d461a26448c5e7a95262576524e51b8eb945792b6b9221946d2bc98b5c914ccd43ead46b9222046baac8a57c6b8932ad234b59a4325)
(br 75
(k 6 8 0xab0993466a7eabc10e4da84c942adc485ae4d4e5948256629111a7eb5d56ad12915a72a033550d0e21d6eb5)
(br 66
(k 6 10 0xd1a19fab31361429b2b8a1a4c9b068a1e6eb332898bb498b45fe12351262fd55ab44050fa1ad44c8993e95f15b4b43827ab536b7)
(br 48
(k 6 9 0x2844aa8a1af4b92ac45896624ab12ae6212a8f2ccab9ca44a1848d1495a9966a30a11f5365babc9296eb5)
(k 7 14 0x16c264d19aa4a2ccab7ea443466a92abc5892a5a93228735569317e8a12464a7f24a2acb12dd32136ad2dcb36881b56e21c3f956751b66aa12349a8fe36a643ea555e3fd4623cab48ce4509531274b1da68d0d5a13543936a11ae3a9ca992555e2b421c3fa4d5a652047e89992a72ab4890f3943fc87a04ab3f8875bd2d6a4f)))))
(br 142
(k 7 11 0x12eb50ed123358d9359282ad231711e55d3e7226432a45be3b4496bea5add0ab3122192ab2cd421328baad4a13252a3c975ab948d8918b9322c49915132a4448a35be2a2af91737e9775428771f53307759b7c4a4ff2ae73175288da733345dca2a2ff41c98a4235ca5a8c6d6a45d2b46ca3947a8c364aa9)
(br 118
(k 7 11 0x2ac2d6562d5ae64c3412f51948e98c864871569432914a57923198b85acc46bd461a11b56a34569926bd4e429510e40919123254a531484d24d5470569fcaf1ae9d13a919ad2cf61ae569fcb70754a8a340923191ae48cd6a6b316e2455e245660fe4badc1fe96b39591754d652968dcd446aa72114a274559a84f1dcb3a2ca432a564ec955ad1)
(br 148
(br 114
(k 6 9 0x1332b3a44c87d3454a2947d4ec8b5326290859a64214ae40a95a2749a44cd6a6485aa047a9c457966d14c9ec1aead2acaf958d13d9d28d)
(k 7 11 0xaf2d4b116e588b0b5d6a25cc98ba047a8b59087f28d5d15e58ccc6bad61a3d44b95657924a18ba549a86ba064a24b0f3242be779996a92b5e1aa90c986a5614aad212d722e84b26a615a52cc5210b56b92587a04d243cd732454a64f645c7a9f4df16e54a6562b311908d3f9264b966560f6af24a9b132b3878a51468d4255ad1))
(k 7 11 0x7eaac55931484d35323457cd49c97d9e89ca627d13a4b952a514290abc91a984867b5316e57d1457c351ac90fa74a1a598af24556119529eac92451eb10df8c93168a1a26254e5b170dfa2c359221ab5163172024056a4c55a25562df1622a7014c9015a8912b4af84095697016faa42028cab5262b495ac53654c7b10d9ca32b157b466aff)))))
(br 85
(br 141
(br 118
(k 7 10 0x12124f0d1290ff1d15a6b92335a589889b90aa31d42acc6b92213e76172ad324d7948a2a163aef23a2155a5785163a9aacd22f914a5c99208522d4c8d6b9253e5224a5210ee214b5388712448559d463aa9)
(k 7 11 0x464e516b351524ad6a2064a26477c95d2264b5495cb29077548429dd8e4acb326ac719a5490b0d3bc58942e54c8a5cd4ef26a77d7cafd464a3949aaccef099808b3a8aa56b1d0fd57e8a23ea24a5310b3429cb1d1319491b4515e66923354c8ad10a54d3c72d7caf08f26696a7abe919284aabc5696647b356af9))
(br 116
(k 7 10 0x1170e52a646153258bac422e992b8f612266a6517468d72bc23e2e92a45633510a2c52a7288d638e5163358b8cd4c8d739450a948113ab192ca452d45b88a98083d90a3baa4488771d542c7999351674f564531668f2de2e1533109c9d61a72952a11ca54ac64b1d1520fe4bbbca95c848cd55315a6b9227b14b489454850a54c7566ed)
(br 126
(k 6 9 0x4c4598b358c9509131728c986a6a4d532ff10280a6a091aca3c2951e48d4d921fe48a3d631726a123398b8a9394ad35cb12464a35c9dccd0949662f9)
(br 146
(br 124
(k 6 8 0x754ac509631d394638fe2cd312850aad07550946142835babc5188f5489fa8ebe23e96d716649d5a3d859ab51e18e5f9533f5154691)
(k 7 10 0x1170f7350c235d2b4c8869cb31204d23bd0d394959ca52dae813dca42a4ef6b891d46561ae48acca93dbb4518991228f8b89928c32a3e52b10b354852e6a779a739508cd1cb392a5620d3adabf3f52e6209948cd4c70b795aa4588a94cb940da99668a14284cacc589327154c36a31d))
(k 6 9 0x7aa1b29152728b728d8f1d1465bbe44193534cee598a1298ff2451e1f3452956f170b39a93545d29868ef2cdea3963a3953528c4daddf299)))))
(br 77
(br 142
(br 111
(k 5 6 0x3aae45c832cd4a558aa44d69652d1b12242ae6beb3)
(br 146
(k 7 12 0x17a8f17a2cd32c714f1ca31cb77cd2d5b9c8f92a6524ac9ad2eb2a116626b69167391f23197a57d67453099a46d2956552b10429530d31eb639447cd6973126a5e92b548b123dca10a752658e56ccd0b750a14265660a6bd2c49938aa61b51)
(k 7 11 0x850c254852d450b1b0bd2a60258ba472942295633918e948a931e02394ef2a29bb1e0e2150d162e59c8752022cea2852942a562e58da64508ef479463bd215b8a7aa2931f44c9f2cd2a2ad94a72aa4a7ab6436a21429917a7dafa16361ca509142c5de728975e96c2e5de5e952729c4afc85d3331de3bd72049ab66b4b21566548f9838ef2a446e8e4d69624485a2acdd2ed)))
(br 124
(br 146
(k 6 12 0x15e9d16ea107d30ac431eba2f50a21656132b31a6b12f672751478d94763a44a1a36638c7508a9478215a29887689e2ba74c7508b6212489625d6634732d2d66ad1477e94b9a94546ebee5)
(k 7 12 0x4cd430ad1d6ea72bf6625164214259842c3c7586ce6374714543672839fa3bc869caa2b1e373b0b714307419655694346dcb29063a84b350c8f28e7215ad17e8a90a9729221d4912b59a990613a92213d5ad10a91525556bb63735))
(br 118
(k 7 11 0x1a2b91de2366a910f62e51a7523683851d293daccb9748a92cdbe25d6f2b166868b321a4a566858da0e21a8524ad12cd6e1ff514ec92c34a8c85d30f0e95e943688479d2bd3b91b25474af4509d2a995890ba5de23d1b296242a8c6e1f354a492a6290a46276526914b92a36a1a529195d66ad)
(br 148
(k 7 11 0x46d0715195a324cd4786c9443666254a5ae92b28f0d92ba43d56e37ce95c9322dd4a2430737c68a1b393a51a41c43657251258692577ba562831a23457a3d5322cc308e2bd3d92111b49662a1966d1348bd13284b1c42b451a23d432cce9166f558ab468899346723463626454af64a132ad2cc3884ba8d0230af5d24e51b0c254c9492ba562e5)
(k 7 10 0x146990e583946204d15ba9484a4abd212173393f5a28d1393f5a22b29aa743a57a68ae64ab113972931465a23a61a4b49cc35195e846a64466868d9fad137c1dd0d74874b949cc34f54c91b3f5a2233392332b6fac66aff)))))
(br 105
(k 7 9 0x97106b713241acc106c751cec133252d6e95988e95ac7478c75196c3a52e4a5452473f5b9233e492c76b641c8f22e7692b4e6524e5f24c47ca863ab7a59ac3e56e5f88eccc7fad74752cc611e7eafcee12eb121abf77892d1c92be486c74a5ca5667b)
(br 81
(br 141
(k 7 11 0x12924a4c8ef3ec74569a2b9a6ef91a22f4d13bdda3b525514a2abc9ca027d26a92a45f327147599de4c45fcd6a64a42468e80be64e23aef2cc4d5f28e88d474f9a2b1c4c9a3539c98472921768c9396521253b55b31514a29ca7d24a917c85e98cb331cafbbe3a85125396521bdda4c4ed494729f43b66a51e4a917c83e9de2ccf74f1da5ad4ca7ae62cebe5fd463aa9)
(k 7 11 0x8d11b2307d246622bcafa466af924b1d0b335c972fe6a4844ece45168f257c9fe2fc7295a6bbbc4297eb3948d72334717e929211fb314d525afbe51dad9ec5f8b72d4d64345f97a5b16e2447d23d7a6b9f91d15af9068ce51a7e96c2f5f2848f9689ac2b47d7ca3a474d135aa58f3b))
(br 141
(br 142
(k 6 9 0x771ec57c7b929356f87b76a44548ef2a4f6991514d6969ba3c4968e37c4f61eeda984ddbe2b5da92996be285215469e93)
(k 7 9 0x2a3254643dc844392235c91a98a3d2c2a9230f3dcd41ca9937dd216a871ca8f0d2930a94992a4e9ee320b4cd6967b15a648509edae0f76d87d4ddb29127a2848bb6629c868ce41ec91afc968e0ad39696396bf25948ed2d4991daad12a49932af3342b7254c898aa2ad768930aa7b68a466af9))
(br 61
(k 7 12 0xe90b6276972510f928912a5d26f86ba626fa4a9da5cd4264d19c9311a3357e95f16c4783b6c2b7d1d3b4b92be44c86fa4b4b47c7424a74d1cb637d192a70f9586889aa75daad13268ce4549022b4a94794235c69204b115aed4e842bbc76aa53325132142af76ba48eb7e9729)
(br 149
(k 6 9 0x949f2d11f28cc5c488b14e92625263926a94cc941332947454bb4cee92964e8994189ca4b4b49adc2066a123359b89113b192a646123532528ecdd233f8949da9ad4c4cc7506df)
(k 7 10 0xfd3a44c94a3a525349354949ace562163253a652122fd123257c8e90a58ca6b258ea3c2c51e1fe524a447cd672809190cd2443fa951f358eb7c8b95f7ca3a23ab9919351d329056ca4d27cd0c768ad32652495f2143258eadc9aa52194b98eb7e966b)))))))))
(br 119
(br 93
(br 124
(k 7 13 0x7accd4531c4bd1141e4e33494ab4122714b8b72f41e66790d19ca5e8881846f2c51e51a464a135b0cbc35ec211e9b246d325998c790cfc8885aa3e0e7eb4c2468a0ad55a14b5889457e85555a50ca450d160e0ad50b5c3a95a2257a9b0d75588f2b437a8d8e9192c24499294ee0e3458e4241bc8151926b5668769a33551437a122b5db651a27688f24e77072126895b54d4f37b1d231b)
(br 136
(k 6 10 0x228a564cb496aaa92c9c5cc8445d62474b15a8950938ead44aac4fa24c5aa5d722dd253b5370d2362c62e2e5a2fd15a31d4a2e4b50ae2dd2522a96ca2e45cab4f64f49dcb42bd74afcfe5f09)
(br 118
(k 7 9 0xafadd3b1315e8a340cbca2a6290a761034597ba458531978a1928b72aab0b5e362e41f4ee25cb74da85d30d16e244a192bd4143293c847d84286c274ca65a2f420d4a4a54550a06122e365474555431a345afca63707)
(br 142
(k 6 9 0x6b8a34dce49ca63332b62de9e98c6c8d9d3211392d62a2865a27371494b58d841ce5a2172b5346430708b96aad90868cb45c98f2183933929254ccb534672f5)
(k 7 12 0x92bd50d052c26b30726a2a4a5245922b2d358bf414ad399a2e92849c54b96891749446961978d358cce1a45c58cccd10e528e6668ce499a2e68c1d257a95f071b0ccc28d7a28d1a4288d56945455422dd4b1b15a10a815088152c94518d1568aac854a1a68150c1e1329)))))
(br 105
(br 85
(k 6 8 0x589095c9dc949da4e5f217256a3e23271115ca5c25d731714a8e9f23e6124c47491b3fa6c88a3aa524532c7)
(br 77
(k 7 10 0x4e4f6479dc90a2a9c8a3418bf21288af44cac5ca872664461276a5c425721c47ca449cc457a296612a4908f31526692ce5630708d296521d4a58e9f22f45e94b1d272f93e8569115e9d48ea964a2b5113e612394a31095091d445d2ad2cc7caa532c7)
(k 7 10 0x5495a5b1526b0b62a4f60ff4cac49d2b506bf25e3d53b258b92c4d60ff4cac49c90956a3ab93da5c2c4b531c3e57a5a9634b358f91394cc9c8ec1c979f28eb1e36102911f27d0994394f465073eac425cfa43af4f6a312f4388f2d88731d4b358889f32715a4769ec78d93b08f2e61347212266221eb397cc9cf6b3)))
(br 81
(br 141
(k 7 11 0x3d9631120ef9048af483a32b17f89988899b1d072aa6724a68a45f3391f284a4e4a5112aa99be58e1539c97f2983ab458a222352f63a0ee512f7682669709948b126622d72724e5366685faa53926ccd7c9fe34437d3d8e6b826ce329050d3cdf394860f1d)
(br 85
(k 5 7 0x49cc711a4fe3aa51113e4b19391d212f963a4484884a2452a0e7e588b14756ad7)
(br 77
(k 6 10 0x970ea8eadc3e57a3e51126668c752e20d1d5bcfc2f5064955a445ca3fe723f45e963111ff394b840a0c2f5ff395ba0f4b26a41e522b475978569cb291332346899ab49fa66837c8831a29748e3ac7)
(br 61
(k 7 9 0x244d71226ba644c9db2d08117f0da3c2435d3218c8158a743353a7297a0fa66ca50d252ff5f9293fc9d3356f331ae51cd77ca220d75996ef94453a1ae9d15a72bd45b9ae88c265217e589f4993b5ff4b)
(k 7 12 0x139132d712e35ebf3f1f28eb1c264fd7a92d2d60e3fc7c9a2c79c8812528d3e4b16b9292346ba0eb1728812645ea1c8d10e94a224e49735dfeb102c4cb472b50e1f4918885fd1c912b5fa3fcc7276726bbe4b74b)))))
(br 85
(k 7 11 0x7cc942b4f67cc44294ea444f9488f956bf423cae245325b1f27ea2216a84a3e7e1ae968d17285cc46127b1ca395325a864c46128f2424e8ed1a240ca4b2c465a2b4c984ade96970ad264a62644c8ad68d0c4c92d68ade96c704cd94b1889f221329133110ad325362b4aaa6522f907f245150de3b926851fea9a7c758f1b)
(br 77
(br 99
(k 7 12 0x4c4e91cb292728d9d31d0a15bbe4429d25b8e912e41ade667d096d960e46ce594a22445339791b8e89d07da5c6df32516e5689788864adcad7cc24428f9568a52b48e8ad215f2a15bb4446df22dd0641e4614274ab43c90ab32a4b699)
(k 6 11 0x1bc56d2cbf23a94c1c5b85c96f11848fd2b4475727fadda21da848fb111dae91113fda3392228f1fa1da68cb50988a72b7a5884a52a11f3390b17cbf4949da8e97a58ba47e89e21ade6697))
(k 6 10 0x11e5b056be511849eca79294ed2f849435153949df22b42ab092d6227cc9cd73fc6c7ea361ea7cd2c7cc6e4a14aad44456be6122971b16d32c7))))))
(br 127
(br 105
(br 124
(k 7 11 0x2d51e1371d262e599c445ad3226e23c7da5a8d8616e838ee7b11eab5a87b26c631dc5090728d36c7998b78bce42fc4a9393bac662fd0c62de7e47450885aaca5310a12a68f350a15569f393b93517a08798a65529b0fa1f48726d324d48561a858f1b)
(k 7 12 0x51a0f3313550a0e7eb0c4767e5ebb44d96a17a71618a10a9388ea9b5887d2641c536c3639292f4b1569471465691d4c898a6d86c78d90113345cb19cc1453d42a8c760e264bf17e26c8f52b0c9cc144ba6245cad2545793a45d2e779cac5fa23c2c4ee63a6c7d1571723a13f23a729b58a648d8770fa98a1cf623d56b5137a889b0a54ba3e7e23c3ba6e8e23c770a3358773da24bf0ee28d8e9ba5b0e22e5))
(br 81
(br 99
(k 7 10 0x54a24b61421f33938a34895597c264df5e89a9f28d08d48a65568302367289286964d4569224a51b3b6f9ac3e5062351d3e4fa3947c8e55ea0c5463b234c88d296a9c75be17c26481728573a96d230755ea5d869b)
(br 114
(k 7 11 0x1073f539a989e991fa4d8318b69b4b9aec304f3d8973183dce552b50d731ccc478c3358c32d5ae3f46b35e76186970896196ad75593311d9ca221d2bd43a645ea221d288c752ec34dcfc8a8b517d525f90e2d60e1565fb0c54ad5af1b)
(k 7 9 0xab6bccc5bb7c136c33252e6ba5446dda404ad6f8c935cdf868c90d758ba44751e237196bbb67ea9083748ed2962de7edf3590727e4fe66e94d88727e2dea6ed8daf49ca629f98615a64a6c07d9babd3663088b5d564dcfe661da871365fadc50cad9486f9cc1e36f9)))
(br 101
(k 7 11 0x3b474c5ca9129252ed68c54619da548b7688b5156852a4838a5ad50e1a25aaad6e7f13b52e0e5e49abb68eaf7cc6c24cb712a548b5ce4eeaf15ec30ee339515b84c92b3957ad5f21fc4e529253519b8f652d393babc9c8ae2a33751cee5ba6da30f0889fd62569194455e2d493272af8b84dceeaf8684e5513a93a56a6c23a759c825563397eabda24dc96c5c3ba0e9b24c27367544ee3dabd52df)
(br 77
(br 111
(k 7 10 0x972b4af2c48e8c9193054767e21eb19aaa41dd5e4743ba0c4e5113b9d5722848521e64a7488a52815bc3494a228e84d672752b5624a49fa5c82a528eabd6ed11014093264a0a445293488c95b3515b2946881444408eb350ea80a95862a2b92b4808755c89954ba63ac7)
(br 99
(k 7 10 0xad0bd4291156b94508bd4296ef9222142458eba42a4bd8388daf50a2f5d223a7cccd6e7d0e59aa72428a52344289cc6e6af95691d4a44295af95bb448384ce86e5262fd41ca18fa50c6d0a214bd10a489353aae5d2c327e578853c875216364a452e868dcd416d35a595242c75d21fa7494c55a46878832ae6617e97430b65e95a16c5355c6c91c1dca99)
(k 7 12 0x3bbf42a57ae928621c777e8b13b5d20bd4c9da4a5354e4ef471ca7c8f976c1e367f0444ae991423b4d1a1ab66e1d2346734b1d23a51199a1a9cd1c509d29cc6cee111729297cccc7cbb60e3b47abe44c9dabd0ea8a9397ab456eaf1a23e4d19c8f9272d15b94316e7d1a223d8630c2c5868f9fb96221cac301d61af998b440eb0d7cccdfa2a487877418b13ac344fd0ebd13f61b95d297)))
(br 85
(br 141
(k 6 9 0x344508a974cac748ed549a24d4fd2a45a9867f729dc9591d688d12d4cd2bdf2b7076cfd5230c54ad5cad711d4c8a161861cd4fd72820a64ad1559ca3a2b4999aa249ab45f2c7)
(k 7 12 0x4ac3a51f17968e922efd7286bcac47c5c2a5d27ecb4749fa6ba7666444e91af432dc0eb0d254a9748fd7c888b0cc972a3e7e971ca22e0f70d3bccdfa0eea907799a5452d064494b3bb95d21a34b1a216af93bccd6eaf11a19df28c8e51f220dcb4b0f941cce863e56e09fb0d3a7f15a4d666f98888d4748ea64c32222a4a182a3b33749350c94496c20cbe262f94c83d53a83618e568d2dfac7))
(k 7 11 0x4652edf072a5dfa1062bceebd142c76f96c5285eac5be41c286e531e96e93f45e83b89ccd62f4b4ab7d5e6b12b0fd689f22d5cb4b4b8b18784bc35be3f4e51fa83b4451e66344e5a59dd5e7b1be1f30714a50b1d2607c96e8e1334b639dd5f1b))))))
(br 111
(br 122
(br 99
(k 7 10 0x12b2ec5dcd446a721424e94ab39583ca6c4d5368d568a8ab42aa12a114290a95772914b59891404a8a6b0f13a9f923394d8619394d51aa15dc144d4b74d8a309146aec4688d5ba6d5a2561fe96b312d3faec4e4899095168a6d4b1d)
(k 7 13 0xcb0c32edda3b6424accb14258aee2e952324e60a8ea521224ca04b925a9f951406968f0cb5889cd2d0f3da766a2733503dce53a5850f40503052432993893caccb2a62b4b1102a126491a296c4994a23d62bb04a4fea52c5764153580a568ed2e2e4844ae52812e42532b769022532b58a756eb30cb8b9622c4b32ecb99a858a060a05bd643ad4536b98e88d11a4c9371d13659cac589422e50946aee52d1))
(br 126
(br 136
(k 6 10 0xbb1624e935295721352b9629105748c066eb30b34e972d1057966759c895809925dc34599864d8a5a9576c7)
(k 7 10 0x21a688833258ea309ba453231c9dcd54a0ee9127562b30b168a1a13ab159b2c2ce6a3261a234c92a298a958ebb18623d965d858ce4cb102bb4054a1a223c5cba5622e49d48ce452d87019a88f0915495e23d62cb64c5c2c5962057608bb2d3ab15484ea443ba5e3da04a891e4e50f4eac566162816888330cb31929ca6c688a5a8aed8f05))
(br 118
(k 7 12 0x27ea289b5c8b70a2a1542bb3bc3415a579b823a1b374da3214a56a1452c7f26c7b95a1e9d5bacc95a5e9b8bb15aa3939158c8bb5baf45b9520ef372dd6623c81222915e8b72f42a30d4dace1e1533daf5920ee2048f9faa447847cfd0e2a4ee5baf45b90f4cd454fcef0d1454091f175dc142a4475529b958a58a9a2aee2f07)
(br 130
(k 7 11 0x15e12f4d93f5b9dd7610f4dadd3b0d1354d829602af6587710e26d0247cfc508a240c3576a9122584ca26aa52849d14a48aa4ee11e9108148aa49d8c8a2cfc43d3ab74dacc1948f2050687881152871464a91228ca92c51f2741cb75daf48e9861534d636915988125e61a844388148aa5764e53f4cd350db2f10f5ba744750f4992f40aa536c7)
(k 6 10 0x2ec569765545dd157b2909b95921aac44568bb242a35e84dc85531d45c30e6a14a26a8f56acc26a4c96e9b56b1c52aa63a2548da962301)))))
(br 131
(br 124
(br 105
(k 7 11 0x26d5281136c70af4a91b5193a591464c8a328a99122a9449174a8b12a5366b26e4de3651c9d296c79284093d27214a9a281ed5e445865b9369d1465b936c79c9f428ec35193a4a499a725d9dd6a2ed0124480a3ac754a3c2ecb7479251864b13d87add3a17422f4b35add8e4f419e8a8bab32128aaa9455dca502a1)
(br 93
(k 6 10 0x5aa668bce48bc945e8a98b8ee2428d40d14556665784da14b52b440a8612204408f643d27670d7879dc49caea329272948a195c6c5e868d2c68a0d463455a54892a129b286c319249a4542c7)
(br 81
(k 7 9 0x275fb2513d8495f51c9cd4d6b21106275292777b2789b31ccc8495ea589cd4cf727137aaa8a515559d93731876c75214944295b290de92ce6a71b272346964e5374a492d4e362a73752d362b4bd2a676c7)
(k 7 11 0x50c6cc709d3d91b7eabc2f49cac6363246696e13ce250a755e4e4a1ccc9c91b4c986336125554599cdc948a8cce730f11d4c8fd92d2d8e9b0938d90954426ea329145af92ba39294e6a71b3f8549f55ecb))))
(br 114
(k 7 10 0x9308718c7b4eabc8ea361327d13382a229d57874af499c14132adb2c451d63a6c23d7e2742958e6b1ed5e2f4b10b199c151d44536d3109296d1bd911476ce4151da98999a3058d82b91a9b4151124a68c758ea322e828699dc588fa7ac5d1e3451d8d85e9f4ad11d234faa10a18ea22426469b07d4ed17a589b91a958ebb)
(br 118
(k 7 9 0x28c1467194c6c2a22f6369b3f88da6c545298da544bd29476a2a95dcac4a5194245bcb5771714a5782856e569fc93a364eabd961accb24e2b637535183dcac2b443aa4af948a92b573670f594a8576d1)
(br 116
(k 7 11 0x4763684a8c46d862031d21f294db1c698d309b2c5a705446662f6120714daecd31111a7294aabc49cd357882d1536c761cac6192d554468af4a8af5e869d154ac394955040a96aac3888468854db1e3b210578d641d2da717)
(k 7 11 0xd399ca414733186d316a61aee5321177170fe1294eb2d5e4a482c051d5180feb14a91a50ca576d1064a729da8c6494311aa141a6c28656d304ee128346aee524a4619a73982869a8501187510469a6a1295872114251b463ac7)))))
(br 107
(br 124
(br 93
(k 7 12 0xb732cfd1432524e9c856b95fa4961224a8bce53f20a2c4a161a4b27125328b11c57b3317b09b0a3c56a5e3b5092c224d5b33659179c849ab499aa4a192ca450912569270b75091e4a16f3f13fb2a6b278889126a897e8c31222850a2149156c94569fa5bc5e72ab22e5e85bccd621023893f478ee37ccced495530d)
(br 81
(k 7 9 0x286ed13b2542492ce49c90930e6215ae509e9d92bf45495a3193b32cab27ccc4e53d52cd649497a73292130d04c994ad59a74f6113671fa9c8af92d4d572711e86898bf53916132c96964cced496762ca8120c892736d081889354c5fa2a64a652229c838afcad92a45573f)
(k 6 9 0x952843da74569294c9097ec3c8689c9fa7b4eabc12eb1889fac327221272c9c50ce33f888c37e84ac444a912fd24ab757aac4255a26e55ab6662543d8eeab21a55ccd5e1fc4ba73292aaa8c361ecb)))
(br 118
(k 7 9 0xbb5b91ba895140c347499651e3615a912ca9d28e3227485296a35bacc265663a48f2b4b75daf42e49d86893b2c5dba51117657c6d2a2ec9fc5474c3c5b90da8a322549d2466b1b598879768da943dabd7b05)
(k 7 12 0x55b2c65c5c11ea561c145d88da958646d3228cbb236c30ab93a367b5ac445b97a59a121caa512e5daf586156af8b89d08cd1e3693accbd27293c5c275665ec2412ee5a58ab0febb1caa39f84bac45e966a512e51c34b917a8f938a32841fd7a4e5caa51462cd23358db0e0ae926a2128b88da4586b3828bb1773518627b0926a9c922c34ec1445d760eeab1571b619174249956c45cafd)))
(k 7 13 0xc792a5ef50bd16eb3a8a4a56c84d5451cb75d953518dbb431d3621d661671d2a250a63351392a5365f96663d5459955204a8bb536858d84c50e3ed4450933554bc4c89d5ace56ef920a46c4ac3442a75f2fd16294a3a1527b4acc72dc54aec84acca3840aa58e9b82854adc9bacddae9)))))))
(br 105
(br 131
(br 149
(br 97
(k 7 10 0x9d28450962116b14ece40ee95588a2a0542bb08393a644e88150a1413a52c158e0e250ca52a102a17cbd44e9421f2a12950a3e45e9f27d1f2515155e9ac7ca8532f121a1d4856388a85da068b2918f1d5089b2bc5d95e9514578a2a8b58895222848bb9094578a2d4ae9)
(br 132
(k 6 8 0x8131c7baf49085da85de17a9b7bca431eaa31c26ecab974c4418f55285de2844350a9b7b89b18ead18e5ca8422d72a574c744355e2656a2dc5da0542f9)
(k 7 11 0xf70bd2c62ef113645a52e905889594ccdd20d612abd38c5de216e388b750a742ece30d1298ba4af17cabc7c8a522aaf7484dbe422c9350936f792c7441448be4d61d29294f05266b5c442755ef941c9c50a42828b57c921173053e666414f91e27d2527ca864af5)))
(br 141
(br 124
(k 7 12 0x9ca445aa2f010a18baec9ca424e60a0a19089382ce458942bba2b0c80923270934d8948719cc14bf4855226f014856a2449b5885acdc5a986a32c52150c7428d215a94b485430925239458d3c509625a94b4cd565a1555ad2c51542aaac672ff)
(k 7 11 0xe53bc3be8a3be4eb11de78af42c54530c1aca172c269b1726623d864e6a68b858ab4454f15e963397782667b0913d80af48aac5caff176142ad0a528612bb7785797261b1cef15b1774ca45c93986a2e27a2f4b72c672ff72c1416b3d16aa32c5422c458a42294938baa49b8a980a421329b0ea9350b1c5094a26d62e5748e905ca4c49a6ea574a8423491539294e5254dac45293614b4f16b5b49c85df1d))
(br 165
(br 124
(k 7 10 0x1332d45ac240a12ead5ea2d4a184c843e8e62d45b976a1848b72d45b872add8e5da85eb2506b7f812b4538880d15326b57c5c5f899578b72bcc718e6b72a025dc9c26e6e2a4b547847c26aa2d445d625abfc5bb1d431d)
(br 139
(k 6 11 0x5e8f13954a469628e9f458a3aa10a52e6122e4a58eba47797215e7178aec265e23a44de8a9eb96121ca528a92858ee98e93d4e46920a8d1ca9cac450c75fe6b)
(k 7 12 0x425011730511f1d25a80a221f49922dfef11337f9394cd2582a3a3fc48a027ac14929d27ac7692c728a8884e973051171d7a911475d32109b5c9ea42435845ce563151092d57a58c65fe16aff25f0988bbc4d93a21290a94bd2c68a638a70fa53c9e0a0f76712f9bc262223cc71166388f28612e98e83dc7c7e88b82a0284c8c829631526616a6996c44a7847ad447a94a184c75fee5)))
(br 145
(br 93
(k 6 8 0x728e53e9d286a2c2c5ca4850d394ef5b1ea3a458902e5a2a1a45cf5142c3789ac3c48eba6421023a94558ba61a435ca9b)
(br 77
(k 6 10 0x12280bc424501789292731d2128ed25d2c70bd808ea3c4e2568a514b1d74c850d1ea9c911488e9569218ebbc2655a5f842602ff5e89cbfd62e5)
(k 7 13 0x474f51dea730c72c942bdca28ce55ec2447509399fe14ae93c5863d4ff4247fa128d1feb10e9538b931cff50c74a60e55abd4ff0e70914a7a9fa9c9e2c3358f51caff072adcb57a8bf7f90f0b274ce5726917e7a8f14e57284a347fac4a79fe24abf29ce71d1d21427778b0eb68b)))
(br 93
(k 6 13 0x3bc61bc40e28d28445ac572554a1528a1294bd78846c85ea2e4b1295d3291ca78c44435d27ac142bc9b8682534561a04f150909142c33d51ef9)
(br 77
(k 6 12 0x72ac40f529642a1434e9418bd142ef1eb2156ca4172e963a1a3d6423fdcb0521a72c4486830ce55e1d4910fa30abd7a0911d47d619ff3928a7fbc56239552f9)
(k 7 12 0x2dc639caaf0ef15ee9948e58889d2c60a15f273c5f28315e61955285ea3d4b930e0a424f50939cb0c54a422853a4be1aaf7c8f9889114a5057fd6c48a520bd43672b12460a4169e4a5113e6123bc9cc8505242f97a90512229672e9090a95068ba22f11215a8869e28358be58627a82c5c7c9cb1120a588b13a90672c55fe8b)))))))
(br 119
(br 136
(br 127
(k 5 7 0xbf12e9f87b93a72b109b589315f9092d5179ec6c5e83da4572424995685fa647d45d622ad6b4b)
(br 132
(k 7 10 0x14625a892b51e2e4ad3dc9c4d89ba39764955a15b2972cbc5551d478ab9289797f3114b3d8b8e911e2ed2f2f0c7569ec9f8fcec3945c91d1cd5a2fd6b559b8bb396622ec216af1d9ec6c5e8a55a91d4bd722d4bf4c8792fc9dc7d5a18ead0ba2949bb2ae5d32b)
(k 6 11 0x2bb2f08b20e2eb10206aa52a9cb5978a71171758ae41724bd4a29562a7265fa14e5dc6df33112b17e2fe7695c95f3270b55c849e4ab12d5f31d)))
(br 126
(k 7 9 0x1ea7fafcb309948ab47295a236e548c9793f1759878c5d76a51e23c62e2ed02262bb1d281948bb52ae446e462772309153c6c4d453788bb8cc5d4a46d3315b2308b2f8bb22e9e29433cd677175c894b95191469184da5e671513643c6c4592e55c5dfeb1)
(br 127
(k 7 11 0x2444dac431d160be8eb1d362ac9b91898af498b1c438fab116319a5a8c2c4bf7ca124f4122ed262f963a8c51ac6722c445e62bf1362d51f3d8e8bd2c45897f1d17a28d6a5fc25ca2128ea44a124e8bac55b1b)
(br 132
(br 141
(k 6 10 0x142a5265cb4d0b92fd0a5d859936a572846c84a156ca448426e2a5da8526166e92845dc854b1d0a1245665e96a2f521568ad11f275dbb43b5665d97a2ed6af9)
(k 7 11 0x52c2844553e49d2272acec22f49f4ae629913b598c74a54247463bb48f936498a14694b2990ab44c532528a55087ba863a242b516a5da85f32505cd354a10a5dcec2ecb952c84ac9322e8bb4992b52a863a26cbb24248ab452e2e5da95dae9))
(k 6 11 0x49d319284aa1636f902a4bd2c63b33063c75472305f9e290aa410a75639daa12c63b1b4d824cbf42c749a976266758eba5730d)))))
(br 123
(br 149
(k 7 11 0x10f0c78e9f228653091672f063bb5ea80850c7426d672f84ab42cc8131d421da4c93ab37a84194f45acd4a21b29475050b1868b12a60a92afc4e90623a2c60b4f45acd72b7063957178e82c61b1d4d94a494948aca163b0d5c8b72b43aae4598c756bb428a810693f9224090aed2431d59a9612e9)
(br 95
(k 6 10 0xb3569cc4597a7ca1aff21ab93d4ad89f475361cc51a6e46426961f3090f12c63b0d9dc949985cd2e2e1fe8b26e46fd1178ea124750f153234d854c7572e9)
(br 89
(k 6 8 0x1ea98a3b191f25263b091054745bbe613271275b8b74745baae9f170f549d5642484a8d364043f5254dc266e1eb0f24b0507318e9b4d64b1d1d27e92751890a929b97c26b723)
(k 7 9 0x86cbc415294be321055c9d61a1dc8690d5ca2c868e958aa486af4436724364a1530d74b1e3b331f22f6324061a16b4b1fe8b10d5caac5a98e45cee3a48c4f89963cbc639215e858c761a87c9443d0d58bf44248f5e891c2484bb484a031d63ab53737))))
(br 127
(br 95
(k 7 12 0x10d26222f1d78af4f90d23e4c223a7ccc4e24150d425022a602e511d5e83a96b371374053122d6b3b7c89b26213a58a2c9b9b8b115a7b8fd2c45c8b58cedcb11162869177c81a66711098d2e22ad10d4c5164d89b9991fa5ac5cafd0519014c96f535e8549454c56b017c858a0216ab798d4c3090a54a8e2a49d5b9ddca2a6a7cc62f1b)
(br 143
(k 6 9 0xad3d428e762126ba5b94a58ab1ed2a1cab7588bd394a58d6c751ce48b93b0f61ed5b4b72c448698e276af132b72963dab42dd174194b3bac5cafd077131a9a3d7a2b58e28c4f5055b87761a3dcb1b)
(k 7 10 0xb112e16c8697d8ea322a86ccc12372ac61afd0b1728f917a58b94ee0f93966280d2d0563c6c4745e9f33b9e85e9fb154651d0b57c852b0cb52acad72c4696162e50388eae5589232328ed2d7aa3086b9562fd186998b17c861a66b172c453737)))
(br 122
(k 6 8 0x5f9672f04ec844e642c7768bf0e64db1c63ace5ead1ca2e5661caa71dab32fe761672f41656b71314e972fd)
(br 124
(k 6 11 0xb716a6396e8dcc47e884937318dacc8890d136adcc636bf17e599314d5361365f9662d497acd0b3b888b17e96e1132f484b32429b0e654afe37371098d884cbc84c6d322bd6f2b)
(br 118
(k 6 10 0x5f8b795c9c31e7608595a9cbf0879d89b95ace5e4dc61a6e63cae2218e9b10d42a9c8290eb38d8bb21463ab446d3759a95d309)
(k 7 10 0xbf4ad2341482c6c30d7f1108d91b48d36a508dafd86237234dac6624444c6364189ec6d664c536a58484c65ea7098cbd4a07397a9612b310d4c54e59936b19dbf458a2e1cab12e42cd62a514a63853a95cb3194846dcb11808bb0a52e53d12258ce5072b18e45d7229cbf26d631d059cf52b5cc260ae9))))))))
(br 141
(br 119
(br 81
(br 142
(br 127
(k 7 13 0x253554e4448b12dcfa458675a9da918ed2d5563c5115fd0c5e97e2dd421d34f58d2448ce9538d731cb74d8b7152a75fcc42c4f1938b18388b162cd5386b17e449565917e4dcc56e22289132889e2b52c5af3d)
(k 7 13 0x1374dc443a9624c84c8fa53d3c2656a896b84caf4b1132bf1ee6f0a9639af23133110fa509621f4bf4cadced4dc3492a727c89cbe5da31c5ba6ccd50847b34b72942464e9cc8d6252437ce4a568842a9cb526ca590c1c4bd5f53e6619a90d567e20e2856ebba2868cbe92485113467a2949b35c296aa9e9cc9ec9c889a31527a24eaa50b366f09))
(br 124
(k 7 11 0xbd2229116ebb25e1a3499a96588c9c26a912b54e1352f94e55cc737d8c1bd77459983796ebb242a9c1d6acd2964943999b55568b716acd20e5ba6ca498e83a45770911283876af4b120eb53a8bd1074dac4bf4894916a76d0d1f16a2aa124d539488b166d555aff)
(br 127
(k 7 10 0xbd0bd8aa12e5142ad1da5ab5c35e524c884ab6222b4b7769ec98a32849191cb09a68b77687e9e3333b66a3c4ad0b798b94529cad794a3410e758a8a4a7298c546ba7319b28b51ae4899aa79a853ab49a8a49f5338ab5c21d4ee5948bd272e54d622b1)
(k 7 11 0xa5334d704cb5e1a4c5fb2f24e5299a6ba347ea4e3f50d6685499a22b49534fb0d6bac42c290a62d786a0e16ebb35e12ed02c55a5db360e125528b10de8166aec52b945293216e812d956d77e921344a10cd2958e26d6e4ce0ebb0e65697a52932e526639532d784ca43a97a529624c84ca464e4bc4e4fab16b84ccf4396629ecbe1311))))
(br 89
(br 132
(k 7 12 0x5d9574dd233d3a52129aa2a7a4c6a7170995f86bd8435d3331a58649ae72a667a1ee432929652e9a9e8554d742a2b3d3d93db2c4452945648d70e642ad2b2b2452932e59486bc543fd2cbb76872cc48a9773d88cbc21d2f132bf4889bd544897e90c955af91497499a908ab127212467a264915f85082fce77148ba42147388cf456828992a12949342c866f1d)
(br 124
(k 6 9 0x1317ea225247bc74ca494ed5687d49493a64a2c5d7e911ee489925d8c710af78ea6c5a9925d929192a77e8214b7459274f2fc49ab62ecd)
(br 126
(k 7 11 0x266628bcd448897a4632c90b912acd0e937a9576295ca2749506715d020f2e978a9478845d2e62996b824a6566a0593290912e4d73d8d70d79ec5c244b6a72626ba665f110e52329153845c653127a2ee631117672ca69e4c42ed4a2ecad66ca64a1925d95aa52e445b362eb1)
(k 7 10 0x888c92edda3b4bb5c88bb259a1d4850c945850d3d2647b341f48b5b9ee2c4e92bef7929213a4f776a6e3a2ac76a3aa909cba5da9d0e6458f62769ad84216634f32a54444fa48e4a25474a74a976a6c4d52f292989e4e645a65af0d))))
(br 93
(br 73
(k 6 10 0xcd19ab709b84b1c8ec1c3a6523a63a284cd0a52863a88ba6124721a7c98e8b9bc4264231dd2ab0b92b62e4760ebf)
(k 7 12 0x529aeab14a238a522eb935d561dc7f14a1f34b5095a55c9c2c4e955b5c86822485668f2b784a6ea66307cadd3616253129474b16b95f5ba6cde26d7f3311117ef9488953a51e1af290b983bb483c745fbe5523a4ad2dc426228bbf4254e976a528ec1d4a14a6494b76c1c768ded70799ea5e2964232486a131d3e59ab74d8d1123090b7849af210f910a56c5d22bf14a6bba47c94a444ed6ba555673))
(br 57
(k 7 12 0x192991ae648d1205cab716a648d73243463ab55bc24729ae424d764bf4444f9569ae07b53a2f114348bbe592950d776a3a2351d10d16f558ea4e1215b097cc842e61af7129a49e229d173dc9dc263ae91f21fe84ca44253b117291115548be55a1fa9113153a2e4c5f2ff0f94e95548c25922142161a84ae442622424f948ab4928918baa45bb463abf)
(k 7 12 0xb13a4c717226276a464e6bbdc3d8a52e445dd2ff3f8a51113b4b78e9fab922a428e92fde2394c918d4e5b98eff05f749fad745d0c152e98e9726b8588c774cec48c9d317e8a72d431dd25fa34152c774c743b94e3fac5fe7bc8c5b8b92de42474e5244468858eae57e14eb97482e62ebf252889fe2e62e4dc5cc5e3ae93f8a52121a5fe8eba58e23ab91f28ea6dee93)))))
(br 123
(br 89
(br 142
(br 77
(k 5 9 0x1ca930fb0510d16298d26be2c52b16e1d49949c36a243e6b2520286b7c9b842a8442aa61aed)
(k 7 14 0x21a7d2d4a392695a1b2521aed14adf0499333787850b34d786cd42ad4252925052a14ad2fcfe55c5c80b7d221ed322ac5a57e394d4c92951f2708b2155622c854c84adbe215da9124cc61da64a2c98a6457a4e5243448c15014783b4df9ba4a7726290a033d53c42cad4aa908b264989da4f4bf2b64a8fad866a4c8b9585088b95c145cc369eb7))
(br 107
(k 6 8 0x49426b6392899495fb290d23f4f61fb494a4528f7393e921122509ec4e946b192c144665e4be420ff3d466a61ee6a1424e94acb052d0e4285829394c44ec65512da98cd497aa61aed)
(br 102
(k 7 10 0x7ecd44ad4380a6a1279ea8b016490d3f5631724a162ad325fb2925221a7b9c89b2de565250d2732b3e8b14e5018b8509ec87a56b122e9a8b1a4a464a4653924a8ca45016fc144ae0a7e8fd25648c14fa4b42de57395142a5265bcc62e41440a8e9a9314ec34429394b52a82a8b016f88f4d45692d80aa56af9)
(k 7 11 0x3b42429ca92859587ed253948c144e4df829257c95a14b053e602202992028cd2c76a2e9aa333964939162915cd143f443e6b25588e5948569cab729e10ad137e5e937c9da246b13b572404fd4d4395fb293b4a99625b90154a6b1752cc4808fd4062e324e59492b2567b4944893d516031713548b7c479191a522d1828ad4052b3243d905157458b932415356f939256814d547929474d48168a45f327))))
(br 101
(br 81
(k 6 10 0x5aa049996a3fdf2950ae3f8a53fcdea9122d1048aa5624342855ef97691d3e4ff5a8af6898c869f2688ff192529ff395897e4287ca44d73fc1c56b1d78882a944d90152c74d73fd528b)
(br 73
(k 7 10 0xed15af9116153018b91798a94414ed958ed414809fa829a498a028d8b8ad4c47d294948ed2b662691354a55a8d68868ab4b526aa10b596c045486fd9535568f15acc5f2ff16e4a55a5a94a2d450ca48f08f5aa95531d)
(br 57
(k 7 9 0xdf3b4d10a5989ae3b4a58e9fe771fe8e8a51f2ff4756e2646baa4a515252b255e1f3314ec7c90f9abfd1d58a2c0a58ecc6b60ff5494a58a3c82a0287abe871721a8c9a21522a516405a2ff5f84c5f268bfc90901549a21f48f72a956e4c474a62a513276b5d5614b1d286ad21ac910d76b5d5f53)
(k 7 11 0x1aeab13b529ae8b0b11ae8eaa4ee4753b45a6c12a4691d549dc325528b5785591d54cac8b4d94c7c876a0a8ba94ff136f95b8a526cd7588404c9a29fe8b162d145d5e2451d35c475017f9aeb505aaa5fe23a8f52adc529aeab08d8e91d3a8a16491734483be5226babea663))))
(br 81
(br 99
(k 7 11 0x2464766e9b25226e9b8ec1c16e3e48d30d1446a945bc760e1c4869f44c9da7523a3e4fa809293b47fbe6868523a529054750d3e4fa414f9808ff242ed3e686614dce48e89294b1d8388ca02ff1f3312469bc7536a9)
(k 7 11 0xd11ca394f934522bf0954c96a35b5c4766e23a4757b374d83e5da245a3271ca76c760e152ed05326e4ab121ab56b98c4754a7f8e5272235e2af1531d83901474a1b94808a7bfd1a3fdf25263abd0ff9c898be5225bcf12a63a72ac53609b54c74429e21934354bfd7e434850aea91e247552b511d4291d7888d11b1d54afdae8b))
(br 107
(k 6 10 0x26a771324a56a16a5c8b52e5530d76d4c4b6562a44d885131545168f54c761a4a5fb331522d5cb23)
(k 7 11 0x334af0f146bfc5798c19d4f6685099aad3a5fe930b92c60a0a966c363a7ca3c909ca4761a2c5f224e9e2342952949d3d8e23b0d4b48ea52a9252828a92163a7c886c764a14a94c7532475da9395a6c7491e3a5264353223a7ca4d23928e54144c5ca3a656ff23b0d998e913a4295331046dce62731d223e629110d82ae4489357893d8091d234f998b362ebf)))))
(br 127
(br 97
(br 114
(k 7 10 0x294b11d2ab47c5888ea5956294b128e3e8f14623d5628c98a7a8f9a84a91e52ceea57eb5c28d3a3a4f993874b1ca343d1a10f529f258cc5faa70714583a51ab15588553871116fd4e8a711ad751afc10aa52c4ee53911294529e4a1a8d053a58e1d250d627f2023aa8c2153952a2dae9b)
(br 124
(k 6 10 0xcb16a8f26c2bd964da5452caba1a3e4b437ce60ea32966594e4da3e1dca71be9b9588b26c969be0eb123e28e0e16307478953f54ecd1435193128b2714658cd4e243c96a6a98a45fa41d36bf)
(br 116
(k 7 11 0xd71fcdf0d73f916b12bcab11d3f54a4a9494e4958288e95b48b2c23ab145afc296775597f2b055a96a105b78a96a545b5e6b170af13550aae562be0e10a2e31d415353aae53621482a6aa123a2648d2466acd53b1c14645c1c8f29cbf33853abc1c6a6a30fe63a6c4797e4da2e0229c9b0714d9fc16d4a8b6b835d1637d1ea511d4d57ea31ae51898a5a9ab5cfe63a6ceabd)
(k 7 10 0x9596241d9a5353522d7e29c47ac426e0ea3098a6aa338936bf5e91d2562049953cd432c4ca9e6b3d17a94a3a2644ca766abf68bc44d97a6889326ca7958a73467a2564adaf290ea1a2cb23d23194a88f29c9b1314db1d4613983a568fb1c35c51a3c9b48af495b460aed))))
(br 81
(br 124
(k 6 9 0x76ab45b98e9b29c4394ecb16e54d4e93afc2d5964b52724f315fc049a8b70c6b531c9ab351219aa598c53b1d5a13d7f1f2124e5da091aa9558ebb509a588f5544ce5a4cced9cdd4de252b54257f07)
(br 114
(k 7 12 0x1568b0aeb5058a1cb7071404e92bb1e9e9b20223aa92dcfd988c7a1a9c1f552a384687b205528b53847516a9cc56ebf0a717eb7a998f1f2022528eaa54e508a5284994d94b1cca95a95316a235528b5f85b264b558b5c829154151d23aa11338a8998eac6920b58ea8429c1c68a52a2e0a22e3ab19c89911abd416024ec5e9928ecf61307)
(br 99
(k 6 9 0x152e99abb43b4bd1da8eaa5d34f13933482a3aa97493509aa351d76c8e86a71da2a48d5386ba9c7c828912863a273054748ca3a0d6919cbb6a707)
(k 7 10 0x11f2d474a9c2fe662951d5ab5c8f9aeed1361db435388cbb5af3f14e4551a26ca75891f9a883a6c475311f602a723a48afea616e47898b254e465318f838ce49cc660f537688f0a9d3d0e9b13f2da9c31901475164e51d406a70711a4da6a15ca7a9afdd2bd))))
(br 101
(k 7 12 0x37c55926ed11a4c902588d75a8e96f874b7e56a905b9033d41498a55da26a4060aa908b1ce86af05f89555d0ce6b174c5c2bdda3b4d2468ad1da88a52692352a127171da3b55a8d26a2b5db534767a8284cc757e58b445b89541d1f578b7a18b51314dab483a542dd5a873989890ead0ee838f2262ad4050eb549854e3e3451754e6273588930b596a6a1522d56f430a95ad4d17989cd7ef9)
(br 124
(k 6 7 0x1dc9583b9ce3e45c39a9e86b108d23e8608daaa9e5623c6395a771013b9ce3ecd0b74991f0a72dd17a1cc4e6bf)
(br 114
(k 7 11 0x1262c4e731074b1d374f08b5888d8087714d46c5c0d29348c5b9ceb68b98afc5888e91abf2c48ec8e6280b5c8e92a23a8b5f87f45c53a2d622550580839b5c45a9c6b8b11cd1d8bafc53b1dd34308b2985ba1482aa66631cb70b782a348297e74c75272b)
(br 149
(k 6 9 0x851ec3b58e9b11a6ba2c6f9d20da789ed651d31d7698c2fc6fac5e21353bc5c54b5c4db1dd33320a29c5fc5de2078a366b1719a4db1dd293)
(k 7 12 0x23e5f99c8e9dc1dd625a9dad7033a3e862d4ed2868b6bcfc9f92a829625fb4453a3e5244c91d7691d6fd0c8c91a8ea02a4a6a475494d686a726b1f74b1c4d5d21529aba57e163232b68b1311fb3dada9e736b8bf2c5010ce4758e2548b6b8a91ae1c63a8b5fba68717)))))))
(br 111
(br 124
(br 97
(k 7 10 0x11647ac449acc76aaca7a56255212c5059b9052c453d26b312a58b2e867f26e3ba573508914305334b0a0eb14789d2548f2027b12247b350559c9c82850d0b2118e9ba0f055089d26e9118eab6693726e8789137c1d629b)
(br 89
(br 102
(k 6 10 0x11f28f2b0f61ed2a2b51e4ad232709123ecaa2893a18771232b2b66a711264acce204774ae02568a7c1522a915253c652b5264acad4eadc1bc3b9d4919b8750eaad0ea98a02916396e9b)
(k 7 11 0x1554bd0513a4c9cc26a959394749d6247555203454d65e2869bc74329a32782a441d497a46760afc755b2126b2f414ee4c4a79359bcbc5095b210938ec158e21424297cc4484d31d42ab56e9b26a4052a127452d448cd4a2a565e26ea2a56421274f0ea48cde0aaf))
(k 7 11 0x8f91e2b47324e0e9123e83abca58b79585b91c98c3e8650c84c3d4b83a6c4154e2c44794f054895e29c428c982adc23b3782b1d36064d0cca49e9e0c72756a3c20256a56855b90146a9c53d6e21b4f63849d5449cfd2b04f49b1e6e9b66aac0f2952154e0654aca3ab50731ac4568a98283ea9d0758a6e3a2ec498aa9e48724d36ad848ab116469228487da298c3266e41545469379a9cd5ecb)))
(br 120
(k 7 12 0x2ecb33b459c442c4a559a0283cec97852acc9b878b380cc415268abd9659c9c658a9162909d2a5137589d24d67a68a449ba6d66137210e9a18cb49aa45a94ad10854c96a484aaba54ab38085395e4dc844d97a2ac9b5cba61b1d1662cd17808509372117ae9868bd45e0ec3)
(br 118
(k 7 10 0x18ee914e4dc8495aec8b8a186b2c508e9478a56590d26ec74db0c8b8992449b9784dab4a1296424bd4726d1974acc1872b45e7a23b0d15e52942c374c1c285762f4a9648b3488af2ec50a2ecb9391731cbd1368cace120879c49aa458eb309563a42a51762ee1a1dd66a112223d4a59af58705)
(k 7 10 0x9b2aaafa96431d0b111a5da84bd29652294868a590a6e3ac31664c893126b3569520a7afc844da4e2ca42b31761bc7759aa54a166950aac9c9b59a96230123a63884c7d075d92708d57c345855357c5d96404910bb4054a1a447ac49a9ed2327119409425297b09052aa52226d631d5985dc34808ea48acc59a0e4db1c8bac4255358ba948391e59af58705))))
(br 131
(br 97
(br 124
(k 6 9 0xed9ca6ea312a47ac4bf26e8e86f668a2a726f828a35fc9c58896a0a913789587896a457efd07511e915886690b1d0cda39da7506f13e8e76a4546485053358e2c43890aa143d769b)
(k 7 13 0x58c34d121abd121a69fb1717a688a535e432904daec3aa8c468bb4da2d7a8b9174ac5292191aec4a94ad794848646162bf35ca54692314b214da2c4d932484a146b1c137234589ca6cea4854abd8e8295171708b17723588752ed430d037c9d42c722e2c4920a59cc0516bd82ba41233982939749053a4a35e90568813653a46730509c9c536e99591d48c286a29cc14a2a725c8bb50ba61aed))
(br 81
(br 124
(k 7 10 0x26cfd0b79ca974524a3ea8a49492bb5232715293a4a19446d1da20c9a5b1dda11250adc6894327578852bf250e21c4a1a5bb5371d2764166e15a45aa440516b75a855536a89fa6f99b345689badd0a5da4e3b52722e96214b5085908b540d559b09)
(k 7 11 0x1a2a50cd86ac493af4669af2917a2941bd5e52af45788166b1e5215ec71af0d8290d242a909b4592184af42a4de1529126e46c78eba4809ae28b651768d84a0a24258d3c48943098eb949c95a23a9b64824a8a9518e9ae76a9489392b4c90ae4d91e915e87f2944ee32829398ea45a2192af0c75d993090a991b5c15271a88d19cc761aed))
(br 101
(k 7 10 0x1fb0935cc91014854a64c8d054741af0d5882dab590b5e52f122e2be1a2bd1d415a2ed0e618c809ce8a26caf0b13184894b3eac4bfa99cc8297e938e89d9cc569429312624d5a1029b50c842d4ad49afe12f9)
(k 7 10 0x35c8090946963234151d16223448e9ab18b88b8a590b5c2d6428bb3652f110d5892125690cce5282849b1c26c52aa6468b121498e591a4f098eba42a4a17491d49cd726c84a3a9395824d6e4e51da1d2e2eed0bf4592a2a4ad4893b4d8475da9126c5ab368699850a4226e0b1d243092fd26f9))))
(br 120
(k 7 9 0x2a47b12a52a4ae921a4d94254adc5796e4a490c75522556a1dc39a9c4ae6648e4a9b58b2c8b85293721132bf45b0c4c9622c62e2629945e6a30c98c5c9aa6325948b514ac345e2215252a2c589869b1622a5d25fa663a4f495152508694e87b4a94d52c85dab3)
(k 7 10 0x5ba14732a488acc52932c31055b97e445664151120a88a9c9e91141536a561bf48296217b095d852bf45464a8b8fd17b5184c1566e91365089b12195a861227a4365e8704da167ae91362869b4296e4ad350bb95cbc9a93650cda57d4cf7055992b12b4850d4da1586ed)))))))
(br 101
(br 123
(br 149
(br 89
(k 7 10 0x2dd2726493a742acf18e91d19276c652784a441fe4e0b14ec168a274990b14ec165278bd484a4e122459944187742aae3aa51224e84ac3450a74ea2a48b212879ed3213a7713a8352abc496521335d26ab513a24c8b54c944ebb61a1629d284939f41c53a50a2c4853a50bb60a4a44ec648ec9e12d7)
(br 73
(k 7 9 0x1db197a8346329d5288e9fd1914aa97fad4153296b9094e90f464f92a48cb45fead12e4e89d4d894a04206529d7a84ea2c5abe4a921a8cb45feb71192a5fe4747fa2e84be5221532923486be454c753619c976b88ba3ae50778eaa54aab)
(br 65
(br 127
(k 7 10 0x4d45790152d353916a3455e5b9f42956e254b0a9ad1b9cc445ec29ca8426495938f94a5054289aabcb56f8ab2742fcd23ead69a1be68abe730d1175894a2c52ae90ae9e335688af16e8b8b89515e5a96252a2c4d9225295ed18c8b12d4b70b168abe1b43)
(k 7 10 0x2dc8ba0ab11ea52ad47a92252d4c768af1ea528fab182a745b8ad2ddea1a240add4a116b7142a1ab415d163453ab14d8e90f63456246a755f2916a58887be55ef10992856e142b72c5362c47c8c92c48d24a844a51a45d629519245c9aab2d11f56246a755f0d1174894a3e662046b94f957c5d0950857c5d097489d1fc93a6a16a6fd66c694abe1aab))
(k 7 10 0x15a5494a6ba5c1528b1ee521ee1aaf1358687b9497e14a4690f3dca55a4a51d4148e9af0d58a6c12b191aea9378912bcf621a7b4daac4a4548a945cdd5e2b4b12527cc3d3615a9b10590abc5696a54b5d2e1d21ed42af21286a6c26c7786b5d56530a11fe9d2956e0ff2735d564242a61a8ba348ba12910df86a2e95142194de8b5785297e8b21e3d8ff45abc3fe1e3b4ff5fa6e8663))))
(br 153
(br 139
(k 6 10 0x2dc4c5925b95a7315a5891955a449e8b72a6624c4e9212939928e87358a3e32a527a8c9191627709d2c506d186abc25c39a4d5a1f543578409228f4c5562bc39a2cab24e22d928ea3d62f5)
(br 69
(k 6 10 0x15e649af0d14a5493935e0e35e1e59d311525ab5e1a16b0d84ca484864abcb17ac144355e435ae2de12f92424a50572854c95377c91926cbf136324936baa61b1d)
(br 59
(k 7 12 0x15e2d5af0d20e23272b5e1e848578695b531548a95a8b504a9cd56a958b5e1b2914a5495e58c148795e43c4953154c35ae2b4fd84be42c536a8a6a2d5ca4a4f111f05548b511a2355e4b91e51d3649aa61b1d)
(k 7 12 0x3444b835e3286aa55e4651d519bc5a952931fa8c96e2464e6b8f934468c355e83232868a9344ab588e52429523286aa486b455e394f94756e730d78690935c2bcd786a5487a3235e1aa927287b44878d74c61ae59490d2a4d10af93b960a1370d1322ad4ae58e81cd6f0908ea45624750956a6c84a3a3251d86abc10d9aac53612b0d57854c34fd55b5df24f))))
(br 161
(br 139
(br 87
(k 6 8 0x7fc3c971622648d808d108da2c052e879cc82a42948689fea54a4d21cc86a525f4687ea5231a540ea9d254a59cb456283)
(k 7 11 0x2c4878569cd2e24e2b423adce7532349d905938e6b141a944e85aa049d498431ca2d6034b47894a0d2e17f5323487ac516262949535293ab7099326a6b3252ad19287ac4e6f52965f864aa4b1398b72c50f07ccc61e153316493548afd160ad76a52690a93455a8d3e5262b47cad43988b469f2b713a488e645ac506ff))
(k 7 11 0xd73d42fcafa98d159c9c345538286ba02b39783993924516d17fc645155e1a3053b64e3245a96222d93190b54182755e5a962836897f277fc341172115ed17a8d77c8b521a2d5f23445a963358ca2dff0f))
(br 139
(k 7 9 0x2c4ad2acaf14a72aa4568f564a3a728990a98ea9602b721a3a50d96bf446886ac51d5b892ac5fa4050d15e7a845c054ab721a4365afda9a0c2b51a7e890a62691daff1a27ea5e46bd51d5b87cbfc8ea955293)
(k 7 10 0x12115e326124a56a2bda30d086ad5ca24c7354c748ea1216e99868e5434b1474495faf920e2d4713f61b53419071930d1f30f0a554c75264f0a97ca42152f91af291aeff868734a45494252b94589530d8e9291294756e1f4a95aa4e1e8b)))))
(br 127
(br 149
(br 111
(k 6 9 0xf92d47c8f931abcc31a22b5f33d11921ef95686f2328899d5611741be55e4c48cbb48ba1ef94458695246136f927278a1e8b61ac45289526c9ba2e8b588a923288a555ee9)
(k 7 11 0x3a55d2a44a96274bc43e5862325ba0e2e84919444c3345e34b0b116305444d1418d109d31adcab1052c5a28330cff2729a829622bc42b0cb14a90568895222b52fcc32c5e22dc58d514a916a70b52156e832129314e255425a89b0f14e5ae7f58b0df21054e94ab714a45d2aaf14a82aa420b1741ac5d30f))
(br 145
(k 7 12 0x6ba8cb51461dd5ea72028ea1e8b1398c8e98eb7c418c32c5be27295578c9404509921faa5618b093d50ee2fd32562df0b14049acc5ea2c5d30f45c5c51a2a28e4e0b151c9c58c3dd2193053a5bf0d05b16e8326c2c4a72ddea8b87876c547a91976a3b4b1da49e3b3d0957a9fb0522a94ac55e1a48d47446a3b3d4144755e45ac5bed1)
(br 161
(br 139
(k 7 10 0xf92752629c9d39c3c0ad2d61e674991e11a831628f272934eb7ca59375888e9f2b714ac326a98afc9ea324d5eab187a2c2348090568a2452cab9ca1e953987aa734b23a4d5eb0f45852ba4b12dcd10c64688d33a5506af)
(k 7 11 0x22c53abc2c5170f21edf15e30cbf9388ea9c8b8782bc9d8c97f27768a341457ba5bf0d23a8f858c75be1ea2d4f12a57e8b0df5686fa6d625496a1eab12fd172d87be426494a55da7e91f475e216e5598cc30873195359d06af27a82a3a1eb1db3905a99ce4e20a58c551920a58c75be1199a9f22fe3a6387848a3b37162df23216e15e6e53ac41cd4ebf8ec3d16d1))
(k 7 12 0x1170c98ba5474aa42034b2fcb1a9ac6d107ca4e2f0f1f21f2ad2c5a23e51749b7c3e48ca3ed10f968ab4c9a98ed11b1712a8bbe4a98f98bb4506af1f286874c3cc9948c922edfa983454ab743d0616e5fc3d268b22a22cdf8c84652776d4c49dda8d116b186837d37110fda5c7df2a3))))
(br 131
(br 153
(br 124
(k 7 11 0x22c5684f4c9cc39916d70ad264e6af28a514e63c50d6baa435d5a252889f494b5d0d5892135c484e6af468578ad264e70915a58b5d6e514a2c344352987b5d535128a5161a8482549141ac58628c56a55aefd)
(k 7 11 0x162af30c82b450d24628d176492782b94909fa2c62e544556432782858c5caa9af2108393b4652f51765f8c335d274a9198b8a3116b7212bb027e4e9588942af09d27c9b848b561afe1a435192dc3989f4ad0d41c9da2ed0909a3297a888c34949dad161888a5e1471158c348889b20c9558c85aef1))
(br 145
(k 7 11 0xaf08b58b0e2e176812a23261268a75ca324b186bf4969171be5dc36121aea32ec2bcbb3ea54a2a7c246a64a6ce869762ce9d4355ed193bb411b21519216f9761a2bb5b8df394d17e890b942753e0c6af28ea627c2ee52a3b3b464ef51255892a162d7548142b1a2abc2c68a5ab0c5ab5c58bd6423b4c304ed635187b5c878b56bc9c2bd3e5dd161a24eaf176579872912757bb5a2f1)
(br 149
(k 6 11 0x1e34b08eac5363c55edf20b2724ea98df136f93d4af94893bb53a26c4aabe1a11a7c8b188abde2831097c9ea788d71ae811af0d1aef15da4c7c9e2578ed12a3e5629b6fa4ec3)
(k 7 12 0xf11e3673948e9367e952f91763e4ed57c34689ca6f868bb47ebe4f157d4c1dad139457be68a17657be6523b44955ef978858a2c26d42bb0ed4a87324af158abe1a0d1768737c8f978abea683252869e225278be50d8791723a4d9527ebe5be931ea788a9c9c93a35da12a8c91a17e812564eed869ca47449696475296fa6c6baa44263e2b4b192bf5f2a3))))
(br 135
(br 107
(br 120
(k 7 11 0x4451d16b0d1325d84ccd495c456a950b5274959489588a3a4d4b74cacc4c84ad329524a5d949218eaa44d5364ccee4a429e43111322454e7acd52a1cc3f9253b9254dc8d522549924a1de469d59ac42dd0a9a93d4a899a5552137431363bccc61cad62f9)
(k 7 11 0x3a4f5061c85eb05093ace56223177e88ec84e50e6498b730d17177a8b30934bab490aa4b12222c4a990a0458aa211156a55fa2a44dac43954e8bab686737ccdc9591712a295d22ce76e57e8b32633316b4aa0a9a89aa84ad2a4aa72cadf3290a92c5d212aa91369d8c395ac5f30d))
(k 7 11 0x84a1b051319a8c38b93545e6e4c51794a1afd133266b19ba1a14358a6d294363a252ad8484aad49b936b161be42c566689318b850e6290be47cad44da6629ce6b122e908f95a82ba2d62c39bbd44756627cb322cf906559a5727588a1ac5362d44d566b17a89aa74b50a14583d66a9d59ac586f1))
(br 126
(k 7 10 0x5987358a74808e927a56ac676a515a4053d52c245288f2cd2958bd48f966244d621a9dbe5114a91112ad1828a57481de6f331373ea3f23116399574358abc4a911828e944474a45015284593b392323ba4562c3)
(k 7 11 0x589524ece44e95f27475090ab6195e2733549d4a54c042352757a12ed0b161841666af54be494a028a8b12b642415151625695f21388af275019a880a7a9089d82a0c5593a9f2028f9390528699ac632f5))))))
(br 97
(br 131
(br 149
(br 147
(k 6 8 0x222102a17c9dabb11120aed63a9c52a0a8882556adf2edf220c5a9ac1e4d6c72ec7899dda9f0838886f0a58e8958884a98ea182a0dd21ec6f12a7f8a1788319ec714ea0df2af)
(br 77
(k 7 11 0x3d532388b155dd2834dc789d2bf0b9768d77886bbc5323c4ed3e50b0f0afa475721b0f428f109e8328a7a8bd78a13232528687978c3ce2bb1768e8a18294a17a52c842965229622cd7890f1635e93a851727176840a8442af45449ca2b5f418bb21646b974b1c7688ea23210edafba572334e91e274c8488a554a25457cee244de87be562df)
(br 70
(k 7 11 0x20ae922aed2529bbc4768ed4a5e21ea94bc49cbb5170f14e5290529ca5455da285d22849099aa7295e2c70ff4a59a106cd455d24850d4552978abc4e52123b512428b9fe28aa194bc484a2e296527fa3ae909552bb516df0a52849f5c8a5638a5109409055ca85da48ced091bd54252ca5e2bb)
(k 6 8 0xc71da8eb7c87a66af1026392643d3e3d45ebc55ebb18e2bde23d4f9ab939247216f8f93c4ed41478afe663d478be49cbb61e8b))))
(br 145
(br 93
(k 7 10 0x2349b9489b5cc844a4b946b445e8a36894519427e4e84a8abd86bb428b21434514d6a3468bd4d9214344368abd38bc40b120506a514535906958b8b186bf42f43aa84102bda2a544da96421729b1729f116b108322ce24da861ae9)
(br 77
(k 6 7 0x2aa3a8fd4fc3478a4286c3c748e94aa1a1d448bb4f15ea8c4292108b52b343aa8de210a45af49c91d42ae5d2c7)
(k 7 12 0x43453b449f0e2254d17eabc579214353edf21a3b4f15e9273d449522f168868a050d1a2f14fa8c749216f957242df27227cb17485ed15e31938866d5ce9425394cc90b7ca2a66f110d21e9cb45da27290a94f512345788aaccc3365252ce5d37b4688304f53974a0c95529331d33937d631720ad113258c35fa8b)))
(br 77
(k 7 10 0x1c4bb17ea312944516f13a4888f582929445054184aa0aed3d61ec7125788c728c35dfe88a2c88aedd220a2e5d25fa2c74aeca376c34888bb35d3918f057a8952345daf4aaa951174c849489f35cbb1be2f58e83908389466f97687ac6a21632543dfaf9)
(k 7 12 0x29d8f0f1be22ad124ef9578a713a46abd8e830af31d065fd6c868bf35e2e20a832fe421e30d4844362a908f18bd0d1a44445d4ae9212ed8c8d10f1528acbc56228eb15fc5c0c638a0d62f97ea2c68a1a7c8912541faf53a52ab10f13a6528290d769f23c4e9414eda88ed18ef993a84252e93c6421e2fd8ba9506bb))))
(br 127
(br 149
(br 111
(k 7 10 0x7b1014aa3246abc284e21d2a53f8a52c4a146a2c45d4a11d5e12750be4bd9e87cc5c579170d1db1926a2be4f114a91912757be59a21b3509aa858eab17aaf13588a4e4e5274d62ea574a0c2e4b13b8953a487ac52e475112328ea22b9254474755cba58e9b)
(br 116
(k 7 10 0xd72789a95717338336327735e7e8b0534a93f45893a95ca234abb1a6e116b90ce459cab138a5c20a710ce8d111424e29b5c899234950cea155b1c1ecee49c0bac7a5a674d12e638a18b8a11ee4f6308b5897a11b3518f05509c506af)
(k 7 9 0x1ac5a8b5789ca6bd0c3c66a2bd2a5a845ac5ca711162558e9b0972ac7fa18638ceab9385fdac31e9625cc79996587d0d3685097998d78788329cbf938b117eb531de214e9512a82a745fad426d3a43d2724e9738ac5ca7b)))
(br 145
(k 6 9 0xd71ca63a6c43c4cabc8b6898e26c19d6251afdcafd14e3f850d4eab0e51cb4ba1a6d8e0b963a6cbf4586b1ae63aac8b027b95ae1023aaf58e9b51ba4df)
(br 77
(k 6 8 0x18ee935c51b950f1ca7e9bf1517a638b1728c76f86ba2c45c346b916e50a11d4e5a1b1dd31d10d286c7418f94884dcee8b26ea30a33a686c77288b28daf11)
(k 7 13 0x22ca735c072aae86ada9c345568f07b72afe4e2fd3504ba3cbf35d161aef955d0ce31108baad1edf08335d7a7285fb9453b1cf608d58afc38850c751ad745835e528e97f0d45c35e2e35e1a8fcd42fe1a1cb3d224bf8bd0d56e91174590d45d560671cd574322f5b538d14344e88ba2d62e55f87b2ac29cf6e58f81119ec5d4a8b1177497e51aadaefd))))
(br 135
(k 7 13 0x4a4b995bb4f9136918589ee56f11170e7352564dcbdea2564da04b32228b78a64136e552bf431e9631d761733d0ed63bd4949273361a4ebe4274a124e1fe6aa53cbc6560650f2669624aa049393719e6a9d7c8c77a88b2527ca22528990f69d27e6a79116274feb178cad664dc3b4f9a1b1c12a79529623c44abb4f94b8f5090a22a53c92aed63cad36df)
(k 7 10 0x15b1197e9f219deb4355a3c7a85dbd45dbf63e831664e509559e27a8951dc559768324a4f91f23eab9cacdfb2326a4d54a0975c942e908d9a96a1073552c05e229652cd515425ea2cc831fc3f95625a9541c9df32b))))
(br 93
(br 119
(br 149
(k 7 10 0xb71e3110c749893568c73e450ca64a4a4c70d75c98e9388850b1c5089116ea55598e23b3324d72ed1731174c2417278d8c5c9db2731894afe662af5f1431dae95cafd26142f9213291111d2ed5691d50b1c7a93652bc50707)
(br 131
(k 6 10 0x3247a9721d2b984bb44852d668c725a8f7a88f84be45889dd95da0a3336ab0959445ac65224251c24a298e94bd44b642cd7ca0c2050d0714f9264dae5da1029b11628e128d2c652bf)
(k 7 14 0x6badc969eab08f59498ead0c9294b193a2a35c469f2ad17266a7c40895335e2a51e28cac62efd051ad4748dea90f272ac5ae2c4e95c91d3245abe43c916b166c349ea425199a3e63e294a126c3451e334912947d4b97e8fa8c4a5422e5a24a642ad97886a8434b452913650921568d751be64a244a54a43455af97e92f10d50c75d309)))
(br 131
(br 145
(br 120
(k 7 12 0x16a9f3b474a9486ac413e54ac64a0e6710e6df4a88d13eb15c92b0b12dd071752cec4850d4589531c9f24286a2e668b886ac48ba964a116b75ab3426e1a2d5173b52a295252d4b191aed54b5c74a568b9213a4ed24286ac57223495a428ba948ba4286ac59a2a4485bea53b4143216fac44688d5b921434e2bd57d148b917509a245d2152820c957e96f171be5bc8562f5)
(br 116
(k 7 10 0x4f8b17e911146b196c34a2b945489b5b9fa2e4549371d90a2c868d77290d4865e3948b58ccc9085093eb986b7c2e58e5151d958a11424fae61aed075205725687289b639d48150840a6d7a242812e54a28463af4a52e53f09)
(k 7 11 0x17b0914a5793e58895868a52c44254ac7435cafd1250d7215881fa9558c5c0e25ba2d63210b749d62d194810aa590d0ca12429f0714fb4572f510940851b46525149f08b26d524fcac5153e56b45725152f2a4a527c52a54a323a56909518e29b63827ea333142579115453f270b52f54650c261aed)))
(br 153
(br 95
(k 6 8 0x1725695239562e9045d6562828b1484d194bd4a68b1948cd35c8692a9b88bc42e53e8b8b513eb986846ae5a213e46ae446b5d52ed)
(br 65
(br 124
(k 6 11 0x35c39abc63a5226cb522d9a12af14a5af4312212939a35ea2d59a6b95e4a54335d0d4dd442bccd868639489112266ab4a163c9c4a95a2bc9158840ca59afd)
(k 7 11 0xe9172579e3111ea57c1431e4eed057a54a593878a956e0f5909d329445054d9a42bda2958af8690d15a4db1e761a2f514af119a5c97a2f54ae994826d8ee9434e5888a126c5ca1aaf82d9435cf54a86899a90bd4509ae4854a66bc6523444a54a6b9ea57a55da3b468a42f582a349083ec35d2484d17a90d39426e1a90bc6222f457c34e51a2f5828295722ddaef10e2565297ebd62eb1))
(k 7 12 0x649cc46962f511e458b796bc45ca5672890b35e3111ca514b9748a8b1deb050b93d5a224e5635e2eed1098ba22424f5928a122e93a3e8a1423b55af515acd63890a6c952d490a4ad778be44144fbb5a23a45c95a528954f936ed63882a5eed256e994894a22791ae7aa2de214258ba457c142855e4ed723a4956ba12ed868f5334f12122559b0d21266ca5f30f)))
(br 73
(k 6 10 0x1213a50d20474ae4f1047af89b41b1c768f93c4e94190d35c76ae57f570548f656939424e2ed5c83a63aed3d58e1da7b0d77ca2235dda7178d2c928142549c5e2d776a130f)
(k 7 14 0x7c897ae497bc5db0f0f1a597e878f51724fc9c78abda24a47a936f96f87a8bf5cd8c5f97278a1ed709f5ca1b271e20e2b93c6965fa1e9b7698c1da444ed48b1cb9568b722e7684a5ead1424ed468c75bcec829f276c9d423a493bb474ae5293c54a434b92527ca22528df46bc55e3e48e9f3092228e8817cb7ca5a1e43ea29685c9fcc7b1bb53683))))
(br 135
(k 7 10 0x4d5ea7cb1c426463e4a10f15ea95071f23a7aa763f458bd64eb30c79d8f91da7ca0e4e213291da4c5f30d3c55321ab70a5445e27a8f5425dac74dcac10995c15d23a4fd1335696ef99484ae0ae93f57224d333b4fd099a6d7a4a95258ba61a1da5aa5454bf49288eaa666e922e548f92a48b99adde2d7)
(k 6 9 0x12a82962f511e3e47cbd43f5f2af4190915e8d0eeb10af4a962f120a468951dd62f591c7c7a9057e8f11eb434f852972fd09578bd562b327612a7a8917ca0e4e156f91663b89541bc55f2b))))
(br 89
(br 145
(br 123
(br 132
(k 7 12 0x23a9b0e6a317a215da26d4ae913756a5620a92d6c42cacaecdd372f256df1376f82e4d75b97c9c2465e26c39c95462f440a95d21029f25691275bf1907322c31e3a9bb381d5169b95adc122c98c93f928aea666220b5327e6efd)
(k 7 12 0x72a4aa51459cac4c914a264a564922334b9122ab4f8df28a7aa2c5664aab58c5c5b8d74c4f59583f572b11faf51d25bc751619b255642b4b7528e93f5623c5333116e5c8b778bd43c64b1d4dc3c5e8f54c96a1e2f568852b34f549c55a7e2e8ec04928b9245a23b4d11eaa2925588c78ea6c8ea2d463d44db444d91626e56b11631d5b8489ac7aa3a8b19a7a84fb351d9baadbf05))
(k 7 12 0xf11e29d5b96c425d2265ea3a529435da3a51d2c4ed265e29b24e2ac8b7e8ed3c44660af5276fd4f8f51165693e0e7453d52727256cec459576348bf5621fa7a8f14fcec789eb2b1310d152c75e2262b17e858bf43c47358addea8b87b7c444e90ea8e992b725f2711d458e93351d5b91d3265ec704ca7f1d15d4cb5d36a3869110ce465155bac4162b729e96a30e6978a72654727115a991197b1dfaef))
(br 123
(br 111
(k 7 11 0x419572725255b34af0ab52a6a7c8a513652aae3b010ed5093a4f9294741c53a4d4814abe59a20c45907594d55e172ed0cd9bbe4549331d4dc342e49126424557592dc16556a58e83293b472042ad0a4eaddf214aa5adc9b9489123aa513ab74643f95a4665e2463a94a6ddb09)
(br 91
(br 77
(k 6 9 0x103294151d0f94164a4a4f98487d76a7482a964259a7921a3e529878d14260a425052134b8ea1415c87ac65243df22134b2fe3a8b)
(k 7 11 0xa52e4ab1ec31dea529724151d0b15cc5cbe17255c5e4e8324a2c4f98b8f57692784838c25561f4ed19a3ec24f69d1293e463c750a9913a2b455a14c720a484a176a75ea0d32913a54bb4a7c1454c757210597a3a7cc5d25172414f94ec259a932127c90f426522a4a52c60a8e866c350919a2e55252c169e8b))
(k 7 11 0x4350f2124e4514b69ba161a10b0d4a4c787a6c4c61e43caf262d7869015463aa921a84a864351d45e4e3d51d0856ba3b0d253094d81f5af0d475532504e9eaed03fc944e9edae66ca61e1da9d31c8ca4eab8b863c7529085404934d91d8ccbe12ad0cd8689aa2d254263a24f2525292a4e8ca95358b9290a95c89d2148eaa5af0d2964350a978a58cc25dae9)))
(br 135
(k 7 10 0x1272dc93c5c5ba4f2542450dd22849d5b8a9ba44896a4350b2f84bb45b902f528621a852748b5b8b744612214814349aa75daf9252588459ee2211692c4458c5dd2f104ab1e22294b14d5ea27cb14a413aa8a7c3fac64f117889093a5c92163bd425e9b2aab2cedd3097684093a78cd45ba6c16e9b3cc244864e4d8d14ebd48689526e9f26e5ba6d024eb35f2df)
(k 6 8 0x58caf49c8e8af9a94b0111d26a3a63aa580bc42be968aa5a4764e84bd47a99a57909388cd2bd523d4cd5b84ed2c9f0f23d52a8313d4896966aae4ef9))))
(br 123
(k 7 11 0xad262fd3a4a337c3fc9b5689cbfc49542af26d6e3fdbe162475da6fbfc116a55bc25d32b2122362e549017293192880aa4e54c5fa40472bfc26ab17f93566c5c8e8854fc25d2bf0e98bbbc20aed51a4a146768853b5531d40442c25d2d7)
(br 119
(k 6 8 0x1d2b93f4ff1feb71fa5684e9cafd39c9c1faff4a88ebfdd2c714a7a8b71da8eb1dfe26492ac488ad5aea3)
(br 127
(br 88
(k 5 8 0x72ab4729a22733521a8fe248fa87718bbf445ca745946e9116df)
(k 7 11 0x68d0c22d7e66adc639ca68a1afd1ca63ba431c82b450d53b7c39466ca4345cb055b9374351f7e8e53c478a12c774872afc84b5cc7518b731c19a8363a9dbe21217ee594884b960ab718e689ca86bf4768e5848e543666424a763ba463841b1d4edfb2a346395a20a5fb4498909265422fda2e55b868a9dbe2666faa45bb941bf2b4194e284a94db1dd31d))
(k 5 7 0x3c4f50ad4693e3d4cd122b9122ad58bf47a9093d44abf484a363e83))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [103] [121, 115] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
