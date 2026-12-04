import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3`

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

def rootR109 : Nat := 0x2000000000000000000000020003000000000000000000000000000
def rootB109 : Nat := 0x800800000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([125] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([131, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 123
(br 136
(br 128
(br 102
(br 89
(k 6 9 0x27f170df23e4b371259f8f72313f82826d0243d044eb0d53a2c7c929314a8816290a1fa214754d9c2793268b2f)
(k 7 12 0xfeab0fe97a9caf063cc552578853543551b315397c4d87f559434bd4e5786391ea906aa1d8ead0fd6a91aa7282468fd6aaae622b4638b926cfe495be47aac49a5e15aab348c546856c94fd6aa9e7e6d1864c58e014d0f3f5351ec756831e7f330ff230a2a55c25ecbd4e48d5e7b086cbd86102c5549565e92f5689d97b2d28b2f0f656c8d5e97156549364943854396a47650c949cbc979ed5acf))
(br 112
(k 7 11 0x54b3c0af91a3e9d61839accab0df53a7592215730512a0659aa744bdc695618b328a16639cbe6aad64bf425cb311e29ea6719ec5392e59cbc32b0e6a29caf23e4abd09fa8d254b64613f9aa5a9d3d8ab09d5395a559473f4b92f52d3927e5165e9737d66c5)
(br 97
(k 7 12 0x12f046abe2e97cd497c944d62e2665e9512fa292f25f354e9231454ccbd2afd29e53d259ba4611a4d53b458fc1491897a448fa5f455992309cc3535515332f43d2ec508727d7209cd0d4b319fb3125d4ed523e25e5e112872bc9792f68a5e9ebd)
(br 92
(k 7 10 0x67a6cd32a433d4192af42f5368c8cb37e5ac509b34cf22cccf968c119634d1f3146c349ca5a27e11ed3aea728913ec19d9191a69d23e8505b4e669c7d828da2c14469a611b454967e1beab1369f60a4621a9b34c458fe254e652c7386a3662d5)
(k 7 11 0x4fa64751ce4f9442bf254c8ea7b246cf5681cca2ad6ab1c19ead2561a7e90d469aac112f2361a7e8c182847d052f5e88d0d13d92e59a7444982224b3196974e8c14abf43051a45c67a6e4a33c328f6730a22b8b6977eab68aaf)))))
(br 135
(br 146
(k 7 11 0x54cdc4dd2c5354b34d365c852cd3aeae5aa2a49f8c7a5a6d5b310859985757a9b3167e26cbd17ab913ed5a5c2426d6a23ce327e9b5e89f2ad8a1a6891ec24d5ec126e26c935c87355b3d5ae115b478ad678b1ace820f733a6831d5b3113624d5acf26e788872f51747ace96126ad061b1cda678f69b07b438fe47ace7ecd)
(br 152
(k 6 10 0x7b172cb042cea2e51b2d4a8ab2e56a2c6ab15ac738e6acd15d32d5a32c41b1cc3047d2d4f94a6eb34abf423c772acb533454b0d96157355693f15a69a3d72d5)
(br 158
(k 6 11 0xcb16d254f69785656a972bd96c30c14a84d566955e895344cb5a88930433a5cb338cab32d8b090f61aaad25ec512a5698a4192661b2d2e4fd1f32c10e8bcd4d28f1ed2f5989bab59ecd)
(k 7 10 0xed3544b6760cb4bcb69e156cb1567098737304a79fa96acedac512ab29fa0bd4b96a62d3e5a4dc42447b35674f9ab444296a3b52a629961672d5c8a5aa69fcd49988f1ee5a2cc7b18e4bb2c255668f9ad3d9a29ab52e45a98b2d0ab6283d91220d2f5356cd5c319))))
(br 100
(br 98
(k 7 10 0x1fc9c8952456654a1c5193e28c5193a7b53838d0a39a649521a9159d14368a72ae7a3f6464f567090a721c8fa7c7ba691f13e55a244e9573f15ab39a8ab28c559fc38cf659a7e9f13aa708fa469d53b7e7ae1)
(br 134
(k 6 9 0x17ca732c1268953846b04cf6593714b3acbd674514f8b8af9b8a2c5c98ca65ec30d523c7f4d46fa5f195383d9267120c63a559e15a47cd5371224acbd66cd)
(br 86
(k 6 10 0x4d44e4659cdfb4511e978af23cf64d41cc9f9966b3d7eb84579455388f11ec72bc0ab9fcd662a73692f31c91abcf612a2568a1531f4bd179aa3d662ac9d1569513797a4c23295a287b9aa3d9ecd)
(k 7 11 0x10528afd0a74e869a9daac317a4d60ae10fe4e8e61fca9718a76aa1247c6fa9c47d66e31663daf5c2156618df918f6a711e91834a3e3e24c7b97acd9a951661dc55cf447acd2a186cb04f2a58628654cf53566a9dab3114e12ab3112a770828b1f27d2ac30ab11ee34ab860a2f4c37e838926244a923e97a151e33c8fa5e8f4aacc12ac73d83d9669547a9d9b19))))
(br 156
(br 92
(br 134
(k 6 10 0xb324ca7aac6aab426e6e9d860d0cdf1668fa7a0c4a8d5468853148ca54d5418d125eb3232cf3adb4355123555a4c632a70950fe4d91ad59891922e97a35820b1a7c5d2f59a4429e5e4bd1e2b59ed3)
(k 7 12 0x75a7acc085cc4eab333d2a2cd8a0ab29dbf23216244858cacc8cb3e8acd0575368d988859a73196b5448ccf464a791967db432cc52a0a3328d146cc68a2162b51a10e4494328d7537316abb4a78cf14642c8e3305))
(br 102
(br 86
(k 6 9 0x21ca70931ed4e4ecb31cd2f2f0ab29c87369671f0f64b85d232692c47559a3c196972cd0e2cd264cc59cbd233dabc3995646506cf)
(k 7 13 0x9729caf25a78acc5587559cc44b95628a65599355886554833d8ea919eab1c67e91eaf03da45c24b424de2ed1573523e8bd14d23aacd2b1915e32d622440ca916acc54e05197a45670d12a5888ca5d23578850e319552589d566d11234193738d2e48c244cac30ca8fa32835393f25d561a49d2a44da3e81065439029113f47d2f33a1566c5))
(br 112
(k 6 9 0x3b4fd6198295182ad15a5143288196cdc27d2ee323e8ba5a9d5989e91a8111a82a754e23e6723e9fa7d56c5)
(br 97
(k 7 10 0x119434418a9515dad10fd41457c35963f50d68a3438e1a515a29d0262a953cf50d44b54346da1fcaf252869aa9738d223f497c35193468a27c76a1a6a97e62950a7a3e834393e2452e204d54344bd154e10a9112d9b8fd7192f86d643394f8bd1566c5)
(k 6 9 0x234468caad19e2b58e7518e768c186a541b43a9ed5a60b544aa3232c2452ac18694507e994eaed1da95689350c1328d13a94e0cf63bf52a464fd1fa8d65d155aaf)))))
(br 86
(br 177
(k 7 10 0x9fc944a5354957ae103acc61a6a869cfe4ab91aa9f92e3d89a8b192c5d66cd16a0a2671ed8e6086086753c957213792b0438c7392b15c29f1069d8ea1ce4a2a469c344d9a65ac957213f4559432bf4418f6b51a6214a9328ab5ac95c248c5593647c959acf099d35294f52a4f50d5a93311b3748e8a2cccf48499c6439c5e6a0c133cca6942c9f0cd99945919ee4aaf)
(br 184
(br 102
(k 6 8 0xb325c21cd26aa9c7192659838cccf62868725a9ea8a7b91abc3a9aa9f92e27f333d8691d51759a3c4cd653484acccf61cc9bacc4da0e16cf)
(k 7 12 0xd54fad42ba96b54da38c753db1c27d064ab049d8733ab3c96a6a27c8d5a89f2f47523491c2c5e917869a29502a9ed7aa70ea8591acba2abc4352d4a867cc44c53e67c3420d9f2d5a834c8d86a2439a1ac10e6698791d4734db3e8a23e47d0e144d3478a19453f316aae43f52a304b925a1ee3ebda2871af66a1ecc10f6cf083263372e59f2d5a8a714f1f23e50e6a4dd3f96a7d8ae1))
(br 112
(k 7 11 0x1a4979ec451648ca542529fcc54d5a921b285ed8445cc68aed06099b31a2bf425e23cf7195e8512d5196689729c538b343cfc9fa7d8b352862ba5a9e34d998b93c6a223c8f9ec22c7b5794e47cbcaea7e8a13e458932788f69a6c3d92659a1e7f25)
(k 7 11 0x31c679d4a295d9fc948c8a732c39996d1235da4661a0b397a46971cdfa26691a6e4aaf1517695d19f518690d4953f116869aa50e4b5d9889f2bc2beba9b0c7469a68911a4d9a623d0a34ce6c10734d9a6cfa2ae49ba5e9f94d2baa8cd69e33c439253551e5359f332862ba519a9fb3f988cf39c919ec2bca2598694bd9efd14e4b87b1671f43b1473a5e3d8919ed3225c7b6aa6e8acd))))
(br 79
(br 184
(k 7 10 0x13a515da6aa245793761c34709231ab1f61a1a8c93747ca798a543051a4e8af4a9095ab441338ca5426edf4dad61a12a5acc44696a47ceb457691924248e8b3729aa2ccc47cb60a0e327ea1a6e5b316aae491a3e354a39b9231471fa2886d146fcb5724d4fd4b51f848a6ccd3713b352669b87b8f85f4dca79fcf437e6e4dcb99fcb5c2c5)
(k 7 9 0x26ed113768bb4234d326e6f0d27e21ab93866ec527e4c482ae462b8667190b99d870b143c91eb9998b313670b045cb3d319b86ab0cb52cc849c2c516a6aa82b99fc948c931255fa5389bbf4ed6898a136d51aa62922a337d7323))
(k 7 10 0x2e4578b947c343b5055c857b0cb986ca437d8a2f4d517a6199a950a76fb167b2314345d2a23460986957e81d5665cd15da2e5350ea95668cb18666a9c2368ab96acc49a851abc166cd9aa628f8ba4628c8f2bc5e8b96299adf998c50a323e0ab914e5c98e2e5be2e4b347b367f19)))))))
(br 126
(br 135
(br 152
(k 7 10 0x1828f0d330d8e6ac2c2cd9a33447a949b2ad8e4fc589865995b4b92cd458852a6d4b1c659a5d8226c2b5a671a958e4fd4f618a7ac4a5a7625e9ea530d97290e334d820e64da643999a494954dac42759ea5598a113a71a6c4c89794acd872f)
(br 112
(k 5 7 0x30425d86a11864b55a0af9aaf4c371c04545592ac67ca55a0a557af4c3305c725)
(br 132
(k 7 10 0x63b14629a32d494a7823e02a529268a1a0e75380ace562c4a192cd4435362bcee2c4bd2a6af4784091e1933d464e75314b4c847d2d7aa6c35672f19614ac14a8b31668316660a54cb86826e7eb13049f8c1a5a864b29)
(k 7 11 0xa911e930a64799673272304c50a194b2e7a20c9b1825ea3ccb80a9465966808a5ace4a688cb4b42cd2a294532d63e8d54894a7b50850cf42952f1965ca69ec313d167499a8a1192b322e1a28f9dce4a6c045798e688ab628af7195338d67419595926e113634fdc74192895495174be32cd))))
(br 139
(br 71
(k 7 11 0xad135649825ec044ba0a9aa5a2967229439b0497039b9ec6b3a2abc41996224518e6a5638ad67853a2414f3f94a32a533c52e529aa5e244a5216824a5351cd62b364bd410651a955a14b7ac2d2f59892ab4b35e93d49492ab5821923287385962b367b845799e40486ac4c6282af20292a94cf39889294cf49895a4b4528b2f13986ac566cd)
(br 87
(k 7 11 0xc1344ad24c73acc29ca530586272b5a565b14595992516027359cbc14a6b619264349ca74a61ac22d425363d0c729236498268877568a2b25660ae7721a5f0571cd82ad15a5985f53b264e0ee324c7344be324c753c8ca5192b39ca8c12e52b0e8a968c12cc72a72c3948a09ccb30e5adb0e4e282739d893a8e86cb)
(br 103
(k 5 7 0x1264bd66cd126494b114539cbd66e104c9354bd22b3648b312e8324c9789e489cd5af5)
(br 63
(k 7 9 0xc73042a4b161b446190d27280b554628d56c50a56498e334f51a6a5628a31ea6d25c9ca7a929ea4e54b4be02a561a9c21cb1c9cce295461ea86b26163d47a99b0d588c92520cb394e99d861cc2c61b39404408f5948cd86b265eb3)
(br 151
(k 6 9 0x30c61acc3986ab14be385a6314e518a50c04728a1809dd8633480b0c334e19ca025f59a5c518e1698868f54097d665cc19c815994ac924a9e9517aa32e540586a7)
(k 7 12 0x970c97a8c97099a27a7a9b586a70a505751acd0e272b3129205863555259b2c2f4b186860b9652314f56aa8d2e14aa3638b310aa70a325d6606572b0c8c851b0cb17ab254f2918631546525014f4f553b54518a3508cd3d54ec79f97c639565384ab04f5182e151897335966f))))))
(br 140
(br 151
(k 6 11 0x6f10159c2467bd4294c91cd66578589cd9e5ea3c3d69a5e8bd33c62d35930d101396822369a5eb8c678f5958b314ea524ebd305ca16653c9c5994d53bd59329)
(br 145
(br 111
(k 5 8 0xc915a95af46485992aaf192a75ea0464ca45e99228495668c908d33b354eab)
(k 7 11 0x4db3ca6895a08b7a568aaf060aae82a6941283094c6a6a2a7c5594e1eaa2ab59e304c94f99c31d4e21c970bec7145409c65158ea79f93e4a4c724a53d155e7b04052f0949d5e18e9f17a58b3c84a8aaf45897186a718a588c363a7c8496fa28e393abcb74318e538ab31d3e2bf450a134541a2ce44a956a2c9d5e1572713f0919240bd67ea3))
(k 7 11 0x53b24bd31464b34558cd5ecac5297a558a52f5c727053d1ecd958cb93bb43259a27c32ea6c9848c9344c127e1674153d1e57b343053fa0c26562cc59abc28586599cc59982324cd3169aab93c1467852ab4e5988cf325ea29ea512e6fabc4fd92f5958bd14acb15ec119660ab4539665297a658af60b944193f5084397caf598a565848cfca553b264f29)))
(br 134
(br 148
(k 6 10 0x30cbd17a19679589934d03dab58e39587310a1204b19384aa4458b942c5cb2f618ad5e897bd45787d3fc9d92b315a2b52a244c96a9311565986f4b8c957c9dcac11920e2af07b58bd55acf)
(br 151
(k 6 10 0xd130c80b14c109ca02d15998735182d512b14d72c9e6235672b1256297254b602bd1096094d40509598893041dc7fad8beab2a6a44bda4acc59a9e4ec9)
(k 7 10 0x1274c4678cd9b8f53345e9674f166df0c9a68a7af4c959abe562c45e8a7285928916b27d8665a5c27d87311862be7f27d6237d7a2c49113e3f95e9364ace4f3526a5e859bd459b3531958608be3f9bea31829f1a253596af13227d622bc7f265925eace4f0b)))
(br 133
(br 146
(k 6 8 0x51482b1c27d4adf063a6d5acf282a2c9c2f4e1728e594cbc1c2c1978c13853e50c1c265285cb5b57832ab59f37)
(br 148
(k 7 11 0x182af28a93acc32b8435582a112a30d422ce573115e32423d92c133dc219e9b38467996a598ab459853c9a92b5139ac55a14aa10879f94a67ab58e4fc4fc8350d3c52566e56192315ea519ead10a11f4f418549f467a1692b36488f2869babc988ad4b8af17d4a59d3c5893756b3d96f5)
(k 7 12 0x1370cf9ab34a2a5ae119a84b142bd9a84b446a861a74d5a18568c957ce66ef509f0e670b3d2a97a6f310c35095a5258a2bd963d49cd25023d43887b28cdf41852a1d97610b327d82618df65cc45e8d132d5e264bd065578fe4fb8567494e8c1314af09f33acccb052b1672314f564a8e6e30c10e5c54948ce546c532dab27)))
(br 132
(br 145
(k 7 11 0x33cdf0a5628d52bebfa0c3ba5463a9e6231d4592a7c4f95e1aaa762b24a1a7e2ff3f4195d1dc3455f674a89b27c63d0c70d146697b519286fcecaf0ce6fd8d4f2b2829a9a25058a4bd664fd311566a9c7350cd5998a71d06fe30c9f28c6888b16c5371abc5053a505c6b3b38af2875f282356636f13a6acbcee2df5d2bb2b4d46384cb0dab3117a428bd66c954f01)
(k 6 10 0x4149aa5f0127e9a93f27ec19492997cac538a72ac3d8ceb33f8ab26a19e8294acdbe3045860ac5344ab3553e0a7a09ab054d6562944e95640c1452cd49eb14629965392959bd59327))
(k 6 11 0x3854e294af38542c9142c11c60a33795e9114e57b249f50b0c123272b238c53d8522c31becd9cb14b1b444e5861524094339669c325)))))))
(br 146
(br 128
(br 112
(k 6 8 0x22ecf56ae472b0c2ccdf4093f27cdf5c8ad27ea355b145293f45d66284a531497acdbe0f72345c52cbd5acd085558b92ace3538e35792f4fd4647c9fc653b45c96a9621471aa67f411c659cbd1ebd)
(br 130
(k 6 10 0x47c628c5294db392469b94b8f9cc608bd13ec55289f0fe4fb5414647b55a68913ea513e4eb05733b0b39f8f638cb92ccd22771747d964dd0d6f83fa9cab17a5ca6daacd)
(br 106
(k 7 11 0x47d233044d58e608ad62a9413b232958a25e9b6097b09282224e3a192b6294110d3990d2f60629b0d6fcbcae95a5ec8d361128729da6b923e14e7f8b8a72731f27e462e4a2a94819e29f1e2a797b0c4bcdf53897a9cab14eb93f8c32f42e4ab3fc8d36cd)
(k 7 10 0xf691b1d5a5053b57a12274e516691b15869912148d3633632102cd0a79793f3b62866a6c90b16b246465aa445d96519bec5a0840d8e9dab66aa518240d4607354d052f6688f2bccf14e5785a6b29b32cbc57b9c38e7f419d89f93f4d98b230ac9953662cbc479328ccd612bd))))
(br 114
(br 112
(k 6 9 0x26e99112b917259919166652ad5a53451cfcb347af417b195c90f55b14a585c95aaf1da56a7ca2a728f858af28e2e24c40a549f22e97a3e32c1)
(br 122
(k 4 6 0x204b10a78ba169910258b1c42d32cb)
(br 97
(k 6 9 0x7b132545aa892cc4c88935499288c52327b16a6a9da8940d1440844a664258d644a8939fc71abd263b476ae5461dab94f9594db042549b28d62435da09b5ac35ab31)
(k 7 12 0x3b4d52526a95f40ddac12865694622e85a668a38c90ab48ca4eb35e94d2cd964e49b0731432f858bd8cd149b956284952685eacdcf2760abc588a323d7a4c444ab4102512267254a06a311259b2c2bc752b526558ad216754fb05da07f5588328d4f1743d0b05aa249b9889f60c35aab9))))
(br 135
(br 112
(k 6 10 0x19af13146299ae31c66297a76b0412f71abd9a34c9fb8d7a8f25e1828f558c14f84992f4dae439aad9e1cc4dcf14a4a63d91e9338d5ead)
(k 7 10 0x26d374bc28582ed1499a86ad045651e30daaa17681668f8b8a5339ab3578b3469a2e15ad325e9b9482c59a61d2e6a03fad5864d59a991354795aa519a61b55e3310a5af54d868c36a8bd5344ce9aa5b561619ac729aa882f51eb3a5c34588b199a7ee3162d59a826e674d1666a96a5ed442f50b3f0af619721fd9642d662d4c1182bd4dd2e5309))
(br 149
(br 132
(k 7 10 0x4152938582af15e26a949ed36cf18267966df1aa41582578b36fc9c38dc22a26293765918e11825e84f6a9be9b94cfc26e461823055f4b498af16c23d362f5293855f4b5986697a1f696b33986099e9b08f6088f67cec3ea1a5ed2da72f)
(br 130
(k 6 9 0x7f17a62a9c66b1c315c29f2bc4fb5431ccf09d62a7d4a167275793f09d4fc9d7227c62aacb970b040b24a902b9285ea27f412859a166cd08567ae476b05c28f)
(br 134
(k 5 10 0x7b28ab35e8df2b59e5352960abc6a9662c42c4ed509e28f37d9e3b4d560ae4564a8cd59ecd)
(br 140
(k 7 10 0x12716276b3419ab9768b931d4a33d6231c63bb42958e67ca46798eb1568b14a5bef52469793f1a74d4f99e1728919ea6a4d5e26cab049b8d7a24d5aaf17256a7d822e74d4a49fd856526a26e53671829f89527e9a91d8dbe33cbbacab6ac32f19aa08c117a8594cfd1ee1)
(k 6 9 0x1353851ecd2b4d50cd386c62ce5e1672f67bb453858a3d666395e3c55126aa8ac457b859ef5070a3d66182b9182e14f89f2bc504d352b1c599514a55a2ccb147b3deb0b)))))
(br 156
(br 130
(k 7 12 0x14b17183370a536c8c9b923419234dd3f13fa099ec6cd0cd30cc13166e14ac5718ed5cb841866ad7e462952333e6e1aab913a6a8b929ca151b0e7ef5027d42d5918e727d4a0a352b1438546b99f8c534ca09aa4fa6ce160cec619721aaa70d56194e51956c52e67e32c55b144fae54a284a0a74869414ecd4275466f9649f93e85598559fcdf1c2529729f2bd8327)
(k 7 11 0x48d7248d8656bd42b54a31dea61923153415cbb4568cd30daa32c49cd5448cab9172579c2ad76c5c93856c9d1776c2c15af59a891a7ef549dda4d50b27e6099f171da668a54fd5b2370c6427c8f33d5a45d3b6a857c5c6099f3b768c333493acc66b3e6a0ad67cee530d))
(br 86
(br 177
(k 7 9 0x33c669c29f9451633f9493d514708b141cfe471919e16667b3426e6e93cc66a0df4dcdc67cee530d1466795e3851e28ccf07370a3d624c43c54f3f27e8f6ac5c1cd9e3d4e14f8af8b839abc5ca7e4f0b)
(k 7 12 0xa1a6e6293bb4a6929a893590bd45391e514e604f499073f0d26aa24a59394550c738a36acfd0f172a227caf9385791e4a48f20cd31cd9f517ac2ca68c7a18ed4a44dac67e50c24c6fa8d0e24694d754d4dcfdc209f5ccbc2e65f4d9388bb8473ca68b1921669a8a578b12a2d5668cd17adf27c5eabe4f0d))
(k 7 10 0x3d4ed2462e5db190c738c58b566a31462a745393662b564709084b1cb51434cb0ca88b384b146296a61b566b0d10d509093858a37d7218b0d0f5a0ae64f0b2869da6e3853b9f838d6a4fd83093843558b273d9371aa3557327a090d31cd523da705)))))))
(br 111
(br 134
(br 148
(k 6 8 0xd50ad59982304b314ed548c9c6497a6ac244296a2b4c16aae425ead659720ea56cbd661732b2b59ef5)
(k 7 11 0x10118b2b166bd354538a78484c97aa766833d1b4514d53996b557b243455e28aaf649aa14556abccd2e57b0b18a2b59e12e59a457a33d31648cd354bd1eb4d4c42b59a4d95ecf0f5688f5628cd4257ab3958a715a5acc45689162841a7da20ee915eace4f350c1122cd3d6663d64232cc5156518c5a6a24c10e79c8c54face4f05))
(br 130
(k 7 12 0x559672705e98a6ad867b2317a5796633557191373558a688c13149bb45099189bb16422ae329f093a85827a8cb11ac1336321465993d3d54e14e9d5844fcdd4b230e1136a59bc851962ce4508519ed533563e1566ac9ce115e529c2a19185eabc5ec24e10ab53b3632354a727ca54242754ee162b2418262ced4a183458c851b145299260966af0b362b845355e59b363f01)
(br 140
(k 7 11 0x15a2549114f0909159855c8c4aa5cb356b866abd0bd8489f2cc8170859b8572c509591a5a2acb9a682cc19d2a2154eab91b868a2b4b3085b0a3c27ead12b4115ab170aae6acd01469b235c82e69b235885ccbc5cb15c22b466a3c658b166aac58996f19a867ab652f5)
(k 7 13 0xb956cb4d504698b391961cd9e5cab642f50e105595e59d15c2cd35428c4e966e162cd63f0112b3252a255a25c8b940412ae1959933d14268cd59a1327097ab3029d93271c2a0cae7a968a1c8e6a9d2e58a26a93b25012464fa0248c8da2a5ab90b0a7ca791a6a27e5ac56a93548c344b9316469f0d5668d562929246d55ccadeb09))))
(br 106
(br 134
(br 96
(k 5 8 0x2ac18cbea327c4ace594a6c49d2950b0c1469594c24519564d89b2ad1e0739ccad3eb9)
(br 152
(k 7 10 0xc92b49f93cd4a791f0b10e3f8c36587f53d46172539fe8653d43334a1ae51f171365a97228c7b1474f3786597272993273f8a58ad39b24b947a1f2919a65834d22c906353936cd588e54e58627ca326c4d93e51136a114e4f9163fa35720b927c9b95d2c69c3c6493e72c9d6b2f)
(k 7 9 0xa7ccc61c3d2b0a31fd4e3153f270a8b366a29c538c92fa8c5c9922ad227f14669a7e4e2a2f52a21a68f5ccac51848ae53e214a3172649fc28d929153c9e9a890a329d8a2b5962f4c58485595ac57a8a8a03171c72713556da59a45c4894280cbc2d4e229d2250ca58697)))
(br 132
(k 7 13 0x5352327d2b0b5448918c393a7d2b06d2793566a4ec95384d64ec926b0f65cc414f4d9383fd36461132748d3e2aca2a5ea72ba93a7e564b61eb909f95809f60d76566497b23a292748e6a13f2b14a5052f0f96b145c8cb2e4a793a4647c5c98b234f8c513eb99586d196b114d49cda5749ab3646a708fd0531ae893a9e9aa564bd414a60cbc539374d8f84fae438d1aa1a9c236629b18a5ecd64701)
(br 130
(k 7 13 0x5cce44b4b97aca42e51e1ea9796853a4444ae4a0bd428d2a658c353cf64f17051ae4d33153d18a6d0369caa7619ec7189ea9ce5618f53950151dae7e24f3d3d5012acb51ea93956c51a693ae69a30c27e9ab960c7c0ac92b3953b0e7a27a25c9f11aa79cb0c64b35422c2a329c24672c362848ce433672a72729f5c850b0c29e72c5139539394fae5ea30c30d4e5cb360323)
(br 128
(k 7 13 0xc50c59dcd49885c99a9b314d318a5c98666a344e55d0a76199b51469410e68d4d9a731a69410c3989832fa286598e1473962a9429b39528a75eb0e6b1f26218a698ab29d1ab930c46b34a18539fc5c8c353a36a2146b969cc69a25c4692b62a94c128628c8fb0d43469a731a28c1156cd14a4bd4ec39e829cfeab32cc714e51b145387f25ca752b0e6b17)
(br 122
(k 7 11 0x2e4ad15ac913f9ca560de47ab6624b44fc9d50992c318e32596b10dab90c73784c52ac72e51ead94c2c958b94ac5398e65ab453854946a79193d0a73fd354ac9948c718f2b08328d4363996ad15a6188f5588d2b54623d9627f350c37899b5115d36aa2a91472753b266317)
(k 6 8 0xb90a124e2b5a73152843a8c52a9c54a4eab5cc5c2a5730f1869e88ba8433616ad968c32d43791ead0c353863a94cd56c5c61c3e62f1))))))
(br 101
(br 151
(br 114
(k 7 12 0x325670d10d23d29233533991911939b05461230d26566af10d465da40ae413b4d6297213a8d1454ea66028c859982a68eaed16660a62c9869191734d21a8cb04434ea465db3194b0c4c64215a8d8084f663298ca942963245d19436b64a40e29794c5c4092948c369a0e64e91f1746429cb364c3662f5)
(br 128
(k 5 7 0xad11ac94d428b172a51952b34598a55384c881a6b0c4868a9aa952ec5)
(br 100
(k 6 9 0x14e166952d4c5848a2ab459ad55e1344c49a9945c26d341fd2a1fd6b2961c344a61223c5459f298b81cd5b2911a1ccaf2ce9a8f8c85394440cc353cc44ca625885f2969c9d522b316657b3e1af5)
(k 7 10 0x9ac642e632ed0a58cbd4588d1194a1599293455f0d232131a9a6b1976854e9a9ac65ea1634d232ed4a44b95b59cd61a9102354b21173197684b89739c5c7889733e53197a899234f53344edea66a9c5cb3c33cb34c91aaf86ab4334c58485a99a5ca4c9a98ab314b5794d4bb0e1b0f))))
(br 166
(br 135
(k 5 6 0x2024d632cd3146197280b9416335849194dd862b6770d)
(br 143
(k 6 9 0x49d5a17252987398cbb43153a61c1461a064f4892e60ae511a15a8d728a52b427586c59a846abc2ad3346ae44e972c318614e8946b360b01)
(br 139
(k 6 9 0x405214c457a9c465317aa1a9129e396870b15a49e1a26294b25eab1232167297aa02314b914a96a62f572d04519724a52e29c91127868f539652710e64053a86a355ec3)
(k 7 10 0x272cf7a8af61cdc2c4a54e42c59ead7a8b7a9ef572c2c12eaf728828bf4f99a772115b1917242d2e193091222e5cb0b068b0c689eab1868869eac984d7cfe0b35388d488794a4f70d4242b65282c644890d3d5ca0eb0d56c2d5f27))))
(br 156
(br 130
(k 6 9 0x6188d5cc843fc9c6191942cc357a5c11f4f8b8869fcb5abe4eb31722358e2171945d1e4051957a943f94a1fc8f5c8ed232a50ea9522e8ca355ec11eacf)
(k 7 9 0x11f43d4b350b18ca1680b34988ad858a526aa0c5e0214546d0453d4b358cb9445d92182e594857e4eb3276cf9ac341663259f29868a58c94f33c3f95f2709d52966274ad67ca616f50f590861ca457c9e1a2628d8b83f92d57c9ca7c5e164d421e9f0b24e98c5e32ed))
(br 161
(k 7 10 0x172a50e594a5c8c8e58bb1c90a4e7f1ca192f52e4c18692d4a4589834f8c898d3e2e8f082a6a1c652e54b87ab248cb9501528ed41449e0a8bc344349572ca5822322b64ea524ec151abc465da8295e09356c34ed4157216257b244d438ca50649ab5eacf)
(br 114
(k 6 9 0x30caf15f0593c349a94f948af4164f190a94054a9482966319768b3166b92944e97252b0e0b1f1824654a4a51f26a25d52af61c5c2966a99a6e1fc6094a6190d4a50559abe4f0b)
(k 7 10 0x10913593c351921633c5790b4659ef59a82ce4eaf0a5579192670b67bd65209399c6490a3257c2ddaad093cf51918652b160a2172715b1925215f275288f9893567c5dea4ed170fa264913055f2786b2413b4b54a6199b058f861cd62f01))))))
(br 96
(br 130
(br 156
(k 7 11 0x4348092aaf12a46495328809fc9f4eb0c8cb842951a1868d2760225491b0c2748d4883d9ccab52c9e7a05328c8f46abca2b0c30c9f2364e9186a848690d5189f13f275284ea7cab70b14378fe4ad3e0fe47c5c3f99e4fc8c3799e53cfe4fc842774391bb6c234c6984acad1b1748e0215e4fa54a509f2bca627cce47a36322bc579462bd270b0fec30cf2bca68d27c4f94f8592b46a3e1ab9)
(br 161
(k 6 9 0x2bc1e52957c349d2128f1361069f2328f5298613f371224fa5486c055ed10529c281212708912964e9d4fb144799e21a809ca9310149a355e133a086717e4f190b097e4e2249b81c853eb9)
(k 7 11 0x1091cb2711f70a4e84a542048f4ac649b84aabc9193c350123e938a52368a24493a32a523309408c32bc46a461a2bc8ca951ed110d4f95620291a429f13f275292b039d063e90a329f70b144ae022569f084a4e9f33c7c9388f95c5e8247ce540424ca633c9f13f2733cae422033f49c33caf27ca62c693a7cce47cae32b9)))
(br 134
(br 148
(k 6 11 0x1092e46195e5c87a50c992c5062c522244b1568c364a5430e1e17297c3cc93f99e2b4c957ad44d84c95a4ac9d5e24e950af93a6e2649112e3fa565eb3618c315e4da0572e5)
(k 7 11 0x2bcb924e6797a4ac2656b310fe1a2912e53e1e4d157c9e9b0b29a5c88d30e620b1489fc9ca86af93c5c1e52a7298a2130f3956a1098ca54b518648b942561e569cb655890909584c3cad4057a394534bd59c241fd66c31015696a2cdcaaf6485f2ccb92b4a12145692b5cad42cd5e619315cb95db2f))
(k 7 13 0x97ce49f25f0912e25e5e31428d073d2e62e3142969ab985891a2e38e5ec915e15671cf54a15f172ad1a26cb35ed0424e7d5993d4a8a556973292462e62e13eb922e8fa18ad2ccb997b863209b9e8479c68da6a9426e76bd80b9452424ca32ce5eb98b8285873d8785acc4728c32be86a108d13e8352937579372ac8bcf5c2ad10f61a8a26e5f0f65189f40e868352b4642ed)))
(br 86
(br 151
(br 128
(k 6 9 0x62a946492d4357aaf067cb57ab918a464a964b349e843d2ebd9684ba744653e730a340cb3479c6bd9a84f9cc5c8af1ccb347af5cae1)
(br 134
(k 6 11 0x25c39b3ccd2bc14d64bd53e3d4cd4b8788f659b24bd5781ec939ab344a66634e429cbd59e71162788c90e64db3ccd98a543255e325ea27693b2662262b107b98b259aa711224c9b34d9eb9)
(k 7 10 0xaf13e53b14b90b31c2cf19eb98b93d878709c53729e42ed02957b2176a5af119a64a52172cf90867cc42a29567ca61608f4aaccaf2065181b5933171a9c4989139b3e2ef519a0b139b3ca77a8bd19335394a70e695708939c2ed3942559212e39a559ef594870af4cd78828d4a1cca7a4c9b67bb453b9414d36a3d4a0e69326c4a8da8f67bd57319)))
(br 156
(br 134
(k 6 9 0x10b0cf5c99ab10cd166af33e168bb241ed8e5c99eed24e49c8f44858b352e19b1749d66344f53359f3512e3d566216284713dbd59f29)
(k 7 11 0x157351065392311f4653f3580b8414aaf858a2a2e51616162ab2a68f9ab863222ee180b344648ba3f01709014658ee522e878cf15e29d4ac7908cf0a70c295529cac708f0caa322d4a67ae632ed04ed1a5cb3e4223eab19a8f11e254a752a7ec719a64a7e2e54b238c867a953f19a649732713e6794a478a519e8fa78c93c443b1c70ae67f190a563839a3caf648c9106a167ca616f5))
(br 103
(k 6 9 0x45c5c841ca61623c8324e2ef522f010e14d59a4c42bd72e17688f071254a641b1c4d906b97ac64578b9405364d529999264852931d064a6070d)
(k 7 10 0x1170bd78973191ea26d298693517211a8763cc44b94b298b9014fc538a55cca44a9065cc2c12e7e31e9e146a543c5e328f10b90864bd4b9868f523c7ab1c52e9a70a46b98ca7c948712e642515354a45c8892958f218b9270f195a4e3b6428919a5ea5e1a25c938c73366a29d2e3350b49cf74d11e808cd538c751a947a8f12e4a3938952e4a7a2c8e32af))))
(br 81
(br 156
(br 98
(k 7 11 0xe11274de16f511a57cab25ee32e5c31911a2349d4b54a2745cc65c30127a9691a2e4c7528e3034cb50eb925a46b1e7e31cb927e7b1ea7092297379230b99685054b1748d3b6122ee33f93b4dd1913b2709d7a9c25ccfc918b9939234866ea54fc1497912265054b84fc9c64cbd670d)
(br 134
(k 6 8 0x224f54c44d444a9d5ec91a2509314dc64c9c286b72f53b0c41512b91299b858ae4c997827d3ad13264eb3)
(br 118
(k 6 8 0x5494af514a4151953b0c42d19529ea42d1961b4424e9fcb616514e58b8b0c8e0a1bc83224b30be750ab20e8232a9632b9)
(k 7 10 0x85b2464a84b914a45d1f2e5870114a618a5384538a763a3593192321c2a59e8a14e850c8ca5638c727424737232c7468af4ea85864644a8d31954b2d16634c655286f27c61a9c61996469d5cc1461972908529669d13e29d8723828b91865cc8c5c82e54b43968a52cd3b2985863a9452ae442d2f52cb46193f4150b63a3632f5))))
(br 114
(k 6 10 0xe10e38b93d94bd51916657c3480af4485326487370b1410b214042ce9f195eae4263177a91f80a428c919868909cc9d4358a29489152528e14a9124297d72c3)
(k 7 11 0x46427612c50a514b318ba128c91722e8cd242ce2e950818bcf438e335d2e8514bf1742470a9b1946bd43d54e628618f5a6a9cf614ec314d53abd120e70915e315232759c346197230d92254a54348493738dc3355e9370a581a744bcb4515094bc358b01)))
(br 128
(k 6 8 0x2ce6a4ab0c5354e274a938566e50e37294a08d9aabc9aa5d8684af4246e14250d539232941ce6a84a1a976189d077a2a1270a5c849cd66c5)
(br 134
(k 7 11 0x2d43d4cd1cc9b5896acf0b53f93e21ea14bb0c32487992c3508bd718891869768832686a13459eaf0c331522162c37287aabc1fd121ea7f98b0d92a7131346969c85f0e54bb0c90a7234696af072ca586296c97a9ce16214b5296af1cd3629c77072a1e4898d8697109909cd8a344c516262b945393e0e538d852157b264eb3)
(k 7 11 0x5987338c9f2cca761b1421ed15e99af1131598b53347099b0f395422cd2b19b0f68bb42d53e538a7909450a761b94619455396629c54ace52c98b8c91cb2d192395860ce951ca6497d672985bd4192955e8c929d9a13e5993553a758a0e2cf13ac53344a88f1a68153b25eb09))))))))))))
(br 99
(br 147
(br 81
(br 86
(br 143
(k 7 13 0x9aa9af53243c64a8cb544961653632ed1354a5ea769294d5d2254a76a86abd4eda694d42e4a7b0d32732d7a92d788cb4e54d8ca9476b0429daa314f5a68f54b6725350392be4a0ab2a6aaa4f94d5065a24a65a1c7b5789f6987c9cc239ed8315)
(br 133
(k 6 9 0xaf052b7c4694aaf39b2c4f892922f9304de4b47ea733f1127ca750e532724f873579be470a5aaa4a32dfe224f9295be77)
(br 83
(k 6 9 0x97588ff22a7ca44af4695c631aa272d34b857c35f26f2a23c93a48d199f86909d6aa9acd7f83f2355e7b)
(br 113
(k 5 8 0x3062a4e48325525869bc2424895471438730711da1d1a3e61aaf)
(br 153
(k 6 10 0x4a5ea27caea42af76a4b19044c84912a8e2468f33a54d495a608d39abc9f1bd831505897257d36461aa28d466a091a6cdd257c939354ff0f6af37e530d)
(k 7 11 0x52bb452a8a6ac8c6aca49188d3e55e2f48d6f87534d3f0d04fa0e7e699821cd5f152323e4c186a2a27c7ca2adf1434b5f28abfd0615e98c5460c344899a52c652a3d47ac6458c34a1c557206925dea4550d488c966a0c50e2a30446ba46695f518c8c117a6a91b5186a545288aac4bd41ae48a8a0a355e234a57fb2ede57))))))
(br 121
(br 113
(k 5 7 0x1250def51925e982234bd2955f190c1378fd57c246088d555259f8a09f33b0574aa355f15)
(k 7 10 0xbd19a7e9ea8485885f46bd47ab5632a122a7c8915e88ca4582c519a4557a4544ac65dab91825e95e335192330550892c24225831511a2457b196287d12a44bb4cd0d38a848af457bb6325f5cccc426c2245098c86a9ecf97a8536a2234bd3cc649a963a0a77096f9051053cc64828896ac249dc55fe1bc929ea8c9ed5ea7))
(br 100
(k 6 10 0xbe37c550d60a548299a24a5742dfa42444a74d32bc46b061a34c46a1af915e897aa847ca4a3548d3e4274ca7b8689fb35c612a7b8c8fd3347fb55120f6cd2347c9123db55eaa7)
(br 79
(k 6 8 0x1821129d2950e162f541b2c449ea3f438cb552244a560b14588f55291913a52bd60a435050c186a2a891128a94af529a82c65dab9)
(br 72
(br 156
(k 6 10 0x98be4ed0549d457d345555b968a11bd3b2985bd414a5353b4ad54f576c6442ca7b08af7a8c156c2bd1aa78cc147c871be53a2c4629726f3fda63e55e3b505254d5315830d)
(k 7 11 0x12d1d2ed0de4c4be29daaf50d57ac2c32ca76a94f0448f655a6b7deb090e97685298b29968c50de3dabef5a6c641ddd27a8e953633050c56084a8f5539bc6594eff6a86acc47cac3350a76a9f34d6fc347698a435c62c22c42fa369af510ba6bb59614f054544ec34235ea62a1b096f909434c521aa76a8d514e8d0c182a748cbb5d355))
(k 7 11 0x20a868c11dd8657a846694a7f9d2cb19ac510b828ed43505a78ed44ae42e60a15e8d354f986a3e28469aa452ae616f51fa668959693a608f53f50d57b8c7a99a2f5722e6b64943b5128ab2cc18f8ff11a58bd44657ab90992a8514ea12cd5387ed0486a13354a5c63d4fd20acd0a97a8a1314e3668b15ccb43e505669729d0a97a90d41572d33067283))))))
(br 121
(br 83
(br 61
(k 6 9 0x1213d52b4949984abfe962248d57c54aa88d2a4a6a16a23d4b9294f22829f72817e0a8d57c642547f286a0a747ea6a69b1857af44ad366709)
(k 7 12 0x7c8bef50f5354ed274ad378fe910ca34a9412e72c6448c547c9fe4fc26662b4f50bab087f27cdf7ac243552e52c66c6699ac0be8d7a9723e4d5488d522b452128a9a47aa0a6ac65fe4243488d8c9e484a75be1627d294a585d426c6f53f98c123194492e27e2a0697aa7da683))
(br 113
(k 5 8 0x4567e87aa44aac487ab43f4ad4c8e53d54214a60c245ea52a087aa369b192825045f46c552aaf)
(br 63
(k 7 12 0x15ea92128a8a6a5deab10d5449ea48d1508aa35d2c157857c55521aa92c25150af8abd562cb12d6a9ca929fa24aa6ac455b55ea096dbd7b9fd84a1bd47e9eb4f89941162cd1563a52558b943e4e2f5848c1226f51f32582a844b4a58a8f52247cb3435a948312552541849cd56c5)
(br 153
(br 87
(k 7 9 0x448bbb2cee1da89294f94394c5c899568e5294ad508a54488cc8ca51631520a8ab052a42491c6450919659730511958596465615555b15469cc528f23d476a0b194688aa32cb4955a2129d0de3ca442b9192fa35727b)
(k 7 11 0x4644dcc6ad1422aa60c555aff262928c18a895496321caf94947ac6466c2492c15423d47cb347c9dc8720aa89053c9ca60a1273628424e70f65aac29915448ed8c83cac4a97a8e53d41835d8cc1542274535157aaac4551960a958a2128cb94f50c146c5424479a68734693a23583050f66091a0f7193cbb57228291c64468b91cd8269c555a9f))
(br 53
(k 7 11 0x2848aa26ad0b15089dc651556bfc8288d1c4c532e123fc4bbd4729ea82a44a58c8f504b63284d5549b1bfc50b7ce6ab0c15c852b2ca114ac514d7aa6a82ae6120d5296d33b08d2b4fd60d041e57259c306df3b3984aac4ad0f2b9b19630a1b1e0c9c85ba1a776f52d363215a4fce55c8ad4b5525b0c52e4ad9d9ce2a9f)
(k 7 10 0x84a2ab9579ec729fa669ea2329544d5a21d8aab07f9eab12b52e1eab12b4b94fa0c729ea4251516246c652a3d83898a89254a49964552a7355852542568c14a9155c9cd3e09f56b2d2e0f52b562971727a8fd15b1522af558856c54b976a7d076f))))))
(br 101
(br 114
(k 7 11 0x2b443942bf17e244feab1052830b60885d054aaf0489fd5620ab94fa0c5f87f27d074325227e0a85815a44d361e2357eab18250932183554681ee728d52abce7330c182852b56524c5159aa17131563f8a7a32b92b53e1427f4cd7e08ccccf6332b6b387bb78fe9c8a17e94d5f23)
(br 79
(k 7 11 0x21a84cd4a69430b0b96094b0504d584a53f5551fa82a333929c8c2447b544485ea529e47aa74355ea5fa9f099a90d3b4fd9181ed82b929452bd60b030892b5fe2c48698a56cd4ed415720a981cd4ed415ea83)
(br 86
(k 6 12 0x4b51f0da3b5129d1fe246a21aa6d0916aa24a53c8529b4911ce5a1da894e8ed60aac54479274c62fcff3da9c1ac7b21c349cd7e9709914a870ed29499999eca61828d264a511a2648d76ccce6af)
(k 7 12 0x4ba74c11da868469edeaaf03d68303183390f53f9416f9ff6355a0c668a58a92921689cd499a074d7a899234a6982b18687113b4d3a4c1246af7689d4b455c3453957096a82c4a57a8a72ac39afdab092524a5ea76c6476a163b46f95e5fcd51a17f4d305622acbf6ac36c61da86a323fdeaab1ea86a74c121a7aabe72910999cd561fa529cd5e2a4ab2952f0f))))
(br 111
(br 83
(k 7 10 0x1131aa8691a4e8551e49d448792755a41515464469ab0d2c6f52323e61a8aab5226305e88d66c6486a2a2659aad918ab1a44e9199f87fd0e128d0519aa0a9f3690d3d51505766c8d122e4cd18a929ea4c61a32529252bd8cd8cf633448a2aad3d5f283)
(br 85
(k 7 12 0x916ac34cd3049d9994c8690d6087f20a6bb1a467312a7e9198288cd8d23668f97aa0c7a923212609cd22bf0489bc1e5127c93a87998c63e42462a86b042527cc34d7630c18aa1b2339894c35151fe48a868abe49aa529196350df25747d06ad)
(k 6 10 0x39b24224e6a1274092d04d5989f29d318e6ad12310d41582435054eccca6182a13147a94ab92c648e5a3c88d60ab4e63d43e61a8a83ca2af97aab49aae5069f)))
(br 61
(br 83
(k 7 11 0x334af86a133510972be5050838c871c247197f0d9a8c99182c61a8cb965282bf47f89d3d4ed4153e22b354a50572ba42aa124e9ca918c91d29291544a1a8cb9586d5086d0dfe43492ae4cd19aff419293e5233949499a5fc35c627e06ad)
(br 86
(k 7 11 0x72ccc48b8d1f21643dc621ee30e394886ce66a2066b1ea86b8e9b7f3890f3fd0621aff3349990681c3c5fb8d2a9724a24ad32389d1f28306ac35259a9f3033589a9f3391923cd352526a7fb4c495f3038f892ccc730f52967292b4e169f14d152b91327c9c525998712e525399191c4b9172e92169a90b4cc95a6af)
(k 7 11 0xa92c5fa6089aa0a788ed0ea3fc1522a921e4a5fe464a6bd53eb174a543f55212d275aa275d27eaa53ec503892a6912a91069b54fd3e8d5494fd4aa7d6217a768714960ae93f5523a474a4474a4a9957afc1253abb496a1a7693b054f8af2749a9157692382a7dd2b9)))
(br 161
(br 65
(k 4 6 0x14253bf47fba4c113e2e4fe53)
(br 53
(k 7 10 0x5f95e7515630d4e2255e2854ae527c25cea4548aca457bb522234bd22a5392eb1729413b53ee90ff2fcea1fc53bfcbf4884550d7fa9dca504f9142c30bf3e69a22495a094d3ed504aa456252876a1a91578c5558b9244c32824ce9a534fb047f8635384eafd0e5793e2948729caf27c7e0a557a1ca0a7ca6ad)
(k 7 11 0x3a52a5c9fc749c61321fdaaa7648e31c69712e14b17112993fa9dca2e44ca9d3e5b060ccca7052bf450b56067f198568bf0f94eab50f3329aac2852e3954e122649caa12e4648a11f5ca395d245509434c922ee56aa9cfe3d4e5434b92b443486a32c922a86b95aa465154355aa77f87e9aaa713a870694bb944b892941354f9899729d43ab57e63)))
(br 41
(br 181
(k 6 9 0x60848ac5d22955aaf1aa7e95aab1625489f30460bf4d51aae950972c30a92950e14aad112e957856d353515c56c2d3ed3)
(k 7 12 0x2166297f670e52be2a2fda75b0ed3e53a224f9295ca698d34f8649da89294f9578ab20c9a9f2a09c699a1c295a69f92ab427d5a3149d82848ca61a13ead768add64569db4192838ce661abc508915698aab0ed5c85c8c548934a5999a69fa6b045f95a10d21aad2fd2222491398c543ccd5602b50539d3535adb4c39922415352694b334fb546aa162860a2b49894aa19a883a089f6189aa52af21dc6fd))
(k 7 10 0xc52fc30dcaa7131818c62953114b033990d0ee53a8586fd053a5cc61ad0b40ce62953969ab42c4c613f3112f0339897264ad14e4bac439a7da61dca717a76a2586e9206318ab1869f3589f1fa869caa1314b913e3bab44fab68fafce6c1))))))))
(br 143
(br 111
(br 77
(k 7 12 0x2658a4e5aa414a9cd54a3d50542c60b54fa1539aa955a2646ac54892959a3f056d04d598856cd62a3d48aa4aad7c94d1ab3120a4d602a5202f9a7851cfc51cb49f90b9894a3d5f29d9c84eb14d542c20deaf944a1c51896b54cd988ad7c8ad8ab9c2347abe6663d50542e260cd548875694c7ca0a9aa0c5c87922ac10eb2d569cea6cf)
(br 67
(k 7 12 0x449f2735fa8485a94284bf298f520a629eabf3191917a6acc4f93d506a906ac66124648ca859a7aaac232cd6588d1eaa95088325b394058a17a5498a8325a4ece46294b015ca8c14ad5788a513f6ac2c678c518d4b358093b2829db14a99199d8532669198c8328e7e96cd62a33ca519e52cd5ea42c549154d4e280b344e6da8abd5f2ad)
(br 81
(k 6 9 0x5eae44b67280b34669ea2e4cd3d65a3d4f2849cc7aa322f4a56285f1727b202a59a880cb535415cf4f073489924555b3b)
(k 7 12 0x20c33542529cc2b4bd9894a415828ac4dce19aa117a66858cd5eab9039ac66a858f57cab59e8f03c98e06266639d840856cd56233d1a6b0792766a33ea29f98c26a8d67a0e26a70a7c0cfe0cd3d69f034185095acd0f946bd4568a122aad6683cc0deb3511a4a9ea2846a91a9566c64e6ab))))
(br 101
(br 86
(k 7 10 0x4b5ab3124b231aa8cc540f33b8c8a327c3c93a875c891c451542c234879dc655eed13e0e6990e68d5790b051c667622aa398a354a21e26e521618b159d88a9cd5e10a4898aab2bc81a1662a1d9a26681a1e262729ac54a9cb5fef9)
(br 140
(k 6 9 0xc521252b542a72d52841582919151ce76af46b940679c9cb3b5289f15f3939572ed15e245562443395f3943d1a2468aa0d624e54acd)
(k 7 13 0x2a44e99a711527d2722bdcaa1133849fec5123455722458a45411aaf5cbb460be6721fe84a5ac52949d14acd80857b05ca6515e3b57266901162d5202cd3b439972e53f9393951a1d2d54155248cc13945348d33556f962d3c42484be58a3fca527462c25aa2350b3542355f353e5ca15257be59a444455733528b0b76a24828ff217096a9da173350e689a35cabf)))
(br 81
(br 156
(br 122
(k 7 11 0xed1db150ce0cf4d42d922b49fa366a42daa15e549a715282a68d59dc650b76a243b68285885cfe6a3543fd5a8d3269a949ec2a49db4e2a19d351ca76cee32282a6a54a6ae5fe0ca872624d5e27585a942b5365488d3958a15b5f10e61a7606142752969fa1e16f9)
(br 102
(k 6 10 0xf144501464444ed9897c2bde20cf1976a24216ad78a02a50e24893b549591529a8718c98b3b9f84952c9f99e5a2355f150831618a9c42965b015698af9)
(br 118
(k 6 10 0x2bc72b0c2447561ba4699824ec69c9434e62955288594e92d155ead1123c4e208732d04c339d364b5522b49b1366585935454e51023da5433a9632b9)
(k 7 13 0x314284957fa6226a755c83aaa4950ea7f83990e651d662a16a81d51e4391540ae54a62cb44c43fdf2a1464e96a8a13a46194b197298a8d09b809d26289a8f652c84f929aa08c32e66a7c94b0172a742167b6a925395f23e4aca9b0b1252562a256333b5292511a4f90f15090a35ca8ad155e0f6b11192393669a95725344ea5af914a809017cb941f253d7d55998c111ae50f6d3a5c55fead))))
(br 116
(k 7 12 0x4ec14d5232ed10998a2a9fbd44e91ac5262223457691111321173039a92127e7b7a8f513b46abe2a09d9ff196a87aa771976a24c11595367715bfab46291528a7f98b2d2760a2747fab5aa534c148ca931491a63355ec0411abd2c45cc8cbe26a9f26a2b69a7348cf642535355125348cd048cca446c1582535054d62ae5)
(br 136
(k 6 11 0x2e4c526a0f7614c4f1a29318aab43364a4a8ff2bc43b355ac90bd5c95a6289dab5e231612172ed172bd09ba968d57a7e69ab4c58ad54668cd2b62b01)
(br 146
(k 7 12 0x52bc503069cfe83150ed415721418aa46516689d3361231462b8d3e1da7cc0c919f31556d548a84da76ad5295e61857c54f166866a6e121a63d912ad335eac92627a95b3d61634cb9283313d62a17a7329b1584b9415b5ba0973a689fcd50b27e9bb5885d368a8495b1f34b4ceb301)
(k 7 13 0x629c7151214555aed142569014d9013fe16234b962b9478a0684880a2413f3f11ae598ab4c58a8c511742e62ad968394c98c8c97aa024650144a9c72a84aaa02c513f7a9121e337529f23fe2a3fe02adb09191ca890ff809caa13148c9f24662a10ecd07999bfe02ad0b1aa844b359226b030f72d56bd69ad5)))))
(br 71
(br 116
(br 122
(k 6 11 0x9ccee333515b29414234b172c5c3d84f90545d1a6d50840e327b5690358d3423269b548d56952424e517d633129a34ddb1513e4d51a2355a4d562cf)
(k 7 13 0x12a4064a05cc466681ab499a07019aaf45793340d7240d86ed26a61a1244535424c39fa9a2c44dab42250e34d36a998b544f85cd34f62e509678d325b0117284a7d830522698a3244ca2c66522e480d144067f134c66a44d090b9a6a127b12d5158689b060ae51524f8b92a49f469054d5ca226a96a84d89b46ae4af18269b0dda2229a9373111a8c88d69cec9ac4d5b15))
(br 136
(k 7 9 0xaf424274bd64a03130c1455315e8a915f1566b8c20339328af30d128ca9c4557a6688330c9899e608c73376ae427f5526745769136a869cfd0f15e34d7254d7b28a60d7d37339289abe4cf668cd26c4db0471abc57b4e2aad)
(br 106
(k 7 11 0x649a6a91133d562bf1ea419a64d4d34e4893d6260ca7aa333f1cb4b1199ca123262ad361a9c9693566866c6454bd51207f1cdeb2d34ce5529821ea8d10e61a747acb5f2a10e66987334e022773340c4aa0296895405ca73095494e61ce76d35288aa0680be59a4cc9da9a85b4c309f3037a878a033f13580a24789ca69a94a0a6b150495533f45418c5b9f9ca5053b3943be626ad)
(br 146
(br 105
(k 6 9 0x11557a642b50fafa944c94b0b15e5ca122b4c97a9eca98ed3d6bec314a84986282509e335324ed415ea9f)
(k 7 13 0xc92c4f5282e54143d45897b133c67e44e1e202a8d4e063e47b1ea730f5af98e673527e43ebe4cc2b5c6818f539d4cf620b4b618ad414ed4f9ce1caa12729d14264a9480a0615d28ab33989ab5f29b1da4d6627a8ed4153e3b4f55893105d56c4c2867264bd5f2a91c61f27acb509398c3878f50e57ab0e970b))
(k 7 12 0x3e4142a58084066b137cb94699f21a73b8c8d398bb443a5a649354ee32080a1df265325363b480be5524c4399368995e612c51a69c544f844d36284254e73b69a96824d51a44e1620c50c4c548af46a9df2f5069ab4b97693f4cd2d20a80d15317288b9f2ad282949312e69ae50732bd1a4d9a65cbb672c1)))))
(br 61
(br 116
(br 87
(k 5 8 0xbd389729b091828ca2b4f246cccc31ca3951a3d53a133453d55ad3)
(k 7 11 0x15211ab956a1c4d5057a8837f881cd4769054eaa482b15729f046ccdfe13546b9586a705e93b014e44169699b954e4fd2d34cff12d275aa495355ecc482bd552534e53d42034f48e0a9d1ea1ce0a8d10f4e6daed2629f901a7931534e625b0139646bd5c8999a681cd47697b451da4d62a7289529d016acc499bfc469036a8d376bd55a9b))
(br 106
(k 7 10 0x3d41f3037a89acccd37fab418a7334d3ebf04b5f24b49d9fbd5521074b1cc4aa4a80ccca8a4ad31153a9337cbfc999a649492be606f556a6c52c7ca127accd3620d337f89fc24545354667e22affa5b9586a7)
(br 136
(k 7 11 0x13371a7573051314d94e53d0520b191369551572bd26221e9cd3d315144d9058cccd72ed24a34e2a10ba2bb499854a1c99a6e8b2509b609a7155c848cd35ca0292d155e4ccd37fab4235365389da79337fa12c5)
(k 7 13 0x1ca395154055f450d376cc4728e569bfc324f9999c627d511d5a64a4f981bd41015ea6e624550384891a6d0b216af039c2ca943876a461e4e654607535ac3c5154a9f35f4dcc41927ca6e0685bd55b250ff20a76ae53e2e44891aad57895404c526280ab472a0a2676d76ae48a929728b976ce43b68a2f485bb66284c9536c1))))
(br 51
(br 116
(br 191
(k 7 9 0xd30349e52a415351e51a7319e628f53055aab0ff568832ac4ed063fe728d7a86344a9c9c8bd2069c9b6621ce9913f5c93f5355a8d8a8a90839faf5122f482a35829b08d5693611a82cfc4ed3f46c55c6416060f5569e5a69f)
(k 7 13 0x80972ad1cea9069a04874a93234c4393273a9872a0a8a9fe84935505397a9cd1aaf11a1ca9ca35a62353b3fd06a71ce4fce7348739aaa913948ca2ad438ed27ebd2468aab4569ab4d4c8454edaea46a0a9b6f2829aa9b670da44983531a75f46a6c11a9b7181e537538183c86b26d1b53398afcc50926a82bd5a69f))
(br 106
(k 7 11 0xa5122f91334b5397ca7ea91f24054a4f84e5371313b093d556c510355afc39841a1c7a9012554a735593b206f50a53e4e6ff4f8a0d744f8e75353489c8c9994d10f418aa7e919b4a0a5a20e729f9374950144e6644e06f90797887980a9536ad10615a72c55394fe261126399899a733113715295a6a7)
(br 96
(k 6 9 0x4a89517256a34e6af0af3fd5a11a735ca7c2355a3fca562aac18a56be5564c8f9528f91ff154147fa62e52625ca0a2e5db1118a265ca2e5db39468ad07913282a34e6e53b53e9b)
(br 86
(br 136
(k 6 7 0xff7cb14a2b34aa85ca24cfa2bb490a1e48d139f8b91f2af0da7ca6e67250834d8a926c8d57834a6c9f15e5ca35a715)
(br 156
(k 7 12 0x4d891a629b4391267bb4728838a9013c4da678af44a6466a2a11238d0343a7deac90acbb47ad062a1dab92bc1cd5e43bd5120612466af567a34898e62771926cc51e28d99a0611a9b0f142a7da6a51921c51a1c681bd4ff4f863538489c48d10ec5558ff2ac87418899c77b13b919cc92cccafc0d36f9)
(k 6 9 0x1412beb3c8c5e878a6ccd4c9b44ca164fb3c207414397a2bc87648af4ca246284fc0c7348d361e2a0a6c9aa829da7da6a514a989215050b7a93f898a6a82f544e06f9)))
(k 6 9 0x66aa4af106319526989f4da9c4395e2f536bf112529097cb142f4c57f99a11546a6ca75c8bd14ecd17b0117a8917a7699a9522a424cd7cb153311)))))
(br 41
(br 181
(k 7 11 0x2bcbf0e9305ca829aaa10bf2853222661a85aa2547aa85d22bc870f9669ea7318d5b3509930439ab53f0b22213e43abd5a13ef53e4ad6a91522b134c482bd5d2a903d4a0c26a67355860a2b2d4246abd53ec50a92858633cc11834122ad50ad3a932f9bd87a88927e628318274b0e960f525b31568c52b6224545697b3133dd225a848518aa7daa4b48acc50960d4ce69b)
(k 7 10 0x156c50f962841d4c66a84c50d39fa6621273a9a6e4a990a6b95422ad8ac10735593e424438e6ab6281ce128ad4d3f1565497a4fe6aa689f11287a9ccd36d5079304e612a2a53353578d526641d0488a4a41d4c34d0a41ce4998a533c52b06a6734d8115a9a0d37310a539bd469a66ff4f95b11387d4c272f94445b89cfc4e682a68510ff7cc04d59a93f0a3531aa7988ccd0ead))
(k 7 10 0x794fc62863136e3109395c67314e4db0e4a991564da067189b318f54b452a22791363d53171b94e6ad20671872a9cc625a84a06ab1ca7aa129f3989f29c9f89f96aa58622a98b8c729da5eb0c4b509679c6734dba4394ed6195638c529da5eb0c968e54b51598a12719cd36c1))))))))
(br 135
(br 113
(br 132
(k 5 7 0xc11d279b947998252b14162734b89728242e9273528a510152a5e7efd1357e8b9889e6cd)
(k 7 11 0x79cd4e51154a9015290d45539495822f6221119690d94d3dfac311585a6a2c4a522a78a6430cb18ba3e4a29292cd5fa15a97456224442be67153f5e6cd09b9f8748a14c897569cc830d20fd829bb58295fb3f1725294f56ca40a54f9133f7ecd4998fda7c44f624aad1259faf43f5ca5eb0c4966a4cc80d3e22cd27229a7d2249fa17017e894a6b3f92a951e0f646aa4b124a8aa327ea94468e54fae5e731))
(br 103
(br 86
(k 7 10 0x730e6a50e64d5e6cd0f69f0e6af0a5334c63984cde673578a5335567714a2159a54ce61327b5793e223334394c4ee6a17248cd62621a8ac646f9e73534dfe262f9464fd66a0c3993f1f3330e75329899a1aff1a699cc4f621b4d42c4cca490aa21e6b254a5a44e033519a98be5be9b)
(k 6 10 0xce733cc5344c8cbfc7689f94c7b5ea6c6f84d906df3cd9aa10953989d3d87321a76a24276bd3b5e66fc65163b53e1da7b3044957a76ba48684ccf71166b7d36b9))
(br 133
(k 7 13 0x8b26284a1c222b92b516ff2628a8c19c915335be31501465318890992a6c92a62295310954055a9889b2bd9a1ecdf23d734d958466227ea4a6fa6c0395370156d3656ff0df354fd52c26a6554aad345522237d3679196af058e9b015555aff4246697a285aa495153e55b31999cc7f93384b4c21c39a3daa7e84db0476a224dd4b92a3d72c3)
(br 153
(br 121
(k 7 9 0x28484b146a9da212ab628a928454ba4c596d3c316767f8ed336922a4d3988cd92a243feaa9683890f3b3fe2a2232d15222da71598888b364aad056c54e611e631969a8bd3b6927352a6228315282e514b3508b9dbb5724d61319)
(br 136
(k 6 9 0xed3051519b011aa2e5da8aba48a85cb7e5ac51720f73f66c641cccd4a8952b5aa2a4334bd4d91b5f34e2b31136848254e6ab21c6fa6c569628f1ed9b25)
(k 7 14 0x4d4f9131466764c462d568315131a894f173519ac344b50d3e529729da0f634cc529bfe2a2fc1ec537f99aad315aa21a8d04abfcb986880ab4b93062a9b1413062a0c629536ff80b15be424b93348aa3466b15974d1196a8a6cd5290ad31652f9868b9276c518222c80abc62b05f2ad8a818d0e86a328f182b976ce496856b94628c54d9131e28756c565212b19454b976ba426e628490919b3f2966b25)))
(br 43
(br 183
(k 7 12 0x8b3067212989b2cdf3ce5a98d3c628ff07b4dae65226ca6c6426e52fd98d2c5452911a52c855a4d8f926cfd10d948a53065ac5a78c517e4dca6921564f937150489725f458b941936c11be2b5e697196a58c8d518274a6ca6841b5489a34a5658bd355bf191064dbf427c6aab4a533b4e633b)
(k 7 11 0x3369b6330c32e6a32c8c9faf398d2c0be8b0ad6fa5cc6698cb41cec808cb3ce621aaa122633506ad7c89ac0c96a62f315a5c879d466283468659e731096a557a668cd30dab4d2963240c4594c7cbcc252b9609f283628c3304658a6a510661cc5fb4f))
(k 7 11 0x13179b94d51d29c9aa3a5da2b4d53a4449414c55af38a8a0b351392aa44588f3194d504529ab291d232c52a3dab3b1ab53398ed15abd1da8d196b11523355a50b5506354e52634b0e535496a94e73b79c64196a52775339906898af334a514a8926258866cc5aaa125233682ad79bf42fd0e4193b4c52515b39458ad2e4749154694a295aa7ca1d1ed3))))))
(br 139
(br 159
(br 121
(k 7 11 0x46ab4b115a7a912a92ac8325a4e489a48ab18a8b20e9e5711598a5a2b4a918a66aac66972bda088f11e89152f50de4b53147ab51a17c9717266a267aa3d626b029a555e2a44bac5ea494a0bf47ea02cd1013f6267f90166b546a962f55087f99aab629fc589150bea35c88b40515669412828d2c5eae3)
(br 81
(k 7 12 0xfd2b495314b9378b93fd074f1ea3d47abf5421cb195c8e53d58a5f0e545476ce572395398c8b94c51221caf5682e5128f1ca5f7ac2c4846ac05314945cce5ca2727297c72a5e322bcff5685891ae50b172a5dea1da6aa0461a6419dca2f9fe22a72a726757a3512a719a334de3950117ab90b172992f519242cb19cb34bee3)
(br 71
(br 97
(k 6 8 0x6aba46abc42964a1aaa77a8e33d62a05d53bd5fac91fa232a76a8d53f5d22949d335c7390d58c8894564a495c614e58c957217a46a9c9a9fa46ac5d2e5)
(k 7 12 0x589accf42c85ce501394768a7669727a90e63058c6446ab6c61aa58d8dea830691ea8d26ab142dfa234a71fa6ac2de24d4f1648295626abf482d447ec2e723f60242cb1234469626a98c83058a9ea28596dcb13080c5582928b10e558ba446a8692ab5ea4959ae3))
(br 161
(k 7 12 0x21c29aac7f8c33d52e2fca12b50e1fc618729fdaaa7b198c538a77e901395d20ca5fa1d5a0e5749fac3b19ac284bf216ad4381d2e5618ad7ab8d2e44c649391256aa2a8972b0d4e5b0fe67844b0c72a2aff53a0c2fc896a8b92bcf53345799afd0ff589aa85bc515568bf0af53a16ad38c16285509aa3fd1556bd5923f444cff53b56021fa8aac47ec2c44cff53b56728b)
(k 7 13 0x29cad38c34d0e34ce30fd2b5e31345857b4ed653053559067198a2bc52a2d722ac71a2c898ae719fe67a0d5a444fd1113a4ad89a461eae971d048a9194c62226a7aa2aad4e471b95d27ea343fd06d5066c94225e2d53f59245492a325d1aa897286524a8aa25199cb0d4e67)))))
(br 165
(br 103
(k 5 7 0x730a72b4c641d0c1cd7224ab16683f50639ac42e2b139ab5ea8f)
(br 82
(k 7 11 0x2e4c55195c3542fa8ccb2b88b196355e66353bfc609e656839bcd9653abc2b62a30dfa30c1eab1355164e9197298d4e1ea731eac385a3c14e6329e53a1905454fd494b940492bd51e3d43f5427aac5e67f)
(br 96
(k 6 8 0x28c858cb28cf346d14398e551879a2caf23d1ab902e5ca5f5187eba51ec3072ca425d8a8ccb4ae3ccfeff)
(k 7 11 0x579fc669fa7a8b933495bd51a6a88f61a9d0b0f315a7abf66a1aa61bc64a2bccb3a461c947a8d246bce435b11e3cd4f668e53cc5895b4f15a72afdea50c53a8c53bcdfe970a92e4a73f8ad3d47aa2c7ab951e1caf55f834ce551ae4ad2fc4a5caa77f83a51ec334ca328211ef5588f546bcd5f15))))
(br 129
(k 7 11 0x2948cae6725355156856a3d7e11eb1678504cea728c8a9ea8fb7cec14a35552893d453531a887ea9531b1ab4a8931294f5b1a9d1f370a70ad4059a7ab8d1e0b935ab4c95f8a12e4ad3d59f430d6419314e5016583c9825f0c12fb8d462022c59f3515a809114059a768ad7acc51f4f)
(br 177
(br 150
(k 7 12 0x2569b95a5f9cc95a6e6707fa0c0aad5235425c8cd6297c2e46094ac52fb8e9ea315e9b86d304254fea515e7a9c6394d5334f55098a5fa7bcc2c4d5ad87a9aa6094b191ea6acc4748a914afd569eb37b79192a46a8ad66874ac586971e27a9521ae32186a17ea943f4e61ccc33f8e571b069e3c4f51727a8e9569cd9e8f)
(br 144
(k 6 10 0x18256ac467cdc528f5678ed608618c6991cae90c6ad1fd0c274a55c8a5629113a54e2bc46b3d5a6718a2e5c64e4c1378890cd23512a757860d3ca77fa8c29d5e7f85ca24e326aad66889295eaf3)
(br 126
(k 7 12 0xa79ca8c5691e7319e548a72468933de228c8f2fc4498267ab4e74515ab786297c11aa0abce618c7356a3c57a9e8aa50af5089c8cea553850a951ec31354682be82a1648ab29daa52839ab59ef515e2a4ad47946538a0c9478c65010c52f8ad4794f39528c511922546a7918632b59ecd)
(k 7 11 0x2628d08f61c942254e5c95b1111af303f28cbe478ff0a94494a85a3d5a1128f3fd4e5fb544955a11ab97685398c30c8d539c667a3d9a2b47fa9daa11a8ca16cd11e234d353b548c97256bb54a14aa70a58cbcc48cc13788d29d5e29dfea30e9618a5216c15c87f4648d98a3dcb39))))
(br 183
(br 155
(k 7 11 0x25a4698aa30a318af366879a2c5e962a35c8394bea33cdea6f0a629da6cf1a622a1ca8a9ea8d3f512a751891ce48586f1cd1ae565abc9c8899eaad9686aa7279cb5520ad968532b673131aa9cb0e1644dfa8f)
(br 157
(k 7 11 0x3d6434f11990a9c29ab119e8d90dfc44e5a8f2427eb2453451cb515749aa0be17e5a57a34d5659191472d7eb948a87195b2d1ab31a88cd11651ae4a5629fa1725f4c5a62acaf29c15e8d2c4a5458e6cb29e2c4a538cbe53a8c469aa52a3e3339)
(k 7 12 0x29e8b3108cbce8b5b1457e83d5fb4594a62052d36333114d72d06420ae2fa8c389aa8c9fa8f1aa1cd1acb05692aaf6087a98a5f11a8f18a7f52bce5a354e534c6698644d34284ad578fd34cc52f9193f51e18afd3fa942bc912e4fe8c9a6294b962b0447b3c394d5a8a3269cc6734f)))
(k 7 14 0x3f99f3b01fca798ce43cd4f45af8a2b8c61a268f0a5304395017ea2460a46ada29eaaf112569eacf9b8d53cc0a530e021eae52b47a99a3cd5e89a8d6ccf9a87ad1652fd052b95c667ce42e4c5295c66794d1c66194665a5c71ce5ca2c42a5ea6d09531672c11c63d4fea579cb69f7b))))))
(br 127
(br 153
(br 136
(k 7 11 0xd51aa5e8a96697f010df53c3412aa9a7a564057a1372b6aba433c899a8a69eccf6683aa6c8d8683dd3c3348d3dcae0a8aae4136974a839a5c8933e6a25454d144b479b0cd59a8684aa272d6a845d84458c125a697cc043a8a75fd17318aab425d0d202235e71513eb785f9fcb68625a9f25a89ab46f946534f701252f3a785594c609ce56c5)
(br 138
(br 86
(k 7 11 0x55444ca09f2e529aa0c04a6a837fb0b54649535351aa086994eaa538a3116471ca458c923546a7afce4bf94e4c453a036106218d4f559fa5a2ac9719246a6d82df26aa08a917f57d16d398845b4cc5aabcc989e20e56ac069aa08264b13255f458eb0d949610e2b12ef414066a244c1182714043894153602470c65586734a9df343)
(k 7 11 0x1561f246d8546585016a9016f844a8c7a912ab79b145899a1958211a9b0aaa36f8652345e8af46a245051af579ae427cc9404234c6676f86310162a1a9b0c6896a8a686a8d24698d7a8918a46bd5e6a72860e531a9daabf))
(br 144
(k 7 13 0x262a129c52ae4504f97a8f90ce51a947b72ab428c2628d5095a629cc405365289b5ca15ca10119d36e59cb04629ea1edcae91d26689ac058a12e4dab5ea19e60ca45e8b93051a1e4b962d361a202a118230602c582b7c7299a3d44f8f546a8495ae60af3)
(k 7 12 0xe514356bd42993557dbe3e47c90b34cf63947b25ccf14ef9a1ab4264b172b0413aab5094e5c98a33cc114ef956b7e530d20a8687aa1b2953d5a19daa26a67748d5504406ef351ca0b172c35823e4589323ac34608f51364592f0d7cd3d5b29a185e91aad262a714e631aa7aa0a2e498ab4c186a6dbf13))))
(br 149
(k 7 13 0x5b88cfc88d2c444df3f856d8e167321a1ac9fa9c53c35aa0d62b4bd67c65d21ec67d8c3d92da1cfe2221a2b4ab2f4b1a9e334d4c453cfc4459a7a846d8e1acf6fa0c60835a1a85a8484a969fa9daa136bd1ac7f74b0c3950546952172cd41496b162212e6b33ca712e6788353d2e32f3)
(br 137
(br 159
(k 7 11 0x7495b2104ca9cad6acc48a9ca0fed515a6ad946a9726295b119688b1ca5b9ad0c41890a346311a835397b4d8b12842c59a4d5ea5eae42349132676829353257aa71418a8f5908d55056542e5a3d49cc55019aab516df22a284ad3165a546422ac3fa2e6af3)
(br 167
(k 6 9 0xa13d50d17256b96533927265852a2dbf210ad6f943354cb15a80b7cf35284d9163fce49705e95d16df608f337d9f2d)
(k 7 12 0x1171521a729658a8116ad7a860b961b390c12d8bd1930d2b517159488318a4a5425fa5c2f46590b56a96ca888ad294c115ab29631594a2e5b6f1299c9398aa5a045ab5be798ad39456b7c418ad45856a2cd34db5663151ca8690d568f97aa628cce4324f32d872d443ce2a7ac651721143458509365f9c88ad0dca07aac4be8b79cb6df3b)))
(br 157
(br 140
(k 7 12 0x489924b49ace55a8b0a54592e53d8c6495a9cac66f854956529629106ace6b6ad659cc1525eba4d522a96a429f889b1ab4ce3d4ad15ad519a6aa251565a0c569aad32ce18a9f115b88a52f54d90ab4469622b5aa3d54b39b784e67e84a5c891929cc554ea30d578a120a53594f050cf2951a2c4a556bd64211656b3c2e4a6ab6436f1095196f45a9e2a5be5af3)
(k 7 13 0x12d32c679822b5f3390bf32c86a629512ab91e6c512a4c5aa62ab6de25456cd50d94c442e6864feaa31460c34a1afc659be79bd422dea868368e2d3aaab6521e74b0a7518469aa5755a8b15a8308d389aaa3a185c95b3969dbc419a6272a7518892b5e73f98c5419c38b7c56b2ce62b47a8a94491556b2d064d472a6c3069ec5115a48649a662a7518a3699152245488d58bd48acc5e721))
(br 159
(k 7 12 0x5cc465a396529b11530466c45721aa5290e5ec65154a55a8b0b908b23ab4f6d31aa5c86097d36c308884aab62b2d4a6ce1129c95c94a5a674d8b91cb2918a72c84729731518a5ec642e67294bd4bea3)
(k 7 11 0x17a9c8bd84d8c4893e5688b1e6cf4b27216f45ab62b311154fa02728a6a8ec60a6ad39417c534d8f70104a996770bd8c97d4763bb85d1330d4e45b17e508b69f1425c9551e4a556a2cc3056dc6224c9655e8b9404569749f15a3bb2e9aa3b7cb42b4569cab94d8a127272ae49696f8aa72ad45986272f545456972e50e23e49796a2b0d1ea6492d4555a72d9d4729))))))
(br 155
(br 103
(br 121
(k 5 6 0x23642b9087549fa3b4b120a76a7d73111529a9114d5fb13)
(br 111
(k 7 10 0x494f51f2414f9668a11f2ad7a88d5cc341cd5a22cad669355c894cc53b4d8a52c456be5eb15083668b127d73111294d55a2a48d2c45c9355698d1e0f24eaa23f4f5589354698d4e1a42da350620a692353713)
(br 71
(k 7 10 0xb90ad1ccd392bd46087aca6727e8b93364b0d24a3a854cb476bc5723e4b166c441a69b9889b2b5454ec56b4d726687eac47c8f996ab456b4deb15031ab6524a456be6728889ac5505162f57485b34dfb13)
(k 7 11 0x4445cb04fd0fd8992942d119989f69ab445426e1a1364fae4ad88d8ce612e630ad579ac5c95a730d21cd3e27e229b698609eb1509aab5fb132223e5363d53ed329dac668cd5c88990629a6d3244dfa22ab96091544dd2226e97a86b20c2c4f943515989ea4a626631364a50b0f3114394d5b43))))
(br 133
(br 87
(k 7 11 0xa1056a8ccb91a4acd12551996a18c14545c8aac45155691150c3bb2e1b23b782b62ac13f428cd356c467f451237e89b60996265154a4bd34d5b131a64a472c954607521e73154943e50e52ca55a0c9368d352ca5fa13952a2aa31cd96f5)
(br 79
(k 6 10 0xed444871159fd35050b960a2292876c4525acb0c0eaed5c88aae4c344933294993f4c14d9c621c919c639a2a9b56cc4087569977116256d362a4164af5)
(k 7 11 0x253394548acc44a6728abd44da2634c4e9625c95a531cdeb331fa264752e4c30bd989055295960c4e5a1cab9050ceb3189ab4568b12b69af58a85c91556c4c648fd0e71556cc430cdef594dbc28586186a12e4ad438c5284b92b5162e4fd354c14d8c317266a6205c942871d673297a97d4644c438e5454298872daf626ad2528a915608ed416722f4ed88ae415b4d8a8a334cc394bd51f3f)))
(br 113
(k 7 11 0x4d41434fab5eaf9304929e611a28a8b1cd3eb991c14394c15184594e415465f1fa609469b0a97489b60b0e7e172a320ae91ea9dab47abf53e3a42b4e95489aa82897e8a1ab51b453d55f151e617ab93354625aad30c369128298a28c8d8aae53e1728d27460a2abd3f4cd0a1a2c734c8794f9153f4a9438fd28b1546ab55f11)
(br 83
(br 138
(k 7 12 0xad3d5353f420e767aa7c2b646989ea54d369d856af50589b7c9989b918ad2246f9469b988f94a5ea494e91114d5124dcc474bd58626a82b7e273f09b187359893f89832df2c57ab943d546136619ea3d676674f8a5276f514a46ae444a564a5eac347b4c618812354619ca30d68f698c311acb0f546a8cdeaf)
(br 137
(k 5 7 0x1114a491abc88a6a2f51f3f1fa1514cc34fd989353d642df)
(k 7 12 0x4ec799d26fd14929da32dea2e4a533427df2f56f8c30f59ca8ccb1eaf30c54059a3348d295eadf82c8448cf9518d3099262d54d95b4332d3e4e4fd1f3250fd7aca51e1fb35196515fb2324af95792917ab90d5919f2cd252f56fc34354fd4f9be3f469925235f228c28d1aad91d155e5153f24220479a34df1be9fa2c8c37d7a46cc5722bc8f20a9f61822c459e646af14641cfc9592b91b7d9b11)))
(br 53
(br 138
(k 7 13 0xa91525295ecb31454869a3d4a4fae44a9866289f5ccac34d5252888a769f5c8e932d5e891be11f1130446b7d729b1529a89f8899a4d53334d5e40cd30d23a91a6f93e7313e50e7e870a521c739d48d479354f9296fa6e625bca6971aec0e761f29aa528f10eaf08b9a89794b7e26ad1d21a741569964fc7e95a65abc528ad294d2618fd58a3cdf948df1625495ecb11e6589f4fe86091a6a768d6fab5f2f5)
(br 136
(k 6 10 0xaf17a27d862255ee91562ad9ac5125479034cd3e89843a3d9a27e8930492be55ead062cb4ed4942f64a76a267e0754d8bd4495a8f37c37e1a76a7e6226cc315a8d1054686f9e74f62a7d82b9)
(k 7 12 0xe93043e53ecb0f966856be5eadf0a97a94a27d723144699aa16f813ef55498af9658a12e4c560c144066a3f479cfc9c9bec18289fbcc9fcd450d5a659e6f9908f30d52b5f27ea3c6a8fd5eb7e6212ef5305311427a98a23caf56be653131fa1869fb58ad2be860f958982a1182b91fa405314b5039a897306524b5337cab51e2bc5895ef513e57ab5960ad6a9cf291ea334f556be5bf0d)))
(br 153
(br 137
(k 5 8 0x2b5ea32cdf2b62a82d04304cb578f53a469ce543479bf2910d415726292d5155b11)
(br 136
(k 7 10 0x24a3a9f28f1f23aa7c0eb1530446a255aaf05f5185f11adf4d88b1cd5e3b4bd2c476a8a828ad8aa351e4546d1014d9465f28a5162a894382b4338eaed4d9e42f8ce4588f1e65f39a353eb915222c870ea4388f37d1a9b5c823cea3e53243a6c3985125d0ea95685197c51b7d8acd)
(k 7 11 0x15aed0a0ab5f2f51e66598a5c852a7c315f3390a950972f37a89b91c149884e572c15360a0f935537310ad6a962244b111e378c550d3943ab5f2f59492518acb172df91c344d8ad4589c9bf414157232c6594156a349b34d5e34d430d54dca6621a6ad1be628c565862d0446e055af91a626cd35b55e15f39394c91f2ad43ca5eb15)))
(k 6 8 0x2a5ea1e6f5508c15cc84569ea9a8a19bf21469254e5a632cad246cd3d5fb0d0b161857a25964d45e94ad35c8b12a4b97a8579cc2bdfb2313f4395f4327657b4d5b15)))))))
(br 159
(br 137
(br 121
(k 6 12 0x2b4ab5ec0dead23cd60fd4852d4d48356a5c549117e8529728d9aa3d9e2c4c50ca3f5127aa84fe5b15a7a888cb58a284a52c4469f288a829aab4d62c4c508d3f4c2788b166a84fe8b)
(br 111
(br 65
(k 5 7 0x568ea4ca0a29cad5ea2c548cf19f35568bd17a46b3d4e5b)
(br 69
(k 7 11 0x1052225708d2f572122bd2355a09156cd5626b0aac56460a5568ad64dde6a2349122a7e93546962ad2327eb267618d3524a8ca229ab257a4053982a9c20ac920b0150915334bd5c814d4a6aa1c990a0d543891b618a8a57eaf55b0b)
(k 7 11 0xa120a6497a46aa448ac433e6aad15a276ad46848ab57a9709158939232c90a267ab51aa709ab3c504d58095b33478c502eccc47b3e6aad4b8910799aab49288d2463256912c926b015398c5399e8580ea4690e319aab49a9356aa0b010ad31b26669b)))
(br 71
(k 7 12 0x1311ea4e9ca282a956c944e4fd969393264b050ad4065a324ad92c44749722c4bd3593a648e918cd3438fe17a8911a3957b1927456a3244b24f5538e90f9439eaad3257799856ba43f4e97aac456be59f3505b25a9a94d5a3d496a84456623c65aad6a8ad888ad15b317e87ecc5192e4f513216d9e10e5b2987569ab6730b)
(br 161
(k 7 11 0x15a6b10e5b1122b6ca9b162648876a9322caad5ea2c17ec56085fcc5aa4c52524a8ab3d5af910e558d51fccf4d8589f26a9fc558ad5ea9c5690e2b5325ec2d1611643c2c7e9aa8a9d27f1012b57aa72dc8c5397a5699a7e8ad0bd80ba65a2a2b2ab64b111363f4e92b4d60c6971129b15a879982b57e8705315d5aaf12280992568fd162027f1154057a4ca9c3550e4c97a56c2cb735)
(k 7 11 0xe51f282b046297a66c44286624e4e592b549abf420c8b2b8ab378a5354cf1ab0b44433e722a75b4cccf92be50ead1ca136e5608cd888c52fc91a76a76a87d1aa829ea4167229caf72a346aa2282a75d233c992ac8b19e5320d5a1f282b042a58a66c442ad8a5fb544957e62bf45789b5c8c3234d533d52e90d5458d622ad599a224442b95f390873795f257c829a1e1667ab6fe67)))))
(br 133
(br 97
(k 6 9 0xa58a9ca3d5fa8f05f3f495b55ea9b046a5b1546494a92fd71a546085f23daa4a447cadfaa11da3b62222aed1364e51551b9582b9)
(br 81
(k 7 10 0x12918b0906f2391eb91ea508a51c466c055a2b46fa94895c8ad0892dae51e8727233845ae49497aad23843a5a9496d1eaf0ce4e4f64047b6f8809725347a6c2f4ed404e55c8b91154857355243011114e522354a52f60264c659a19a7eb8c5e93976ae6620879cc54649fa9cca5ea5f)
(br 105
(k 4 5 0xfd2b4b908f569733107b57856ca5fa2b5aaf5)
(k 7 12 0x2b45fa2c404f69b0ad4588b2f8bf0ed4f93a2f4cd455beb908ba18a53e59a3551113e448a5355159cd0e621da1ee6a4e6528ad0deaad43880cc456bd4528cd305115c97a27d5a8b0b94059a84c8cb293e6092b394ad405aa2e501888cd19a21dab316fccd365308aa7d363d445c555e252f59c84bb942b53657c55822bcf517b31203232622c4a57aca5fae3))))
(br 145
(br 132
(k 7 12 0xd58cd3480bf48c8a71fa28d3729928bd356035d11629cb638cbf202a73d946284e379a5c295c6304e94d84d91ae90af46bcc5ea8d7228c9b0fe876289b13644525579ec71917435f9113545551ae928d4f151922e4c5889fa6a8c929d462c4c515e67ae42647157b8de6cd19a6292513eb9679250e22251a7e98b551072b2c69dc654edf)
(br 102
(k 7 11 0xf30f3a494ec512179ae4a8c9462867ab4f34ad7231464a9c67ab64b110a75692b5c8831437ca9c37d4ec50a37988d6fae6aa3542357221d8af3a496757c88d164b151523cd8a7e9050e3a18f32b58b15222fdac8969fb11a7c04458cf38cb1a9cce53456ccce317a6a9daa2a9cf622292ccca7518b11726495b3333c4cec69da9dbf19)
(br 92
(k 7 10 0xe53b4c11daa337c54899c957a15227d336fcb58a0a399aa4152f392bc5db111827487f44442952e93d94633c578a94fb8de7050e5235d25184f91a9a98af30a731b7c524ca8ca8e761dae944420d1146b7cbbcac6288546bce8b15)
(k 7 9 0x29d2518b491423ccdf62c1417d47191e64949ca2b19125464ad8aa9d462544451956a9c2a4f18c8bf29cad8ac968aaf08aa0aa93f9423f48aa0ae922b25719251fa5eba46a8c97e97b1910574d654ec3))))
(br 149
(br 136
(k 6 11 0x1a7153f43a5252b5a6af0d52f5d262c2423c9f26e662748d1526291a9f23de619ef320a76d8d0623da6b919e9988f11eb9315e62cb6341b34415525e9724c54ec3)
(k 7 9 0x18a5cb04f3106a087999b2524b33828971e6df94c24999337693382a761c661d7c698e915e52bf5c73b94c642c5ea668d307b7aa355e3cc74b0c3a519a6d14749e70982873b8cd30d569a6c64a72c39483d4b941bcc47b8c3ccfe33d1e1fd3641b4e7715))
(br 136
(k 7 10 0x11a4053ad51414b602bd24a8aab43ccad74a322b60222a3b4ad54d164aaf0f374a4a4958b091254659226d198084395701156f3628538e3314648ac0436847174f72556b34b0866d166241632314a34f94f19a8ad8421e8b1922b311a6b1c955a08796b141ee9f050cabd10ecd80931105389a6791462bd161c4d33150e65115b089f98a35e6b9)
(br 140
(br 157
(k 6 10 0x31a3c27c9a538bea30454cd58b249f47873b248922a9f51c947688aabc58bd55a72ba4378be112ad08966b24c6df)
(k 7 11 0xe937c74bb43254166884b95d21aac927c325ea66d4e4b051ce4068a668b1242589edea0c92c55af53364a06f64b35aa42456bd5d22f44693e33d5af5171a78ba3555a53d92cd6fcd43d4ed749053d5be21d3126a769ab4f14a588b121c7ba789521cbaf55683555af564856d7515215cb29))
(br 138
(br 77
(k 5 7 0xe9404989ca2b5932921228692ab5eaf91d2a4c146f851b94ad748e53264b3b)
(br 87
(k 6 7 0x4252920274cd4a18ad26ae5748b92b4f579a34929012b5d21ede6a915a395012b5d2276611b64ad3)
(k 7 10 0x4fae4e32b42b5f279bd411af35c99a3cdea5f2aa4d4c56f8ad08951b95d23d47aa54890895193ec5116194895188d4fae4504da11f5b5fe62ad7989f0c68f0ca64a8c3cd1651b4cc592cec20279b348499a893d58a1bc651e6f51e651a25721d2a95f8a317e478cd3d4ba1a512630cd9a98a1e2a0a62515494d5a87)))
(k 6 7 0x4059a7ab7c7a972f31927999a142f37ac944d8f34698a3a4f34b8468e2a111ab90e326d924d4c579c959b09))))))))
(br 115
(br 167
(br 153
(k 7 12 0xe9182749056fc847ca52354e947901415bf130af80a52052a8c7b9aab67239505609092762f91ea5335aa1da91226ad748d5335056fc64749124057e183053b4cd4a8cd568cd62898b342550e234a93abb43148d274f651c157311)
(k 6 10 0xde56bf547230fd446563e494a5ac117a14ac545b7e26172569ec57857c05faa31425f98a56886a8d72df9195c988c137e42958948c196a3c4b92d41582df899ac60847c465625b1112d80bf646e3))
(k 7 12 0xf90a58cb04848a560c54495f28a9fc3064a8ab8c0df86cc5153f9c72b0ad3162a139496768f8c89cc648cc9415aa532633455781daa39c8a592905609bf1924a3b663115c90546457c544a98a5c892a3d5b116689d22a8d0e94797ebd3361333))
(br 137
(k 6 10 0x4cc9a88b9689b326662708354846a526b569129194a8706a9fab111a7eab51621a96a2d8211a5eab52e1fa4066a316528b5295c4b5524a55a4d52d25d622529aab50620a6923536cf)
(br 145
(k 6 9 0x21a6287ec355a2b596cd0cd3f5423cd8a334fd315065bc588c5529fd2a3f4c565c248c895b143cb362209f96b149ab36120c54fc44bd1162b4e641a361ab9)
(k 7 10 0x1ea2b4e25cc844c61a1730d42652424cd2e62215d11798569728c8f594a22831722c5ea88bcd9f2b19a15a797a8f5829350ad315ea1ecbd5cca61a19a1cccd3c87967cd4284a92c467ab5ea5cca6323548098acd09f3c84d9e53a46846a3ca35e833d3679668c162ae62333)))))))))))
(br 115
(br 111
(br 100
(br 95
(k 6 9 0x232fd4550d1aa9b21a2449b8ac4c073a2c8dfa2f494875a2ab62a17a3da2a7cd1449c9e1aaf050e469d8689d1254ec8dfa4941f4954593aa75e84ec949522691a9dab09)
(br 83
(k 7 12 0xfd0bd91c6491c345e91a56c5480a3228ca58acec5688b0f2b58690d117156a91552cc41ab318882a46d22e7ed58c895a3e24e6e8f27e45b562a1333748c4c97b2f86b346698a6aa024861a22caf8ac4c27ac58893f8c8ad262b535521869012769fa6c99b1428e77198abfc4953a495156694a334fd24a8cb5562234fd0a30fa8b1b5024ac657b09)
(k 7 10 0x3f50d14ac50d58a94a455fead19a4548690b8abfc48e1a26e9da2e2a435f2cd2020ea8b1e62aa556a8c92892a4709123a2c65fa26a1325fa2c8cf986892bf5010ff44a4660c649ca467cc349288b252936093b21b3580c555aaf)))
(br 128
(br 98
(k 6 10 0x1cc39acc51582117155392114a489824ece52d59c4c9d94a2746d2944b6229db053e144889d5131ab3b59ae417260c465a41642276ad8a89d8ad99c554eff)
(k 7 11 0x135226ad2942334513644c98c7cff5d08ccd67e8d26a51ab44c4b39ca130d6aae42761a3e55a166af425fa22b138289fa5efd09d99a2b1325e4953b0926218e7eb96aafc09356a962a0d146bfc968298e73317e9346abc4851f46a16a58288c956b9172bf2cdaac1))
(br 86
(br 138
(k 7 11 0xbd3448591ac108caf6522f66e3046ab154b3b4c453860a3e668f8af9bc4c182ab528a33e52213249ca468c355f27047957415281166da08a74de6aab588b0aad0d23e9b157277c89acc445939564da1e66ab10db416ab340d64d94f1314ea39d9353166e24ca39393d4c462d543a99a305f3614e666ff)
(k 7 11 0x4a44a5455792d7faf4f91622bd7a2f6522bcc52f4cd85bf45f9515c92e51449c53946b991d4455966519514b52e45cc57a1673919a48e4f5125e85848d464e42e5b316a87922c3f69e2bca393c8c44d7a97139898af2464eb39485ac9cbf071968af93b35f30d))
(br 149
(br 138
(k 6 8 0x26ab315f4fd6a9b1824ec59c9da214f3b62a94254b36089b15695295a2167271665392a68d157aaf1537ca22107539a873578356c66320d4ecd)
(k 7 10 0x5fbf412a92859a568aaf5e929354c514557af46ab35fb19035556356632d5c82e65a4c94ec57f84fd1a5898c3fd8a99099254b939abc25a99cd5a25caad9b110ab2f59a1aab913226d2d6aad453af66213e53ae44c97aaf91853b34bf7c8b924457a9d670d))
(br 156
(k 7 10 0x9aa44a52224b62a4dd271364e95e7586ad42349d8684c5372d089246622249b59c35aab90a53e64a2962a2bca515e4f54aa12ce0a2e5aac10672c44ca227c8a2c447cc344dc54eaaf688d52321d49198a47115cb3424f0552911435722e426d6341b34232914593b135384153a415fa86a448a89d82a948889186ae566c5)
(br 79
(k 7 11 0xa51278687f9c49ba6e2ab52164461a49d2326648e5b112470d6aae43442548368a962a49d254551112d5cc65aa11aaf4248cbfc528e64f5422ac734f52d6889359c9e0ac10733562a4650d1373562a2760aa59390d1338c936485334b69f115c82e67e60c4414e5cc45059f90560c8493a77192664166e9dc55fec5)
(br 72
(br 170
(k 7 14 0x1112f4cd1235c84d52346ae612d510362a3e0c15595ed131455afc49a3eb39387fb14629828d055cfcb33069e398ab44af4cd8cc14264a72958a669192fc2acbf93a16d105759b157b1506acc5231566ac9d7e1672762bf448e6a4566e978b92fc49ace4f0d)
(k 7 11 0x13118a5cca4688bd24e91ae5aa48cbd7ec2426ad13a64f0517262c4442d7a17345668a2af4c57e855cce0b1904da9d8a3146295da21615eca44a98a5e99b4126691d16322fccd1565997ebd98c5451535919294566e172ab2bcbf2ce4f0d))
(k 7 11 0x152a50454aecd2ada259845c4c8abfc8aa1a47d2324644cfe32cd53af44d9234fcfa5293f7f8a52659a29566c51053561255893b454ac117a1418f91f9f8a329e46d58483e91a28e5ad588853c8c9aace1ab9))))))))
(br 129
(br 95
(br 51
(k 6 10 0x15a495723fcec488ab849091194953eb960ccc07694182b05726b4f8fd3e423572414fd48b0557270bd4d8ed3f4e55495b2f0bd4d8fd3a5116186097a445254eaae1221c3b50535a7c6aa6d733f)
(k 7 12 0x127156c1119445721256acd4495ab29226123a464a644886b24c875cab6622b5f20b935a7c9360d0c4c92244891989f23e4c14989b398649cb094590d1fa4c9ab011fa6ab24e53fcbc768754d4fd4957a434ed3f525369174bdca4ec92c4d178a9251cb2f7c86ac247691a414d58cae5828f))
(br 79
(k 6 8 0x52bf49db54b50d552ab47495a465aa2964ec508f1aaa12b48286b9db154a28612c1123749190e3928a38ccfc51a77236a86293a56c94ed24a236428cc1582b9)
(br 83
(br 151
(k 7 11 0x3f50d33488a1ac509d7e886a658a14b3b1464b9173144c9289b9ac257b012629d9313e626ad1092957a2b57229486a12894fc2f5467ecc586e51fa3345ea6cc35193b13b135684ec94e53f50d42532c9)
(k 7 10 0x3a4fd11344515b78cd30e2e8f07ec551198a321927f928c915ab923288b3509a184264a9d17a66b8cb92125c8c961ca4f64242f612c92e43e55a4444e9c72564b349c8cd3f592263391132572b0d473f))
(br 97
(k 7 10 0xa34fc8b8679ba3c0f94e93c4bd375299d1e6b0de1726728e7e3046898a971826f9783b572670cf013951e93094cfd3625ea5478e50be2233f13b2f4daa47e9d2a56289fce43b50d9ca032f68880c9497cc52324a829da72cfd727f)
(br 81
(k 7 10 0x324555fa82b041cb0d2b59227ee35ea6c718fe1cb3113b7ea32c147a94344e34058213647c057a21aa164c24455c65a888a2ae3648771bc8f24a3e4de47a4c8aa22e356b344488ca948cb051e1da4ece501394feb9)
(k 6 10 0x5eba4d5172c112e18a5c97ccf3f022b5f6299e763f4d5938cd314b9a1866b144a5256aae67e7f092a9486a4a8ba9f311fa92a2e9bc557a1ca5bcce3fcc572464fd232a5232394ed27ae5828f))))))
(br 147
(br 81
(br 86
(k 7 10 0xaf3293a71bf430460c95da14b614f5257ec5c2555e559fe495722e5ab1926e26ec1334e37e894b05d227c4ab34c10f971abe4b150ee3e5fe4c4d11393793f6313f512a8ff0deb93c8c919af94e8c90875e992b31ec92be55f0d)
(br 100
(k 6 9 0x4550d24a495829514a6a97a0af197e8388891c56aaf86acc3546acf52515e92c2c6ac649ac25fa1f29d2be1aa1)
(k 7 12 0x1d2bd23e378fe74ae47ea0a1fd4a3b572c10575990d1d31571860bfcee20ac117a232fd45582e30e37e8fd41582b310d978ed74b44748e36aae6aa911191dcb894e0a274d55990522a16681829da4eba5a23b4e91db2520a2261a43632d55ca7c598fd15f0d27413a9182b04cd508304ee4a4e230506ed15e2cd230d6882253a0fe57a259b0520a688891d4d529632ed16644c357339)))
(br 87
(br 86
(k 7 11 0x4cc335324357a6b10d2e42963286d0d13359253e476a53191fa92c56665322a264bd86b8c4b8de38c2ba1a7194d0e264912745ec34f6b3071948ed49515a09257c9413e59a21a716484bd670d45486a2af9689151d51712a2e4ea1d6c2a5ca58293)
(br 116
(k 6 10 0x52accb9095295357ea2a26671c6492c2d7a12737584b982cac30471b0dfa252c32e5da186599945f9668127460966b982a441cc95529da126952e4b382915414ed2cda29f)
(br 96
(k 7 12 0x12a5084a8e26b2127f6888d5c8a10999cc9314d1ab99cc148c919126955f88cd7482cf54224c48c1572e51424bd3968972ed166504f92f52a508b39b9563b57271c94254e61c556464bd20a94a5566394c94dcab4a5422c719216a0cadc6fd)
(k 7 10 0x109394167554899272c344359224ce52f45861ac95984eb257e1d5c72517a504914a9252544e9c41ed023887b48af43890d48b25664ac91334398529cca614a7b59b254213a710e24aac41edca1ec7364a8422515a4a3286a457efd))))
(br 75
(k 6 12 0x831fa3fdd2c30e9354fd598fd7187eaccbe126c1126c52cd3e35461ba5fe671425687720d8a1c650bf4295c6e9619ec294cd6295a0ee7f3fc7eb8d8630482a1ac54fd0c7288995c48a4d672f)
(br 63
(k 7 10 0x152528a57eb1460b44588ff22ae3548e352ba452982b91aa4146aa85823fc9d20a4e9fec1688d51ab054358a287053a421a8294d12d55ca7c2958a14ac57e852b1471ae5aa1053b572670688635cc1509b1d0d82ab1720b116282a8612fd13a50886a8572d572909648c120ae915644d4382a2a247431ee1ad514255bf522bf)
(br 79
(k 7 11 0x4544ec25055f88ab25050ce4ea958afd166274ed4157e19c9d629055cba43a4fd1194569271255255f9234558a16691c250d41572d50c52562a2560a0a6c53446aa771942c62c154a7f9053545092afd49612504d53b48fafe2164d3b49d3dc1572c1)
(k 6 8 0x1832f0b9609bc74a1c7e9aa3fd82ab084bf47b378e5272c1043ae5cad58f8e397acc4ea12255494887ea0a91748ab2cdaa1fa91192414f6930fd4897292aad82bf))))))
(br 153
(br 81
(br 92
(k 7 10 0x7b11e8f9fe890893060a3b43db36227120a14e7b1da8988aa4272c1379054f89c9829f9bc4488160abc82a7c8e252c147c2c488bd334569053553e470bd56a9cf64d42a9caed20a6ab35120876aa7c19e821cd7a8f5286aa0a8fa72e52b58319)
(br 102
(k 6 8 0x5ea444a9128c915465c642542c923247c6acfc9cbfc389a2af8a8870ee53bfcaf11f439fe1d492a6a71579449f92d7fa5e22ad)
(br 100
(k 6 9 0xbd2129522408d88c55fe13a5ec04894655ea7119425ca28b19183097ea8405954c449c9a62a3f51908f9d9ff155291128b1906523e8a7fc555ead)
(k 7 10 0x254af88a7cad1a2233157287f9dc8f22ae3344465aa579fea78090b4648aabcff56af45063285847c66761fa974549f17a6ac06123a4a12168890b8aab5fe46434616284e37e8bd396327311a4152585a326114a4692a3f5c66888ca1646d14ff56c555ec1))))
(br 87
(br 151
(k 6 9 0x1355ec04609a22a53556be43f60272c24689723f60249492ab593110e55c8e5608ad668b1242ed9d820582e5948fd2265c8e2ad40439b957a1fa7299a5e9828f4a59319)
(br 71
(k 7 11 0x20a72b044e582305d31325257e6a3267274866992a57e84a4e6fd252e5415831907c9c45290560c66bf251da9292e15acd7c846c149291aed09539bf583110324cd5490146c444148d60ba525182648c9a28ad66bf6be056b362274aa418293569a30b0e65e99266bf66f15)
(br 161
(k 7 13 0x1c50e33b8c3f4a54394c3a4ad1545697a713f4cd44856984cd52866b8d2e6b17e689fa749134644b9131156a4c82a2217a2b59a7129d3a2fcd1226ad9484d63274882aa4cd88cfd7220a66c45fe7b0d12b476a0ab9498f624a729da4260a93056c64aa3891a7b308fd38d2ec1)
(k 7 10 0x1c6bf2517e2d4ed6897256c4420a8d6097a1cd7ee90ed5c915568b925271928bf20a94b04b911956a02bd748cd16a76afc6693ad10ae3353a29c537fab4274aa38905469522b59ab9888648c96689d568cd538a15fd15fa7b))))
(br 75
(k 6 9 0x84a7c6098a7b23c718a7848fd35488ab59b3f2028a882d0d8215a62a9daa44d2174818d5acd15ac12863d87317ccd558ad2454ec588bfc0f92758a5ec4d5a44cff2f6032f)
(k 7 11 0x6895aff0fd528fd608fd445392b59a8f0c97f8ad125728a53fd5abd0fd849159d95f899fec947894a76c915a64b343fe0272af65ea7052c948cb54fd22a7fab59246476a22d111ead6098a9f11e92844a44b7c06221529110ac1978e94445393e4fcced53f43f525398e9444fda7a3c72cbe12217153a43e90b4d55a4559215a46c5603114bdfebf))))
(br 159
(br 81
(br 102
(k 7 10 0x424425195c9c7253f488a2a48d31465fa910af4494e509194444d8e34ece241c55a21ec4b4f7111063a8f7055cce44552a356321ab154486abf54227292c55c6c90f64b9f22ace37e837a6caf1f2872acff38c858899a8289228754b562aad)
(br 97
(k 6 7 0x224b91423b573390fee522a3f939324e58fa6c769fa648fd4e48ac94949395cc64989099790992a25caa7)
(br 92
(k 7 11 0x13b0512580af48295d6a84664b015ec24a1a16354ad2168ca2355278465ab632b48290b5ec04c242ca7a0a9d2b482a2240ad480a0a8ca940ff114da1620632d59c9053b4a51d2bd2321667588b55532d0a797a4a2332941485bb5824d51723f0511f42c2491a5a94c2c0de81768819681d50f1f0ea499bc40a9d5242c65aae5)
(br 100
(k 6 8 0x3944e5c6234ad6ac546a89db555a1fdc6a522a1caa12b4539360b26556c568aaf10b272e32229ca9e2aff17a7e9aa17a6a9851553891a52fd50925355c709)
(k 7 12 0x13b38ca5414ed10545471a23094f95ab520225271a5c8fc14d54552220c9b9aa1fdc6952b54a1caa12b48ab8dfe4a43fa848a895829dad111a949fead08185acc7e89c95b0b8ab8d5ec12163562a47d4a29ce315a538c34524b155790b125136d580c7c356321154d89745632d580a9e124544555b0b22ae32428aa9dfebd)))))
(br 87
(br 126
(k 7 13 0xa791aa48095b150a791840a0297103155988caa42b68b1571af459926425c61234ad19a28811d49394acc91a52e34b8e304697aad255c617a811026f59d162ac12022647b5391529c8aab5094988aa2224c7b949948159b24498915f8911954e508e54a92b126b328495a461c47b94a9d02254a14e84b9529cc644ac55c6c30c95095a4ac8aab5c6cd)
(br 116
(k 5 8 0x7fa8b11485090ae5388499c7b85acc5ea0a14ad13062ae32561c70512a8abb522c3)
(k 7 10 0x3b468ad468a74649a2cd20a0eaa97699ab92023961227cc94047687566b4622212669fc5e99a9b92a642f602126b907b49b362242c5cc65ca1234968a66994ff19a2f64ae38aab48484aa4e0a21261454fe30c3b490c15729338d1a16657246619ac504a7ca5ca82a4ce38c84a95a3945cbb45cc168693109338f6b338e16c1)))
(br 75
(k 7 11 0x4550b6aaf4418c171a94718931aa60b8cbe22274c8441af54eff0b37481f5fab360848e02a71237ea5eb35ec247195a1c6fd0bd41b541fe6a9c62aad53b3422ae93f511a29113a52b1a24b4fd62ce49788cbf58ae5948fd4453a17dfe0cd9ea322458b110e5949114253afd08148ba54e18a4d45aca62a2332b82ba44650991bf5c6c3)
(k 6 10 0xc184a7c354e384afc419c624c6498ae34f871c257e671093355b1aa7eafdc63542f4fd354e35f8bd53c26467b12338d4f2f))))
(br 165
(br 81
(br 143
(k 6 9 0xcd1e47ca74285867f972c11d2829f22f6032d1862e5662b50b60860bfdf23e54198b94829aaaa8d519b256486097ad580859b55cb0915a4b50939536354ff3955315)
(k 7 12 0x121056ce54f1509ca4a7eacc92be61a19af91fac1888fd27caf14eff8acdc5397256ca7929252f60221272a5c45a121fb2972cc47eaccf9868b93f48697268ce4ad24a2ce1a56b250188cbc4f95e17321a7860ca521455ff0b0c93f86888ab254e7f0c17e9013262a225ca8f6190114a60cb423d82e55c8a51926895b15668c1484609672d1113a66a85c555f17))
(k 7 13 0x24d0b1860508e74f7eb0d1f17082d0d265388094f1161bfc84926598fd0cd48c441d53b0d42488a1a182fd8b97b0110d53b95872f2165692126f15748b31f23e65a8acde224de4a3d859c3460c5c24d5b1520a294ad8aba4216b30eaf94147cb365a0ff49ab456b362b110335269b42e6e2ccc38bc951e213251869724aa508f1a27f6183fe232d1732142526c1a18e51012b65b111f30d4265eaf))
(br 126
(k 7 9 0xb361952444a5216c139cac618478a564ce5662844aacc254a1a2b04e71726e6195214b012547f42ce7231c621b3b2565f92356d162e505494054512971b0428d4ec99bc542b62e081445c7159589ba6c86a9e46cd)
(br 156
(k 7 11 0x10d172ed07556935528a35ac54285197284dd1753a8cb38695ac90b5394ed3f8b928d1a38e3220a76d3e16c120a86a2a9190d414a911553a366e1ca3fa3ca78bb0c5387b1378aa3da25c88c9a29bc55235183dc44f91375193771c555acd)
(k 6 10 0x3049b882a44ad8bba42a566344952b5820e2914047188f48a55862a5722e471ab59b1110d16a66b449198266ae62274c844f6562b46893556d1438ca356b366e22f3b18261cddd315)))))))))
(br 147
(br 111
(br 83
(br 132
(br 100
(k 6 9 0x3550d1325e9254e98a274a36a9441c47d254c62c2c5419293550d499b4315fe53451cf61a6a92b4f53a7b1425058a494ca3565614262ca441bfc3faae7aa5)
(k 7 11 0xb914a4a4ff4c8b93fd1a3fdc2c50f55897e5c8a52358a0eea318daa2e44cb14498ff62a347a9fab111248d8a48d7ed5aaa447f83d5569d1c30d599721aa9310a3853a831c24cacd8a9f0b92f5064d4d559cac489465591a2e43dca446c544cacc948ff2767aa512248cb0c551ad562862d84a68b15062b194c4225726a957250a5225fe55cf57af3))
(br 134
(br 87
(k 5 7 0x5ca443e526ad043a24f9518afab713112a33d882a25153e526c9)
(k 7 10 0x29b2307b70a721aa7f1aa9198cd415ac9b2864a45ab29042a0cf64151227d291233559848d8c214912dd0e47510a3a68f91f329a1a9648c3269af9056a16ca7cca427d31a58e12e47ca444897283a6cd6c617a831f29127c146467cab6a27915a5545fd366a20d0a18c64a0cda192a324682a0c82a46634485c99aa2af49f0fac93d8b93349120a70a7c7d5985187d31b2431afdf29d))
(br 138
(br 87
(k 6 10 0x2b4c92f546871623cde232502fd192408bd33424e42ad3488cb241a526ada08935889ea945caf4cd3d95428d0e24ac94f4f62f4cd32526710f15188cb24f33d8813c4ff17a7995d268d)
(br 159
(k 7 11 0x2acb92c2ff0ff5e93e9588324d5a850b0c8cce07dbba0c56906611924195a791664199ec6354b10896495a633144a93e711e26a9728d2dad45f86acc519648d52ab41584358d52dc8c499669f62833dec59883106ab33d8d9a911725e922354b12f55a1fe6ac64ad6489117aad324f2a3)
(k 7 11 0x64a94ff2e44a4fa7a89aa357227a5ea248d52ad45e9023d4a52e6823d4a52e5e285262cd0c61956626acd41a4435966318c54191915b292529a97af10bd7996641d050a2e498b552913d3d682ff3f8d51724895a6515ac919a5c8b95ea0d46552aaa6929a183e65343252172b1b093578d342b48cac2c548889106ad528bf7a8bd5c8ff66d06c679)))
(br 130
(k 7 11 0x652acff193291ea19cfa4697a4646497a897f8c92f4cd558b30b38cdc4489236699dab511fe628ff2ad9a33462a3462b55221aaf5464408916ab16723553e5846ac947f94a314d5489c21f4e113e6aa44cf3d13e3fcf62a4a3335ab1964cfc294bd948f3232c9408c93cdfeaf062d045fb55224f8cd31672314449f22ac7b5087b70cf450c95924f492af4288f613e9113e6abd56652b15e69d)
(k 7 11 0x1250ad5064af1139918ad1726ace66a7989c9e69d0af52ab652f5192386720b7399193d798c92f45e9925fa74648a14eb566afd1ea7e97a324e13d419e46cd558ad2f4339622148d2b5c2f55c8535eae1246bd78815e899eb34589c2f57f815c8162bf4408f37e95af59487ed953d13951d3442953511fe7a9726699c24c31a1c4f646949ed524294627b232cc9333cfdab19)))))
(br 89
(br 73
(br 165
(k 7 11 0x12257ca4d51aa535f30d1aa8c870cd61a274d51230d82a7c949298481e471709233515a6aa5f298686aa7e0b55129354545ab25849293c4d549632f321a21acd2fd3a848cd2443e5354a53a60cdcef0f)
(k 7 13 0x454c1424af10250466be5562d4f531462bf4bd232ad949aa67102789aabd90d306afb566a0cda0a050d3560a3565e4bc2bd3d5f948ad2fc6a9c29f17a9b91912f2f653554dd022b4a52f5e20e2cd6a99c3e69a20c912b65207157ab57a2d4c535457af4cd7995ed61e2465aa95115425ab2509115aaf8acde765b))
(br 143
(k 7 12 0x7b1ccce3cc52a24ada64ada74ef770399c2bd3d86293a112f366a048295a7a87362a645c8aa2e58a255c2bda09354a5621a2f522aad156cd7c839c242058af513a4a912cd1e6b96a9bc091948f579c4e9ea5a76454b10ad2462b3518a7aca48abe4454f9449194ab56d657)
(br 63
(br 79
(k 6 10 0x2e4d51c25597225ab96ac249292520d8a65a8a3d4d1559ab05156789722e5ab15048a74b5305f226ab96a8918289aa748292ac10a296b15c30d)
(k 7 12 0x84bcc3546a9e46ac2512a516a204b16694a6a909434aea1105408b15c83ce5ab1788758684f4c63ac3c7a8c19ebcdaa951f26aa26504496c6a5a9e2254f6abcca0a6b2b848f1131314a57eca4f90a59e94198a4ad5878335f2831d61a9d22a4550d7c9155890f4250d978fd1fb09434b1c54ae91))
(k 7 12 0x1390f63787b338bd354ee8906f82a1a8795a992ee2f4de304cd7ca0c1527b338b13e486cbcee9113a385724d4f941460b861a6aa7c89a1a1c486ae53e2b470ad4a50e166982a103065a3ed3e1226a94cb47d86a7506212a52829db842962a868a566be4274fa274a36694a4f972d544886af36322a86cac3d8a52f5073d08327e1b3713f4f4a89aa7b092531926a4f8c17cc341f69aac941b1c552257))))
(br 95
(br 73
(k 6 9 0x2bc7132d130f9305424e8ee2d49d43c3c7c86ac4e7e384f99690b44d0d3e53a504494762dc2cf9578e13e51510b70c3582ad20a7ca7e24ab13c8a12ae1212b0d354ad6090d21ac13e53a3e55ec9)
(k 7 11 0x10b2667b15a4e94c1faf15493a64889c7c44e826a9f29d5698c449f23550f1f291b254213b3313b23569cc1927b8988d2b4c9299230a0a0a2362b454352a4353b3339abc22aad0d53e4ce354f943a446a91a4e9fc454712e55a3fc8ce62749118c28a2a870869fa8a9e5225790d4153a11b1543505609ce66ab))
(br 87
(br 101
(k 7 11 0x22a829ac4889924495234b6771ec438873587aa1a9121ac93dc4c91870a531919294c546488d2753f05436665312a8684c91aad8a8ad1fa92a1b390ad284d152cd61613a42d1a67182528992828d8aab48ca0a2b62a86b2666731357ea0a2f884bd485bf44f89d64c15123245c9a24a55a44a1e2a22b3347c7494592c2d4aa3)
(br 92
(k 6 8 0x244812c421a95709154351ac107b4683da3562cd2168a9094343d8e251c55221cca35692511223c55e6bd)
(br 104
(k 6 10 0x1c4950e23c52b231024c96256c4c56d434cca6ab0b52953e568a11324f9f4899b87ca749f389151e30b23215b458accc28b1556c8d2a7312a488f92955aa312a44d5a54866ce48a9827cab4e293)
(k 7 11 0x8a97a1269f82b042360a2361a44d1942c494ee4953b054359210e3bb24424ae8fbcd9aa1070a5449616a539843a9546455263e4991f252a8c8694a7c87cc35c29366886a24454e292a1c3e61a8a87c95544c3515ad8aaa1b5b496167321a4a4f18aa4d921c29f1154351a1c31914aa2c550d4a9cc928571ce2a86a4d82ad))))
(br 79
(br 92
(k 7 12 0x4655b2509194b35848e18cb145888d2c43fa9612f51823f86095b410d12987515d0941d34f352962106a52344191aad9ac541a25191851954791319aa74418e6c170c349fa46089518a67f56c39a46305e66b8492f0f298cd4c12ab238687328ca6a6a91a765304d2827935bce2ad5)
(br 101
(k 6 9 0x254894eaac3d83ba46468a87b455eab110d13b41709fe28e2aad054a0ca324dfe2c53aa512231505435c245424cee41c154ac1)
(br 98
(k 6 10 0x3843550d44a2aa31c29d13a465fe6a8d53fe0aa920a435053da2a0da3dc15ea2327b70ad49ba4a4a890a12ff27506a512220cff1070d232b570829a547720aa11054e90b39a0d4ac1)
(k 7 10 0x534858694d8a841c35fef907d1de6e4151541a946a9561313c93b0d107151fa86b8485a2aa556b245290d424910749dcff829aaa550841c14b50e63b814d1a8a9cd2a4151541a95a24548a9cc8aa9420c739287fa4c85a0caaac67386b855ac1))))
(br 85
(br 92
(k 7 9 0x334348a3244aebd122b110a44894a470d48b548a87314aa3968e113329a34f2504a19e68d1e6d584a1c2f4e114b413552a22abd22ad548835647194245564629b1f79c551a670cd35612334a5354b1a362a23448b561a7f)
(br 101
(k 6 9 0x244952c6830c122aad99a4c8c9a27a87a9354894b1556a344554a64870ab44a95a44b24d22b68211252a2aad46a1c335428691521ac132915305a225282a0dea3d515415127f)
(k 7 11 0xf94385721af94186ac648ca1a552fb24829aa52b04348a37091943441c552211f4199d4a1c25299c21ae1349aa7ca1d921b43cbe43694a384717ca1c294f941926676688aa443e61a92b8424ca511a5e9f2918a99d82ad0fe115529f28314a4151a24c831fe957c99c2b4d24689520cad7ca1d6a12a6b0a6c550514148bf52a5f0ce294ae49a0d7a435054242f62a2360a9103fc550541a9582d1)))
(br 81
(br 86
(k 6 10 0x2f515041b3592f921a196fd4361632c649aa798a8c97c84eb848aa1ac9192f924a5cb5512344790b99f8b9968bd3cc2d4a872328685ec352235486b25121a286b3486b25f2354929e478cb54a77)
(br 100
(k 5 10 0x14ab52848a9050579fc65154352227f1913b0d7087784905454585253bc254ac5)
(k 7 12 0x162cb14a2ab14b9089216a565887295a223490a64274f6e12a4a5628529c2c514ad15e881216e12163e90b4ea948f8d185af452ce572831fa7aa2a4647fc14d56282bc6491909529dc418f1434bed15e8b108f97c578caf47ab548690217d7a43515425aa875ca442d43c4be52af5a2294a0995293fc3ba7491b54949fe6ac65092826ac558a3d4d51aabd4242f4f284c5572f3)))
(k 5 9 0xff829dca904e983339ca1e64ad43f4ee1fa7a9dd2264ac44e92d274c13b860ccccead))))))))
(br 87
(br 121
(br 92
(br 61
(k 6 10 0x11a5f04169f4d1231529a1c2f48aa328d2fa4c4488caf5224e94d4690f1f0cd3b5422b4ed33452d66bd49955495134253a1458cb94f5455224d4ed29af54551a571c24e86724a651e5124551aa7)
(br 73
(k 7 14 0x33643054248ba423b6321a6bd0817aa36122428d82d3419d7a6695517b1917a2aa5f224908d51a67a68bd929d22c258b34226c22c632bd388bd2355b15040d060a1c25b2325d119979c57ab30e17285548eaea360a2b505455dac1)
(k 7 10 0x912ac608cd3b512811da22446c5472a0a76b066645472a0a76b04b38fa7c2454640891225563b53e469bc2d856d04a0a362a23e7196cda076a323e7196c3845862a8d999c653448cd59a1c5e8f54151a414e39182b68258a54389d256905535410e335b0a362a414ed11f82a358273)))
(br 101
(br 83
(k 5 10 0x282872c64b1094ea5225319b184ec243b56a5694a4695319456967b)
(br 143
(k 6 9 0xa19ec1410ecd78a322049d82acc4a5ca7689528a8d82b0439843962469ce760894e9570599d3460956162469ce7715)
(k 7 12 0x8d27416a1c4e17aa0489a327e9e28aa34b69721208146a24958c89da362a730e5509094e9ec385055063212ac18a890c147093d4d4b0d34e3094e853d0e3b94c234caa0a2a7355829efd7ac247487b7ac147a95556c544a8a17695b1994ccc4f542494fd0e5335c3090a1274f7054485b4250516f2da1282bd6460992867ae53b44abf474c15820829ea814aca4f11054fa75664f4891414a6c6a5bd62a7f)))
(br 83
(k 7 12 0x1f2204ad94a4c448389c6890fda0a0496102b35188cd34b345482a32242892b5198abfc2b64214b4d8c8712b62af138d2624b1541491a9b192128292174a4a9d1238cbc4f6bd1414be522d4fd2f5e216a495054ea245a97b191153e51af508ca25153e50ead519153e40e26d1f5ea56ca49295af1498fd1f491c643ebd48c9557a95b291ea82a2aff24a56bc45095a92a74f6c9)
(br 74
(k 7 11 0x225153e47f9e228b412c4f17488a9fa57274464ae49bc5662aafd246528b195d6719057235e21cc55236831571af44694214681284ad033a36122f48d2062ae3a08f949414a598ef3d495c709708fd227551413e6273d14a2ce832578b347487cc544f9f30546566029d05d3054541ce3e49c65fe162e928c56a4c4650249ace521557ec24504a6a34b17ec642f499a08296934d5051a2353d7cc55c6c1)
(br 86
(k 6 9 0x4a4304bd4fec2aac54788c994c645062a528c94e83e5929347de221cbd71c942b86497af12747893b1f3d89d3c52713)
(br 80
(k 6 11 0x21c9a94a484fd4f51972a0a4a49e8af137a8a52764ac91fa7682b9133b8feab232e37291382b042ac7b156f5899093f4b50f6a5a48b32ac1ecfe8fbc64acd)
(k 7 11 0xe53f422a7ed26321cc9392af44251a28e4acd13a5e8c91eacd1d2bd0b560ca466bc474850502f566a76262249909371ad41f5ca465fa3f4154a93ea05eac9054a05eacd09124de21271971af69214acd126bd0712059a9d07d5289d2959af114a28c935eb8e4ab3)))))))
(br 101
(br 89
(br 112
(k 6 10 0xa09029512aa5216274f67514a2e4fd3d50d4ea7c84a162561a4350b7aa44225fac91fa47d0b9b8a5256525c89ec144a943094e89d254439faa186b948c87b15e1a8f8259dc32a1c731ee16ad)
(k 7 11 0x42c86a32c30274b3397aa0410b74c3d6a21b0b5684f87356c2dea1cc90a1289a750d14e8f88785ca5ca991ca9b8a0ba4f54e887922fd12255616f539652a50ea42e6a216e94344aae474a753e09d5cc8432a1a3a53a5c9c44cb043d93e2166543a85cb051fa282871ce6e948a12643b90e918694121a910aa548a75aa05ea42c44932b510e4cab5e2c9))
(br 97
(br 114
(k 6 9 0x11260c95190e944895608e9529cc45432c167a415d23051592cdc295d21c4a53052b2912e484414e19ec25122264a9d27a8a832a6432a74f61c49d21653a652e2441fd327d254358fe651dd830d)
(k 7 10 0x10d26a8a886b8475aabf494a163462a3c6323061aed21a828ff4352a4e84ba84495129d305da4154a9f0f1668c129535828509ec4e8ea9710b94a95fa3450514f19768ada5cc186ce486897455e30f22a27a898283da85fa26a1947d4e96a7b3061ac9))
(br 81
(br 82
(k 6 11 0x10b102216f54651a9508146a243f4ca750ee42d057487d20ae94e8f57fa7c42cee9107ea0ae144b241e49121e52216f57f885d04ff454e6ad)
(k 7 11 0x234910fd1daad9a9095aa0a5108d21d222359221c9f2355b151023d4fd4151a334ed3f4ea3f4ed488829da95119455dab924a8486748e0a9d4f8f127c50b847ea2a8d5691527b050b29abf41d535569154d51af564a2427e0a11a9f4a96a21a8d5689f23e3ba4446ab5dac1))
(br 57
(br 153
(k 7 11 0x75234990e23e95a9d25e24a7ec2c70c24555ca64c169a892163f61e3f494c64859c30d56a5c7a9da216e17e88cd1456ca4f615aed14256a32e53d44f4f5a6bf68242c94c3c40a4250b95d2a51da8690d5688d648952648ca1a8d72b042b52e1d4609a2a52c52a2c2e5282b0ab53217e7a95b4d5851b15)
(k 7 11 0x494fd1554969b05252294b13593b0f5396df414a4af1911a0ae3fd34f632482a52e560c34528ad4c9624682b2a0ab50e692c4d62948d0ea5291a58a54ae1f43e9728d254ff150c1295592c672454a52c456915305cb61a08ad3242e69a8d2c44495aa7ad4d110d3490dac9ea990a1346527fa966b0b))
(br 41
(k 7 11 0x94a82c14541618aa34ce385052ac55889212913a53aa5252c13b891234828e2709052c31546a249aa764ecb8dde824554194a950e50535535052e497c345093248ca4f7330729dc7fb787f2d8fd5845554f9ac144e4fd58889b0c647299a13ae53869a7ec242ac366723)
(k 7 11 0xb0a724c89f324a51224aac5fa23286a44891ca9ca55c2216f5464539230d469dc709da869fa53853a04294b17e90b7aa4672274a5265ca24478c553e6b0c953848d549493a86b24a6919435fae523339999ec2ceb5c54409324551a972d94142d232ac8115a72a64b1358858c92b54f234548acccf63f4294b17e8a72de86a329146c8c99aac528919c8a5729ac324e55389d2525cc54c1999ec6713))))))
(br 81
(br 100
(br 86
(k 6 8 0x3c47e8f97aa2a869c43d4f98a88d272a1a24609f29386cdc4651510f0d44886b34f67ca9c4e9e28691721af9438751e28921a789c52725)
(k 7 12 0xb533440932788cd44c95190915e8711f297a256b0d0919499a8684d434cd9c878a95fa92bd43c5fa2249d928b50bd234b538cf4919949a9c2669354e8aabc56a898688d2d63220489132cd21a8b90d9c845cbf0d205fa8d7aa9c1f30d14f054953a4d5054959a14f3f3f42cc89b7b35eaa1))
(br 86
(k 7 12 0xf6ed384b91157c94ad10a0acc8943878c650d3d9f21ec6552b340f2955287c9d4471da1d5c2b5498ed3f49d9c67c8f94ac54255c30d46b0422a85cdcaa9c52559879528239f4714987722ae3488348ea670a52ccf2731666f24a609dd2a21ac14551abd)
(br 156
(k 7 11 0x105409f2a728421e523d5024ea1ab30811d56a4eae42454a20a86a754e21a7e9dc11a4ea9e0a9150b0c4665a2e49e91a6f82895869dac122e768b33e61a132b33e5ea1f2ed4a8f95a8f53b54ad11354489d255663b4b15c84e8829f2b544acc3d51a4ca9c8b9418ca5482ae4768f14654a7cb44cecd)
(k 7 10 0x1050b3344b9224cf1520a8aba42557a2cca1216112678ab8d821dc5e97da2fd1da7a8bd8c8b91ec892ce1a10d46566bd0992f566d17e8c37491512b0d2122cc952e60a8a99c425fa76a0a2561a7760d541fe40c15824347ea1a3a50d5ab05662c43d5669d07d69a94415d2b51fa414fd60a55a21d30507560bb5729f))))
(br 116
(br 61
(k 7 11 0x20a9d14256ca4468a1252b172894c3c415fe94b956a264ed1332929d5abf0a7528ff416561da82a852214a1f56b2910553bfdcac30ad769fe828912cca12b652c1092c2e8a788b3878891667307159a742a8a72fce32972839ca4f156af4535620877aa2a8d9a90f45487768ed9484e93946a449f1153e93ae5828711ca9d2357ab9)
(br 51
(br 97
(k 6 8 0x4cb944554e4151260a342657e1e271a6566b51122cc90a3282a128972af4b38489124d1fb13495661da89102e510225c8d3b8812c90544ce54ea5)
(k 7 11 0x4a429a82a254ad111ab91da394ed10525ce69d40856b8c5696ad34c94d4551abf0951458593546d6c858d12b49599a5c6890bb1a94e629ca2a1289242789a2a549af438d2a0a6955293e2f48297a9527c4aa945e8ff2e60a586c62f5c68d3988d14a5e90946a544151ab911aad49b044e8a6c2c4bdc627616bf15ad14c860a54b52760a10b94a2a82b454a4d4238ab410e61ceb72f08728a73adc2d7ab3))
(br 151
(k 7 12 0x14ac326b55252f51825cbb43f67616a7aa34b11a67ea4aa5a69da4ca7c76844966735e94a172ed5a85297ae392c3c305263051a2fcb34c8c15283e912932cc5c92a735eab4469622429d2e440ca5a614d84bfce31624c85352ca58629c449aca6a4c56d12529ccb35e89da2f410a590d3456966bd1221ccb34b8ad49ca582e5)
(k 7 11 0x17e27cb1609cc4251558a269314e2e526454a53589f394ad39b4c252574a94225d7e454e553b0c5f97260a265049f5986b16a5c95da61da9f1fa76a0a9113782852a56527fb958653044af4a517a25d4ac1a093e0fe40b949127d6227cad1227295abf29a7295abd20a948ff41529a5b052605392b297e9da11a1a52aff82a44415fe9f22e14e84bfe0a1c4a71629594b958743))))
(br 96
(br 61
(k 6 9 0x5a92972c652513244d2f0d1ca5ea522d61ab324a8ca0a949fe2d4e54161aa11fe45449ca50d38872d845ec36264364aad12682856a4c8d708ad14d4a62a8299ddab9)
(br 151
(k 7 11 0xe304cb961a5c8e589986719ac8696a568c91d4997297ab31257c9fa868ad2e5da1fe86afc86ab4e30dea59dab972a4c9c9194950d568fd435921425c9c7494951715a5992a5c8bd71c6426a52264e112b297fc35ca73)
(br 161
(k 6 9 0xd12c6e31425c8fe0ee53998fd424b1a571543458b95c6ab20a0ccc37f85e9c291254212a52c5c6972b8ed34444ab47090576ae53e6b0ad20ab9a09092c65215a5c94e9693)
(br 51
(k 7 12 0x1c68d16ab316671a24454e54156617a46c544693d7cb95c6950aaa32ff499c63e4ed464498714dd1a3e52b1539ab42b43e95af98aa0a76b444a956394ad3b526414ed4f849c151ab90d17c8ad3e4a0c65ca254b091ab982852b44b976ce48c88d5f84c9c294acd2a23273126b0ca55a525a2216469a256c544ac2446c65c6fd1323e4e15152a5f89524d5a15ae13b5720757ca5485a65c725)
(k 6 10 0x9314256972619cc2ccc338c489573337868966573f92529b0d1292bab4d11c2829250fa3c8eb4d76ae526224a6a4a505fa9520a86871c5505a69fa8d3988aa4a2e4b3729da570a134586899ded653)))))
(br 86
(br 61
(br 92
(k 5 7 0x8aa6a504f1a6a3446bb4498a797a4abd23211b4386a1e26a85a4e4ae1)
(k 7 12 0x50c7f93b331424e8fd78acc3d494a6afd6497a732529086b8c8f54b50f46672d31197287fa53197aa2a2533950e1a12ee11cc5f9156499aff27433642f10c95ac36b6711da7a9f215e869c897a5343192325f3398684e5f2cd3253a166859268f96cd378c4c7c899668f921a789c2cd49a9c858c94e8f9166a69f2e186869cbc64be5e325))
(br 151
(k 7 12 0x892945e8a6719a66b10d2b9c6b3071113256486b42c4861686d6da625c389722964a892468d10d465c2295e2955e9cc648ea17a5fc4c898bd8ca1aa74b87ad04fd464556b69fc850d1da64bc512484f1344cd1e2c95292938d0d5990f4950d0d194c4df293)
(br 161
(k 6 8 0x17a4494b6513238d7a52d049f0691c629d050e4f964296524a44a632a5252a0c54b650529115a0a528b96cb227d4114a4a5418a94e9693)
(br 51
(k 7 12 0x2648fa965af13b491a52a0a16f5192348b9a08c92e53e46c6444d26648cd2d5a2f91da709414c8e146871d04f10a0b8e2a38e17611e3195e8f115585b859a26ee10e649bc5922cd353b4514e671af5a2fd12638cbd384da282bd324769c2a09a49f1c70b448a09c2649cc64bc54a1a49f23e2f5c649d0454521adc2d6614143b8c78b25f325)
(k 7 10 0x34ca0a162823694b2569a4c5f9a6730ae4a6268c852b347ab2682173194353e14ac946843526cd1ea86b25f2113a091abf10d70b340af231c238ccce649b25fa384224b3709a49a9a69f2764f9264382bb4c549c293b5d0444d0d4989364be64a53)))))
(br 126
(br 61
(k 7 11 0x86a74cd21a24ce221ae144af4408f59483ea461a2947d78b242b886d8cd61cd29091b96de48d0b4a4fb0d2759243cc966a8466a5646458c348caf5ca20b3d1ca5164694c3482c644e891b861a454274bd97c35e35564a9c70942948a12c4928c93954ee1868649da7d09186af5e2bf)
(br 51
(br 104
(k 6 9 0x7aa2a1c6b337871acc951237890f455c6cd9aa650509566bb44e93244923224b322ae34887338d2abd)
(k 7 12 0x50484b852acd070c951944af4464e5498e138c49bc59a464f508ba768d5850278a259217a2043ebc54b1961a9c4e8a58c8e125478a959a216e309570c9497c657a1e289123190cd40a521f4a4a95e2f564acc38d122349d3889196644a7491aac4c891a5f195eb8d2222438ce655a55c20faa90fa992f444a7439a55e2bf))
(br 56
(k 7 10 0x5f8f168a4cc30a1649a21a28913eb3438c31864faced6531234145f9a365348934693e0c994a4c72b8d621052da5c1cae32dc8d87430e1879ca2cd9225271afc4bb0c4a566c948861b9459926c9538bf29cb33457b2f)
(k 7 12 0x70afc97acc3c592325664357e7d19214f2f59815713a0d55493257ef517e368cd30d4a17ee13c5669517e4f8a764853b25c2334538a74e61a29e6ac978a2427d862cc3faac9ba4aa49cd92a12b24bcde112959a9152449fa08b30df150e397cd69233437ace72d1))))
(br 146
(k 7 11 0x1e2c308a99586e512613a89295863c497c34f6c914a3259a16a529ccf1698f919af12270d61a8434cce43449bc61e27592bf22a0fac97a97a398a51f2b522a85b94bd9b85f99c7d0fae512169bd4714e8551c4e18688fcd49f16a670fac978acc50e1a5f87cc55093388ac2cadcbe1e4fc85af5cae3)
(k 7 10 0x29dcb090cd7ca121c678c3ce59ea54669da325caa107543d9a7c90f76b44525295f9a2898cd19b139c9ca29c85acca6c2592f504d334bd448c309a89b254248c972970f3257e192325cb0b122e31cae1598c33944492630d1328a9a9eb233d8e559b254e1c53943da30d)))))))))
(br 95
(br 101
(br 75
(k 7 10 0xa7072bd49135c0c354b5879ca13a72bd46aa4472b855a931aa1e28693b0b24d3e3f44eb561e2043e8e9448e2d52a42da75cac30b53561e25e7b1096aa52e91aaa111a7095b61aa5ca35486a0699a349326649b855a73)
(br 63
(k 6 10 0xf53f50d20a48cc186b244252344d035592629d86e51ea86a1e1824ec34f564881986a772cbc4e889455aa30cab28592172ab0a0cc4da41474c8d129d11344a623a4fd91a85ca87)
(k 7 10 0x29c4e9229f024443a7663034f8993c4788874ecc54e5b09d2455a274912468a9828d5594e534fd30c98882ae5821025c8ed4153a6a9ae47034f99c2341ba46c622448a82c11159a94d3f6837799836912912b645666455038fab48fa6639512a114172992568ad44a750e21e649e464c249d20aa6a628ab94568ad649154350572b04325624eb0d2673)))
(br 151
(br 114
(br 75
(k 6 13 0x709822c5d2244e156898aa4b1162e9304adab4e63a503291c2588a7568e160c3484a1aff1423395a425d29d0a4a530d48838ad4a76192909529e1a74d3453af612d5)
(k 7 12 0x39b8c21256ce13b9ccd61cc7b119434e6c199a7c1b8b52748e2b43dd34748b56a95a3dcc4f907148972c1398d5172ad69a4c3d49130cb95884aca4e3142d512a48c342c5d26aa75667f0948fa9d0adbbaf6b5cc45ea24f92d8f91d26a98c4e912c31ecfe08940ba43e90a29b09435224eb55a6a7))
(br 135
(k 7 11 0x4e92277061b552a3a53a489fc599a61ec7399a7c2b4b9a8a121f2d5488474e8ad91da615a8915a7e9ab313e4e6244b93fa4c2c65a38582849fe4d5e2264ad424c1869092126909f399267d30d3a424999269130daa97)
(br 100
(k 5 8 0x931ea8690d3c5fa182b129cb36a844b0d3a7f0d5a88d58493a0e14ac34fd3558273)
(br 86
(k 7 10 0x9d27c449f2a719c4f926538a727cced30c1498a0a9b19339cc1ce2e127313d62614d78bb434ce6f53563213a69a9e1a9713e224b61ea4888930572931ea70a7c44a9da60ff2e459b853e2ba90b4cc149c643852a5cc34e609569c2c4a9fe4cc7a8a770b4de26ac64489c2274d353c341f5e2868f15ea523c50d70c4d2f55)
(k 6 10 0x2cd2ef50b33552efd0f14a49d355ea0ea5ea75fb131fb19096a5d3225ca76a8b360c34629ea3a44ebf43d4f14cb4e161fab1172ed38461839ac5ea5cb56324b44ca74c134e1a9f)))))
(br 161
(br 75
(k 7 10 0x10d3c49d1424eb94e320a415863947ac6509415fe16291162e571ba4708937f872ac5c6c1105435fe0b6c34f886a844aac484a9d220d2ff07149a441c56a53b0dcad50d623286bfc8714ee1318245caa744d2622a710f6a710e3da55c6ad)
(k 7 10 0x7490a56922a724c3e4d69f10e4f84fba44fa6458ab6620ed56d045ca7cd5448d52b5f25b0e3438425f282a7482ae45caad3e671723a444a2ad530522304d51fa6ab0cf5648e9304d572886912d520a3d8ab7e8e3284ab6ab250e7f))
(br 61
(br 126
(k 6 9 0x71a44859c687095525c66712a1c282b954e2850e7f0f18986aa447d4992b43c86b958630c91a527d2448715a2561ee171a5c48ce35dc9f4b8a926671ab4548e550c150e73)
(br 116
(k 7 14 0x20a94d749fa67551c63f95139cd44f90e354e50e384ad4b14bd343f8e615a549354a428a4d72c1542734388795a991a69f338d342c56b8c879224d5054a5ca714bd6c7aa1e2649727c9aa526aa462a2c458932b53fc729225353ed584d240fee34c8e5508829cd3f250719fdcaa70bd3b5055490f20ae5508ad4994e04d829cd3eb9)
(br 106
(br 181
(k 5 8 0xc324c1cac3538c3142b3439fc284a761a5c25cfe1424252ab38f926730d62b61625d26d3)
(br 146
(k 5 6 0x13542c4fb4c4f9262850e7309526472a850e4349ab96be7f)
(br 166
(k 7 13 0x34c731fc871ea426628ca5c48a0a1b4792442850e730da7f0c697388671fc39a84425a621ce69f1863ea0a9726d6c4b96625d623b43cc349f9f41f5a62d4b1399353e1a63c9cb0d50d242461a8c90d4661230c58c24911a8671fcd3212738f87f30439a860a950fea70ad438734f94eb9)
(k 6 9 0x24c9f13e415428709ec15094359257dca7f1ca569354153ed310d5089f394569cb5b268912464f60a9f394ad3894e97))))
(k 7 10 0x671fe971fe8689771a442cce3434fe3b50512b0d2b5a6254e34bb8462895868f93fe2a2d6128f8a1829cc1cd5a4fae413e56b4c7f868f526ab526aed0d3a0ab5e212669ab5724d42da655b0b5435327f7184fbe50513543ab4e725))))
(br 51
(br 126
(k 6 11 0x38c449cc30d3a4d5c6970d2468e31c68d13a71d050b43ab461899255aa85acc384c625d86a7122504d2254916a91aab091818a09159accce69f0976187f42d662ac6b29e0656ce76b)
(br 116
(k 7 11 0x5c53e275cb054d49a9aa5ed244e9054fae4455325e90334c6a972c382a9c21d5a598c32cd3e10eb52646aa7c9da489f5c9031aa5cb4c22ad5489cac353d344c8b34e89d9cd3f2502e51aa91155cab4495129d438719fe8d15a59b5426b1571b0d2e1aa469ac3548d7298c72b0d4e173051aad30d53b505538d6c32cca0a6a82905454c19d9cd3f7f)
(br 106
(br 181
(k 6 9 0x358f9172c155c0c4e92e4f94ec313e3e51953b4c25c55892be4c14fc24d68f9cc254fe12a738fa16b3)
(br 146
(k 5 6 0xfe60a543f9825aa6429d863988943a746189d304e61e5a69f)
(br 176
(k 7 11 0x4649f9c47aa1225e324d22a8ca1213ab37ad2455c4c245a6425151ca62c151961a9c5588d539154fae47aa6a8a88aa0aa720a9fae8c53d4912e4558c35389f5ca342cd2e4f87cb4c63539f69a2aca75e884b14f54e84bc644397248c555b7f)
(k 7 10 0x4c519119426aa710d3425ea25e324d12e4f89f21299275663d5574915a55843c2566951a6454c54c51961a9c398734f882a454e1827338d56b902ad7309aa84f9731508d39682608c12252309a48f942c555123e4fa554c92352b0998856a5cab27c69a9e337f))))
(k 7 9 0x1ccad132b313a7f9453fce69f062a35c21a305394ad48aac4fae42f54e255565050b3e47ca750e3e4b32e469966e14f8709053b5729f6087a96661a741670f9a8b52b5f2f11c2ab1099a9f285b8d3325))))
(br 41
(k 7 9 0x1fc3f9a61cd8234c730b339a1d5b2510e69859a1ce61424e966873fb542747f13a599cd0efd09d3e5262cc749aa59a1cfe1fa91255251663e44e92ab36a8b374b0ce61d26aa1c7f9aa8492585a7da76b)
(k 7 10 0xd305abc4b669a6440d22244ad39bf430cd34c873488912d526e913e1868729cb62b4e6890e5434f1498e5424e60b11cac339d6ca774a5c49876a1a5ca4da621ab112648aac76a7ce618ca08e14f895589cd2ec1)))))))
(br 83
(br 127
(br 81
(k 7 15 0xf10c998bd44fdc24fc4fdc34d669311c26693964cfc408891ed934d7a8ad3247b4c49888d0c61451a8917281a699c569933f6ac644648c9e63d4c5334c3355935115544a769a1ea5c987391aac99fc14324355927b192569e49da689d98c3456851648f2f9196314bd79834cf519525aa32c5ebccf20ba44bccaa06956992d59fc543543852ec5488c512ebd798315e6a1895435aa7b18a6abe59309)
(br 75
(k 6 10 0x18a86986e51065e92f13f70a1a8ad0d9aad1ca4182fb957a41484a0a71b9586e90e55e909395267193922a8690d84a444c4e9848898aa1ae561b54829494c418cd33d848892b62a5350535632f3)
(k 7 11 0xe910d64b54a1a0c22ab9325aae30e58699627b052aa9a94d98c24b1844cf5924c47ca623ecf5cb1504c4b689172989edcb0d6a90935453612e50a59e8d544c15d2c322a212e541498bd47ac5592415094558af3)))
(br 143
(br 81
(k 6 9 0x896aa4419af592905425190cd82a12f56ab24172ed35512354d38a9f2ad1ea7689d7c8d58cce45c8b9274d5598c5275f24c42e4d59dd36322e62af3)
(k 7 12 0x78dac5e8f96299c948c57c941928529f2670c5335f29da6ab4788ad5c8c52e4f62f4cee9262a6b2c20d8a6498640c8330dd25ac894e4e513e1eb05425924f4b972acc2249e8f944b24f6c36a859b9472a2a652061cb053556627482b5586896588ab24c5799fc2e44fa955a2d4b974844ae452ad44facdaa06f82ae53129a27e0aa506aad54a2c28d5cc55e6d3))
(br 151
(k 7 13 0x18a30ca36acfc3567a356a2671c69d21a6ab4c3c93a18d12224a5338bd1e24ea24a52d8629e26a99c792752e4fc7922546384b9295a6ad15a3f4f5338fd2a2f52d8fd3543d5aab33f8f51ea48acc2767a1867f6aa254615af11ab0d69b2425ca34e9a6f327ab09124f54a32cad989614f53127a892329ea95a62e471b0cfe206798a549b2c4c87d21a9149b147094abd21a8cb0d2ee5)
(br 159
(br 81
(k 6 10 0x5c8b9315aa5f2523b572245aa71ce4224873497a468b95884c4a2876a9253546aa5cdead2524e9290589fcbe44b55ea24a6a923150896abd5c6c9)
(k 7 11 0x26292a7b0315ad30e52b49e1aa9118a38d866ab94ad4b84c872ba5c6c32c4619c638d922e4beae2c372b54ff432823c472b8d863143d519a091ac924a9ea32c37e85ca34bd08d294c59c9ca71b0dd21ea7e8f594a2b61494498de49682690de8d568b330c61a6238d3d9c9ca5853d38cf5649fdaa67))
(k 7 11 0x3f4e93543a4fda091a224b36a99c5c9152ccd2314b9468916abcc589aa1729111a6ab24be4e56658c9d1927971a8c869310f533d25aa3cc79718fd1e7151156acc46aa730db7864a8c5cba4f317218ce330d223c451bd5923d5e6d5a88628fd6491a6199c6698664a8c30d2224af164b5462bcd3a1e6c518a8d2c47193179972d52b6a1b0dca7f)))))
(br 79
(br 127
(br 101
(k 6 9 0x10b1867999c3d8d53d461c15123ce2a4150d609fc354a6a16f517305448670bf2d4262a424d5216f5414848f585b854a0953bc34464ce3bc1582a3)
(br 92
(k 6 9 0x3ccd50e93048cb54ad4999c4d58a72a0a7a8c36084550da1986533d5aa7f14a21ae160906414465aa7d0d58c8d57acb46ac34bea3)
(br 98
(k 7 11 0xf912ae121286a6420e82868e18c9190e1909c65ead05f51915416823e451b865e10d7cd1491294828569cc3ba8e1a1cca38cb869ac106095b151830d21a9ac25f2d513d21d4a4c83054b19a684ac65096a8a51a252c266a1866714184d0c9ea328fa8e0ae9141828d31eca512d1a63987751d352ac18c896b061229b1929a9ad243e89a3052a132ad418ab2fd062af3)
(k 7 10 0x11982b04464f57990d6a9920d329b55864646a8730e71982d34729aa8291952cb40d5a694d2f39c3582a11159a9316a9197084353ab19cc86a2a0ab0d7ca8c4e5ea869aad364890b9424c6b14d4a234e7150e653471255c30d60ab40cea574882ba4106a55360af35a8ad15a5ac34798a507379a369a86c1582d1))))
(br 121
(k 7 11 0xc13447cb143e58a7305553da0bf5961315698ae10d1314b6344a6a59ba74282cb1357cb15c234522ab11538596f115a609252449ba4aa5628910b6a565b544495a8c88cd74a7a434d7286ac266a224ad929da35446b04306823069b192b62ab9)
(br 101
(k 6 10 0x18652b94b93c4618f61dd230d1861fd66d50e53f53a535723f5e30b156284ad6a8ad5c8b11fab31aac32e5e33524a425191565cc95ca4646092e3dab61a10d4c562609dc892769a931a0ab5fae1)
(k 7 11 0x1a262bf4399262e5061dda6ad172e910d2e526384ab434b941b04434d5628d55c8b96083e5425cb54c1618e92b44ea1ac1355a6530fd6887ea74ab3558a354a69fa92b855a27492bc492b55661aa1272560bb46acd572671aa1aab310d70ab5923f50d355823b44385121e6ad55c9ec56966384ee2ccad86925344c37885a98261a84c52b49d93d3fab6b36a8d50b36ac64d109323ab5732f))))
(br 75
(br 127
(br 97
(k 6 8 0xeee518aa31a22870d395c6c11420ef630e5a6d6c5499ca690d425222a49572d0dc6d509520d7a1071914a5ec258a0cf19425aa2b6751dc6896a5494283828589dc4a912534ee7514d84b8dcae9)
(k 7 12 0x4550d71d0c6894338c736289338c4550d71d0d5ac10bd3355a334f51830568bcc799622c5424fc7099d5a10b41ab57a0d5435c69520a435aaa10eead60817daa093236325f212829dc6ac3582910ee216e941ab58aa3109415e620c8ca5479cdd5a434d121aad608d51194365e6aab58ad3))
(br 101
(k 7 12 0x55a448c9a2c310d5a98a186b52a5ca811562d4ad9aa3415a68cb4c18a93586856c5415a91a6c35ca1d2b50ab9eb9474b150d84a64999262b9564e91512a7493156bf6b23a4ad85a947ea32548e5434c55588cb949aaaafd0ae535270d56b8485a6a52874ad6124266642526819191e28cab5e61f478b35660fd72cf494c6586d5)
(k 7 10 0xc17eb441c7417e9096ab144e4fd338eead15a68bcc3e672749fa27685a555b335aa0e70933484839b9523292b70d23266b565e1a25e9aa7d1ca5ea449da961f29d3c4d53f9c6cd79acc284b3163a6b8d821e2a11e2d12cce37e8b31f2c5284629424bd667116671a55aac3)))
(k 7 11 0x2d4ad0e61cd960892e95ac50ad369123d4b9314cd2b682690fe8d79aac10b3e50629a7b355e6b5508e929a465094494a5062af36284c4a59c992b5658e91d26aa44868897aa0a2326734daa274829ea47e332d52ce4828f5232c5a693a23f056694d335aaf35c8832e447e321934d86a24469aa3d61624d1f8ca9494a82798f12e5aa65c549f9436290d64be55aa3)))))))
(br 139
(br 87
(br 135
(br 121
(k 5 9 0x92bc44a5428c8f192844c9572e126a2e62a8c8454e24a9974b56e7aff0935ca5a2c6534f)
(k 7 13 0x42c7e95a7499c88941234b17e8b19288d2c4fe85a3c304a6305724bc789728d568609e2534bd7e22472b05151c23857a648e1669151c34b60ab42957a3951560ba49a8e560a2ab947a4c1fa54a4c7e8fd669fe8221b3b9794f85acc2fcad2e5261d25ca34a61273733833ce6e197b4c304fd1cc931fe5e434c1444b187292b293c69efd1c325478a7c2d96c3))
(br 105
(br 121
(k 5 6 0x1ca5aa843bab42951522ab5a2a9c72895a4e2ab9)
(br 81
(k 6 10 0x5cab4e53f47fa8a5cce49aa4af11fa0712ba9c5f72cfc4e5a256a943b456cb4c2102ed5049ba8aa7c2e7224b4142de2b30c92d54e598e55c8b5324b9449a22249b94e8d24d5b15)
(k 7 11 0xa12545f94268a4a991cae9126ad12a395322445cb95d2b11fa748ad172e9468990b972ba56253125599a24b446c54a0c94a08e533c5cc551b395693b1455696668cddfa08d5ccedd2671fa1dae90a79a8cf4a8e952bf672145494a553942fd6488d3c47ecac29d261facf294e739568712fca124a25d429912e52ab43f91230d2e15a4aca52152ba5cb2f)))
(br 165
(br 121
(k 7 10 0x1c453b867b2128a113453c5c3250ad70cb43c59a2a68a485ea1fc5ea9dc32f059b34fe14ebd334e517a2b59b155484c992f50e66489560b942b5e2cd24278af5c341129729ea24e2a334fe8c88ab2d5225c1cd96a5305c2b10ed4d4e5051a24a553d1642334a2b042bb2e5a4b5217a83351e53bfc95a6b45242a0bd62a8d)
(br 81
(k 6 8 0xe51c447a346094159b84649fc264a0b2472b0c6693964a351215b3515a2b66a8d8aa9c3a525529394962a49470cb58227274a4aa53b8668e560a84d12e4bf0b)
(br 97
(k 7 11 0xe5538ef25256434f564a0272cbc8a9220a6a58085396c7724c39cbc3994dcae90531ddcac124a9c8bd3a5223d4929eab324aa57889cc2c74a362a0e15fc941cce212c536728a9cc9b9ea5346ba5ca8f2728087714c4c9524e88f4688d529cdcacb)
(k 7 12 0x3946091a571927f16211aad45460b948a9fc748c19ca4b0b479cc2b4b929a5e2f4cd324bf3444e522809cae91a25f972c12823a8fa388a9384979c452a34a6ada192b2b43254af108d56a0264c54225155f99224ae123582e547a4c24ae124af147996204a5325192a415af192b844e5c2cba08ad1d24064a15ac1326728f8590108f70cb65eb3))))
(br 159
(br 121
(k 6 9 0x78a3cc11ea6082ba2c2fa8c4594d9aa10c13352614c5b22ac9152495c2cd47ab440525708e156e5e08f24d5ac91e2cd1c2bda0acc3d4e12b8a38f9152a4e12428aa3526b9)
(br 81
(k 7 9 0x324448ad2e582e515a1c2ad96984928a742e0a2e5da30dfa17ca712a53b0c4688d5095ac1126b972ce4688b93a837b855a2b4f564a02cd0a7588a7192b13f8e92e4d1162719a860a3c335127aa9c3051ead46859848aada25f0c3336728f19a64a9dfa0d1329725f1129ca3e1715)
(br 71
(br 97
(k 6 9 0x1051d3150a578bf414a4aa4afdbd90b334b792594bf515b1ce47ea2a22b25115b1bf5eac90e2709fa306327a915928236724bdec35d8dd2e5)
(k 7 11 0x1cb2f234b1192668c933512609391fb01394a7132722b50124a569155f9152b582e517a529457288d708f14557e7a9154955ac92da4c386021fae164a721c3414e45297a70c04495e24bdeac92d92515214e810bd33502324cd5295dfa1ea80bf52570d06c6b3))
(br 86
(k 5 7 0x3c65e42d2f45c4ca0916532165e85742d0eb314142c8d338f12fe5e0cb292742cbc429a2e8693)
(br 116
(k 6 9 0x50b0c8985c93a810fea55984154e8d0fea561ce42f57241626274a52f567012261ac532fc235fe40a9d86e5)
(k 7 12 0xa76199a68ce44d57a70c04618bf4992f59b24498a761b9449986187393256359881192b30e55e99a3d48964a4c4ea327ab0d4e67053a2433a54a11fa2cddad19c8a1187251e2a08a0a05293c5fa3c65ef564893094cbdea2c2709964ac3285ca29cbd1e2bf2ce029922a08d5cbb67264a022e4c324dcac1))))))
(br 121
(k 5 8 0x509725f1dc45a9c4554f43101255fa182fd94866bf66a334b99c8cd15a4ab065b4f)
(br 81
(br 83
(k 6 9 0x2b48d1253d444d159248c46a259afd08d568c9788c92b59b210cd3b4465256499afd91ce43886199a892b66a334c97e8ad4e5350892b4f57ec8d1b15)
(k 7 14 0x2b4a192a92fd3851950d3722aff0fd788c19cd3c1832d163398c859ce5c2294c114a60cb53b48c59982324d1919418acddfb6f0fd648e9282c172892a6afd668c108d3b582e9162b92ccd19c8b90b29aa24f53462a7f172294ee4551e1fa52cd42548f1a25f5288f60ce69f0b))
(br 97
(k 7 11 0x9c8a7908a71ae2a4e4a114f157e9390bb15748a160d0c3c5450f1a1c944ace72914b357e874a44305d2e59684b94246a9f4d040a85fa394fd74a9472b043f4b29aace720974324b0b24a94a7251656fd139748e939a362a8f)
(k 7 13 0x305425c97e56895588b91d27eb44a08eead33868c549a9253f52ba292517a9724a7ea944dd257eb0515a09a4968e93f66a4b515202ada2b353fa346097226afd18339a7c2c52982394c98aac51e7326a23d25a282a4e196a2a29c7f14e810bd335023254a577ea3e82b3))))))))
(br 135
(br 103
(k 6 9 0x4948aba4465da7e9633b1252b31574876cbcb19dae4498fd59b34ff12f69819d06ad32d2e24b5123526e1)
(br 75
(k 7 11 0x3cc8f15253e3285a76cb1e60d547b8d7eff1c62b5e64c53d454fd658f34bc4463238e6a691fa65c2c464fd479e6b10fe21b35465c627f3185b5566cd1c615b56bcc629ca7ea1a9365b845a898b54fd599a2544d53f58a354689cb5917ee197838c64e13f4599fc8a9ca2db19405aa405fb0b13f53daa88b8d1e4dc26afd72d3c4f51952894a1ae549d2d96c3)
(k 7 11 0xe91926698a38c7f46bcc71839a4d9624c444e6e3162529fd868f02a69e8f7188f32d264fc9fa5e7f078cbd3253dfa65a4c4e8e33989d21ab13fa3d861567f2b6719cc819a64bdc68b08f32e2a2b5124950d3951529eed60a4d723f430d1f2521a72a2215a47cfe4b311fa3f471c955238cd30e5ad9cc8b56a247188549b05c2bf)))
(br 105
(br 103
(k 6 12 0x2cc970e914a3a49548bf4ad598993a448bf448ab54e3847094a8312a3855a734bac42e4e15994c2b4b99d99c538529fd66435729599244c5ca4c5287370a5d5b2f)
(br 95
(k 5 8 0x9325c30526244e54bac44594f52c3557270cfe02455ca530b912ee15693f0e93558670a5dcb2f)
(k 7 11 0x1cad52f4c50628fa931fcbe1fdaab91a26286aa9abd11c6b24d5a27e9b9a2bd79a5c33a7e192e51ca64a465e08ab563e673cc6a8e53f6764e4e589cbd4a14aad14ab57092b1aa7f0d52b51a4c4a5455e615ab151c7c92a1a6a931295cb2f1aa23244b95464bca356cfd7223e13132a323547f44b967ea30a57e9aa95852bf4d56488ca1a972947e9b4264ca4e87e97d033d262d572cbd86a7)))
(br 129
(br 103
(k 7 10 0x19d9280d1687251963b687311564583b572c109ad0d72ad338709eaad479314e482b84a8992f565a345c9fa09d47ae49494e47b84479264855139bd55a3f45f95a16c6722d4ef5648fd386032f172668fd70865b242788f4a52e23c9739ab5eab1)
(br 95
(br 114
(k 7 10 0x1da25e52ad0ab23e7efd32c4a522c127ed512e749aa29d963a51ec325211a58b8c5a93a25d63297484bac55a45446889ca4e358a5d1e1314e94e4f11a9765bd465a5e479150dd160e3459274332c8c8e28f2794145498a2ae9354feb9)
(k 7 12 0x2c5eae9252d51237abf412e7d768e9494d50c192a62ed0d523487a1c54731126088d8a93d7211aa0c545053210f3f6a9b44994371a5deaad1864bc91a2afd09e458e6ad35453916cb7ab243549d6191522a22e6abd1163fb557301))
(br 97
(k 7 10 0x11a5293a62ac73f18a4e828d43739f88fb1a4452d1e8f8f1113512765f0109fbd5320f5465fb3f1fa7acbcce6592f113511129d0fd7acfd46c911e23e965cc46a32929257ea3c4c4e1b9a8e7e1945360289036d365298bd4b993f32cf65ee5)
(br 151
(k 6 9 0x2e4f51ea9708d5ca2462a9414a4d5c2bd13570b1602384cd3f47ebd5922022f67ae118af52e5ca5f04d67ebd316024d52514afd3d592192495733f08f3857a5ccc42f4b9aca95cb13)
(k 7 12 0x28258cec1fa70c0470b944d515809ca8d5e9628f14628d1333915a5c7c18a5ec045eab4c93385c8e36497d46324404e54794611e51c94e9548a5335fa70af6821d2b9324ad0be1fae15e8e94458a2b572670c9315c266a8c39472a2472b857a8f469633f)))))
(br 159
(br 75
(br 121
(k 3 5 0x6097a5f38c569a2ab)
(br 114
(k 7 12 0x8994a24ca370a9c71929a19c2c1081235ea2864d54151a35fe2b47fa8dc2c506297c8f7484492b4323dc62529ca8c94bf43d5fe3f51947890cf490a52f546502e9232d520a415123f5ea4a4d58cd448c88f05d2dd0dd2e353b0c3d4e1318e9355861626ab0dc630d1ebf)
(br 128
(k 5 9 0xfd13526ae93f57a62a94829aa234d55e98aff15a518b36ab345e97ee1)
(br 86
(k 6 12 0x42cb338c1c2bf1c266a9cc63fdc608318dfed506358b3c7f434bc678bd1fe899c2c525e349aacd5399c2fc275c276b3ccd12d67bd6260bd858f558b3d06598859aa46c55c68f03562ae329dfea3)
(k 7 10 0x3b4f53a4d50ed162f5186c5749ab2d0c5608bf315aa3d471b0dd3150e107ea9506b1678ff2168ca94e16098a0d5539a2672c4c51aab3668829aae928647b8c8298a6a99a4e86a94ae9085669aa52c64c533a9d8739)))))
(br 81
(br 83
(k 7 11 0x17a19c6f66b8c5eae41f47aa34813387ea24d2d50d55c99a1eb411ead5598f51cab90d2469aacd44a1c66972314b94886ab34b98086ac54e1094b148d355faf5648c917ae103ea1daa214795eae5ca5f1397285698ad515ab519b398a8d50816aae44695ac944bfc489193d4896489c9942ea72235c25f03fb267a3e87f3853a262d546a25cac3)
(k 6 10 0x3242fb146aae462a4c748e53d5722b5013cc6083c943435cb952609c9aaa92362ac92028aaf48ab05c68f))
(br 95
(k 6 10 0x8ab8c29d0b788d522ae323c6a9b5ea2168f1ea92912f11e2e3709253d52d16285bc447887a1c5572ad2169791e2b4d51c72f1c689a3dea2a4ad11efd0f54955af170b246a905454d55c9c301)
(k 7 10 0x3cc3f9c68f0c150841b0476ba5722c51ecf18a749fa2e4c56a86a962cd11e748e36aae470b167210acd354c51fa478e93f51a38d13978e36aaf6022f4b11c22c5eafd0ff335123f5ea335c6d5648bd2948d1564694ad5112455ff43126718f189cbc5e8fd4bcd5528a558a3d5aa7))))
(br 75
(br 127
(k 6 10 0x1d260a44ad3948318617e3554ee58ad0c162cf398bd41853b95868f272569012b4f23a4912b50160846ba4ad3149313961a9dcaa317a17d824554ef3)
(k 7 12 0x196e133427a7abf5cac31c2669ea384c510145b35fa61862bd479946e11ea23c80a1a708fd7aa8a812fb0dcb2f0d548a0229d2f1c48f3a45a8734a552cb355ca0955992639ab439894ac4e9152cb618ad2c43889d46b2d26e57a84b5faad40424d8230d965150d0a761ca5fae570afc10639ac44e858d8ce6ad7a88cce5011fa1968396ab5c2cf))
(k 7 10 0xd51aaa511f569723958b150c1279264563e8f172528c58a901325827f08fb1879992f5384f21ea709bd3a2c42f9c266b246aa1cfe384cd2e4324feff0f18084ebc5924e5cac3448f522444892b25ea7f0f53f87f7fa2c7a9fe618c33f9e4618a0b148d7a9397fb962aa7)))))))
(br 155
(br 111
(br 83
(br 138
(br 87
(k 6 9 0x584ad2c45e95a49cd4334bd26ac9348cd2f456b26824acc958bf44c902325269b09e9ea1f55b234585b17c5e95d46334bd325268d)
(br 69
(k 7 10 0x1726697a891aa7ca52ad0a53367a192a52e43559a5c9c55b3519e2f4cd9e93b2be5866b133fd5a7aa342f49dab54a19eb17a8ad2f456ac59afd09ca76a53367a1354a6269da955a7ab1414a1c4a2ad648a523446b55723546aa048d27d8a9b)
(br 60
(k 6 10 0x33494ab495841b34528bd7f9726356cd4335120639ac4cff569ea8d2267a91126b412c59afd08324ea64051a1fe66ab4f5a0b145c8b5262ad64869234b1d058a20c33a4d9a9b)
(br 159
(k 7 11 0x2f58a46c8c9a9fa0b9418fad54dcc4649395842e6724895a5b919414e50182c4c1629b949f20814dca58af516a1226320c8d355721469b648c92b57a4852962bfc16651a3c2ba4ce23e8c912680a342c5227d3586291a5906d56cd4328da9b41856cd4fd132c5156419268d132468b549a6ccecd)
(k 6 9 0x1365f2066b06e6319262a0c35906850bd41a8c5e8ff3d58a31446cd56a234b932494a76c54887faf47ab150a3146a91ab94d85ea6ab320d9a67)))))
(br 137
(br 159
(k 6 11 0xbd334f5414fd1365cc44828c588a4428735909faad0e133dfa314fd8885982ce44f4c588a0a20c8b7eb24888fd9aa0b01)
(br 168
(k 6 11 0x334c524278a0a868770c54c9625eab45ea25fb23132649622249aab57b3119a6297a2d4cd2f4ee3f4cd2f512b30f54167248d054d5fa3f45a91b392d91141666cf)
(k 7 12 0x4a47ac844c52956a021faa548d31a2858ab4f319ac94c4629eaa590862ca47e98b239ca2c988992048d3ccc91670140e8a314b30c545c8c94a0acf9c86b252314bda098e669d2527e9353f5662725b15a64a2e460b73909356c8449ccd9eaf)))
(br 134
(k 7 11 0x2244d57a46ab462898cd46aa63230f264c45facd242b18c52fbd44890a28c20e4685b192b2026497cf24a491a153510a3f66a4b4eb844ad1a4a66654642ff0f933c9493b316498a0ab6acc4cf5ca6c5148b6495a3248919a64be54659867ab470889a2b2526af)
(br 136
(k 7 10 0xb51fa324b5192fd2f68aaf0654ad355e98a1234697b456aae4828bd2e5aa4fd8aff07d9e84eb3c5a93ac9828cb325fa4f497c957a2cc5e91a971361f67b3f0834b9669d62b849e862a6c5a91a27e8d62cf672156b320e5648d3119f256490312ae13f44da4c7ca3602cd)
(k 7 10 0x1365e98aa52e4e1055a2df2cd13e56bd4335f22b4c57a85cb542754a70b147c94570b36031f0f37a9c21c2c981864abccd1929cb842be72f5918325c2324ab66c94194ab66c0414a9fd85fec51e66599a4e49f62bd64305)))))
(br 43
(br 112
(br 134
(k 7 12 0x13e55a1491246a3067a14429cd565992351d8c2cd462f4a1a5ead4bcb428c9f5c89aa5acd0ea48af4c5599e424667b2494a46cb5697a27ccf5c85e99efd22297cb5669d13e5589127d664cc94d8d1313e49bfc3fe42216527356b04648c90a6cf5089f405723f49d334bd5989727c489126f112479d491a3494a4d5aaf)
(k 7 10 0xf5156334b319aaf80c7c4987a90665ab52e25b0125e17b554d52afd59c4c62901a695a12e5aab5019697730563928cb13a5292e4a4399073567ab5fb0f19a24ab516a4ab344aa4abd5984fcb451966bd5c84b4bd4e92e4b526b325a58ceea31264b9124f58259a7d8b11))
(br 98
(k 7 10 0x3051522a60ab48aa94444ad66894c554a9721a88a420e73b8a9ea27715529031cc608c1a6a0cf35ca7c9093f58e2a455ea668bd5c91552a8c2f52e2f522528bd2949d28c209129f5c84b93a812959ab3)
(br 126
(k 7 11 0xb11626a8cf22a1444aa6a79a8af522b319626acb2f6624d4262cb2f55b3b8a8cb10159b3cbd89a949aa5225222d971558bd432d6222ab1324cf568794344d55a2c5a3150b168c4556355410f33517b0d26a58e83150689e5621e465488794ac4566cd0cf9185eab4c94066a2f5231925e88d67cd529868a0a9468ac4c9145336c7351ea56ca62a334bd12a86b2c0eb454e97a19f354ab4622af)
(br 70
(k 7 10 0x7ac847f9f291c345c8b94493b1aaa6a82ff1fef9568f91f2cf7ac54788b9888b91d25cc456a173014459a157116a85cc8ca6bfe1a19f131f30d7ad445c8d12b52e3d4a8c36461ea74c8501528529eacb335f21d2cb09f2aec2b914a2f55e276b1aac9f2bd72ad8a857bd47cc3c96aa30d1615c96156c5415f0d5cc059f35)
(br 154
(k 7 10 0x28d7aff3d40858aaf5a2454f56590159896c4d0f08b899437fa76b1c555aa509d599464ec17ad12b62b6355ae42c4b52f5fe7a8a3274850ea2ad7a6aa444e8a35e9aa8f5c8569625ea8c86a2ab310f7c92d8696354c96d3e228aaac9f8ab7c90d598c92b62a936682cd155ea548f0bd8aa44669155ea4d5e71)
(k 6 8 0x3557257856ca5ff0d1722f51212f293e494af5a24ecf90754b8af49ca55b151723a9f244d15589aaf5))))))
(br 75
(br 103
(k 7 10 0x8d24c7309b3861a15e8d14a46a6ce182b04579ea414a921ee150882a6a7125aa90a5318e68d68ad4235a2bd1131ea957494217b113f44dc54f568ac4163297a8bd385357e87c9c32d13afd879291fef9182252c17fb8457af61a163293e431d0c94bf4468831ccf2294cd968b1a8a7357cd62aad)
(br 73
(k 7 12 0x2a4e1909353f62a22aaf5e915234e160ab4608bd5791522b0d10d97bf490a224852d2daa59a434cd2f5c2b31664555a2b4f5056c85159ab34e217d1a13597acc4bd9b11455fa19b2108366c4552d110f435114559a7a8fd2a48d89886a26ad305c2cb21e3362212252c4c8aa0a5de224350197b34f53fc8a10d3855acb468f53fdaa10590a2a88bfc4b53f0e6c190b853ec5)
(br 53
(k 6 10 0x2ac253155691a2ad3613f0d70b04384af56af456889ab5c22b5521cd562d439ab51a454e12bd3ecb1114850d978ad46835606414e6f53853ec5)
(k 7 12 0x56996fd21a5162a7eabc46856c351565bd425e46962a368915568469fa7365b340735ec355a182569cd96e10ff4690520a88cb5523e529415113fd360b639cb46895ab1082bf4e139abd9a43c334af7eb44579fe70ab57a0c68d1e64347fc1515398c69b21ae16086095e5b28c7e9c27365852b047311148cff468ff6aa8c518ff242e139a7d8b33))))
(br 59
(br 103
(k 7 11 0xb117a234e15a8878c190bfd131c29a8ff3861e7356a4c08d5ac35ea16c7370a7c3c8e14e83fd927c839c95c30d4158226289a22fd3d5629b086a753621a909e52d2744884894b2f3c93afd8984465e588651e5f29b0f2fd668489542032d6696a792228292d86a75c2b30d12b5fa708e13f45091b4313b33298e93243f4e14c91aad24b0139866a6cfd09f2460a2b61a2049180b85664045b1054dcce26af)
(br 89
(k 5 9 0x44caf5e99a1016aa0ac122282b35364450562856c852d4e44b54a2449d62c05c31f)
(br 87
(k 6 11 0xf90e199b04829c228c70ccdf21024ca6c8d15ae160c34b19463e4c13fc7e8fd68a7e671147d131ea2670d3d51a19664c146097a64c35c20cc6f21a82a7cbd15a4351350b25fb23)
(k 7 11 0x226b120a3fc3e4c17fc346494a60c4d5a0737fa347fb156a3051126a7e9c30f58a4c649625e85e98a314bee19187fad5121fec92c44d9c2b57c8f911696c844d8f562c7d4aa310f435c2435fe21ae164923628e11fac9589231ea7f9c2f910f68a956a21a9b222828c52650586bfc3fe228292f0e6ff86b85829f))))
(br 51
(br 73
(br 89
(k 5 10 0xe10bd5155e22aaf15a448fd32ced9a445c20a95295a7eb44c520a70902414e132b3466b56265b)
(k 7 10 0x38426da2b51c2224a516b154db142b4c57f8a522aad4d9212b5c2c10f9304529f260c3c6687ca6c3e686ff60c555a19b110e27e8ad2d5371568aac7482351e328fd4d4e7155688914a60c4c5e9fa66c444d59a7e8558e6b5335371568abc548f53356a43c6098b15183135287e94a60c4c1a6527c87fa2c739ac555acb))
(br 143
(k 7 10 0xa92945c932528a52e4cd54844c4d8a23c82a027370acc548d52a44d6028d5c9030ad7c8d1469cd9a7a880accb919a0e6cd7cab4f570aac15a8d39901978709ccb337abc32666398f50f96698273182f3172648e160ccc7aa2a3859260c0d5633462a64a5272d50cd879cd669b)
(br 53
(k 7 10 0x2a47c89b4c87340abc4a87ca6c306068d9083351a6aae62215a6abf45699a7a9350e69dd7cff5ca34234e632498b06069b8aaac7a8f531462c16421c27eb2c48d036aae47f9122d582c58883fcaf56b244db047ab14316222366a40d356aae62a9f)
(k 7 12 0x3a4f5658f50e246bfda21fa3fd1b1556888a2a8d5caac22afd22a8d39abc22a22a88af4c97e911709cd5e1a265a541cdc27fab4709223d51546ae4455727a9fe8f5585ab4457b2c889c2b93153e27ca5234252752962a445aab91f2c91725ab147c92531455b56223e45691aff8a85591ad182b053733))))
(br 103
(k 7 11 0x12a4eb842a49d3784ea5ae11a260a34e6ab0b32b5c244505548b32b5f219b11455624551a8f2c658e5a2e50a4147cb3552334b111166ae486880d35438aab4f232488ac42e61a829bd3a15b0d14a56c550560a6c88a2a3ccd63849b41a7c37882a23331053360264c4c13a56be4deb34d8336026484cd637cc555a9b19256a02e11724a9924555a80a34e6af)
(br 143
(k 6 9 0x3349d13ac14d860a6ce139aac4d8f516256b35f218acd2e4bea31826589ac54f951a3c89a022b4c915a234e166c04deaf)
(k 7 11 0x70ab4b91ea56972a310d455968f15a608a522aad3d59626a70c342b66b155ca7c19a5697a46c349ac55164451539abc214c1275561922159aad314b9518b92ac39b2d1e02ad1a537fa3c26d1a731965c90166860a2a8d569926f57830536579bd3f3309d5586098aff1234558af50b562982e11824d5238693f48cc11aa89888ff4ee2ab94f832513331827ca2a999cd131ea27d7256c8d5e6b))))))))
(br 103
(br 105
(br 121
(k 4 6 0xfd989fe5cc3c4955a5e9fe2f57311)
(br 71
(k 7 10 0x15ae17e9eb0b0f5748b99c90b0ad326f72f09756cd5fb1317a5c98209770bf53956c34275665c97a1cc39994855453b4949c9133fd0a3992e7556c449d97a44ca559898a943ac4cff3d55a252f52b57315)
(br 151
(k 6 9 0x5cc445c8e156849ab61b2118244cf59c886a227d1cc869ea9756cb48984aac6722cca7649134450d56bf43853e1123855a735785695d370f)
(k 7 10 0xe677173111665e962fd172c10a57e8a5305da7aba420d3e1f458a44854d8b117a4351558a0d2e22a90ced255384bc4c87a5288a6cff24a879cceead15a2b53e3f4c113b39ab4ae42c5cc44fd438870ee3f4e943abc5887356873608ad2e50a2150e9b0c186856b861e2947495b451da9acc456bd62a2b49b15ae188a7ed653))))
(br 87
(br 101
(k 7 10 0x10d153114546f1dc3f456b84ee5b056c961a3247cab6224d44690efd8a9cc8a856c4456a6b15b18a920ae159d2c4887094baaa727722c6622a23672fd384a929842c3ac44ca3f50b8aab4858e186a228ab24e73304966a709fb63399661de270f)
(k 7 14 0xdeb324c448fd4a8c12b5362b52e7321e43a224451543c7ca2221a88a4dc33311123536234e6572228a8e18788aa4a88aa4928a988b866687568ed22a8d12a469254355ae1608d10e6ad21e689231c3292671156a1dfa0e1a9a270fb594c26e260bf3352d2627c7fc042b6524e4c92c24dab6233329d0c8582b642b38881d3213855a730eeb3136499352dc4e1f2f))
(br 135
(k 7 11 0x5693e1dd363a4f23a4ad969cc569d20c639ab4f226c86b8582970b909d43ab5265983855a74d4cb339860a6cb94594c19a26dc2ad398669dd6624c7495a60a5e272f0735c9fe25e2622644bf424ce61cd2ead70b2c3352513a45982a8bb53615a68c445699b2519a49572ed5489f17a2cc9b66bc45cbb466be66a2b45897a2b54b3126b13335faf3)
(br 75
(br 153
(k 6 10 0x68c443f5153d562e914218da24db043e5290ea7cc44c6ad1ea7f8f53fe2a89856a6c589f2918883a62a88ac43062aad39a3c44ce1609134a511222216f58a9cd5acb0f5908bd20aff33622f3)
(k 7 11 0x1426897a659832119a2f4b519a70ab65a7e87eb35e7110ad968e90c696ab6860f53350639ac51e3d5964a53b26cff60c543fc9b41834562fd089a0dea4057ae91426888340536c11fe1627cc443a9f31531926ada191522215aff8aa0c318b12b456b04b7134786893721068ad4b17f99b1144de73f))
(k 7 11 0xb926ccb23c858e93048f32e2a2e6229121a8aa224457232cfd7aa7c508f5a191e65b244f8f5468b911a4d972f5908cd13654ae622f3172445362e50e3d4ff26c3456a1eae95ca1c335fa74a9e8617266c447a9727f936334ff3d54f154785cc842a49b5cc45e73f)))))
(br 127
(br 135
(br 75
(k 6 13 0x15a62a5b1104d98a70cb5c6c13a43859a15b150e38ad358213566b44217555e99aad0e361956c5888c56a9d2670e95e98261a3c499872f1ca788bd33622f3)
(br 87
(k 6 10 0x444e9071c466a485ca86a248882d526cd568c365be45699674a943861a30dcac12166994d15aa6c2d821a653099255a20b29a9cd5a4d99c56a3e2242d9715)
(k 7 11 0xf30b5334454cec51c68d3e6227486698b1179aac4cc93338d543515658b91cd8622ab92f48ab04c369a3c908f325f358882dc05116a9ca23ccb4be1a4c4a53e46a856be56b3922244662529f2a99681a2536095b0b38c56a3c4986761b2e2a9f)))
(br 105
(k 7 13 0xe505ca8e722bc9756bd49c939355e20895c95a4fb54c180c7c15af59c830de2809f28f6ac4d2102bd5a60894ab52f219784b983299cc349aa1a5a9aa6892d11f3f15e8903acb53ec112d25b35514d51c242cd5a29d57a97568a324279a7c54a5d8b111a22d45295e216752950eb93044f8755792ead9c851b1425d7a5cab62213ea3282518892829b47ae46497223c5719d3e0fabd4bab5ab15)
(br 87
(br 159
(k 6 9 0x56bd4e517a609d3131d32119a1a3290f9668a364ce55a17ae3080d35c68d266a196b50dc69b03a97b61569a30b60c541c2ad203355ea0a12632546ad8a867147012e4d112651ab59b11)
(br 153
(k 7 9 0x1210a766c547c8e16690d455922530d28315a1ab43352e11e51b35f24046497aad2e456b462b110e55eba488901485ca26ce11d28d829295351121625d3646ce61a10b7cab4d115f7ca6c2f5364045346b8e2ac1)
(k 7 10 0x4e415af93047c982e396c442b5f260c848882b66ae3a185706951a9c2b622e34683595b38d3939ab4324ad39b2d53150c1097306533986896b0e3e1721cd5ac110b24d5af91f2f1888a50cd56996f913624dc2c19088887365aa488cd50b12694d0e2b4b)))
(br 75
(br 153
(k 7 10 0xe92b488bcc56856cb54615b1179b34809a26a90d454d54455a2a50b749e6bd1aa53545888808e34fc4419d2631ab686435214549692d4fa0250529b1c4546c52226a941445218288f14256a8e1a28647946ad094a6cc551b8e2ac1)
(k 7 11 0x186e51862b50b96c3419a7ca8d5a0cd3e546ad858a32b52711053b0e5e1829329d4624ca779c842b4c1a18a1af4c3478c51e42b57a62b944d95ac151c54395863ce260a13460af3908a7334668bd17a62ca686ad09342d5a6289b314ad50ca0a52a6a8dc6c118a5684db04ad315c6d58a8cd4046a8469527d5eba43a9156089321649a8d9aad126d12864852d51b16233f))
(br 81
(br 159
(k 6 9 0x3d47490ee50b9314ad1f260a3c7ca1e5b1113343866c454f210ad4986697aad2e4ae133a6ab464b8c419c6c54f866ab485ae458e22c5438a0a0298b546286956c445691a1a48d66ce54f15)
(k 7 10 0x3049342c2b5f260c451f1163c8b97298315060cb622908ad3162a3ba7c4851247c94c2d4a11f65992ad09d88b15f215b2d58ce58aa1c8aa9c608c18694d8f8f9306423546498a890ad6698af915a6291ec1888ad2e4c529c27cad968877293c53963568a6a86ad5e972355116287cab49f6099e2b33))
(k 7 9 0xe92b4f31528f05cb54c18a860ab4d1047d362ab988a7c479151aa45622c90d58aaf4ce79a9c569e619b114551e1aab91832105cb54c11114069aada1c553e0f94a68650dab1517a668c0aef15568a92e48aaf4cd47c454f3f))))))
(br 135
(br 87
(br 101
(k 5 9 0x42d9a394fd4352570ccc9a9fb13216b323e24a8934616c3)
(br 151
(k 5 8 0xad698d161c2c2cc59bf4529f2d39d89e932fd4d456be6269314d2659a3f4a5305c2e3)
(br 71
(k 6 11 0x9312d495c30b0f970a1617268bb4cd1a666c56223448d42dfa254a539515748e142cc392a1c6691a7e8e93f6261c2c91828aae4cd499861f252ce45cc55a657)
(br 181
(k 7 12 0x172931c2499353f4e139b8c4b932568e360a6c619253f59a60972334c13f5a21cc931a639a6d5a67070b8e4a11588a4aa94d42f63e21c44c952671b84d3568e1609d215c3355a930e66087366b8dfa53)
(k 7 10 0x133378f949ab470b0444a2a1b4731fa46a2c3859266a4d5a385156095c68a4a2344562292aa4529f2e1568a50e192a24b37ea1c4e515608cd155569a2ed45622395157487099a68cd5154a5fa26a7ea16cd12630c1cd5b4d4494a60b864a67)))))
(br 75
(br 97
(k 6 10 0x4a4ed42ce11364c501859c34d1c662ad642d1ed51a24b58a354b3344c53391f111c225288aa4c5384c1498e522616cb0a95098a4c6172f)
(br 102
(k 6 8 0x222c50e6ad23c31622e30fd5693568bcc355c64789d97b2d97896aa471cd4fd79acc889114e8a942c56b848895570bce5acb)
(k 7 10 0x152cb0ad60996fd25ec5115569fa444fd2b57a234719e6b12f5820ad7eaf47eb049aa162b5facb52cc411e79a5efd5e897bf5823f4e94bd8a24c911357ea9597130ce4788d889e614d728fd4b6aa5352f86ab58225a86b04338ab0e6ad05956b8e5b114bd8a14afd43440c931cd56c510b15d0624e264b4e539ab596e1)))
(br 112
(k 6 10 0xf32b41a639c955ac930cb91250e3a6c44ce30c73979e6c51121dc729fa8910a4eab4b61fa892b4cecb106498c512f86a5ab91263cd06ad2d925435a61264db1476ae4819a640cd34dab4cec1)
(k 7 10 0x10118b210ad345f280cb51525a2bbf434d6a22aad64982304a91aa4555b3542c7ca2ad315a1d4f360bf54b312169a854cb62222b0b1966acd44d5ab11988d518a6acbc8ac4676495e6b90b93151268a5e089a695d962168f1c6993986095c92a3d2f69868bb48097271b5476c9472936688d571cc4cec3))))
(br 87
(br 105
(k 6 9 0x25a7483aa9672f525b2525e74c4c324e1276bd92c040f144ab64a344e9166ad76c4492847cd5d227c568bd5185697b5f17a5747d162315)
(br 153
(k 7 10 0x734794715404659d3052262e4ad4068b111f23e64a3b51341582405130bd304ce4788d51d16229b24a415d2889412b51129892be492c148a8cd7cc451e3e51113f0565aa45698214e2249444c1596e1)
(k 7 11 0x4f9ac4955a609d26f15a74a1c569d26096c4d89b898c17191111170ab470b0566304b667136298b63856661a3c22a66cd6d69187ace4cd85a8c5192f2a4404f14468b0b0cb1ca8f2b8859f28f32d0ee159865aa4748a13a68a3a5eb0b1824159647b85874b)))
(br 105
(k 6 9 0x30d1e5347493226d5b3197c0c35481a7ead9a9e7010b93855a628f16a8c376c445c9ea3d4ad5be7630d1e4ed4715)
(k 7 12 0xc53849b17a62a64ad16c708b6669868f19a7089f2b4618f970b94b6cb03e55acb4e52f898c54bc7c86d294f99286397ab5366709fbe55a8a9156a85f206f9728e51ca5f5e86aa1c5e97c891235ea6c8a97aad5c915325011293e53f98b95861f29d20b3f668c926a8905f62986f91e664c14648e57cc55eaa3)))))))
(br 83
(br 127
(br 111
(br 137
(k 7 11 0x262d52f419f29b388cb350d56d3197ce5211192bcb64d45eca51613948a026496c90a6a55632466ce8b9dc545aa0256e724650197880b545a826d16ad648c95ec56622f47a99b39404628635e99a3849aaf516ad08b6688d3149b8ab26433f033a4c5e99a6b18d5a1aab91c28695ac5809151129e8cd436c2589ec50551bbac2631aa82a2a86a6d9333)
(br 138
(k 7 10 0x1019ad8c6497a8b232628bd2b51693063b18c92f516f304498c5f8ca8c43480cf41e4c6ad9a8b921a33602891aaad3d45a9222a888ad4ce1ed5f3d468b90f2578cec94d85a922630ca550639e99c53602a09e58b33)
(br 140
(k 7 9 0x10935417a6a98e96f314db1a0c668bd3344bb5505848319e74d90cec17b2118b014e52620321193094e546314f527284b55e72f1aa27cad40543498d54189117a66912ad0e1414d56698b010f6414d544b25473f)
(k 6 11 0x1933305518a5ec25072b06697a62a4c8081ee7e7ccf50d64a8e5e354f30d5172cd9c8c584a7e8395c44519e62029310d648cd31602a33ce5e0b6833ce56314578bd29ac53cc342f4cdaac166721))))
(br 153
(br 81
(k 7 12 0x1c2c94c4973e4395052f4cd316e23ccd297c84628c944a621096ab15f31f056a5d7a1f24bab49fa1a8fc059a2b456a0297202f96289fcf5314346aa1a62be4829aa8964c4413654ad44aa861a552ad11219d2a34a3592095a19c48d1169faa59a2d50d26c405aae30baad5e872cf4f50d2ad1ab0d06788ad58b15)
(br 87
(k 6 10 0x72af4c93343d42a59af9899433861a2347b50e2aad09aab59a4048a8e166ab52671c4467901242e55eba43d8e53d434c16420c92e4f7058882a48d3da2e2af3)
(br 75
(k 6 10 0x2f4cd3142f4c588a726720a6a890a0ae93557a0cf113a486b558b0117e3a486b558a910f9629014859a7a8c526a7098acd8889d86838cd46aaa43db15438aab45296214d4dc557af3)
(k 7 11 0x8690d4065e9c9017485ecbdab1325e11ae52f5d210abd415e72112235470b34bd5681c27b66cf47099b0d649e60cd86d843da5f3dc3c44324a0dde862441ec899eb25010c93197a23f0ead888c928aad0cd2e55aa927f3517a2b5528f0ad649725e99ca0a9a9f9012b68a20ac934d0daa2d434ae42e91a2958756b246a935348b546af5e715))))
(br 159
(k 7 12 0x186e51cb132027aa4231470b36328aab46189a97b2189ba417a6199c8317a66ab632d507d20d6a20ad5619015e9014659a4052b628629c28cb355b1111527297c4d5a18719243137485e96c5e99a93232c388abc2f4939785685eb552671cbe324f4e9101979ea66ab6428a8749aa3a478b56024555abd12156b34484f54555a4552f6ab26268b1928c91915a64a0272cbe423562aa3)
(k 7 10 0x1472113511b1951c5461cac43511958bd3365e202649ca7b6189099e931ed1579818e32f31e7770ad42486b9526424e56191979cbd2e1931913972c7c4863297a3e89079c24e597a5c888f539643312528fc55474b))))
(br 143
(br 105
(br 121
(k 6 9 0xc94e49dc84318d52d4b9a6a623d505679354ed0552ccc2c48d5c88118a5cd05ea31446ae45c87f52b567715)
(br 81
(k 6 8 0x14d4051113657972618c92c49c9367aa34bf15097a0499578b5233392726abd676b30af409096a972105a2abc789aaf5648c926a82b958689)
(br 71
(k 6 11 0x24a7d7a9ca529aa1e28ac4d5a14a5b12552acd5ec90f5535aa4e49d394ad528892b49c90656bd51ab913f369123a5034248cce54a3262ac3)
(k 7 10 0x76bc4948b99da4aad0ad315324f8b946c44409e22949ca3572e909aa233126684d351214d42abb095991326c46ae62a4e4f14245355f9aa771552b54768ed07f19d4af529a9494ae57484fa72204f164bd4ed212e54c8891da7ab3c4297278a955a29488ce489bc41675d1134d72c25ab2f))))
(br 111
(br 187
(br 153
(k 7 10 0x2831513f5166b1914548e2a7cdc48c89b98951899150c64dc45054659a233352232513b0570b242e4c588a0a2be3246662232b923282b15ea18b1170bcc829136a91329452abd92295962a2d55c91362846d34ab157056690513ac5335c301)
(k 7 11 0x90a2a4550951d048acd4919e617d474508496e265149aa8b0159816ea23cc851518a70c25063e4548f5708674dd04202b9a88673d44dbe5014ecd607532a21aac9848f33c642a2cbc16b35316a69189a97ef5354919c2c50b18cb35224548aa325d2d4e12332319a81be55a11b35414629724659a5d20a893860221283223132c22dc8c26d564d492c153b032626691984a8d933f))
(br 179
(k 7 11 0x115a99aaa894d2829ac54f23567e14ac52f46497a812e44da76d5848fc849011eb034269a40d097ccbc9d87aa04549c29aae431a76264d87b0f6f32cd5ecf103172a29ab33319091e26ac5484be5462749fa8acd0b7133850941915282325f26accde687)
(k 7 11 0x40d3d1037a9f339123319662327aacd2348509212f951cec1926ad14584af9ed664632459ca43151a58ae4438a94d626d52d88726e062c4d52765795c669aa335f28751cfc0f5424c93dd35464147aca6062bd674b)))
(br 129
(br 151
(k 6 9 0x202cd384f53949882a2e15699d9e19272b2c809ca9909e18ccead7cc4c264e14f851bd592808386121fe034d1c33172b0c32532568c93f946070a75f2c50f12755ac920264af4ce9b)
(k 7 13 0xe52753f44c4f19c315ea5c8ed274e561a8ca8a7e7295a1ea61972a93147f3d866cd4a917a9b314132a9a993f2462e53f534dab4ce2a51e0f954a1c5054d4a69616abd324c53e67e9b1cac351c94a6941b38649cb054a6960e5a88a9324e592c4ca88cd848893b53a28a7c9fc4e96dcac3a9b2c1cb051ca98ca6961ca4f052b14bd4d99ea6202505294d5cabd2122045f7a90589b144f92972b0e7ee9))
(br 81
(br 159
(k 7 10 0x82b3459af488d147c9d23a60a136bd314cd80935316229d192424c372ca4829da408e52b57a39562272e561ae44455a3d59233602334ad19b013262a28a22443903199dae498b0dca3d4809ca64a6c7ab14a6c6612d5)
(k 7 12 0x72d14f542448472c2484c669a891e24e4c97a93b3d5ca39612b34c488a771517266a122e4cd1aa82bd472cc4be15ead15e3567666c64789096aa6c2f5726a95e7297e2a11a569155eabd09192f517a1e672af6327a8bd4d95ab93d85151aaf2e4cd1ea668455014451b4557b2512262848d57ab24c515e84b35f333))
(k 7 13 0xf61ee261ca808e164a3c17ae13dc4566444e923d8632470a6497a3ccb1114787ab24e53db0e9632c549ec3385e9724ea6c2b5728d272e13d864c14e527596478cc2f53a22a8d5c8b91525cb84808b5324bd2e4c226c7aa362a27553453dbce66af)))))
(br 151
(br 111
(br 137
(br 121
(k 5 8 0x405aa22deb390c52f440b268a2f5e26abf4192812f68a9a86aae4c513a6a97232af6bb09)
(br 128
(k 6 8 0x16652a7411b113268acd192222c51c2c94e8c978bf44c9c22bd3967c344d54a59833a6c4aa6a40a2e7ed5)
(k 7 10 0x11933429652f5354709aafd11a4cc345e94a2f67e17af1435fa1ac5b18e663d4fd43486ca486b8606ad21a32cb97a8b9668992948d628c56a89abd4d51aa5cb34469024ca524f5193d5c2c5338cf334d518a9194a4359e8d14a6aa246aa52234a570a2d5b390c52f49287b62a749fb56223341ed3ac528ad584870c95e2314459353da7492bc44cb55fa0f645a622bc3da759f4509d67ce61ac9)))
(br 132
(k 6 10 0xf6bd57acc4650d5782758a86a6e064a4d5435261367b51b246689d7e8c90b9a6c65aa11a70abc2e69a67a6e1b011622949d2c5ea295922948d5c892a7432a6ab95e8bd194a548d8a4ec5ca6daaf3)
(br 134
(k 6 8 0x2669d2026484ca45011c2c93c97c2e51a64862b84a6bd480993313c8c933c62992e14ea6c9084cab5ea33c669929919e556468d0bd78a2233e02fda283db241ec8964a02a32cdc2af)
(k 7 10 0x2e4cd3d46a8bd19e64a02fd578c52f4d55c89f3249eb1464af43c57e6497afd7093d0d559cac6ab249e88d5c9ab0166c447e879a05ea18a5697ae11c3350855890248cf346bd57217ae11622b5c2f57884cd3f9dae44ac33cfe76cd26a9fa569c8c579bd5ab19))))
(br 103
(br 129
(k 6 10 0x192cd384f50fd34ce1869013d435ab6422e449b341ad5a5ab86233b2721c27123c769eab9033bb4e13da743e4e17ace55a434bd19c5b8087a8952355a6b0ce930ce4e9ed9313)
(br 105
(k 6 9 0x29662fd1d22e5e6325fa2e48f56bd476898a74c91c2ad7ec443d55a7e9923f67313042b853e23d921c3334e52156c3411af511642ad5e6046a055ef52d59309)
(k 7 10 0xfd1fa80c2449a471112286a724ec9b6485cbd50979ccc3d456a7626127111e709a593919a8c88895570a762686ab47a8bd84bce66970ad7a9232ce2224a7ab2501848fd898f1444809250e246bd5e709a58fd1197aa1b391393d83dc3526ad07b89838c3526c91297a89493af5232fd84bce66af)))
(br 129
(k 6 9 0xbd3d4435217a91106756cc5733b132488fd26449612bd8089964a6c19d3243522265922f60221b2972b0c72888ab472a0256af45699280a667e404c92525eb9662265f313)
(br 105
(k 6 9 0x30cf5384888fd8c8d586a44465aa9093121ae17ea132b15e4ece18ca1a22431a5e26ad0c36a9c23561a15d5350d9d986d5848fd27e42b5626e5)
(k 7 11 0xe53f4396135d0e5619c6a909d2f5863d6322029989bc43d5094992b232e561856bc47ec04e589a5c3c5222e4e11e3190b12f4e178c4d5a212d52a415a7eb8626f164884af484b54899c6fd80a2c385094b8972bd264048ca1ae5192809caaf61d2c226764d9013962644c8ca1a89ab48990d70c052e3f50d2328690daaab44a491c35eac91c2868e17e8e35ec04193190f68d384c254b955f33)))))
(br 111
(br 137
(br 100
(k 7 12 0x4945e98afd125a9c143f6222c3254660a2f48d2949517a652c3191c2ad9aa3caa8fd4467a4d6624243dc1426cf71192a743864a88bc47ea323d9191453b4593d494c527a66c644f55591bf62227b231525ac64b0c960a144289c4418ad465166d0a24c9ec4e9165aa1e6ad5)
(k 7 15 0x1c45e98a5c96a813c531484225191f57a628bd35573112332313a232bd23288a35726acd4449c22e4d591a441ea8d5c9114147acd53a048cd51ab92229d628b127446962b96688cae44450648b15ab3924a1197aa4a8aae48abc48aa32d59188aa322e9c2bd27429467a35ea8aae49c9392d43691a8ca2e2ad59aab431446b348cb56223560a08d56ae44590e3d98a5cb566b01))
(br 145
(br 132
(k 6 10 0x17262a7c12a4eafe4a2f4ab35632c918a3143d4cd4686d335aab94184e9aabf1ea235aab91aac54889513ac51ab1964d541fb454a6c72b)
(br 140
(k 7 11 0x1fa8164d14234d5256bd17a6aab68ab9033d8d1a588ad326ee2f45862a8d276b15c8a68bf634edaacd13d46a82588c910eadbbb842b5c213f6140961135386aaa6867b0ae4f14688527cad5895f5344f95b61555aaf5)
(k 6 12 0x15b154144551164bf68aaf062c9622088d16aa8d256c58aae42c27e8b138ab42b6c2d51624ad1ab98aa0a0c94a98b3d88b3418b3d496220c59ea4492a7ac982b842e46697e58bf440b162a5560af5)))
(br 129
(k 7 10 0xc52f57226cc9669292763250143cd4669929b252c584c94949054a6861eb297e929629014f45e99a2b59215a9b1c56b319ac54384a2a62cd8882f6127082b62b7766aac2f62a80ae66a9d838562ad3265319)
(br 149
(k 6 8 0x838abe43d5fa4d98a26cb1a0c70ace121ecbd166b1136d58cca44c536424b9335061c2bd314cd1723f51966b556711)
(k 7 11 0x204ab0cd388cd3d51a3d58a31457b24b509e6ab35363345e9aaad1730119ac9518a33347cad478a527914a1e59ac919b0119a7aa62324ba44a44c71507ecc52203da6d9a1f495225c32509d354cd4d8cd70cc592136cd172628e166c96031127a70a620f6335aac940466d068a234bd15a64b34f50f23db866a2b470b2652324cd156e13d60a113412c49f0b63388931b567719)))))
(br 136
(k 7 11 0x1225690e44ce1162cd4b8709c44059a70a1516126692c55f430e1408af0e1335e25cddcd2384b94f8912bc40d5acd7c99c1a49f3e4bd2c4b619ab14b866b2503459132b4b969a3c5c9c266854a32b93850e172678984ea1289a6c5a95ae1226cd4b843c0d1615b3344d5e7b)
(k 7 11 0x16c335527099cd3212899091ed9280abc548a93387a99ac940c41ced1620ab969a3c9c8ed242f934e4a0935cabcd38c8f9151768a97cc9519819194d4335f34328697172af34e2aad1318a8e11e3354164a416321ea56d94b1948466768995e6791bf44d62a8295a2127a972679189aabc9ab4e26e9))))))
(br 75
(br 135
(br 179
(br 151
(k 7 12 0x1aa86cb424e1aaf0fd396526a901345e286b0c8895a314628fd50ca692276023c4f325a729ccc38c84d98c5897e5e94d569ccc386b845982567b290959ea929d4353621a8c96d862f4a52d4e516f26cbfa48c519efd9ea743f438b167b290c5389be4c9970d119a085997f19a6b54e709070bf6724e52d4d53a09b3853a1fc9359bb6527889499f390e15098a4dd261b13)
(br 149
(k 7 11 0x30468a02671aa354fd445c67b1f21a27b19c56bc44d4c52890ae38887b2bdfa1c67b0850e3355995a676a93342ccf6fb345f98a74871cd4628c186ca5fa18a992f5291d2d51a26a8d16698ae3888b31cdbf09)
(br 148
(k 7 12 0x149344608d51a3113f4f665d3c1db3353c5fa1c56a22c5aa871843aa57e2fcc350bf69216a6292d2a73556c44df3ce320f6fd266cb0c132d5a6297adf86b846285ecd5a2222c5196fd9e8cb17e65cce1b0910d9c862ba66713)
(k 7 11 0x1113ccdf13f6690184b5419aab38cd5a0854d7a66c44d537cf39a8798cb3c8505c6f357b362b3326a216e311966885c6612d59f84d5416694170b7c1ecdf1c2cb9aa16fd0c56f996404c5708d131471a54cb84c46672d))))
(br 151
(k 7 10 0x1fa0e6bd62c244d9e661b842f4ed3e4e1a4c4c9eaaa2b5355e8f324cc36689998c7324d8a18a5fa4cc372bfc061d3632e17693144ce17e865a4cc39abc49989b4f535679492b298a134b5e865b0c49986ff23309a6889b3c2fe933370c3417a31cf4933cdfe196933cc858a6c2ce6b3848933cc4669a5eacd9a2f54d1325ea4d86d5)
(br 153
(br 136
(k 6 11 0xcd212c51d26898a5f079ab59a2b4d15a8e13b5150c639ad484b557e37d8a7105e9cc63958bd18d093367a386321625ea6ce13fcd598a5415a5ebfce15f8e357c04789aacb)
(k 7 10 0x12d4051913da9c547c9c29ac3496a1676ba45e99a708cb262738593d19a5f97b499abf43f4ff3541fa955e9ab191822b59a65c5682f30305fe66b5602869fa16a748fd4a98b491567f85fbf5ab3117a156e13fd8b0196857cf4ad196c54045f95a62bfe2b4d))
(br 149
(k 7 11 0x1caff0cd315fe335e215acd315c7110c57fba471bf480a7a1014c956e3a090b9f85995acd20224ce38cbfe9ad50ad0e2bf49911678831ce162fcc3719ec618b31aac38588aba49a861d3616d526afd1aa66c45c68f)
(k 7 11 0x1093367ed50d53fe96df1fe6a856b867f111be79862bfe2237e6a3fce321676ba4456aa9ec447f8cd71bce7f2103cdca8abfc3e69a9ac3460823e1679d35358cb56963a472a2af326a85bf424dab119fcc424cfd9a85f9ecf30ad7fb3c4c5196ac2e7f2d)))))
(br 127
(br 187
(br 153
(br 128
(k 7 10 0x454df444ad0e9828e156869a16ad6aafc7c85689b52d362a17f156a82088d4894b4d82b04548d326c90a22771c2475697e304e95594f48426cbf1551b1426ae94bcf390846d362a384d308f2babc3b91e2fa8e22bd)
(k 7 11 0xa96898a5fc54609be0bec52fe2a20ad11c639946414b54b6e2c588a7c6a8c57486a99a5a8b5629c48297a718c69588cac1ecf537e2a097b86430d2fe6fa865fe9b150f1ad844cd48a99a62d36ff11388a1be45069aa1c54398f6238cd33cbd384ae234bd31c452a4853550437e824d6237189ab4828c126c950cda0ab62a2b45e96a5f0d15a9c411c5f5a97a66a5622f3))
(br 151
(k 7 11 0xd322669b84bd232f30e569afc242ad3cce5699ac90862a94bd3ce3288862c4486d34f3388bf4650915a5f899628c52b57b210c52fcfc4849962b7e0289a4c28cd37c8a52b5214ac2b642e514661c04a208ef90bf4994669cd46295b1110118ae52b6434d4c862a8c72b4dc24ac34d2a89ab4e517e9fc057b0b)
(k 7 11 0x14b106df4c41ca5b20256a8c56a4c8895a83a590120dbf2d15a80856c566217c833943851162c046988e41ab65a14a295325eb1474b9428d8a3a57b0120211d06ad90cfc4b5be37c33e5a33e6ae920256c44f39fc4c06697aad859ce5a9088f3cc479e71118a849110ea4cc04f679a4c79a4220a753e4cd88b3e963a42fbcd190d54869b0b25a668cd9ea16334c580c467f2b)))
(br 151
(br 137
(k 4 6 0x4366769139395a6f9139404e52f91f3f)
(k 7 12 0x11118b211366891943543391872b18a86b9484a421826898a56c3666484e51cb0d21299da484869b84d58ccfc94946395a6f90e590a124ace586a334db69c43961a28cd33cc7aa4e33492aa03a95b3394d3469be61a1ac619a70b8c8aacfc628c651be6229509faf430dca668ad0ea4294a9b5e8bf18c7330ca362d345f8e651be6421c2c5056cb509a6a7ebd27ed58c85f95a4fd8b2d2c29ecce2301))
(br 159
(k 7 10 0x1214d626df226f320a6a8c3748c588919445135689c90b74c85194454620c4e4a12dc4dbf4f1a60b6c333874c85111267186a99b3940617195188ca16a36f97c799be569d27a854af4d113aad888d13d47aab62a162cf38e328f)
(k 7 12 0x13d5265228cf337e42304ad15a6a99c304bea33cc2fb7e333b29a18b4d18b211c262ca6aa48462c56922f4a4b0488901a6b148684d98ac19093d88a8cbe3a4d54445352212b4d569ed7f3318669a262fc42d7e62ba45f98b110c596a0a86b0486871a562289ab666226d31a6898a988ccd1e23230642d31ea8695a254c52b501888c520a4065ac190ccd4617151c6431603210c541cac96c4dbf4f))))
(br 111
(br 151
(br 128
(k 6 8 0x88a74889c2811134c9c2bf088d155e2aaa2a0566cd089d150219b114e93570b14226af4c8cd2b59e2b4b32fcc570c342228cb344d633095997ed5)
(br 121
(k 5 7 0x2547a8bd789ab19212274cd252cf7a89d7e9e313)
(br 149
(k 3 3 0x2cc42ce695)
(br 156
(k 7 12 0x19a6a98b1146459c3427ae188a1a3d4e18ca54336228c8f586b2c889622c5354c9c2434c5948fd252f515b0d67c4c43462b844358a68b3622334679aaf538632464f53f4629e2166d1315fa4d5ea86a644e9e2e14a4669fa7a87b1ea634e8ad86b3e2767)
(k 7 11 0x385fa2b6521e2ad90c2c9685f996f515ae12f5e22daf5335ab1915e2f44e97ac570c448897a668cb2b457a45ea304bf2cc59af44a89165ab5c30d2522f5e22ce1a2c4e125a7aca46597af105ecb53370c355b13)))))
(br 159
(br 187
(k 7 10 0x454f324219b358c8cd4c62a4551915b0bb69c4918c52b616830ad50c35a17554f6462473d109336475526a85cc62a4d52313e1ab3556ccd0b8ca54578c57099a26cbf31462b362a504849c3358c859956cd90c044b6021620c73556b3d1e135385faad3cca0a0a2fe6b014e9e313)
(k 7 13 0x4251940491a23130831e29591a06899ac2fc5f9486898b114853589a4c9483c4d631a54a7a0e4620c9b25a9d1629aa3e26cf20241866a0c9b17d4620e270b25233e560ad345566ab35091e294bd42acf1aa859bf4c580cee2a0c52f502335563c4ab4693e2b466aacf1589336acee324b49d3c62620c405aaa344e1767))
(br 187
(k 7 10 0x4841c42be6b19569190cd57c46033310d908ad19e4e8ad86cd42966a82c065b13109689fa4258a0d5c19d4ab106e1084a54e6418e1819ad0baa8cb44c419968992c78a1a5b0d58ca1a898fd25b137095d5b23)
(br 179
(k 6 9 0x1c266c0462a1a85ca44a45792acf27670b0460c06671921642d11998cd5985997a67c25072b056ca68a96a7243856a7280cb42d49d9c93956ca59f13)
(k 7 10 0xcd4d4f14364220e530b1093361641911424889114d529849fd672b139888f12b5014149ca031196886b3e6a2ccc50c584a44304cf908572c65aad0c54150d608b52b59f3994c4c242e97a8c51ece98494526b094889ac242ccbd84a0c9686a9d4ab2f6129595894c345e91a709626ac650b12d17b0d2dc4d5b23)))))
(br 103
(br 151
(br 179
(k 7 11 0x3cc569e6af1e69b13b13129516223d6321c3295161a1824347356c641c32925270c355b13aa8f53f468c45191eb0d9c9e7330bd30536509093d57e1eb19445131c21ac6389c355ad310d3d6720e1aa9eb2907370c4434dea1ec631cdc30d568ad4360303)
(br 187
(k 6 11 0x1111eb19226809137acb509081bd4e20aa9d5c266ab62226c9a91196ab6269d2022543a99aad406234507ab4e3233622f1070ab5018192b0f53852a89ab5a70d)
(k 7 14 0x119434a5196e117e65bd41d2fd3d529898cd3d4658e144cf547cb4f13f6322f62291182434cd58877344cb5ace43f5c2668399a6e1869214650d7a866c4494c647a9c23860669c352a384f51c30d6580f9b0cd53a5a5610c670d561b331ea4e8f59487d3861b0309d769fa7a9454e61ad389ab44850912958bd63223e26f317e8699a23d0d3c57b01)))
(br 121
(k 6 9 0x20c295825ea6c4555a424f55a826e2af558ca43f6123f6260b13892b11096ac4bdb2c4d369d3c4898cd45496c4d628f)
(k 7 11 0x1134c5191133da55013446889f4057efd1da454ed6889b3857ec117a589422c5014d97e69884a16bd1eab1418ed2f441ac626e910b4652a698a53d5062bce1328334f541c2c7099b1107ca0cce445353dc4d3a222e13351355ab42ee6310b5e95a3d562831825e8f556b4e323042958258ba43e5ea66ab62a424e1336221d256a74f51d280818dfb3513b1156dde268f)))
(br 114
(k 6 9 0x102949ab191c25ec4c4a4d58c8b32029386d2c3d652709aa4a4e1868e93561215cfd89b4c84a2703)
(br 128
(k 5 6 0xfd31461a12d5226618f157a12bd056cb57a515fa17a56cce1ae1)
(br 149
(k 5 6 0x86d15212628c8c385cfc7ed2c4a69643485b55a709)
(k 7 11 0x10d9d85ec650d39ccd0307399b843d63286abc384d37e8f5818fd4d494bd50d99c4c90a223563234e1a4342c5ab197a9191a711435c20d37aca4629ea7ec646295b2557a6ac447088d2c4997a98a5ec4c3065a3046abe4fda5a062c4af99c35221e3191a71143545069c64e24cd0365bd4436662427169b844e9e242c9f95da64a535436660c69381c4d5b55))))))))
(br 67
(br 179
(br 111
(br 143
(br 81
(k 6 9 0xf518a7a94d6a97ab915a5c98a316221566ab346aae66b1522a858c5888c5212b96aa243162a9486aab4d12e4514d55cc066a4250185a94849ea3446aab59af9)
(k 7 10 0x10117315318a11f2ad399291eaf981afc669722f43cc5466be415ae15299e664a4f98185eb841e51b1511a5152d70a947a99a32cbf70be4e6ab07b4688d0bd4494a344cd7c9012030544480be53b33298f913a5294166c048c8a2cd62aad398cd2b446ae5e6af))
(br 153
(k 7 11 0xb99484fad4af2e632cf3e427d6a2323562a9b56888a2aa35c8e12e57e16aa119a4651564ab42747ab5546c515e51ae4a09aa85afc76344b920a36c641a2afa2972282ad66c55573f22622a7caad9a10196a4aa515a26d72cf3e5c30f)
(k 7 13 0x4986d85cfc9d9131470b18a5e96a56a4e7f1508d2856a5e8ff4355a22caf27d72cf0c580a32146b927c5c98b0119ead8a805b5ca7d06499012b48aa3229602b951cfe1633c2b50157cfe2687cb4818693e45fb552667867b8433e6b0987c9422aff56834c548abe4349f2cf9d84e69ecf8982b4c981a4ccf045572a356c2e7e52e1f29)))
(br 135
(br 121
(k 6 8 0x19f4b0b96785ca4ccf9fc944fd563255e67ca42d870a7ce626a70b355f1f052cd5155c8b96785095b2922ae32829aa528aae55f33)
(br 61
(k 7 13 0x444859c6d5074bfc85b567f2d0509a2749727f42c70b3e7e1db113f4d5a5ca433c284e6bf43439986b97091135470ca67f250ed5c9292e45cb864a274e30739293976a2ab9888bf17eb9748598e671ae4508735c94184afdab1f10d2d46aa22b94f89ac3456ca474a22b95786aa230921a949fa3b4e324a76a5ab988b857f33)
(k 7 11 0x1392b335295151873f26a9c9299f850529569faaf057ab64a24acf888bf7eb8449622295fa6ac26662bc889aaff0d31fc56abe6a1fc56972af92a2426a969ccd34f8ad3a55ea5135a9a7ecfb594c9e856b866a3a65a9c874a22b90e98f861b864af117ed5085848ad70ca441926ff9f8cf0bf42c2419ead928cf8882b59ebf7eb866667)))
(br 127
(k 7 12 0x7cca519454454f92965a94c2c8a880996ad315f31f25215ae31c6a33cc79d2e2a1e71552e328985697265a8e3eaf08aae51114696b548abce76d31aa5695e699461398aa8cf30ad395470b948bd1aab92b40cfb2c4d5aaf1aad32324662a31441a02ad222b985a8e5b3f)
(br 143
(br 87
(br 153
(k 7 12 0xe3068c455a749cc38cd18889d38c1cd5270c943853a71c455a4d5417494c5f9424455a15a50aa53a1cd727b1a25c8d12e63280a4a748d12e622a322a3999a1d2b0c540e68acd6c3011f28ac451a274cd222829f27370b2c399422b59251480b8596234e12a446c557222a8d3e42b55270d059af3)
(k 6 9 0xb3166274b93dc4414e263c566ad186e919a2dbcc668334bd2b573159a929222b98ca8c5683d55270c95113d9961968d465474b))
(k 4 9 0xd5369f2f5424ce6599f03))
(k 7 11 0x3a4f31fa74cb44f8af7cc942b62220e461f2a115b1192a7474a723f47a9ed922bd5a15aaf79ca419b2588870afc85acdfa3d4af749e6f112d2d49d2f4cd0e12a6eeed3d88899c38632888932362aaf568af139404a68b22ad3749294d48aaa48d1258489b8885311a9b8aa2c8ab4de6b9)))))
(br 135
(br 153
(br 111
(k 5 8 0xad26c24ab5315c29f0bd709411a2f966aac988f1435c2bf0735f8e10ce53cf24e94d36b9)
(k 7 13 0x15ead42c33d7e57bf4d51315f8e32e55f1109f2bca64d8be15ae142ce91c6385e2fd262d51c298c457e670b52e53e57856b857e859fa3b5d226ab910b5cafdaa02d4ad92bc5c2bf2bc4f95e16ce334c8c8f2689cd7eb9889ec56a1235439c457222afd24a6ac2c5ca1335073225155cc457e24a2f4b939c2438e22cd57a3c3858a5a88ab8d5e3b48ad043864a8ad3572f3))
(br 143
(k 7 12 0xcd315e65c8df6ad041ab4d9885cbce8273109276baa88f37294d2a3119e8a89cc13e4eae4e62e55f11156df9a8df13539b565b4f0668c584c467a3e65a3843949d80a5aa8b544e95e545c31107cb34e155b7e6b531e63556630cf35786a99e06186e1187113cc6197244cc35fb54b73f)
(k 7 13 0x4d488884c442bd9a70d064a3c4aaa32b93f4d50cf8cb7c528b9356160e157a3cdf49870bc470ae44e972df67c966a19e7b42c2ccbf42de2fd4445fb5442daa928d588a3c33d72f319e16a4eafd26df98d2c569fa3c48aae6224c445c95aa3389abf498c440da70afcb725478f1355e648470cb430cd36acc616494709d24c62279ae43864298a4a5fbc59f3f)))
(br 143
(br 111
(br 159
(k 7 12 0x27479ae40da2e646709037c98d5a2a43e492b855263648531725d1054e95a8906356b8602bf1e6406661728381aac809e6af0a55e8834053a2f456b355618a832232519a62c068a24a80ab4c56a8ad2226ac048a8c588bcd72a3)
(br 153
(k 6 11 0x22b710cf8c8cd8acd4f92223560a7c9054453a4652557b24232709a2ab26d6a3355e629115cbcc4e8cb5698a4442754b355c8b9445053857e22a52d14cd3855f01)
(k 7 13 0x24296d0464a02418e65449d4b4af7989d455094b547452624049d0f54053a6a973519a9314f6121019aae4f1909352bd2124709119386469ac0e8a23278cd4f9147013ce5b4f0659214555a48515425937b29906384c525a8aab43857f01398a9384274cd44a6c4d8f570cc4406a25546597f014ecd60753)))
(k 7 15 0x889d219a8f3c43352578c456623d113a5862a466b85e61c525404b945456a0279b35460e6e11ca4059a4662b6110154839c05c3251728a8294e62f4b971c15ca5150580ba43b5723841128d3995345454549c37f56992384cd80c44669418c871b34b9548cd70bce66af0e935491ab454e62153259f9b456952890ada9a7ef93382766aad20a2e49d9ab2d9f03))
(br 111
(br 159
(br 133
(k 6 9 0xd522abd5ca8c3457a579155c85324d7e91044afe6217ef13e65a2e642384d58c898ae4989728f045b56265cafe2aad0669aaa35c82dc4c6aa4d7f01)
(k 7 11 0xbf2269d23c44e6a918cd113518888891a9f8aae445606ab080cd6329286aab51189a4c23cb989b3c2e4a26785cabcd6222b92d5364651112c559726b18a5c919569e62e4c58094e9e1e680ae440572ab2f9190a0c551956b2456af48c87915e8d88ae51e0da38470ae646ad111416264450570b242bc6aae6228290570c057f33))
(k 7 11 0x15a80c84224f92960221a4d572ad21ac918a82c064240433ea257c142e4f233d5f114d6333309d998cf9084456acf96c4c324ad90a123e4e1444f396865ab4bf7e8bf2e60622caf28b091e72d28a86bf4659730335a162e48ca1a464fd1730db8ab488a0a8687132dfac920a5cbce6723))
(k 6 10 0x4645f95a3cd731513a7889f5cc450b44c2b4a64b5215991179abc898f12e4f64651e11582ae5d22cc80afc5ea3c48a02b9888b979b4c226bf7e8bf2b498ae62213aad1925685caa49d33afe4b03)))))
(br 111
(br 127
(k 6 8 0x15ecf226a1ca4878cf89cb4888ad18301968f3849139c879a7e1f2f10d31496a1a80b053e33d5f2b)
(br 143
(k 7 11 0x2b4e69b1f2315ea84a8c4da6a20482a227ca748c936d566848c65137a8bd10139cb4304e7397088344c628cd4093a6aa6c5061e95a027384acc78905404e64947cb34f5193054d8f94052d4e52910146d14f19a94d17b414a4f18c83cd01a2a72730cf39ccdc2af)
(br 151
(k 7 11 0x3f467c3487a3215ed133c6a8794eace2215ef90af56b3e1acd0739287318a92a6e1e31480a72b38892d3c63226ca3266af86b845992d4e4f167826d6a57ce61af51e68086098a9f28cbf18a8ca4a95a02b3398cf24ac124ab34d8809e6cf57c242b47f6793610d809e620672cf578a2a043d67280a74d5067bf5026a96d6713)
(k 7 11 0x20233ccb949354a4e126acd2229aa52af2524a5c2c18cccc2cccf8c8c5888bf19eaf86867abe032b1662032d25a9989d9cca59f1304dcd64a968b326e5233c67ace5626c4e9356aacd9a20c67a6c3153e7325a86a4a26b0d18a734f8c51831943467983254dccdc2267294d6270f))))
(br 135
(br 87
(k 7 14 0x32cf34bc38a323cd36698952b5c3293fc65c34e31295992979d2c3e4a59792f3f47fa5ee91925ebcc19e99a64a59a9facb848ad15b11266fd3cc294ad5e9921959f2f10d99b2dc2731fa868979970d7f83987fb3da6ad04955b2999b2dc3391964d52579871b851397bc4929fa569c623e732cce3338b34ccf626653132569ccb30a54cb8e5e1ccb34cd964d497c95e6cd)
(br 103
(k 6 11 0x3f5292750d074bf5625284dcbcf35e8cb5a9cc1cd664db344bd7e658ad4d8fd162cb26697ab4e6e1139948ab54e6a1fc14a5b408cd4eacc9b97c4c9a85699e56ff)
(k 7 11 0x355f2b513a719aab309d59a443cd3a719414bd356aa944cdc686a6c6a8d53cd4a5352f599cc3543990133b14c195873264f397bfc56869ab5926587c94a671e6529cd8a34c97a668524b3960b8494a5ea78d324ce32cd2225eb33987192639cac38d162f4f939cbdfe1fcd322c34e9a4cd2f60a1445bc44d55a7c9cdc2bf)))
(br 127
(k 6 9 0x1ca628c57c9831f060cb5398c828d2a65cb6220469ed86222f92034d51c7e96af1094b4568e52b48c9eab5a698267ce63ed3)
(k 7 12 0x1821cd5a9381b3c9198238444af4e60b5232f54093a86ce4799924455a73334f167abc4247b69a062cd03679114b4889e6f129a5999f390c334d390d3929d288c24f63e478c4484ca5474b1539294588860b94ed3d67228cd33845ea6cab1115e8e560b8cc24d4f9385111825ea8c264e160888ab59e4057b2f1825ebcce60f94d94288a02f366ccd5f1f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [125] [131, 119] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
