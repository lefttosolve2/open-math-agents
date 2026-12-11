import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1`

Proves hypothesis `H1` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1` by extending to `218` sites with `217` set to
`false` and refuting via 512-bit-lane SIMD unit propagation (`force3Fast` / `force15` / `advance`),
lane compaction (`compact`), 2-free 15-AP hybrid auto-splitting (`two15` + `firstBit` + `stepTier` +
`stepPrio` / `probeClose`), and palette-compressed subtree encoding (`collect4` / `reject4`), checked by
`decide +kernel`.
-/

namespace OMA.W315Cert

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change (a ^^^ b).testBit i = true ↔ _
  rw [Nat.testBit_xor]
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  unfold joinBits
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  unfold joinBits
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma one_lt_512 : 1 < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ,
          show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

private lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

private def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

private def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_cases hex : ∃ t < 15, c (a + t * d) = true
  · exact hex
  · exfalso
    apply hn
    refine ⟨false, a, d, hd, hbound, ?_⟩
    intro t _
    cases hc : c (a + t.val * d) with
    | false => rfl
    | true => exact False.elim (hex ⟨t.val, t.isLt, hc⟩)

private lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

private lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

private def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

private abbrev State := Nat × Nat

private def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

private def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

private def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

private lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

private lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2 ^ n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq] at h
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2 ^ n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private lemma diffuse_bit_of (n m i x : Nat) (hx : x < 2 ^ n) (hb : Bit m (i + x)) :
    Bit (diffuse n m) i := by
  induction n generalizing i x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simpa [diffuse] using hb
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq, bit_or]
    by_cases hlt : x < 2 ^ n
    · exact Or.inl (ih i x hlt hb)
    · right
      rw [bit_down]
      have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      exact ih (i + 2 ^ n) (x - 2 ^ n) hx' (by rwa [show i + 2 ^ n + (x - 2 ^ n) = i + x by omega])

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

private lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

-- Bit-parallel 2-free 15-AP detector + priority-tier first-bit selector
private def two15d (d ok b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let b1 := Nat.shiftRight b d
  let ok1 := Nat.shiftRight ok d
  let z2 := Nat.land b b1
  let o2 := Nat.lor (Nat.land b ok1) (Nat.land ok b1)
  let t2 := Nat.land ok ok1
  let b_2 := Nat.shiftRight b d2
  let ok_2 := Nat.shiftRight ok d2
  let z3 := Nat.land z2 b_2
  let o3 := Nat.lor (Nat.land z2 ok_2) (Nat.land o2 b_2)
  let t3 := Nat.lor (Nat.land o2 ok_2) (Nat.land t2 b_2)
  let z2_2 := Nat.shiftRight z2 d2
  let o2_2 := Nat.shiftRight o2 d2
  let t2_2 := Nat.shiftRight t2 d2
  let z4 := Nat.land z2 z2_2
  let o4 := Nat.lor (Nat.land z2 o2_2) (Nat.land o2 z2_2)
  let t4 := Nat.lor (Nat.lor (Nat.land z2 t2_2) (Nat.land o2 o2_2)) (Nat.land t2 z2_2)
  let z3_4 := Nat.shiftRight z3 d4
  let o3_4 := Nat.shiftRight o3 d4
  let t3_4 := Nat.shiftRight t3 d4
  let z7 := Nat.land z4 z3_4
  let o7 := Nat.lor (Nat.land z4 o3_4) (Nat.land o4 z3_4)
  let t7 := Nat.lor (Nat.lor (Nat.land z4 t3_4) (Nat.land o4 o3_4)) (Nat.land t4 z3_4)
  let z4_4 := Nat.shiftRight z4 d4
  let o4_4 := Nat.shiftRight o4 d4
  let t4_4 := Nat.shiftRight t4 d4
  let z8 := Nat.land z4 z4_4
  let o8 := Nat.lor (Nat.land z4 o4_4) (Nat.land o4 z4_4)
  let t8 := Nat.lor (Nat.lor (Nat.land z4 t4_4) (Nat.land o4 o4_4)) (Nat.land t4 z4_4)
  let t15 := Nat.lor (Nat.lor (Nat.land z8 (Nat.shiftRight t7 d8)) (Nat.land o8 (Nat.shiftRight o7 d8)))
                     (Nat.land t8 (Nat.shiftRight z7 d8))
  let s1 := Nat.lor t15 (Nat.shiftLeft t15 d)
  let s2 := Nat.lor s1 (Nat.shiftLeft s1 d2)
  let s4 := Nat.lor s2 (Nat.shiftLeft s2 d4)
  Nat.lor s4 (Nat.shiftLeft s4 (Nat.mul 7 d))

private def spreadUp (M : Nat) : Nat → Nat → Nat
  | 0, m => Nat.land m M
  | n + 1, m =>
    let v := spreadUp M n m
    Nat.land (Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 1 n))) M

private lemma masked_spreadUp {g : Nat} (n m : Nat) :
    Masked 218 g (spreadUp (tiles g (low 218)) n m) := by
  cases n <;> exact masked_and_M le_rfl

private lemma spreadUp_at {g j : Nat} (hj : j < 2 ^ g) (n : Nat) (hn : n ≤ 8) (m : Nat) :
    ∀ x < 218, AtBit j (spreadUp (tiles g (low 218)) n m) x ↔
      ∃ y ≤ x, x < y + 2 ^ n ∧ AtBit j m y := by
  induction n with
  | zero =>
    intro x hx
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, Nat.pow_zero]
    constructor
    · intro h; exact ⟨x, Nat.le_refl _, by omega, h⟩
    · rintro ⟨y, h1, h2, hy⟩
      have hxy : y = x := by omega
      subst hxy
      exact hy
  | succ n ih =>
    intro x hx
    have ih' := ih (by omega)
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, bit_or, diffuse_shift_eq]
    have hk294 : 2 ^ n ≤ 294 := by
      have : 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans this (by decide)
    constructor
    · rintro (h1 | h2)
      · obtain ⟨y, hy1, hy2, hmy⟩ := (ih' x hx).mp h1
        exact ⟨y, hy1, by rw [Nat.pow_succ]; omega, hmy⟩
      · obtain ⟨hle, hv⟩ := rawL_at (N := 218) le_rfl hj hx hk294 (masked_spreadUp n m) h2
        have hsub : x - 2 ^ n < 218 := Nat.lt_of_le_of_lt (Nat.sub_le x (2 ^ n)) hx
        obtain ⟨y, hy1, hy2, hmy⟩ := (ih' (x - 2 ^ n) hsub).mp hv
        exact ⟨y, by omega, by rw [Nat.pow_succ]; omega, hmy⟩
    · rintro ⟨y, hy1, hy2, hmy⟩
      by_cases hlt : x < y + 2 ^ n
      · exact Or.inl ((ih' x hx).mpr ⟨y, hy1, hlt, hmy⟩)
      · right
        rw [bit_up]
        refine ⟨by omega, ?_⟩
        rw [show 512 * j + x - 2 ^ n = 512 * j + (x - 2 ^ n) by omega]
        exact (ih' (x - 2 ^ n) (by omega)).mpr ⟨y, by omega, by rw [Nat.pow_succ] at hy2; omega, hmy⟩

private lemma spreadUp8_at {g j m x : Nat} (hj : j < 2 ^ g) (hx : x < 218) :
    AtBit j (spreadUp (tiles g (low 218)) 8 m) x ↔ ∃ y ≤ x, AtBit j m y := by
  have h := spreadUp_at hj 8 (by decide) m x hx
  constructor
  · intro hb; obtain ⟨y, hy, _, hmy⟩ := h.mp hb; exact ⟨y, hy, hmy⟩
  · rintro ⟨y, hy, hmy⟩; exact h.mpr ⟨y, hy, by omega, hmy⟩

private def firstBit (M m : Nat) : Nat :=
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  Nat.land m1 (Nat.xor M above)

private lemma firstBit_spec {g j m : Nat} (hj : j < 2 ^ g) :
    let fb := firstBit (tiles g (low 218)) m
    Masked 218 g fb ∧
    ((∃ p < 218, ∀ x < 512, AtBit j fb x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j fb x)) := by
  let M := tiles g (low 218)
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  let fb := Nat.land m1 (Nat.xor M above)
  have hmfb : Masked 218 g fb := masked_and_left (masked_and_M le_rfl)
  refine ⟨hmfb, ?_⟩
  have hfb_at : ∀ x < 218, AtBit j fb x ↔ AtBit j m1 x ∧ ∀ y < x, ¬ AtBit j m1 y := by
    intro x hx
    have hM : Bit M (512 * j + x) := (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    change Bit (Nat.land m1 (Nat.xor M above)) (512 * j + x) ↔ _
    rw [bit_and, bit_xor]
    simp only [hM, true_iff]
    constructor
    · rintro ⟨hm1x, hna⟩
      refine ⟨hm1x, fun y hy hmy => hna ?_⟩
      apply bit_and.mpr
      refine ⟨?_, hM⟩
      rw [bit_up]
      refine ⟨by omega, ?_⟩
      rw [show 512 * j + x - 1 = 512 * j + (x - 1) by omega]
      exact (spreadUp8_at hj (by omega)).mpr ⟨y, by omega, hmy⟩
    · rintro ⟨hm1x, hnone⟩
      refine ⟨hm1x, fun ha => ?_⟩
      have hsh : AtBit j (Nat.shiftLeft (spreadUp M 8 m1) 1) x := (bit_and.mp ha).1
      obtain ⟨h1x, hv⟩ := rawL_at (N := 218) le_rfl hj hx (by decide) (masked_spreadUp 8 m1) hsh
      obtain ⟨y, hy, hmy⟩ := (spreadUp8_at hj (by omega)).mp hv
      exact hnone y (by omega) hmy
  by_cases hex : ∃ p < 218, AtBit j fb p
  · left
    obtain ⟨p, hp, hfbp⟩ := hex
    obtain ⟨hmp, hminp⟩ := (hfb_at p hp).mp hfbp
    refine ⟨p, hp, fun x hx => ?_⟩
    constructor
    · intro hfbx
      have hx218 : x < 218 := by
        by_contra hge
        exact hmfb j x hj (by omega) hx hfbx
      obtain ⟨hmx, hminx⟩ := (hfb_at x hx218).mp hfbx
      by_cases hlt : x < p
      · exact False.elim (hminp x hlt hmx)
      · by_cases hgt : p < x
        · exact False.elim (hminx p hgt hmp)
        · omega
    · rintro rfl; exact hfbp
  · right
    intro x hx hfbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmfb j x hj (by omega) hx hfbx
    exact hex ⟨x, hx218, hfbx⟩

private def RootOnly (g m : Nat) : Prop :=
  ∀ k, m.testBit k = true → k % 512 = 0 ∧ k / 512 < 2 ^ g

private lemma rootOnly_tiles1 (g : Nat) : RootOnly g (tiles g 1) := by
  intro k hk
  by_cases hlt : k / 512 < 2 ^ g
  · have hdiv : 512 * (k / 512) + k % 512 = k := Nat.div_add_mod k 512
    have hb : Bit (tiles g 1) (512 * (k / 512) + k % 512) := by rwa [hdiv]
    have h1 := (tile_bit g (m := 1) one_lt_512 hlt (Nat.mod_lt k (by decide))).mp hb
    have hx0 : k % 512 = 0 := by
      by_contra hne
      have hb1 : (1 : Nat) < 2 ^ (k % 512) := Nat.one_lt_two_pow hne
      have hfalse : (1 : Nat).testBit (k % 512) = false := Nat.testBit_lt_two_pow hb1
      rw [Bit, hfalse] at h1
      exact Bool.noConfusion h1
    exact ⟨hx0, hlt⟩
  · have hge : 512 * 2 ^ g ≤ k := by omega
    have hbound := Nat.lt_of_lt_of_le (tiles_bound g (m := 1) one_lt_512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [Nat.testBit_lt_two_pow hbound] at hk
    exact Bool.noConfusion hk

private lemma shift_root_bit {g hit p j x : Nat} (hr : RootOnly g hit) (hp : p < 218) (hx : x < 512) :
    AtBit j (Nat.shiftLeft hit p) x ↔ x = p ∧ AtBit j hit 0 := by
  change Bit (Nat.shiftLeft hit p) (512 * j + x) ↔ _
  rw [bit_up]
  constructor
  · rintro ⟨hle, hb⟩
    obtain ⟨hmod, _⟩ := hr (512 * j + x - p) hb
    have hxp : x = p := by omega
    subst hxp
    exact ⟨rfl, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨by omega, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩

private def PrioInv (N g j : Nat) (st : Nat × Nat) : Prop :=
  Masked N g st.1 ∧
  RootOnly g st.2 ∧
  ((∃ p < N, ∀ x < 512, AtBit j st.1 x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j st.1 x)) ∧
  (AtBit j st.2 0 → ∀ x < 512, ¬ AtBit j st.1 x)

private def stepPrio (undec p : Nat) (st : Nat × Nat) : Nat × Nat :=
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  (Nat.lor st.1 (Nat.shiftLeft hit p), Nat.xor st.2 hit)

private lemma stepPrio_inv {g j undec p : Nat} {st : Nat × Nat} (hp : p < 218)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepPrio undec p st) := by
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  have hrhit : RootOnly g hit := fun k hk => hr2 k (bit_and.mp hk).2
  have hm_shift : Masked 218 g (Nat.shiftLeft hit p) := by
    intro j' x hj' hlo hhi hb
    obtain ⟨rfl, _⟩ := (shift_root_bit hrhit hp hhi).mp hb
    omega
  refine ⟨masked_or hm1 hm_shift, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hit) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hit k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · by_cases hhit : AtBit j hit 0
    · left
      have havail : AtBit j st.2 0 := (bit_and.mp hhit).2
      have hemp := hdisj havail
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp x hx ha)
        · exact ((shift_root_bit hrhit hp hx).mp hb).1
      · rintro rfl
        exact Or.inr ((shift_root_bit hrhit hp hx).mpr ⟨rfl, hhit⟩)
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = q
        rw [bit_or]
        have hns : ¬ AtBit j (Nat.shiftLeft hit p) x := fun hs => hhit ((shift_root_bit hrhit hp hx).mp hs).2
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hns hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
        rcases bit_or.mp hb with ha | hb
        · exact hemp x hx ha
        · exact hhit ((shift_root_bit hrhit hp hx).mp hb).2
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hit) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hit 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hit 0 := hav.mp h2
    change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hs
    · exact hdisj h2 x hx ha
    · exact hnh ((shift_root_bit hrhit hp hx).mp hs).2

private def stepTier (M cand : Nat) (st : Nat × Nat) : Nat × Nat :=
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  (Nat.lor st.1 hit, Nat.xor st.2 hitRoot)

private lemma stepTier_inv {g j cand : Nat} {st : Nat × Nat} (hj : j < 2 ^ g)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepTier (tiles g (low 218)) cand st) := by
  let M := tiles g (low 218)
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  obtain ⟨hmhit, hhit_spec⟩ := firstBit_spec (g := g) (j := j) (m := Nat.land cand availM) hj
  have hit_imp_avail : ∀ x < 512, AtBit j hit x → AtBit j st.2 0 := by
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmhit j x hj (by omega) hx hbx
    have hca : AtBit j (Nat.land cand availM) x := (bit_and.mp (bit_and.mp hbx).1).1
    have hav : AtBit j availM x := (bit_and.mp hca).2
    obtain ⟨y, hyx, hy2⟩ := (spreadUp8_at hj hx218).mp hav
    obtain ⟨hmod, _⟩ := hr2 (512 * j + y) hy2
    have hy0 : y = 0 := by omega
    rwa [hy0] at hy2
  have hroot_iff : AtBit j hitRoot 0 ↔ (∃ p < 218, AtBit j hit p) := by
    constructor
    · intro hr0
      obtain ⟨hdif, hav⟩ := bit_and.mp hr0
      obtain ⟨x, hx, hbx⟩ := diffuse_bit 9 hit (512 * j + 0) hdif
      have hbx' : AtBit j hit x := by simpa [AtBit, Nat.add_assoc] using hbx
      have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbx'
      exact ⟨x, hx218, hbx'⟩
    · rintro ⟨p, hp, hbp⟩
      apply bit_and.mpr
      refine ⟨?_, hit_imp_avail p (by omega) hbp⟩
      exact diffuse_bit_of 9 hit (512 * j + 0) p (by omega) (by simpa [AtBit, Nat.add_assoc] using hbp)
  refine ⟨masked_or hm1 hmhit, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hitRoot) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hitRoot k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · rcases hhit_spec with ⟨p, hp, hpiff⟩ | hemp_hit
    · left
      have hbp : AtBit j hit p := (hpiff p (by omega)).mpr rfl
      have hemp1 := hdisj (hit_imp_avail p (by omega) hbp)
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp1 x hx ha)
        · exact (hpiff x hx).mp hb
      · rintro rfl; exact Or.inr hbp
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp1
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = q
        rw [bit_or]
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hemp_hit x hx hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
        exact (bit_or.mp hb).elim (hemp1 x hx) (hemp_hit x hx)
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hitRoot) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hitRoot 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hitRoot 0 := hav.mp h2
    change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hbh
    · exact hdisj h2 x hx ha
    · have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbh
      exact hnh (hroot_iff.mpr ⟨x, hx218, hbh⟩)

private def coreMask : Nat := Nat.shiftLeft (low 61) 84
private def midMask : Nat := Nat.shiftLeft (low 99) 64
private def prioPts : List Nat :=
  [140, 134, 75, 92, 144, 155, 87, 84, 83, 147, 150, 77,
   69, 80, 152, 143, 132, 138, 78, 73, 153, 72, 129, 141]

private def pickHybrid (g M : Nat) (s : State) : Nat :=
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  let st0 := (0, tiles g 1)
  let st1 := stepTier M (Nat.land in2 coreM) st0
  let st2 := stepTier M (Nat.land in2 midM) st1
  let st3 := stepTier M in2 st2
  let st4 := prioPts.foldl (fun st p => stepPrio undec p st) st3
  let st5 := stepTier M (Nat.land undec midM) st4
  let st6 := stepTier M undec st5
  st6.1

private lemma pickHybrid_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickHybrid g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  unfold pickHybrid
  dsimp only
  let M := tiles g (low 218)
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  have h0 : PrioInv 218 g j (0, tiles g 1) := by
    refine ⟨fun _ _ _ _ _ h => by simp [AtBit, Bit] at h, rootOnly_tiles1 g,
      Or.inr (fun _ _ h => by simp [AtBit, Bit] at h), fun _ _ _ h => by simp [AtBit, Bit] at h⟩
  have h1 := stepTier_inv hj (cand := Nat.land in2 coreM) h0
  have h2 := stepTier_inv hj (cand := Nat.land in2 midM) h1
  have h3 := stepTier_inv hj (cand := in2) h2
  have hfold : ∀ (xs : List Nat) (u : Nat) (st : Nat × Nat), (∀ p ∈ xs, p < 218) → PrioInv 218 g j st →
      PrioInv 218 g j (xs.foldl (fun acc p => stepPrio u p acc) st) := by
    intro xs u
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons p rest ih =>
      intro st hmem hst
      exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem p hq))
        (stepPrio_inv (hmem p (List.mem_cons_self ..)) hst)
  have hall : ∀ p ∈ prioPts, p < 218 := by decide
  have h4 := hfold prioPts undec _ hall h3
  have h5 := stepTier_inv hj (cand := Nat.land undec midM) h4
  have h6 := stepTier_inv hj (cand := undec) h5
  exact ⟨h6.1, h6.2.2.1⟩

private lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

private lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (Nat.lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (Nat.lt_of_lt_of_le hj1 hsz) hlo hhi hb1

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

private def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

private lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall ⟨k, hk⟩)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rw [diffuse_shift_eq]; omega)
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', Nat.lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

private def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 13 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

private lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 13 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        have hjfg : jf < 2 ^ gf := Nat.lt_of_lt_of_le hjf hfsz
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickHybrid_spec (g := gf) (j := jf) hjfg sf
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

private def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

private def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

private lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

private def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

private def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

private lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

private def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

private lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

private lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private def initR : Nat := 0x81000020000000000000000000000
private def initB : Nat := 0x200000000000000000000000007e000000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro r hp0 hp1 hp2 hp3 hnoRed hnoBlue
  by_contra hnoEnd
  let c : Nat → Bool := fun i => if hi : i < 217 then r ⟨i, hi⟩ else false
  have hc_lt : ∀ i (hi : i < 217), c i = r ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hc_ofNat : ∀ i (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    have heq : Fin.ofNat 217 i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [heq, hc_lt i hi]
  have hnoGoal : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hmono⟩
    cases b with
    | true =>
      simp only [ite_true] at hbd hmono
      have ha2d : a + 2 * d < 217 := by
        by_cases h217 : a + 2 * d = 217
        · have hc217 : c 217 = true := by
            have := hmono ⟨2, by decide⟩ (by decide)
            rwa [h217] at this
          have : c 217 = false := dif_neg (by decide)
          rw [this] at hc217; exact Bool.noConfusion hc217
        · omega
      apply hnoRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2d
      intro t
      have ht2 : t.val ≤ 2 := by omega
      have hlt : a + t.val * d < 217 := by
        have := Nat.mul_le_mul_right d ht2; omega
      rw [← hc_ofNat _ hlt]
      exact hmono ⟨t.val, by omega⟩ ht2
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbd hmono
      by_cases hlt : a + 14 * d < 217
      · apply hnoBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have ht14 : t.val ≤ 14 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht14; omega
        rw [← hc_ofNat _ hi]
        exact hmono t ht14
      · have heq : a + 14 * d = 217 := by omega
        apply hnoEnd
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have ht13 : t.val ≤ 13 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht13; omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          rw [Nat.sub_mul]
          have := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
          omega
        rw [hidx, ← hc_ofNat _ hi]
        exact hmono ⟨t.val, by omega⟩ (by omega)
  apply h c hnoGoal
  constructor
  · intro x hx hh
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 115 ∨ i.val = 89 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 115 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 89 (by decide)]
      exact hp3
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 115) ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      exact dif_neg (by decide)


private def palCh0 : Nat := 0xbeb82fb6307eb0adaeaa2b2834352aa936a83ba7a6ac4ba42e32a1a3993339539b5c7c8ca07556766b418a587450a560908fa23a5438625298449484373c829c9e9f5a9d4e57963d64888e9a4049424379638355787b5e7d5b874a3e678b914f518061894897684547774c69935d4d5f92958185
private def palNc0 : Nat := 0xbead1e35b67e3ba9b0aa412aa834aea7533236a3a1a033ac7ca43da69c6b76588a2e623874376039993c8fa550675a44563a648252949f4b909b754f4963549d43558b9a8496619e42915e796898a27d88835b3e4e785c457b69978e514a4048775f875747804c5d95898c8593814d92

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d r1 r2 : Nat) {st : State} (h : reject0 d r1 r2 st = true := by decide +kernel) : Impossible st :=
  of_leaf0 h

private theorem k (d g r1 r2 height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g r1 r2 height code st = true := by decide +kernel) : Impossible st :=
  of_check4 h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x4000081400020000000000000000000000, 0x200000000000000000000000007e000000000000000000000000000) :=
  (s 132 (s 91 (k 5 6 2 4 11 0x126ea734109ce48ba23dcaaeb445835a3779cd1ad869596f586a9dc92f458b0272963d0b0488c12d951a316704d1a5a8423161f3) (s 117 (k 5 6 2 5 10 0x186a8d0aec8e7ee841b61a74e061b42ae6c9052334a32de6a8d0eee73ae40ce68932ae7b48b11e660bd5f7afd0a4d326544f335dc030f8ba4c17a4f5256a3) (s 137 (k 5 7 2 5 12 0x1d2ab64f36e42f3278f28665d2c9fc37ca69d1f17b65d8b951c8638af82cc68cad7db342ac0943e5ae7298cf99ede4ea619c14970436623848846fc94ae8e2a279b309bb3483ff59f3058660f4716cb74b) (k 5 9 3 5 17 0x15bc5ebd5eed82f24dc14c332acc0ad86f85c689b5cb2536566870c566a4e926c51ba35622dc2e342ce8c72c4bc88d59c3359b45d5bd0c09964cf2de9d2bb8d0c6a34960b996cb4cfae70cc76f5395bc28e8de330ddca09acdeaed98272b6e70d43736625dad86ee441f315ded6f5391b13948912b0df27cdf4ac844c76c3280d695bede245ae4cc8fbf0865e46fe1d4f071360e4c0a26489f2b90d246c37ea61326353a5a397eef217c37bcd5657c3d43c19660ec3616d0dcb89893eca92eb0de5547862b3b2e9ad1e48ab6c8f361b273e0d694f53579b186b73b343f5baed841be9b579b2f37c3bcaac334db0c72e0988ecb15bf7f652bf4d82ae45c91e75cc9fa25c4bcb0b81772751a67c32c83ac4c412e940db637da7464d8fefe4b134ad2647dfbd1ba518d8266c3e39331a6db2e0979b34f68159b00b917cde2d46f36aff5c0cb7726749ac8adaafd6064cda9f6494970f61bb45b04ee624e53593e613f1a24ec64a35f93d505f047db43e188e73bdc56c13a062c7aab6cb6131a196fb60f6b856da7c39c8df2c095cde6e11895ce2cab21f2d93ecf29b042a7e9ee77360bc90d7e5ba55b64bb2fa9a2de9a54c554bbf31af2913ca44f75bb2f8b0593d11a0264c5182596d5fcb518346cf181d13b9b71fb5ed57e992fbc2a604526aa41fe22a06f409f0cc78b528ea944afe6957ea266325fb55e198cd498a3e2be40f17bc4074ca559780c5cc74309a8df1854d1b071a31f538941b315b8c33f11f32ae0b)))) (s 117 (k 5 9 4 5 18 0x94d54861a37c859a1cde95406249cfac95cfbe69991134398ad371fc4731a64c16a0e268732277c21e85e49b4cc54a744dc676bb49b5cccb82d1e62aec463ed23c320a07f5df09997ec16a8d22e22407239bcdaa51b541c911ceffb4dccbb8ce9ca479a497c28d557ace66b10df078ff48703354e6635c9081bc4d82b5fa275dcb11c2dd3b799a53fb5d57a072394df379ae712f16888382daaeeba2926553a779d01b162435c65668561c4e64cda9da456d92884cfb2cb7ab2a696fc0211431cf5675955219ed8e4a5c664db2c35c8e99f119a2c7794b8d46871cf89978e74ce7375ea8ce3ba289c49c674d2bb1fe42b3ba652879c114271339de0690fda99dc2b91b5dc79c11093864d86e24b7cdd998d3e62d81a503315a659ed51b97a36cb9709ae5d12b5d8b8260b4cec35a82391b8df533c175fd33a8326e35cb0da8c11ab12b13eb9f8b4868929a64cc663d83f8b0da23565566424c539dfb31df7829ce615cad95a831e6f49c55462543305a55cb39cdcbb0d52e2a6952625b0daef85c969cacc24dc974bce615b0d3228cb30352b0676d83c8d427079e642f0439a5e8c7adcbc184d3235d04c09b71ffa5fed1549993b9a4c7519a4cd06e50cc9265d268f322e091ac0729d3e6d06f043a6a3484329992441f342e174fe942063977cdab) (s 87 (k 5 9 3 5 16 0x306cb20e2056f299df9d5b929381b0cd3f4d45bbce20ac94d9c33ab027c9c78ba3f299c0864d56de70f527025a2598c17a9da4c9f57d348a49cb71ca44f16ef1793f3dff70f92a1f6516d664e858cd197cf1a2d7702e450cc79bcd13c0bc2c9c1925e9649f50264990ab8cc43ad5f8af9c97d4df82a8b7d4d9c319c8f935dc6919d8f7ab14c8ea6392563c14e992d77de16ee478dd16f0eae8663b2d36f53a6a777ee0be7ea697e913d438df1eed4650d5449189c8663cc09f4d14d93a6d1732f3303b7dcad12e9bc3b1a3cc922579918d64cf130de802cb1968d70ddf9e929392f93c9ca771f05110cc8bb4f1f27b4de127ddc70967093eff5dc58f868d6c4555ae9c03b2deac4ba1927a836d371a13e4787d4dae7b8da333266341f8d5ae39e09ce4e6a6a27b85b5c33e8f665587f04cfa3e98cd19df3f2035c7c3ab65b67b4eaadf67f7a7316ed562786a5c2923c9a804b0e66d1242f13db8c2c80e4729466844423f18e74f0e4ec6d3edf0f771b0b6592a9169b3199315b3ef3258f7057e78952f578769b731bc31e683866c3) (s 92 (k 5 9 3 5 17 0x2d6a77b1d7c260bbbe1222c22449a33fcbd495281381af7c96961973a01e689920210e5a09722527d35cf6453d6a4490ec9ba273bf5169a2512b4c982fbabed9f4ce8629b28212663227d933e96251b99e87037a9b2a37eab1fe919d87ca8dc0750c6920c1205c9bacd31aa4c99a5927121b6c99d3a02431c1635ca7d34dd6844e268d7498e39ec816dde440c8d6a4027ca24a2e6431b0e55a130ab82fd3e9b9a1cd011301a4d15a6fa41aed7b8402537b9a05c99913867593a092c8a6c2d11e1ec549bac4ec76b5c26a702691012864cd1990d86fa51980518b6fbf510f6fb80ea2260c49ad9726d90668ce18e3ec8a419e6746f5797a66295a644f16e95f3b2d26df11be6419b0f478b7a8734cfa28feab5f484345cb924676935227be08a348fa1c7644cd172ce7a52403fcd03541f4d3238fab8699a4cee39fa2193f5c439cf4bcae867ab4b92f56fd42d4e268d09331c17ea75c9245c252804c8f0cfd367c15f38180d1da45e8b244c8e3521d21244819a4890146bd193bda85d39089694338a813a1b94900d948ba4d12c6a8e393270d2917fa027d4e96b9f4b0db6fd4e7a3eac18efedd882ffbcc6bdfe7d8f168e67d21ac2baf7d9e332ceb2f7b53eb11c0467d35cba6d0e948be4a12c68c66f974b7ea077cccb) (s 137 (k 5 9 3 5 15 0x31b40d8aa5991a79882c29c4db1eb17a678e06d0f46ca2b419e26c774dd55cbdd2316990e66d374529d547744d9910343cca24c64088f98d69919de78e586a0c0835badf31ce17bae8461b8946643a083a9489ce06837ba12ccb1fea73b2249cba7c2b24765d19f3c5b84bafc13274061f324da4de07c82685fa91f4206a748f74a8eba706b33f81c9b3c533b1d966ef3ce8554e0f30a634ca81aaeb629827163b5a60a14f382dc3d05dab42cd5ef61b436bf18c7835a8dbe63ddf3c33d6f972bc941c81321957527320e89665b169b7b2676272346faa4d96ff056c9e74c153998c7835a2429f29b76a7ee891e053a52db0ce47ab164325b791ac28c341b98dbac8763ba669b46f339e53b85508210f26817238f3abe9e53ba2686f414433c91c79dd6ef319463134485333aa8574610fb247f03cec76b4eb31cbda578c6fc61acbf7d8467ab5a990eb260c9baab2866580da6ee936e7cf1ba6985342b9f382f4b4cc8db1fd5ecc86f0a32dbfd96af664141e689324134b0589ad59501721a1623) (k 5 9 4 5 20 0x70dc409f9cce4a9b7ce04f4779dca7958d8664dc161b81345f49950cc68345f03444a5b74d094b5c9a378505f3bd7297267cee6f955f507134dba16352c8cc371dea3320db67034901549b24c372c5074d39ca4d85358b2248cf6a70f6bd233916b672e5b973e216a01990fd5fbe90d72a7daeb64d887b50be9b0391b23468fcfa887b2f534b526035fb8e479de5fbc17d4a04cd0729eafa4a34f6f704b72d128371aaa32188b7c7137950bea7ea27cd33ba083fc69765e66cf7232c56c38dca94cc87b5c2a13305c4363b95a4cd69f2d21c47f065867ab9658fca10c33e305f6e37d37abead3a1c325dcd5a51d0f1356947f165daed144c883f585a43ea59784e464b6f6b53ccc8c36c8ca6935a80928d513ca48f49d0da5a47267ab68f89218e589e332d8b9201de792a5ccb25e6fe483c1b87acba3f277b82649e5a97048264b36597e3e4fa933a5bf78d1b3451a966434670b48233902e9cb2f85a9169fd06d62e444cd8ecb99304af0970417eb171261c05bc45368533abd0355065bd3324d8d26937fd3436a643db2fe389bcad4fc09635ccd1ce897e46953d7e82dee78cc998674b2ae0b31b0d64d0d0fe943fa4cacbf1fcdcee87e493213256765430cf8cc773483bd99a63ced6dcd6275c852fff8c67737bbb54334e67b70bc31c9de7b9893a03f5fd37af9287c8c6f4305b4f93701b91a81374e6c34eba7791547cce7d9763d6032191623))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4000081000024000000000000000000000, 0x200000000000000000000000007e400000000000000000000000000) :=
  (s 117 (s 136 (k 5 7 3 5 14 0x18b27b2707f1dd59824ef82303ae6331bb44638f48d7ebd5ff15c7c5824c704d11aaaa449d7341c43403558232645d35502c73f337d7152e134331a8de2cc76a0c6eb04a8033e1eadf5a5794a099645b6a6af13e1dda250012d0c15ee47035dab5eb6312fe463728ea77a2da1893466658262bf59c496b5098f191203634201f0dab) (k 5 9 4 5 18 0x5fa10073bca3f2b6e368d770505a27640182bd3ca74b569dbf01fec72b9c5cf3b5227de8c95b1ce1c33ecb918a6f059a3a74b46a1375ad2301e1c3359a635c9d77ac99c0663d33f0e79893840b92d22f26bb0c477eae0a56917e5689774e556f091277580d0853b5aed2260c4ce8049a118d4201ae535c15af2dde24c400e56897b439bb266aecb2c6aec9e63b40f8c93418ed039cd28fe524992d9e76bb25a6aec026d930eceae89bd3f9b27a1c1118ed5621e6688f29c8d121a12393421654bc80b86799b4cf5f94efa27cb7788d24ddd3668fee1abfe8c063b66fe5bbc068ed75cf8baac13c71235aaf135b8dcade39d7644b92683e5639d7022db208a526a0d499d4931da053ce56b902b021dd2de629305d8acc8b95a05c969aa975601349a83926a903b65d991744d56c97eda4582719a00e63c6e81eb9b6419a2d2ffe91d9895937a689fbc5548ab50fc33a8e7db48f563802ae70999bcdc94c3683251180ce6d7000970ce466aa21244d56ab7260d6091a86f7582816853b4123dc3b1e7256ef7d79561f1653442e68b813409956ee22b7225a2a8bae19e2cde69daf8bae7c939a05e1ba8c4265fbc9eacd2419939704dd6c2c137a3022c5e2fd34461a75b001b91a70949f7b6609c0dd58f49fac03648b45ac246ecc39e6daa9e2a585524de1c33b5e3dac326680eab62f9207bb709a07832ce0c9703f99f0e468f1ed6abdaed5cfe5018441f1c125fe11d7136fff1dd8685c2c2f0e09871ab)) (s 132 (k 5 9 3 5 20 0x1c99e0edb2e0a04cc6077291be7300746451568b6a69573192a8d3180dc6957c5bad52edce089fbdb8ab70e637eb6e40dd6917f29c30e749110dca894fb6c1d36b9f0784c1eb988c14a9d4d128dc48c6fc91cafb257ef625a6a1c6926f33d34c3727cd5d3aac725bf4c9130a18f69bdd2d3ef62a502e064929a49d72eb462ba2640e0beb021ac53ba7a7169d5eefaa3fbfa68168586d5668263941dc6c279974eab4a08e09d97bb7419cafae0e6cbf9cd4abae153c7f6d131cf9c0f5c2a704e180b3de180a1cc56a534db2b5ccaa09f178ff795aa9fe74b91b5a6a9f085a5d56c39489156b572ab2352be0e94e054e466ab5ee88ca5521d3ecb11124645daf9dd22386709155a725e46873ce20a9c1391ab5ee835dfe5d71198aaeb698d02f5c22d472b69526d7322ca9ca0555cad5dbe395aa3fbf43be702c4413e2c87a94afe4c9ca647cae9fecccfb32992569f4dc3b1213516b74b95ff8fb202eabb564d73d4ba88d2b9570cc32241abbc4b56c1ea90f121198d851ac94afe23123176b4af18eaa8005c1332f92c7c2a97020165bd13a90540885f0b2f7277b2429f299729f3d895214aa119135da4bfe6371d3a455a16c35491e934a99256bd56cabb787552354ad75104c86d5b644f5956ee5d474a4fa6ded826c7e0026595ae8c3245a658334f972be09f41344b226b345659f58d74a4fd52e99227d4da90bb2d17c1845d1c587f70fa929b871a52661b30992275cd46da753904f180d8788adea68b78bddafc51ddf78fd480c569566382e94720794957e35da21abc4c634a2978ba498fa729ec91312024476fdd0deb94f59f5d73219b3) (s 87 (s 125 (k 5 8 2 5 15 0xed25ac30efc363bf64ab338779e66bb3432fcd18a901ced93c4b2a6ab43bd94f391e2792e1e9b528bd9710ed02ea76ae5e2e46a9ad5ca99574951d56036d53803c53ae19821ca6e8c339d0cdd60d0419cd4eba9a035cb036fcd39da74cee22f35a6701fe7f225b1fc55d0d868ffdc801d12746adfe57a4db7f890066392cd9d2c5fea55e48030d552809c49d70191b25b2260d2ef715a2d43c97a5aa76b890ebc5fd4deb) (k 5 9 3 5 17 0x97a6e9c97ab027d904f56e4a4f722ff0e74d7ac3eafa606b3524fdd0abfaf26b9e54cef70a2975cef35deff61e491afa9e9f5abb9604e96ad724992d0ab1299ac78955e6c1ac47934af0a95ffc923bce8abccb17deec39d52166bc45780f5b5dd4b04ae6ff7592ffd73a19654f72fd6cb95ef1cad53ee955a9331b3dc3b8a405562b5dd4f55b4335a2326f06a7d4e46ab619c0ecb4cf972bcd99e6ebd7e8a18a4dbcf32955d991dd3a6f5e8c5a785f2aa9276abf2fd4cabe9a1b43be2bdf263783bc0eafa6b97c355bd7e86e78cf71dbd4fa6bd6a2d2a5810960a07ea19e7be2dc22e95e80b341ce46eca4cad31e0f48baaf86f5fc42b6bb95497d931911b33adc709961dedc7bfb249f22457a1ad225ad49eb1278fde54059aca6f7a2d3a3a61cd5682f1129279d66152d435920e76454d72393ac8b35abb4e9a30d6ae709a304b153bfc00deb91aa602cd9ae7680fa6809ab2d968187f950be2eab5caed45a6039f2d8d3885c3e9b478552c6b5516ef1613acc5fc5d5a30eb367091a120cc5fe9520ff639a4d01c96fcef247daba4c3e35a5e59c9675c3341d26131cc04f795ead9a55ae4e8073dc39965d3e3afeaad8e60279f6d53ce88b919adc2ffd38f2481fabc613679d095b23d714d96a592d8eea7b53aacd254659e527c4f139e67429784e26d170212d3bc7f654ead7369d53ca984c568ed52cc7575cc53d9a1956cb65d93c8a294b019b3ddbc364e1cf1eedce6274c9d3e4ce9a289fc765dc6f3ccc639c6f348c149b74a051c99641984d2dc95c46ec3ae1379ebc39e3cb509c30ae85391a96f5a2dd2e8b4c3e4411832b317a92bb8052f1d1bad02e077e6ab4ab866c3)) (s 107 (k 5 9 3 5 15 0x53a5898c56e71cb8175fd4c97af52eb2e5c9764cf79d2f1227d5e6cea75903ab752c09ca89ec7e7913870738bb1dc5bb6c9b1b35591304cf7f0a435a65192aa5b91978e65cb51a5b646a5c0ecb39ae4a4735cba9a86cab089967a95885de4f2a479ea7f4d7203d1de7ab9cd8134a5996e3a4c734e8b48bde46b319a9b7aa4a78cb6f0c4d98a5aa68cb52d864a0986e65e9264b2a5db865de489f533083950ee8ad5e239e00565f65076b358a034615391ca6ebad4a44807056ace9fe588892322ca698614e89eaa44c776aa79b2216c574eab35b22253cd542092cd992764f0252e6ac303826ebf27a33e2f166f99a2523b9b15243b476d96cd804c269b1076a05e48a980f0ba6ce2e09c6483b15b1767cbaac0ec81c16de29b32699793787ea1ff0717694ec974c92020e803688dc8c2332cc15eb9d03b8ad91a16645b5ab1ddbd643) (s 137 (s 72 (k 5 8 3 5 14 0x85e3e7bc2f07add6f1dd81ce55890f9ee43d22ca6d5dad33c5681d8b54cf3ab6542d960b64c91dea5e387a5d03ca50b6ae09e314a9e1b25afedb041daf5c5775c1e5ae414e73ba7a401bf029a24599a2e81eb766e91ac85c8e76f175f34291cea9f64de999da71663a39fadfae13b6c9c457b5542216301e65ebf1156eaa5a364c862426ac3fb65d57634ef39b614bd063856e06a9a44db82b6b8accf3a344dd72bc55c94d6b9005555c33) (s 67 (k 5 8 2 5 18 0x17b6cb15156cf301a00d99af163983fc69ea4f59511328aebdfd8ed3df99951beb7cb82b1dd8d5ce9f7bbb1c43b31daf74f7e2932269b6c7e4387375e2419d27c9e414cb35dcab33e4fc889e8c1e25a2e487f336c0be6215fa6dc1becec766752a664fd5a68cec7a4392bd53b2eb27eab7d044ef31c6e70d127ad36f1645798660ccebecad056c901395b1c13f822d128ce2d9377e26c774dd6855e27135cf8b13e3bc88debbcd2c16b37394dc09acd1dfcb30664344d8fd46d567344f8d2d16d8fd974b7e6734dba9779e4a53218bf4928c41b0d11a57561d635eed528bfc9a985d528b7962bf28e64fd1fee314b7ad59a2df192de1ca6c75308757d7ee15f26b26d3724432af06a22a5ff2af0be668d0b) (k 5 9 4 5 18 0x950e356b7529ca916a993ecb871aa52d4473a22fb334d41c44a531a7ace9caa31a92c1a9e729224de6b4efd094e19ca48961d2ca8de0ac6445a66ce522bdb64df056169c1331b33729ae4c3777d564b69be9ce826b51968bc916e3668ccf2b5ece14e46092d0263b4e98ad09a74dab31a35986c5ec364b367796ae09de40695497150491fad91a54ac6a76306d968eeaab42c726ca6fd9bac4ad6b4c4a575bc9f63917d57daef1cbadaaad7754cc86094d46774aa0cc42d0eb841b87213ae00d991331bc901b05b81eead0467443d521115107230a60f83ae1c42d56ee4ce752cc6b1cee5748be033a2deab5974640eaeb95a0dfba3f02ba506b74f9cc68710685c13c5b6727e8809b631ad5227f044c142eab757a3de6986759aeeeb15bde74dd488d5f03b65d7ab1159d3366634531cc015556395bfd53975ae46f5a08e979885c1332cd6dc67a01af57bba5bb94c9130a1d6a4ed277d032f936417f9d07087636691f0558251f89ba372b6c3799f120980ce6e92a6bfe437ad0b6ad8b))) (s 142 (k 5 8 3 4 17 0xdc8d2efb9b8964e13fa634727402fb27bd4d256d0c8e559a5c026410ccb1b5cade8f1952fd20786b9b50108619d1b9405267955b2fe591f4156b4d152756af2c3668a94c6b5cb7334e240edc73a53ecbb049b555215a5a9885f48c3875ae5d4922fb0990f41aa4d7aeaa15c4712d3219562933e86e6994398cda8b5d2c5c8c87c30561be7bad2a6d58a42680eaba5c5d8e3c8ea920e4608733ad724bf1ac0b4cf377a1a30a78e4d7e9faa10d3cdbac76051ef8660eed5dbd55cecebabe92d7288dc266a45cd2d8ec96bbe7331cad72f0a5e981a53476580de5badb66b991b9db7b92b890ebc01ae76ccd524e433900a8ce68320442f0b27e9b7aa72f2be98e683a1a0cd49b644e62692b5de87e0abc49fb75ed295cd863fa67590feb) (k 5 9 3 5 17 0x3c81de84b65053ced6fd228578061bada51f75026c581d7215e0756e92cf0e0b8273b7d48bf30c37d7ced96e6398b46bbeadf201954d7895416a9d5ac5b5669aee1facbaae53a73ae4f9427c9a664bcb321ead0afa25bfad22fa3c9d968d3088ea4c3aeb691e863355a54d06eb40eeb4a9c1689d6eacfbcaf3ad46b994e2aba703918ad1ae392ac7235df9e906dc2feb6352fcb2b01a9f2a532668305c9c7835aba2dabc55a53d6a2529e961b54bb2d736799624049b704bd6b5c36e5712d324dcbffd9a18961757dc2f604904fd3606b99be5c96d9395b239591ad4ec41399b62abc9be5b55ad6a580e65590f13e44a1ced6aa0894b2fa697fe80938d924782e65e8f868d79497ec484701aea24b26839582d1529c45ffa1d342ba304b719d72a4b726f9e65a502834795ae8a558e4cf4075b706848e9bd659d38e4eb04d973cc9375ed857a0ed40704ef2135c1329be2d516ef02726791a74b439acb3744b6064902e783403aafd4a7ad45a659fa0e10466395af0462cd98af4b759e802bdaba81f4cc284351ba786d0a10ce6d550e7805e2060d9d5807a30eb91ba64ff17b68767251a6a62482cc623)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x40000810000a0000000000000000000000, 0x200000000000000000000000007e400004000000000000000000000) :=
  (s 98 (k 5 9 3 5 15 0x62a11ac648b0acd247311922e15878a0153c7c5872a45a163bb4273923eb285ad62fdb3ad789bd4c521e8d3ae85d7993ae6cbc9176961a17235cf2957c0eab6c9ea8a81e1da749773254737718c991f1125d39ceb22f92a941b886c8b7eb48cb9ec889c36424e6bb4991cf640ae2c8460b506a917d96f489c8cc74b568273498e13c8ef805d13f26f9a16c302fd6ad719e91ec4e07ded226b932353b573b062fcab36eb0221d65cec0ebbe695bcdf48173b549468d326b591fc6c9c66852d62a65c0bd19ed89a4bfdc88d87592387215676f8c99136ca913725ee47d4aeb92764927221b351f421d2d2b0c89468eb2470219342c14d34dc88275542d8675e573921ff37f5b635bcd6a5e4444ca70ff74f610bca616d8d6bcac55d691342ed925fad685f2d9eb375855f38c99f994dc3fbccf5a44ee8e9d6dae5ffd0889c9c8fdd74391fad5ae33b804d0bc89e53651e4ef3b7ed0cc9f2ad732497e182d8c91675d2d31cc391e2ad02d3a926a10b19e85e65d8564ebbe6058b3) (s 94 (k 5 9 3 5 17 0x669a6468df3bbe1d3c0d21ad60c30048d23a091df10b89ad5c0e33483fc3c9758650372b264c898289172485ae48f04c635f0d43ee5c793d70408b3ac466961ab5a3231eead317a5f6e4ba6fa39d06bcccdf0c2266c0da6cd1bc28126221d342c47ca31f22fca157445ccbc510ac57b1dcaaeb42e33198e600ebbc95005a6c5b0fd426df78640d862135ac93d350bad116c0f636698f86193226a5cbe5ce84bd02e43f89be4e6f62226b44fd2dc3589219d5f3f289a43d2dd88eeb4af3267c5771b0c9501a5f512b05b21088b0cb8d1aed1aff1de6820722c6bc52fc4a7f7188b327234871564375b25d42344f8ea475ba5a5fba0399344ab05b8439a8b5060362c3243d1182d41c8cc6ab81dabd89318d6135574b22649861973b4c7eadd8be6489e8e46bafd32194d6242d878c22b50784e16185ce7400649919171903d7f40693652fd4af7358ab9d048cc62aab1ce111e48403619d605d655bb92970242cf1c85f5e46f4232cbc6a656fbf27caacfd50af9d976fd03dd04d63c0b5da074adb9c910c7c8c7bab4b4fa135a55a05f894765395ae75778d5e50bbe643455afa4196503b73f9aa7236b5ec9d274fa1e2c79b3552a6e00d1b0f6bc5cbade64aa206812350dc268cf49f0931abe6e4d72b7df74aeeb1def2f93be49d2856f975ad18b22eb900fdbcb71b81b85dd703569a13cc906348b750bb1146c830f35289a740ae81135501a02ebb644f2109b170cc6b9ec1a992476c73721da03d1a17ca4dde6b96c026e968f6bf497ff47029b2331af46496e727ab509c33d5a65c16cf386c082d1869d65fae98bdc8872491890b91ae5a3161ed6058b3) (s 78 (k 5 9 3 5 17 0xe5e9b6585d8b4619b0d61ac7a108d548e05916881d8f64c8cc60b63b8ae548d60367865ca80363d950e05232481216c3e1ae3924bbd380d7a3a741869049ac7d03afe6e73470b67b1a77ab32ab5ba36194d31a35d826033181669b5b438cf3742395a997ea61362cf6bd732f7cd2b32e1b26490e52808f09d605a2c407d1a8703b26460598d186e8a16a9baf81f43c0b0bea1e6a42ea4596d540f5492fc9fa4bf42ce9a9362d87c3e505bd4c4d66eb01b166341c2601aba16199ee154aade1d1903277cd46cf078a50cfd5081058f01c2c8c87c351a3cf1d4e5ba0e00d8fcdb7ce1895c53357294dd00cd7d2fb50765d31c9381a84f5fa632c799c99ccd52e364a134e00dc8b6b9c086186b1573b7eb966a03d1996498a50d2ffb1e24e56bd43724c8c8b4580d1c61350bda4298b048f249d325c9cc06881d8f24a1605d6dc6e336afe9c01d0f862cdd68f3a815c324cf95c424461d918dd6a9761a7b54ba004de6c327941c6b961a2dace1f934425604d16a1077be38cc9e8c7fa3fd25fdfed2a1b8562927878b7f92b12634e6a0e9fd323b75d38075db75947c7f1d209c323adbcb237ad46dffc552bb9a63ac9370ef5fdb3933e9c7305c2e1a45f29a1ccc724caaf80ae751b75c0b7acc990fd6f0f5a44469989e587350b619d6eaf5e9847d65b261c674e86d9c0b54d0e06b9dd6b9b0d32113972b481973a01e8c59e56c3681edcbf9429d5f44e37a170ecb5da74e481eeb8ba0c35491f2218299561851b15a07e2e3a56465a74b97a8de1a7351bc4a321e28e578c539ec3862cf6b) (k 5 9 4 4 16 0xa962cbc164e270526e7595a7371aa94e797c1381a1b58b33fd34dceb2b82e8a15a57c9ca6ce570b2f6b49a0769ba0c9dac55b0cba4dba733576db78a3274cda681fa4c9982e059c1592a078d30c1875dac5f75e66a778200d4699332d46a8d13f99706685fa509d45b0179e1032df9aaddaf164883ae454d280618166ccd691dcf145481e4592409f83c65d19d30ca6da5098b3066b37558b88de610c132c594ac5fcb881ff3ac0bc57ae8b5b9b4d101fbc9a8af4d15b992ec4692fc57898257b0fee4d25db13b4d91311ad341bbe9f660c22cd9c3321ad39aa42bf916e138900fc49a566990eb0e60cc6b124ff4699b100f4e6959d3857114a5d1b1f130a0404c16b8f2f34c5334a9197618298d54e56e4d8859833c9a05dc7ac5389a644942c13ad86e35c5ae57c059b8ddae09dad70a98f8c905b90a6e24e1d2d26e43df25333acad52696181eb9927a80c599974ba7b5c5d191657c36b4e775c33))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x4040081000020000000000000000000000, 0x200000000000000000000000007e400084000000000000000000000) :=
  (s 100 (k 5 7 3 5 11 0x2294e29a8b44c6b44956134afea41522e915f2c9d093348b49c47cb5135b5475601c981663e5a17d029a05c539ce3bdee9ed613616f1fea960f70758160a4181bba8b654ef31005866d6dfe2482c018c32892af0809e0ca68b7f94836b920fd13e4a1f477a91c2c281382fbf1e19d01795bb3) (s 94 (k 5 9 4 5 16 0x139a4e950e0802a6c5352ca46336ea93a716c032571086ef891c51b07a1058042d1710b87f0dbc4ecb91c96b35cb86dfbc36a16695a625f2c9517426097a51725baed5c6688ecb91a2a272bf2349b8dcafc820dc320c6894db0791808ac2bc1e2d20cb7c34dd46d3773d05ac87cb093342e101a4df59d02262b77a17de7344b8268e942f91833acac76ee7eb3353483fa4ba68589e9b78f4689dd6e4c537c4268dafdab8ed027248744d69c2d5e47736e6ef2d3651b1ba659ba2d35015c53a533e0430916cc6ea53fc1e8dd494ef46a2639230d80e921515c520306858299c459e1523053be04d7925104a4c952987f9344c2a69a86264a54ccfab78ac82b0705e66985922684ea545421d2d56fa3052ac1f29d7958163342a9b8f742f4258d1d059a5a6e44fabcc80e96c1605864840dd1910c866b535ae269333841d51a29bda70d262babbe2974aa32a5d6bb4cf220260b017c51b7c01a35a73976e2b4dc4b6e517e56ae20abc180da11915a04c55467382ef8b3456c73a0031af94e6f5f24e8869b5ce740159d695a6d1db63bd4a8d027957342f922cc13b2f4719b1fc67466b63fd15b569a812c7692ff421302e9204a6f2c13cd685f75d46b8d0ac4b422cd19b236278b9f8deff4a4623c00565c26dfa62cfe20a12d0905c0c323b4a3769f31b65ff9bc5e974339b7514f6b) (k 5 9 4 5 15 0x1aa07ea712dccae969bcb32f5ad36f1f6597dd69ce53e574b40ce5207bb3254e2d0025e0c12c55395ad76a8931f9092d7ef12cadd9a4d0604d4bc4b5cb90268962353ba9656b5f1615aa6d3b97a52d4e98960983e272bd1b0aa4ceb2f8175a731c96415c60b65e56b5826594ae30ef888e15a12cadd9cf31514cc56a7412cd70e2206893f2766490230b58cd25be4a75a5d6095af1307b169ea04b1a22edde3344b0ad2b055bd76897a3549bcd13ee80ba53adebdadd64d5ac4ad6d4ab3ac2bcadebf515af5692a133a67335b8859d0ad9249f40c6b1ef58962b6cf0af87d5fcdd6f6925f6b34d9f9792e56d775a738ce775231b24f1bacee54f55eb5ae12aeb35eb921d5a685a45f72433badfef75d53a586d20fad3b1bece4b11d2d33c9012219c469ef5816ece4639a6e1354acbac7ae52b22d80c33ac49ccbf576b3a70b58b8e63d16eb9f594cc52e7c1da39ced7a55180d03b15331fe98e6a6b39c812d68ccb34eb7b094d14534cd3b867af82b2fff147034ad16c04a0252bacd35a00a9cb8192933876592c17b5b640bc16e758c96c813a671cd1a6e05acd21c537cb87299c4dd62177c71d4de202f036cb94df1c7a359a75e5775bad338e4a94254a69f2588ed29374b8ba9a5401c12a61224a67618b1499ed4d2b85f4b9f59badd017b35d74b51a33acacd3978674e14f8527e8484fda4ed327ee96a00acb29b220b81ed625c13)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4000181000020000000000000000000000, 0x200000000000000000000004007e400084000000000000000000000) :=
  (s 94 (k 5 9 3 5 17 0xd965e502fa394ab11d6d72138f3658ae29d4aca9e5762bd276b51eabcd25cf37c9813a595a04d576807d39672b40b95056d7fec992ff578b85a34b415faad3532208cc64385a473ac2ca9fa68c9cce693ace975dad96f578cf15d296bb1be7227091af971314d4be17f97cbaedd650967f4f06a350bfdbc79dfab676a112c988de3c46f1e04d2c785543c4c624e854f93a59568d738e8ca88b11b0e13e5e9ba9258ab17c57da4a654670b62ba519d42d64365ec98c0ba9347ca094ae06cb3eb1ad16f9fcb913ecd1fc70d17fa5347934375de0ab590e26caddbd850d727400458d7eb19a6fea74d1b262fb9523fc991311d25421765b650f8a304a13a823d291c9965c4e44c87a274a68de69109ceb2deb1341d3cd5ae9227ca467591391331d29deb343688d5666b974262400c744cd20053942467a27640af16f5e093af8b72c1b8d5489b4022bfa6afee46393b588f94cea36f22a49055e2e1ba86e35cb11a95966a4427c0e381aaf9c5787cac5c498a913239adc8ea3144371e6758387e8ef6192f61377bd492fde8c4f5395f73a4c56c8fd239883bc5a33ee739c0de3831c70b6c4c4b45663a4d95af6474953fab00b9324d645a8d29c458a7a038625683) (k 5 9 4 5 17 0xa820b48efc8bc0b2b1cb0e92458331c9ed22e96e576b07cadad39ea947fc84e07b2741d033476a0e9cc692b51a3c65d1daa7722c55049c382a77f84a6c331a04477e1d037b5238f0e939e56e360f94094aff7816548d5e2e8a57f7311a73daeebc5a19a4f0c29ad5ee9271cc0b74985764ef7c5694c728b8399a6381e2c9f4be1c0939daa509647518d86c1e29c135cbd7f60835b237461315a67a0b4c1028c608138a7194ec132e6952da982693ca61b85ad4d14a76e372eacd2750cd2b3506e9c354e25673e572d2cb6e909f54d23d90c7c898509986741ba178ab3419e0f9466b0cebcae730de4277cca3659503330309dd3cc88f330772fb6eb3405735b3e06a3827b5896d9ada4340546973d9204a65b653a5c186341c39c81ee86a17b52e63d938903843b6563e4d31853064e67e18179b7592de132e15a57d5b1c52c5a9cd0731ccadb1e49619e66cb7066e394d89a4a20e467b619e0d95492ba15a59243529ac11c91ec0eb6ca579ad1908662334a032e1952c10ef65d53cc904ec6bd6e952e1dc480c1325eb9c48f5b53eaef8398a4334ad86b0da165b0d9043dad6b61af467d2e6dc0f8befaf97efb0235ccd6c32c99e9582d4a6cb57e232e8b77893d70c8a78049c2780ad16d0c3ae97c0c39f2a1e4719b65edf117a4a164ce122e6331a75e0cac3389d4e68b006879ed68d6d23c53e573e0f683309baa27dc35b3d003e05be194041ba27dc8a7b5030c99c44290ceb6b2b91a33))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x14000081000020000000000000000000000, 0x200000000000000000000004017e400084000000000000000000000) :=
  (s 98 (k 5 9 3 5 16 0x3342883fb90ae1a2a3794fb742e8dd68072cca7a07dc873cda84123bc49dd65b5d68538cd37ce10f3317bad92c8a075942f26cb799a47a0ed3b1de550800e9d0619d7238ccb20b5c9972a95966794b266be1d942071534df59238e789906cd86e904c6ebe7acda2e0246c704c2c8d0675917f5aa40f6b8c69b016870d853b750e1b3ab061d3ee81f6609d16d9138cc939198d578e4706d3f27361d645e2439993bc2803369dfe10663889236198f64e6c82c0becc3d5c15f094839e0a9bad4b781a47b1893451b98d46f7cb1e6d54d9c3874d495229f51dd7e5a56b94226ec9638a5c6c43182d05ad5ed6c784f26d3715ea165586d138ae26739bab1c321d2a149e59ca57947c79034af966b36eb82d66dde594202967c781b2dd59b0cebcacd6d9ee2d428d85916c74f4bacbd2769d30ee241e66350844a449edc1686d12684f4d09f28b7faf449930ee240ad6699759a4595aa4c824d6bbc9d1680b966637e852e7401cf2ac783) (s 90 (k 5 9 3 5 19 0x559612c9e89937d5526735c89bb8c148f4a41aa9b78a61d86bb6f319904cc89a25031291769331aef35df382779be335b83d21db50402802a29335a4cd078335b275da0b62f8a1d34ad948b818f31db7c65a0a5fd419d9749c3931c6034882b57bc3de549b0ef2a5ca6c5133418664f15c168970e25703d2e54872d09ba15df415a6aa43b26f8995b1dc042c6bac5e05d7d690bd644b0999104645b25937790ed95c895c16c0d69ad256ca2168926df8216c305c3c871aed8eabf88c9594e9c9d0b15c48fb2f1f11338a7944315ac8377dbc71190c73bc71daac81b17f1743d4a5293c322e93eb2dd08199b361d652baa9109387a9366833adb225d539598d910364965849f86946b64e73606959ccb3c7127957311826afa63b6488e1e195631ae2f56efd591d81a06609f2aee4a27dd333e4b57bb278c09389159ca55607c099a0c59a3e5aa2cfd50739c0f91e399a3a6d348788a6889d01b3053ae0b9473639b4d22e99b4df2b27eb14c92873664fb2c880524d2491b4d414dc14e99b2c639bc1dee5484eb9e13427f261e2a920e5557c9c316642af61358b8d1258e75c258253c5caf5772431a4ae16b1d070f945587793be820f072cdd66fb9b95e29b375100c16ec4e196f529babab9385b2dc56c6c3056a61e5241e0dc6eb4a6912d305a0ad28e42af75971c8c6957e816a572cfc40cc70368e44e10a022852df94e86b6c8f0e689cc67482c66cd1be21f6b446bb5096a59c6618154dc06b8baed1e2b99ab5c8b3a763f2e561562a66fc2712563e500358b305b2c1a8a709321d2a6c64996623c024ccb) (s 78 (k 5 9 3 4 17 0x1336d36916f468849e1439f0cb6c26320099694e148ff1dd1c4b8d9375fb64733a7421c2e95d8f51a41f3af74353598e5426cb7549d34a7e44588c5fb27d3c831f12824e63248d566b28391f0c0b61b59966e537f0ac9ed61d8d0398e5b8235a5321e9acd624eb3b5c0a9473a79822da6890541b945674f15c2a683841c100cc923c196d73a2c2f4e19acf122d86e03a61a14e6839d8db0e4e7953241c130d9bd294cc0a0983679611740f3589395d20da15c3bf80da64cc64921c303fbedd44de0cdec5633ac68e9a56a933f559f32e775d6fb4e09badbbc044d22b3dd1d312789255340c7663249120e7683391d64bffe5cde41dd6f62323463f4024cc6f97e95c98d63cbf18cc77ca0ce47c31660a3c3a8a23ecb086ebdc15966c399a2056ef9648c27496191f00b1146898b099e33c31b8ec7ba78574493395ac73adb3e971d26c98b30c8b0c7ace333cc4bd34ae63bcb26f023b015639d62ca678aa7b91d6b322e9704b775a672cb931163a1aacb1d261468b3216302f2b) (k 5 9 4 5 16 0x12837327506f22d9d2ab22b32f741554b2459990f6c560cdd5934dc8639b39d6959d3f1a8be323f75c94cf326bb63be72ebf6594704cd6da6639111c16ba5c9a114b55e3e57ad0542c99990b369aa7b2c643ac19dd71961a31fd66ad5230ce3a1231da75c4f8129f2e2c949e182384e579293e0c29ea632271670f59274a40f5284424fa930350b85c8694e3327d616e81c5331a1402e165bc2cb2eb59c640b1fec53226576a848a148e46891c0b702bad296a14e164e0dcc70165719e3e54532de8eda6e2cd67750ae791772703826290ee15f2ad6085b42894ca615abadceb0dac41dc2969dd7abaa4361ab3529e505309b039667360e35a5708272beedb1ddcc86aa15c68b6ba8167b659218b3aed65b926464361b648e2a47b21ae29dac096ee9b03403eaf4b2ed049a589e4663c49deea85e566cc4b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x4000081000020000000000000000000000, 0x200000000000000000001004017e400084000000000000000000000) :=
  (s 131 (s 100 (k 5 8 3 5 18 0xb50407a91592f69fbfa40674e66a96f2284409b1a93272684d56c8d56817b555a359b3c84d746128ad385498d496a4b91e7a5dce968d57ec468c9ff7b9762066b972e53487e33490693e7b9032d169949e45878a20d19f8d1cb93d0536410fd257f0699f1da83591094cb47bba20cd0624695880cb8a6c35412f6fff69bcf8da7c6846a2c887092be79eaa382d16c0d9e739bfd2c21997b596d10472265625aabadb8f95397b1f3678eaa5c9783c5b2de411d730583d2caed4411e7845bb3) (s 105 (k 5 7 3 4 14 0x2726b6484b9cad66995b45eca2f2513c8925e0c8918ccf08096448a68d642f12ba7e3168c34f9e79278f006233489eb4b91dcadf45d7591ac59caddf606b6b46796bdd3c800d0ac12e8e7365b581755b2dd74a11a35886583a5046a532edf034a5d625d8d05ab9bac6a29fab57166b5c13) (s 98 (k 5 8 4 5 14 0xf6c954d5bc44732c910e9d2d127f902e3b4abd1ccd9661c440e17463c925dd97b292e38a2080b09aa2eaa6d92d61340bc5d45b873c9b4df2b1234db3d976eb02c2bc4bcd2381308558f0e995306d7a034398b3b5a9b536d7353caf52d41cee5096541cd1227817126e4f9387812ccc9fe5cf87cad511a39e6198c9d0c95539bbec0731663b6384dcaf9ce730be04305a24cad5125aecc6f6606d9385b5d8561ceca883cc8bc6794b48ff4208becfb2d3a35c05330223bad3268f2bedb1c02e8006817ea9263b78e3c2a61354bf091b91f1e645c387f3da142599381a178700b16723) (s 94 (k 5 8 4 5 16 0x136ef23a5f6b6d7b0cfac26e948d24da50930234ad62ccb7ba7caea6d911699391a05d4bc18ad0212466b24cd582cc13778b7d271810b3f5a3f552e2b60b9cd91c70369aa5d2911512ab364c8669b1ee0e71c11a4abc3739bc7220562cf07b642bf827c990ebf7eb0c04d9316f2348669ecc324b22b5bb5c0d72c3459b8c1e53cdbbc6889d7311d2dba83ec856cbe3df80d30ac6e0f70a4b1a013abe953218ad86e400be8f530788d8ab2e06446451f24c695e5450036be485f2340b22c56a568a2dd2e06e8ecbf1fa646e9f991e008ad86a9792f0714e4e245c798ae075227a5a56440afdf4806e92b3ccc9e0b63980e55547363b74acbef4ecb9cd0ac79ca8e63da159160abb7f995316683) (k 5 9 4 5 17 0x189274012b931a4e60b65b82d4a60ce66a7775afc3203391fa8c605a03d5fb9a4c9d8efd499d33751a42e09a8d4adaca6fde35b5d56da68acc80dfd694c9eb75b34e73a67aa4cd56e0f576b4e6934012f274664d2b3a78c57464f4ee2349a69200cf2b04a77550e03371b4dd0a098b30553f815ceea139ed77583e24f07e1ea87938720e2ccc6b0d918706fac7f8d441f6b75a74962edf5d6e741664186d6d7e71464819ad8af096af834a72375a8b534e3ad86192061cc19a245bacd43e468dd6d34c6dd047b408ffc39f7a707fbf7a11137268953f8dbd0aeb81aed4a704c9fb57a5975078cd84a69596dbe4372da20c98172dae3d3f274e5340b5386dba81b230662ce141b8282b1655d4643b5900df07958960b608737481b8e44744ec9a771b8395a5aa37470ccb2014bb2f52aabb50ba9b97e9f04b3067aa95a722602211b8e570ea41e08d51ea88e0bf039dbe33044ae958ad53c5351a1b6eb960ad2251e56cb2311a032cfaf0d28464344aedd2de6a96839cce54663759740cce6df14ec366f4189371b97cd07334d9c6aebd4d864cd2a765aebb5efad933a7aa9464c0a09b0d5cf0d0e0a0ce462cd6b69b6bd4a7f95243712f22060b72b447687344168901792d1e570bf7f023916aa1c3ae2ccb295e95cbc2897238a60cc36867475fd43c8843c489f7449a3344a498649374ce669d3e3d6d86e1bde3e8b2e072369a236b967a4d867034a127a9e3eadba1240c3988da6ea458398a6e0c9929972a7e994c1d57862cc8b55a1c1202499034a866831c91f0c25ea50552a0643b2f1a33))))) (s 81 (s 151 (k 5 9 3 5 18 0x2b33996e0446f6bd10045ae18c365a165f276f21c00c90458e65360fd4b0c8429ac16c0803ecf6c37ca7f358f1cd52178f08b3a66a274ad5b758148b218af1fb7bcdb2fe495ae663b2cd586eb4e86b05ecdae18b2f0743c5a4d7e83c805f0c11865893b4a998d86ad1c9b0d3a32c167873407e30cc128c0b350da230235bac4565daecd20ddd6c4084590e0755e29a8e58f2210d81165b44f0546684736cf11ea51357a4db2da823f66994609ecf350a30c5f74349a8a530db0c12139ae0f8674e32f435625973b4d6cb5ae66cdf0cc0b351398f632d4f6bb57dbf5f244643b513d770531d97032dacb65c5391bcd44c0f16ebccc1e63fb28e5ad02006202f32405fb6589c0a0755a65282b1cceba28168b14d6b826bb656b97dac46b0f96dd7e572653646ea05d5733576b17427337ef426a42b620ade4b1331bad737260c54997a993dcb81655724ad4274311a33753381e41d023afd996653d0ad869091b924691da9ead6a41623c6cf328a6259b3) (s 156 (k 5 9 3 4 17 0x266aa8334a74dd7006482609802de0bdd6f34e9a20b50f838a2335c66e0c898653668cfd49d772f2a23f4ac2bcdad40523ca8eb6af6fc9602d32c2b62c49c678f026682de3fb30ac13f7cb1cbc1d290ce468cd7692586201c3d305691e298562a74f5337a52b217cde049483212b058935dbc932e5447a9791eea31a0d168063faa69872b05a141335ac95348c887c1ba681d01416b5362c09871491ad6f37032d7731f252fe4a9fe08b5668a2aa9e2f94cb30d8acf28293cc810d6d4db212ec2ab9950c609c2eac29b85f8b31d58b3e5c1ee8efac88aded5cbb15acd624ec6c3228a7f71b87f370b8ad026536e915e0ec68d18b98fe6fa44608672582d0bf8816f89a64588b59b49eaf5265c06b36ef9ad530cd2b418273bd7f4e84cc5b8ad339101703423a51bd61112b548d280edfeefcb1e27c63b48b3f1a988c860b09f6757dfae405f72bcc24e90c66bf5d28ac32f9507e1d7eff1c5eb3d8ea9e414ba22c3261b4cbeb322dd6d66af7e3e6f82184dd6fdfe119dadeace9e323980b62f20c7f0e680b61d576b875cc8ada6394016b9fae4c5c904123ba75586dfa429383870ad1fbd0a4fa90adc993754f63a03da620b2084d199b3) (k 5 9 3 5 16 0x2cd63f46851d305a47c526b947d123e28fcca78a6b14c2b4678a17a704b59b4c23e2849b250d8a615a299ee84e74d6b8498dca5d61962f16cab93f1802b6563f8e294a2521309a534930be0ae6b825ac46c538eca17f1d19a5096b922fcdeb7caa570cc49ccd31bc359bdb44e4475f862b03866bb74bf1e16fd40cc689f8eca8721036a62b66689e29c31581d968ce14c06507c713e81e14d6bb9a47ad7048b6b7cd7239516e95335a6cd7c3599ad3be86e9773487cb5f99802fd36b5c31c2dabc677278a6b05d92258593900b119ad319dd568f392419a9ae73c5416525f8ec9f0d9218eb9fb974acee8aa916c46e7169cd76a4792c8bfdb0581a888b4d82df804dd6a37d213f092f6952ea27e10590416b56bae18dd44fc0a360b42f22e862370b88dfbd8ae993f5cba0e67b1da3987c36b9305bb4a044158108e0755e64eba24d6b1605f0d6398da7b344e050335b9b5962bb27145ac56284219c133da8b9719a8b9392d5455c9ea509d0d1500f3454b4672347be664927b9355ae40be875594f608ce6bbdf8453d5a17812b18695fd299ab06a61b72bc5296234609545b67344f55ed6259b3))) (s 76 (s 151 (k 5 9 3 5 17 0x1376a6ad62fd0ee89d411b312f2f61b83e5b04bcb1fa3c0c38a3a40b34adf0ba04b3db17c1f8335ae5d86c139a75a27a3286c38a1d02da13445a8d02ef77534ef2ce0e0f05ba761aa40bee7793a5d23176c171e1258bc5f43b4c2582d9e39f4ec367b9934ec345b8782d3244c086755fbe5d3b9f06a679996529e9c28c3f4a930f0b64f1ef6fdba13f6b81c16036564fc0e33afb988ed7ac474a3089b0dd49138d49f2e822bced643b523edf8207aa49967930f01d01033ecc2d46f4311b0ce1327a72da1986664c1d65d33ceb343b3e072b279d60a248caa3602d0ef032188eb99a7ebdaeabf7335c055a9871e93cc57cad37d0c9f6612275255e8b76ba32b9aedd9b5cc4ea462743b2c09b9aef8c63ed7cbb1b25ec9338bb11810872b4eb01a05d936659462a68f55f64d9b1382e728df66d77a1c251b9a44e2590e1227a318905c0cc7290dfc708efc8cb170a18f932c62ff5bdfb364cdb91f6b01a6a14366c3848823ee58f61917b9aa02e96d9f14c144fdbc0a06d91d21c0208c088703f19a428c789b7992647c5f3cc6d082c8991f493fcdc886dc8e6442f1746ac7da4fd2fd059d795dad46f74c5c1685315a64b5a6cc93e0b416d33364932190f7e8e2ebb6fdb1db0f169b873d2d1a24ce8c970344851d623acd1e132763d2611086746ac20b35a47ad73221605bb3) (s 98 (k 5 8 4 5 19 0xb9ab5e4bd522681d16ba32c9c701607d9b4ce3d18b64b8f3d285b1bc289e50c9d8d439015aacec02d71e89c876d2e65e78eb473a4ae3d2e64c5f72431bad6aeeb439e66cb92c473915dcf0d59431cea37d2b260a4c71d978d92d1e562b4d6e7315b258f1867b48f046b2423606cee6c551e788cf047f4a5cd476c9331dc3473b993606b68b94d0ace724759176bd29fb2d73965865b5b3544feb69b7923c93e1b0ac85e75f2d84e9137c8b8563dd0e664c0b) (k 5 9 4 5 18 0x726d6e1784cd6c322eced78b6559aca9721de4eb2a5c5b4b371e0e46c9762abf730c61b24c89358b3d49134dc27d7035c9646b7cc30d955fd61b85b75ce78dafd83ca71c172b5523526a9344d5ef06146188d5231b47dbd46a979cecbaca9f42d3ac7327a351b07f30b26de19d90e75fbc502e4595ad3732b990cd304992af6b0cecbb0f522b5388ce1cd0b760e320c348b3ac46a992fcb55c245275ee7866b6cbc7187054b5169d689c1eab13ae38c151bc0e79a2d69b64d4689eb565b91bfc156278c6ae597a724d122b2c15b1d72ab825138a01331ecad0eea9a22375a49b5cf8614d26e9d2ee449a25d53164dd99a639c8b5816d373bda6a223781dacd664e46a5046c0c6698fe49c3248bf6b9f1cea55ce63b05ae4d6b45a41c67705b35d564596513da8cc944b026446ccc76fd83d8d2182dd2839ad73f668b813b4e8d39221c5374b0ed56faa6229a44c8becad3a44ec04fb5c481e14c88b5e33c3ed977ae390aeaf44d5251199256b36313318f7428e6a33e546eb42405c73a7637730ce84573946eb5c7b18b3bcd6d626674c8f3d2acd5e254391b57a31393464f731cc5b2780d626fcc168c74d9a70883ce19e0c16a8d8662b6ab05a24b593d30c2ab4630d021260c8964ed70ee361b9de488b3ad06c9c2f89c6b8a4084ac4cc6bb493f5143582118157e0264344f6e9453bc8f77e60d077fdc3c9f14b2d8681ee93164c56a32aa399a8658b853d4a1644367d936f55a3ecd525229b0d869248f65c3eda9461917e3))) (s 100 (k 5 6 3 5 12 0x6a4882a96883afbc02c66813b35c81f0cf558f1ee8a09a66c4faea6b11264b225a68ceb2b5c291bed614823294fe09d681ee761e53a75857aebf0dac4b) (k 5 9 4 5 19 0xacb26eb0056eb74429179453dcac3f9073122131ee9934bd69de47321260592446d328213a4a28930e2d3d50488f56894230e664c7bb7590bad25227bdbe59125275946c932a23220e6c2684d92c145b994d73cde6b12d0a98cd4a724666b327234799d305be790f4499ed1614df3c5bd33eb76694cae0892bc3be0c2b467cb3451fc4c39ca7abd916e24c54e8f45af940e73cf54ebe50a9ca5a9297a6634489409ad4ca691f281ced9ccd6a66da276bc5e5ea9de671cba90731cd9935ac96c8ddefc252e376e53d4af2bee7952b3a664c73ca535c6ecd193cf55298b51be90b7de8ece922df76f9453f73a56158972b440e7f2f1239704a13d1b97816b7aa66f9552f38b789604ae19bade241e0432d024ef7b9ce26845dee1ae78b35f5965e0f70494188626639c92d72797e1f6effac1bbc16ad695e0f5c9e100160fd08f688703456fd3b1a0b446c3e1ae3d1b0d25b34c276aede6863a1aecabdf57374635d129aeec02d86889f6b9c8a85e53d02f39f64677073d0c8b3ac7689e3345f89a895ed426d77111709e27a50e54a7b3439bd5af4e18059970ead93bbeb8d0cb64de9ca99f44a99c46e4fcebd04bb34bd3e2e10fea0cef0fea1e87e0a6b2e4ef0751e0b0ac93a85cd21580d02e19e0eaba1b75d8fa752a5be55fd22010965bd79bc41c82d6b31c2473ada348108ec12fcada62ae68b7924bb04c16b7c244b31b937489eb5b90e31ee902d87a376bee4c9ad3492b41f831b2a858155e1bdba4d329d7d0a4f56e0f669a9596d6b11c13)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x281400020000000000000000000000, 0x200000000000000000000400007e000000000000000000000000000) :=
  (s 125 (k 5 8 4 5 13 0x50daa79a670db990be39b8767d5f249bfa446e780d7067eac064a0df88978f01c331da85c01f2193cfb803663374f33f1556734b6951c984d6af85e86d5159856eccb6984e6fcfd2cb4b2e7ee75fa0709312bf531f8edccb93c44703d9ba7a57c59659690ec9b964d9a50337ac9249aad28d87c7a5abc95f57d1a60756673250498ec9447c5ed62b6dfa4b0c32613eac36d572a0ad9a609e2d79de4480923db66bf609b7d8132504f56fc3188d02e5461bd5b0dbcbb1f9f16acecfb7981b03c2ff2036eb6951b6070ce93b5e36b868c9933baeaadabd992cf38d86b0d5e7b5e95efb42374b818ff45f41dd87cfd2a352f866648e661e6c7771956a3) (s 98 (k 5 8 3 5 14 0x6db87957bce81e7f9148104b1e15007b992e3dc0681c8f49d1e16a31489f09be7e91e00f323dd49d7a0ff6f152407a35670a071a0347890d115a0772fab61d26aa8f63b6de3fab156ec14bd19a456a9f1b64b71a2dc2eac941bd67ef81b24cb9de6463cd43967b58e4347ba8c86fcc66882db1ce86d1e2b6ebf7f8038f4354714b19b235a8a37c34a82baa6aae7ea6678e9e72a7fe74e5582a9b8cf255f49078d0278d719d0070373bd508b2670f564bd0fc17e37dce07e49b1f44222dbbc4501a563cdcbfcad1a85eb78308b51993) (k 5 9 3 5 19 0x99d2352adabe66c68ae7aad180d0beab07b358f51830cb9271b8aacdb27a2abdadd4ab8034ed6821986d662644e240e2330fef32d348d16ef808504e160bb56c34b6933e2266898a6df59f430d56c30aba1b7de526dc4e648cd14b9ae5af5ac56ab8abf3aafaa76b5f03607ac06785a13bcd52651b9b198a46584d5bea9ab55a647a4182d0da275a6153946f235cad76bd1599ad60b6ab72699ce10d06ccc6ad57c6937eac668366988daaccb05b35ea90684c070b6fb80dcdd316d7997afee1f43519d2dba5aed5bf32da2b5033351ab783088d5c334e6293c80fd3a076c0e958357f9066980e19a65189951b03b99908f166bf561d06eba10f6aff2c7fa066fce968924618e6cd792827d5b584db8fe24cc87542419bd67cc1100cc4d9cad7ae14d4d3c56c854eab59a24be4d7000b330419033278c1e1996d2e5f3a8574801b3663d74343689046993675150cbdac4b6dabcd26dba31501a2ca6f9d2d9a60079c0ea254183266df7462298f43b8337a62934891afc2f18c5db20696776c0c5def1c64fd52f0099f5696f58ab548d800ff3a62a24c388a25ed789a587042da25d3219a567366b93206b5ecc41a4bbb4dde599c4f32f58a759dde697cc1d8a4823acee783669d9ec124482e4986ef45cc197cccc377e1b355b35c98d5ccd0bd99e171b49999b5b07dae699574348332b335dab619a73305d86d78b0cd2b25ea2db7b42f7a81933327298dbf37ab9da7cc3f4899bd64acc3274b74fbcc93dade6826060983cd304c1c99c33be02d42d684b256a3631f25df24452d2d6879a8dcb)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x1000081400020000000000000000000000, 0x200000000000000000000400027e000000000000000000000000000) :=
  (s 128 (s 86 (k 5 7 3 5 14 0x1298391f4bb827ebc1436cb35ac351d6dbc81722c0126cb615483f571b77fae06519d5e0ccb4cd6daef34d12807fb5cb2c484cf1c5aee558247ff6590c4773689343611e880cc629c56ba0cc7a4400c7eab462c1faf36de605b0944b5a623c678a276ac2683a306134472942452dfca4836c3c3cad11d96595aee41277b56ba336db9420ffde84f8b) (s 74 (k 5 7 4 5 14 0x292336f25c5188bca8c5d8246982daf58bdbfc828c45eec17cb927e956f24d901825f6d966784d41a2b978ddba3db15a8ef2230c99e8116cfe54a3b264340bc1c829dd223bddc9362d068ab2589f0d6b15038f74459e2b8dfd9c5d5359ae595d2aeff6107d9925eb6f16a3aae3684d8bd59d2e3fecfbc0aad76a3d9a63c4ee0dbdf90dde754e4acb85e08405318cd33f97c5f53) (k 5 9 3 5 18 0x79b73dd4c97f16fc84a12130b6536372635909234a2ce8f753882e724c17c9f484bdad9c8deac4ce6937f6965dd77b509a5613616fd66d26fa10476cc9ba84bae470b48bbf5a176cdcf5c909f009a65c0476cc164fecd199ed84ed71ee59b6e1aa110e73446d44db09a6c0a3649b6956ccb99174b77a5f1913937d09230eefb30b0d7cb9f5321bd7d97499aae33552e4d3472fe8ae5f644633519bcd1264410b99d64076559e8acd831d13fac26a3073d97ee03799e64bf532f684c86cd791d99af2379fa6e77cce868ae908c118775299975946358cdeafcb7e9046321aa3e9ae921234608d16acab8cc5f8c61fa5cf3c88c268373fe66e5896bcbba8eafb6b46a462392609e66f7722511c9d2b198f362fb6967fd3a12b71b9466077fb9c25d4b36a76da1dfeef0b4b37b2ab94626d80ae08ef84ddc5b9fd11346057091155d184df9182f4dbe7911eda8c89b317f1a01bbc648fc385e3d8623ec937ec1d3eb4262a37955579ca1119d6d20f95e3c51a2c362eab35ada85c8e61abc4c831ea17c52cfa8eabf523ff51c94a41fb084e06f33755e6872daba4c1e847921e2e2f1fd420de2d8cc7c36272919a14c134471ae43cca98356c5e29aa37b241f1cd488a3c186d29a75cc7357f56af55850ab350a0cdaaec663d31ea17aae33e5eb746f214281385a37f31d8561c64b93e1ba488acd338319b4588d6b))) (s 125 (k 5 9 3 5 18 0x4c9739b3901d56e9a25ad32144a21e90a16740e24c5d540f16145fa58faa2024dd3246cfb9bad5eeaac9a78c265adc265ed6765c56ba80e8bf4a5f25bdc57d99cd9ae4c62d3685f6555c0f163f86e963cd9a0f6683f597356e2fed8958cd52edc91ba5c964dc81251bed096a9bf24beed55ac4fe89ba84ea6b13e84b04ef710959734b9a773dde4d731ed0db2605c49a642945a6df6f335f85bf55ad5c4874d8b066b90aae0603555e01d8f366637c8d13705e2550293392c13a7894912d149e4a2598e69f53dc91cb7ac7a1644f48d7b90bc385cb5c4356fea597eabdeaf4d720c5c168dfa5d46b9362cb964f59daf7121e2472218d5693720358937498e2516a359859aaf67c918927d4d289a80c8bdc56cb91a03a1a63aae07eb45236df74d28fdbe31c0e6be357e941c999577b6cffea55937ada43366a34c85ee4cc824cec2ab6e7d37b6c25098955725ce6af220cdd67ea24e02566c59b8c51b07aac06e982ff374b7c8afd40eab51c2d10b5f178c1c884dc2969219ad0dae5c079cce6865098ceaad2e46e56dda69b64b22133419251ca6b444bb986fd2404f79fadc9a8f10cb5720c59919cd0ae44b664cc542b90b6f8ccc64b85ec0912855eb7bd4621644b4c0cc0e4abfac726a61b7a2e7c59f3) (k 5 9 3 5 20 0x4a87b7ebf156a0f27b65d505fd4f9c0e19967af2526597d4f7239f7e08fa1592f05eb2b5d53164923c48b7d5213bdec9783eb04b3cc177228dfacf990c66c32e6d1eab4b895479290f4998c330762e8fd78273044671789fbec6e0e8f20637274b5dcb9d4ab07d1c37b48d21b90ccbdda7b70bc1f695c148d38660b68aab05a340045ad3edb1bbc3276619dd3c1acd0e5861b83e1a0c186f4a3400436acd30dcb30dc831385a47a2aae324dfaa1b902e70a4762f816b5192912ac1c492782892b9d970dedfb57c1d56e0c95064a4cb2c76a8d4d7331d165992e3dd32b4a39cd5f47c00190c46335c689e099862ca11efcdb04cc343384bd186219f36e6a34aa6bf543753d8f52f79b34fa9dcd13a89aee3532d59288db982a9fafea765e6d83fdf3923d2b2524c1c4bc1d834d0d4c8f381a8e13cc4a7a449c1f924de0efcc188e8b4dbf7a541e5804365660e6ca5b7495d5f65803acc1e2695f7bbc4a93ee7591e57311de5b82a7ce96b312b6aef369de631725c150f221f3ada14ccb4fa5556b444a38582e3c4a643252cc1d2bebe734483914d365a44fc59bd9d2e569163cfa9b9a66d7f07c213fec7ad4caf19ed97b1baa5321996e5ee6a9d2b7d508dbbb0d4af52bdcca1ba6d9ae143269b4868bc7c3772ddab50c21ed3d668b70e3b4cf87aac280b4cf578ae330695b9516d9367bb42b997ecc3372a4a57a351a61a92d48c866a34c310fd617e887c345b8c9afd56360be2f590dcb3e6c3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x20000081400020000000000000000000000, 0x200000000000000000000500027e000000000000000000000000000) :=
  (s 87 (k 5 9 3 5 19 0xc5168f7a3d069914e963dff6c5f7187b916e592d52e044cd970522edfa9dcf9a65b8835d9d168345a87761a5469c49b35dc3b118dcc57e6b32abd97527e372df9c3d58d5fec7293a8b6a934bf1b9ef5a2b9cd859abfe0ec527dcd96fbf2e9365ba15f3fc92d064561bdbe09764c96e64d98734ca8fd6ab76d8dea3e75454e1ebd46aa4b719f6641f3eca1556fcdb3d78a4fbc8f4b056e1168384d9234f9e6506f5b2daa74f9e138df08ecc96bf34c89e3cf0b84f8edc06cb7ce45a6547a352f72034f99664f507dd4b1e42294550e78ad4b7da0bb1c7c0799163dd26ec2d62e5923d66249fae3b1fd067cb89667e1747ba8f0becd0daa604c4ed96cb5d9c6daa28df9d0dc6e7ddc6ed73c2a16ba1a241c3e715fedaaee9b2ecbbeb65bf93f9a73ab2ac2cc60370f73b8d73cd033f4524d7718598c7245646144d70501b859846ee37e75935b87fca47319c9ef21c4663cc46cb4bb90d46f7cb1d64f81cfd4d263fa592d7095a4e70b57ba2dfa553be0972946e23ec91f8caa349f342f8ba1f28de22966bb8a3b7119c0d1017d66681dd8b4af9533432992dcca0c44ed73f51a6e36100caf85b4a18c2bcca9752cc85f6c31b932499d46b59a5bbe1f53387b960370f13987e6cca1c8e16a9215dba0a3e294b45a8b68bd2ed3a94e2557520d7198c96f12aa06a2f934271e8c4ba1afdd0ea15688ff2634e6ab66be25c77c49abcdaba4db5ff5685201980debc552fc4a51c96bbdec4dc261df321589663419b8deb32663dc4a10335c88c3fa05cabaf77e78fa9e6b2d6632d36694a4d66cb71bcc35a7468d9d653bb3391a4495b71e9799920d06a9109cfd1c33) (s 135 (k 5 8 3 5 17 0x12416b1f22d9f2e1ee348b325d68c51a945c06557c4f940d71b1384853ecf9e43472c5b8e99d8ed930d3321a5bb3cf8760978d51dd6dd47805d56991c6c7b26abc3df2fd17029d8f4cfe119ad395b578f6813b2c3e8e49204971993d9b5472ccb25be096fd664fcc0dfad2a86ccd7207c2ecba58964d5c7376d1e8bb9c819321aa5b16b582d7205a959734ba526d6caa45ec92ec5d80d026a4fae36a309b2d1f0b9d1f8b41bf7971b894ab48e05dc396a50cc96bf70047a26503912970a9f25b6496d9ee083cd96bf755aa5c3147c4c953fe579a32864b515cbe67e489475579866993a030f9b0de2feb45bf4f3be63987be406eddf2edfc28d4b4c9d118a471bc9aa6af0ba18ad50d7b9f0cc96b519362d0b) (s 129 (k 5 9 3 5 18 0xb5a17c66d6a1056b592de3a109607dcae27b2d826156325e8d7ea05ed68cec26d9f9857b919674aff67967894ce17b7ca3c4f8f724bf82b3f2adf2ccc70d9ca966f8e172e819789f38d6d4c1416d76ea04c97eab5ebcecab7d8e59ead28fade1bd1ad0b6ad56cfd96a679caf2016c85a6592af219993ec96d02dce70dbe4c29c365d460b6cb24ff3a66442c39a0d1ab4d24f6f8cca199b3f54c9d345c3e999b239a27936fbb3f02aa1cadf1ca9dccb05a9dc694645c2c28aed73eaa331a4dc69678b43dc99f344b7118cb5441391b3067f5c24af79f56aad3261eec7ab7877902f2ca67082d057e604e581cc260a65d15eb5be12b4c07eb890e55394dbe5bc6806d4ef2ecaa2ae02eba55c164b58fc2aa3e1b2d6d500624cf62ecf117230db69faf12d5feaabe049367cbc70e68ce33638ca9b82992d69dc49569b76a3e60ab780e19c27870d6ac0ba16236cd9fc017aa29f0c5c917d9aaf0cd36e36d01bb1f986d0a2ad7668c360f361abc03f670b14bb33ca1e34795a67cdeb25acb4286cf192d0a58da9793efd5b65ef22c52eddb91cd462976ed5673ce1e44e44b5f9957432e76b7e89ff7b7aa0a8e61f21b8e1e44f5a299362ed247a3341b0cec7f9fa6a7be19e34ae11e7e5eb14a5f0464df90c718f5bc068b0dcc89dd86a56008b55b89f3b91eb2e04dfacf9bcddc8d31e9444e1ebf563db25cdf9a8d15457f4c157d66ba5dd5ce65b165ca1a53) (s 147 (k 5 8 3 5 14 0x665b9c14f14a9e1682d5693306b7e705bd1e4928cf0f4da35f646bd4fbd5716935a96be2d49b75a4d466c4d268d785d8ee11cab1a99cd5e74984f1ff4ff315f92331cf572b58f8bd26e172332ef6fdeab6ceac62d999ad85a1482d19c36970b62cf2c41a2e6b5d0c92aa20734762f19d51252b0f060896dafe5ba062c96a571cfabec99053d6d7eb3a53804d766c58abab134adc664edfa65deb48496662ab5e9073) (k 5 9 3 5 17 0x62dc5a838cbb3b3fad438e74b709e9c9664fd0e7c3dccd786506ac150ee4d93a3f352f1f2f2d8e66d373e52f56d4c36a9d051cd9f2b93565cf56d37b1dc7b0d4199006f1dc69f0aba1f2b960369bd8e83dcbc7f5e65dbc8d2a11ebc15d2e3295cbbfd3f365a799ae2ae3b1a96e5c8d229cdc7ddba5473f9afdd4956aabb362c1b3af74adc6b923de6c73eacc9d5f43f0f77e12443f7ecc8be0f3058f73f12f3afdb8d7eebce2b7dd9e36dad9a63c63cf688d59925cfc43c4a7438c9b7aa53d368f759ba5bd62b55ca8db4a964df9a562f5fb917e386196f357ba2d7ad559bb1f65c89f9a2df3bf7a2d9493c352c158f4a5ee0a2128e9a6d4a00a1488bcca96d3867d9f1b95efc33e66c43b8d010dde6bd6c374b65b57bab3321a4fb3f48db2abdc8d63cb8bce69f13f382c06a2d24eed4ae3b82b1f64d79cd3e219355bb925f96e10291e3f0e98a9710bb7d8aa52ad1e2932c9f179ab301b346ae25ee55a28f129d5f787431ad94fb9129f59552ef64eeb32dc3da1eccf3f07e6873cdbee06b559fe71927ea1e6ea87925a865d57acb1ff467bb246fcce683c7b055f59cd2a62d79d0ed2437e8b37cbca32e1146a36cbe10a6fe539dd6c6fa80af61ed0b49accdf9c173b6c6f0b660b8de6845c202c6c732a4a12d52d26bf362c93294e031f988cc9dade3a9ef48701a4464c269f7e48331bd0af685f2365af79904b82d5554c9aace4e992d7bcf9c1623b4f9d0ea35ea0b2e7a5853)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x81400028000000000000000000000, 0x200000000000000000002500027e000000000000000000000000000) :=
  (s 128 (s 145 (k 5 8 3 4 16 0x3d3445ca9ecfe358a5c97bf0d665ef7e8ccf277fd12f4785b67429371b67fc2523f385539f2cff448e62945b3fd73af51c977e0a5f8a0431e494aaad6b0b1e781d53af77e70d578fd5e46e5246bb03994d67d36615713f3cda4b496e336664b6d7e558f30169e3e1283da55af322c3689fa7320da145e7c2e68f723c002f5314dae596af7927840045930521bedfa6a9625bb392e86e1e695041fddbe79a130b7787952d3ac89ca749c6bacaaa32b834c2c799a70f12d548f157e785c36dbc5e277be1ea4e1b8797ef875663) (k 5 9 3 4 17 0x35aeeab5dd89f2db3f8d14e24faf04f5e049272d336722057d4e48f91897a7b2bcc124ba595de07ebcb58f30d8ddbe186b5d9b14e1590f606a3379f1604ca7a43f17e94e3e6f3527d5f0d81b49ae7f4027a345bd95e76992d97a8291eea4c8b72ccbaca900e4dc09497eed903d65198f32af1461ed52e03607f4511580d92fabc4a9132b427ec8f2682722d47557331d1769aa02daa4560b496a938bc684b5f9916042e3a5c9442a9098b5df9b8d1e745f6d23d4ba2d33df9f64680ad48ac164b5e7d5fe478435b9d4de2027a3b4b1eb5c95a6d95a15629e1f533da5ca25938996a9ebccffae6d7e5cdeec4ecb75f15ae572ecec925897d3656993f1a17d20c538c9de7486585f52a98111685e13f8b04a0d5279a1dd29159169932e443cd42aa832e25d1643dc8edaff8bcb90ec2c369932ff96f6a97bfd2c779afdc3eacc6e35cd2786e51b6af687a71b2b2df3b88ae4b400ef7b0f04c9f352ef7a6473a2de1af322fb345cd8e71592eb4c7c562b8c63eaa4bbce93773f85cf62f719163cc06c9fea5bd64734b156ab12fa783daa1a60364e8b51988f13e9c6e25178045c6717f4fd31780e21a67cc06a331363866b48879a4d8ae212fa89935a4580e4c73326e3e4f93075ffcb35fb62663dc8f73246d8ac894683)) (s 131 (k 5 9 3 5 17 0xe9b0709b6788e36f4d81a0e8bd371febc97b2c839f0c6c05e7696e1920eb93e6a4ccb14af7257a51a5a0dd0d447a2a7b349be90f300833db8cd3839289359a2d3e6a7da57ba9433ea597e9b5fecdc2b26ddcb2a58f7eaa57e7235468b498a4033db0343ff34ecba2c1c6e0c81d9b26297ca0c21e619a215365aedcc806a5bcd1ef6bdeacc98ad03a9edc3232d43a737e6934328188b8258652bea6e38ac528132bcd2d0a3148f1422d32ef299f27535e98f724a1097658a4ab8f1c67b4a92455d2d06a5c8d52f00451e4b5c6caf9fadb83caa41bf3ccb9fa81d3f478deb655167a4db1ac65bf5b733225a0e1992dcdb3dc71b68883ea725fe6cf861576514bb34a0ca02a6194125f5391bfc41d464c1b1c0d0ddef035e7a016a1c99a8f330de152c06b9a27383219ae396ef258041f5172dc06170b69702b7671b546fcc099edd265c22a0f76e6cafcfb2273da9c6eea4ccb05f3cd2cb05a9a97a83e69769d4a0d7024d74ee0b25bd3f349b17b309bc96967136a563cd06934cba2c28f3d26e6ab6c7f57ba9a6d2674b9cde9c6008b) (k 5 9 4 5 15 0x5a648086bfb6898791f5cee6837ae1371e7549653d761801d17a785f88a478109bbe6abfcbf0ce0471e8ed3c9c2cd203e4a5e44e3eacc9bcd1ee9348b73c2033da0109332392c76952af1db3343854de8f9ad02928d770858edf4f50d391916a58a4d6f1cb374c69c2a3245b049c600c9e2f5699200fcf476479c3341ee70ba1ef3d7853e9690f5f6455c24bd5fe4aacb12fa9c2fd2d0affc95096b9022168d051709ad16ab50664e1497b6bb2abab418a45283a2c1ea327c992866dccb367992f29c92c8e9170dc94c9a0f86a3bdaf912c1954a7b3c06d9f45d5aac900a65725859ea7f91245a845c6e63b54bbf3a2ccb47792afd567f577ac76f1f4b40ed1da6df4273121e6f347b951b99ada1a3cf494b4cf1c4477a249a4dce9ac4cd93cc937a2f4496fcf18bcd325bd67b5368d48a29a3f309c28d4826e59d1bd79f0fd49b88c8b5cbf7d2ccbd717de53ba912daee01eb22cf9b2d12baff1f2bb250ddf83cf72bddb9d528d07e3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x81400020000000000000000000000, 0x200000000000000000002500027e000008000000000000000000000) :=
  (s 92 (s 125 (k 5 9 3 5 14 0x56dcf78984d4690fc09c9155920da21229389b137a9a9d06a0f93254304e17927add54e0401b4dc4984cc9af3f4b9ce6a64384ff2fc4cf59c4d56e2bf5e36549893d2d86c9525ef5184fd3c4f7992d225ab056bb7067a446f796695eb51e1371b25e96834cb89527eba4c170489629e2faf09dcd7383c5c97d4e060b5eb9692049286754a301bc454b243993969ad8e7e9c2e54fabd9b85e49eb15a93669af7e512017266a3ea73349fa47819e1ef3261305b85c5204d09b0dbafbde2325b5ca3409250cc5385deb51e9635d2f50a6cb01099751e5f5c8c8a341264e828c09d27a826a5766156f7d900d7165d5ea94784c868350ea2afb45d48875044e8f1238f5ba7b33fbc0db899a5eafd3d378f2621370a4566a2878b49693394ad363e964914548e75304ead7613725ab4c89b6d2a5d75583052edf4b32663) (s 118 (k 5 6 4 4 10 0x56268c68adefeab1abdc8f26e8334a6d22fd7a99ad7bd044df52a2664590fc62ae759a83d09b7e84a96a30470421ce73225f57a50ee240cd40084808d040dcb) (s 126 (k 5 8 2 5 13 0x4d9a13016b9c1690c98a37ca93d65989f409f8d1d02480e580dd3f9c26a17c2a18327f2648a9b96d971daf6cbf3eab4eebecc21d64cac899b851da74e64254ce8ec947e0180e2866922396d4c1693268a70cf8c2691c12674304c072ed2a283938d8b5e7c973c20c6270b796c213e8c975996a355bb65c6a36cba22270f140c6af9d299eea8ee48b648f75b6419d332ca4d125a759f3b90cda1dd665a2d2b8ec8981902ff4acdf3e38516cd75017b508b72e92b5d4ba255f270ba1913c4a4d96f6bdb2320271b6cf20e863583f799049f3f79519049468b87947ed3e6b879528e8639d04dafe32a7d2fe615c0d2bcb9d963754f04ca8e5c0fab) (s 128 (k 5 9 2 5 15 0x1d943820426f5943d93852644ff364ec417b54703040bd65a8936d76594e717d59285f7cc1fbd19d9197c9f3932b3c9426acdcab3ead9bcc5baafbe4c89813b2c36b8d59a84d32e5913e4a9d0835a0cc7bc7a8a56a7d7fa5068a47a9d59f26c7750f1cb8182d56e47a2d56ed926715b8d798660264cf6a71c2833dac796479f4746db1c1e28b674b6ab9270c08da27f95f0cb526168b7af84df345b6233e2c09e8ef6e37aae241a2932ec76711985fcd0bfd38ce36f5136c579d4c5e171592d4545f0d41c5a785a2a37ea1e6ea67e6dc3fc7f5c6d76ed455b2ad72a520d64590fc6b9cb2e74200fd49bd8e0bed908f28807f531fb519193c66c5be4cac90616b4e8d290c8540e5ec168d3c616d09baf5f458c5193b1eb731e38df2178673b956a322cd359466cb54d92cdf38650179c6d33c83abdc8ab9fae9723fd3eaee7a25d38937ab1e69789bc7d9028cb8dba76adc79b5eb907f86f5ebcc8acbc2e934c13c77ad5e73d5dedbaa6e2462ecbd2832268a47f375035d5663acdb2f6be5019da980c7ba4d8268777bb90c7847db346623) (k 5 8 3 4 14 0xe4e1e8b64f5f0f46ff9eac862b1b649e1784bd11bd54922b72db3548325b3d7985e4b4b4ce9c3385f4e3cb652daac860315a4deeb46df3a0cd2f9be799eadcb22c53a7e13d315911a4cff1d65b8ec35b8473f12a4c4e13f1b164ae7f577b7f31444e5bed13f8d19f2d6e796436c91fa4837ad1eaa2be094385f12e7a231d57b1a44bcf76fb08bb1799eae1685fe445ef99e5cf4555c46acfd2f5eaa49a781a008b8626c779a7f30bcd485aefab7a86abab4b6e62b5b7082b62f2a9ae45913acc0fb36354992c5e0471a0d2d16917ada49fada74e0784022f38da05f46e5993))))) (s 77 (s 147 (k 5 9 3 5 17 0x17207ae36d0261b44f7199755008305b45be7192f54b58bd7644385ae772e8dc973bdb75a2380d06dce8686d13f0bb17692380df227e174406dcc121dd8f6a11ecb86a36daa7bc91286e06daaea7ea643c48ef5f8c86ad52dabcb8b4158e5399b04af225c388fd68b56b4d146f807360213abcb87c44eb8de9cd9691765a75f38358968c2d3273d12b32a5ada992d1ee9333223ed9137498926664b43e6b9cae45093719ab4e07591ad32470589ad63355b907065b537c9004a97022b72065a2d7ad74ad5c66d8c49e036e535a6c580c068cd8e2b7a2ee6ad1070720137484026e3700831aee6904cb8cee83626ca034927cae47319824d8d401ab332d1691efcaa5adbbed68d74dcb7a745a78cecb918670f55006d9ee299c2d43b8b4d961c95b91a0e19627a4f39828d5adb6f07248d7a4f96f30140980838d533267eb89b2ec4c9bbc3ac9363e7258b81ad319b57ad67b4ebd5064322fb24d23f247eb0daf464ccb46743bdb8df8f01d46dbc780aae8ba93d32789eecabd60b27df3bc24cdd54992a646be1d0dd78fdc80db9a0fd2db70f5240e7244cc6c1d69f6428c5eafb03e1ce71be95b73e373a4e5216a116817dc6c1729d94efd9a1c57bb42fb8d933d21ac2693348b6e1efca09bf386cbd0d719c31eb772669b56baa69b4977a6d73e5fbbab73b2615970d8240265491a4dc15fbcd3b2e10e6a3f582e034b324f0b92036e619c3e8643f4b73d38780a19564b672ece0c4e012db9ef655bbf28ba640f56d7e1ac999cd7e1cd26789dcd8dc614cb200865464e0b) (k 5 9 3 5 16 0x2ac7525fbec09086dcd8691df2a7ea7e3f54043abb7126c11f98920b460e09266e58e4f243f4e704be28053a43fae061956f0435d0c16b6d0bde943b38526f5c50877a6e74b4cbb8aa3dd26936c1b243f0ba3218e4e698260e6434dcba5b3e894ee4f57943c29436fff2c1ad07e384f570cbf384f2a5864c9f9b53fcdadb3d8835fa7c3f3a954c321932f36a530c8d78ce461905b81b8549f954f469e4a779485b15fa54ffa78cd0b05222113786c9b2659167e64949ab599079a33a18668ef403b4e1fdc49a93619f526998d7bc077fdf5ea679b1c650cd3bcd709b63618c373372c42785e1770f1aa58660bd603f1a4d05320d5be42ed264aa7f9e0f78299301a8c14146bfa04d83cd9ee1a982ead1afe90baa6e9b9a55ba412a4e9255ad319bf592d43ca770fd35786b01829512ad7fc95273ebcaef0ed69371afb982ad68cf76c8e864322d954edb6d2041bc48cb56fd355bbd597433db07cca128da6e25f970fe1a5296a931cd5ee06091fd0742266e34da87f3089cb6bfc9b0412527e94a38da9d81cf6729c4527f5996e58260f0be97673206ab46ba19cd85f9a8ea745ae7cf4332c4c97b41421663586e7391a858f7ea38dd2e064aa7f53a690edb343c216cba5a93f521ee0d4a40f946b91b67c26da0249c8263365c8eddeb5da8d7ef8ce4685d6536bf3cda478f3d24664cd070966c7f4dd56099ce064451a2485da54090d76355ba0fbdb84ddf6d37b1fa6d827051844ce064bf7c109b9136c8d3ef89b337b89c7a41b970e0885d8de490ec66d3326f8a0e328b70765349b71b8a1a635bf306a6a1743d975365a87f0fcd9586896a365b01b294f8028d6247af4b82e4b)) (s 82 (s 128 (k 5 9 4 5 18 0x3309ee76db6ec524dd9c36de4b9a4f9a0c96fedb8ff14289661ba1b55d09e4d4e7d4db6b9d035763d6261150a47992dc205d83cf73b9767e0ab6a21b2d3c8f719b91f8c817cf2f4ed859b5a6dcb1db65c667eeb64dc5dcedb1d86429867c385e6c4d0b85a878724283da839dbd4e06cb5483c43fa62f43c0ec7aa741a5e96e919e321a6d6c835fb7aee60af1938bb27da17f5e1761529e324c1d09478f32ebaa33e20da86b22ff3d5d01b1a96918e36c767032e7a841d41cd83d451a4cd8eca4d51ab75757674923d9356bcef37c654a74a3c6ac99a170a8c7efc4a079798dad5e167c1c897a32cfd14f49b893fce9723ca3c7ef41be7efa64648f21712ce6b350bea68c81be6e6c0c669b37580f94a6a3fdbd7a573620e16824a88681ab460d604ff2ec948e6d6b8c749fe416b9f7c2ce70912a9a3c39a9dc0186c77a9dff203f66b4c99b2dd2e47bef22e93770b39a45e974278909a7dd09f5c8c4b93d4e064ddf01b7032826633739f52bfbd7e07647734d9736c740d79e162bdf0818b2582eeb26ee069db03c3f4ba04678b49b7274bd8ff3845f8dd2f63f26017ea7d358b2c9f31ac36af7bbc69ab24c8b6412d216e245f6c49b478e350ecc92d5ad663) (k 5 9 3 5 17 0xf6ba7e9686bd7d9157f9ebf40173025f539cc915eb9d1a0a2ff23c02e44433483f78ed3025dcd5a7d4fa6e8a2d59d2ab24fa3cd7abbcd9e29c2f7ca2d465b476bf28ba48642bc964465e8c33d5deb7cd86afafcfd7d343ed7b09fa72cfd3697e157e5de747b911ed12519ed010cc72bdd4e45d4c099edea325eb3190c52a7d23da148664b472d4358f08baca1fcb5f9a35ebd1d646bc5ed1725a0fc78d9fc971c2bb78145e9d86a9fd6bbae5c63cd9407e35fb80925b784c1e19aad7a3e7258a50b40d0f236a1fe3c68b7cbb371a6b545170c81ae5ab22fb2e71a1a68b31a0d26cd78e4279126163ce76be70b5a01ee6cbed7c043fa947eb096a68c09a8ceac949407233190db9865176f6bb43fa6cd75268cd1b83c8192f6c7ec471806a45ecfde4cd06b354bc0376562ff575b291e7cfa7ca31a899c27c5e685f4d73e8f46a1e3fd62face9ba6d867528af982ecea21e9b509f3314af7a239b694a2b35b7d483ea7d69b6f2a3ea09381c967926eab5cfa3a545a45acd5eed7d6529a8fb20321e2da66add665b7a8ec50c5f5de44f26c24c53d5fd2a3be6b953a001c0c09b96e953b7146f5e5951fa57885c2a7e2218d753cbee5f4d8ec42cb6fde14c69f986418f7fa70f51fa7efbcb2d826dc42d46831440d969b200d6fced215d468d29e07a5c215d6689e3503ea64a55c96f93636d76701b979fee61a4f250aef30209a71f998e0b)) (k 5 9 3 5 16 0x96b70cbf50169964b4f6c1e52ddd43b394f91f81b5bbbb3f1e8dd2e35d9f53a2c16bd7a54a18b943c689b990d3f526f5cc037305a4ddbb92f0d467b6d332dbfda64c36e943d29fa5eb3db495e789f75014ea86bf1a0fa6a1d49b2d7aeeca542f49519f159a0dc8fe25098d111f6ab73054cb62b71b79b81a1517e905accf0bf7390b92f0c157ba8fd57ba6498633e683f1b5dc69d7e1e0b54665d0c96a50b6a881803db84020e64e399ae0ce07caedd99540c4e137e556351499134192d32e291ef4352e5b688f5deac6b5326fd48332dcbe9ba5c8f39087a7cf51c8d4337e14d7e1f39a6c34727ddeb0194d4ca1316e91e961f3c2eead387a646b51f8d94af0093404377e0131e396637d48f7a404967d8aeb04a53c397027ea1da9c6d3db91b7ae835ebb1342d3986d0a425574949bb4d8814935561b6906f0b72ee72b70ffca137227da330db0a1cc9ff0b43994e47d9a5b85a9292f5f9835eed42cf9b2f773546f209f6fcaa2ae8643))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x40081000120000000000000000000000, 0x200000000000000000000400007e400000000000000000000000000) :=
  (s 94 (k 5 9 3 5 17 0x3799adc49399222c3282b36790d41dd78ad7a39ce0f546969dd2c2f9dc77ba487b9b75ca7757bcc0789ca21a7ac80da41c324b8a7335a88493e68bdc32424a697cf4fb439a51a9a7137ef1a1a7654346945f57e37ce9c66ed7c95c99340a9eadd9ee776d376a09667cad2aa6511138a6acf72079129796e2296817cad16df1287344fc4f13d5d96c351639f50034e46c569882a644432cacd12477221ac131de284444fd30df068372e126b63c0d93ac0608232594f432e5dc6c498ed28f8edd2d0e4369c65abdd7106b83c42fce6d49113a2e0b39a65d0366b3d5a93ac99772ea5e74b59c2db66b982da664305bd40f531320638dabb5ca3bf1361b24a5aed5e2b29b953a5e2f461b403262bf56658a74377b9a00a9059d70342f14b94101724a58371825cad60bd9a0789289b3a32025ecd25b054de294459da0649bb8c67b571b0af5694fc2f28d8dd51606c46dc6c0bd9b2595739c6ebd728d8d7487f758dbabd9a39ba8a889f6f74d235729d7c1c90c2b9c951c9ef3cdee37866d05ec35c9dc6cc9e0f40bf95df0912d113b97e922fea642a31fcd21c1704e069e40ba1bb5f52e303c8699c49c1675a8cf207850d748bbd70bf46ed141169b6d3bd5a6d21d1301f126db3db72e653dd2e2b61e8070ad686b2ce85e41883a698dbcdc736218537b4e06fdf3b46b52fe695ea3c4c1129cebbacd6494ff9a21f1eedc7c2bd2c46c975189743) (s 82 (k 5 9 3 5 21 0xe4870e4afc2322824ef5e44f46451ac26759325d6e99ca5d43f6965bfa56e12dca3272c1c89e4b7eb6e19099c3a5d33d1eaeaea8c6f46c944bb3caa66c4ff264ca4a28da1bc4a5a6d067ab6449ca8a38e694cc72c4f469b608f5aab5e87040b5460b66990d6b6cc16ab67465bd05a39b6c93ec8694d36ce4c9b9cb72cd21f9864ee3356ba729982d0ee842dd90e29dd78fd000b7ab8559b0ddaf19a6c9582aa5c8f1ee91ed3f44c0639fab12ceac1dae876932537bafbc101aace59c2a34a37896a76382c29c4d64cb3f3ee5b9e9dc6fdeb445e248bb34426256949a14f5d590fbd0975ad4534dab5eeb59a2d96ee5bed8aeacc8e91ee5a0d369116f74e0311c0d4dbacc438f16ef77ad58ccb44a2789a2d500b73a113536d0e0b266195222f9682c7b4de3bc17d5ba4769a8308b323b3719d69b54f7a5cb1e84767141262a9c2af2f6b528e7c131ceb7101c12c52f543940673448e5b65597354ef5e162373817c950afe8ed9270c51bd15704fac9363f2cdd64efbc0ac7315dc94b826d2ed7acc9d3744826d80c0bca76d922f14cdb9a4d2af2ebb44b6e66546b725a6952c835d3fadb239d56e2463d36b53a6739a6e0ccc9cb311ad4d652c11b89cc6695f04fa51927490942197b464eeb81aed56f596afd5dcd73f8baa16f5f19cefd7876fc6f5036c91e67a6da3b940ecb05a39df2e24fc051947bba4ce703218a4e6a859bd5ed50c46f578e8b3a6cc1c5214d06eaeb45e26861b6cf664070382c6b) (s 88 (k 5 7 2 4 12 0x1a60ee7f8c4c997a51cf05b0582db8dc2dc82b66e9b38d41fc5ad6b350f137591dfab1ae85e65f461903e51af97f2eadc6e340fd0678529687207e305bc4f929de1725519ab1071c705c3146489b0392e30aed8e5dd64b6b0309dd76325fb62e140b27ab17db27af29db8e134c11a29260623c6f9da129d14ef3215e038c941363a2518882c1313626f57e2064a64e372c4b) (s 118 (k 5 8 2 5 15 0x31e27af4b70b877d5d3e072e5207a11ce808982299933cda9160e6dcce8691d666599c5049fac246a1235b4ee9ccdfbc6bd77ba9453f582c074b74f01ce8296e5e80730372dd38489a45c86560482cc98276b96d8e6e0eb62c36fde95d36deed6e1cfca9b8e4805266c0e59aa40fd169cac2913629ca6134cc132ce06f4dd36726eb172014812cc736bb40fc113489b2d379632d37965d74a62481856234b7f071ac4b) (s 130 (k 5 8 3 5 15 0xa1a39d2a38c06f1f75f980319a07a91504bc4ed138f53eeb8dae7326af7cb50cd69aeb87af874625b7341a5b5b9bb301a8794b8e321de06e5ea47309eb519de6078e772f809cd99059663221bc4fa2513fcca6e86c3b92d6aca9a8e9229ca738962b44f50ece18e10e2c2ef953ef22b82deb39a490ee45d18cd5816ccb3ee1783deb99a07513b4d21cc88e3324250d067cd7a6628dd9a4d4552e6b831cb94f101e5376bbb09697ec36ed7bcd67b7ad0905ad651b04f914f5a9d7df1b9926f8790238e8a028fd2e2039665eb43b9ac268804c49c162067ba43ca9dc9c698d9204f79e6759980c136912e1c51bed0053f112971b738589a9b46514e52cdd2814d4891290382c9ba8412e1c72f26c5200d6259ad4ae1c1cfa6f9808a63972c73e505fab136b3abac2b) (k 5 9 4 5 17 0xe522ff1faaa782705b62b10edd793ffba971775e176dbaa419bb31cd2d29c396a7d5ca58b1dba7dd77d62b9251c17cb4b05a9d76e97958973b6971bff3bafa529f23d0af51993ab9e76c2dc266346658169ccd6ca9399af4f253762157335b98aa9e8fb24079719d74b4cbc9a4364eaf91170e3d3b9b74d6991679be61745eae8326ebab3c9a74e92ad46e0444dfbdd275c16f5d2b73fbe4dcbd39f2483b65b11cf44b4f96c25b9b4d36e5e9cc9bb0b6bf6bc5a7c5eab77565c7c96f8ce74252e5c4d322bdb8c94ee04c4ec9c7008b45fbc46dd3c8ee165a6f59175ebf9169b4cbe799700b6d97c015309af584db2fbd1efc2d4689761a6182ca9dcd7a53b71921ca191675ba46bbae66837f5be3e519cad59ea86656ffdc969360ed47877529ad32512e94b3c3b4a463b95b62d4645b71b29c2f14ec0053b620495e49a1ce0b44a9cc36f4c46f9c16e62b84b5d3943b1bd7c533343718cd1afa6dd66e9dad26c1c288382d9506913a9a630a0375c4903321a567c58f76c886cda18cd567992fdb5e0b44a0d427f3d5a07e56c8be8362f30f4d46bb4c38deb12c2b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x40081000020400000000000000000000, 0x200000000000000000000400007e400100000000000000000000000) :=
  (s 128 (s 123 (k 5 7 2 5 13 0x60dbbefd723f0756ac31c36dfea46da4c22e4a73e5febcb0c7659a907d43a799e57b9e27152ab32bc124234f98a6c66b499c46382cd5d237daae8b71a39e6795f96397db658ed82f1215c69679cd82f8b11aae2fe93541a6db54bc5647ba64b4c9b0c6e3) (s 81 (k 5 8 2 5 17 0x109505459f4206d12d89ab01024b704846ab741c10a904a6b34d9c576b55bf862fa35a824cd5b68138a713d1a25c1355df8d4c69d250e889e0b171586469a53c4b3e245bd2cf89713aac2b09ab34d88b482534267c0da6196825a2da1a434aec5d8f748c66b8352e15488f0a43d6ae8415d57a931a84418cd82cd9d8cd41e260aed1a68b13722b4a64ccb3ab5e246867f491edb64e6365bc79336bb2cd4868b6c6011a4ccc20c46fe4c705e2446cb77e5975364f3105ab33511a35f07d5853) (s 99 (k 5 8 2 5 14 0x8fb71f939259375d5f5ce224653b868ba4c970da47e559ee5980d138ab16198e1f375e3c290983451dd9284ec8524f9584594f49be904d62f0318d49fd7e993c0698f574f27e014a831ad335ae73521f93c2c33a77e557013b6920325b4fb177390eac8b09b830c866b9fd0c6134f2216bb17134d5e9e4d5a69cf2b2add4d6c8ab3582c2f6bc9b93706e1e2289e572b49fecbc4c6ff6f956e668a55b44caa99e64f9d0dd3c9ff2cd26c2c4d08acec4965b45fea09b925469782c18f26e0662f0312635658dac4b) (k 5 9 4 5 17 0xa586eb5c833fce5eb5c395e59aa9eb5f9fcd2d5302724e3dce565bb9cf94e52b9b2ebbc90e0664b72f5acb2ec4a58d92c94a66cfc8336495e05ea95f84b5d334c93716feaf976212a5db9e562eb09b97ad64fb21bed1cad7b1da6528c94af63bbad66d8fc19a6726e56b586692a16b8160c4cd2540179cc96ad7a405cb6f9496191ca93ba5adaf478917eaf289f588d5a6e7b9b9f95624596e38d12a3dce16636264984a8c72b4c7234e4911cd8bf2baa5e7a18992d7daf4caf6e2d7aaadfd68ff6f8ecd284cc73178d0871b4865627798395c4f47e5ce5398a95ff4bc8bcd9e274f7c0da05eab2928846e6f93ee6902eedea928a4c72dcfebe4d5781a04aacd294c4b52d114bf1784b746dcc46a9d484bb1a1789cbe26a538bc8bb57bb29ba649ff1c91b294ff0f5107a27a9c6822b626fb568dcc25ac96e572d36f07a0facc696e12ec60a650edcd5436d577675425a9783fcc255a849a25d25eb95f091e01b9fd283183529dc4b8ae157bdf24000dacb58a89d262f8a293fac63a418c36b13825a960362b882bd1185e262c88b06c56d7bc6e7db57251bd61252bab096946f16bb09698d0353a67a36ebfaf06c537096d13a6f2cd496ed382585703)))) (s 116 (k 5 9 3 5 20 0x5b64e5b541e50f24fe910b928cd4a60cea9946eb2b370ff5cc81a25124ce69d4746129b504de2c0bbbea1fcc83a73b58232b9efcb2c026638a33080d7cf3422d56eb048055551c693616cf4ae05d2f1f55a3768c636c3363b81a664f311ccd6dd2abd245375d4606c0ba4b527322c941bf538c69b13fcf801b14da6dbe31251967448770177e65565c52b4c6aa622694e12dc6a3754c38aa6036ce1782af4edf65826301a87da0180d51b2dad72c8bd48935b8900aa38e2b3cef7c0c4b5a849864c38d59b65d8ec33b7e36e071c4c91cc58dde20e29e0760e8b00eb8aa981117eb5d80dfa9c634c2bd5a4c733e5d7d5ead940fd5e2f71b4639a8d1ca6a18c53c5c6803d0cb4378a86f832c69917aa8a1774179672f3202cb3a1f066848238ec753643b7b9b35ee31664a66a65ff295f6b04995ad96db486a3b501e2b35d99938f102b8c45857c931d7f86a826b58395aa392620d79e3597675665e3aa459d72b628691dcf8435dbabcde284cc535f8aac6e38daec6a1da8321c9de38d39a3f2f55abcd773fc496aeaf17d59ad41a24fb2e730425b67c9351fa517abf4a07e5961981a322c96f5f59b2c95d9a30186506518e36b576db03c2ed72abcad502f14ead339463d581c58a6cb2a0117aaab0301b8d4b) (s 119 (k 5 9 3 5 16 0x7e4081847c1ab5fefa6f39baccb7c92d12f0b068a822fbec05394c642ffacf235be4299ad16e42843027b9fa121e46b0a293f27c9363172ca29ab13526a5a225635a22bc91d32659563559acdbeef247c68bf26b9b5c1cf9367ab30a72cdb295d76a93b1ea572cedeb951ab3d004fd713ca8c09d9f4a94e45d6744976592d3661270f95950a59e46990d96b2dce629d2c2df97342b8d24b4e16d02ea3565168588d50b5e08adc0bb2d353663b4af39b87a598536aaa5a61aa700478d7659a911f2b207506cdaaa8696887ea6caaa2c4688ed42e72c476e6cc1ad272095356904a251af47cc29a646b82dd31365885c2b85af5dae1d8835c2913666beda6f2cd6785bb02bc78baf7e62596d17b3cacf89799052df32c3e61ea37a12e165885d89398abaf035398968943d123462688537a655b644bd370bd4a099ad25c33a36c530a5d731a51ba6e24c58f3e3531ae06236b8a4d3aa98c2bced5da84c73d5f6dc6f7404d1996cb42bc166942f27aad2bc8b3079c3d4643c49a4888704c4fcb) (s 125 (k 5 9 3 4 18 0x3354eec3e1ad73c7007436f8a7357667c048d7f578989659300330d9ad33ed41edfa0cc629e399075684a259d38c16cd77492857ba6e9e4d33766a38604d77c857f25189771b0480c2a6f7409c38269bdd7d6418c9ad0d5c090eb35a65e9bc0dd235f16f30ad53671a1c98da25d26074266b0b409822f5a2ffc2eb3a670b56a59bb3c4cb82d51d0d51aae38154ea6b9f749af17eaa9fcbb8d89639d5a844a58fc8f9816eae92fddf0b3b8c0a35da15d880188d039aed58cf986d2dd6712e09aa49814e299b17ea483b312cae9387ed6f5d0d63e86e9e61f89a05896ab78a0f548d17e2a5aa7a507ba634d525903d0955e558d96a57f2d4688d1dd81e26c1e89c21f23afcc8316f9005b477684f86b1ea361a4a29bb4c134b7cf962585392d93c4029ce0c5ba59fe28bd8b9b32ca8d1cc2229899a90689a25c102b81ead3a11a7793329e8ffcbf14f699a4c42b309a8513589e0cb2d4c29a73) (s 131 (k 5 9 3 5 18 0xd4903253c92e4f989173030413c9f09768b6c76659071eac5fd6e9c0d16a033c80a4840c77634c320b6d772cfc8a6cb7da43027ea6456f0453c690335a37c124f41de40bc961e3b609b8f5982dcbed721ebb48ab3630dac5c2f70ad44a581dda934c8df82093dfaacb45a2057c81c4a11f1c3e4563b7294b1a10f53978e54f1a10c09ea7af5da67b0d1ad76e0e69a0c10e6ad40bc14d82dd66e38526d53031759a15c560b648e6813c0a5c0c07ab6fd626995ae04b95ac8709076e9442e193cd6ad11665dedc296f6307db6597503be6aa61a090789a05aab8d032d4aeaa34c4c6992d371ada04e3b5c520ebb60e05f686b0cc1df94dc6b06a22b869b8d7130ac94cbea46b967269bbb33e13f496cf3e246d25a2721f98668bcf159aadd1b892cd3820e27d0cd533225301a852cd247c7ed56538d058c4b) (k 5 9 4 5 14 0x8b9c7abe529e46be169cdf3f51c1217fcf9b24f935d26bed4e5f3c2dc68a2a5feb2a81bac42fe584d52ea5c9757d5ee42891569c4d0bfcbeb7cdbef3f88342ace6d1103100c9a8d26a1e0479b527dad3c09909a7cd39e5ad5e58f4e4658fcbda969c2c04ee64d4b01bb91cfb53169c0ac071360fdb50fca4a7968b6d9293d32d32ce06a5c34df5659856258a99d2b8a4cb80b903c925780431add367b4d1679d3d9557d5c1b25bd785c0db9a17da6de88ff5ba3deaf1a2c09d8f7451f25e38434fd3319561b4bf15571d32cec7242f0221dcd02e602f7aa2cc98eddef97af714d163b6cbd5ebc98637da6a031db7cdc675a9164c935eb2a38db8c7009e56f375aa0c9033985e6b46869c1a64e1569813c72b71a63d5b389605e8df3e2917cf2660f13ada44e37db0365bf7ad10f45ff68d08b0a73c92cb6e81da85de679b8550a665d4f580dc6e87a1e790b45fefa9b27a812cf264c169b00604df26352d59bb3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x40081000020000000000000000000000, 0x200000000000000000000400007e400100400000000000000000000) :=
  (s 107 (s 74 (k 5 9 4 4 18 0x17b7d669b700f85b97c04e7aaddd99ee72f05e3fcbfda7dd6a1bddccd2aeb584d081cc687283568398a6d56bcacc9e9cf3d51cb531db1409daf8b2dab7f90730503f1e07e2ccc36a73327abc796d4e16d5afc8399533a7b9dc831cbb7179ae4681de0665892afe4ab57bf0fd6c0dc6821998f7143d97af567d6639125ff1433ef31c54ee9acd3aeb5c2566e8c6691399af5d09410bf2c5269bae8481a2d32d16987d0b8f4db0cd076bc7c2fd62421b6d03ee866806e4971609bbf9074977c5f2b43371b13c56f19b69b25fced86397bafc12988d31cb311ab4fb69662bc55c46ad78923b13dc8d23317c97170c71b53aac1714440683686dc26c353b9931be747a72986696643b86f5a9e130daf4ee995304fd0f742f5d4565b59944ea6ff19ba51a9a4d2da54e19b13057bf1fcb25254e669066a5c8e66d5fc993a73c4b3396ab32e96985ef95d2da2e66badaa72c401d36adea5d798d36f5efce2f1c3dc8415321e223626986e455633532e5b334e20cd4037252cccd2632b89b0324c4d6262684226f993e0c521c126a4e30ae1948d792e832632f5fcf02e4f22eaab178583341a8370bdd72a6a5e47cdeb) (s 94 (k 5 8 3 5 14 0x2f691699b25ea45589d27cb02e16b0de2f2eebb532464ab5a485ae1264cefbc0ae66d2f031e5a139c9cd7233df3832061c9be48184273901b7182f0261ad45aef8e4e32536f864f68fc426559cd73904270d47abe7dde0c3db6abc95d31a78990a9c8d1c5ae103335adb3075eedb5684110c20db31441bc6c569321fad8a6c916e30adb9aab6dd2f27a48178c9c8974ca9a6de1f5e59f315a52274bc2942b1a60b954465e5ea95e8a0e1ad743) (k 5 9 4 5 17 0x2721de0e3342f6211304e0c6bc93ba6d8bc0819eac0a1bc094c9b8e12834efeaa77ee0cd8b3559a9b78bb63d790a5c2f97f950dcfa62f8b5a9e9856c358bdd21485b305a74e2f87395ae3465fac71e817c0c92c5ed814e340b848d0235d89c2fde3415a73366c9fae0aadce123d372665368f4449b4420d9cda3f293322d36ae509a724b7dae75efc780a36242c19dd73914a022da65b2d9d33218dbda1464c6b69c30a87e1d64168930e3334a6d3738c85ea4d9a2fb465d09c265de8149cf0b1c81ecc31ad7870f3545291b6dde2d311b848b138634ccd8b61a65e44a5e80af491c32d982d86147cb3639e06377998d6673ccc9c99cd7af6bf864641446d5acdb6fe59a4bf33057bc30e69ce76b719849726561580d26f1db8356ad7b2439953fdb1475f5407aa45857e9e2e57e5e650ce1a241a1df2af8942199351a6d0eed5b5c0310d054671e3d53478fcdc688b91d0c1664edcaccb8d18db64f386cbb5c46e5e65c46ca6d9cf38634034e6236142785ce687c5ad74923f1c3b891aa13b923f0c3bb5116c729b636fd7070ee244a1108b6fb5c20838774a146e198287749bc70ee54eebc2e0e3b706888b45ace984d43fe8c6a1e1c47eb85f22d0691fac69dd319a5b48fc3055a7f40946598d6a59b309a07d2f0a74ef692cf303838b73ab20ac1a774e5247e3992d759d3c55d705fa22fd66d9a3f981cf301a96fb76bc55d77ae470bc129e59f3))) (s 97 (s 128 (k 5 7 3 5 14 0x3521781f6af59cd0be2fa5b3942fcb9187f60b08969d2a9e241d35f26f42bce82b9045829d3d789702370b0bdeb8b5ae110b7ee4296029eb0ca4d065532daf5c8c4ba9b6722e9d1c9e5d2de2e57ba917c0dcce82b9ca948cd5cbc8e38a9d6b5daa12d42da2352c619e23144da0ae409755c2d8bc1b9b3) (s 116 (k 5 7 3 4 12 0x158222e9ded419d2d94d3331e8176b6cd66ab137581cdc61b4abd6429d6546876c56db3e2eb22bdd25372fd8569ce5247304ca6f5942ce819dd6b34b69d315b670ac0f0ced03245865cb8071eb246ece06e97928ee1922c5641ad6c91644f038eab0ca9dc952845bb03a856d302fd3a4f4867e4b024496602c1b8c4b) (s 131 (k 5 8 4 5 16 0xc69916f46eb1ae82dee7436f9b4eab15b854b70193ba6536f80b669dd2cd09bf97260bace69df16b62ff264857b80d26619d1fed8bf668132225e8151321adf3975b04c0aeb01aa34a88755b931582f75cb40681f54d49981459d0a9e4135ad8b01a8dbbd8f4cc11880725ccdbda64e09899381d381a8a315b133ce9cb6b53e0214b1503df02bbac46931ab88d24a1ebcc89bada64e659e0ed76b476b17fe40990f5369d9ae0c2acc845ad69ce1560edd19164dacb9e0839dbe565fedb68a6ceb4c42005a952c960309a55d68afd4fd76a64ef9bb3755ee87a259be0ef7b6b97bc2d4221e085dce0c98ea43da60582db169d30d854367894ca986d2dfbaa17c4c0b88d1fa456d976ba52bc2606dc1c561986157b125b8c4b) (k 5 9 4 5 17 0x324397786d43e869d7d4e38680b2cd5eb0886b5c6617eb967ed669b97d62a48b00d6b62c87a5f8b35df8b4bf7d7c2fe2d9a659f248335ad39daba91cc608638c4b1da0def347957b5ef9655fad0047b2e1a264f1b4ef314f12ebdcd170b6cb3aed5e9b6fe4a9bd0566184ba5afd0915fd7e27d8de156a2661377ba1fe40b5c709ebcc8f4245bd02d49966cf8e133226036d2b7e931331ee6cf85fa12c2320138513cc8e3b4f97a39cbad7ae49d6b566cb1ef37be79eb545d656fb2ceb566ecd86cd711bc5adf55190cad6c5fcd2cf8304685604f4b7da837bad5355e2d8ada025be94eaabba7c929a74e4c3361a15e304d6b1506f75b16a371aa36ef62e4bb584e9e27ca9bed10efaee95677c01a6b54e6ccebbae06ab31255d465e091cc0a96e0a2d6b4e7092ae6406f0d335845e47135cfac5af528dd3621575a0a02c568adf2a26a926e422b7ad6681f45bb3b5ed955f4c60a779862f8146f9eb41582c6d302d169ad52e44cc2b7b52af7cc38e3d5b035298339a44e8b12e0b)))) (s 87 (s 74 (k 5 8 2 5 14 0x1869f196b9503a60b5e8369977a7a6d99e70c62e4b538f5d4b126897bd124bc33a7583fc3d68360f7232674c95ca79c31d6e2e5de9a96eb430e7935d4b36095a68466f337ef55a74cc70072689a2432ceb405acdebcc714dfad4b19b45e48c50cc696642337dc81753687b5a258b95e66ee4a1450ae5d4b6a755c0d25fe802ff4a9b678489402e22cbe4a65d89c7a5e7cb65c0d33e725a1d16935082282653315b96831cfb073ec0260922639a3b1394d518c83b44238a52bdf6b310382e06c4d6a69b5d699e29d99260624d724931873718564a9934b5325dadcb45dbfc69342f0e6df073e416e9fc95315b84cddc89992cd539c1745ce4399c81290a85b55c1a9b964adcdc63b4187c83deb5cda437b87b11af44fbbddd6d7ac3c1bfadaf44fbd2e8723) (k 5 9 5 5 18 0x76dd77e49c099bb2c1c88d8244e60cb54212c9c48e7aad020082d39ccd42e0993a7392ef20c519d3c49240f4220d03d0851b0e629d83fef851596689448d60cfac2993752907f83583fc15ed56a775a032e995384dd709afcec65b5fb80f0e4a59b39e16d0cc543069de54bb0ab42bd8a184df1aadb6f33419c16ab43bad4e18dce460b21b3e24027493e0c0e63b59669833899834ee988d36e13646a9b3e8d705f80a76346332c5e41b62da36f22c674e1224cf9b293fcc6dbe412dcc60b65b8332db476e0730cb648f8aa1b17dc641b7381a4f80803448c4c1905a5324b50cea4eb596b1e740e689b1c8f86b5a2d9d49d54b69a2d9c104466484c95c980c56dd7f552e4b75da5a88d14e88d098674cee4c07636ce7de96ce84e4b82c6698e259eab60b6cae4f98d6ab6cfe1f8db3e785b05867730595619339d6335736bf71d970c66c1fc0c9a8e16af0c93baad21355be4141c550f61b2341e287728be148b71856dccd556a6d8e06eb238158d3acd100e1b78b5af720afcd4ba1d560be209d2e92ace9da7676a87db0598cc992ee5cb9e6b98bc883b8824ad7b1ae5c8878896eebf59ad3a6ea1cc19ae509ded35a63878dd53c115674059b31da85c09698824ca6ad3aa137cc13aa91b3b202ef9558cd024da640db7c2aeabb5127835cfe52af09b874a951d2891eb8ac16c2079b049d5dada9b319a24d8b4c891a998c5287326ef401347d928c32e58a5bbba4c9de4eb7191615bb3)) (s 132 (k 5 9 3 5 17 0x266906421b266b376581b77724e66933fce1972d8b26ec9e93f7c82a1b759a6ddab8fda26de3e7915a24a9b131ae897db3858258bc0da82bf24e64924c16eb42ac3970b5b205f080dcdd6f3d59314704eeb49a042166d101d3905b942d108785b65b737a74c120f51a4565a8dd3c286b598d248afd1d3ba1dadca171b22dd65cb0b26db8d966e2f6c8aad68951e598dfbd8a0f5014d86d50948b44993d7e3da62b45693315bf7880a645f22ee37ccd278224d2a76cc938dcdb966c060ad7b524f33539b4866636a9cd3d9b47b94f34db40ebf2ad7f21b34db04cc69b3cee93a6cd36705864d943e581fd64b07f882e05f167cdf3020895cb039281ff4a36c7bab609c9ff586497e3980b82dd40ee59f384f0b2f99297c3e60bba6c98bcf9a8c73a150c43d90650817c0e736447aaaac570342b81b0db281a36278a1c7681ecb11b73c1bc5743378f554db75f13c779d8c9bad93af74035149ba1a788d6b1856db74b8f5aed4f9a24ef2a9c81c460b0799313fa42f6a7cfcba1d56f975fad15080b624e56a73f5a2513b4f96b95c6d898930e225ca474196d9f3956fa0cff186d127d312a6d90e602c2832a382dd4cf9cd96e58f76eb5570db0913b905e15bc7d9e96a287558ad8248f4f14f2cb51b4107c359a0455b2ce699fe3e1b9849f3a282d96a0eb6c9e8614f173d36b2ed3a09914d97c56fb04f0a66b36af90f434d2680c22a6c4fb6a13ef22066461cba7caadf46b70ca12afba7f78a6af4211385b934b7e4402d9b82d13f9d18ba7312615aab8dfbd8904c29c0c4b) (s 142 (s 77 (k 5 8 2 5 14 0x15365b9aa2182d9ae4ae74003753ef5535d153bd500e2b86d7a658d394a516b72e12c9e3d109bd8f6e71564384a72eba54e9e1a8c154e400725a2cb09a47027e30c86786090bc8e64c32073add335c12fd89f64f02ce633842bf95aee4feb6d6a8d98ced7beb7196ba49e0691a160b406ace7255ee6ad63472dd99e59375b0dbbc19a4d28f96d86e8474e41f3f5b6b24037670ad971ae6cbaad3217b578619ad6dcfd6aba106d04ab36a919174d9a4d853a721930ab4566d49dc1815dd6aa7c6bf1c6eaccf335c9834c32ade4e14cf253f56f27f2dd99e588790af76a97db7cbaad321c6aefb6af0e3576201ad743) (k 5 9 3 5 17 0x5ed3aef554eb759f2efa0750c40a85a8705ae3a523813abc54fd377bad3e70c1a6034d36ff8a03a7149ddf40e9c52f6ff2a10d6b72f72f5d68cb62b1a24daa3e3106b8523d970fc6aaa97ae0deebc5a7ccf2aac4cc6ad635d568d29755ae49bf578302ba1b8da04bd316b6179b92e312c5674149ad37db09571a2b3b5a60ab8d14664c26a9e73438be1560254634ceb7dbe4f18adbaea9425ae16c7a358f12eb4c4f86ecc9bb74f5e320348beb5c338c96d866c356b3a6b985acb5af8606ed86cb3f240c642d3cc30377e4850b8043bbbd86432ece18637e6916c632d6a4d520deeb91a0dc0d77f5200d5245683469bb7ba5562ea4b5856dcd3257a2b83acf3e334b3128dcf95439d950f9043e1f96c96ee0dd382b5cf50c5b650406250c9a1aaf1d3996de0e5472da25b2328ce8d9dd6835cf6cd9edcca6d9e6c650ac0946ea14a5e54304f9213aadf2e348f02893282890f807434ee9b0d3ad08727ec5e43b1b0d75a35864d991768edc918534c8de41040a24ca9352c161a43f2cf9b2aa7588b4e9598568b6341be9b2e890f7ccd781dad93890cb1a6d933cd2ade4e24a2cd5c85224a2eacd06a42a68b0033e3686839632bd7270a6e9017c4294d0b4ab34199796ecfeb)) (s 147 (k 5 9 3 5 17 0x66e65696c523e7caecfd44b4e72ad61971aecd56d9f4368bf1964b3c331a6ca1dedb2217425e3aa6c58259719cd85ebaab4d5633ddbc71a2db87817898967554e870e9d04ad32674dcfd556d9643c72349a7c9e711254eac327047cbad16fc572555fa70fba5e158b4cd982e206039c928731261f6868adaa13341ab0c92325ef1fab46f80d4ec9689681502baafd56b8408262b6c53765a37902664b5699b382c1d0642a0ed73bd7b3519a67dcb2c7c892d3995db2d54f98e15793ff3c9c734e981373a3766ab68f2003f1a64b25582497ab3c94eea0199364da56fb0c7b6d6bcd875aa58fbcf56c4dc7037365a355f0cb2eac592866060ef864a54f22afc6a35492da48978214ed46b9d0116fabd1a53d327c40325dcc93f9b819dbc51533248db992d8155d8f250bc96a50e9f56f7b256952075cf5661baaf73750bb7811b78754d7345e96a9d5723a1ddf63324d3697fc3bd94643b9d304bb70aca99659bb258bd8e1c136daeac480fdc56d8eac66bd3a276b4c3480ae1682b5d9755b2d82e2b71a260bd7ab0eba5f3ca861b39a779025fd90a6eabccc0f8b94a739da2529ba12e1c071b558ad1a3b332641d72e0366a9c05d70b4684a54dd99b382c0b) (k 5 8 3 5 14 0x890af0252c95a60c766592583cf9b6d766f5e287c1ad41c7e6cad785752d19e5cf74c167dd569072f00cf06e1394274eacdd99532c82adff215fcb46ecd3924cb26342bd831e85781059f37cdafed7aacdd9bd7232ca70f8e79a44f0069566ece79ca6538bb2bfc883dca5307324e70cd36bad81b51f7b580c94a625c1345b395386f9e811e8a0b95c6fcc5692d2ae27e61b789aa86ace1497eab619fab5683abeb9e40abb655834eeb826025012838cc9e18acd4bb2e16cd90cd6a7031a858221d703693351966eba82ca1ea5f968eab)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x800481000020000000000000000000000, 0x200000000000000000000404007e400000000000000000000000000) :=
  (s 92 (k 5 8 2 5 17 0x7963d6b46b1eb454d4a5282b2d59e71b88d9a7299ad6b11aa555dd3b54da0cf1459bae0c12ddfea06ac01a0455eaf2de8931ace9c5fc982166819a9902c8999dcdf08ed348993ed8704951adabf5faabd282345a836b6c706b4cf1306bce563b8de2cd06a3501d2060327ebac136e617480b01988d6ef0359b9922c480361224eab69ac229c24440c6b2e68904d5ecc41ea9d2a80f6603aac4e52a4d6b100c1676a790669f4c62e66b1088e2d644cb6ee44be355a0c460f72636a80f856b24ade44dab69b97f266b0669911e8f13891a661d3c4b17033264a95e1217ad0939c9176e4b129148044340cd06f8c9447690e3379c897f10341a33b4cb2c0d10220e4689659a8cd34c1a85b2cc47ab6c8825236c0fc7235c45316e081a0c4b) (s 120 (k 5 8 3 5 17 0x18a2de0130abbd0667925bad1be0696536409e7ca5a27c11c799b2ef38789e843e27059da7708f86dcd3279ad879955b77ad4d71995b2cd39e56db5fbfae96245cc19aada1a259f056bf13bda4f9c4dd3a930f9cb97964d312dc669b48b373ab3466b957b2ea6b979ae27e96ab415870ad36bf79cae2504b92d469f10f1cad70e5724875fb2573866699f33980c47536d721f8813c74ec3b4957c50200c877965bc3aa166d5fe556af7e18178db65b2d43f8f84ea9a5ee992af64d1b0d46e5fea25f28f24c9a026f5c31662921abceca06a31da878a64fa2696fdcd6ab304b571fd44fba40d46f4d37d4c935c02e7c99aee046eb799af342dd968d7c361a0f1754a9b2db2d968d0b769bb374bd0c3b251d0dbcd530c966bd55962314811387dd26c8f6690d92c4b4bc551bd1910783) (s 78 (k 5 9 2 5 16 0x1a963f535570ab9ad63e53d76972f97b0220d62c513335f068301ea4b807f19e7c62a13d5727a96e6ca396e753669896fb40e879af4be5b6fb4a393c4cca833f039aa11a30a9ead564d11f801bd68c14af8bc54d681654ed4b9b5f410d6ac400d8e597ab7e81c48462b6ff12fde80ed5e56439da0dd04def7f64e6ed39a4ee2454fd686d501393b4a134e1f133a4998ad06db6af1180c59cab1722032e9ea324cc15285b66b954eeca03b2b7db4d49a7c6ac19e0144654c878a57cab318e54f465b74b87437322fd3e268836afb21490db994de3a50f9a4dcaaa12f6b44836ac344d8ef07c92672376899c3f2d2e604f06a510f22017a5b84f2b07d20a87e5fc4ca804e2989179d0db2fed072c3f4e57b596706c1302f4b35d0fbdf81187a344c6499fac100a6b11b35d8bd649bdd7c3166a3) (s 71 (k 5 8 2 5 13 0x91b05994190da6e0dc36de779a0d8fb50b408993cf0d87b4b34b2a3cad0b41a0b802f2a97280bed644d79dab1e08d6a0f14890e047e7c9bdc2763ed6cac78244bf3b1ddaf584142f8c87b27c55dfef29963f02cd8a58f55b5590ef79a0ef20cd79e0dc6a1e200bd0dbcb3379f100bf2446c315a2f9796d61b8f46e34180b599a0d3ef0441a8cb67d90ac185c9a6cb4b3e836d9b5e20185c71c0d82e0a34ca8a721b756b469a8de268359a5deeb45f019cd609ca3616deacb6b8c4b1670b5af0631eaacdea80b41ad7ca66f0662ccb68d0b9e25af65a0cfc4ac56458e58e05fce0b54d5ed64372b2dbc729e95eaac4643) (s 148 (k 5 9 3 5 17 0x20d99aa736f3405daa9c15c0b1abf113446ca6b487f9dc4703b513e0d56928dfb4f6b4e6ca6cbda07f0cde6a470a4cea72ea7f5a6f5c5023554a0174211a4781f8e6b56b37da6ad39b172a35f4dba4d76b5fe07688ee99ad13b779a55aa30ae96b1e2ae4cafe05d570b1dc6d732bda4cb5ea059bad4ee0b6ab11eaa16d62642cdcf13be26422d3c666e366b62779848178d3688d26a8c2bbac6ba57fbac58134eabc856cafdcc857b62c16eac83a7ab4cbaa9d305b75b139af569e5f99295ffd5899d3b9b97b5317bad3983344af366e16d6bb432a7fadc6a4d6ac0bc74e198e10c8fafcc470447d25f1a244783ba67cf03a57989742711b2b4460c4e6234afe7cd19c2c406e534292869dae64d267342d202ee1872936f54340a438629f8d42ce11e4b11e2dd229a57b56817518842f2bb4ce49bce539a8e728d37d23671946623c5a8457f0662cd33e0c688fb2c4c2b061983b2d5ef074cb1c09f8d94dba32f3859295e3e623dac4b) (k 5 9 3 5 17 0x5a9b58eac518aa801ea50e0c538c81753e56bcc869654030a886a1c400f0605ed6ab9501dc30df9d0d12fcc72685582dc3e69c60b78477f4ddea3b9a23018b3c515525974a2cf6b1c970a6cd3200ae32582e59d9a33362cb3a5c04441363c07190eec1c46abb7b570c04190df182dcbc19a73d9b5928dda57b993d2be2701b828917b906ae6b2db696055d9112ad20e32db55a5b2af77135ea8fdc6ba470feb979135c59916536bbd67c7b5a7341b0463c9539ccda1a51bf6265c9a710659dabe08e4453988c06d366b0ae2b44a264f2ef94c17982da1b34fcedfa21000ff35ff02117d52aa3166498209f928793fc98d590df1f510dc6955cd23b813d738694f103c5bc9f7664892f49fbe0d0198f6ffe45cab31eb43c4d2ef558a54fdcf9a8da6cd7f0999188f065b5ab2fda4a78861d2d7819dae076906fe0f3c046242193f5a857e0d13fd277060970c59c4d2ee24cc05b00d887060250f35c8f06c4fd219dbe0619dbc0090874a4c6af83719a91dd333862cc140e872481d95398ac1c4825815a5fbb126b91c4d2ee24dcf06158d3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x481000020000000000000000000000, 0x200000000000000000000484007e400000000000000000000000000) :=
  (s 116 (s 129 (k 5 8 3 5 15 0x2ac12ead8050028ab4bfe7cdd225a26df79eca55158d0c8fb5f98317928d3b7c038499e9962699456aba60995558c69dacdfd932fcb92cb996d84bab568c32ea8bbaa47957a65c6993e62394957649d73e3f300cdc9fa57cd605dbf6d779cad509e46f3702ca9e8d86cb59bd559c86f9e6b8d1d34decbf10204daa4b7e6ea5ca49d38008931e6cb4f6d8e3e093ead16ba716c981743463b27b1dd90f9a28d77ef032ac142bda826af65434ecbdac06817605b7ab59a3461d5b59643bb518d1da55b881bd63b59bc0aa74d52d62a25a30a9a678a669d7aa808374d53564a2301a56790db60467b4199ed3216df1a0079990e9c7315063502b5e6b5fb8f0199d30cda7399edafd89da8f69d705b75833a66e315f49d76bc9f679116302f2b) (s 133 (k 5 9 3 5 18 0x21335556fd1afd515f8624099aaa952ee0bb591092f335ab56acdea989a931add57b82549824c6817f4ccc89ee612d4665ab565fbc2ebb4b8c5c28f385c6ba862e15b58f049fab0accde8c2e7d9faed25ddf9b2daccd3dafd4bb8f3b1ba8966588d12e99f19ed8ae09dae36d778241a0359ae38ac2bc1a077a8ae45292ef3348b7e60905ba72b42bdac69c0d33178d0f6c96d112658fb44584c868893fb2c322b7dd8c564f41a45893848fe19d70a936e98d7f241be79170beb478fc43cea6bacc91976b69b94e652202057032e63b4976b3c93ef175d06f9714b4458164cf96b9f068f385b54221b55f64cbf2fc6d5fe36cfb44c0f35ad714c33b5a0d1481eb937b3319bd99fcfcb22f46999397317bbed6281cb98ac1c4bc6af8ac2bb497791f78729b8cd2ef59fbd09236272b4dcbb8905634ed64f2234d57498a96e7cd96a3312b182828d353965162b603ce548bb7e8d26fe003025af07a94c9137da450314edf490190d22de97998d46551d759aeea98e48daa785e8935fa807a341b6349844ce816e0dc2e03d1b8d2b) (k 5 9 3 5 18 0x525dc8ab3959adf4917658ad0c917a37da479e40ba481e3559bae26f9e0ceb204234a6c9a491f6411a576658cb25cc1bad568ca4cd170cf71bc788da8187ce540f35f88db479e6f44ea4022a7a33ca2a0daae34bfdd8ed4abe8c56ef5260d53910334a6e361d28e5069176a5c3e624f5be7c53ead46dbff4f648f31cc2db7d8e719dd0138caf3d1b8dae354d32b4ca2817acb25adbf689bdd4593b18a59b81f84c8681e67d8d1117f106b4a6e35c6a117b996b3a481783558bccfc055d2cd7aaea7db675da7484ca44fcbe2cf9b6d3ce331efbb40be9654a4d1b0f069940d16fa4d334e070b429e2854d78bc68143e5d197d9839d0d74a0a3ede65cfd09c0f81431db2dc2e244a197c5a2f150dbafb4a4a561492f142a2f4ca56b5c0295cc47b353287c0e3df834ecbbb45ae144f82eb414d4765ed60340bb8cc817ccaf2b98033f96cade2e792a714cc69737ba64a9b5e99ae60cc2e4a04d2b71e8d76b8d3c86e17b24255bf3f54afa7a9385da52d32e3e6964e15c6bcf7207e0e944eab7cfa513b51539ac734b54823ae0ad5a223561c5da95832699e515afde65b52b9483389b8f46c3327a9d3cf6d2ef332e34af0033a5ccb8c46f7d2dcbcd68d307e0c74223723f3d482dc2f25a7a57d5c32b83c1be45cd324c1a2ee294af55830274b91d71e56a3c6eb55ecc5ee74396652769816ab48839b5b19d764dc6d24abbd2f341afccf9b0e0b))) (s 140 (k 5 9 3 5 20 0x549910f9537dd742b3805045efa40b043ce46c1efcf89a149867b7861cc886a52f701b8382c06af732604de68335f5291b059aa48b39b1b58699bc8965c5abadaceab6a64ebd93364082e469b019af80171c9d190e40bd9a64825ee74494aabcb874c739c5eefc02ec99b18643459aa48b8a2900db6977e28da83320cf75bde60be004c1486c16fc92c86a5f37f016775de0a590d36117148e635faa1d2f51a34948739a64c09fadfae3410948792c8816ae7468ab7e8d024133220e2988d3be369310f5cc656b1663483e182c52395901f8de682a51d664f3746b91ad73c74a3bcc9aaa7e8fc1b0071b6935465b5956c36aeb3c9ae6c79bf7337ee629aad03cde35895265693316eb9c45991699bad83e1d5f7cf7ef2b5cd8683c5166e4a9b5ec8bdcab21a2c928e70580d1afa3e6c7759b5ce4b34d26cbb801b0da6e1da6e70030f878acd8ef25b082ceb4ca1cc897cfb9e1957b9d9a27f170eb9ed67cc927de57c2d72ab79f006d3507a4eb0074d72d366fea3aed4ef95628263346b328379a62d6bbade1740775c24946b651bd063b5e68b331b278b040320b3ad48b9caaf7439d30f56583497c2bdc974b92c58d3787e21618972a97c2c35ee035ce4b77b513316664deb) (s 119 (k 5 9 3 5 19 0x7e783378bc46ed33da472bdf9a8d7ac8894af7a2e7d966e55b7d2916792ee89466f5a0d1ee8764b0fb2cdcab6bbc8f72221dad971226639a255bf364a3791a15cb9f71c8f5c9684dd685f9c8249dd35f846bf24725e2b240f0af00969ba14138c8d7b08ce4b7ac4b15bb492822235f6695391aa8919365d9024f292cd3b4f6b449578cc8eafbe5b0d998cd23e8b1ac7b1d998248fc36ad39aad5e59f79b5d65978a5572a7e6ebf79737ba130979b0e00a5e9382a29c1c9604b5b21b18705de70eab479273daccf0f8b2435a938496509c2cbc7306ab14cb8bccf68502c124ecc1a703f255021da84c4b0e4b75c40104f421730a63b48b41c292973b515939b361faa770531bc73211ad645de59990e53e7ad31ef24483d180dd6c57a1a870540fce2f0260dd385f78246be04b3cfd50645f2d44ad6546da5439f3d6807881e54c878cf3474a19c215330a9f93f3dc95e547ad8631d63fead6af6d5f956f7923991178a54e057399a55debb513ccf1521c0265a48f01198591f62f2e23269957b59f3476f228e3a4aa49b791357937c89449b24a9b33f52511d8d61bce4a0fe5a2107a78edaae41dc5baded33ae39805ce66cb7b02592a332183b5a37ad2b) (s 125 (k 5 8 3 5 16 0x6a454b9cde7b50f25a510d821ede2da699332c311964769ed3268e0abcc311c8cab79bcb52f7278a7347865cd8e4ec78b81c42e03230ee76ac7b2ce6a963bf086b9c7bb021d8e93236af02e3889b3803588c86b02c91e118315b7fdee5e029d6034d983b190d4ac04a6cc2de64e89479f108f53c31ad0603c5c0956af36c76f363875c4804758c74090b84afe0366b4a5af1707dcf56583497e7359a65cb3f8b5f909c8dd6ee353273a708b7615fb31a2df030ee735c314c12bcd78d9664a35a560cc9447670727b074c04ad06f5f65cb8b701ba901ea40f5fbe27ee2394d9ef367c1833c64f2ee197bc5203c1a0d56c03740889ed4418e2afc4e2c06ea4715ab7833e22ad867ce16ce44027db14c0f69919680f49b2d1cde0f121df112695b33) (s 137 (s 86 (k 5 7 4 5 13 0x1a94ae6cdca66b9bd6d6814906bd42a773be5690453aee9953d5b815855ebb952a500a90c07e34ea2f1501bd6b5d8d95ba74a10d07966939a2ba36a7d601a01a9735ee40ef4ab679da6966bf10b369a35ed709e28563dab84a94658f5ac1990e32072fd94c4b55a5060c62cebc5e90f4364e0cf07c3) (k 5 9 4 5 15 0x7ad656f0656769e1273a4ddf25f1d52415935a524d21a07f9f35d652bd1d640b46054d6486c7ed70c14aef387a1731b746deafad44722d399cdb2e45b9d1cd6d379bdaa13b382d6ad1e04aeb9b3351bb78cd461b0cf0648d1768c89de49abcc8b75e16dafcfde79d5f5af1da6cf6ba4cd24906b8cd6ad2774211643e1d657b90dd1aa85fe34a9bf335a55e48368822c863923fc5e49150acd3bc9a35e6574ca98d0c9cd6a36d57bee48699dadaba482d6ad99a5655a2d71cbd5e94abe9a6d6f21fbde7ccc1719cd9ee818b45cad5e669cdabbca527b8d60b5c6e48b95a65ceb4782d53387b274ed4e6665c29d72e5bf74fcdfeaeb11da7798b7f1107231cb4d7e2901663d9ef14c1939708b1ae1226a61791a44acdb69778c9d0a9a2a5e5e8c3855046ae6b31bcdf0908697bee5988354b9e6af635cf341b65c5ba2d5e0d683d58491eaa6ceb9d5f77395c2b16d5de7d56f22c464364dbe62f74a4d5d5b27acd140c7ee69b88dc64924d51496b8cd0d9e711d34e6459d6eab57922119ede2f07c341b65dc2f739b610699b39d70b5e4ff41b556321a64c6d52397d52d61b6af9a226d5d2552646ad99e8e46d80e60d289580cb6a332929d969a21cf1412e122da2debb60980d06a324be196d4aecc238e48e81c695d6515a9798e4e91b40f8517916fb6abb8c860b817ba0e1c4ebb85e664e132fa594d16e81b6dd0bfe74ceb9adeb)) (k 5 9 5 5 17 0xced3527cc32fcf5661119fd5cf315321e75477b4f51f3dc90dfbca8cb6ae4ca4ab11ee78645a5086643caf7210a65c82f7a27978afde54a445cad3be92a58b3d1b6db7c3c1a5bd96fdfe5b2706f56bcb1e6db2f1ce18a6dff45f07dfc069b2477a84b5a5672e7ea7c2eecb64783026aa7deeace0357b90446b9d7676a3a8932e79949a75c1068472b6fffc29234e92778f2c78392c86d9da8b36ce77adf84c082cb4e0e13676a6b7edbadc498d695e2d3e10d3e29369a35ba56b8645a0d17af3cda779c1769a55e8d46837c5b89bace8d7e566b468d40c2e679fae1ce3c1046db7c805a8d4ac86cb54b5caa8806157e2d2167a72075bcdc5e94688c798ed3af820e56b5e02d2d78323680ae0e6898134795cadd3b5f635eb6625664dc6f34e88a205ba50933e0ada45be56af16d4fcfaa79b4d2e5a7ebc2c5a94bedab48b4a98b73ca5675e8f92052b5af7acbeb6953d3312b71d28032cc99ed058efb91e7a4037a16f88b7c74be9e5ce4bb48b72da7de8be2a4feb29a006b22cc93342b8b2d46b4ad06acf1927bf53342a03bd0d19ff9067d5b2d1a7ef1b5eb566c97bda996852d1e7cf5ade6792a6e3953eee72cca9f790236ae201a97a34c99ef35af16fa395bbfc6ee4af32eb92349a55ed52b6af4ee334b5e54e78cd772a9bdaf7a24b5e2b66b01996accc9d28b7ae5a4af3e596392cc96148de6bd6534cabb9f36a567b582cd42b7c234ed6da68acbf6c94c8f7fa62fe51582ad734ce6daad0d192b43ced4cf826d378603850292dab35a078e16787d7965903ed2d67cc15f6cd72a071e6f59e52b41c53))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x400081000020040000000000000000000, 0x200000000000000000000404047e400000000000000000000000000) :=
  (s 116 (s 132 (k 5 7 2 5 15 0x14b37e16926e540723d2f374230dabc5018ad5bcdae62395a3426e147db55c176bc5006438da07d2618a80d282f12d4e4104782c2cc7f91ae3bd028a4e6abe047ea3185311a11c99fa706bc519e49b9168b49b8d75e11f1b66bba8d72180f78991ae4573d1aebc2380cc683) (k 5 9 3 5 19 0x36da0a48e8766b96a46196397bd1636951ced4ef9a395bf932fabc1b1df4e00a8bc41e4d4639f4b4e001320675604c33a5c4115a565929b85b29d50a4022709c25653d2e87fc7307f4498978956a009c560c54011d15a9c7a741a9467f576b5280fd56340f5b68b9e409b8f4683adb878d28e29f2e1dce8ae78e79b609097325ae3abd429816b3683570a60f5355af351a6783206b575c766a6d629803f78bb5db45dd3800bb67a5da8a40f108913a281785b6658ec6b532a2192dc6f65b69541543d197c9054d15096b50984d15aba108c0783496d56aa07d1269e971b6d322f3325a64d4d192129c471e8d868b5c42a1fa899a2d8573fa8cbae2e6e9aae2e0ffbb3d2c86b574279ad5d0899ea5abc873b0f95dbe1312b9f9519d3ab5e70a4dfe6cd761a0d32e56a0d73435a988f4645d4d0e4e6081c02ed29587742faa850073c1a2fe5c7ea83126bb40e2932c53c92e64314cb714a9361f0c2ec77aa01d875e4c41e32dc3bbc40259f4e5bff242d96695c4d9660f76bb7aaf5b69d19d2e37845ccc6d9d2f2e356e334b17327393084a48bb559338bbe5ce414b0188da98cd72f870da39846244488cdf80732e233c5abc29c30fb95e29c6535ab03a4441d5febc38a601daaea581da1f2bb39ca91965ccb7a45fc4e2fc8be1fb74db300e80769801dc5d87eed8158172394aadafeefb39c0de538ac182673230e0170a1e1ead2be585aeccb9c1663)) (s 131 (k 5 9 3 5 18 0x12d03e1d4baed2ca178e0c998e41bda446ecfccd7eac5bdb74e088996d85d9ded41c8c1a93e5c71766b7171c16164cf4b4ca5f0e57145da85c646bf55dabb489a5644a4eb239b172711363b0fedb0968e6cb29ce4293c18f3059ae87639e6d5d9daa8ef6d4d6a743cbff3c79ae0bd5b861a170def6d721ee32b94c1106a0da93224d2b227aac5dd4198e770ad38c27daab13d506643b5555ce603418e5dd9e260f5194de0ec41b5306afb1aecd49e0d79e2f43ff843cb1eaf381a07e1315a2b50f6b94934fa9c2f701b35dc696c3a5d3d7859a115e26a92bc19e486c1246daef970f5cdb39675fd41e9783549e6809039b21b876a62ec79c5355aaa38f08b32df34b4794c53d3e6bae6cbba5af1c6c3f51cfeab336ba735db25d3849d6a1cfa7379a56437543f61fd25dccbfd6ce537c4e743bdb2389af34b36ce86ecc79aed35b345271f56592cfd31cfacc3f324de86f587f6d8835d9d2b5e1c4e62926f859167b57882c68f75e3572ac536ffb1a4d1eebc22e435db8852f0608f70579f0ee6b57c1b8bb25b81f226af85a4dd56a7c14b3cdd64cc060b034ca874b629c649b9168368b0251b6daa43837b499911ab8c9114624c598a9e5ce230995ca4f26544dcf14d166b88bdfa925363fe5b2c5b68bb561734afdf2d527c471b0e16bb76a41a43b41a1bba9a7971a2ff0a879e5ef26b3437792df6b9223b70e68b656d1385877cc96877a9b97b55f30662cd16dfe947b53855e2ccc8b0feaedfe356162b6abc1a57893b325accc88f39b5169577cf1397af3b23312b027a3) (s 128 (s 91 (k 5 8 2 4 13 0x245bf7f85ba4785be52f77ce2e8a4a23dc675e662b33142db54852ff7ab2cd149b3b3545b7ab7fbd596771b8539ab3f9a4923d4553907b406aa47f962f32220db6e558fe882dc18a708f009e8e96a2857d2dd695ef5499a15ef42dbccf1f342bc8f7eb2cd79a9664a9731cf46c3d5b8bfc24e7e4a9e979a28500ec5ca676d8f2bd5ae725a445caa72b40f738207b9c3ff8bbc29180d7a02ebb0292345708401b16e9138b3929c02c57ac471e577fbb48004f68bfe9895af38503a57982e006c5e2e2b8f2b96663) (k 5 9 3 5 17 0x1753d93191557535ce13509dedc2e1fe547c344795eaf033910b039b8d101ff27ee57b67845ccd2c10528b3e5b2dcc70174941053b6f90405f64cf96f14c36d9c5989345be2668bcf00bf2f16bb1cf2c8502e286a042cc39e6dd219eb6d64ab79ba320dd265698dc61b48b98ff4884d4656ccef6b50396b4cff92e780d395a2798b9d3b8c59c53521b6c6677670c66ab301eae1ec40df17aecf4ba85f81adce6f763cf726616632ae468932c38263fc95331862ca522f17a1ff14e16078e093450bf1707ff16a3d30b91e2554a02ab8a1731ae96c520d73a01e7a9acb9d061ebf6342da3dcab5278b99aaf9455d8ef11e053acb9ceb5555465afc96e3373951160099eaaedb8fa7099ab34cbb09685317b6cc24e084200cb3a4b6281cc96893aa6d4c12148a3178972e43509a50abb3467d96661fdc5fdb1ce8358f85a1159230db80e6d8f2b31d17085115f38314e5715d29cde18179b0ed4cfde4ede3f2f427abd7851468a23e0f995a1cfa68f86e5e767100c6d925544977ffa68e93a7a201e337198f13be097b9568b531971e699fc099a2a0de01cca905c2ae27aa65bcdc62cdeb)) (s 140 (k 5 9 3 5 16 0x17363957966339ae71c988dcae847600d82c79c280dde5538bc4d5092c99700b1499c4690db218e0b2481f6bc36da95b0e09ce4b355ecd126a36cb9125699e16b57f0b270590d4bd14a714f86a5f1463c10b0e8ab4c89086af72095a26514dd305c731ac8fac2960b450fd1bb5b6db2e15b7ca40e47d31c45bd1b65c5366382dd805ced826d352182cd43bbb3166735abc65c904c36b97127eb780775c98738a729358a795e8d2cbd744e8e98739daecfdb058934ad99e285ed509a340ec58b6ff24715238b18f44599598f1daecb65348f1261e47c43b20c8f67b52fc202e2a179176a2cce6a2e02f6da2bf28d81d8bca31bb319a4de068936a11d58f3487a0323d9745998e2992f70ad3a49b1d64af6a695e287da8d7c35ef8d7ff8e435dbb580db2ff1c8ee0c6c36add34b62bbb05996d83ff6dae8a0f364f13c51cd970a64bd0ef64c1b8e52e716784631c8b7c172e95c48396a622cb7eb49fa3bb35b7dcb3350bd98ecc87aa673ae8b25b23708a801c0d1876b4585f14aff15e5647b1e92639ba58fa9e180d2db84e1faec34af1980dc2d79d2fd7c6e29c6d8258f04cb7ca6f474c733924f1b3b3ddb8d9cfe5c3319ad31d0e5707daed7ddbbce238f862cdeb) (s 125 (k 5 8 2 5 16 0x31769cbf27ebc225a0d5223872faa59b04c490a565c21b0e56c40598c596aedc16efac4def0ef79ee03479b9321b95c10998ca690d0ac140ba6f6b659bb301c8d54b80791a07aaeefa6703c9c49c31ae10396744681393b542607d50ef849ce10ee9598e53200f766ccc183347295acdb23803e13938cdd71ced3afc97fad900f700311e252f067894bf12c3766f5e2bb700e903f1e236b04b2540702609de4563cd33fb5abf1657a97678a1cd98e903816e92e714090e410b89598e8b) (s 98 (k 5 8 3 5 13 0x1abc37ca49f0d12b3b50cd2ef20cb34af7cac07091e559e52f66763d0a6f792f84e784cb7ae2689ed7ee0ce13d2dedfef544bd1ae50ba2e93a7721a43b9714b21a05bcd62d391434c0be39e8de11c72016d5ae5d39cc0f8b93c72be1d094f949561c2b8e60545828e633ce652e5e26e902f2e79cf0b91c0d2cd8d55540605a5333a4e17b049d6744b3699672a7180da6f44232c81c0b5563c0b86e9c1bd6c3) (k 5 9 3 5 16 0x14b87b3719a97b57947941e669698e8b4591c2e5020ef34af0a528bb4d2f45c2d99c0d9a597478548e14d63ef8d4de7299a6959cd79ba3c2dab90e31ce52cd9c8969c66789c4ff3a2160d72211fef3723b3351a35d4d0e2aaae13e66c9e1b8b257369af916636d2de699e67abc391b44cc7198dc98e468466ba05bea813fcdd779bccc47248f35daf864315a9447e0f6b9a371b576ae5d26dd76678ddc2731c331a92b89a534cf83424a70a6ae5e464970d5f0d070bcddcba54841a9435c2f3772ea3479cdf098b6aef6b974a9069dee546adc66580fd506a1364a73c3d0680e1b2f4acdc6b8bae01e68e4f19a20d332068cbc0ed9e29b94c588dca4e7eb39be7bdfc94b0f426d58a91c58d37fb98f0052b21cca681eaf1ada6a1da6badaa726843181e46a378f43d18e5d08074e33301a49ddacaaceaed39a15649ca8e69cd10fe957525e6abbdd48c6036ac46b8b20cd2cdac73c730b7af86b3473a6b8bfe261651b81a05925a904d48596a440724d6b9b6cbc5006b3698d5e39c134582ea4d5cb98d6d34cf5f9055fc5c0699dc76a678a69a54f6a39c5ae419d1669aaea5434831655738cd0daa7d30da2ccab35b6386957f95caf76a77fd62d1be7a38e67366b95303ebddb6c126b9168cc2ed52cd2544301a35dca94680f6b6add2734cb15a6bb4c5659440345ae25b88bbdfcdda31bb4c4680f27694c524129935ce65fd351a2cdebb499f1319baf8451af9ed35785d73ed2334e1cd99a56c3)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x400081000420000000000000000000000, 0x200000000000000000000404047e400000040000000000000000000) :=
  (s 91 (k 5 9 3 5 16 0x1bea34fca8ee50b0b0adc0054e15b915c8c4914ca691f4dc1629a1e5bda2a01b489c2dc3e2ba1615aed9be57c9dd6fb50988d36acdc3dd9867493f87a133a0bc968f3151a05f0b42f7542685c2dbae6b3da87dd42dd5bef469b5d98adc91ad14b19a59a16a17fc856858d50cb9d666f728cc50d08f302316428d72a4538ce235acd42e5489b0f42a61469d0d8ba563b2646e8626690bd082301cde49424538da878d1134373dace6b029a67d1150adaee54e35dae5bed0bcd35dd4bf234b1361cd7c92af157b5cb8d75e995edd84b58bc542c93b5a8c86e2e1cc53a142f620d329a53daeee53580d29fa16a59a4c155100db4fa17e5d0d530f118c80297e4589d81a6135e825f9da4b846da6c5799db3bfedb77a4de4b77bb178cee8a982ac5dba354dbfc66e37d2de72a8f0ceaff635b11b7fad37268653d7a70c977cb5d6df73798fcb018161b44e37dbf4a3f1b686d5c36dd722d35ed46dda9a29e81da974ec6bd30adb3bdc4b05ed91e649d9ac63b35546da02ff74362c89e2c2d2afc44df727ea24c2c0912d8dc9b7dc7a6d97ae45f155835b163fd1bc8721087a25f29d827dbe30a7e45be5c6eb374b22e34c580ce680defb58165bd16357e5c5227e4e54834ed6a113426a9b084be7e42013b75d01ab228c36bbad2b) (s 131 (k 5 9 3 5 16 0x46d43e368d6b370703d31b639dd71dc6bf755bec8e78344c0d295348bc5760535dbd2d0c368977c660203167c976e6473447a3e268a5366b896dc7db871ee43579a8dc6b7047a96a4d7167158565344f25bbdd58f4f172b964c76734098292ed76bd3b2619d27c49226d4e32034977197a6aa2b75d1324917ba6a774f171ad5cb312d517c03d8ae7e7fb688d3745eeea69307984ce6bd3458e68c2276b75fed69aeccc9440f18ee230aca98220894b50857a87e560a1e5cd79c8d25b7dcf6a0d49a2d5e783ccc51526bb8639119708ab1ea6813e27a3b1d4d0a8a81a25b4d6027c2d869a15ad0b980d72016247671b4d6d970a1678a5cc96e37f52efbcf4f7054c1a0f56e0fdd50f9017a0d283981e811fe44f760b725b6719e951c60d8665ab14b29bec42e25dd44b15e88f0e034a7a57f2e614874488c6b69b65c0ba28245980d5e60302d16d9cc942240f65c87ac794e0ad063dd0bc084644c93abdd4811044c5459822de1249acfed3406bcccb22baf53754b409d99906d11e8d2b) (s 116 (k 5 9 3 5 15 0x27314f960a4f0f0a8723fa899c3e35d98e5768a4898d293618a48bd2c5229c19110e8911a977c95fd48099ed7a9b2e0c73d6f8a02878bd78a646933419175fd4bc8ba2d13e43170489e0dc6bcc46c1fc95ef8346b9100dad070385f6c532c97353aedeacd6af3d469a9c06d6ebade28c3148add62a44d2b21bacb3eb9315449f44fb5511f424a6777c4d13d998288db4dbae16c120c13d6f93425a6f172929dd6b3448ccd89babe546ad7659dc625be686ad9f1966e391ae5284982c5c696109f2c9d12d4c2f124208f07a94a19ee247bd9ac4f59917639915031eb9049f02ceddea3c8ab343e512c4635ced0be442c78231dc658fb44423ecc84191346dffb1b6889aba33970e87da91bd0490331c2b1e03b77c817964031e3f7f85dde6d9303bcd0391573418cde1a9461909c81d0704050b46062335612b57263a26c9a21ace639a96945cdc7a3) (s 96 (k 5 8 3 5 16 0x6b8342b0c7b5ddc684b515a14e4c07392bd0b48bdd34228e56d1566ce69f2e36e5640068bc58d118dc79348b99f4927dd77a256f1b48182ad9254d1f2727577c1b0e96882f64d77ea9da37e02215ee76f9302d478ba91a0be33c580e890735ea6103e8a029cab29a2467500382e95ebd2f16d40db97b0355492ec3d93455492ee068e6f8b6a6f30da34ec7aa2cc5a4d268ba1370637e112802ea6a17f27d40d16775f9743) (s 121 (k 5 9 3 5 17 0x29bf3713a238a698962afb7c8c603c50f2cb900f845340f341a71415965c9e5c53c54382344cdf6ede75f24030d1823c1afab67f2c0e4351b8a2db8cdfed9365b139138401dfa0e6b022e80c73a63846337512792ef635f94e40f8a72dba1191331cd75973ab182ed7271e800688ca68852c11034c2b15f2ec564ebf5552265902c3691036f130da34c2bac96f44e44c86cf38977966e331aec74b7cb8063eca10ce74ab489cec392e7606352f07435490c5d1ba971d44b46982c11b52f9759ad082e4edec3b1e99ce95990be0d6d360a56ed71c3388d4198fc669d2a76b1191329a20a6b1f04d4318cd3582f6906742b85a3c1a560e2e8c58f34d54b63c160d924ffc1be4fce15629685ae55bc140c83b3a5b37d079a05c68f346914ed5d990c9681f2b7475ddf6d7b8cc6b4488d119133180d0be064b682a5dbc17175db158567b5a904674af06a3) (k 5 9 3 4 16 0x11a0376a81160c4689e8711aa1d96350644f9584160d7988d048b3af86ede4595aae39bf86bb761d0d1eab17cef593acb7b2ac4e54eb02e15498ed4688d011354b1e5c2246689b2e45b5e29374bfeb4718a744f05e0cc7c3545aeb3ebcf2cbb2454876ecd1bad71bcd22e6b79ac30dbfdcce454332cd5809cb84922eb366f6175a564365546c209522302de6916f366fdac860b9c1a58c50bdc98b15f84d312df68f7acab360ecd56e510db58a5aef5364dc7046961989af15db9a4471b4c66bbcb192aa4475c1a743b5a2789a445dbc306c592d30e7c52dd817b44b6334dcc71911b9188a7ad5e074b838db80e8b314ae18e6886d313359cb1ee48a73574c69dadcdb6ee4f140ffc91735c13691739d20ca9ea40b82b0e940fc6e8cfdab4e263431eed460d0ebd55495322d123401bbcc8689daec603919675e6b1f66c163963c128c0b818b1b42fe278a34f145895d0d17dbe3745bad526a1797319a26eb605828930543ab208588912643dfae879bc469882e168e7d28c1aa92eb28dbaf6b618b00bb2625d45ba633464dfbb66f4ac6845c021b0b79b2dd1b608a9a6c1153131a6b377b99165066722b1a28b352834ae8603249254759039264ad8e099d568b355afb4abb52cde4f74b81393e4a9cd4ab62d86d358204ae871cc6b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x400081000020000000000000000000000, 0x200000000000000000000404047e400400040000000000000000000) :=
  (s 98 (s 142 (k 5 9 3 5 17 0xc76e699c81102b9e6ae9719af4df6fb39af16daa00057e91af6fa4b9aa5e5c01d0ce6e77a0e4fd235d2829000b202b428479ce8dd263124d745f64083b8933361a6f37c2b8fb931a7cbdcd08a3cd2b72c2685e97917fca110bdda034484422d8ad03c926b3aefb49bec4070ac0b6adf254636998df9b98d57a7e90ae34f660395a2b728e92a7d3f201d12ad9bcab56769d1ccab6abba739e16c3e1a555b4a7ef9fa655cdf86d11518c29aa7dbb4dca29df377c953d35579910c7e5d0f9479c70924d8af69a578d372e470b3926f34819ae0d86669756e364db03ca9eaaf77ae878ad2276fd2a68fcb871b85e137482faa799a1a578993884a3c8700bc014db9f2b093ca85e849585a34c28f5e47f5ce41284f078b672c49bc9b679f67373034e57124db9385302f1e54664dc943ba2f97d59a9d152a71be90d30a151c6e34868bdddcf1e695b33) (s 62 (k 5 9 3 5 16 0x6dc5a27cb87422e7cb4461c29470e62402c52db878054c94c92b31a1dcb9872de97742e66833020da44ccac6596af6a1cde6893726e5e24b6e06a7035e9f656822f98a6b43bda4ff96653d4496ed68f4dc8a306045358e85873d4d37b1bdcd37fdd3d873b559a973b40f1ca1ced9acb9ea40bfa60e046312745e6512a0399711347d056013cd39b6352500584f2b21a24a6ee4cc89f94e801c76371b2ccc70cd61c81467a7e5cf35877ca161cdf381d6890b2e6c37af26b175a5021bcb878a7e400bdda211dee17816034495663caa53da5340b72cd2d41a05e0f373163a18b3ccdd60bc7bb35b668763dc60e7c0b3261dae17cc98d83d72309a27c5b5ac4e4694d35821395e8a3ea912f8569591379af9a3a88e39cc743626e335501a5b0d5710adcee34998b320e93aeb6e93d605acd0bd68840242dab) (s 72 (k 5 8 2 5 15 0x12b0912f2b9d1d6484433a26f895893c4acd13d7287857632e6a916f4a091331b00bdea47c974cac93048998db22cc86e2e0ffd0d9ab8db0dabc5b95ce8f3449e25981ced2149503b93d58cb9ca95fe59034a36746aca7bf52a346adeacf8a14e47ece54bbd2cb1c8c70eedce06891998ad72c86e173197b670e5f83be530deb04d17ab69618b2922f8c6d590dca0242bd529d8ad966436c614d531aa53b74cb30498e514dd732ce8b72b5a60bb892c603850bcd728a76dddd32ced696ed6177cab1c739ce1cd449b33d55cea8b2ff7cc01ba4e8151cd98247da5431b578ccf2e4e498d527c600f1c3a2eef5c4ec6e343bb519c29b4d30425224ca66b6b7ebd0c8fb35b917352e49db3) (s 92 (k 5 7 3 5 14 0x595a00dd18cf498b5ce05e87d97389eb482f579bbe5c6accc68375a5a44b72da8b6a2749a1301ba5f368b7c66a381bd473779eedec966cd71b754c2f0db9484d06e2a58960c2e26d46f85d83d785bd7b4cad22e17893ca2e4e5ab2da75f2885c3687766edc12cb8d5ecf4b) (k 5 9 3 5 18 0x5b42f75a3de9e1e69a2696e36801ecf537f3c5cf18ea28b166f9a6f61f36dc9b59cc62c1182a6da672c74d8edbae512e30b9cd177c80ca784eb24ed9e0d24c44f600df6513d2f0669a2650b6c2c165328d3350fd3bd3c2e174feca26973919a0fbe5facb344df385f7e19e0b298ad13d0947c2e8c66831a934f56cf0be520ff6729967d9e6d12f6513d2f069b6c4b2db88d86eb95d069467542e0c0af0b71b67926837bbe51125f82fa9be444426f9665812c198584d926f4f46db72cfb3498cd12f6513d2c59873bda4d82f5226e85ea463c3893bdaa79503ba13973a2d266cedeeea596d2279684d36fdf7ccaef7f9e5412ef6d2d7a685ff2f5dcb94d29a85e5312ec795e2da23578a14f44ad415a4f282a14d5ab94c6dc728998dc56a78af5c0d74b536ad27947da146aef529d2794a27ecca7be7e6db1beda3c4db3b962cde9eae97ba3e58f44e16d3e7d8cade9e1723450fb6f8b57857966e2b13be653a69059f0ef90a6ea41d12dfcd24dae40b8b392c1eb0b7a6c962ef4d374a876b6c68105924f06e96a5db342f2992f43f29edde38b996e1fd7c98c596392769c2d73456b5cbbda2544fb729eb72e632459439269b70b7a79b4e8f780dc4b1deb72b67a5833b4ba8d30701f680b3a94abd616f4d09b65a97287d8db31dcd5481361a869b734db2a4db4da11b0180d4563bd64a33ffa08c0372d2c93b71a3bb71f2f5e176cc2b3c9263c80cf247f8485e3cc4a1ea5e133ab676b54f64850f3477252e49e13d35a7aac10fe5ba9a84d4d18213d9cabd431c42533d64008ed0de9ca96df64def4f4f0b91973))))) (s 74 (s 131 (k 5 8 2 5 14 0x5da87108dc18248caf7902de09870533c52e37b1c54a6a93f55e717ce45589b0f0694c124c16e9b4bbe0df204c3ea4598338ca08ae4344be81678047ab45be063d4703cca1ef6a8d9986dd4bd38bd8ba4d622a60ddd589335e9a8c46568962f62570e45e2c83e512a6df6fa588cc7ba4838e5e9a8e524c25c3c6499ea49924d8b09a356252ccf4b41a566963a3719b7b599ea60723254a4132e43394da74e2bc23a8f70a2e7044accb) (s 116 (k 5 8 2 5 13 0x95a291a7a9b1d45a309e6d62e87d894d02daf5816ab3317da0d327ac08453b71e6dafee5e4394b12c18d468419b94a4bd425e9e500b25ca2e7d953c282341a434c6a374b336b19ae1418d50273ca5462029da4d729c643547639276ce158e3982ec91441b45e891b07aada2f414ed068f7609be7a8a77bcd72f5c1ba1379b6b04d46a9052d988d06d1731a0dc97dbdb2098161b4eba242b91a63a169d01999571e998f4c89b695c538f4b) (k 5 9 3 5 19 0x1cb145dbbce57a65cf558e935c715c54c41f2a0b2da9c8c837349d08fd263c2c141be974391c2ce519c1112a3447ca35cc70315b9592981107d00a6bb4cb1c857ca2efaac7c13b563e0bf0ca7baac7a8c73aa1db61a5639d54acb94331a979976321b07fe6cbb0c17326321a2ce862a4721ac3328a63580c54868d62a85d2dcad26a958c085d90be07955b5ce5c06053a1c2492a7c9b7e8926980c2d2f93943cce6e004af053d4892066382f94b6a073b178b85a57190bca907d5ae433a00a7144adafd2e721ba55875ced8be4bced4bf198e6c7ae93185316397a705a242ba5186a3d145a8d13b2646a9738209f520cf0b1501b44ac9ba2db037b1f304c94b982641720827c2e17af997398d2b8a60b05cb80b14c2dd4069e67100c4ad871b72fc117c50d24c166e0d696dc66bde10a696c379a63f0631edb49814c4d890e3d2cc743058c837c2cb692dd763d204c8ad8b21b056cd46f58a6bbc90cfc3eb699e630f22ebd7d2073292b71dedd201bed31c6732c3d5439c34a6192e9e07a5c3f66c214c070e92566382cc6c81234d29ec8ebfb95bd78ad56c65372f0a60fe449e53d74ae86fb58b8520b964874d13f98cc1e97c930e6f9e592795bd351b33))) (s 82 (s 116 (k 5 8 3 5 13 0x5242a695680ea35ae330658cd0a43dab79abb7066b48f7a46ab55c876f118df640bcd665e1746b033bbeb103b1e46365986ba0cf5361d468c4e6b31ba9ab13519ad7be68cf85bccba420338daa3e59a31e16f4d26d3729d8cd66b0395dbe2985cae5364cbd531a249eae176311a62d3b5c04de94b1c2e03137a50d6078ccf2630b1a6298af6b7ff25ff1009a2b13418d769292fc09b6d9bd86d9023032f19a976ccb6cdfa711a0a978bd4bcd73a342fd20cde944db1ac19bf29f6dd7ca9a8ac72f406ea5e0df28019a6aa4dcc3938e06d9954a79629aa7b75ee17a578a39ead4b32c8b) (s 104 (k 5 9 3 5 20 0x166c9ed6e66d8f4ed3bbcc0b1fe93e120d7e358f870bbac5bac991757fb64a9331fa5cea046817caf4a0cd6b8fd41bb12ead92cc46a5e34be210129356623728c5b0ebf4b9c86a524c3fa14a6653879b990a649d422f361b258ee3473b508c72184f6ff31d418e13ae0699eadf440d74e96e95e70a15fcb46c3fcb1c8674c96398c7fb05c8d5691eadc57b215a551c08898641d68f058d655b2749834736e932e538216dfe2a0a66384db785b6dd0b11b249fea5eb2a7626878488c4681088cbfcbad27fa2e07a64593f65249a48f4f4ba5e2e67ba5c76ccc669b6f7349ff734cf7a70b42bce7cbb664590ec62a636cf6ced6937c8ad691f487657ad9c4dd6d6df17cf2dda593ef32452ded9c92ffd043b0d040e989eb1e98176be78d14bb254313b4ea975953c684342dabb9ba7a1d8597b59a36d9a7b3b9bb4a43426d9168c53acd0c6b5c94ffe8cf54d57519ca0eb42b936f0bc489ccae6a80aea4d58a771fbd41484f132cdd8ed9dd603358a01c52bc522b3cac486e9b6e735af34833a2797c2c539cddf99260531a18f038d66fae9e95e006ea20b74eed8a62c46e178973c534bc0c37acb6f0d41e67681562164cf1c5bdfa1ed20cf4b26e91ff23e3cf6829fe52f076b3ad520e1116f4ea4c756ad220f33a2301bacb75190cb6cb7b1b9480400e14403187a331b670e02779046649faf20ae75a159040cc12497fc3877b8eeb51b67eef6342b9513ed12acd3c8ae98d70ae5060c92ea00b31d160e9e0af30499820a9e4cf92c179a16eabb506a306f341be8f157884f342a2b8129340498bdc6f348b32dcb) (k 5 9 3 5 17 0xe1a390be0823a1ac04e0c2501a13c4e2719db7c488b483362d4709139562d1145a733c8077eb9929614c94271350928b903c0d39929e42bd5f2d4714df6bde8b002bac94ff9387b452ac944ed46580898b0192a52868083a0da939fe472fb606c5db08946e5a2d1222c425ded5c255849518d7d9ba74ced2262badab69b45925d6c68ad88e66363b91156d4d1865c506b24b5f440cf549be7906613178973c734b7ad86e358b1838de5b5ebd2e0bf5ccc1c47293a357d3a50d3cdd13f5c0c19a8cc82499c1e28833c832cc668371ab1fd088139bacf691665b978857ca3ad2bb5b81a8f00ab68f8e60674c9d79e16f91a74a124771b4b35aab649913d774967ed9ded2cea108bd26a3f4ba6d9e245e2e5a58cd74db39dab368f7226dba407a5b640117a4de6b9e01d294bb47bb16e9b6724f122c7368316e91e26ee1ec4bb68b79ae5dd70b60f23d5b1cb316b6e9ef59a9149e13630185306d2fcdabda58e14e28941ac468983a53331cfb2335ebe5745ea6328df5903c4e56e5fe5ebdb35498e18b7ac83bea43f3a42d81b53d648c19faba81ea98bc68c5d490bcace6e2479d6e7a239b44008f01a63418b74af18ef16ab8eff7f923db0c29b5743))) (s 62 (k 5 7 4 4 12 0x18911a8742cb6b969dd16f9c0d1a7d2105ea4358e7656a9bf097e87421be720cec62bd21deb45030bc57b002f31baba98cc76bb5ce2c20f9f2f990bce998e10bc89e5d56916905e74d06e4c9668465371351def00658932dae7d875a3e89bd72da21a98a831ebcac16692698ff4863d5b3cb3287411873) (k 5 9 4 5 16 0x5dbf2927bacc98db3db3c5b947a60926fe51e987dd79922d99dc65b39a48e16e5e0cdb9ae6dbda64fe36dba9e39f2f29e17a359394c960fe144c960fe1b580d0988d6eee42b7791049c862e53644f14b4e6c9a2107d545399f28fc8a273b49b59e7693652f49aa96d9a3d38af0bbdaf4bdaf4d27bc9dbe5e2d28d3c918b64031e9c57a5d0cc7b15f066dd2b62ed60f4feb3a04d26ee1f75912c2909385b0b5ef6bde749e213f2ef689f00739af14e02653594d03cab330516f8289e06f1a41bca14de3d13fc2a0d0c665b5e2d338e6b861c9830c9e9e17cb346a07a0835c9ca66bb67a58572922425369d2c2d3e5b3575936c12c4b392873a5a9ccd50195d603d545fad089c1cad3299cd5eea5395a04d61ab176f1f3417e9331da583905febf4b4dc9ce69bfa910999d0334dabdfcfb3996f4f0b0506b17153a76364a13044b94d62f6304399a897b0448043d9be00d615fa85e74066f4f4b4adb2eb45b6a8f79e3d3a18b75550ef4e69ae456b924935f2db74e6b9f3fd6ebec9727eacce6b4566f55e8841d66e75c5b6734aa568b1a6dba078e5bd34ac3b6835cf40d2e5a5e35bee6d92dac7724ad542fa1e6d0a064d62b6568b66395b349a94e7c806ed9a09534df335bd3c2ed68d12a2bd034909adcb76cf1069228c943e926b31b247ba178939bde6d779a6e4d269d7ba6cf081356cd9285e47b3119900c8b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x400000081004020000000000000000000000, 0x200000000000000000000444047e400000000000000000000000000) :=
  (s 116 (k 5 8 4 5 16 0x46d21a2b40b4a2674b56b85c18adf2319926c7c03c940838d414e125cf2dd24df0256db56b9cf5eccc57cf2a10d5aef935e8e1d2c9a0415d2b466182ad8bc29837ae8b0da24064fc2deae207e5597c30eec9feb017201f3b4917a5e63575ae009296d346dd2c0b852e794290756d171585306e33cc9c0652142ad623a1cab12d2b40af03b2443c08d434ed6e562a7e9949375682b71b55e0c54cb8607a5fa4869d732e16f903ca7da5443f063cf14c8abfa6fba57a372c54cb29e68d2cb457db65956241be4e5e6f9e2c78f5fa7eb8ed5266565a301b35f880e43486ff3c52b92c164e853485e2c698f1067b428347dae36d3fdc69e7986ed50b9184fb6a148b7dd8c86e0e46c289cf934c79a3b261e36b80698a52b8da0902e14465c74e0e8769d4a55bfde061b8ceb) (s 136 (k 5 9 3 5 15 0x1734cf2abcc9b866cba15c99f129384ab8543d91abf046aa05e4743be0f2b8669b3e12adf42f3713cf33cae56582a0fc66935a4de784b80c7a4c9fda14d1e16eb4fbb94d293fae8b854b8328bc087697ef1cd71b8b74b8d06a1f6362b0a22dfbcb9e5b8afec5053073cd79b0c562f654ac2884cc64e2eb5e9376ce738afb39192f7a65586d20f9d78db1c52e224717dac9c29d8f69ba12d333cb61c2d32b6dac8d6b6ca1672c6796266c802a14dd756c5797f97c321ea62828c7ece1fc4c78bd28868cad6179b5fe1715a214c69e31e61945b1494190a763dfef47a93cb5665b433090bcd977e56bcdb6e1106a38da54334059f0b9ad0a60cc6e16b8dc361ea866d7f5b5798d30c8535673cce6b0107342fcae32879860a60b0e500a4f0834d16d8d7db81b51c57c5b2d8bfebeac5e14e1d8dccf85fc5aa9585357cb7cc5f7cd466b70bd9dd3e5c36190c1c2f67c08346bc570e583cceb) (s 138 (k 5 8 3 5 13 0x2d1fc466571362b64993349951679fed8a1a40d267f376be9743918ed9e6659214c8dd0cf9956793da6580d6952c7e4340c356473ecca647d7818ee31486e9cdb6b232af66c93a1b33e5aa62d056056d35b68ad0d996fb2de8b18f43f9f974374f818e54c7680dc2fa740c3a5a1853a2db6da7f9984cc3cd05502f54e5639b302b3c85e5c89a04f443c0923663132485f61d5c0edeacb3a878f3167e069ce6e3eaa3cd988f32d36d346324bbe64973454dcb) (s 128 (s 92 (k 5 6 2 5 10 0x8caa47924e32ebe7b55de7598a2e323cd272e76dd1de2ae0ef6adc6dff701de54e3b1b900f72e77264890e9b33) (s 85 (k 5 7 3 5 14 0x15fd5613381552f0fe70a0b71b1a72b67429c9df71bc8ebd73a29de53052a626cb4269f75a0192f43875d198bf42f0e48c460af493a66c795e6dbbd9bf66b6c65c8f4c19d16135c944d1bc7e51e9e8d27fd50399f3fafc1ed84a1e0c27daa9f3579b9827d96d8bc685fb2af736ff55da6b34ef29c0db848bec49f677bd299ab39db47a158fc173) (k 5 9 4 5 20 0x22b2c271bcf10757335e63c450706639da39f25d552294b99b0eb71aca3c72cf6b566a3c3a93b33fdb6bb4f2ad8982e5142f0c09f6e3f27d2f019464188ca3ceb1e664ab0af46877ca908dee8185c21ed32339cc8719065f1f3036c779c21ca95ebcd0bd5b2c31f4634dcab1feaa16f4c89892d698939b0cb2da1dcd85cc192f5e919caef46acd9230170eb21b25d5325c0f6ae167bb90117006cc3545b6fbbfc2441b7ffb3b5309aa5fea6f062b3bfee3cccc2f0ab91b1394d1ed57792ced5a68ca3f26ced30d8247bfd73372c26a31cfe020eae7aa471cd15723d4ca9579370ea4f524df03e1647c351a9e3aa88dc1d6030ae2bb9a479c8f35e766a98a57b31cbc5870cf974cb5cb93642ae192eeff6eb78ee47c65e3b91f06b64bad36ca072ae3dd18d56cf6cd9e5cfb327aaa5b8d8b3e66134af3a75e181ee8f88c11ca448f49da47b232247a59cc30d589329ced75a032e7c91639f190fee2efc51615d2dba0dac4d5824953dae3a5e198c1408b84dd5490f549e6616771be67238ac269e62f2a66313bac4f879b8dc0d2ac9779916ebc3a661f152bcccb2d3adc73425d93f5325c6277435bb4df645b991d52d1171f223b8d8ad97ccd978e74075481333ecb1283be8b318d35af53a9666ea03b512f8fe2bc556bd733eea9b380cb9fa56beb3d2446a18e2ae3275e89878a3cdab0da54b5c79a34ebda78b5a547405e2501f785e6661beb606b8933fd7c354d2901e186e94c62391853))) (k 5 8 3 5 17 0x129061a317c38ce71b69be1ec770659d1cdf1b9c3c86e0f1e8ee6da7639c2ff72a79f0a14ff3278e2d783460342fcef2475b0c8517b93bfc1064fed365d78ee8590d0a7334d91dca889aa88f84e56b09b35b0dab84e07ce874a2e48ef7fb01b85b0e4b865691effe4bfc261cd67cca698663f8356003456e66d6f3221cd60309a4771f93e59d5787a0d389bfd698976cb70b0eef996793123bb012362ea6857e405de1cf1387c8febc0c3fce96fa1aec8da98e2b7ef1668d59b33ecb28d32a19f91d5ae8cc1c0ca367e4064d1e5bfee6d93f9a1cd8e00137ce0457c9e4e578a232a643a5665ef60010a9e8dcb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x400000081000020000000000000000000000, 0x200000000000000000000444047e404000000000000000000000000) :=
  (s 90 (s 131 (k 5 8 2 5 19 0x5344fe057c4f34ca03275ae43e08fc50d95942b65dae86cf32da218f2cce4908358fb4b93b194de19415eab316b5532e8639d1b237ab39f3f4f8fc996479ced603aacda94aa752ee658326b8af15002a4dd6f8c1824ce734781ee6f2c5d1d26b1e3df6a79997e90192b1e434a6b1615a6bb88ac984b35c32aa9f9a2933ab6b16634f56c7fddc9864534466b6cb8d18e2a558b3a20da9dcf827064f3c44ed34cbdaca9877576e26d9939218e6ef660f3448691ccb7c83345f1ea88f32837ad94ca5215a267973dad2b) (s 128 (k 5 9 3 5 16 0x34d8a5abae9774a3d30529b75bfcf01a69575b245456e7e2b85b8ae62b73f0ce16e189b9385b17a7391d2692e3c2f1be7c3d92db7136c9bada134ca508eeb7564e26eeb721b58f5a52d92eb9db1a755a645be1e099af55c781732b72b80099af1377415b932553fc6eae1621c9ba8e54b5af242723a2e94e953231c8d709eaaabdae5e47cce7399f254a0bcd9c5bedaaf0b09a6c65feeb44274972694994c8d6b991dced929499166b58588c73548aa5d32759558dd6a1026b9391b8fb68b720446da4088634ca170afbe5339f2d69d8c86a53fb8e4ab5a0d735a65942f5a91bed5242e2b77988e4ec7c30194d25b8f8d72015f37435b9a0af157bd4de0633ab1fe6e3e54b596d1cfd9d684e35d0bcd48ec4c142f5aed7f1344b85e4df8979807260904d7313f1033d4c66535c574943af7a5b9fa179a31ee50e0c21b835a2ff3a08ce8c92bd572e8445b3cd68a23714b73f84cd7b4c26cdf17e3b41a635b54bcd219330ba5f1f96f5e2f46224d8cd466cd20cc849c0121cfa4122c634ca6a1795e074e79218812841c42481a6493aef472456b5eaca4cfa90ee83323a695c2cdff7a519e63bf2e2eb5a29a75d09c8f2d99c25a68739024a24a1d2a9970963c63711b7a48712874e44572990b586741bdb2bbeed815de8a46a5a2da4971d733c47f5e59f3) (k 5 8 4 5 14 0xfc9adf29afc544f3723a9cc8603dbf1a3e14bc86f582c91ab97bde88c064715b49f3eb1e68d4b65af577d2659ef562e8364953460315302dc3349b3cc6d7d403b4b8e79e27c52e73e7d508d4188d722031fa977c4f961cb21190d9e3d196075cbd38c8669b4da6b9b9311ab9f2e9691e7988cd3ea43d8a5f6b41ae4d36ff1a6d6f480c7391e11e78f4e334cf1924345bc56347ad59d1735a0d9be88b68864fa9970b44735cf379b2b3ccebf337c5f89d2289590deb75a0cf26f8a5172a2701bcd7ad578f347cd4b61be76f52dc91c69e4f5da7d54bb9a0a1dd4b4266b5eff4ad11d4b72603b1eb1f0b3cd00353fca4b11aa527a24e65360f47edf8b85c42291dd68bcb1089940f0bf5fee4792deb4ac46bad4ee0bd76069a2ad6eb7efe1014bf23e7e3))) (s 82 (s 116 (k 5 9 2 5 17 0x1b343c5f116eadd7b5cabf3655e6390dae7d8d4a73515c53146bcd3f3e55e60ee46894e6b6b1adb3e0b6a0f1158e6696bc1a2d1095e06a568b4699e619ac68fcc33b5b9e65a4d728686aa741af892cbdbb650e65e09b615b2d6d50e5c6df6e8aa4f0056397211b45dd31a7136ebdbede95c0e56a5e678382d303a2f1622ed1ae2968d6d85ac0dee62979d0cc6299bc7947f895f1e592a6606dfe3f9b14bace5a57a34530fb6cf51c739419b2d1aea12bd520f14f3fcdc68d3c2e8718e34aaef5422be2c3234c232629868079e2d56562a57fe7e796d4afab052b8e50f422bc5a117a17d4e33af86bf0334495e07ab518e667c1cc026f83771ee6cf61e047438dbc43c152da94f2a87a9ea70c33af5317b173c99eb4bce32a91a4a7e98be06659b5cf93f4e013072329e86da6e53ab83453db1f3129f0d4afab14e97ea4e53f5b85d47498ac6bb2689b4d67f461e293f5e93f5c69d8d26ea359a95e038f00861e319b2af75231342d0777d26e87b8d4af8355bf5d40d6626b15a3ebff63657e9a0fc32f55f206cd622b9c2fd795bacfc1acdf45c0519ede6f37b0df36537f8ea01e8d4b) (s 131 (k 5 8 3 5 13 0x66edefc3ce1f537086be5526c5e6758bc936dbb7fad9d3215b1724ca609ae772124a35833f56afc34d32ee370afdc1b8b78181a699600ab657ad3fd387ed6a34c8a628d673eed37c228b7f1b59e679a7324b2b1383e550f558bd80664b47c48e2c7ad46090bd8837b5f691a32dd5ef06735c572ae376b45b348e0c3f2ba188d53aae1ef5432db35c572ba9322ac46bd28c69ad64b75d81bd5758021e90a91c68f24732f181a01a128823e9456f58e48f77994a990d74349bec503dad2b) (s 104 (k 5 8 2 5 18 0x1a99e227b96d314301b243dda1a92e5eba2dd4ed6a56cfefb180c6fa29f06f47202b472db1790e5996dfbc79637ac36d8f2a3cf2dfa11fba210110cd54b924c3f7ff1541ccd86a59f375be42be1ccd0c79aac2f973de85290d933deebb6a0cae6014bd1b0dab84d80e62a443a8fbd801781d33ae547a5c42d769f4d1e796fb5202a09f71c35a43047b9a586a5a178b09938e75e9d0f15eb067459aab156c9caf3e38dcc9337ac00b312a565176955a55a5187d58295eb11667368b31d0f135d3e874a27d8ef8752d866aace79e26aa3dac46a9ed2a40ce95abeadb188e95ab21dd7614a37696a7f5df694611a35c06a97acfd295da4f2d4d96a9faced295d9ed4767d53f6bebda5a9434a56767dea53febda546c38da628ef376b01a0c6b) (s 128 (k 5 9 3 5 17 0x8c96dc3d42f345875799aef9962c1bf8842bf960635b890a6c5fe76bca11c8c469664e0cd4e49c973bf23abda17de2dc5bcc71d59ae17eb6e9109ed68364c9eeb6fea4cdf087b622b6beac2fc611d4aa1bb7c38ffb5dd58d6d154e77cc634ebc976bbae942be55f1e9a8e76e5e3926ff37918331cc0dbf284745eac9de849da5735cc549369be5d6811d4a9270376a8bc2cd6cffce55510c5899b5fb8cab8ca664657b0d548f79df25bb7cb53a58cb53d6557141ad144aba2857377f9755e51d6d5c2bcf4b8519ad26fc9dd295e4e179c2c5eef7a5c3d3c2aa60cd18bd2bc96aabaad75b5da354f2b11aadbafd9e1bf0aabdf3c7b985f3d7985775cadab7ada689fc0acb371be2e698ee699d699aa17b2a4966be2d371af4cabfc9ada27f58bf50293a2dd6a0b4e1fe384bad4eeb4c472359a47167df630cbe42be52d3b7e987a0f778a78b4cab6ad499594a768a1f99de569fc3ce1779b9da13b3e928562378baa518649bf80def30873c11a2de3d4b1afd3d4e354b3e9c7cf17a4d4eeac5f29936ffaadab04d8c3d6859f1a6aab31cb8c467580e9581d11f5a88fad5fce42a8172cc66877f8f9e0d6793cbadc8d896c97b691efc350fed0b39a6785f1c6693dcd5883faf369cd08d9cd71e6507f9f390d808ff6824dd08dd56a94a7db5a96de798a40e90666c36dbfff9853bc8c68aec70a47af688c1f1da9861a667eab154a7e5c242be300d96cc63b65abbb5556a59f3) (k 5 8 3 5 14 0x19a9c3e4f771be48b4434deb84fb9e50b9e4f9c96a1b6ad760340352cd6bdea4ab6eb880a29496fb5ef5209a6c7dafcf69eb0b44a868f7a900d09e23795292e469ea47a2d174cd62f5262deb5188d2bc37b85d4057f2a2c55ab4e6db76f7e3d1cdfbc0fdbc4fa9de79a28e4868183d609028d853b49462cee37e27be2b55a37a1cc869d8c16015ea846997e5bad0ae6c03b1c694b3e7e345d069a3d16acf36dc06c3f07923d12a606d9c8654c31ce260789aa6c7b248f457cfc6f58d77d6eb7adad2b))))) (s 86 (s 120 (k 5 8 3 5 14 0xcb99470b72584d36f823da20dcf2bb70ad3033d27159e46b7cd623c88c14f2231614ec17cbb669b70e0e937cdd3066fce4e291dbb5c8f14e872e178cd9d4dc2aeed5e7edafcaaebcbbe862bf4dceab95b4429f175e2be70b7e73cfd5568456fc9ad948f14057278ba4c331cb2f91e8ae9aedccd82b2916f19c9cd245dc666cf526bc38115fc4f347abd6b1fd6b1ee98afd60d2f85a2d31c8e6b5003) (s 85 (k 5 8 2 5 15 0x8d03a85af3b4af02c12a5cc694625fb4d22f20ebbd655ad711d2dd1ef51535e9e8acfeb7ce3c53ceafb3ddf9b0c103f2bede35d03d19e217d4c3e1b8d5afc2568ba5a8537f04a4f38a62ba711bc7e5791f420eb6e72b78f0075e96870ebc88ad06a12d0d3454c916e2c148b00ca7b75bf3298cdd6657f5bc73a01917c5ba35f7e79b67975817b9221d731afcc2684d30d9e76bbac47698541ca713c355b35d53934c88feba1da7efaa84a0e140057619942a4d7aeb42ad80885fac87e3) (k 5 9 3 5 16 0x1191cbf3d231addc4fbe77e74bc059b9769a2ed295ceb9b016dbc8e3355ca66bdaf146f051673cc7354ddceb258a781541b45f872dfb8ab1fc3f7013cf165bdd8384f6b361d2805952acc6c736ccd3c64b459a436cdfa4cac7d1b972b45b738476e33fc877ead7975d2380cd66b9e7ebb5fcf7366807f9b572e6af777b7d48f7b5f0bcf3cc27b5aae976ee7586d3a5528ee99530499d96afebcccd1cc683bcb0c6f94d24c60ca3a1f9678c3c19e64210ae03a6f4a3c6df1996aaabc7a3b5779a3b07a073a21a167096ef43679c40c3650cebd1a9b40bce1e51486caa7e2deb053aea7c6e31f8c833a1d276fe53ade999a6da2948b3fdaa4c2fa1a21cd7158a5cff1443b5993cd17c6d66973ed59875d13734db096efb545c243064d6134e954a32a7630db471fe91f9b94d3aed442c468b7126099e3884756a430e7c375b6b40bc5a6398b4459bad160936666358f8bdefa1b6949ad4fa8073cc2694dca73cdad29ba9d79dac1b875c567987331a24e6b4dba081d429d0b2d243e1995a5b93584d1a4ac574391ad649f3aada1e57659e6eac7ca92f6c98bba119d309b472137be50fcb3c4e64bd43d8da9da4060419cae93681d3dafebe509bb5e2504de0ed795c0b49b24afd4721ca75caed6530ce579e6236af138ac59265b88c548428b6b2feba38af2b021f5f8cd98a40fb4d4bd6fce109059a784fdf66807af1482d3f184d9da8a74e2b84e676dbcf349924e980cf23ffc5c66fce86635569d1eb55a74a1aaddadb9a6d4503d0ceb91853))) (k 5 9 3 5 20 0x4cd3a6945f6bb4e6fc5dae35d098ad23cab1d79b2dbfc818c067575d1af77806541ab58d189938982f0174d468369516e9ee48b68b91b5ae45d8bc8ea301cd7b5badf241a55d8f92e72e78ad73b09e78a54f221cd6fceb692fd9bb298d25dc5e4d0ae8b8503c938e3c445875b56836564be8dca333dae74c576bdd66c946da688727b34b3775b8df644d2dfa9f820d2cca73ac8b723703f45df3653ceab4da82ac06b5f6d72fb9667b5d964e57c9114c3337e6635aa88c6b33e2e1656c92b6b56c4f13a59f0aef3ae5cb32d6619f3e5b4d69ac5e0655b6d5147951d775aad83bf7277f03a753709cbaa4b3775b6d93b51e7cb14a9d6b22d9500c69d0e942f30de771ae5dde8a9e6f01a2ddafeaa99ce2ed525fbdc95674d52d7b9116c0709602346b1e3aa9ceb848d301e0a6ab8a54675dbed1468f69d634eeba1a5719e209aac515b5fbb4d1175d0d56c3d577a5734c3a2c36ddec755ac26b8c96752aef9275ca1b26fbdde200946d5a9629f9abcd93c7c5557dad0e3378f2bec8c00a48f748ff85d0815d25a879bed31a0f734b71b7da57a3a2c73af3611e331c8aba4ed77a9b2615bcdb2d0ff935b54c56b1c7988fe6b8ea51e2ccdbbe2bcdef043b01a7c5ce47917ee4a989d29ab3aff36bdb7dd1f0ba761d90aa9370191a15206196a4220dcb650bc8ba111745301d6ba503d974a37aad9f6629b69aa7131f98ea9e90d3c4537b2ab8aed3bbd2ba18aa1f45d78da79418315c8d5221296b14cb0c7352178fb2439ed61fd74b7d6e13caed3343c479575a96dceaf))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x40000081000020000000000000000000000, 0x200000000000000000040444047e400000000000000000000000000) :=
  (s 94 (s 120 (k 5 8 4 4 16 0x5956e6b3df13b35f89a36192d7271f5b6bfe5378b11a891a92cc63a1ce45be4d61e50a8a89e44be0b369ae31360df6e5719baf89ee491b89b06440270a05a7c16b1791361bb391a6c91a24c5bb6d93c585ce469b2c30fe6c8d12c0b92d9c8feca885e0d06097711278cf706eb818784658cf7449f1b749015187e37ccab1f020eb68550d2659395b5d97009a8dcb0556f943a3e1488ea4ffd0c7c54004cb99a4460a3c3db433e0b372dab) (s 85 (k 5 8 2 5 14 0xb74c7fa78108d041d697142042c54cbda24ed1fc72f2d93e5a26eb68782e723686d6034788d68ef4e54094782e6559f3c530820fb563c8d42fb5f8f540a86ccc54598a0592de0c721c23c39bc3f27e6159855b0e87037c60b4795c2e478f9e2c7400a4316213dadab657612dd18cdf3b519f9586cb7cf14e7227f90479444f549fe5f89be842c567b8276b7652892862ce8b) (s 71 (k 5 9 3 5 18 0x3c8a5ce65359cd60ecf170e34d932cc72453b0b1dd99a3a5538d66187ab7dd59a75e18719971385b6e0d7055ea4afe2d87bce868b5d6b9366598ad9e32ddac46c3f18a64ff5be0171a68b093ee24b4e96973e9a98e646492dfdf321a04858d32a3361c2e2b5daf510346995009ca9e546f3952a72cf6bb55af8900cc51e564b6cbbed02b7ffad932bd92f48762321b2917152ded300f723b3f1a3e48abb7f1a3655278351a27766676b938dc6ba198cb7be76a52e2a4311b0eed63f8c1eed138d7437618f7996f54b88f39abb38ae8bd481e8ab6b6d81a04dcb91bc402e5401d12b146fb6abf5491b6ed7a1d931fe0eb2603a2f1b6d6dbbce1c3c561b45354de63465b34a249dad565d351b6ef31a00d998aeed1af06adc3c574598d1698e2e0b349ad349b1192597335acc7db7f9c00db2a5e8b1daa5fc78309b21192340f05d2da2d87cb70e6b4698701966cba039233383cc6f921b34f8b524424f50d74c8278f84d6d66483) (k 5 9 4 5 17 0x4d2494ed94a7f1962118964036d1ddbf82ac83b99bade05147f1ca237c7346aa301e28b2398d66b8b57de2cc8c50c856d01058260f41a25078d999ab1e14cacf3561d0f164a480bb590cd459f869a836ae469b00fb794df3c101cab078cd19f14157d00a382db6ad75027b8d62fc6ccc540e734a9d984d9ae464b58e0a5443164658f7621fc6d5c56e35b68130f4fea3bf6263d0d508c02743455c9b6d9a61fca8077c81b35c4b166e583a16698fc653752c7a2d46def7c3b7a26c0078b94cce0bf553a1e89d2f28f3a71a61d274fc74ff67135f285d173668c16689266f903cb9a7930c6654335a3ff3472ad17c3974377ba268999a8f94d6899b007b590d02aae4b40a8fb45590de3fc51c85974d6a980f16398d74ac723924598adc60db54c7235dd1731c92d91dd017b5e1cb0db04db6e36de63c6ccd17d569b790fc022ce9598c330d58d3158a51e8ae5cd7e5ae462a2e19d1573f13659fde09f54c06034db9677fbe3276ad373ea9bb3b2ebb1cf45aaf658870535b67166f636cb3970580d1bc068ded590f16b2b9096ecaafc545e128e2b0ac97b65d1366cb4cb41ae42c2083e2952a0db2769ae4dcb3e3b39583ca8c7894d660d10d46d92029dbc829382453ef204683c6b37d6f1c8ebb459f802cf8d58ed2ceff73cad3467ab304b05a96b9b1c980e95a9d9cd22cdda946c4d1821516ee78968ed7c0e8b7de6e7bb305a82bb55d688c219675cf40220bf049dac07ebea036611e094615953)))) (s 86 (s 82 (k 5 9 3 5 15 0xca420913718d9e3434598aa02192bb3c6d462a988d2bf8b957619167c96e1c087f6f592d9e7db519ad28d360bfd1b129758ff645131c36c17b7eb739af94d9a16ca59f12e5366e3442cd41cd635b666831f65651a76ce78ede66eb26bc1a355cc3e9b5eb466b32ec61358187de9dbb4d75ad7b4d41a17358e48e2c32fcb11ae076a8c8f37b6d03c700bc244b078a8fc681cc7091211bb20bb54e190cd4390561cd2af6b49b47953d18fc60344ed5279e6cf1ffe46daed32b87d27cbd096f237a0c743dda0ed78c8727ca79dff704df3dd93e375b91f35aaebcd1d0cabe50cedd643f04f345b25e559a3a3e2d047365b5d2e138307c9cc65b5dd26cfe4db42eea8b61853bce267677136c93d392a2f872ef301078cc63fbb7432689f5b6609c2d1e0186299225926dced9c2428d9366259e5f260596cdd225bd67903c07ac939af33ea4b50bc1dcd21fdb4d618cc0f453cd4b) (s 100 (k 5 8 2 5 14 0x3ca1e1c25a23fa238e7ea0bf5bc9ea9a5539e710b314b8e283f06892cda0b6d1e084629c6e5985baad1dc85be8feba1ae7d14f0b3acc82f07690dbdcca689e3faa4b44f1fd5b58d3a1a2dc4fa38a78a0b8aec6095e766a4af5872f12d48780d060732dae7bb047f443f520276cc9fb450c0c0094dbeda15ee9363c1c1654f1a48d6334e9218707bac842a19ac1e6951ea68f0107b0f976bfae925901bd5299cf249fb3e0b6b34b0e86230a6f9003b62992da169b48b37a6acfb22dfb68b24846bb6e360dcbd4a0f06ced767148da8c9aee5bad01b0d4b) (s 88 (k 5 8 3 4 16 0x33e7518cf20b850af634496355426a3a6eb512ea8323e907709893c6a249a0df3bdf6474d36a9c95ef82fc717f58c74f384eca4b8ad4491ed121bbc2f65c5817b5a2a24375d72af039a6a958231b6d4efe56255a8d4c9ba3d6256474c7fa54e2f6b11c66cf2113671ac38e9d2f292ae74f1a0d3a0710685865f263f165f748d2cf3a7f5ead31ca785f1ca506eb31cf05a6ebadbce85cf1e9817ea95c470a0421ab1532d95d29482c548e55e66ff293ef6da05c73e2d8793dfbc8f3c25e0246b3ced9c4d46534eb7886b4da346457b2a7e4d983f052e29a2414ab7209a1c22e8569e1f97690e464142f8763078e64a5d10b3) (k 5 9 4 5 17 0x4da93526b970329a9ce1a0db1890171feebc5b1e29134092a4bb01b45c587047e58aba48f44c5b563459d749526b060d0ad01ca5a8268d612302cc16344cb6f302ca025e5ea429c9347f2acf1b6dd2a1cd0b2084a00d7165944c9f0ac4e48ac39891721dc48f9f2e2982b321294fc80b455212e8be58b37a74b4b8cebff67d6e20c9b92e96841952edca3d118f1c2e610ee9f1ded3c95edc8b214c6847eac5ed62a15e56d94cb38731260e66f945394ca62b0545e115f962cce9bd769b274b56390e59df6bde3ddfbc4839f96146a9268351314166d30024d609467038b75a5a23d7d639c5316fd63a1f4cba654cd40f44a5cad8d994039ae449e4d8a04de01402c58d5bd3150ae8d8e541469d80e62441b0ba4f6b8f11af5f9674e79e4dda52e9ea995249cb3ce0a521bf6ab2f9d2cbae93a654cb365f44827b984d419d37ae26d298d2bd95781eed84e9614cc8c6237db2487a26eedb64815d4a87cb4567e4a1d4b72ed3690af610e207f66b340c6da2595382d12679e709467015b03f1e0d938c2a79d26dc6b6e250582d9dcba125c9428d53356bf9306c474f6b01aca55ea5ebe16e932c4fe92cb1d34b25b47f6508e5e33442ba97640bcbd1d2903a66dc38e40b7a60f9e09488033ecd9f65f757a1d306e95cbd3fac4b4db8c528284b9735953b2e877b2d4910af655ed6c73b75365853c54bf2b56ae79b0c96cd1e6c60a974a8be7a9593a23d745ab0573f869578ce528b789a2f96a5a3aa64a4b418f4c15ab9e60a6489f2d49eb16723)))) (s 98 (s 82 (k 5 8 3 5 15 0x62bd71243c1a18359becb6017ca853981b242969813ad24d6d36697432ae47f90abfee3873230df314b6db3345b297c3817d609d4bd3faeada6c4d42c0b0013b1b29b333435a21400291b9799b6324082dda1ae6878a67f97aeb4d668581357db617050c0ab696ea381053adb47f2dd6b1f6c0af3227a2d125a6eb586a5d163ddb385293135654c724df6d11192c7bb919e915e160f9dca8f93e540ff7d10a8c7a5bd6298220d953e899a71b50caea7ae682d371b670fe92eb4c05df26352ed9c9395b48d7b6785b73) (k 5 9 3 5 16 0x9b40f063d08baf4c5ca12237b5ca12297dcd8b41b07f71b344ffbe96b903dbb94da3db9caddda89b7a5f6736d1e4209e9e17c5be4ce27e5fbe06b7339a8c43c4b82cacd7283b892db9643b8918bc1d4da9b858b76ebae62a8985e97f762f2fe503e89a798c2ba5b4df978f5b48f72b448abdda163dd460322f927ce1eb9927958f744f8be4849e0de9bd659063af170a293d5132db15a251315877164ad9d4b2b926f5dd5efc55651645d63b3775522014a2c39c4d13a176ac48c5cf3adaf5f4b13b67ba7affb48b3a8d05ba93d3c2c8bba5e24b6890b319b67c1c9372f5652a7850b75c857d7ab9416ff56312ef823141ba130745ae705b276e17a4f5b5365458622949734bd51f7b45245b72f4b02cd9badfef2463df3fdd8f92c93a449d214c0726ce3366b226a1f63aeb316950e885fb0bc5ec654a5be5e8f2bfda449219e4bd8cbc7652ae45f5a6c5816eb6160beb358bc04e70bc67f77c9a454298d30baa73b6d7b9c115362ea6c97b3964fa5014402eab9b3f9e96c3e5b79aa50e6826ecd2a68b8ced3bcc316715b62eb2d759a65b13926c58f74d335fcc9324f4b16723)) (s 82 (s 116 (k 5 7 3 5 11 0xd261554fc1ad1131832be4f70029f035c9e5724db5c876fb9809af924752758bf0ee59968b27a9e8c10d752e2d16cea4f5da8eeea0650d49832d142540a80d3b1b660f344dd83cd013ca306ae465a9724ed99e68bbd1e6d3641d64a13ca233a49e72918f5dd3456a4e643de202fb48ba2c6ab611371fa1c588d7ac69db355f3f9713f04e2d16cfe544c43a0dd1bbd6f4f0b) (s 104 (k 5 7 3 5 12 0x89ac5a58a4334df287e371361f3dd7324eb6e13d784c134bb180e332193f5c104691ccb51b07c26860cda6a0debccd9d4a4b92649a554dd6e88ffa451bed16ea483a5b38b75232dcb9daea35e2a09c25591f9314a5f26e3479d0d49d6816eb680330f4678c5e930dab3511aacf0699ea1cb16e6b47dab2c46e9ff98eec5b0e17698f7daf4c86a354088eef505ecd4639a0c6b) (s 128 (k 5 8 4 5 16 0xccc642bf2c553f89db74630a66bdc1388df19658b170fd5d2ebff7963f7311981dbe32add69b30fbe5172374e64925589c2feb120678962791a85311bd6399232c8e76a700a0f159ed92e8b58696a5d4d657ac2b72e36e06c3ff2e46ded214c19de5283364be670f23d8328b2de89f25f4b80d473b42bf8d5473f588ec71b40f87f250b4f5dad9d2c73670a616f4d72d94a7134b7e14d8b0662fd74c93bcfa5a9a305ff2417ec93d9e9639b5a14d8b11c285f644012c45281c6d33e1e14fc71b5d428947a64a1492ec5a8c6b24a1e043b4c6d36d565855f22ae898614dab) (k 5 9 3 5 17 0x1e40e9c63e32471a617f91a45449eb52d1838149c933df462ed20c7690ec9d6e149013898c3e14a4c5a106b34dd70aeb932ec603d4d9102562d083342ba1f4f92dd247c2deb75fc988a8188dc3ff3a5258575a9e5a40669e84f192baec5f8d63e489cc29d16f975b47953518f4e30d26ed6d5f8c7ba15f2876e9701de7ef252dc15cd835937cb6bd3c2e7680926e984927eea8b857a3f55eb92fb235045a09c95f2d40a7e301b166a15fca294685616490af224bfc82e3f51180f544e4924ec136b8934b92c97d68bc84633419e16f5896caf5ed8c5ef849d2783015fca8b4e705eaef1b6bd0d3d50aef26437b069a35d4bd9e97ab67527a7ab0166a1ed78aa538088b0cb8a22f852c0769822295ccac769aa0d3baee37a229725b17ebebdcf335b7b9eed02f7bbccb162a9f055fb92f33858335cfa6a927a9f03cc9b341a2c236a9f27c0fc7b4b91db852c81e654f206cccb12c768e7c73b54ed98cd22a868052e499374c9ab0b4e6e5a8dc0c05ea90792c52f20d97f1c50065435b54edba63e49094a7130b69a559e7e92883fccd72601372ef29482f13b7e86a597557f51b6fb19e98d13c7f8c29f92905516a3)))) (k 5 8 4 5 16 0xbdba51b7cfd5921a6b9e3c97c60cc2c9be5b602504fa4a139ab66094d966ca8762e24e57cb09be41c1660bec5a60f36837cade9eedb6e3b76b4b3a6f5b2e6d7a6973cc56ced927846b7b94345b9979941c4d066e5a4d73ca93c61eaed12edf94f58e76496df48a9b7325921db8364d5761be6cfe5b5f8c76e1fa5a9c3f49eb9e50e479b6576f7be432f1752ee16d7bf2996d8ade9e1633684d0ad20ddde88f4f4b0ad0689e030f923e5484f424539dbe37f3a525ed097e34cad9a484dcbb4d254868fb6d9ae4ce41f7a78588d0a1a69743367a930f9d02846a281c498d6894af45b3046bedc1cedb3d4dd3d170b0ac49bafe42b0e794cb87a96f594d3af39949d70a4e734c121c1003ddaf52596d0e026049cd654d8b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x81004020000000000000000000000, 0x200000000000000000044444047e400000000000000000000000000) :=
  (s 136 (s 150 (k 5 9 3 4 16 0x31a15b91265c83f1307b2b9765d8949f79641f5472008ae7ad0f341b67af52f844354b89674dca2d950f6449f60f760e44127e45c82cb307f5674298391094881cfc8b90790d83f459729664b20f71e134ad54550e0b652bf22670a15c4fe0e3a1e38743f8c954b884db67c1d178366f0499f51d725c36adce839f89c48565cc3c17cbca57f54166b64acb3ae1c39d5163b74795aa744ad3bd49b2dc7e8ea565aa49be2ddd46139552e141a7e2721481d17ca83cda2587a3dc663e5b1aa4d95c75226c77cabcf961363b8e749a3c157eea2a293c1b268fe0cbd9a74364844a97e26095394a57ca20ebc8f2dc1137dbc473e0d9ae8e638daa5faf1e38f1abc41a970d2c9ee37e54765fbc0a4e5c82c29de7af53f86d139552ea52dd725dcf9e0d96f0c525ddaac60a7b6c7231fed9fcb3ad53792a71152a5c6fbf4e4bab35b6a54f8b21a8b789b8f06435a9abc15ac8d0a6829d16c3) (s 158 (k 5 9 3 5 13 0x1d3f7c1f3c1499366cb1e779b23ad4a8952dc5eeb34ef82c06a934f45be46b90c92e4dc52d36b9773c6d3bd4b59e247a2e89a24d88d335cd17792c9df3cd66b903ab28b7a6e35533cd6744b5c5795b267b80d8145a2d32b23ad36bad3a2e6e9c1af385a3cb8208725e6d46ffcf1ab63729e9a96e7ea9575cf850f5fcb71bd590dd385f281385f29e9b27c8d9527836db870b9036db6de76b1725e8e72436d9ad70db2c2f15b96e7e3c9826c09643a2d114db3cb10c9520edb66b4dcd15149b8f1e9f9e21599d695ee516b173ddd2a482c93fde3b9b1c4f75e67b615c75fd15fafca79a967b5688698eafdf0d751e7c46df125cfebbcf56ebc5c29440123edaadf73acdd781f3f2ceb24dd793badf2c36c9da98f7da5cf59d7f5d5a8a5b8f26bad6adcc8d8b2e1f34610db6877ca52ee7c39675ebc5295af7e91cef3871db6352675d16c3) (k 5 9 4 5 14 0x23225aebe8c563354f0acb36cd562f9e7a935ae5cf1b6b331e6eb47875f2ba89f94e4b07647ba565c44a37c3c8d539b22f46097234c2272b8ca563cd8bb56ee75735b381fda68c5025e0d33cd66b441e7056ce49967fbc90f6c562b657d9a93e7f9828f249d291e8e0545158f7649fca2795bcdc2f2abc1e457839521ac5dccf69d49339ba34b98148f869951d721deabb8fabd52efe5ca9df5b44ba2cc60e71cf7362a8bda1edaafb435a099f89fb32487752fb99ad1ffcd86b5d4d3a338ed5cf73fe30d544f8214b9cd75354baf05597281dc49832e18c4bb8da4b9e67cd36c11ed4adf2e71a377f063356eea9bade0692c66b12c087519a916dc1b8d52824ad18e29d48b9bd38db3505ddd7324d168f0a92b3db4b2de8b07caac5195c56c9a3ab3c2a68b70639da671e4726a5914a106a0d2cf8e7f46db3aa6cb89d6bcb4df7364d378eff368729c54e158176a628bfe6c35ad5269a3f8bbeb732a2b0c6eb74765bbf021e285d56741a34fc8eb92f1239d0ad5e077c1ca6369d797f58166d0af6dcc6c565cd867cf8b))) (s 124 (k 5 9 5 5 19 0x2e666b9716e966f769f36c964398914f62f2b70fcd2ae8998c73ce560465b8c5263f518d06d718fd443c8eced5be76856a5c73ee72b8aa5c57aaadfc76d2ef47b268f6a5672ae3d1900daf4a6f79bbc29792ac931cdab5515aa4f4dd6aba2e54880c53ca814f2963e4eb2e14dbaea5448b9268ab42dd34455833e6c365b22386b54bfd73b6ab4ee75c813cafb6b12159cb9c2d20f91eb5e8eed558f12c4700b2a7b2d53e1d1f558f06e5c96e9d39b0d6a9fb43647363f881b1508b75abb85cd19b1862bc41552e2a4bbc94f62a59c0d53d68e4f0701cb557aec7c0ccc79b4d317902779927d9b5fc9e0b950204d5bcc76368f3244b8fc8671e0668e75e0e19cd8c14382cad96e03545a61c66a7cfb31ce6b167d5eac978d6da77b3069f92d0b30a2a5986331e8b7ead59a299250265cff36794f0ec6dee5e7958ad02fcb15c910d8bd4b860a2f921e78366396d96cf7341a63a40af96e45af09d3ede4ed4cc5c8cd5a62aa71cf69acdb365e46eb319bad5674fb337d2d536670d33f1341b1c20bc2a7136c296e31db1c21bb91661452d33876db256352f237bbd72399d72ab7c24eb0a36d92c198e8b7ca9e0b1590d7ca10b8c5e166b6cf559b369b8089834a3ee492ea8137bbdff789a931c97b90eec5c2e05ae5cd4b31a1dd999f36180d06e9c26da67cd5361f2c937aec93bf18e18d8ecbdc652e7a3a3d10cd5761b5729666b5b4d2e427368e2374e0f94b9e8c66e3701a8cc54a3fe794da5bae5841ba2679bbc38b56329a257a379ac50b724972a5cd867cf8b) (s 128 (k 5 9 3 5 16 0x2d68b730b7e6756f0ac48154a93b2c495ad2cb5c79e30485ba256fcae49ee4f87b7f8b7fedfdb359f3a26a969b6dfeb10ea9c4bc4e94691441e724cb990db3a94e5954bff7d4d13c66591ef6752926c59f0d9b65583cb2e9b10f79b2ee06d1a2655b66978773a25533e0b305c88f534d88306a5396bcc7804f06d9e17cbd1ae7a578204967b578a33ca5edb44edb52bbae03e7aa8b8165c40fb5e6d8f07c956fd473488a2a9ad663aacd64b72e5f92c2c6e5aa5b6b0e8b75aaec76e6536cf6a58f23e7395a1da85aa58016d5b2ff35b2b7339cdc1a63b54b1627ca92cd6fde75434abe02ce19ae2f57dfab8d4414fc9c986ea15cb6ce7903d6baa79b78bc9315c6eabc1aa90e59657b96ae1c16724e47a340e7c8591c73cb7327253e771b35d3b039aa9b180d52c1aba595b1c619f3a5b2562975512d839754db32b2ae5d932c558e566a4cd205e28ab1da759e7721491c10f39265cf15f6b121f16301dff798a78d1cb549ad0ad970e847563a2c932722ed5c24e82bb35ea986495e210052cf99b3dcb33d2fb2a910a28b09a940c6e76b47b72d9a59ab4d2be38c354a305be500d11b8d1183a2d6b12ead753d42265baa699bcd6e78b72c76cc12a9312cde90342f426af168f01635ac6bb1cadb8b2454a8e39d17a5973751a10d52f98a2db9b334ca98c8283ab3ea904f35ca56ea0eb0db63030e8b0c8517169c83dce945287fca6dc6f729434b2d86d59ad943c0890350bba53ca37563b7683cd869373aae140fb398d0618d6a16622f6a376a7d66ce568121057edb8759a05e2e830fa17632e67cf8b) (k 5 9 4 5 19 0x6aead45ae8ca3c8643486db79266b379770a5aed3a67aae6b25d568329ae9c2e23b1ae3b3eae0cef09b5790e0986f36dfb85d2f3afc557b2d57a3e24f2a75b6a85cf47e9822097c955e89906b55eabc2c5324dca5f54f1646543a6cb082f4b44eb6be955fb37482be2eb6a27c553e4d57c2ff28b0da7c59731e78fe74b882be5ba91139ca66a17d5701e06e924772cbe92c3fcda628c17e0e2ba4e949755d6daa6b7f9b2425aa77ceb691c69ee48f378f24b9a67305d5301b2d639dec982ed3b8435e2887c59735192b9ed5679a4d34c4bdb8e5d5324d5773cd99e772c7a3db815d6d367a78ce0756bd516352d32ce177270ba1ce59d6e08cf23cf9b65f462cca6b70099940560902bf9a53f81b75f12cd9b9654cb2b348e6404b2e4dc7f46dc6bbd6a49d16134f9c012aad47791da5de8bd4db8c6ce8b6e26daa6f94c9b0f9c24fbe0ecbeda6ddb6973c5562f26ab9b2da2e5ddd6ab63d171b40f1655e6c39a5cd29ab418246b7330a968ac1c4ba9ab58a9f3d4893b3e8776cf0abfdf300bb5b2025a9d9256d555b292fb3ca61fd3235f24c7cb8de7770f12cd9da8b775c4d33a242d965bc0c4989c1e2ea58f7fbe61f32e6e5e96435e6d57e015679956e3b4ef9ce16a3a2c868f7b5b698085de1abf2b518ed2a42810bbe051a0db9f167963ba8776a63e568e46d962fe459873dcb562472da69802d3f16ea795be558e7cf46cb7af65bf5811cbdda74a71e5cf64f30ddf466b71bad71e39724dc6928f3dcd9d52d5e8f8b2e68b45bab71ee9f761b4dca7e4a7a158f30f62b7bbf1745c612edf24bfd2f084b72c56b1e7c73ff69f76190cd980d4b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x81000420000000000000000000000, 0x200000000000000000044444047e404000000000000000000000000) :=
  (s 154 (s 120 (k 5 7 3 5 15 0x137769d9318b28f6354fa7952ff9aab7b3dfcce69027dcabd369b97fb1d778d6740b9c3688c4bc25143a2cd337f021bbb64b3143348b33a6ad96c6d738750a40b9771db69fc2cad46432c98b1ab493e15690a04d4740b9f6476c5217834a41b73) (s 132 (s 116 (k 5 8 2 5 15 0x45a0443eaaf3d4b0df2740f8fa50cc7c358e5547b2c53ccd0d534b6ea86630ae36a9d96b0f14ebb8d1e6b3b2e89b3e06a8c49b13c5502b65d1f6fdaaf34a76164c2b8ac53a872382636591a87f25f0877b6eb1d775b2b1704868ce7259a382d424d898375cfbfe687f58d6bb576e93f4907523da3a4d070b5ab42c168f14753e624c18d3049845c55888784b0ceb656a102915c5d906ff6d1caf60ac5feb5990edfbabc4d79f96b34b34596686591262b55ee847e51aeeb1513ec6dd644e6685f834ac339913cb974c6bea50f651b40e633db651586509806985703) (k 5 9 2 5 16 0x3966bf297f2a824dbcd1adc93e53a4aa518d20ddd6ec7a97af3bade68cd0c897439a7dacab5a51668f348c24dee7c9286b724d950b90df3ec3a897258edc592c2d2b5dbd961cd7f9c511df0d8c94674334f29d6a9b6669d66a3bae8be516f64e346bf24c26a5ec7f18b5c0c9566ca1bac50d26f95b2b73b76a51a49a1309b4b89b92256a3badaba55a04d1e76a259d4aa564d3ab67b94af2a26b3bac57f6f97a94ae598337f80582e7285d479f470a89c3a93d498ce845166c20e3519f7ce51ba81afe475bede18950ec78351295a879a34a3e6bfda195ab055ea74db957f069ee54e95d0c6bc9bc19347cd6940b4a57b5e29e86543635603b500f9618ed426a2169a6cbee58787e670981528c4b2ca3f7e16f900c3649570109f8cd20181a40e63d2bd862cfb2c75145cd71971be7d864d8ccddde41dc25acb36e3509c2d046839b53a104ba1b33e5c4484372bd1109f8e0a95470a5780ae464c90b58cc0ddcadaaf94426c3e53af183d528419a748a63e2629dd251e5d0c269d26bb18a917e14a45d09981bb23d85ce9115ba59a89fad083770bf5cc23de13053ac69a270b829d763ba6a9822a799059a421a7659f3)) (s 128 (k 5 9 3 5 16 0x18d928d55668b473c0eb61aa52bf06396402b331aa746d355203a9b2427a100b499982c9e5c6e68e91cd31b562b88d6dc6a71a5ce76d281c6b6a02c2b1a669ca849dfa187258af316977a511a3339b35e518f520350f21b7cda89b5988ced48654c3472bd59adda29b366ae32a9eab1d0697e3406d1339a5cd1998f79e2ea4c879dbf6f88086834eb049362e06cc634ec7f9aaea0f2cc4219a45d08f98564d2bdc6b5fc31499ceb7ce2fc3fed7cab336181674c76be40b4212c66b578befcb72b94f69509b72898a6ce6a258763d2ab7de234ca3703536c5784f1068c320e987cc7e414d9a581839bd462df663d1a651baa709cae04c751dd689d4ab134da41dd659e5e5535175ecd28da4d7c66d8a342cb9baa1726c24f9bbc299466b336e51320da0d6e497db70309fc173467e5f6736895dec1fa66705120268c5745a04d52c344e5722faa7598e322df4549f644b166eac75081d58e8145bef0745ea776c70abf20331ea75367c7344967eb9f5cab618af7f800e69562cc6b8c81795e676779cb345cba1683b345c83fa4ca0b3a9a8df36e9795e8d02d76a8d99e3347516fcb17990d01bb6ab94626dc6d72685a25998e8c5323e8b3be6d5ad66addf1559a2eb763dde777c5bfce39e6d01aadf451334c26c77779076696b1e6dc01ad79cd6bc0157f51b77698c00d78b77b73aa629ba56175d8e1260035b708869a2f84dcda651ba5b4bb36398d6dcd2e36967f6c90063cf080ba29e46ba261a8d2b) (k 5 7 3 5 11 0x5da4772e2b52978f34c6748346dfe3b4a9a252be230ca69e62f8a65c2c80118ed4ac8e89c0622924db62b44a568314ef7b3faa53c20edc1b0c79aa754084b7cd1d25c16891cb2dc1b2d43ec77cf23ad865350f19baded8fb48372797395a5c10c335a548a6435c82199e9b4fe121644cac86a3)))) (s 146 (s 132 (s 148 (k 5 6 3 4 11 0x3c6e122a09c9f3c744fe688281e1b58beda7cfc6816982c4248ce3327b33269d18893fbddb257fb00583bdc2b12d069f33678ac7ad1ab) (s 100 (k 5 6 3 5 9 0x1fb506e7289aae4ef56abcd9e4e9aae4deeeccea6b3712d4456c4c9340f3f5c18fe5a273025d1399b0962cd34ad4c4bb2d8578911e7a12340b964f8a5e79b0f94cf459ac167b7978bd96d0763) (s 91 (k 5 8 3 4 14 0x32778b3c5976543d9453dcad751b95aea3137199bc08792451b655a09b63ca745fe4abcbb70680866917eeb8619a23ae867b59295fcd06b770479f13d1cab0c5166dcf09b595076514d76937b5c2769f50b4cbe5e27473feb4a3722c745d2854af96b5a34da340475c28765b21b37a6db2d3d121309b479d32e854d1684d880b0c97e2ab07435db075eced3f43c5a202583e744c66ddeeb37f88a31365be5ad4f3) (k 5 9 4 5 21 0x112bca1b5342b79ad4e0f60558e766b932cb9f20f02643db3bad9325ff6db2511a9aedf6e0415d17e9929251266e73b2ec90c73c65a04e0fe5e5919f0af166d35a81445e04e6b9e70af79b606aea4411889469e1742b31d16a9b5b267c61c8dadb44166c296c0a2e78e5aa8b7b7ecd3959795726cd93a277b5bbc93a2f4769d2bce547d976d3e179298ce3532af86d700990c46437cb4691e96f2d28d69f04d1746643027438a3a8d3d4b9f29866a61545b2584e5c9860fd304cb688a98635d937db15edc0acb05f0391ba3f18cd73e6acf65e018f6cfe4c44a54d9d2965f417346ce94d4cab359a4ab2e7368604ccb6cfd34ab8d902d114a09b4e8c51700ab45d3ee995cac99ed33c0a2c098af83dbe194b9a2740e6ec99a5a9c8dcda2be0b9b528b322aff6b2973a3b2b90d2c9813926a31db85ce8c1ae8e032686bcc1ab7a5147c76b4db7da5147e41734dacc41abdeb8b5aa81310912569d8d2993c31cdd93cc811deaa2cfc59755d3f1805eb943cce8da69d7a1b79b8185635d31e888ade250f39a78e08924e274e9dd7f35af2a35de69df02b9a8d1839b91be1b8d3686d167c9af46f950cb9c9341e0da24f1543b69b7d974460e6eb6dd1199cd18a41a7514b5a53cdb2da0d56e835d28cb35a8a235e05ad291a1ab5a6de2765b519f2cb)))) (s 124 (k 5 8 2 5 16 0x1bfdd49405bde58e43c53ae059696ad8ae036dfb14e848e546bebc9327551a9ad86db62f63feaceb59b70bb575be29ba973c48ef6c78380e5997c955ee75f8f6b96ab17be479c2de075b0ef257d1e284ae5de4f804c32188e56886cab2298b015a695321bc2c60be588053ac15cbad6c36af73872e392b1b23bd99ac48adb254d6986bcfc6bb436f2adf231a95d4d8c36c9208b59277cb727f982792dfe94f1f56795ad23a566cb0535ebc3b2ecae4aa473702ba9e19ed41b15c176329a536882db2ce532e68d02d6bc1b542e35796c38063) (k 5 9 4 5 17 0xea7b6c98668bd528b15ae3c53505aaf159ed2e6a382f2bb95d4f8aa1ab8aee372bdc8ed43c6879b0f05cc5685f5ffb62a97792f243cc57a3bfc2f9468ee75d862314a5643c5f2fc9534a810a2785c198920da274ae05162b5298e75e8f52199cadf81b9cb5773aa6bb70770a9a2cb94d4dbef8553d4c938ad1a28ae7911c8dc1c967b5f6c961475b34269ad28d8f344ea6b926a96490cc1676dff15d532e6c93bf3955ca834136c69de09a2ca770444d6853834ad06aa5dc091aa6b7c6d4399796db5f2f922d955bec68b7be56fe27e544e324bfc202aa5116ff23db99fa9b545adc6b90debcd2d1aa2dfe44ccb99ed3db54a256daa5bed6b1a60c09f24d27545c08237cb6d026a3cacf6aae8eb6977025bfcbbb9cdae6236cd17021974b56f73d9257e8dabf512bc8f39c81fc3418b314f12ce34d4d9df6857a36459f33a51ff2e954e15817836cea951e589173b2dda774868eadce1c4e73dc9da059716b65b6a5cb1f97f9ee1700989abaa6f93ee55c5ece34d5bc41a10e3a14997a3518ccfcb9502f5456f9b6db8f36532eac8bae35ae8998e46e1642e888f8164a8bf4142990e6ea6c93398aea98ccb89d8d36ff721b73b42e08b72e1f321a236a8ca170fcb92d172fa45c86b47c853a15889dd6278ce9d583c6e665cf560d7e43a6ad53a7560139365997d5a9f6e518f6e8dd2f059389269b511ac5982a9a0df357dd3eeacbf54026790245bac6b052e77aa66351a5743))) (s 116 (k 5 7 4 5 11 0xd5aefdcd0696189f16c84e19bae1912f6875a961981a7a513d977b263aa6c3a1e286656cbe15d73a9a690ad8fe319a7c34dbeceaabbaf17c2c8ccc7b58cd28fbe572d4de904cb3b44b15857b36cbff0ebcedb2ed412e4998d9cc5654d46e35c68d77b9b5d97ce9aed3a65a75f6b8adab) (k 5 9 4 5 19 0x1f2546b62934e4cc886e1f25e315b0c94d63b44ff1e8df68662ba5a279f0a9c14072c369ab576c857dcc146a8915cbd26cb47b2ba996e5e2e814e881f9cb3a6c31b33250bec955e8845df3d57a2076d9355e898df2cc2597109e16eae7c9c3269b2fdcd99c9775d75a64819bf73d24562d2e735a25cf4aed7a05eb965f24d2a4984349310ef9e8a49f99209fe7366ccd46695562d570b2eea94bdf274a33a6d5b254bc00cdd371b343a6194541e10975b450ca0fc288ac4b4503ecf2be3cb2e67cf6b0cd50bbf04a659ac51a9bcbbc73958e491aba241cacf365b71876a8e5546a8ff3876da23151667cd46a570c9e6f5109e4a120c18b1b688da8f9a55d38ac19bdb6b1d5917dbf58eacb8d9f3b1a3ded46fcad65f61a8d668de9597345ebd59db4cf41a4e4f066be1067d7ab92c102783e48df092270f970ca0f0684c3d495e63cadf165c2a0c12acc47a92a19e22f335e49062cd46952e328c26a8db1cb12b12dcb52ed466a5e35b79a5340b851bc2bee76b677db602bf54ad8bc511e47cd06ad3e6395c31c4c69bc4ada6b9daeb9bad9ed16f6597395b62f922c15aaec3623300bb2ee4653fc988f9b2e4b05880ad68fc2db2dc6da66354866a9c91c999f36a815fc1be0d9dd6e978bd9fcacb7b5dd75961b1cb1cb4ac4bbcb9f1c6c91ee576bc2d85a35a148f46887e44731192d1e8902fb435a8df255e354b128a3e5688d1ae41566365f2fd4ce6aa08f7a88fc297e47ccd50bb24ef02e169a4ea39a92160354892a0c7e3686b6acb99ad1e2342f1a6234b971a78b580d1bf72e5b295f23dc89763bcd9748366b676231724e4c46e2f17de58d699990da3fcb46743))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x81000020000000000000000000000, 0x200000000000000000044444047e404400000000000000000000000) :=
  (s 90 (s 150 (k 5 9 4 5 16 0x1a6d9073f2247caa7eb6c0bd2f3e15324db0f9670af39259469951cb367cb47ba5627cb990d9ac86cad1ec382e2ca6a5e4ff8134e3a9cfc53ad938b9739afeb1f8bc56c8937278a0ce6ba2e129a23d52be5a7cf8bc628f6b0d0639cad9b3495833864b82c1612362b52e6046a970609ec98a6d213c2cb26358b057260a878206725ca4556b35da41631cf967cc18a0a818259b99404a2298d2bf1bd64dd20d24ca4cdae730b5c71593764f7b41bf87af21cb0c937711cd9367988065cfe6a1caa2995b6cd7e4b8cc70c2c42e71365b15a0ca6e30b30f046d92efea23067632ce8315bd705ed57b8d47b9316159b38db541e6f36a2ace597af47857ea2ff10fbd0b9f1775db1dbc45a638a6a7cd6724ce76ef7b8c8b48362db8b24cd79515b244f8098e24b04d9edbb25a6c90bf448635a58c94ca598d3d3c48d083a695dcd52e346a2bff1ecde3c5fec4233526ebd06b1da75e8700ccb9bd7436c96599b7e276cbbd7e7251064e580ee686418f7f8c12c463c68e5c963b5ef561242b357bdc8699672fe0b5be4cf0427e08a07457adcb8ad94c99990d26ff974364e0da04f90b7c0236801f4998e132f16b1e23729af961d4d0e0b4863a9a2bf33910d90047a9f1830f9cf335a3dc33b598d1ef8b43250e596d754e19a758a5a9388df2ccb2dbb36848f299581768fa025aed324ac268774be06f59addaeaab474c130544a5e929544c6701f2637aca9b73) (s 124 (k 5 8 3 4 14 0xd5d22779ae57ada35b9405cac16882dfca60f6a5556868411af47512f1b68368ffce49a4cc639f1aa8b0b86590db3a2e54b31a11ad6d3707ac17c0d68d249a90ee245ae0ff1b43d26a9f5e1e4d30c6cc46f9c6f2411a94f8333c62b84a10c0db39b3dcf70b9b9665b1769564ab0df3837ce1faf55e3cd30f4999d7387f1da7cf5c9b38023cda6c2511ea4ebcdfc0c6837c625b59f3) (k 5 9 4 5 18 0x94e465a2df49f3cc7b37b90733e6c4dce5ca667479345acb20aa59f3d510fb7cadbeaa0020f75acf89cdacf692e568ef68f04ee5a9724f55e925f0968944ea5aed92e279336b2a723a4ee716e1f631a914305a3e8b3aeda2f92352b45ad7c7ed6158cd9daa595272085fc4ca9fb729d1331bc4f3ca93b59709f1725b4da23a339918d11a56b942fa352b19a259ccb239bc0eb77420e61cedee4e46334d4599cc9ba39b3a6597db258184f5a14dc6dfb32994dba124ade9c9395a268d4ac4fe32b964a6f1fe02b89ae5db923dacb35b6464db4595e2f0e5f2994d324ade9e16393398da254d31e5331a0b94e2b41b81fcae2ddca4562cc15543364f41d189caf0167b5d25cbe57aa1c12220268b299aa00ee74d2b05950ee74c46b5e29ed70835db098ff1bd0cc75b4e82311a622f52050e64a24fc60932d8b458ec95a31aedde79e2ceb6caff3a2795db6f1e410e2154cb92d96cf9b44b09a2dfca4d715f6d7aeb56c62cb325e52537cbe2d92b5c4b1d391b5c0523e6f5e29df7b70976d572cfcdeb5890984382f1037345e49a395f08b37fb3c3cf6a71f335c93bdb2b94b5f17b5d6d5a04cdec0ef75dc8d38a21aa95eb416ee59964dd625abdb7b52f5ae6b11b64cf81e37adf6f1f5485a2ffb4e07c5f5b362118cd81e3c3d7688cbc1f5c0f88e6b5ae8749922a64beac516b621192f8d4b2e64913f8b96b1f178f321a6b5069861db65ba20f712b1fe6c39056c58a413091f3a1c2d7dbc7972c65415b65f3a32da479e162b58bd8926c596413a54eebda78fb19f3dadb3407bfd0909dd7c769c398d8f35a59f9af8cfdba5c4b3e6a59b3))) (s 120 (k 5 8 5 5 15 0x62dfa4587e370b474bfe74be708b76cc560fa5c4b5499fdb7c72a236a2a67973f4692499ab2b1ec9e476ef19c4353b235ae71c39893c952adda937f063b93573cd92f5ef6e308bf2322ee320316ab15bd73b5885b5d7e4c54d79e6931283b53ad75aa951f0dd3a443c0f10d5b0f1681ff4c78a71da8c704e3245c6a2bca4599262826dd304e93c1c2f9cc7d78b5d6dd6239140d69a824cbb264d63d07a8ac5b653dfeeb4e525fa17a4c4b36629502921cacaf5f5432dcb255ae24a5d76c13d1d9f62bb67c6f5ca89cc789e66943eebceeb429cd4adbf48665b0c567bcde75973) (s 124 (k 5 8 3 5 16 0x1c995b25da6d3b1cc1ed9741a54fcf6ae5e55a863be2da913e5ff3956a20df1b563361af30ce0a482f8ee912d99acd844f73e7118352631dfef4982ec9798cdf3b5064898538da8b57974c2903dadf6e2edf1c01be78d1c9f164a236a16623785069bc2857305a0d5f288cebe4f1d8e2cdac55dbb5f1789ba577e25db5fb9502ed33785149c7046bb5c9d3e4c3058a6d6d590c4688dbac892b8351ba5c4698ed99e67681706cce26298ae0a94c1828b310aa57af009b5aab56837831ca68821aa8b36ab7d8ab1df387718b1ab89ad7b945eb44ed634c06b3759aadf86293c816f9d27d62086034136fbe2330899d782e79629660a7cb83c4690d13f5c833326d1473cb6a618538063) (s 128 (k 5 8 4 5 12 0x2367b505749bb5ba6c60cf22ce062dc2c67750a6973a5b312aa66364e15cf3e5ee613c9d65474c96477b42845f648960598cc6ad1664e14f072af991c4e544a2b958a3ae256335a75e9225f962cdeb349055319af1f83c4f1e2567ed62904c2575633668aa50fb58ce531af16e0e6b36221b44f41b549f8913c09592fc443dae937912d26967eb33799fe76ceea922a25ad362318531ca1dab6846a85e18c2bd2fd4d7e5973) (k 5 9 4 5 18 0x164292be5daded4e7e772851a161d4d77544ee6f9e86eb0593342875cd7c5da987ed48f7add12c2bad4cd2ef63caeb292fd0687322fff3f2ee953c7a1a94e691ee0158df2f95da39bb26f90e7e584d32f1ac5fd010538124cc696437647848cb7ff8a10ce81417198247f705ee66be2e0986748be2db037f775f397349b14ccdc9f3e3307cee534d46c105712e36c140cea49c8d2698f6eba703bcd61424b570026fedba73344b49b8cc144451cbaed4e7c5d25aba4fde226b826936db98d83ad04b919537491f4af52490a8e97495322ddef4496718de33152e05792e09f3fde20a989763448e972ef922fa73ce68c9333e2cd9d25af3272821c9de43869de426b7211ddf78fa4ba71776c2cc8c46897491741d246ba1d28433224e13e86b59a15e07e32526eea4372c1e209a75ee8af08f13bc45ce6bdae36c1f34890aef9b193e0c8ad7cd8cc36ebecd49ca9138065b5b29d2f31bf6d14a93224012e6a2bc1d8d4279e8a5245e9689ee9b3dd494d49f9effb4505e9749eaa481ec5c37cd902bad4d675a26cbaf3703b612f4ce81566c515369b8b1aa8a71bb16216b86d7e14d1279119701769b8f2c86c321a23581510e322741675a3ad13bd8fc3bdeb1d9365c2bc0a2c94973990fc6630dbeb67bc2e1c44751b6dff38cc331591caf153f28a60b199acd2bca493ee36dd6791064a4cf244cc71355bfd4537c568a4912ed52389cac56b588d8da439bda976876e1a225f962cdeb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 106 u0 (s 86 u1 (s 91 u2 (s 126 u3 (s 116 u4 (s 136 u5 u6)))))) (s 106 (s 117 u7 (s 132 u8 (s 137 u9 (s 87 u10 u11)))) (s 126 (s 92 u12 (s 82 u13 u14)) (s 118 (s 131 u15 u16) (s 130 (s 78 u17 (s 94 u18 u19)) (s 142 (s 98 u20 u21) (s 138 u22 (s 98 u23 (s 94 u24 u25)))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
