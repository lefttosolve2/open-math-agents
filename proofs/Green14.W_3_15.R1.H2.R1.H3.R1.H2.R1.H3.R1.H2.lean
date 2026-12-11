import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x81800000000000000000000000000
private def initB : Nat := 0x200000000000000000000000007e000020000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro r hp0 hp1 hp2 hp3 hp4 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 115 ∨ i.val = 107 := by decide +kernel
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
      rw [hc_ofNat 107 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 115) ∨ i.val = 89 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 89 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x2dad27a85ea321b028b130342fac31a19da733a4a9378ca2a53aa0354b2e327c9c6436505c8096483b8ea63c569b7e9f99668f43628569903f769168514957799e41976187815d5458823e6074555a6738399875424e77939446883d7f7d897853849a8a5b8b4d5f9240954f444a8352474c8d45
private def palNc0 : Nat := 0xa7b734ab30aeb15ea8aca03528b0319ca49d3a7c333ca5a248a12e363276a93b8f4364878e96a6669b80973e3f914168507e6799627578947456619f4b6938778242587f495a399390854e8c797d9e98848b3d4651408189605d8a545c55885f95479a444f534c574d4a5b835245928d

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
private theorem u0 : Impossible (0x4000081800000200000000000000000000, 0x200000000000000000000000007e000020000000000000000000000) :=
  (s 74 (k 5 9 3 5 18 0x1391bc08489254daf122cdc0a887e73a7837da6ea80a889c274f021a4045ecdb6c72a96ce58db40e8a83104ce298ed03f5428e3dbe968c536a72b5c99a394ed0531afebccede6c854c99e34c47896ae4c419d02964d1c49970232d5e8d44fb76263407d5357eba1b5a253855e4866e8dd2c060cb190dd5a54e4a320319b241cb670a478d4b312c16db771e8d8a227dbe97a348b16615cada7459c0d2ae85f3c52f2569bcca2d226151cf56c84cd89ce62835faafe913d1214dafeb1ae53c936619d84926c5fa6df191c82033d39274dbfd60304866ece5384817a7fa11c2ca70615a0d2d4b3c9242ba58a3d011f21dcd9dddc6558cbb4e8d8a112fb629b3d8cdba6401395c6849fe4833d3be7eb018f0969b01bf708b82493e3c84833fad0688f27244fe999b295652127ccf05af02c2bd2e0696e02e8bed684c2aee1c3815916c5c2df4c70cb45a6dd0150001627d66f0a99406ce29a8d16fbf3c8183f06090ad14c3dab55a079b0a9856791efa645b6a5967b2d58ad41f17a5a2df1a95f895804226c935ae001b385d26ac2b62723448add3248ad12ef585dd2b7ecdb6739120c2a4b14e1f4c42d146941af85d39b3c4e577089d1af02bc4dd74a20d2b048d7d256f3b50614e324de4936c1e1527933461499a8ba5810a71b9664f4a66774d1851ab410a45dfce4dd1916964cd01b301bb3) (s 90 (s 64 (k 5 9 3 5 20 0x14f270b7ab4c5006bb52b901979a7364bba6170ac2c66bd6895618dfa7c77e3e539c072cc89ea009c801e253b8112bc1e81703c2dc3fd6eb7a92f26e700a4af895893c1f2d924ad9b87d7714ab77aeb770c9e9424c39e248bc9f7b429a1250e69b85794dd108a422216acc1243f04e9e2983cc852868402ba2900699bef88cab94b5f87a1f59f52bdd0dd3df3ac837d5a188266f5797ce0a1a3f9b83a87902b0278b74c06eaec44fd77923cd415d8dc3d0020388d1fae171044d2b36799426efa16b8274e49a6656c4a442033b5a181028343b5490406e3354804c68d34a49acf709de6a2e94301ea568040a12d4214ea18d3f02bbdedd72229f524cd18104694c66ef7877bfd759f25cb17d3833904cf86bd64b7ef8a124ab053ef8a616fc2ae8530f39b73968fcee7a1472f334cd0b460dd24f4a226635148b70bf5a5373c2779038240ee5a3a5226097e66362f2225322edf75c9a819e1615c2dc0ac0edf0dbd8d1a81195359aa5c76b5f88b386617acdd3566654ea5c899e5298332ce832d2a5d46231a648371a0a683) (s 76 (k 5 6 3 4 10 0x5da3dcf2476a8e679764170242f24870441951e6b11f22dd882fb6adc7a9b56269992122a354a5aba9bcdcae09b25288783) (s 100 (k 5 6 2 5 10 0x1369ad71bd739a3d9ebf0cc6db36254831a84b7876325b078d74da43bd4bd69c2835dab3610f12f5c9bae94efc40cd52b4dc7d921c8039c38262926fad0184b64a950b01ea25968959b08783) (k 5 9 3 5 18 0x1cb497eea81298add785c3ea4a9e331fca3249b3b512de929e2d1238655680ff854518a78b0ec90e625b6d04c908c08145e58c96d0cd408805bbab7cb4ad0b969cd0390f2c976278d985653d36e99ce62a0436e2a27ac694e139dc96ab39526e03d18ac2853d98a887ee36a30cdde95c5b25a86f44cb85a1927fc708b44866cc929913df158d16bc0f3251b640e8352b2bc9b5d729bf32360cd113d33630a6735c615aa44966f1f639551913b6709c7681587ae746145e58f52a3486f98266b542bee1ca904cd509e3385b1a8e12a5fc81b9670659d2afa930ea7b512e2e09d66a963b668b848a14e8f28dc20c8530af936347a9e2dc7b3faf336dc16896a2bbb95878530f1b73833f46d98972aa3826a35334307aa9c36e0cc684335151215366f4d41670e34d5ae3b676becc8b6daa91bc196cdb6817b3b1c53d5c0391a699ee70782d83f1bd8e490c19e67d628943664cf13841e69db8b4e120dc98472241b5025e80ef95a7324b8542e1726876ca7addc89b469ba3ba62a4325dfada0ddc1294d5a051a281c9bdad1d9be8d12fdaed3066dcc8894d09a264e1f955d16fba746fc23f070b605227f42654c468736a856a21be68ba0c2b62f52237cf6222cb3a04cd3a906e9dc8b39a04dc7c9e49576904ed354db3464bf0481d082b367ca85c88a9f11cd23ec20f879936e544c9b7da6a1d446dffd934cc976a19b91129c2d03be50a81530aed41b9648bb08345e2d49ba7cf7a46d71ea46695683863921c578e487e39ce6835275504fab)))) (s 86 (k 5 9 3 5 20 0x635b69961efb46b19e0564c2a4f59a37812160b4a9e8dde05e95ea40f21ed6893a09e03ac57352af85635d8cd6aa79a429efb3c82f758a635aed93c019625c0d33d968df0379837a50629ba913b21d1a905ba89715a84d4d33859d215146b4ac6680c38159646f028543d28a81cdadb6810964ced9e65c6d92c94ff94776bce957b91d0b2ca5792f522d16824072404ccb62f9683a9966c64d9741ea212b31bb49c626b91ad09e36dc6f948036763c5c3d290f00f932c6a09c24e68d4970942e1294f17b934abd529df32600c09f5659c4db7dad76f5614e570fa5ba0af75affe1705aedb1d585025fba07219b05ec25345f521dd30a629d350677cc4b3e23c5c5b9d0cd1d110c536dc8b01a4dc521bd62c10808c9247a1a577b7b3078569c9214c8649c3c2904df23364ad991685bb3) (s 78 (k 5 9 2 5 15 0x25aa71604d82e358936d426f9162ed420d6ec667ea47f593d331cd950845bd1c3e5fe4b70a6bf62cfaee6a9d9459e9db689f429a9c59f5f274eeceb7633446c8dd2c4ecd1c8d1a0a411a681e1421fd6ccf0699ba057e4e1726f2375709c28b04785a1757dfbf41a5c01eacf9223c3f92d4e4bb270bd43527a281f791ac59caa37600ed5d82340614d66dd775aad75c89a568385af95608b220eacd54fea767394be1019ac12c3b30a28c66897c3d4795c0a7ecd0d4b1663340eeb25d9d09a35af826358a72fb243c019add188acdb71de91353dc605a5335aa7e1f75c5bfad640fa0a591f539634256d73d8427560375fda03aba095c28cd42685e207120266ce17a03c2dc3dc08c0f456220eac76c052f41890a914f91a43759ef04c0b51da40f69419e62bfd08ecea362b927eb82635953) (k 5 9 4 5 19 0x81a57a2447f41916e19d0a6a34c997d7a654e6b7eb1035a640f6ddd4c35b45caea7956e8f25a35f26657917c92615e4385a0c9e4a83725b9926f44f4693714c55a93f4f53572bc1bb08b15faa20a7eb0b64d9c8899865ebb9e917ed4aba528b74e0d04100c6bb676bca038be8490196edb25ed03a0ca8a3eac540e390a7fb496d1e8fce6242cd069b394996050aa77ca90cb46645f9769a3c0969dad4267cb11b67fbf07e374f6c11ba7b6556f3bdcd2c89780030b648702f4268feb52d14c80ae681e473cb242b52684441983b240da1a8f3245c09d663bf929f6c71cf3d4d9c5225ca6db8d6b37b244c7215d914645be548c684d93dca09ba7d3430660911b7df81b91b2ad04a953e513b91b35dbca84b2df2d330e6a5c7309b2dc8b517ec80eced08984e88ab452ae8942d2a940743eb0cee774508d9a04ca5311a93d4e66cbf002b5640dc5d3a500619120080acf542b92c565b92741975b7ad154bf072ed98adc3c52541262af5a2812841007e5f57592c956c4ee97c8f008d4c997349bb7722556eb20ca276cf56cb02f6e556cef79267e5ccd2ae9ae33a99130bf502122ae2a034a51ea49bb875201ea588d0adc7f5c8d193e948bb6f2bca25fb6fd5c00676a6c53db36dfa2cee890ee79dadebd41171cee3ae9b2dea48ea79e783766c4fd408ca7b8d165cf2379a1525c20501dbc242b018a48eca0323d95af0385e35f9674d1502cbaea790b2634012156dd49c0dc1917c354f065c754fb18365266572bcb36cd4b9670645d64cf16727199175789ea42714e145fa45fb082c8a3acd64d98514f9516d0952684fabfad8b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x4000081a00000000000000000000000000, 0x200000000000000000000000007e000020200000000000000000000) :=
  (s 86 (k 5 9 4 5 18 0x327461a9595008c25284ac83f7808240e82b2010533aa6acd4a16041e317397bf32a2d3e4cf796cdb9b6516f720fe545b05ef01996d9e7192e25e8109b164b95c1b86509db32273963d2cf315a3c61b592b5f23739b16c36f6d574559933e29cd96234af8242fc28e4692ef306e4b67c17a5c53c9ba7e0f44aab7194aebcf408db6f44d7237ea50bc1349da993274b69791d2dfaf289d5363cb6cb38ac4681dd6e32535660b75608a89451ea9520838bc12d0b0af95a94690c894691d5b82d1242e79a274b917d99cc4248d9e6add0916a15961cd468cdce72378f4272355bb650b9e7c3248ed21c558c920dd5bb8c57b379b1da5ff2a2f30cd97dde0f19a446489dca2905924a8273a6f3067ca1dc6f19a1dc4be04279b0f89f2c520f2662607c704df6a60f23e062e87ebea55a086a3446f4a491aade996cc39ccd80b3439d0aad76d5771826e735f4dec7b5cb7c56e0276a14538a0b06f3347fa5ff925872c99b0dd9e6d33d8aaad53992d0e52334138cd47e7b0b1e64ab3bc91c6992bccf7657704b3791b8cd76a5e44d4699567b5f6d29aa32a6f362bd0c2e145902f87dadb5a53b4ac3264ec266d411ea478f588db67db7cf4cf12a98ad421fd6cfc2b30e64a67ea776997b58e4cf2a3de1cf33c47bc122371b920fab) (s 91 (k 5 9 3 5 17 0x1eb02b2eb68703ab7552f6c9ee0981aadc290b99b758f08b5dbb7c0dcbf8ac78b7eb6f04e33eac7e5ce6e9f4c5f5714cf347b1abe4359d30caafd6a341c3cf311a43f2bca37eacbe1896888fbeeac643486c5322d73c7d27c4db2c789f69b1b2477b8cd92436ab3a9374a90edd23163343fb24f7254c874344f509fe5555fca736c79a59db676590eb1bad19a5595287cb48321e3c22f97b255a96e9824e6cb03e1b293ff2f75b04f97e9496815e5c39c86486c445bcd7a4aacfd743c1a0d2e468375a03f7d301b8cd01c660b9011953060915e341bf8ec990dd3c58c348645b48324c17160d7a36c755d233d514ce639b3eef5a065d9c5016f576cc9367bcc1320ac64a9685f5957472ccce77952faec9a9385a192a6e9d22530ca52c9d0e0689619d3f946746cf087c4d92d5048ae6b487404b24927fc94bd0b02caccf087f5e0eab) (s 88 (k 5 8 4 4 15 0x1a9fa3494ee584a67f674255ad63b1453d2cab09ac34cbec8cd615cd96e9e53b71c646a876129ea44bc6a6595c63996a91ac39e4da209a55faa53548de1cc56d8c66b258b4b0aff6c4db497ed8e65928964a69d2c6a8684c52a62f483f59927a5d8c07e592e914ee4b1e59bab9f8b9a6b324e76807bcbf66798d166eb5dfb835f9238cf295d29ef0e65461c6d16f55f258e4439d4a530a71e960cfd3dc8efa5f4c733d06f8562502839f9683) (k 5 9 3 5 16 0x59b4cf2a909fe50e14e5ede2ac59e5cf3ae8b1c474a6973f0615ff04bc42f4045b0d54e9fe98f12019a67815ea752a5b700ec35eb9374a0afcb81a1474e8659c0c0bbc0d3af55c6d9ef8d578d5ec3a18cd2e2b726feb4bb8563c54b0f21e20c8b1664922fb139e793ae1425d0250a1e12a0c8b32d7247965039621d5d7cba1f2c035a1b1fa755a385674d942fa1eb0363feb9cd1df284221669983e250e740e7b5d566922eaa27aac607f5b0c6b2db54eb14c9586c0d86b02e7c7a196de3916ecd16d8ec35dee0dd162bbe58b82d088ac14b64b1e8bf5b6747bb6d82792c1ec5ccdb1f88a729164a6c7def454c46e9cab52d66bde6a04dd9f0c0769b480ca94764b8d8f64896ca88cd8ade9fd58cc6a9764ad229c4c5f641bda569b2446e36aed3b5c0e958489667871cbb795921ab5066fb649bd4d9fefb17ed8b82d13e0a9f0c2b35ee2d74202d9269c4bfcdd512783fac46a5e44c56837e513ec5d714da6b9c1a3e4d0549b8d8b12c5ab94a7f952f546aec6158f399ae71cd56391cfd639739130a62c72ecd07a5b6d4bdc884337eacbf0634960989ec97aff4a59c71a12b3f97a55319b07bd30feac6994cc520bd4d8d7aaddc66289505e0fb205cabe180e36e955ecb5e876b5153c9a8cc9ad5f0fae079981e5c08bb4e17220e60b1cdd7a7dcdfbe06bb487e5406fe445b8d072b82eb9add7019a89f894fec6a971d3365ab41572deaaba883320ee9c1baa5b57c10533456bdcf7e5ad6ae174d2a57000d06d3618375f6bbd2944f35b1d33aa68e979630d00e2a9771b7513e0416acce9f13))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x4000081802000000000000000000000000, 0x200000000000000000000000007e200020200000000000000000000) :=
  (s 141 (k 5 9 2 4 17 0x66d82fc41bf36a33c0081684eda57df2fb6e910f86f93a70e2fd53ccb33df01a7eb2ee24337cfe18bd755e2106feb9dad5bdee81b881e6934401769b48335e057a5dae2c90d698db66a4827a5f6d9e6ca0dc7ba73eadc66abb70ff79733a5a4bb8962bc5fab5dbdb483ef4c1fcd79b059b212836ae196dfaea5da4019ee4776e31dac78fe02f4b919abd7122db6b7cb466635195de59198a7970b5dc7874ff6a3146c5e5f7cf510aa42e1ac53f3c784cdb274ef6c5272dcd064345bc5e283dfb6a3703d26831e9f96e35582012114959bef7926dbcdd3c19b8d16a339191623594c6f579e4dc8b8a789e5a47f9674f5264c7c8718259e7c314fa4e6936192c8b89a6c2a3a7c4e1e18c83a13edf2478254b7a65ce86db6870f5e08c41ad7a04a1b09f775ca65929366858cd848f2673c5ca9641e98a41266a4e3eda3425e79a92e460dfc315a2b7398fe51fa646fc02c73b7181bdd5a8979270897e54643fafd329f2c18a386365faee9c71f5755da49375f2e4264b8a7a649f5aa6eb15fcb8a5917972a046ce2e74c92b92efa425d089a0c9e79e3c22c2bdc81f43f78c0a17e9eaa8bf79b62f0293fe8d9f9fd5bb173e78e5558d36fd58970fd35b62ff195ca85e9cd56c2a53c48f7eab05695ae48f0bf8874ef217fd63b529d9c8e574f1aea765ed854a71422d06c3) (s 91 (k 5 7 2 5 12 0xca524f95d9703b4bbc8e54bbe92962b6c9b9321a5dfeb7bc33dcd58bfbf4849bd2572b234af6fdfd59970be489f3a14533563f4b22f73197678e152bd4a0b2066c6a5787d4a0f4b3a16d43b17235542cce1f4b3a11643fdb746ac16b5c62b456e1764d1375c8964f5c2d2f23954e5b352c76ed116ea2b74d08d6a0c1ef8c49f2dbafcfd6849590eab) (k 5 9 3 5 16 0x434bbd7e65af54cc3bb4d2ef2922dc3938cdefd66fd5df7b5a9973b5ae332ed23fd93da8398adcaccb0b8cb0fa0cddf994aed2e4cb9c65c84129c729d294d56ecc2d5716e4e95d3fa939aae4e0e725de6a95439a1787b92577beab71eb14d6fc3b826ab69cd9d57090d2be188d55abdd350adf2c95abfd32dba0123e47099257266eb7bf2eeadeeb127e36d7e3b5b3fce8f70fce946ca51798af6d7e3b68ee1abbcc8c49a576bdbfd2a97f81266b7072b399826552b4235be391c6d71a789357a9e1e1615aae2f66d769f7894ed3e3a661deb6def49904e569984f78b9138f260934ae392678ccbb4933afe569b144afe209d2ad1e987a58674edc2611785f6d61d7c3c5d850f55efb5edfe127a5903497ec095eb31dc39e93022d2b1e6d932a607756f9913c948baa76617db673c5e87eaa78d76bd7ae797ae3c56645f8da56a63b5cb87049b0c976be3a372e63595861ceab549704f35aadc8b21c2f5f734376774de6e8b2c140e9356f4a3cc0996cfb67d6aed76a9e1b6559810902987e3b5ed70811f399cef0ab63b6d7f7f849d0c968e3555a5674e123f49520dfcbab6173dbdf84de67e3e5b479f974cd692917d35f847dd321826dbf05d4f9238718e45da46bb4c512ed77daacc8bc46b8dbd5b52e996dfdbbdef711694dc9827176974f5c170058f029e6837f20646c322fb6bb2f6bb086d1ec89b712815a5f8d2254d16e0475695be496465df72e3d3c66f107bee7b6cb38a49256a529bd355ee4305dd7e993c0db67146261916b9f49176b64f09066e314ae789fd517d599683)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x4000081800200000000000000000000000, 0x200000000000000000000000007e202020200000000000000000000) :=
  (s 76 (s 145 (k 5 8 3 5 17 0x75b51df89e3834c5546122649d93ace0bfd4c51b0352d66ed3f3ab479ab273bcb2f551c73a27e920ea37eae87967372ba2d4b2d46dac736a006ade623e2739de41567cb2aefa689f947344a97627cd17b67e514fc6bd76234db38e0d322cc691e35ca6a89222ddc294bc193770fe4f4d4a739262d7aee94a4e645b8f4b85b97ed10618ea37526ab50fe952e5582ba262a031b82dcae1695eca8eb44fa941badc01580ae68c952aebd656ab6298cc83b8b469c502d41c9465c754f26ddeabed3106eab40ac00168c4e6d999acca2645be5d6f5e0c4185317bce1217a5e79bacf3c7a1c29a980b2eb6f97a1a3cc7fb251401c0d86e2456657dd3dabc2d87b981b75b14ef369a24da8272525c2ee9a81590d41b85f6d6a6acdb3646e473b9a978e5a9dd20f1204ab64b01973) (k 5 9 3 5 19 0xa5c214d9e84b1f01708659c3a072cb6aad566e404c06596ae4443d29b32db4b27b8618120bb2e322db881bc0d81c4acc8fb655995b8adb6c35e40da1f8d36c501e329b486d35ce04f2bae761c17b9c2f3d931c927e38e74e32bd3d3d4091cda1bd60d86f67c7641cfb68ff7cba0dae623abedfe0ad41538c8863d66a6e9eb920ff8e268e9e15c178365a5b7b2c3a023c764eafbccfc8cd56747806cb659b3f544a8c28a9e570ceafb77e159e9953e1d03512629bd00c6691e87a53a2092d33d79660f22ecbe503c0803e671b6cf010cd19da8979db65c76fd785e246bb974b6982bb88344d32d710d3a2b741af4adc8be1773bbfed72d7a6b5cd7994f6b88369844f2959c3392cd58b9124d3aea08e4434d968372e6a49485e3caee297213159c2daa20e169d36a61f8d93844be7c2027330489801219d97b5a6d3a0f00946a9d468d362b673951aa5f0713f53a7e5a2a114165bc4d56fd5451385aafacda2634ce91cd92c5f16a9078c5d47d409be2afbad02c1325f89d58d311a8d65225571ecc4c5247817745ccd718cba4cd40b9aa8e136595e21f2d1213740969832a2071e6d0e6f431b67b57a5c659bf51a65ba95d321b73449e3bcca8fed8b0b355e615df744e3fb135cd00b75ab3a1132ca2deae44eeb8b7a61dae976d9250cb255dc739b5ea8e860ef2c3fad2b)) (s 91 (k 5 7 2 4 14 0x76d4bfd3c5f07cb87b4d1e16fd08e72f5a97c5d9307e377cdb7fa4ad76db74a7a5b8d9227b4d0c4ad2e712e272a4281739e6c36abfd12f752432e6e910e957dc7d5574af4b62e06c1002a30de2f044a713478c4713c4ac69825ddd41be062e3c1a7b58ad2cc514879e291f6aeb22d36cf719ba4bb549ea7d305ec98cdeb16ec9713bd31752dc6b9ceecdfea2bda446335ebdafab) (s 86 (k 5 9 3 5 15 0x1036d6c1751a41f06f641ce06d0ca68779e62596d6afb956fe3b22a3d26741b701cf18bc9b14c705aace0feccf3e265b64f2a0063dd4dbe006f3ce26f4e06d9153b2d5e4b7a1da05e4803eac965477f1c83f793ce26c36483353ba3a3fdb65b0fab8db15c96d9d0df239094064ac348bb5adcb26acc96cb856c5f67f2ac7228d8e7c505ef279c4fb6a71d6bad00d47a9e27361ee648a688c55eb0e64af7ea88dc7d5e3329b0787731aa471cf38baed0ef09e271f5643b4a73358e59aae5923de9b0d02c120567986c5ce789b25ef51b25c476b44e41daee547ac39eac779e60961f5695c29002026598a47804f42a6739ce776c931b9eed20d0783089db30412e62972d1b2447d406482b559810f2d9b2629856c9adf97fc56dff723166ef6e4626c9bfd27bd30668b5ebcf04604b26d989b1dcb7037b2645d06f1de29fed19a25857036284cd86294a011241b930d7b9b0d8bacee74f8524b26cb4a7fcb5075c827a9b20266362bb95776a30df2c7154ae9504debeaf6b) (k 5 9 4 5 15 0x7cb1753d8f0771593ae6362bb8e66b0c8b31a6a3cd039d1f1b3528838dacac33a703054f7a1bef4a571e6294632e04ace9d0d72b929a6cdda94d0781e6e331ab370e807990c8b31b0279f1324d738b9177a86c52e123ccb6f17faf2e66c1e6c0ae123de17cb8a7645db5c8db8079ce4af172721cc8796c36b903778f46a0389ac721402bf2c7995c3331b27b25af1fe85ffcb0ae17cf35a1580c796b479eb8703f970cd12a5ced19897ea37fa896970aacc3ed295d6dcbd18eb5c62b7d2d5c92871348b01f96b9ecb9f4ff4c0c19a0f9684014f2b1c38d40c81d01ac163f96ed23db3b6e086795e2d29dfc4af26813d119a9592bb91674d8b649655be15adf1d91d31e28d2ee79b275f1c0d62e0cce98f206e094b6b025f2d06297a40d238d106619d399ac22b8f322cd2a78de08ad0ace85cdabdac66c672b8cef7a24a694cb044ae941cec6e9f1422dd6e2d75b97856e06f7b24a7ca95b0cd2c7daed6b9f6854395c75066e7e27896aeeb147aae6cb419b0dd39de496dde9534195b6b9a9373f2e2dcaae6c3d2c79b0d61a258aa370e7691e6262ba0f6bc9bdc52b485653507e93647715fac563804f4120fdfa6b980cc681d03d6c3f2fab))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x4000081800000000000000000000000000, 0x200000000000000000000000007e202220200000000000000000000) :=
  (s 129 (s 91 (k 5 9 3 5 16 0x2a5ea4e450f0d56c6ab7081543acd5f6153a5bd3eda6f8d9eca7e837c685436af738dcdf1cdb3f00221d9a7cf9e62d4ca53ba4f7b4a93cb11c2f9ea462e9abb6cb21d54c49a5b0dc6f4315af596ec4690fe33e5bcc3d67d532bea6785960379a05c415ac4deb4cf156daaee4e8795bad2bfc9c0b9be79a3b9698b67995f4cafe39adbf4ecb02eb9d64b7ef95a6379b10ef53caff6d70dfea411ba70715fff69528f6f59cd863150eab718ad2dc5486c317624e6692e7972b274257339a344db5caa2134ce5ff47250ed25dc739dd18c4c0a47bcce68d116a93c4e6df38cfeb9a6d4e684f7243fcdbe4445bba19cd2ae3ba4624c56dd7f333ad4e6992ddae53bd91524755bab27ca7834c3355bd7b5ba40ffc8b7ce6a1339cacacf37c8d32285aaed9913c4e375dae7d3d468e7df244c69c648baab6635db4fc5296dccd4d5c71961b806b74351a0de96e7383c9834cd6ab2276759f3f020d29a058f1c72a34c8ba2b85446f555a0d0c95f87b6cad2d76459cd1e432730cb4c35b24fa7176735a292922ba1bacf3e265b62f421e26db215dac0b62eb33cc0d9b6eec9e171c6cb3c2e50c8a161478856cc69c2e1e42f337a9b1615aab177642d02ce6bb2f681624cb35fd4ef6405bedf3af10be5baca9aaacd4efdb6b7774df244d542bc22add7b4835579b74f8a3284262d1b988d0adeb07232db5fd02f3d1e5e482a77b44e47fb2cea8454c8f2b2dded2ee84a6724c76d1dab12739bdaccfd3c402c2774bc0ac1fd643) (s 73 (k 5 7 2 5 14 0x78dcbc392787805709d35cb17850ba3b0d04c9718ec9d869cdd69514fcf3e1064302f46b177a304cd80221872a9d98d385a4c0bd062179d28e5cc8be563f1a0444ac5db089bab734db27d0f521def7857c956cc690ec49d5146b50730add48bb7154d99e40b419664f5543c69e8daaeb9a8d6bc2f1e50aafac6b2cc2b9ec939952ffa25c87ef435fe8a77c3113b17ae64b9407a0fab) (k 5 9 3 5 16 0x8dbc5c8bb68ad57d5d9f145bc5c7681cb9c73edb83a1d4d19c5dec6949c86d0dbabada2646f3ae05681146f9069c4b0c2b8541a337da591a0af137cbedc2ecb4bb1f4d2db27846988cd3a415d0dab2a65342fd3cc6f280eb223351e7bb68aa9f583877378e83e2e2ad4a5e7359038f22b49be320fb294ed070f4bc497fe0f26621583069d8eb227003c4059fef09f22536e43b8725929b72a48cb3c4425ae41917a354894dbd979fc08baa15ed7fd1b2e47a5b0d1591a33b37ddafdb3c594da283dd9a2220f9e68fc6c9d3bd905634c0bb485700beb566dd097374f096a23d97bd347979c301c6d1e7aadc1a793712058af68c3a7c4fd28b469c4d7225dc9ec9e3165cd46be5abe2e75ce6d9d88768eeaa6ac13eb42b863d31a6ece8643252526ef96735a2776bca927a19cd51ac011e00426c59283743bb345d6eb250ad687926ed9f82704815811899a6cf045dafb599f127320ece47a58ed93a13d64ea358b2e6d96cbd354d7724a7320c4ed6871030dd98d364c6da39d344a72b96b7076b4398f39cb01a7e5c77a1dd52559e939d71174bd4e98d3c996da3d8b5bf4caf64edab9c8852e1ba5d2d5e07488d4e649e1fd31db5cf2ebcd38a442536e5d009dad8c8842273b024c07b983eeb90d93c43d1134a2920f8994d878fe492421165371e278b163923964b2ccd39c8f4b02c768738bf6d03da6b9817334a817c6d766c37898d38cda6bbb17926237cb85e54e46a35eb974f1a6730e153878bfc7a79bc1e6dd70aafdef0470ac32cd7fe729deebdb6f4b41f56e3))) (s 117 (s 91 (k 5 8 3 4 15 0xc35b2c4f183c8f796e741be0039087895217066936c76b170673362b8d6b421ac4440b11af3b6bd68b97a1e57b9ace169b546da74904c8a29bd5cee46c57aa8663ddf2a041a697e82e42e76098aba8665cdd5968872764c4f6bc5260b746f267281f14b4d99b6d0acb2e703d88238606f1327d74a1f84a7b9e3a6d9efb913d56d5e2d03e07012ce6b9782f6413856d6a9c62928ffe403effbc481b9086fb7cbd0db68157ed0b) (s 131 (k 5 7 3 5 14 0x189e2e4a0582db1c2c71007970f315d3688f89bd38ec6c9fc88feda3407e16385b3c87033840e1ebdf3c06f19a9dc383555c4ec78b482771db47b85a849f900be5bc5c1bc2d9ed5c0f99a3334f01bece048ccaff2ca0df87d6dc83aad33120cda86969abd881b8d3858c6bdace68d59c0b4b) (k 5 9 3 5 17 0x42b8212b65e486a06c90d757036b34e9efbac5698bbe102dd1d93e9a5dfc9b9d44cd0b35b05de9e96163e5fa22a19cdb9c8dd28e3349151c1c6f0dd296339b677e38f4b2e7a6ce2405fa68f6912c6bf54502467e9b00425f564b296382d13ec50fac6b11a05b6db4f56c4ca7b2427b8b4f2dd6ef995c3744e9db885e963b54f63fef2e7c3c4814d719a7b6d8ca6f17ea6238d29a2492f5e9db8858d30cda589da7c9872d4aef5648bf5b8e5589ebea87c4fb6c0f73950dd28e7802b4d9da589e97697a46e9402d95c7de5ce4603d529bab64e32e617ad13ec6332da85c3304e9cb894ea681f2f4a6e71ba16d17712da68ad718ad738a7c65ce872bab78bd501703bee9bfdcf2b9594d42d76b07a6f773d9253d2e468a37f2e825da596d13c5227a9f234b818cc16c9f868109685d5f4a73d60e421bf07a5c81ed7c339b0374f644339ae38756cac68b8b5e9c4cd8e34a70aaf1305b208609e9b85f2e8ec84b42d669771adac6988c92c790c5d06b131619162351ba779e01e2351bd062e4a05f96193650d7209be3f4e178942c88c4f87d5c2d407c0ed367a0c5d88e6957ca6d531261da44315b22bb2fdec4c8680ace1764c3e188d94b0d8bcb1add40f812a837cfb5e2529f4dafc85c9729a5a0236b1bc32059337da07d9634c52c5c09ce8ac5c684b06ce69eae1c8cae1be21c3cd1e7ee25da5888a86536078bdc6f0cc7fb909e0585a16896bd96ad78a01ec471a53d2c2b))) (s 141 (k 5 9 4 5 15 0x113a7d77c3ded13a0ed3b85c5e2ba11e6c579173b55a813305c3346699f242335862bec16c0dce6b0edb77c027331586795ba604578cf6d4e66921cbcc09a5374a504e84366aaaa33b55c7d09a3de33e9b85676aedfaade4907a005b0f56046ce19e5e8993f172e43d592596c6edcb89ceb6d836f4206f378805e0983fae604844a70984f0b1a6da1fae3784d1dabb7ed1e8580843666bc2870cf2b6ce2c0c090b218edb3a2a70850c561ba5366be46f2e4334a2730cb5f4381a3392c525dc6908990bf07790a56351ca8f6505b668b8b8f0b6f9655ce74e45337cb5c88e9263fd696db589c24dfebab367cac75e79fdb4e98164ba7f571cdbf6d2e61f13664319b079b207d9c2ce444040b70769745b65f673bb950c0bb6971594b0302c1c176902453124cebcd24de3324feb8a38f2ce9796248cd9e570cc92c364bfde84ed28b6e9da6b76e5bd3a4a6c0e29c8d21e782d5196629d505a253305aeda05c27f8110ed60783866bb7cf91eb05ae4ab85851bdb90874a57d82caab9d2d9f03e668ccb691c13a5ecffb42281e255bc0b5ee02eeb9c3f130264c8a01416336e855f4d5e49fd354fc2ec4d382dc2feb021b342c4b) (s 137 (k 5 8 3 5 14 0x3140f4ee9983d2855034ca65abae7970e75fd7213d3784df765abf26ea99bcbb00a47f5e4f6b4641dd2fb5cf81edf85c97696af5bf2a1ee9911c246926b57ba0af1559f66e98b6416de2f6d6a78edfa4d1df6d02d2ca659b9cf576af5f938ce28f3d581b5fbbfc0411d3381aa825599a9b2d30f7de6d347b916ebc5c098244e5cc7385d5835f46392493fc3f2b37e65fcb477e717c0e97321c0de217d85c453351b93d9b94d9fdb64e0e990e65b72f2da1dec94ce46235519b5ceb6c2768098731a70b6484d9d6d02073f9bcce3a65ab81856ab81dc65932acbe98a3c2c4b) (k 5 9 5 5 16 0x53942dfa75c184b8e46acd780dd1d1869d7ba45b05ab3e5a6c5e7b5a321bc0ddbd5973b49a937c10c49f275dca1375d068cf99ca51469a2d1efe4fc4886da6aa10ef740ef2add010fc807345a73614ebe4fc877b584d21bcb5c68b6f243bdad5bdeec39a2fd7adc6ca17fd85622b35e20a1b5fab9712046643866937c8803859401c1581a33e6624eb6fabe6ef6a2b75e38daa07eb0df14869560edb2d5cf375c3381fac370e7b5d3334c29138583bb33af3b60f29b01cc6996d29e8176132793a74bcb4898d39103c1dede737684233c2cd6ecdb3ed75fd5e51e465cff8689d369b76a7d37cf74bae1996596c1167c774bac66a64798cd1a655f4d03f541815d360b62674f99a4db9f95eebd4baf6fa670305ad99c87329e9b3848f73a733caed7aa32f86f6bd1ee15ccd19b9f66dce46f6b6b0cf9995e1f72a1b87312f54ebc1ed3b55b4db4c1f060b44839c3355ae7c83ae0b6c013b229fd733daf0bb2c66e1e334090319b079cc57c2dc65973c276bb1a8774d70b249bacabc7e4d268ce36093e5a2a536eb2af1f2950d7e5b23127b5ecd06e87467039593e1725a53)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x81800402000000000000000000000, 0x200000000000000000000400007e000020000000000000000000000) :=
  (s 116 (k 5 9 3 5 16 0x327b6cb4ca1ee4e94cbb4d42c16d965366b21b4db263996993afd97ac0e649953b93cc94d726ccf32a9fbc169d39a608b303f84cbdf35ad049b57cba7912e48a3307e56e4cf6f300f4b6b7216b49aa5aa1ebf9bf5ced29cf5079d32583ccbee6b700ecb21f292bdf34038cb37e582ecbc5ef59ba20b42fea066b788e865ed241f1600d9682d3a7f4c320ef132ad322ccbc1b64eba4dfafc7b2c46d17175fd8a71c86f1674f55a665ed2fdf871500190db275fea56b8736b840a7e64d76ae4868cecb42726434d54f3a63378acbfaf48b1fbb90cb92d96b4ccb0208d53c16ac1fcd1ad679675c9a1551198d750a69870331a2da2c6e65cd6f8166697bfead2fcfc4d66b48faaf59adadb95c53d5ac7b1ae39af34233cb728a32f439fc671c4664ecb058fecbdfc404e26917650c19b67cedd1b6d22e0bc4810c685873) (s 86 (k 5 9 3 5 15 0xc348f870e5937254d92534abf96bb4cb1cf5f67bde1ccd6957454527d8ce01bdfc564dc02c6734f1c1e79a4abbd79e6292bce8f58052f4b2643b08b4a92579b2c39e2c29d3dcc5792dcc57eac0acb64cb706c6d9c1bd7f933c940765c5c8dc39524ac9e3331a55fcfc1b8cebecf0e6b903de829b2aa73b6d9b26780cc8643b32639d85b54a67d427a2a5455655361a7b447733521e2b96c33a679a28af798ae847db07d110cabe2ed4bff15e0fa57e153d5561d039ead259e7834cab751a64032ad46957c5026237ac29ead3ae49b0f5f64ebde5ebf2f14cbd73ce06b5ea360995314a2cb1eb45b45ead961cca7a8b7c6235ef8ae269856755c524ff05e8572fdb0c8735bed31b3ccab8e576e1deb0a629b3de8318a6d530a15f33723ebb706f5c5039bed01c7c9390af61b8b91b01b837acf6a9d8ac990d0b) (s 126 (k 5 9 3 5 17 0x355eb0b01387ce0c66e9e6b3377f41a2cdab29a1cf05922698cd3c5f8ce6a2679f254b61aa571b7cef37e7e99a2f1cf25eefadc9bac14ba5de290330232db4fd0fc66ad5bb6fbbedca6a5acdc229fbcdf9925ab912c8f2e5ead31aa5830abf292cb9b0db1bdcf3e79eec3586ef325b94c49b57cb95d9779e0d94c66b6cf53cd6b930fb9f1cf30e635a8df3fbbeb7b4e5770a580d9db87ba48362fa06816e279a643b9511eca52d87c3473aa787330359e5bbd0d6ad96e53aaee572af162964c1988f540f8503b90aac9e5e207e2f4eb6ed7563d7aa2a817e5a8d319737db1ccae6370bfd9b9dc1345dcb1359aacfc6696acbc0f000b1ad19afa4cbd19af136b9dced722956f5cfbbee72fb05ff6a06704dd2e3dc94d9a6d4ae78c16bec805b0c66bd00d2ff90c9b502499eab8ff5c99de692cd59e4d6a45f2c0f35ca683719ad5b5361e276bfb32f0a6640edc9aed5f07a6e9448605e0e0b49a5decb556500cbdb27b150de8419154abbbe99ca910a09341ae5e11acf3b5a540cfeb7c9936dc56a066036267b48f27924ab97060302e8b25b88b392959ae0dcd65bb57c0094ccd4154516e2169ad8ef73b55b45cb305b5fe3ea3dc3d35671b5a87bed4e1a2496e1dee7b05c7371cb85eae4d56e9dcb21030655c931b0f9699723e149f6405ad3) (s 121 (k 5 9 3 5 19 0x7a837e18f978f97b335f2ce6cb4974823ba31be780131f231a842e76a2dd6d9bef93fd8557f4a3395dc08e55a9dde092993566fcf57e6e9cc994d13e16e5aa4c5ce8afafd95e643559a4db9a255bf005ca0685ad30cc110da3f92dda6a1a9a26e81681c0982d8cdd784b4d9285c2dbafcb7c50f60c4baf2e0bd1c8d5aedcd151473689804a1cc09e3abddcab94d0e6d4c3b20536542e34a339a85c92c37188deb21adc75abecd3b2d93072da55d59a17e178c95556f00c60359a1dc154593b9b5b74b2a785c8da3d5b852dc5a64b3c701c0de90ec08d66dd78c49a27a95dd6acc600af6fd24c43ca89a24ba75adcc2c39bf3faff69ad0179de677352d6775f9d0c419ba92c86d97058d772ba9eaae2b9c645f41386ab67cb329b9b64bb203389b137ab52ba8ad72b992c16cb82d87d9dafec2adab7a995f08a5a65f884ac47398a54bd660b94165cd46e7752d6f04cb43b97e5cf739e2930cb6df7f3b88cd1fd9965d901988cd214c26628ba0261f129d67d20a30715c8d7182e4d7bcc07325819a90c8b13edc1992e1dc4f3ca72b8760c5ddf954b22064acf3bedad32ac15986acddd60b55998737af938788dc3eef18febb4a9e19ba93d95eb07eb7e60c86ab10a87d775aaee0cb994d6990d425661033ea2ae8b) (k 5 9 3 5 15 0x322c0ce178b5a6d9664e5554cbd978b64a242e076929fa30c969dadde931c333da2cd09c9be6efe65dc9f5c95a6d3745119792ec84321a236b7e67fac08d90e2d3b2065c9645585306969138bb28ce033fd769b493ef16da429d730b623d60f1fc9fbf8a8bf07b45925e245303208592bde15c098a7ebf150f944655b64abda77241efce7adf96eb75b336eb6ccd506fc7b26cb2ac18a705e0e66e5f7b98fd3b7014830a519b73eb1af9519e92a64b72bdd157fbca81982fde3588ff31c92f81f38229be64be031f5b673be35faac201b957458a788b9f96035ce2553dd09e2837a2e14afbac1ccd9ee271ae2be0d35726190ca3301d1f4b7d207c1dd76340f0465fb38783e882988dc2ee9200342cabe2d56dde196ef1482d54a86b6692340b09a165cd86e1743d09b0d06e8443c4764dd2070a62ba669b6d0a7e3f4897f4850aba2c469a4afcafb257c0c4ba6b5a98101e96e1321a16db628a9c0dbbc1bf9fe3679f0aac429de774e55ec88588febb4f640b80c286942d958f6c97e464f31aca6e0dda00f560f7e717aadcb2027644cc5e55fd2254f1573a783ec934f16eb7945eacd0bc1bd7d9c23f1c9837ef95baf08a9fad72f84650166c1766e208777aed33a37cafaecb54ddf8e9f8411f58537495207cd72f03e691cc9e930959e215ea893a4fab3fc0d968b7d93a37e14fcd68e6d7315c308784d0b5a6a3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x81800600000000000000000000000, 0x200000000000000000000400007e000022000000000000000000000) :=
  (s 86 (k 5 8 2 5 16 0x19a4b6cf723a7252b35cc98dc284b529b71ebe54acf69d0f6bd78364b1e12d41d930257a6e689b83ced6c9e4d25b34fe7ab2cdebe1a0de29ee62b8abd694e399139c9bfe8e0a439cb8e4310f76a8f962d863372b9a4eb7a64b212bcb3abb59a05272f43ae8b4aa4bb2dcadc8fbdf2cf084b506c0af74a878ae634c6d96ce9d2659435b82129bd71cc064bdc631c555865de99d76ca0b264b7bd123d7daeac326942ac56c1edcc533c35a049e5f315a4b5294cd5905bd694797a6e24d7a47745b9cea9cad4e0b1e633429ca94c569de3ce8b15affe73b9158cdd0f792d4a25157a961a94e8beaf8b) (s 116 (k 5 9 3 5 16 0x72dd490ccf5348853fe24ef940b5ab9182e90174e073a1be48729ba36a9c5d25c803b55e72db2c56cf18da9663a9af4d969246b13619be7906e2b19a74ca2cd8ae39c4dbcd96d297b906ca6741f58288e466347329e99e2d32a798ca6e3753e061cd198edc6e04d3da6fd41d96fd697230ceb4dcae0f5222dcc8b8cc146569dd34d8ee49b8bf4da729d1e12ec5e25c87176a477a43352d32036a8218f06cae435fe455515b820b8351f1665c92473039fa3a60c076bda3e36da7fa6893a3ee94b45b89d18801fe68889a57bb54e41f8bc729583350e51694e8657d1552f2b8bce0b4db9845b8585f2a89a9eca44d16e886fc5d966378f86cb1254dcbc8f1d723fa8d9b2a37e4e9033bac19aa3731c64e6dde8cf920cd0603b4d1f75437894bf5020300644657210fef708d6895a2b35a9f1f634e6dd6834a8518b9a1bd7cba7e3d69a0d8a2d04694dc66b5c865fc24d85acb54e0fa595e8d8ef8066c77827566119d97cb1de0f40ef6ac062e80694bcf24cf414bf5227c9054ee24dd40980d9895de4c02e0e369871f8e2f97e9a82415be34a65b75ad106c3) (s 128 (k 5 7 2 5 15 0x2e4cfa4273527fddff9d26a35c99d41d3ecd1cc698ca699e057729d3413d4d4a2b39192ab0e9acd7e2574ab251e4d3da6fb754a727ec9d3b9b77a57b251e5653d9a72ab3eca574ab251f64e9a96bcc56b977a6afc9fca536e7f559a5aadca750cebc5c2f1349f333bbc132eacfe9463bd6aef57dcc693eb3fe31f8acbae3224c5695170c9a0f8b) (k 5 9 3 5 16 0x1503f142ab40ba8d046d3adeb14af722ddc03c672bc9da94bde0a68e1c3afebb5bbec9e29cd7a1d359a75e3992d02e57ccd3a72b5b8ac7a1d78e603eca9d01d15e74156a3d1d239d5764ee32be2e0bc3a2d33912e5c76a7422e91de9f79d0eba1b0dfbd568d6e5588936a706797901a0f2c86ab3a8af3ad49fa4ce45a955bc595f2b40fc4c5ce9fa81f8beb51ba516a0e2c558be272f24c41b9e00fcb65a13c6ad540fadeb2dc52e8e75e0c5466f5ee78140ab31ac43a60ce8b15e3f2a156e838f6e60d1c1a13c70a34055e0df3d123e7f503bf391a0fac1680731772021905cb3a9a8cf4d71a8c74b437a70b2a30bf2f0c76ad503a1f59d32e60bd0cf490e3d286e0f3f7a4dd5a41bef7a01dd769cafac93a960b6d2e353cf3b4c9fabb9a97d2d7aceb5260b77fde54072224d49b34e19f7a96634e95b70ba9f95f5cf32e68b4851fd752559d2c8e3bcb9f4b06623356a3c8093cf295b674ed41001d4a8eb25c0d33437ac16e2d0e16a5722764f926281e7c7257bd23fd96ca65a03222908feb5582e2ceb29bc5b94ab27d96af14b9ae046f582af70586ea589cd6c5fe015c6acc1406cb83a4f17f5c8c66c1ed3d595ea1a15c5854f514b4bd4738c982bd80cb6ddf81a56957147ad495ff544df2f981e911352c66c9c18837c417154931e9716830bee5e94a400d2d5e2d85ac47792f419e568c0e3e684852e06d9006b4af357dcf778e7c59aa96633a6c3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x81800400020000000000000000000, 0x200000000000000000000400007e000222000000000000000000000) :=
  (s 141 (s 116 (k 5 8 3 5 14 0x8362fa215a2382ca513d6c1b75506f5424cc7d62b466c163360fb6dd6d9a4a56eed6e54086f91d22fc52dbb44eeb44a50c02db6d96b77a34664915b87b9ae801690248a6c9304e0b30c315824a224c77ceabb8dd42fa3a26abd64415b7ddb9e9013849801b1483d28cbe7e118efb60a94be623b2c72ea43badfa261bf33e857b65e5a0dc67ec2099288f1a735cddf48b3043167cb1782c1fadce9f2d83e6874e4d1639a3d7581700668f95ab009731f58adf2e59d33f50a6fe6a272f7abd7c10976a6531df6d152b9822d90eecfa94bdd88d2b) (k 5 9 3 5 21 0x451a18df2f9387e4e1e0b425df790ae2ca2f8b74f931725befde46988e17ef0792c37bef88eebb2f92736cf1eedb6c47c9a2e1ba0c56eb4fc74805e5c658bae62f627568c0bbf1098d77cfd3c662bc2f9fa3c1c16ab70f1cf3f4f44a2ff6c3e507c5345f3f46c3bce9ec3457ab527ab45ae5a9030ef37ffcbe02cd4bc0b36390e689315a6694c47ab62f85be79576a61bd1d53bf5634deb39be53dfb39452e158971de6f55b28cc24ff96b78ad26d96add5b3c1ade13f282f06d9a3c5fc902de85cc93a05c092f39bc385f2d0988de3f57c349300d6ae3343cb61ba58b8100d01b05b0f1b3f94d626054592d51e484d580cdb3478be66a7724f91f4af6c37a6a4b7e6f93bf5634f968fefc9befb813c265ef4024db36a44ef6b33764500dd6679f201369a56232ac0685114bb833016d1a6d3563d34546f5372f92cb69274196313a562c02e56b16ad1edadeabb9cd88af7958b4c79473c3cad95aac92e8b6260b4686bbddd30583345c3f73459e6a42c30c33a6abdc166553714cde801bdedae655b2f0d24ef7744c8f76f97acf79838add32716494edc184b195acc537597341ae9806cc523df4a05627e4558595e344cde0b2321b55f8af2df9a1324a37055e6499172a38c370674e86af7be50c268b27c26298b019ba5098abe6829302f2e8b25b0dc590a083724d6391b032a76a0342984e16f92547f51a5d8160937db626f06e89cbfafe1eed2dc4bdb1f966cc76d86a4ae32b964906eefbefc97b32cca5b97e58367733188feb)) (s 129 (k 5 8 2 5 15 0xe514edf7f4f7790db2d3b0d69b668b957f9faed37b687634bf5516d97a3cb372ad54af7a54ad3e5a57ac8afc273402df6beda2feb519cd22ef589578ab4d064be79275a07bd0b88ac382d66ad37cdad0fac7247a802e8b3a68b5e88b98dea61c5de78634fd6efa295a0c614348f345d133cd9266851674c568e7841f348c90eebe5bff81019428b2268d568f22657d63cf868adb27ca3b48776445b8aa31e15ec89a26cae6a5315b2785518f089be6b97df9bc56c8ed204a35e795b26f2f5d4d538ed86ebcc2e6321de64bb5120abd655a97e34cf23578671a7b304df3a54723b50677b40ffa538d2798a48e6752d26bdfbceaf87391da6311a67ae73931a4d58c77db99fab87eb97a737db61be445b51d6df5cbdbad75a43fb23ad8664bba9b85df6e4819d5623) (k 5 9 3 5 18 0x657bc7ba04ae49caf27b8b0f0119d07995dac3721b4d538ad41dde9b4ab3a733c1a3356894e99c0c768f784e56e95da3dd45a88be7cc52ef21dcc70e19d6d3ae44e76c37bcd3269f17b36a8896bc5a537262b5d2a3bbca917c0f7fad26a379cb0cace9acd1ee745a78b487f7dde3877cac4785a2d72fb9418e505e58393f19e43b8f74094c59ba53689384bac9f669d3cac4fa874669b529c0f66c1e9688c668c21a6d8033db39d71195e1725aaab12997d17ece4e15faae5755e0f6cf565df434ab4a7339cfd41e73d547ecd8055c397d96995a089e3d6cb53397dee81d13d9b4b47bfd756570cf87caaa0483d13e536f0cd4b15b1dd4897aa13f5e56bcf76a103baed6ac0f79d199aa9b3b52dbf5d9359a05c3bd9169a52abc2f97eb924af60c33e1b44fbcafa6b7e9c3169a2503d694aac27b1dd4ad7e8a435e624e6be55a14da214d227b945c668b95c33ece5e53639a5311aedabe186b586b5dd5b89344f75fd6d360753ad97794a6f5c0dc3fbd5a54b2ae6bdc977b4ee7e9e9b8a4f73f40cc46f9c10594d52ece56bde172fc2aad69a8cb69cdbbf1688e19f2a3066cd322645d9afcb35d56839daf78d32a6cb5b8f7fd72917a208e96837f2abc16a97f7c2d5eea4f5f2fd2915735ced9ae25db0ca261f37f17d6f4e1e2f7de636b0f8b1a64a5c6e0e4b977b1e8beb65af58e7811405a6f9f2abc16070c463421b199a12679f195683551af03d25df019ec7d6f4057eee42a5261ad0e9853)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x81800400000000000000000000000, 0x200000000000000000000400007e000222020000000000000000000) :=
  (s 97 (s 69 (k 5 8 2 5 14 0x25c0f514353bcd42ba0d698af1f02d70aec523c58839ee5b9888cd62fe395639aafae2849abd4a16ad7fae1c10b9f8dace136643b9e188d06a54d69cda6b93887255d5e2d324fd695d1647da3c79ea6923c2ad19ad72364ab2e6aa57f9251d3928b01e2ca65c00f74677bd03f0619d3318cd19a87f2e40656b954d6a9005dd6807bd0e9b2d5259b75d10cd41a542d060e4cb8046674f578f5e1974a5a63cc8b) (k 5 9 3 5 18 0x3bd0df95e4e5a72b5cded81a5bbb4a0019d63b44ec7c095d4baa47a9c392f948eac66b5e8769a74c6baae7375fd275c068c9645bd384a55a4786dc06e4cbf520097fa9d269cc768e747bad1ab4b9192d4e5281e4fcbc6681ce89ccd9b4d19a03c192f5a9066af51413ee51afd2491df6b506b4f4ba9bc4f5537ef366eb64ed6a0fabaae325b4e89796d3a00eb9fa40ea95e530f6ff159e3d26eb678d5b00a7bb59796d50fece829198cf53f5a3fb4af4992c776aca7b1373ba30977196ac069ccc7c3c493e4e3e566d16759a74e3cd541b973d68dea2d46b508dca52b565bbe9a73844988d06ff76ee837fb89e49cba2f074d2f45a5bf1de8d111ab34b53a9d32bf1b93e58a129de60c6e0f46833fafc2771ce5eb9c5a4bb8a18fbd56e37f1c5a731ca7762e69c2dcbd2a73814b2fc677dd7bcc6fed96f8361f5a73dcbdea9fad8bd180df2be277b4d5eb9c1e57aa95d173922f14ee672e77dd6cd125f74c41560a3b6972b8e7444a37daaf95f8ce980e86cb6fd9ace83bd32f479063942ba6a479cd2edea3bfc98b223a1729996fd06bf7c542d76aedc6616145a64ba7bd7eb64cd69d315ae4f73b931e920c068ed2e08ce9ea607996dbaf45fcd41a56d592f31b6916c72357592d3be45a479fa9d3cafa6e302989d272653bc5bf782d0b2eeb45f59d70347685047f7954d7690ae5c418aaad17d8add63ce7274c977d34bba7206c53e8e943ace9635d2e6ed3a6c555b57e32db89a2d024c552b2da69add8bfc87617d9fa7a303a725873)) (s 105 (s 79 (k 5 8 3 5 15 0xa51abd761ac35a7e9c1f5829be20e7c4d8cb0d69c64dffe921fd735aed6bea6a33919adc3f835a2ce9a849af45af595e111ebf4a5679fac86fd29fd2a729ea30472311bf7f51d76580d13af14b973c743578aa2ff24a73559aefcf53e5c7fed5659d6ab45d78fcd5b2e6b61e2d3286fd7e7639d3cacd6086a4f8a7e8cbbfe9464b4474f8b1cd1f49fbca98b172faa46684e1fbee8b990de5ebeebe80995ae64716a4e339789e29ca1fd13ee5623fac73e7956b974c29cdf875b5413d4b25effacaf8aaa2bb4950c78d8641d1dafde89ab55a22dd927ed355e0c066ac713e89fc31d73d596ec1e2c698e796f2d4be6b0b6ac82ed8aa60e4af8be9954e66d5351861dd62d1fc469811fd60307cbcedc2fc6bb60bc02e911d33e52abac46da7ce8ce27c5a2febf4ddec3e969d97c3) (k 5 9 4 5 17 0x2d6d171ea5eb427137596f1e8590dab06eb73bc70df22dfbee8b768c5f84d5e6dd1a2342eb9c1e93e18ed1c90e7831d8ef83c552ce88cd7249f2e1fde35f0db2fc70646d977541f5f0dd507de8cd09d4d4e3a7872353bd250233426a4f9795a9fe7ebc19d1d6ef42fa5a723e5b82efacfadbbc724ff40ac42f06434519917036881b867eb09647c8b7dd87441c2db4fd36ad69b299fefb4d170b74e74fa5a78364a776a13fde7b5698d75592626ae71305e7324c50a909f0f9472acf4b82eede1d53c758842bde90b0610d46bde749e634d567bfdf59b26a99e2d37aa5bf7952d1ea6b91bf7f553186f732ab4e1c9fe2baafa9bddc6f529e6d5b2cf7aafbec854f48cd06e9abe78e956674c93a5ba06954b746e6a0deb995cd7534af29b959d361c0d6a4e22d7da72bc1ba5872385efeee54a3488798e72717e9106a79b5634c3205d86bdee45a1d006fd6846aed2275621fa4c669295e25d2664026f79d3e80603d50fb698d5fcda6006bd11ddd9ef1883b481d16a0f4bc331521b8cbddda619d977b50f7200db2156891efe5157d709d3f1f0e06a996f591de88e6b86c354acbb8879a6ae46a97c123ecb03a62351be6d27fe1718c8dd829699753a4312bb4ae4dffa5d190cd07141aecb7c22160b5597c331b5b5298a779d0677f3483d3d2633db2f8b3180748fc743cad965df359170a1746f236469bfde8eb54cd6c3eac06a0c5af7a0a9beeab225489c67a33dbbcc754d7f920c16ab87f58a9288fa9ebec98aa3a635a2de622d357ae2885c39da45f756adef1ad16fcd8245a8b699916f49f2a121c0edd990590f8bada49b3cc3426da3349778ceaecbd51054c69873)) (s 117 (k 5 9 4 5 19 0x7294691c0f303b79689be6abb1ee72f4655e5dc928c4e7431dad7c0c4608394bce950aabb3ed5ed4cbdab523b50b21ad359b436bf2737add52bc7d6ebe3ef7af5ac445430e6a90cd97def435da46faa467cb4421c0ebfae7bd7d7289df9f962b4b165374c335a755c4d7a55fac6bb1bad9f13432db47b4c0d4b2ae6b754489ec7434b9bca1fde8a277af13834b7ec4f7cd60dfae86297bfd5af24d8a7d50b8a586f5fd65763f2dd6cf2427da9a0cd72c313973eb05b67a71eb9180f150f554ef34f16b9597075cbe62b8d78dd2a6bd8c6691f1b4a9695b54f01659140ec10c63bd791124d2d7832cb2281da68b91077f8901be46bb1a33419a9ae1097b990ebbac7b4a968cc768de63be706eadc01bf7e16948cc855e235d743dfe913fd655d5a6c369a8c46698704f2bb1a2ad3eadbae9aa5a7a375fbdf3ddc97cb0c94f7398ef639e5653dcbe388ce69cad8210ebf5ba6a969e8d39d0ceb7daf4a11c10eeb1ef1af97d4af15e49d8e69f78f580c8634ca7a84941bd49d5ef1bc69989efa94a4f71bec70b58f470743854ae8494b4f94872ac110bf5065bf70695d564dddcd0fe6a0fd48ad355a16194afbfd4ab2e78a5c224720b54c1286a6af067eb1dfd54b52623e5ec95ee38071a7ea2729aac0ca52b239af35cbe6ef6e25755ad321a4d5ae194a03dc955d4da9b83918cd85c0f5d5f89c4b9339b87afdc8d39b4dc39066ac768ed5248c3295b9f1e0c850c86aaa9791a0583313aafdf3dd886b1da37ad3b1e56a3) (s 69 (s 121 (k 5 9 3 5 19 0x7a60e535014d4144ee6e528897a0e1a2a3781b7f8e83388759f49a5f55dd3b9b679cd53d920c9628690453d8258dd1c352a26558ad7f6dfb073620f29d7f6ab159cad219d529775b7316a9aaf7955d62a3ce8b32773698643db3b72f22e5a6e64a27b37ebff219f0e86c314b81e26ba5e9bd955664816372e7696dfc997e67e689e2d867c32bebad131dec3352e07b361bc1ef7b257b6d3e55459d0c9d0d59c6db6ed7fff907b6e873ae628f1841c394cd168257c3cda7b6f9f4d32e942345bf5430eed56bacbe0ec31a2b28982d45a64e19f8fb3e7f2ff9a67d9fce5786533e1acdbbdd68b956a5c1d0b9cc55a6eb05e88f12fd43f4b672bf5bc3b1dcd50734a693efebda9becacb6dd312abb19935e7ead368ad7ab5ce90cd156ba0fa755d12d6af32a7e63b63682d0e4335e2962a8de4697ec1d9d455624d16a777ef2351874c44f849ba5d38723de4744bfc345a35c777499cdb6eff03361a8cf96490b4da9b44b6c344bb95def28468b4a69d660a6e03047b467061c0cd6a7749b5463fbcd4eb560b7ad729474c8853a12a8fee5f5df969566559ab09ce770670b4abf3953f067706745b2b1645634e99b3a1bad9fe357bc149087af12add34deab9d32e13757b907cc61cb6a9384956566b55f0fadf25b7dbe56f9aaf9613f59d198bcd16bf3a2ec603) (s 129 (k 5 9 3 5 16 0x6990292ee7b68b5a1d7b5e9bfd49068e1d00f322cd6430258e7abc33da75c03d41e6bc279f1634ca7a234f220e7697ab4bd70e41d7a57391ffa06747da4b99d3f9a4f83f71d07237816dcbeaa14ea0681f54227c3549d72e20c19e2a4c47cb0a0dfc51126e2d46f0c69da4e8071dabdc9bbc7aa46745d2d226a449ba7bad00ed96e0cc16cf21dc75208c79e2f7f30cd0f57cad29b9cf56cfd2c56ef8aa2e8f37386b4ec79b5af1da2b8b9ead1270570336560bc7263341b47e5f62f42a3cab24d1ef5c278b27b75daa8f2af571b95f68b7af8603255269bf40cfd681fc627443aa5e330651675fe71e22ade8698af4d54b198334faa45eed65cee57db4d87ef562ba5d38ae4e5aef2bb17a37f1b17e30ce4980e8bd562c79a6da51e7393bd36b964b95f6988e26d5762b9ab344b63bb69ce48b82ce6b9f45ad0e9d0df6fde747da442afd4197594d03e1156d93853a7ea073a7ae0b81b546256519831069b4af3a7d7962f8dc1983a8226d95f44fe3bbb499dd3634660c19ea372bdea2ff5ac5c328745fa9d7fad0a4bae934c9a7a259747f8158bcf6e8eeb1e78fe49f15ff584e06bd20c16869c79bed1e0d301ca8734f9701a773201685be6cb9d68d1dfd6dcbc2bf2ace7c729ed37f25266329a43856afb6590ee1d8fe6dfec7ca378e9c5e6ca57849b910a870a3dcb97dd06755c4daae851c1a623c503effae4e3a914fdb2bdd19dd7baf550b81a07b735a6a3) (k 5 8 3 5 15 0x18b8d728ff276349747c732e8c2bdc9a69971201ff5459d305b97e3236d9fa2bfb47a8b81c7326239db07c65a7536893a3cc9ab329b7dd94472b46b94d818708769b6c0731999765e1073db02c68cd06d45b69bc1cc827a4c00232eacd0b4db47b495790d019b169eb682b0fb307e0c6874dd30705e3dbf4efcac7377fd9b47bc6ed4559ac53ea1bb579743f5a3fe5fe563a2e768afd69b60e0560ab2e70a43fc6197ca461d74db47c6e5591603))) (s 65 (k 5 9 3 5 15 0x8a9933c8b3d16bd4837d5794f49ffc3b1aa55374ef6a73d2f434adb6a96a46948c754a365bb54284aaec77b52a861ceafa2a834b76891235774e931df061f4b0c45b2dd40d75539e1993b2e06d993dafb1b897acd42f04c2ec68a1ce9686a9773b9aa4e0795d6433f7bd48c8953896ed397ddd3bde74fa3bd286b7c855e57634c8662f1e0177bfe8e995e3f7bd1d139d0e16bdf078ed7bd0b2551f515a52d3bf51788f15efc511a2d32694a2e060345b67ff2017e254817e1492db15c7745b57f0a2f013ed13670cad2b15d23d0d4e9578d13edd4e88b49f79ff9ba91bf5db0ebc2dd688d91ac33ac0795d8e96812c91698d16d568b5ef2a4cf0a2d16a568b449d0f1345d122bf41b35b51aa0eab248d7c5630e6db5d55205e59b53d76441bf5b29574b8a64c060abdc07deeab4ca6b1f0316574b628d68f2ac429675d6d32f693aed3e5d8be90c803a5ac05752d06623e1aa58b870aa8fc5b2c8ac8838db845581d656d16c4ca6c7246b13eabb96d96783e541b0ce9c0e4b) (k 5 8 4 4 16 0x4481f82a7e680c17864fba9a67f654dd2e23b0ec2ab4e6ab0954d56e4883f4585eed35a9cda72dcd69bed2803cac154bc8d2fa8e6861aecb20602dd74cf16b973334a9753d36cf3e8154bc8d28e61629e67c3a2719e39cd0617189e827a2917d88efa783aaf17bec87bbe58b0f058a4b9b0de38d32dbc7555263411a2df7023dec368ff678474580df38769a2bf5cf3a9ac5a90d70374d5ed3457b95dc7aee8aa99ced73f99e2bdff47445a49f8c8dfe18188f2be5c5bf5a730192740fe5fe8e902ff4b7ed1ec56b969cd2ba1ea538c48b418f8b58b86694e29744c169d11539b1557cad93a629c3d2b19fab1635e2d621bc49873))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x400081900000000000000000000000000, 0x200000000000000000000400007e000420000000000000000000000) :=
  (s 129 (k 5 9 3 5 18 0x18c702bb871ac5a334690ae417309a15d86cb1b9b79733aee6a24796659c70e0346f764696ffc66f7423b5be7c2c74e7737010d798b3c78979fde16cb33acc789a9cdf2e400cd2473ac7805c264bc0d62cc62e76267376ff2c17caa814cb2c7b016e1cfab34d1c86d02c883650dac76ff03998c6b04ce037ce3c62c2b9728e058a1c2cd6e1261da839e79262cb3e71e222331b8f4b348b7e49a429d0d558f6248e172f3bd387de463e7b2ebe431324f57eda1b17b5fe42b4f24b16bb65b96589ce58b9190d13f34aac807b90d78ba3c39127e341b45c0d11b8f1756acb3b2df02330af0ee4b30ee82238fbb22ae46d86827dafbddcb3c02cd94b37e5794dfb98fac809c8de94b31cf9c798321d4d2181c663518ed43e884064429f4ba4c9f698629c3e2f6e61da839ca07fa47945c33ad8ba5ac7c8d71f1ebfa87ae74f11d127331d2dfcb70466cd6b) (s 105 (k 5 9 3 5 20 0x16682397f019b7de49204b61ae5f21dd86c5d5cae0559a42d5b211883c04ce76f166ab9bdfe066774031596f83668e59bf3259e017dc4dbaf8663c575bb7b166a09bfd4c43866c9e062e46192bdc8adc32d4fd48efcc4511a867cb700cd688465d7844340f47837dd4bbf31163e1bc74501d96892abae3e344ff6dd00fc66351a2f9d17208c126a8afddab90c4ba1359a5af35e18560872e6b5f8ed70341d6de200e9aa0704ba1232e64dd9e22957647b4c33546236351e2d5cd519c18b5aca6d8e3ae6f7ecbc2c60325e2cc675a28b534559e1113b244c29a68ab4e0726a2583354bf75bb2db61f334e3955ae1803493e3c31df33513f2949972bcba1de72f0da25f15654b61bf32ccd56dc512f0bb25a6b372889636cf00f88b698c3ce4ab12d0b34d1d8029558c93be781c88e3b5a3c5025d8d3394d2ad870fc6e961e4b36ce75eafb7c0cdc127ab4b3497f2e398c460f1e0306503f05ad07a592436a0ceab21cd8e636869f6a9ccd6ead524e76afdff6a0f07b5eb49974f4f82d66349ba3bb462b96e1b549f975991ab7bf741fcc3998dd2fdd09afb1a1463b533a0ce9d25ffba07362c6b) (s 81 (k 5 9 3 5 16 0x3f6e1e2444bf3413b45449ab77e4abf712eab717f297e61cc96c99576ebfade025b831acdd2ee0d9fe74bdd73af0b9af144f9490eb6dd7ec93fdab12f9ad4b1aa72ac87e4c169b3472bae8e689cec68ed36353263163b6084f9474ce86c5526b6d248b779ba50665ba99c24c43705b5d5b82a0688dcb12f0b42cf22abc729da85b53ecaf04b9cd4e4d7a2419d0cd4eee0c775ecd5eee101d1571b6c8620682d3187159c31543599b1e26a96d3168b75cc675e1725de6420d3ef214e6cf2db6fb3a87bb07265f117cfe0cce59b52dba2aa79f04684dcd12e1950e84a3527a5c646ac0b0aba594211a58b0d995f412099a60cd38d59d60d41b84481e752361de6c38dce7635c998246ad168fe9b7dc48a341ae64f60b770c1b13adaa4c633156a9049d2d2b337c8936aef21dfbc9f3206cd06b2d12686e415fc528cdb8758cd86e24ba64d726a68362c7fa5bf41abcd76badefc4b93ec32220609b8fc53f7116351ae48ff7bffdb6fdd2e8cec745de548219646dd3202053e5e7389a77a3365adc5ee09bae39a73acb046797014d8d8b9c8b7c3aed7efc139a5b8cc603) (k 5 9 4 5 18 0x749053c655b95e614e152206590e76b858aa7054399ad72e4335a6b48625c158f40682f7c88d00e48834a3349d6e4db6e57263977e617e3854103024e5e46a770e616858b3ada8ca4a0bc8d096871a424c39d2de0935091bced7a6398dacebf4e2b536b4184d4ef23842f71ecd39ad5e8e060b4160f636f161d785c976a74196a7097ace6edf73f422ae92e9a5cbfe9b11a9f4d12a49132af99c244f704a60ef2a41b5c25ab952174ccf3191ee25b939c84d70671182e53ad639881ede75e1765d4d43c4477926ae3b6eb5526f67d3e113937223f3c28d76a82da5fbb02584dd09c35a4dde98b94a938c39893fda8c16524c6cbc199d5e930df49df818b53a28d7a42595f24c22981ad568934b2585fb82e93da62dc0961cf0b9af968afdaf05b0cd0b19797ca7781a33b5caae464c277b3b5669b24e69e6b4cfe9be19f058d470930a212c5d0c8735aad7ef8730546cf4b5e242a306c92fd4ce6fb863898c5fafdd47d55ccafba7a73ca364d6e3c5bdecb3c46a55473cc92c780d61ead29d35cc1570f4baef09c64d74241ba70ce93b2467034526fd9a6737f0905dfd26751e9451c686518630591b13052ee53f09d37a31098b21b2d7202e6f0cd3e9b14f3c6678fcf07ea87a9cab9c9b3cac4b3491fd2c7c9c932dfcf3e6a387d38ff519265ba77849b96d2ae1309addddf4b3157152ccd24dd54ab23d90dc5eec94325b6598f1823095c9ce4b3643c198f1538d60b5de17ee5dd8a888625babf07bb87a6e6a4cfcb12adc273a192f57e953f51f7910b3dc4b84cd71dcc72e50f2b16603))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x600081800000000000000000000000000, 0x200000000000000000000400007e100420000000000000000000000) :=
  (s 92 (k 5 9 3 5 16 0x394c8a91984ed3d144b3b6724ef2a3167cfa826a9dc893becea527a55584dea62f79723552755eae96b5a31786d4e3930f42e8b668b7d2f1a8d2dd54f411924cf5165acdbacc7992ae034d99f774edfe5a4f962cca879b7cb6f62a3e2d5231697d48c0e76b5729ce32f4cd385f48cf0a0735c99e8c6a62a1d65466335dbfa98bdd753bf118f496b52e7220144f45f5d4680e96bde5bbca0e357b37cee962661558ba5ae4a4aaf6b45b57a70d28b6abdae4b75aae2430eb24d5a5fac969eb3b5d1f49c2c8f032b2a34e556536eb6d0eda3d199318b2a7aa2792d3c9305c4f59a2e96e092faaabb531b05fd31794ec4724eb35a28b31ad76341a27b5a3df44285f6b90a827e302c1a2725a2425a2fbb5a3dfb6076fc605d4e132dcef0a2da142cf98d12ef41496623e4cb74497028a4fc715c2439090e616f8eb427849ac56032dbe24ad8758f2ab8cd264b1e00d3c857d4f725916fe38ad8b75dcda6f6fb426629d3b2e572608ef9f25c96444d542b3a6c3) (s 98 (k 5 9 3 4 16 0xebc70ad3cc9f27c9e49724fb724cb361d0d568f379268e15e64eb62e572f2039aee74659f71ccf181de696ae68d3c3a1ed67344feb1952c4f0cea806f8d6ef64234292226fb44ee484bccd4e807c44b470ae928f8eb35423bae461348e1372b59ab348bdd1d6834064a15f179cb249127236c88e7587047a5e2f7152caaa29dfcd10a26107ca7457256dd6e24d267f365aa127e354a95d76e517c4e287637da2742e3c37f1bfdfc09d0899f13af1d79e20389a13709d860a44b4576e4af7a3467643e386476d5007c409aadab18ea9f23a18e5a8ebaa8853d848ccb41a6faa6c9746e895fc86d5b543467829aac83bb5e96c9397b4438258f10e7c47598d26f5723acd54de7c5974ee82a870372baedbae32c9919f31cdf09b6a91648067492a0b01904d8777535e68aa95e093a4855d49774a97c5d0fc7ead45992e2ce1dad5207b9086858361c40db6f957dd6d505b6d36e2cd1267cd26957fc9d72304aba2d3ae6695fd4849cf3457db15e179930c7ea2caced68376858d5e317e4d8264361b9dcc00d1ffb5296e3aac46a3) (s 74 (k 5 8 3 5 15 0x8b58b55cf96f5584d0dfff04b954971de9b30e7564b4abb91badb44fe7c71cf05e64b6f7600198c5bb8dd1a2ff70e3449b579b4ab0e60d5b20383e78ad520082d08cd986717078c4053d2c76fd73601e2faad7bd46fb98ceb924c75057e3b7e891c8bc3c877473293053a6ccf18f341be7712a7926ea5d4d49f24f9d4622bd3e96696e673a62fd3efd5e95a9057b6662332f570a2faac850f8d932dd4b4bab8f092a1f704dbd56b5b264623c1b9b74717e9e15e29f73a605aa72ff53231e3ccaf79a60d8272b70f018315ec93c63ce7245e185e3af300ccedba55f659e7737c18ce9b0df4bd7d7a95562325b244b76b956f1f28b652c96c97eacaba195ef85aa85391d5f40603e491577c6c5b2b1612f7c75bef006638aceb) (s 90 (k 5 9 3 5 19 0x2adaae3c803a0d36f4360ba8d0680fc76a85a261a0a7a24cc9bb4256af30aedba75f8e103e1166eb7c21d7a9d00e415a1689ace53b8c073adc9529f3242f2e3312006793afc60951510b3e715a2e4443cdf78264b4eac79364bdf09863449e9c0ea9ea0973a22771d2fd5bfc2e2b24ea97ec1809c8db90a26457ab4bf60c92749acb80a76304e2966f08ccdcc577cfc68b6b4973f4764435e6bb4d2430a1a936abceb42c79e2d23ad1dfc70275b57d66f79ab77cb1591178755dd8be93a7addb2956f0b0da7373324f468370b4e6aa6de08476acab2f33c9326ad6848a30692b5b55567cd971be6539e1f093202b2d7204bb459991051a934549a44b2556aca9d278ef4820b3c9b57b134ebb54643a4ff356826cce80bc1e95fd3904d6b59b542c3a0e60cff20c31b57a9305d605292920cf8614d1cc95375ad41581d8235152fbfa312608b70e65916e1452e89f3adfd918dc623) (k 5 9 3 5 17 0x7ac0d939970e1d14ab02c76ede57d6e29eb5ba4ebc24064303d136e1b76b514059a37c855029b5c03f187f68b32d8b07abeed22dacd4e64aa5348eb403a5b4b406659f384a325cd824c2fb27362d68364e7de88cb41aa5c18f97c95391a8c46c4d926c0459c0d366d7335899240dba979341b89ec7043591f2e704e6cdaf8878b59ad0d06f9c5bc0d9eec991b25922402d4b64a93944b817335c74019ccd52e6fab24fb28599f311c2eed06e7ce48936ad15f205953a2c792af7c803d882ca5a098ac878351d56aa8c923e38ae36c6d52cabb24e8b23e89792e1c1e68a07c54bd9e8b1dae4b01b4d988d89e314c9365172a07d970da6cc463c0e42754199f059d57d58ed3ee1b4d9a2dfef84c5c0f38da7cc96c2da2c8db8d10192cfe8a2d797584ec6827e8235e7f3fca77462fa2dc60c86aa5f908323cf02adf7a2ee6b3711dd413167e923eb754d0e8f100e1e8f626eb85e58ea3b7c68504df69662fc190c59a8d136340e7cd9608b36fb9d78480cf9f8ed5694f55a0344f9a4d5a3a4731cc72a690fc92b547b52e0983a2f57091befe36520bcc79aedfc93002f02984c132cc466598f941bce517688e2c066b5820f0d46bb56fc76a08a33e7c95bc18be38a4a3c1f25410a5a3c06f82c739b5c1a97439157de49bbc3655bd19f2b701b9375668338e2330daf7b738745b2ade65838408ca0bf2c80232926935080ff4ad64309aa2c67cd8b7da8b7fbcb287537470d949690f0b92d37fc8d21d8f96d9c4e8a646fb208cca7a2f82ba8fe22bc92f17957619d17431e7ea47fce17b1eb64b905e7c33491c06134ca8fe2cf998ceb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x400081800000000000000000000000000, 0x200000000000000000000420007e100420000000000000000000000) :=
  (s 124 (k 5 9 3 5 19 0x2554f5bc36df2abf4a9f37b0c52a7cde855788c3215dc88b58757badf6f57dcde53a6b557e8c4b159a63f564ab7a7704c17618582276014dc8037e8c0f874cc62ceb32413a03a0aa1e5462ea6f8870f92e53e30f42c12b7a2adf204654ce9558a60e54eac0b449e53be9d269130b9678c938bef29de2f10d4c36e11f39377950190e16b7fe419435a6e35680c9aef93e38d71a55be48335af0b11d56a9063bb2b51867c4e663aaef835b17cd674e26f7240a7c16a1ef7c8ca6cb91b05b0b6161ad6b4d66e8e593ca884e48af964556cf9b1779abd5501e7d6ab11b0fd5698533ad1274a95ae2029d240a16af6ef8788ca9d2798bc71b818bb3ed642b8141369a208755a17c93eea93a6572208fc78c51ecd26ea47dc12a790c199e96fbd0f3d8d92cfb8a428b4d8bbcde44755d65a44d48eb749124f3bd94c6b5d0d349134186d111342b8b0c6e90cff376679cf99d3619962a2a6749aa309aa1cbd0fc6fb4eb9d79e5227fcf8dcb75dbfcf4931a0c298ae298d15fbf812ef7b47122bfce8029d6682d0afbda8381aab777e6173580dd63900d72a19300bb359c2d69c36a24dc72c2e684654c068b73380d95a426fdad8a06c9c2ee4a1a24ab8b2cfb5791304ab8b179a8fd4151acd8bc08466b64625a160b448af7cfb763e0f401698ceb55b8ffbbe46824b35aaafc73eb984d221d6a0d6f24cf01ab504b489a0e4a76e51f827ecdba7a082272332cb982fdd048d26d7de81968953cd15321a824f352582a7412b64685b13) (s 79 (s 105 (k 5 8 3 5 12 0x6a6b55f51ad058ac7bad288158e233ae5693c3b1afde2688d87ab54969e964b4919d9649f6fdd1a2edbbb403ca81c2b0b119732c802ef8ba78e74f2e6e169e2014b99eb3559d1728b44c69ea232a049950151995eaf007588eeb69ac913b0e810d3a5d79af57d2d52d968f17fe446033ac16e57261644b6bd1334c017372e56f80a23fc95ec3f5bc98902761e03ac154bf0d52e3cf10500a4c7823c5b95f06a3c51335bf1cbd71444d749b2dcb29a2d2a2266a5460065cc16d0267e3) (s 117 (k 5 8 3 5 14 0x71bd55407c024bab0c94c675d2588a301a80a6ff3c5e9f046a5ce69f7b8c6fb7a7db87c97534198d743a6d2d7da239a7d37368df43946fd6e1b629f93a2c52a9fae77eb269cd08c06534ab4f04c6649c3711c9617a365a77c5e34db507736cfc286eb423750bce6d52d6379ad5ec475d16e5c64f2a7a28748f9e0626e902cd27df01d6e903f069173ad8709afc55d064d78a0afe90e4e509a735959670f19b45d242f7262d3880570947b58d7e3) (k 5 9 3 5 16 0x4272f8390de9b0ca4ff7cbf274d3c5727543dd74ceafbe7b9aa5c879f06b9617ba673381cedca9db0329ef0867ccc2f6b860eab741cc4b05a8b6b6f32f7624477e72ba7bd14dba093811e162a6b501f362f4b4eb8da2b031aeeb24d25af2acaeafb67a71d25354beb341a23dadd38424718940dd3f9c3c4827dac48399e76f361e4bb9b2fbf93839e68909d3c99d50909321f8e6b158c894d6aba36f9ad9be7d024c3980d3a1a6dae7f8367490bfe5faa8cecb09b34ab779520e4533554e690b6f546dee0d755b589381aacdf223357ddfe0eb09a8c6beffa53fdbceb74ddfa26b1ac0b0ba4f0e4b852e42a1cd975fae5f0df06b5e5ddc65b53bd0d5a5deebd08ce4b8492669e37462ad15bf66996d627372ad969ade66fb58934d76cd713b97746cf2b2db9b4af26e833866565b51990c4b6da27a275afde56aa4777459df2b68a48b9fa72f1ad884dd66f5434c4953662395adde8f0fa25f2ad4e939e0fc13674106bf3adde39ac074b70f406b87e8db68aa9c47ca2a37b133114a2c18cc50799cd7be2945c24e816cd26afb7936f988f470afb669d246a2b25def3441a24a7f9362915a2dc28670b34c46e580c94576b3bd16a0527765bb58d63b7684510aa7754e1f0bb7e99e8b1ac0aebb1b5514c3980e0dfa392d6b))) (s 74 (s 149 (k 5 9 3 5 18 0xf5f502f59adab74b1e55cd347053bcd9039ac864990611334ca02c069b37194d9214d7736e5c03cd32db85648919dc67063342d16c8d9ad7b371ac0b2b04160629d21ae6b12c1355f06f2c9bc06ba8334182f0e0ec983d0d1327d90166c1daa92ffcde8b6b996d2afc381ca7cb1ac068de053b7aa4f99b946fb908b4464206034a9433af6b349b273a78d60ca847df596e47acb780eb9565d3e28d7a8d0e625b111f7cfeae0508cde539b8d6ae46db48875cd345af89b8de0e832a57f558d475c2c8626be54f9024fd4832aeed0fb9718ba8abbcc9cebe66a364ec477dad2a70cf2bc5f26138d1cd731e72a6771b24d1254f048f17a4df8a768f0e920f9b5779f2d7327f706fcdb0752f88ebdaccb152ac5a38e7860335b85e285e74c53af66e571dc6163936537c22a8a127031550c66e9ee301a7354f118c44b84c65a9a929b964f8745580fd6e9e3931895509321ded1518fb9314c7299b571dad78c7c499ad21829063c8aeebfe80eb953a172ab0e68971a3df57082b6ae54d29ccbf48d129c7083cb04fbd299d06b30a701c3a68985a1c3a74440c4759962cdd6a9704dd1bef6f05a5dae450cd6d69d3b2ef0e4096a987abc4c62ce15cc8eac1c8e937523a75dc869314a466332df3e5d7ba41bb1739f212d93978948d93c319b7de294bd2e535de53e5ca7871360fd45ffc054daea6d77e0631ac83a1de875f1991cadba318ab90ca86d675853) (k 5 9 3 5 16 0x1b360f97a15e51982d36f805334f06d9f07467399ccd736e2303de748dbd9795a10973b60ee9a6617279074ef8381597b5ee4483b64bbce9cc2771e68f6269b73ada66046034240fc1668370b5493ea46ae4ca6e0abb6af3af0b42cd507e69bdde3acc497e91abe5cf70226698f3fcc12920588ef7a75da88301ad6db5793b7981b4e9a99561496eaab6fbbf33ae7565e0d8bed6df30505bfded7d5b6d0bb4f7982ed7be62301930b2d5e88cb4064c41bd19773d3be2fbe32d8bc2b6db95c36c56add0bfce3b5a272b86ecb69ba16bb70f5af408cb6ad02d32d0654f0697755a35828de3cff2cdca9fba12b3bdafdd688564759527335d5909ad1dd749a0936ac12632a1d08f7349ca705fc6c562701b6d838b30680b232d0614e93885e334084bab7cbe88e46a92db2ce418ea523ae36ab7111b44053332a549d72a635ae4b49b35dd30a75ded5ad598549e1b436893c1fdb76385b7f9812a5c70cee92bcae17925927abf8db6de1734c4654e16db35df9ab255069509923e074230a60a27dbf7a91409b04e3805c335b0a23cced4d3523aecbf5a420be08ce05cc931266b7ba4eb4633616d3ad941935e171df784e8b9c96935ab82adfca2ce66db7de84be538271993f256b71ca61997ad0b00b1180f86de51138d729161b04fc97e794ee74134648d4aac1aa45bc30853d2dc7358294dd5a4c9a7b5c8d28384d02e14b8e365b0906735dc2d7e90ee1b76bea1be1d2c2996d464fe4e3e9b276a6ae22cb24a2d5fbbc8c2986df293dc9a697029235265d2e69997999ae5b5c00c59a0eeb)) (s 139 (k 5 9 4 5 17 0xb6fa9d65433a0f19c5a8c01d77d5a8dd0a073963d16d566df2ba025c25398a5b4aa99d24ab0b93f16cb81b936b05a6dc16f0f20bd12031ac2689e417309bab519c1c26e550ceb09a37a0ca9a28dcce6b74be8df01f3da21b35f6910ae1367cd774ed0de8ce6674dab45a7dd3bd0964a719e54d745a246399ed7963b41669b42322ec567dfd315835a1ae379aea3519ed1739182f5503accbe1a6781225441acd42e164f85def7442e12934cb3e7159cd029a61683a6253d3662a059d03384957c19879d14988ff202eb4eebb350bc2c1401d371af58d669349d68b46b5481689262163cdb6c9eb4d16d270b1da67a4b175454df6957fc9df85a1745bf16b05acad7d2cd3b507844ba1a0b9924e8010466eb8ce5ac6b31a671e61b7320153e3a19d614c3373447455b568dbe961355224f5729180302dc6c829b236aab3a06d46fb4c942cc7e954e500f23e6c59d68b4cfa04bb92f7a670a3afa0072901e342a21660b0dd8a4ed4e361bc568b61b8b0fb88f92b4f968ba065c26a25b2407374619a33a4c1c12659ac9c4ba1b5ea9939373e385d9a1db73cdc6f7e34003167ab0712c2e55d0b2e62a55f426e673231a6b5793139ad74927fab733c658ba19641b84d2ffe0f36ab7a18960a6fb0a643) (k 5 8 4 5 15 0x166b250eb534c99ac2da921c2dbcc66967db96db71c650f3565faa92aa062633d16ee7b231d56e17d337a8e554e1b79247b02eabf512faa6cd96dbe83b20a69793d7beaf3ad1124deb5092cda5c30dccb09ac5dd3b4c5f1b78486e059d0cd738b33e765d04db6c5bd92a546a90a6a4c461358b84d3225e8575186dc3cb115262ccc6134d40f302cdf38208a3aaed7ebf51ef3075d1749bae15e4a5365d2de4b8c06dd751d26cb3184d3bc5bac923d8177b459a8aad69d27b22c0a2d39da23b5b9b0deb685311d97d975519d3f325ac90a0b0467982f0cb6da0c968b02b05dbcef74b17665548cf36df41c96936198c37467134932335a635e0b301973)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x50081800000000000000000000000000, 0x200000000000000000000440007e000420000000000000000000000) :=
  (s 93 (k 5 9 3 5 19 0x52a1e95f9d575c686d1a77cc13c515ead24ab65a678488e994c6c38aec6b302b08dc2e60b17b5e3cb6ab76261f084cf19faad634f96d6d0f21a2d60a57bd30cf9bf3fda676218d2e7f9da5abe501a67c2cb918767a0bec917f5ac7c511f8f7e67972d0664cb6ee4c717df306b9782c16b9ee4418533cb7036f1111bbe141695810adf05fb1593760bc20cc16865cc149bf160f52d91a60bcd96d66717e93b58db2361ae79244fce48c69ea76f26e9b78bc1b1384721454e4492fded70c19a0df6f09b23b6dd29e469818b1c896796eefc91df302c58335cb1b95e6a2cf1e4452814491e2850c6395239b8c90e4caaefbec30e5ed74b6b5cf0ac8d84d2a39a4517857f972da99592426c5eac0aca996b978312f734b4ce9391fa4e5743659c562cd87e31571b4ddf6cd373c299ad61aa793088833262ac7abeab3f1815284d639137daa5a5623) (k 5 9 3 5 15 0x1eb7811e8f65d13ad60a273c8d72cb0fcf04c4e07ca0b46b953d31351ca5fbdd77c7737ce24c8f85ebe5f08c825e781a2d01211dd7c40dcb55257efe0c991f0a53e763c0c2b2e64973e76dd30bc57e7eb434ab0af19d6ab2a6c5dae7aa6a95ac470d577392916598be1dbd89f9c450cb982edef9b2f929b365bdc3fb2b864b635ac4e798be8fe33af725de12ee754ccb685f3c1af83cfb982d89b656b519e60ae69a7076ae076b1aea02b2af1b0d92ec06bdab77f1e90576f7614f76f3e62adc5190c1abd82d6a960e3d02302d2b05a5aacbbaa4bb9f1c6e5e25aa412a5cf82331aa5d4c65dcf915d5371afdcb6c165b5c6c5743044b7a60d29f7abd2b02cf68add37eec354aaf19a0cfd7cfc54aab3e6235c9f782d6bdcbd56d722065f16e9bf3a5f530e7a57e411e24c20c0b162fa38354458e548c63fd6a9acbc4bf1b0c5982a83c81296934de2aa9f8cf9ee4fbc176a1b6af3ac16a8123e7490662354d5194ebdcb952d537a45fb9a53ccb3a572553f1b85674305b1b55bcea5e3016abaae938ae06eb54b72e515e2e5f82a9acd01b05887a6258e6c65cc26d837fb92aede621726a972e860a579ab9625d292f7ce7ceab131890b3d5be7c7ce80418e26d85aceb61853))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x40081800000000000000000000000000, 0x200000000000000000000441007e000420000000000000000000000) :=
  (s 74 (s 136 (k 5 9 3 5 16 0x292fc73f16831e097e6e79961b45825ec1ad1a7489f2b59b9545e8cccb062f3bc696b027c9351276bd2ef836295865e64696b027620b01b2d03e1017723be5689e44f503e1013722e74a2cc98d903890d735f67f203ecc5193aae9ac739506e25d5746b127992a2216756f2e0d24d32dc00d06ab3027ab635ce28c7d4adb7448bc0f9358f6a45e24d73a0cbb4ce5c970b0b63b2d26b906d83f400d36c1e44f08ef449e6b7f2a0382cf3258b3b9b07d2d566ce9dc31715ad06865d576138069095aec3882d6805932b27992d1338b31ad2b874bd883d734254df4df650355be79a9160714f378221c00e610965cc268941fa91ae45836a02fd48fd9daceb01b07dbc6689635e8d80e2402937dbcb77496a30c58711f243269a378a0f2acac53a7f2dac4b32c0bb0797fc8f1a3a1da6b7235ee96ecb91fbdc47b8ad58637c873167e3) (s 82 (k 5 9 3 5 17 0x5b60e1c84e87e01784935dceb4f499164fcf698a40456e599699fcd779067b9625b8756db8701dad99a659d1572b61447f62465c6d3ac6bc6493bec66344fa0c35976bb2c575ce448daee9c6accb47554b3af5699e35b9614e9235835cf1573cc98ed73ca9c875c5e332da6b9e824b756a78a5b1a3b2f6ba5403b5cf1af57796caef3358904dcf32fb259dd6605d3254e5d290d1a288dc00e928996342525ad68ad00bb4d263960b29d61b43835e8dc6c136d5a6cce6bdceb7b9ba3cda1b72bc2d17d158304c4bd9a5bbf84794bdcf8dbdd80d380f0dcbbdbc2e6c1e54ccf14fbb52fbef297f9e8d5682e5c0733d67e3167735009ca6c169342f65356ba305cd6934ef161bedc1337375ccb89b4bdc52a55a6c5d24583dfb4de27548f9d299e4cf46d9f3e8d3a2e70dc6c1e036674bc75e714268f2de03f139758ad136fb972f4639fef6b706e332e57c56de2012cc5463517e3f17f3167acd2b) (s 118 (k 5 7 3 4 13 0x2970e816f03d95ade1075a73c9397a304f15b3ad6035513f6acb1ad148b95e135387ddcbf4a720596059a4af32f5b518b52cc8fe6d36356560302ecb5d7784c01990dbdcd22ed4bac2106eb7dcab72f06c32f76258a44b371ae3144b71a4523cac56081255d63eef7ec2af6bf19968f8723ee14ee689755aea8315124100ef3a7dcabf18b3) (k 5 9 4 5 17 0x2db2a05ea6e6996a3589973d267b108bac99e047cc1287aac16d2a05ade86875ed6eb788b6bad02f2b2db6312e97c1165fabe08bf98b35572261f013040dfb8eb6bb916d906e34c927cd32f5996d34df3a5680f25bad3610c36d872da9e80bb8e8e63ee2cc8ba6fabbf06a5aeeb4f98d7ab493bb437ddc72c82393713397936c6f58b0ebd5ae7f8fee35e1324ee117a9927e5ab3e667e6d9256dfe580666b5488bf188f505f2c567cc0ba5fe6672b3ee2ced697eccc93ac99e9c6ac6b06b2679f3cc8bf66b8192d73ec6095e00abae5ad7995a1669b7537de28df76366b92f86b96ad8deb3ac89b17292ee0b4d9296ad552839ad0d709c8c4963d0e6ccac269b3f99977352bc0b34514a1e3914295be8196e58ac7299346f92bccc0f19d645cd26c123e1174df40d8b82db06b7df73fc405a8e67c1ae369f7aa167ca350b40f35ef83ce96c3f35da3df8e08ec9b6c0f19d7a352f940f89b94658b3322c41a6d5582e1449b57291a313063ddcac27e9a458d0d9dcf795cb4a01be38a3ae145864f5ca83cc9f71a74df3e652b125d6ce688e4984da3de74a6535a6fbc69483e48936ac16ea60f26116034699b349af48540fc8a14e88dcb74d84ac721bddac59e33ac89aed2ee45292ee4441b83ea6f9d152b6cbd20d1e3dfb9bef3a541f55d41c93a9b537ce9505bd3567cea681dc86b5cb1c9bfdf9e34a3aff2e7ca5f9ad366723)))) (s 84 (s 81 (k 5 8 2 5 13 0x4cb1f874059dc5b6396337475cfd5cf63fcbd58ff2ba62cf92ec1a9ae13591ae24ae657d2bed734e6ed419b3010d2b0793cdebbc289321dca40fc18257917418706a4b19a79be1f3b1a25e8b79a6434c66d9685517bb23fb6689492ce15458c8770b40f76097851a68dc8086ce5691f65991fb024d36b96832cb1e6902ce6a8f068b871ac069348f87d532f254b25ccf56bbc9353acd1597d768174660c0665d65682ced696eba8e663b7b8f5d9975c49dab5385a05f40cff92a36582ba6031add863) (k 5 9 2 5 17 0x42c5d2bce635b685ee5450762725d2c1d8bbd2cb864fc53ef35d6656d0c1a5f34a3c5c11b4af40ec5b79034d8bbe4c31765e0035e9d8f53432e60358b9b321d654e47470a0f9ac26833841e4bb27e3918b823cd19ea4525ce36a0148a449faa565ccb2136449765036263c71e2d12f09d1997d572cad73276229ebb75069348d3a21e6731daede958b2fd956694ee6441e0c641b34ac8e83742ad96f364256e302e96be46b470f9c1d8ba26ae5c931e698e6634786314f96359ed239ed23c0ca0180df292e9681cb325caa9e4381f019e335a579872d89c6d93dc690c4b82e5bd32e74a6b0374acd12fa166eb321b94801ddf7c84be832e47c5c5d1b96572581625b6d34e0e56c5eb42ac16ecd01c941629f08319a479e09e08cd3ee43d2958ac10578eb983e5b162ad9f1b948c0b09b22b2342bd0453acc2037cc57529043f2c7984dc0099763cab69a35e79a469e8e187cbbae8a406418b4ade99ed5db5de46d7a9d10f33d581d64f68175a6d68c99b212b21e2a371a52597ea6a935be0c063ce1fcdd7c82cd01a567b40e4346f4cc665ecd6a00daef292ee608761dc49ccd0eeaae4eab71b05ea6d0c06f95a2ed061736ccad41df0f990d1cbd39336bba5ed3539b8d14676ab34bb9f1066cc52ee7c82f42d08605a25b7cf2ac52f9418a717234b7c22b38aa2ec6a1c8ef99a0e67cc26bedf2d8a0becd779a9485fe58d624dc68d79eb9aad2b5ce2870f9ad346f4e86a26fbf9c6bba3b668c2437cc5752d1c2e5a53e7c635e5ca6bbd29edf024d28394443556ef65dcad180d8bd4f307689304f129741b334c8c9a332191f48ba5bacb72c0198c798b3)) (s 129 (s 82 (k 5 9 3 5 18 0x7b7c37769a5c502c82ed68597c5659da768e1cfe76b6318ec9d3231fb174dc623a5a3da8e395e2ad5e61c0665830b647dc52166a95e00523ada6ed7548b7d66146b0596de2ea9c560913a642688d692b60b6624d4501c57b43add54be01caf2afa6df880715996f4e95af90889cb25cc699aa2e177bbc8b5a31bb034e8b05021eed23d71c6a3a5ba377bdad826aba0864ccd788d80359bac8e7aa4dc008ccb59b872c97751a96c4c8bbb4ab67ed10ecfaa0721b517d28d6e86ca8c6aa4db2410dc28f56b6d114b65262f395b47f178bab65bc00332dd5039f444de968a19f16a80c598f35cc2d1e1d6a0149ab4e88152167c31dbc42dc7265b8dd75690ec6e1752c5b995af4d18fff2584354967e6a09a91d6a4d7699f8349a038e0f16778e5d98d35af93b4135e9a270b98d6e68c1663453af4aa6a35948371504b4d88f69d2b1feb61cf1e73933c3925e08a56249e9e8d1a58ac2ba27573e8f32ad789b69f2608e8b9305b73b50afd6e7754c17267a35ac6b) (k 5 9 3 5 15 0xeb646654296e356f75ba0fb816ece161682df45c2d2bc47074e3de894b5be720e9d6bb19d6caa705e6a96b5bd33305d26f240644926c34af2cfae649ba78b46435a02cf9b170b7811ec4f71cc8d0691f696872475a62e41f38680074af14e837b2c5d19118b907cccb95a133740f3c5a3c4293c13dc547be091a8d89d576dbc37dd484777dc0f8be1381346e3549944ff9d19d743651645e2a2c456ef0b68b3ad6b349d0f351bae8239df2b50780d74bc8d019ac96136c6a0cd90e0c87ab8209ad7aa224b98d85ac590cf981755c34795907cda8ab4ef726f911b54f8ae8754cb380d646a78686c4d724779a1581c66aedeab85a77e023c8e56d690dd6d8b666a31fbef233e66405973a1b07e6446f93aa491ef6f852dac4c18b4f4b1d9741027151e22dc92473363807a8a1a45b62c89e8d62e79f66de3991e2d02eb599663472b59d76bd23c2475a83e8b8b3535c4ddae20efb3620647b58176b647b18b8128db98c7493b6313f0d2263b49f0a68ee0861ce27a68a6b4323b840c4dd6bed92e9cd1f3c908218163b44e39b1d268f0488c86b5bb36c9176e3fd4238169340f622d67b58f22ec924715856a90a85514dfc6b136ee156cc132500f17002db8c5aa569d5d6f9d33623b3d18d339a27f22e1a917e0bedf6347ab758b8b92e4b30aff355d14d56b6261b4f9e5a9755d65a3f967368f602b2ae91339a8b07bd31e2d28e6340878e5c2c97a362c6b)) (s 79 (k 5 8 3 5 16 0x3a40f03c1cd0205ac5c0bc60b5cbdafd552474e0d3aa0235c69e9aa4187c6db95817e9749d6492e1d69381c97aa7340bc6992ee693ef544962e35c8df3973cacb6c0c06a9cbc0f852e7258968e51de352b2a03aee9de4354e561c3524f81f28ef1aaa715a6da52e7aa1dc6b7a60923e54a48f945cd369a4c1f36ce0e06ca8cc1070e0d6c4e6b94e1e497bdf9a3749df291adcbc46b983bd40d79029de043dd336350634e26a661bcd0dbfd2f9a908c28128caa19c6b72e1205c160b851e6f341b88db2fc54f011c5069a6d3da631af46033c850d1a8de6a778d2733cd3799b7de0617b5b978a0782b5f3c1af4725ad74b4b15ad0d769b874db678f3c5a6e53479f8d46e90e1af05bd8b54eaf1f54b58e6a98d329bc72cfe234f1e23e6633afd4d44b73cb9853) (s 119 (k 5 9 3 5 17 0x255528a918e8e75bcd050197335b8a4771a5e57146be021e5313c1ed0a660351829d62973349a4f9c844c6c4e060a0b76b1af123a90d3946bfc9052e3c833c8ddacceb90b329697318d60d571a66346859d7aeccd2f4348663c5aa5233ae860aca5cc69187c7a4f576879c0d36b8c2984d043867a39d74a0a032e60aedf14b984dd26e34d27de08b36034cec5b443052e2960b236270309a35c966ae7c8727932857caaaec6be7f6c5679a6754ecfb378504bb91e990cd68570e76b54819772ca6d0e402ada325a1c811cd8f2e027648a48d2c561592d003c6e7e5b2870c6358972ac34b9c6d8279e279b06b9ca885b2dd495952df2bc1ef6cf6b3e675299e15f15f769f098dccf36dd898d36cdf0fbe93d7d679fcd2bebbf9351f3626c5ba9cd3e6343a65062b49ae48293132e72349a3c5648d49a3ce7259b9dbe079a421853fcb111e9245fcda6fa09ccd1260d35199ce57994ecc9d64b3492094b789c9e7dc9931e7334cbc90e4c92524e08c4f6b8db099721c9013c465d26916018f33dad901b13467e995bccc8beab7bbf8bcc7bacde643cdc8bf8b99b42f31e63dd25c2415cc9a4f06a598ccbc53069907dc7234d94c664cd64091f7948d31db29826630182a9f278280e070e1c0e6b5958a287deb26301996a386af74e0b6ea921a9316ca654b467ed525aa48ff6a59f0478cb44631b75a3d4b8d08f765b9600cc675aa48ea4c7c8d3da435231853c1ee03a038a7032b57b5ae44bd5a00cacfbbc5059b3db1492c3a96631ad6b) (k 5 9 5 5 15 0x1293235919a60e2c766ab7c84f39a678a6c83680c0b16316b991e2b1ea40dac5e457e002e83b33e70bad8ee7cc8bb1dd6b3acd40e2a7ce7207925ac0fa0295be8651d75584db20007ecd32050af25a8332dd4af767eb7d6d33fc964837b46e156ede1686d01b16758d34da242c0be53233e3edf271a342ac16e0dd99734412734eb39c1e84d7237192dd6cbb4ccef01ad7e47b49fe24aa4da4cd6b36d577a09614e468a588f4dad555be9029a30cbfdb9b772b4c4297461f099fa6ab0dee972bd5debfe6c32ee4e1c26727cb2d964af0da4cef760316663aca30b7f5447338b731a0716feb66f218cdcaf14b698d548fe67aa3ac29d0f1646a979185ede8c93d5213626e545754c14d76bcdbc086c4e6b6da2a5c1a8ac7814e062fdaa690cf5509f3d4698c6be5a4ff17cd7a8d318295780127fc5f032e64dd3ee0a545ce1235b1312e1357c258bf569a6debbf0318b3151007c4fbe092e0ec4e769932fc2a1ac58f747b91e319d6737c917afe44ffe093539e3a4cc635ad60b714f99ad0ff69ed5ef15e9325b148dccef4cf6a0c07dcc31335a8dd486739afc27fa706b49a3f9387cd6b32d4b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x481800000000000000000000000000, 0x200000000000000000000444007e000420000000000000000000000) :=
  (s 131 (k 5 9 4 5 17 0xf3468f69e46982d60b469199533ce37ba2de0b519c968e17fe51e1b4699a4f98d7a6f76930ccb5cbd70e6ad766ad76716fc5ac09c68f005ffcd7b990cf2c31678b27b6d2a7b58255d36b8f6838e34782ccb23dc0a16f9db632f12bfab9db6df48c0d7b9b233d0a26a50819e1c4dbd4e3c66095703dc6c9d3bb832f2b0cfe758ac4a4e46b2ce9f1c6916e089f119765b5e25cb8022e542059b0e5632c045e589e2dadbe40fd958175b4d681e64f2fda1aca9d958fc6cb60e8c969b5889b5a86b4dad437c0ca99a4ab8031a37a77c1a378f019d10852c52079b086835a97414cd34ee299daf7ef39cd7ed8b61950a5b6953bc8d00c8b5add28c320edb2bef147dc56ef74ee23751bc8945a96134fb84d1a70241161b5e99693304f2b31a9bcf96bf6ab66991365bbdd569179a603f215a23b261996e5ced75a6e4cdd5db9b0c9e270699392ed4962f22c95c62cec6d56b6fe461b2490adc6913fcef7e2d8609e58e78d4aec322634c419764ce682d0e6d78932f000f2192d3040dee37aa1625ce56e922edc46645816137a86f8195354c30ab82ddac0f1fe89cabc959df6edfd5031aecba5a5455ebfb013ba16ea03ebc95ab953e66b9149d66d131654fc6a77229392b16858160bd54a2d8ce20a99e68a4b25b398018d66c5adf34dcc833d23e320f61c689e19e0d226b04980d6f51c8dbda64ef6990a849ade59bdfef08f35b45fadf498d4665d56913d697eba66951e3126430551d4b922dc99291e47506b61bfad126b580c59a13) (s 124 (k 5 9 2 5 15 0x1788d69567341aacc00bc5b45edb98f2e5619974b07f8e5618530cbb03285d7304767d58a75498f584548581629c561996b5ab3952203fab1227930cbc189166c785be795510e692ad7d40592989ae19c2c59a6606144270b0a2ceacc217e4be70f02596eab65256cbf559d6c33af7ae96cbff48635312d78c382c2b59bc7b8df1b94c4888e5f7265c5f8d73e7026fcb1a7de09a8150b896b907cfc66d97a919115982e1d0815a1754a3acad41ddb8ad5be531378685827cfe1d78562cc768310f2a3ef2ab79f7ea5278aedcf8b7909581a5186f9c3d6f9087d560586780518c158f89dbbeb732b8060f98ad5ac14ab65ea6385665b2592fc2acf329f2cc1e496810334c9f3aad0b5188e12e5dcbcf29aa76752a5d8c3a0b7991f9d288e14af92f1796ab5e157024a76b6bb588d21957e52adbf162f16ab4ed7ac29a6a911bb3ea5aef20b35c6370b8312d0b4c9291f4ee5db9e39255c2fcb9726615bed93c948b9336ff195609e24a78b8ae42593046658d3) (s 133 (k 5 9 3 5 17 0x4973e402a318096e31818d8d89a5aa44fda83e1016d9c9ef8f14fbf509328918c86c8c09b28919e52aabccab22c93e4e3f73dc12eef2a619966b43399ca6895e7444b05f8d26f9e0a880982c9daa0f089fc016993c202d098564a27b81eecae791c1f1ea7663b6769920623585509e43486f0cf995302e52e5cc805c9619dc13eeb4cde6eb0ad940bfa44f52bbc870b415a84b15aa5b0e466588e73846492f1ef35588f08ecf1695722f013449cb02e94099b618bcf3b1f1409897c4658d345bce0f5cb8192c370278556ac2b250283edec9e50e625aab931ccb221a68a4981f287712c97ce44658f31ac147bc885c707860f8b6cec71a6ecdb2e98e39db2c712d89d2dd053d2c978e34b392f1c783412c6b5cc1f835ab6546e278f761a463f4d97ccf052302eab4ce944cf1f05dd6d9ca628d372ccb019ad35cee8dd08cf45fa50b0e7373ba37a2e0b25a6790234556c8caf73b5b1709ae360b5cddf4c822a3eed5a39dc491b98dd6c8f14699961346b02739f0c9bac2b9cdd3caf8e327cc015eeb4673acf4f2be3bab8d9cdbbfc60eed9b26ef0248ec67340b0f8a66e84b2ae14a8437c5f108ab314592d028566600af2a1f3851a6c91ac8b0cb775cddeccd76d9e13d3385b5d576171b6cfc84724cb3758382d183c86b336af86f1faab6f100bad0ac2ed1eebb50b621cd424670e9312dc18e7371f9cd3112bdf8b39a28fed99a374dc639c66fb5fad5da3cccec444cf30212d08ab426a3) (s 125 (k 5 9 3 4 15 0x32d5a11b27ccc5eb580c368df84e1294c21a799760174dbe3fca5722d09c5a255bb640685b64960908236096b567ab1363bdb7d878133613317b0e538382d08033566e94bc81731c5f0ad31ccf162120be2c46bcde3e0b42eeb1c8e7e9559eda3da71af323463225977cf548d7168db698f09c2dd3db0c028b3ccd574d22cc4f4f99d3db331acc8160c6b58299eec02f83d7ae2445a12c7960399b1c2cc134cb81756f34ea61b6abf1dea698c6f4279903f6400176da04b3fc558cc9e8d1bdb2c1bf8197cc80f466be591634e8bbdbc94270567dba1ed21c05e0d34db9902fe1ca0b39a679b0f355fb3ee9c4947b22ec51729e3e303551666c426032ac969787218bc1f1636f1fc915ac0bb13ead566ba51cfa24c82b96b5b8dca227c72332d53879f781d4e36a9cfb0b5e0dbbf09cf918174a85a785defd4e7b64ab618d34dac7e392ad6e7a10d62c119e706c335e32528d4f920b748d9d801992f224f938347ce1b4cf026c782e97c02d6398d72c7eac470a737abbc8338e60165160b17ab00e9912ccfc4f9dc80b1a729c4b8a281e2600906d81e4c15a8054cc326792512c4981609971211e6ce521c2bead62cd09d574c26d5a3134cf6d7ee86e11a967d92409ae0372f32134ab80e1a21c6afc6aa65f6f09be7a5ae5f0c97a86a47fb2d95f1b093725ac8b20edd7e02df995a018131ac2b) (s 132 (k 5 8 4 5 15 0x25b25d56a33039cd9ae07a2c16ad01f4681f4f0a63cd15841e49a6302085fe5b6df7578c4e0b9c8d10b12f56895b802a68ca652018659ca016352d2c29d8d4a351af63d1196e5ca429a4656b474609124cb03c29539dba7a9029b650b218ad1efa78572a58c56b134f1ee1b50a03177600e16a03c1e65b0eeb3c9276f50359b112178de25dae0ebce73861d2d460e183b5635f9c38d0d9ade1b62f1a02d5a1ac4b01c6d24e81d58c73e164bf79b60f9591a24964935c0333a5bee80c2a0b12f067b536af7a582c06ac650acabd2c29ee636952b39a2832fc360f8a70591eea4bbe47799af07c2d5b0c68db72fecd96e8b8600ccb0274b418e236e1e727cf4baa71a3dc29b203618b3) (k 5 9 3 5 15 0x1574fea1a0d2835b6a236dbd5e7068b6db6df11b7006259e4a98e4435e1b6fff106cd343976b7588d968b32dd7f2214e84c8859e2a9c4f94f8dd6eb42f1374471ef046b4ab7219765addc86911cba8fc62dc869108e65c8691ccbda75c9897c91a5ac36ab3dccd342fb3b91a7a78b166d102adcabbcdd742a3c8bb0ab55975a8c29e26ef6a79c96b67cbdaec22b0cb81315a608b6e7d932e05cab41b05e70da3c4a745996737668d306e0d6f1ad3695fa7857bcb137da44a25bc6bc583db2cc3024a2ccb027f34e6b33c94795799a3d298ad6ee544b449c516ec026b91e2d0d28f12645d2d6e19e854b4ce45a6df1a6482c4845d8763c6b344894454afc931a2bf3c1f339a14c48b3c1bcd0532c0b82f8d872942e2be9ba75ce8666994a62b4cf1618e8b0da67e64145990ec3cd056afa229c78b9c659ed166c382eeb75a6323be5e00af6a7dfaa8691754ab4c6c059bad12f8146c166a479e29c68c625d9f4481912dc6224166c42ad0980f8b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x81840000000000000000000000000, 0x200000000000000000000444047e000420000000000000000000000) :=
  (s 124 (s 98 (k 5 8 3 4 15 0x4cab770c957b5acd23dfc12e948ba8d42e0c6e62364b4734d66edf2dcc7b3099a768cb95128e5c133ca85590d66f0495e2d2af8b48f85c4b42d4781daaf35dbb90da20e732e2fb791aaba2b16dcec6c125eddd99acd13d0fc26a30cc50e5095449d5373567239482412e32031da390729065a53c6e9fcc11934a19efcf532b62f93d974699938125faa5f891e061096858567953d84bc168bb70cba1ac771a0f03a642399d122b44df2bc22373918ad578bf2122d268d3719ed4a23d5024698245d8db2e79506554af1269342f252acc990f170b12e56c1e1515a2942b0b14e570ad6602adb329cae0dcabf485680c9c0e6b) (k 5 9 3 5 15 0x376f9f57b2916614e0b033221b9dd18a75da8c31c8d73a3560f0cf32e40ac4dce2b4133e5d3af382f0faa87bd480cc1e6b84cf9a6ae8364c93f16f04ade831536ecbec6ad6f0ad96c9f86b3093f226b14cd20c26c9d68566bc499742d2815c0c120991c23902ec8fca4b02ec9dabc6158258f70b79841996095bdd9c57cb211227cad5afebd80ac5207f5bd07f993c26107f9d02785665d0da55af95ca6b07ecd2d09e03786158677ba0e06c94014b7bb382d87085f55d41296a0ad8efb74654b5ea64917c7c7f20bdd3436ab0973342f7a71cd60ae78a5f815a51668be842c14ab5ad96ade83eae130fb42904ac8c0925a25084b81965e966c1f098f1a560a476a5be690b059e21e25a8d09e35507b52a6ab0f9daa061cd583c4688d4e75cf1a56fb446f0e0f25c27aa151953dad5225c2faacc2e0ea90a2a50ec2a6a992f5757c2051bb12b71b2d2a7636607ab07a57eafc2a67911adcd9284d1fae2709cd157aaf5a1619022f38e1374f95fe955de78b92d6b95c5323f7518260737e2814092de6aab772a51a57a99a01aa7f3cc4577b70bcd156c36ab888895a342c86abcc7a1974a6cd7a473bcaabf1476a57b70cbf8027c5d285456a6abf14dcc999974b73708fcc7247722678f72e41b7af7e654ef335c6d5a7c85fa7c232fb217e9f080b92f06cd6acd79a18de2f5e0a8f09a16258d3)) (s 129 (s 146 (k 5 9 3 5 19 0x6db57e913755aa7365a9b16b51b1ce034c972f51a35d9bb7386e9cafb7340d7635dabb5abac8d7daeb388d39e04daae35a32c72cc2bc4fbd501ec94efc16f1af104e8d8685ec349bbd68d6baa36789f7cda0423a3153794e82356b4834b59aa3648158f06bb188d648d7a5599eec91aec659d0e3048f2ab51a960ce5ef09a4ccf9964ab964d9a516b0da0096d7f5346bad05694267e995a7cd4b32c1b38253b9032c9335c08b5a6d51accdb817a51c7a58adcda55f0649a1329aeb529d5f681376e719920560cc8bbc069ce6abf295a17a935197246135efc553ec68373e48ec2d6f92ca9351a65cfeb2ab5a03cb3341a4ddeb46c321acddcea4f4b13e957258e3579c7392a77dad689b86d01eed904deabc5b57055da899d510c69bb304dcd0bd15eb09abb5c61505de753b93eb1acdd11af65bd04cc26daa336ca77b0e30ac49c933cd8dba66e44266435ce43f21ae792615a0d568d169c68d2fba1089d1256a9e8afba1006e455aad7388d654610ed07c39db2354bd8d13eea5adec3641966cfab95a3cb523b00afd4d9aba3646f3a9b54c9304d8197a48424a8d723b7c8498c74b294ea9c97cc8c6b2fae7f9c13ccbb187bb6c7a4e34c9b378b5ca924637f25865cae969b681733db9deb977f8477f136b9f53a0a321933c9abdc63e9433f4863a8dd477b4cf452ee8451b8d4bb5defea59d9be428dc6a134b21f0d56eb3694b4723dad71ad5977480b9966c2672b4c87980cb6a9faa5479d5663) (s 136 (k 5 9 2 5 16 0x295a96f70b9a2f239562900eb146458a91cc8d2a4c15ae1ead6e71e96491532d1bb831cae9e0997431ee3936364c70d0dd6c9d487becbe742cae21b8479d0dd01b782062c9bb35eca2a4705e962a5f994d9a297fd16dbd0d919b382c0b619e713c3e2c1a84bc0019ca67b78f05d136e1e7780b22e32e7a9c972cca385c64515e28647773914fa8ead6fa5c3d18d3c4acdf3b56df191af2086a355ebef2c5a58d1c68350689ee33200fb54e79cda96b5cf5f6df8cb06e51269d0d1714063b65f4a28ed569c69663427794dbd5d1b220e08b422cd23c572f4a28e13d5c7374967faba13cba26f346b5e49b709bcd6db06e8f1c69e8c46e65450d171f031d1608c6a3ca913a4850f6bccfb7711922ec7d0d46135c62a443b1da99ee376b950d15cf2198c57283dd8c9168482e8bca90d3c46b1715c8cb9b0d6084dbc6b84d22dd255ccb4edc92e69dbc8ba1dbf51d3cb7794d7c2546bd16ed5467273dae3317e82a763e54aff912e54c268ad158dab5ac6b) (k 5 9 5 5 15 0x6cdab97133393b8d4269fd5c6483b2752619133c8911283669c662b02755da2db9fa5c5d7ef2cccd4d8b5cae9fd5c3351a51c646a0a6b79bd58069e8edba8773ff6a1d0bd5be41ffb5ae77588d43e0d51917a2d56f549ef2cc25d3e4708d32274515826ae3d3e132e56c1ecb20131a1351cd61764ba104688d9a705c50d301a2340f6cd886b55aa7a2db99ed21b44ccff375fc4d2b60aeb225100e6b464cc157885c93b15cad05426f54588d22fe38523f4d71c26ab1f74cc56f3617071961c170931d781516845af968e6bace8f2e3e5e6dd7f29832e4160ae9ae0d60638e156b426a301de5540794956a11a47d7ea25ac142ea32268355022656b5571e9ed951e27dfab9ac566a56fb216f119ea0c6397661b515c7d580d1ca6d91553a13b6e8bb3155bf6bab9e2f0898d32ac5681766f779124fa7f92ad15b2752bbe8889d13b5a3db6b083cf8f5b1e09ba52f476ba1d83c0806d93e70d554192961b54f62d7498b61ac14b22655fe41d183a732c7317b376ce8c8e034b05c36437fe9d3e0d2865d1719d3b30ab318f3))) (s 132 (k 5 9 3 5 17 0x4d34d178357849de1f711ca60f05cd6935c6e1e0047053780d41c317b71ced951b6747aa7c5249f2ba789289ac4684d99bf8acba221ccd0be52a913f6b4e446af0251029653473159644723148e74b766c3badb68ae2a96d7a24381a2bcd51ad6bb9b07ea83d084b9bdcb1565a54934d39b58f52e1e6d63fcb018d3464ac7e0d60d4ca81699376e9ec5d4038668c2b92eb257b2b83815b1ca8976bf9687312dd361956b1aff3190da4fb5cdb6e3823eaf55a9078ad11a04251cd74109f0d9da44f86f1d6f70f369bcae175b5cb81a2c1dd834e76e2e1ee3eacd3a7a6ed78d6a26b6c99783d29175e10e948b8d53783b569b4479701a64e0f8be483b9147b5ee698e3b2eb6c1fa86836e9e2959c234c36c3031a24deac4725fa4a7a57837197b229e86fec8cba3341b642fdaddb5707870e8c51cd75b776e9d592595f6cb174bc5518d209d535b8d94f2a389acb87d2d469c88c5b29b31be997be63711b9cd1548d9f566ad5235ac06db6dbb77e1b5dc0eb7a862dc68d11273b5b12852f3681fd25781f19a9756793da6a34d3db2c320dc566be7e93732487083e79afd88e4665813) (s 125 (k 5 9 3 5 16 0xc4bb7eabc8908fbbc1509a4da211ee5e2dce073af026c34c3152f0d818910ba96ecd1ad74a04a28532f9484dc0adddba3356aea2531813c9af43ef8961df78272f1ebe94c684d6b15a678303a5f0ecfa86980ef29944b96b5ded0dae5f0c461b76989eac72ecd0779d58182b1654ad8397752e89c662690fcc01722eade6df782d67540dc00dd54f2271b75cad618d04b9aeafb00480c00e414d0c9950a872c99a70cecf165734030cc5081afa762a244b9eaea970ab34e82a7b374e2b4b980c14cf9a6c315a5dc415ff92ee0352dcb05a5dc164e5dc86bb6882b0cd7824d54eeca6049c715925abe9173b6e9706b61dd7295a2cfaaa4dafc24f4416c705bb79be01f9e2d57470c6980d1a41c026d83ca5c501269b40794e18acb98297345174b5cf09ac5041b66690ee8b1264bc71a2d233478ad6dec4d4c6b22f13c7906092c33da57b4e5c2481643cdad5ea904c0cbb6581971261cc4ff4891c74a135abab34a42d9ff435715a439975f938dbc702327e913d79ab441ac4982f5e054abcd1b82ad6b8ce3a7d732da0443ca13c97abd2c59890b5c2891c603b2e5a65c4fada4f919f1f1dadf23fd4e6b586dd39be61b2b8c95abd6668e289c8e0684c2b) (s 121 (k 5 9 3 5 17 0x3cb6d6e77788d7215a85dca8bc511364d12294ee2eb07469f109f53b19baa91311933c9bd5e725daea799d36f5744db2e0b8a0899576b6fd81997000b071a05d3e89b67477582d32f2b07c2c008cd3d47b4b92b446a5a65ca0faae997f1882264be77283fcdf388b1896ea03c055d960b2946fc08b41b63ddaa7c84234a3323fd263819a51247d8e1b8d2f1b3a4dcae458d3f4c1d86e77411df811e34e0b557287cf2ac7c81e783433a38af4b0cc14e6ef724190d94c308864d170b049104980f1c0d8719516b344529ac3f1e83260b7ce0b7cfa2c69b60f6772f0b4daa56755ba7c061d2e821d2b2c06189624c474b8f8e948bc09323dae178e6d13d56c6a086ab9580dd426a972a274658d1f161862b9418e99e0b22e065ced5b3a734c562b447632aee9d3e52aafccaec6a00613518a41a59eb245a6d61c0d5741a5871922c39d671367d2d6b1ad46d176a28d2145c33e1a9e96a368bdd0d655d15b36348d6a8c862b56b0439993d9ac93ce90734a353c2d121b74b50a7caaf3a1a2312aac5a931dc696a0b88c12dd6c4adc3c4f0e76b6192fcd6b1ac49a289078837c6d9a2f39d1bf30542c0684c2b) (k 5 9 5 4 16 0x5aa9bbe0e35b5b2b2e0d0198f48f32a23919976a3415b3b798a349a34dc77932ea799b1dc69917abeda9934a2f3dacab94b1e17dd66409b248ba13057631ed44f7067427adcb6a8a22265b4cf12f3dd31c2b11ca4a98340e6781364b96dccb2c7b1ae5e20742edb42f61953b532f47f3414692006b34c9b33267b93da179532d5391e76f9c94cb90c399521659a3c97e68563c31e0d2024dd347a17121560312f16ef4c9372aa6777d339519343d569802e840a3cc2af6d84da85de5401312157599c91f43a2c06b5a28df68ce3df547b951f3a2caec5e65d06d8d666600744e356b6f29b2321bf95a6e6631e76a35ccb86d0195604f15fbdde09ecedf9415f8d8665f17091e17c6468491a0d6179a78e342aec68be7ba0bca9473b5bbbab9e84267c40b754b5cbf9a25e8b8666944d4d0bb6dbadb6b53e6c56e5880ae94ab2a74b4d285dca2841331c956035acb377ba85e55e32af1b47bddf65b8d1460e4c99ed7593e560a4df892982436c00ae4f09031dd6c32c96d0a30c7266e599683))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x81804000000000000000000000000, 0x200000000000000000000444047e040420000000000000000000000) :=
  (s 124 (s 142 (k 5 9 2 5 19 0xf34fb8d10f2afcf83bc694371a87ad0687943d682381ee60b9250f72633a1b272221e4351a8d8bd08c6d8fb2fb50fc58aca9d0c558f15aa6858d030c7d57a2619aae0735dad8a0435d6e90a8645e9938fe3e1101744d576f3ee1366a4e7c3db55a8cf6c2e9087356321b4322226958ad5aee451af49afc68923689c89a8d02aad2b71b24c827828bcb2859e4cbb908eacfb345fb244fc76154ef0abadc51cb2f36876055c6458aca85e8289d4d2262b044d79030a61911e100138d31c3c4e57890ae834cbdd10d79b8d22226cb408a6f84828ff3f411a44ee906e4aac5996669e754cd372240ad00b385f3a5ee30a717490a400af4c540995d27163b8d3d4a8c5880f688c89b4dbdd5b8cbf840aa25c28adce902962a45f16659ad75918d073e3b51054f7355ee95bc9c298b086997162a8530ad5373463a31da66b4d94abaa67b5cf69a5441f9bd39ad36c23456734aa65c477dd62def6ae5eab0a015a93ff4903c27746b919888e65c2b42c4b) (s 86 (k 5 8 3 5 12 0x1b9408972adfe652bb97a1c17b9049930ad5255d28e5f462932f0afb4a9c2edf85b9729e01588c532341317ab2a9ca719996c98592f6b04910cf4a7d913f65f993722091d4d655a2b8e3932ab8b158f90622faa70b4cfd9a9ceab6fbdb8b961427d0544302d2b7526e55e16669379a9281c2d57b580d26e1403489b249be2a282560b4c988d53a395a55c52bcebbb2dc899564304633adc506647f2aac27aa558312d0b) (s 78 (k 5 7 3 5 12 0xa54a9bd0026dbbaccf8a371aa73ac14f97bd53c0935cf6e1343d47a961c942d0775bed43d288943e6b01a87b9128ebd1957608e00bd406c0d930240964009cbb6edd2e826c1cc9a0c46f83a5532f4309a626f818bf5028e4946c9c4b64ca70b02d0ba4d2dd50d46eed9175d7f50b51a8d31a5623) (k 5 9 4 5 16 0x644f224d1d00d2ae536aa37b841a59db20bb526e0911abcf874a84702598dc6f9623c5c09ea710ea9e684791f36044197a5d5f7747b7618876578645856034545493784dc68962bcc46935e93555f24bb30acc6cbb5e16d2f0cc6bdc887582d3ef4af43182dde9589f2f820e968691f63cb31bc30ac1698d52b1983ad927dec324fbd8c664451f278e6731a1791ccb951552ba18f776f453e609c1964c7039ac2682853a1a624b95b1cd27a9c6f82966fb67cc264385aa595c41465c8e59c56d34af3cbf340a37802d419f711bcd63ca5eb91615ca917fd841daae047cd464a75c976491ed695e418ef32f32a309a1ce1876103b581635cd1083f6b059f7e49f77630e878b37a022c724483fd72fb5e188e472cd998276f83c822c4c014edf031319d749939851dd64b5f6d10c992d7262b7123db866afb6468e79c4af13072661582d6bc16f9f878989b07c1b5d80498f393582d63e31780d8ef6dba3c0319d6937298730a32ae9245d0a6ca54e922ffb6da8d666c745cbd483923e49d71d48c6b993a8f19a1ed89d4578b33dbc06f70eb8ea4638188d49e235f9074234eadb60983d0eaea4cc6a1ee544ed5cb9e66806c8d0b050788939705ca8572490e8ea37303257a39197d92fd608f00cb92d72625810560913edba620bc78417e642f723f394e179a4a42b7db853582d3ad0bd1826413c8929c26aa544a666b9252189e4b55bd0c6bb14f961faad159c0d12859f26b69a15c5225924cbc62f9bd8f0351881615d0ddbd187c3127d64960f6289cd6140532ceb2ad8b)))) (s 136 (s 129 (k 5 8 3 4 16 0x9207b5eb905321470e3863cd2a54771b5bad422cd52d3b9d7ab910c38634dba4e9d23ac39596201aa590ec60dd0cf91642f59bcfaf14b9188d700acdc471966ed9b6d88da61371a38d317191ab1e2e40cd6c798cd32c91c56c3a4953cdd19b74fe393046ccc149274637355f91a93874f96715ee66888d78d0373054775ba8d722c48b359b27756a3075f4f8a870c5f5fd238d3e9a4727da8d0be494df3f86ad9697595191f6ac68b6b4828cd786e3c4a2a93628bd16e72349a0099c08e34c0b) (s 144 (k 5 7 3 4 14 0x31839e716a818066e25e2e94b765ac332c10a387ca832f33e74a393266ab4480794997b27e77bd59b65a0cf6e245bda9971582b1c08678b049a9f8e9285f178a0ba4d7f922a0d23a300f433285ad50312967497481e0072cf6209243527158e74f5571433581c3834f12d131ba8d6ccf12e2c0950d22ccc948f6f12a4e463dd5249da8c6d4e4b) (k 5 9 3 5 17 0x45b343536893fe6b1cb25a04cabafedb764f8272d10267b509b533da2315321ed92e86c373208db1c5930072b45c0e6493d025315b67fa3890170449cb24dbf4876fdcaec607d5faffc3268a04121a260939aedfa079be4b11a0a7cf9024c8b454f3da00860e2d13fe09792dcb04cbcdf2484eb681e8e081da825cdfea240792dc804de9c560963f4e2921ca5abc549e84d193c09a2413c464d33e34a3e44fa1c780e00add06492e59a6d69adb64b121262972c5284c5204de9ab355bc4d3499a1c8cb5cef78bd59c7b2dd02cfc6944cad0f6d9eecb150ee404bbe607e90ef09960a0c81b5311b8b67a2bc7a0c9c96cb64e67ae45317b5269c30c69270684467082668d5e5625c2535ab718ed12eac848fccf8f8b1660375d3d9b8a937e48cdd1f4c0c93a47fc04331ca70f2291b5341a47b6eb1f1970c795ecce0767bd511ba7d0beda66cf60734d1db225b8f5cda25993cda27b8126433dbf44ca2e5f82ac99038ae6b61b648e2dcc8cba5252d5d94488ef91a40cc9c964ce24523f572909d27c7091f2922cbd28c3b0e24b2600c0b11a03449869b7d7c684f2623408e414dab8e48b4e39f1b91932583cdeb46af499bc09a3c2f560f3027c27792c920b3005c148bc4f97c202ff97e684e6ba4e24c72580d0b))) (s 138 (k 5 9 3 5 16 0x89b13693a7f0d1075a7c702b5f6e596db52781dd6f45ede922df04886f69cb78bf477b4c6e57d931584d8266584d81f0d2ae2df83ca8b3d1b3c94d6729ed365b15acc46c378f0ca56ac01f0e268fe95ce624089e85f82a2adaae95a8d193d76f16ab5c80fc4959d62a6365284ec7162b62fda6b7a292e52fb4c6896b342685aad4ac69aaa22525a52ad9e9505d0d22c264c5a06529f6c96b45668f537df08c9a1bc35a743679a8d5ae4cce999cd66301a27e2739e270bea469c16393ac33c795208c6a9722684d6819a596e7dd2bb2038e5682dcd76b452fb1a0c5656fb51169e250b9acd52f9a3ad4bec8d740fb6f9d9426455401a90e4eb94809acc6dcd558587221bc582da5e1aad6a03322687d5e3aacb7d491eccf52dcfcb01a2ddda681e39bad99a5ea305ae7bad6ae45a54d7b9857a6d11609b1c28e60b4ac69bb369bd95af6535824ce444194d9bce946c1cc20d4becfe4cf3afd57325d900cf2678644b51864f325ad26b0262a79a492d96629badd2769c568e53c1cb7a74b2791c0bb1a2870ef3ce7755a3cd71554e93c9ba00d0b4566f2a45dd8831a027dcf2474658cebe4b92f00605a57a9acad20955c113264d79933aadf387760e7c72c89a0da6ed716eb656863d1be45be9983a9322675b0d8b) (k 5 9 4 5 15 0x2b207c48fb083dca011a2346b621f764b74ca5e8309a976b87f03e1f40e95a6d7272a97a0d8b2274350ba95176a9b426d872d17c68349b25e8681eccd468d34af10ca8d2fd4d8d3d152f51c070648352f928a83b5a10bd41a695bb315b2dc9abc689b6ef69b5c9eb3bdbd5eabc4d7a21743ab34543a55d6cccc6239499c3234d468d660d7609accce437abdffd5689eb74133382b1643248326987f976e608bb0836a68bc9e1f901c9626800511dd76b3340605870c92bfca5e7b44f167900d5699d4a5b9e72fe4fbbbd58a3727a311b57c6d13d496a2555b3375afb6d3552fb557d960a90ee65b9267936eba5775b3354a1761accc6085049937abba498ccd49907689d5e5b8a6e8e577b33854bdcafb7ac55a63aadd990dabccea4ca61e68573239f4cd120a8b04d08e582bf361b25ca8959bedc242e6b0cb1eca62ef42aad46eb7d7d6c556e8aab2515b4cb3ce912d2cc27e402d92acf5285b1675e8e76b266f3a12fb04276006991dfb902fd96084c468d5892bac89998aeb331dae266b2a3b3b9a05c06917652634a213dc813d67737b2fdd2884c160aeb1522eb6dde65c933391b5311a77a0d2a64b43885d1508e464d069115334d1e000d12dc217aa74cf122b70b01a47320e250e8c9a244f804454d59f26984ff94e578485c89c80becc2d4ed58f32685dc90b64901ca2cd315accd46536c7648675a2cd76ae245622f1e94d0775fa9dea104d5ed438a81e239aa264346b4adb9ad3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x40000081800000000000000000000000000, 0x200000000000000000000444047e044420000000000000000000000) :=
  (s 86 (s 85 (k 5 7 3 5 12 0x8ed49e090490dcba52381efb4abfa703d6b0a58d17bc982bddad68cf0ce9604d402666b73d5c20a2d0565923f1e0451f52135592ece572269f08cf51a67a8cc98a4cf14816b5ba81ea10bb26eb42fb2d3e6b) (s 124 (k 5 7 2 5 16 0x2d0c90e17a8a9e32485a7224adf6a1f24200829423bc3205d250f10045e7c385365eddad1c32bc44df69974a557c0b9de0579d15f8ef7621695c5bcd266b5e25dba24afe75cd7a9e0ebebe39bc99f13b771e3c497baea579f13b31c91d2f02d47a36ab79ef8ab5e823758e669c6e4732f55dbe45013f5c2e65e4be2ebfbe7021a76bc5eaccd6a8ed4464cccb) (s 104 (k 5 6 2 4 10 0x14a52de670db6314f1f8b6bfc8f25bf1c2fb3e97a3748adea9c7ce6cb2cf1cb354d2b09a45edb9842d47a940b78eddbdc28fab) (k 5 9 3 5 19 0x79003dca69170135965868a7d868339dbb7c162089c9789136f32e524d26d9dd347336e9a70dedb7afdb16b59e5791dc2980dccc97a70de9de04656585086e582e780d79b25e8e14d9278214f1a256f20e5f0ec739b522f09b2de6a80ae6b09ab7a1612f0176e15c379af358bb3ec5eedc9372bc301c96459e4cf3a9cd1669c3e11396a5fbd189707f3a7d8d3ac29eaf52d3b3b1de5e691ec16b366f354017a35dbeaf0da2c49e6568d9da91d680bf523ce6c9c05213b5b0de696623fadf631f5f8c841987a3bcc938cd310968088b06481350f22d4644f56db77d95fb64906cc84ba1dbeed3266dafdb17993a3190d92c7ed116f34c493b2ef5e624bea856b086a35e71ccb231db3fb331ab58ec59de0feddac0b2cfe6a9a11e7575b723816a3ea71c34acd269039b33ccde62cbb7b80f43d4993858c8e8a14cd260d2c78e78b7d52b8c96692f86b59d6890e72ad78877c5259b5bcebeac97b263d6fd9d1b7036f5e61b8b358f95b80c7d449ba9a53fc61972bd80e72c792112b2a85376f0a15ef54280644ccb3c8051813b50af637a85933dc7d3467bf5d3847a6e03bce13b2f940e1414e169b81c2b4775d8a75bd5d7758f23ed5674b992d605d170ac7bb08f24c2e4b40685a56135419f6a6414ff30aedc2a56d001c16e35db91c9680d0b4ad1afc4b74609928a2e96bd721fc90269972589322d148e690eee57a224df33192f6dbc975740296b3bcf6a55571db63719916d185acf265d8fda61ccd99b24d87566581309aa03685314bb341f162b71bb1fb4149a25af348bb08725727e39c91f990a687723961b40fd95064f8f33c09933)))) (s 82 (s 85 (k 5 7 3 4 12 0xe4eb036a846e6786d8bc44a936e96398b35a7237c886bd119ed0a60bad64354e14e06ade4790720b3c1a264a0f9b4d26dc95ae45b4d16ee5b4d33d40131e739c436f862e26c175bc8bdc853702cd873969b24b592d425ad2f1e3ec815dd6f1ebb49f7a41e216b4b451a13) (s 104 (k 5 8 4 5 12 0x1728df11e7a85325ad5824293903a56e3d2e9452e7857a90ae448385abdd2f1e6092b8f82b308062cd960e1c0cd80e10da6a77a3f1c2c59a56d6365d2966857168a03b20a675fed72eaa7b7c673ba10c00f3d70f62068f2eb49c341b6119b2d04b339c932d98e6e990c299af0c429ce5088695ce7a9c6a381b39ea6296a6dcbdb1459b6da97e5a39b130f6a4936db9967536dbea2976e2f352c551325a5297a48b24f4a5e71996e2a8992d49e53e1866c91966e8326767d074f1633359a831da57b833725366e49580d6b) (s 74 (k 5 7 2 5 14 0x3146e4b6c912629056bb7a8a5d983cc5556aad4e7c5258e49ba92935accbc5d980dfcf15280dab9ca775235a9dc07c4b5bad96596470bd5aa4c5a77d4f80a7c3167135a9e937cf462ec6b1ea484b1ebcd4b18ed85593d290979e53874b2b409c9e940340eb3494e401a830a74357802cbacb16d65363863609a0e2ceb) (k 5 9 3 5 17 0x8dae0dbcae071b887315eb150cd9c8d4bdb387bc9f371a33497f11f7b1853d2d171247e3bb33640e96c0d0a26737927ca568889c899f120d97995dda92a432c8e52b91b64c29f0c33d48972c88062ccd5684348f41a97a7af561f7c4927f06031c8242baca00a01b56658645bc06582197034cf026bb45b9911f63552b02417871cc911e942de028d96fa902316d48e6434d23bf425e2562dd56927fc8cb52745e2152c078e6cf4facb942d23f8fc268028cba5e6f75d3dbccc86d47db64c59ad365a09bef99bad4996c9a93bcd64cb4be8b11ad73348f0421a65d19a5133645adb3c7aad5e61b406ab44695c4d01aa4c86ade0a178746117536f225c076fd4ee6f979aada3e0b8b21bc34ada69338593167ab2b598a4e8f55ad449b1348fc59533bcd457f96a4178301b3354bb07cd152f11eed9ad27640a6a3c56bdb744e45dd6f45a933e665c6d93acb125725654b54b9f38b71a05cc69f772c064dda513c4356adb6b4a2527c321c0d020394da6d2d5267ce2e9686d026e4038278e3c47cec7c9239663ef1c9ad331794db6d937656a93a2d4b3aef30b6888fb083ccad38482b5d559baa9161b5cb418b315a2b5c9e25066593325bc98bda691395862c33e77252794d550e1544f87c933d0979de4e896a654ba9744d796580d8bf6b8529753dd6c5ec5a731b17857e9d385473b516fe7248405b9a4ebe1af34ac06a66cb7da23a6b64eb461515c66f68b362d2bb1a534eb367e52f402cdcb018f3)))) (s 70 (k 5 8 4 5 13 0x4827479949bc495ca5cb18eed1b845856ec05a17b7376e37924112b0da1791705e1ef299f63cd7ac2b26529df597a3bd2be1a2d8a6caf56a4dea6b265f30da3922e83d55bda85b1ab5229eb3af562f1510e9d553920b6fd815c16c3c9b89d3a7af4f4ab7cd20c4f9d3735db55d8f45df6ed38583f47536a3e5b99ed9273d2928a4c2b5a7ab792c8571670d79c4da3d7d9a899da7a1d16d07fb12ffc9dfd4f5e8f920517b502b01aac1009b2e3a097b67c3920c89966696815c4b260f3) (k 5 9 4 5 20 0x189c491f828dd59284ec6a5e48d482e4df7e38d426ffe649e9c19541cef962ddbef8b74afa85d998e6c46b37066a4c36a1722db3cb15835c956ae49f259ba93618a6f76823c096400a6b57494be9327805af138454da69d4d6036bfe83d491e6acb44f6f0f5335e30a7638dba3412f4c8b167437d8f5e445c982c0dedde98625cb369b2475b8953ba47bd8d49b33acc2a93d845cd59353b6615f278e1c13e6448594920de79ae9214c96a0d86a356fe3a17f3d72f47ccf69300e839225c33a25b35b0e2b048f720eb1cf9358b7497ee74eef431b9598d11ac73e15ec4688d11e56035c8f1799304999b272f45f3dc5ad7a6032608df3f8b128ae49e278fc94eee91670d86f943cd31d082524da998dc4b8f32c7159ac5b6df06ea12f01a04c06bc7195ec96d9f36857b3994061e2d03a5ef534e3cad338485d6fe54bd0bb8c59c301a179339542fc5a93eaf46cadda5574a688c89de7509935698576a85c43aed37c90e8259ecf71aa3222276db527cb2dc43b2dd8e634f9ed3150ae8b7bb2b01352e45b26877f53024989b0a5648b96615dab4da4966cb241b42e8ac33e3d76a85fd99ac93d1c56a5eab971dc45ed45ae09c48b3d5a1ba6c6d368e8d8c29d72974051aa26fb35ae97c05752f46b509bee361bad6a60dd9e67d42f3a52dd879bbc7bf24be12408c94ff9cef80dbe613166a59f35c9d05667d9bb2169f382e52478114b92ecf120451f254a6b4003409a02ba5b075a52d349a17e8d354be86a71b86e5ac87890afc3d4db1c6a369a15ca8995a2d682c7f90bc00575a4212d09b73))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x81800000000000000000000000000, 0x200000000000000000004444047e044420000000000000000000000) :=
  (s 142 (s 90 (s 128 (k 5 9 3 5 18 0x634dc1bbd75a048372ae05824b36704d9cd8c5e5643d7d43bb5631d2dc439ac155ba534ea196d37c2c1726837960531654c14d2d4c986442d6b44f670a6b31b659eda621625ba9d250569976a753a4df31c89334adf85a00a73b406e26d50ad8b30e3426190bcf6cd11ecf77c94864a8b5ab7e4b24c9cd23bc5056595bd0aabf13639cd6892af0414f479b42f15aacd036d56f3589322ca6fe42b8b26875e648f4aeace1247d8217b70f4a093e4b8e6b95a6e0a1029890132d077580d4201b74bade96f0db5bf9a3a3260370b12724c865e0d3bd0080a6e5f644ba5068d937d93ad91968364b8e529853026e9b02c0e483dae4434512769dda3d7d58ad0823fc8d0568b40968d675a2df7dd689fd1062368bd0dbaf75a128c122a359978d57be524cea36c635df744e4cc553bbcd51bd1880922ab5af970fd027402b45c2b1515a264c51a500b15b5e1931e689c1955b8d2b) (k 5 9 4 5 17 0x8d43e123c59b8b532e9432ec6640ba294d1ad799711782f97720dbe5c09b8df2ee5a30dae26981d36a812705c8dbbdb681607f182d930b7da8b301a164366be4b9e1657a715ea87ebef8add5d6644aaed6960990d6bb542c36e9d06a8dc016234acc688d7ae54fb2679934a3aa84add459ea456a9eeb42dc986d02e25dc045c2a1256ab37f644f325a0261b6c7aa87a5635dc7723faa05d7979b0cf1e808f0ca04ad14bccf76013c190d13e69c86a34e0b5c7a022c9337a0b198d12204a117a8534ac6b8ad325345be473ac1e893d5b4e916034ad548fe3c36a1004ac69c2d1a11f638f85160516ac25635c17aa836888912e141ad2b65655275ddd034c0988ea6d1000e5282995118bc56ebb382d175e0640743c46839cd6db7e681f9681d79a25f9a4d11fe4421735a05af53e2080ecb66f5e66340b8b5638c968042e3ed6bd7aa20dea1937efe1f69101701e1214d625a130ad06a172af99d4a38d1abad92e586d0e31ec9e2b18e546144268304589b406441ac8e9f344e676f37440ad2f65a6fafd0e7846b7ebe06cbc396731ab5a71209654e554e95a1311d2e13a66ffae5936eb7e16030a10d454456226895d906d658bca6df3c1bad97c3999604deb)) (s 86 (k 5 9 4 5 14 0x35ef2642a23cc99ca4c72c93a073bc3685e35cde1b47bf17a3b1ee42bd91a7682bd978d7bdc84bf59a7a5ac6b6daa31fe9f726197e3e26c10861f4e077acf699ecb32c09b6dd6f991a01b05e731533cf9b16ed8291a0db6f44dcd7fe15e9e8f8f0da37cd6158ada2f2be5b9268999160377287e21e74b6db887ac73344caaeb1ef58d609b24c91c4b04a770ae2a431ee2b54e6b442f26216a34270b6a1354e85e656b5502cf6d97c5865680a868b6e1639c2f0c07435080816c2d76435d7744ef5fd50b0cad669b1ea14daea86bc1a5413c56307982a216a391a6ff8bccba5aeb7028c8e65089792f33707b58164cdb6bcdaa62779a2779a3575b6da27a66b5d2572a38af46d1e8910684605bd69586615084cf976f5e655d92f3540ed2df817b5ea81eeba00f5190d2b0472f5d2b76ee3754bc1285965e9124dc4e812bf57210610b766f9abf88eb5ad1255c0f12cf6fac1e65efb7494afe1b349a1810c9f1647d23ec73aaf9130591b5bfb6e1b4c755b8a266d98ef6fd2afe04b85325aa56e44cc4665d93) (s 116 (k 5 7 3 5 14 0x199a13dc2d16486a0c9814e36cde2499720a68348f4409a97725ac6b3da02cf4137a247284c86d62bc4b5883ae54f680426ab77f2dce48b611d68c9f4d21b6ce400c8b4417045fcbc45e26eb9adb6ca91e0341d299723ad3166395a2085a3d856936f0e0a93704362f0a4668ad7c7a28306e848b4c8b05b77d9e14f495e0fe93352b4f8d32c13361935a1c9edb2c078404ccb) (k 5 9 4 5 16 0x665d92916e3932e0bc38a857702dd142ba8e1aa5df2c32cf998d953295825851bcdcca56f3409eacb721d8ec8b75045e0e0bd4adf3545f650bb264ec0ce13d629384a916f4be8b11933cc937e4c25569162de1265bd2c949d178e64d825ca48f33c9376b1ced50fa2f927b4cbe3e6900ad16e074ae2bc185709575a0456ab31c8568172add04aa914b94c135accbaca9e424e7b6c84b51c4d0da645db85d931593d664e458ed12d91f2cc43bac8699191d70b72c36dd4de219689b28ad2663b787d3aad2b166b4ec6f1e7decb9675d6a93a0eb4d3fcec22d13455e7c31db64b1c5ad33ac86a5f37864469353b9110d4a7e3908615c0d41cede1344dc06d348ee33db84cb6eba11b3abeb334a2d735a9cb260969b55a568002d7e969b779a42bcd2169cda690d2676dc1377a14d643800923c06ac9693774bcb20713486a164312dc4ed49aa5ea4998642f01a09bd18ef230cad712da96b51ea433c5aa406a9745cb284bccd3c5d93f5cee59beb9a6898edcee59a88bce1f12d33ad09a654fe407455af13e28a6f0ca8df6805ad46d375a1199256eae4e36b56a7cf6286d70921a85358b301a24f516497524ac88088d97e0bc614c4691e0412d726373917ccdbad2b2232d7247e648f725ab5262296cde8109ad615f253960b3379160340987721b04e4d48b436b2cb1ea1382cd2b31b5cbafa9518657295a73f1bd9bec5bfba61912c8b24890135ad12d4437cf41ae55b8511eb59d196b4c6b)))) (s 146 (s 86 (k 5 9 4 5 17 0x6db49dac4bb2a355b2a6cd4217949b7511b4cb0278aa7812d4af1cea844db3447cd1a57d5924cf8c9b385a6fc7aa4a2a7a925d81134ae47ab463116eaec2dbac7ea1178ee534efeaaad2b3db69d3ae092fa4c138de1d558f46ecd146f11af5b2d84bb1471c68a9e0db6d144b487538612f8f41931563d775570371588d72eac4992c258eb5b4c46a1785cd7936cf32e2463b25cb4572d1c962912e4b44978d4c26d9ee4c93c7129bf0ba4bdfc35ea4fb212ccb0271936053f2a3040b0ce9253c6d6ed6b70f3540112d3ad798ed7bcead5abf1b24545ac54e80f21b80a70ff280c81b509de48bb1df6b61e6649fadebd0829e2a3d224ed58c6b4ac2b648508583cb1ec78e56866a815d47a484c32a78550bc11bacf33d44233391dcd92f6b7cd821c396a94fab6c80724202455add9e37463116ea432b6a9b0c3692eb31af07acc95b04fafa5d6ec332c32a331a56ab7592731d46782eb71aef33b7a986e75097a13b3727792161e6d170c91ec18c693345c6adb966e17781461a434bde6a5e04ff36322df53d48dfd9b6c5432e49ee6f267893979af1d9f508c868092b454bcc809b0c2b2662a83526a0a66f58a993e1b0edee1ebc2f9502de09a672a0326935ef0ac2dd9bcd51cd68986e0a044ce1b5c5f993cf0e55603786f5aa4ef72ca9db75381b4cb9300998dc2f2cbeff50cbe8d43cd2604dbcbb16baaf0b42f976fabe15e6c9fe36b6a4e73b628290b478b6d859b198c4ef5502f6b6ac2cb2f4e30c865d9fcd21f91776b23816a34ac56bde7b5f6f2a5f6db0671ccd6d7ebda0c73e69810d6a8c999969933c8fb624b14e13d6c972ed70ba173425d93) (s 136 (k 5 8 4 5 18 0x32d5a2668b98e3931498d567af048d0f304e21188329305962d31a8ad32e4d4eb31781741ae5e66cf24c1ee795271b6c0d7d4e49ca99cabb24025273bd50864b6c6a4e165b45f872a259319b833248959c6bbada6be64bb3364a119e2bd1dad9297c1a97a771bc06e6409a938ad4b14ea4995bf7cc96b7cd35749d390de68334ecb70b2a609ba55a9599689d1bb5e49936d566fd4aadc23db7678ea691d94cb02682b221d1ecccd55a9d968973c06dd799027736cb5201bb5d968d7e312e116497cc873d4e82a6cb40858d58938d864dd6a5bd33a0860b2466e0b15b5029a2596d8cc15365b2dece62cb056aec9124de037b9f5306a96c66f7ddaa353fae99ea795ea87375acdda9858960ad344f22128319982c5724c164bb5371a13) (k 5 9 4 5 15 0x8d1a338729204d56d524d0ae024b86d3ac391b6abeadb6ed701a8972eea2ba4ed7fceb3526435c8bf5f19982b44b59bdd7d484aad52e331a0d92ecde2aa9c48d2ba492d33c895a5be75433c887e9d57799044c692b7270b1cabcac9d4196842c1ab52aedb7f46a7d0dead56957e8905237622cdc88ec526236d65bb373e64354b5bd6e32293318d256a98a55a979f74228c16fbf6df5097d675bcd5d6e341933cc8179502ed9bee95d96a94a7136ab08d60add2965b01b2b6581725b99b2c9529a568817528ac5adc09213667d5be66f0a3829a53549dd643528cdec92b766cb57c5150b3aa72ceb8c52f36dbcb2db72b7dbaaf13a0c525e58659af284d9992a9488acd895913d4f5f6352f92ebe4988740b38dba849510990d3ef24d4b76457c996524afa74c95ad098b1f2779f12f9202d4b954bfaba4bb31aaaf46f592d15bdb6dfb2ded2eb15d66d1cbf5abd2bd4b8e0a56af2a6ede968f20b2c49965bbbf86b8a58ac46b865b6fb2a11c076efb71555ed36524d5ed4427accc6b9c9b55e4dc9b85b0cce3486f0e49c5fc9e4a8f26ad755a97b94a85a778d67799b33648432cda955663d1ad3))) (k 5 9 4 5 18 0xacd5854b37452273375bb338b9a91d240b91477a21108ba55f20d27f1517a532e5788f52794f324773e9335c404c885377badfaf37a0de2c099160fd5cf27a0de2e6806f101361c56eb61325d9017148a58bccdd6b66458e469e0de3fcee54931ae24ba9b6581361c1789c4f8c5b92f9c019609150d23f0829cd71b45b85096b7196831e6bb44f75b25d94e58fb61814a05ac8b648aad763a9b53469d664831b0da41be48954d1a72ce5264318e98b618d779bce8df2f2cd4849b15b842219dadfc34cb86409a6dd190f06b578f86a718ad15afb40ebce6804c3690c1a64cd925d7776bf8d5439951142e732942f0b9ac168666b749131c0f0009d9619affb266a6982d0a7648342615e4f4821f3792d41b6d351e10cb2036e3756ecda30eeb45d1bcd364df09b0696b7490a6f8414cb2eb6b741053360964b5c72b6592d0bc9689f1b78b9199604d132ccdb27a2d7f669f40e7841580d0e064cb8adbe61c01b5f85264c337cf2ba67b9c2f46c5864bf5f69bedfa8351d5a137ac56ade85c099996017919292c8f29c35d21c6160eb2591df6db2c7ccec93e5961d293b2ddde4b5c0137664af7d10d4ef42ef7f246b0c8f362c068656bc2e236abe236399d663d18a4f68539a4a06db2fd1e93dc96584ac4a01325a3798848df75d96472ab18c8b34ce46b3163d186d63a26cea4c5bb978951725ae40ec35b170993e681689e3485e139129646342615ad3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 134 (s 81 u0 (s 105 u1 (s 97 u2 (s 93 u3 u4)))) (s 94 (s 85 u5 (s 93 u6 (s 77 u7 u8))) (s 130 (s 104 u9 (s 129 u10 u11)) (s 126 (s 124 u12 u13) (s 118 u14 (s 102 u15 (s 98 u16 (s 138 u17 u18))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
