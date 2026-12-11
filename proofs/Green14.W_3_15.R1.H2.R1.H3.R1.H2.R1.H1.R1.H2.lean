import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`

Proves hypothesis `H2` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x21000400000000000000000000000
private def initB : Nat := 0x200000000000000000000000001e400000000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
        i.val = 108 ∨ i.val = 113 ∨ i.val = 94 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 113 (by decide)]
      exact hp1
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 94 (by decide)]
      exact hp4
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 113) ∨ i.val = 106 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 106 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x31ac283427a8af2394b5ad36a42563792ea62d2f3273a93b359ea39ba2aa30755ca740398c8b5f618f58607233494e6490959da077a185866b579c38a5816655515a68698299543d7c629f4f56837b417d7e9674938887913e53983f3c489a59785d4437898d434c42479245464a8a524d978e80
private def palNc0 : Nat := 0xa6a8ab3632ad272e79a42fb5302d25aaaf353b9e60a9a2ac4e73409ca3588ba195396149a73364a09b638fa59d66727775995f5441683d5c3c3e856b74699062388381569f42513f9196825a787c48577e9a4f89555998864a44887d7b5d4c878c474643533745938d97524d928e8a80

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
private theorem u0 : Impossible (0x80021001400000000000000000000000, 0x200000000000000000000000001e400000000000000000000000000) :=
  (s 83 (s 125 (k 5 7 2 5 13 0x1528780c92af1b2db7cd331e0e3df530186f2b0edb70d0d31fd00cddcd2a2add3385a0b32062434ceb2582fe5f78ed41c53454392fd741c995a17298623394c13290e3906f87dc1be435b92761d60e5703ddb2912eebc623) (k 5 9 3 5 17 0x24f029eb71d8fccae7c727836df2cd46fd586447a523fdb0721ae589619b20eed36530caa657f4503d8603064b15bcb6070e5ee412005263b6ebbce8d31e281364779d8639302fc90b24897f9a77e500f102d13bcc463929a59dcbe49ca606293ba43cb3b97a304688d2b91ac7438df940321d177975af5ca8f754815d6977b54fc370723e2fe691d2ff1af5c2412f2accbbcf8d28daa5998f2ac2744e5f0d63b1f658cf4b3f85f80df136cb064301c6d73d868d1d2eb29a0591d10672a47ba027add6a37a2b2fa839924abf44e781f6b47bf1353867b9339a9395c3d1364d4c6a0689f7bbee6c1216e17a981da877c08302f4b15ec8f532a4303fab470e25a169341479ea8a7c7b61745e3d0879e0c46b5a6456b0f4ead11563a31df0d01fc1386160581dcb6caf129cf8207771bfb6d3510deb5c812ca0190d9297f922d85bc59910deb24a71ebe571ce1f82ab896cab5965cf91f2965cb7a5bd9588e69ca5880e593a2ae520795c280a3a610c67b392bd9a62afc3042ab2ca5ef9755b67b9e42b2add3301a34399665745e277eb2bf6dacba57fc60f0495a16db61956f95c68940e999d68589770e4378879c2e57aa23609c8e582370a0b90d43c0ceb11a38722e8b694c471a68cd9995f436c0eaa2dd2fde69bd739b19eaca747b931ceca68a7504d3bf033341a2d1a4b083ad66734cafd3344ce96f454b31a9d5bada3c15998f0482391d2d2bfb03bd4793b84a21cbb83cd12390fd54f199534c4b59a35215237fa61887817a5a6d470b819174cf65c1a812fa842d7e3)) (s 74 (k 5 8 3 5 15 0x1e99af27f4e17a47923e1fa672a36b938d367d22306017d5398a3dfe911c2d3afc43b6d94772516859a916a3c068be3c522c29e2e151e4425dd9a0c9263f16ee255bd18b74ab69f076b50f0ae2dda6e55869a3c39af0e29c2d8135f0fa5be02bc2d8134f06a312d946b6b8a80e86d1f1885f88611096568a24bb50811a6e34eb00b6e34edfc679c2e75dd805e8fe6a8039e40f2565a27c3d639a175db68d3e0239a60b6d0ee02cb4da005686750f031bc0c02fc90bf9a23a2d520a03e54dbecb67cbe5e3cb6df2adf28d39cd338a81a166b83453cde523bbba59ec7345a2d9c0db3cdea9a782629c4f8e7e59fde5378c582322e0b) (s 86 (k 5 8 3 5 17 0x765e6d3313cd5c32f5238ac389e934a7b179d382f5254c780971982d944f1e60584dc3831998ac522d0e1a295fdc8236868b41c9c3edb20a985a0c4fb477271f2b0a72a74aee9d14ee9e1c8dd38093158965b4eb8a437a21e8e905c8f2b9a753402138f5dd23e9caa0393940fc2bddf37427508c1cafedc143ce1d3059afa375bbafd7f9d1dcf0723e5a89827a7808429b8722ee706bc2d7207e2d97c3866b5a6d4389745120a01f86b9160374c81ecb0dee5eb9066234282c8b) (s 77 (k 5 9 3 5 17 0x39477bcc13cf90a35a116f71982dd9cb0423ecbb3c7193af0781688af0d3ca8d056038a45a75fbba1fe229e2e012c564bb83451853a1bb5c30f1fec8d5bde0d5e18286ec3a6293572cabe293211a8f21535ac068d0f6e1f4fb295a0152046033cadfd6a7859d54dd0d01903b9d33c50a902342fc33315b5ca08e8d706e8cd2b71bf95bde11675b8914bd91644b8d016ccfad33f7de4d469f5eb2298d7534222b7f1a62d0b59ab37ebea213f223f18777b8b7d821a68b5b8bc1cc8d13fac76a2c16b784690ccb94c1eb7a86f05bdccd8b3ce9c73b4383ed6e9d6f795dab9e39df1b6d21ba3db67b4c3218d603b572b2caea66cadb7f7b1217736cfb572fc67b6e80ac8061ce8bada99fadd769ae4a8071368945968cfc88c106f2543579000f65fa50bc1b07165d31746562382fc6d1e0de2824c8b) (k 5 9 5 5 16 0xca14db5c815c78a68a35df21dd8b86a364bd7e3d1fc933c68792ae658592d0afc305c9d1230927cc2b9da14e3e051adef56b6a0d1a783ec857e1c52542946258a472e5e8f21be4172f4588fd36cea6d1115a8b705896f747da8869651fa314ee9fe88b7271b68695ed166b9108d19159970ae41c8d76028dd215cd34cb9346c91a042b648d31393a2c1769f4c901917c382d73cdf0f2aa3722df6efa24200a5f9bb0dc103d1b65ebbbb0da2228a0a453fa796d2ad8e60fa2f07d63975963b32481eccbcc69bc1dcd0bf4b0d51e34daedcd359781b30cc88398e41983c6a1ef4256db74881adb4dd6e8a2fac7284ca99677cbd877b869b468ff491d29d9a8d1069bc1a3248a7cd3f834b951a90451580f87a95bf92686c9c7385f0dd9926d9214691fc987e8f46b4d91914138669b1c9d7d1488d3645d4521a28b37276b78f9368fc2c368f7c468d34d45915b3d1c160dd7c2e84c751ac58d456cba3747dde2688e16d035b6674fc6b9fa7eee8a170cf0665ad603410a78b0cc9229fad6f0a48cb3a073af95f56a69f7967446e8c07058528b454519ce4c105890d3051857da615f68b42c6ba87ed7fbc17b6e8c062322f2b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x80021000400200000000000000000000, 0x200000000000000000000000001e401000000000000000000000000) :=
  (s 125 (k 5 8 3 5 15 0x46dfef0cf3c583340bf9e2c46749b48cef07ee406fe7e6db3c59c9779bcb26062cc072964c33b4f9e0ceab349f17371dfbec3f4362ba6e0483bf24b61f2ca7f0bb45ff98494fc4da66d34a81eedda25aa4619d019f9685b26cbb61fb4d96d114819a419873152ec7aafcb86cf51f8da6e12cfb1a518e8698678379759d25b851b067e5e27442b6ea1f393affadee784eb6803aecb92e16af04e782d73c33a30a20b165ce6dbf493aec5333e77939a2cf92d5d9f6993dc8e9a8cab8db07af75caf1a9b2c3301b8325b182db3850168cd950dde0ed3869bb2fb6d43f462c6da7b459c1ed5f96d356ab30dd6f6aecbba1aa0b4506f0c34fd97f458f79b4d02e9571d5a02fc95a6bf8b5e71371b2675b4d01912c15749f107d89a623) (s 140 (k 5 8 3 4 15 0x330c65a1ca2d73b4b9be6e921d8c580495a481c3967bd416e935ee533aabdb6594b89576ec659dd17990f01ac89b87ae3e87e67680765e22cc60fd38d6f58694179bdcd76c19d168b67c3302796d982255ac101a75aa409f086608716f0a71e8b519e49789b2d22ed5e64e8d3eccfbd96cb33c80cb3f7cb00576d97c689333ef01ac5083d2745e0d52e249c34fb33ef2520dd4dc0d2ccd6b0d2679a3f895db75bf7997d0136abd4d4e77c92fbc61a4ef6bd2bb651b3dbe7df396e93aedacec623) (s 90 (k 5 9 3 5 20 0x1aec9715a434456b00668cf3235db8fd976c669b2c51b26edf7e89c97a4947c23f29887f5e811de5fb90b3a041bf7d9d07f359a7b6ebe4319a69f0af1b63e1f79a6599a6580c28deb04785da66712f6cc5392dd6a2d8f15067cd6a49d8d92e2b659830d32596d49b6352fade492b61db7726b920b12c9b07ade5be897f7972dbe8a1341eed4da2b73723775973434747f5a6dce69586d2ee4229a2a2ca6e59b9036d577203341a978325825d8fcb42cf371d9661906627153dbf7eb395a8587ce4a49e07653f71d92f2cf9361b94b4e9833f2d0b3ad106e8c63ba8511d1964c7d4a1f9dc2a49c964b481f3dcedf67b1f8a871628d12c6ba5033863a88d1af05c3b5e5bcdb718e8321f96535390c05a41a8988db3f04ac4690d26d9c4aa9bcd63a5e4106894f6abc3139e5d270f3a926cb890fec7016f30f10aebc524131a623ada4d96fe3a8c060d2db2c1b6cbf98333db29b1608d69a5decf14d0f007cc96b65cb5b8334ad4073) (s 83 (k 5 8 3 5 13 0xc9a1ff1bc93683f79187b6a40b9b799fb8ad81a1e736069cab355ef39bcd03219f335c2e096469a3321a75c97994ef016fa519c89cca6d3719c8d02335ad353b9d335a548addc860c526242b41b95064190cc56bf315a43474e3c8267ce26cb72a060adda1d66b400623aac1abd1843d3af5d90e7590d3bd192590d1ae956fbf8806d36cb6a0e7583a311d6d1c89fb9c5d66c84e85a56cce170bf291d0b4b3a6c91e96833f2f950fe279a8d97e35096fa34f6b8291a00655dbee498235bb59d08762b6fbb9146d2b11cd3) (s 139 (k 5 7 3 5 14 0x1034a6e1d09c59d16d22ca9ce604ed3a3cd023aee99153ecf6a02a5529ccf98ad2a15a9588d449596ca05e32b5c0d0ace2deef68c6056ae06e0c0b9d2f365bc95fbc5ac8bba78a5bdd96cce53236ca080a55c650985f16a34d6e1c4644e9325fc8eb259cda6c0614d6fb63541f16be4b5e7582adfc394a0d13dde2adf804eab35bede0751cd66f7dd782b4aacb92ef7ab7d5f75ba73119b3) (k 5 9 5 5 18 0x1093dafc02680b6f06ab1a846ac1f6d09eed6b7b0a6d971a7ceafad9e66232ceda4b87ce127dc8708da98d1b3e506eb7d15ac048d843bacd9146c460a8e698295f429de4ef222d66b154b6869734b226816f723646c7209db0696f01a05d998a6d8b78536ad080bc5792ae8514675cd315d6e03547437c8b3e5acf3325a8027434d33094a8aac1599a0f066b70bb75d6866946c56adf94d6623366b95bc29c983d24af28faf311d24a3f2346acb008451caaf7b25be12a5ca1601731c3ac29c9633466c97cb397ac1926239a78d5e5b6ab96d19fc2ca51b5154d0614fcba1adf4738c178adefcb1cd051e4d4da345b6d8a3078c41d679bb52730a76b56fa9cc4a6990f5382736634ce9b25f857d5108cade4a14d4749f6603da7cc66a8d2b8cadf05c7c972359691cf994d92c078352f06dbb5307137db876ac472ae982fcbbcbd454538f0e029d6337cf0e00e69c6646f1f839a0aca50b24f03ae93c12b29a0322600a79b4fb84d5e79b4b9ece68346cdb9c64af355e46bd9a4f8e7922f83c1be7a882c55afe23a4da0a35f0d6b15367495bf8f364a4eb94a801cd33a7234da1413865c6957ed6c971a26d8cd63f73ba66a279af4b58f558d301d4daad9b5966754b7b8242f721ce46fded7e2f3749acc8709f1f2c3fa7cdf8b7b8cb505394c5ec0f690daab2fcc0d425d2429d5604ea6b5fe35aa8e2ba39a41749dae2b64e52030a675ecd35a74c86bd0178ac69b989aa442c0221deaa76eb78a01d76d6fa2b709a1f5403499f3b49d1f20868022abb49609e6f76591aed58ad3eebde68d5d26d8ef66dcc66dff4876a5d3874c466cc2b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x80021000480000000000000000000000, 0x200000000000000000000000001e401000200000000000000000000) :=
  (s 90 (k 5 9 4 5 17 0x59db9bf4e86d5e6c926736c3e8ff3e9c0dd5e6757c93fac72a5fef25bfcbaf56fdf60d7efe6f1346bfe62379bd549332f97a97fbefe6eea3cfcb06687ca748a30c61cda906cb376bcdc93c0b83cfeb352cee57160ad13897c325a7c6bcd6c66cc46b120c69dcd20fd946db6fb173720e9b31e0e44b42e46d2d92fcdd8b1e40d3662332d2b8c99e39f2cf6cb2369ab52036257f58cd52f95cb32c1676a25a01a6238cf57df43740d706755f8e53f788d821a7cb1e6c487a4db1a35f4b880cc668518bb0eb1e083cc467913df8d7ad410cdea41a8aae92870a0d654d46eb3c5d1cdc6e2c32c66bf31bc2e535cc10b32e6e3594bbc16e4e330982c48b5c24cf83c6bab54bbf9683c42867a75d2bd8cf54bb57c36c9a7d0e15c0cb12d41aa1e7cc3992d92fe415ed64bb012c56b2b0f9241f85c665389a735cbf3163d325ac4035f955c16b9b1b94c66c07e66b67656ac4b160d3e5e562ce6c1f0a25d56a33cfdeea35eab71ac5eafdffb79bb170a51f32aae0b808319a7b44b44c0ecbae5658735c9b33c90649a65a221061942165defc0e7c4361f381ae5ed6f1d4eb590d62a4eaef321dad15de3418d603) (s 104 (k 5 9 2 5 15 0x12989b03065a761baf84c477b4bb86d1382e1781dd3c2c26e9715aa0a67e171455debf56b6e1d4705890385e2b5e7aaa228182575ad62a2981f50a60f46efa2383d46d45cf151d370ec515ad7e3ac82540cf57c9b427ddfcbe3ba6e913eeff163aeb60c39a37495490a447abe487ca64b19ac04734c8689fa76489eb5dd60360ef5d5095a11f8c79da62aef39af5d01921ee534c6b044fa34cb1cf17a365b9941f0dedc2f4b8b726e9c3fd6b9157ceb0f35bf46bb64b95537c23a99ee586d56531c887cb75ed3147f08cbc443d21e107988c2b3501a75bd28acf68d1ed652bc79896935ef0630166d5ca8b7ba2d0ef6e85cc2e722dee9a589db6e14510d4614dd539d40ae891af57ab24d8e52fcc6f746ae161374c3394e925cbaf0e53526897e705a33b55383d38ef70fc18615a23df458dd2a971a0ccd2231e629d1b5625e8d8a12bbccb4e3bd64f57045cd078e819a3dc66e17e432c26d4d11c56b5b8d0a225cc93a27ea5ad028eab) (s 83 (k 5 8 2 5 14 0xe4d93df4a12e4caf88a91711be321a74e1994da6e5740f4f4bc679f5709caefb5132cb3be30e212d66a5dc147b9ed86fd5835ae0785dadd572631fba264b29bd3d1a4734fe051879270b967f46cb38685a5ad6e3426b5696831ae920de6b90d108c667c5d94142667abe45ab5b67dd7a3c1aa552b7cd38b15460d39544cd2c98654858f31fefd59f873cd909cd4ab1e7e365059a7e039b66c3ff496e396bf41568f80668c94b287108e980cf68d7c6bb329d361a0d066cd8671392723439ed755897cbca496a54bd3720f3aac6ba35d32d461f3cb3c56ebaa15b67d5216499e11c93a30e6b5d0dd26491e49d6cf7d232c7bbf78f0d3356f4cd99f3) (s 140 (k 5 5 2 5 9 0x56429d40a2580dea0655e13409d244b04bb8514645b9daca25b5fc9518d3) (s 139 (k 5 8 3 4 14 0x2e411ad927ccf6ff7f212db28b40ba33b4d9e55c6d42d5365e46833118a80d998a4684856cb13f036c99843b4c979cc86d87e06f525773419f2af76600f321cc8b6b59e48b00dbbc6bea3664346999d3b5565c9a81cc57c596632c4859ed13aa74ee580ccbf1a45f14e735bcf844db2bc2eef4ca1b30a72984e0ec2f94cf34eeb4fc3e42ad15e25b254699394cf34efaab5bf0f92912f13729b2dc25e919ba69ddf87c6512dab64adefc3e093510eab) (k 5 9 4 5 20 0xd5bded8d2e6b580d9536551737a5b22be5cc99f74c88736e85cdabe4b5e59d038120f5ac122f8351c24b3c4242af9930e6eb81fb2f211cdd0909968d28a5ac181bd5a5c53337db6b85c66dd3018cd0e755c654683dcbd2e8d7924c9a051d3546c8d525d35664667692e209a625a0d32284035f2f1e2ab264e5547b9f2e40b8d5853b5b87bc9739cc11778aed6a0d12f86eb147ddd4db9f77a7634cfe0258e608c9cba3ba65c6ad961355de52fbc9575414d47083713e29d6994edc1a5c5333044feae58ad184d822e755a0ce98d3248910d1a1f3f2222350b10f4243da8cf3387b29b7a327803ba655d4671e041e68b40ff47de0073b51ae520de369d723a30abcdb2bb45e25655740c62e2b1eb5732c47b36eba279d342dd48f63d6afb42301a2512f4c6b667a98175e523cf53003991d1baf0b52f96073848f37afa6bd1ed13f49a17089fb7c15d76219af4cac31e6233daea748043e5dbe0aebb108c061b6ebd775b8831ae6982f1d06cdac9d313c17ab448d7cad4d1c080f981344a175905c2e781c41ba10b32f52c79490dc69e6eb89620c9a5a3b0ef012209a603f5ae4cd6d374bb6efd262b4e990c4fd5eacb9d562a5427c24599f2083de120dc4ef454f35e9dd31a11a272a62f8f12ea822c3bd63def89ba068d4234accb25a548df574ee5ca99f3b78623d5aac0614ed697754f1e5932e7680c29a246b9c997d217e997adba59d3c3dd73e66cc2b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x880021000400000000000000000000000, 0x200000000000000000000000001e401080200000000000000000000) :=
  (s 105 (k 5 8 3 5 16 0x172024846f12170c9716ef5ce4e945645bf0c4754cb75e54d4b9f11f33a745437d207e1833b5c88cccb49bc5c5272004ef4758572a8c84b9386158b59727c38b22d76b57822be9d7e3cc7f8cc9ad4e463fd0bef6c51a9d7c5d128d0bd53c5a8f0b8531fea99369b20ef8a6a307b34676cd19c64e168bc1c312c76f1fa5c014409046e960f8111d4afa24f1437f54e1bafd60ebb7234db39514312fb992e8c9da0342fbf8a8f059e64197227de79d2f0799c3c8a1c33a69b609f68f74c9e0e574b19bf7ed3867b79b9d41fc38b22e86d55a6d364f26b173932033aacc80f45d3dc9e547838a66dabc082001d615b6dc582e1f7f3306f1b79835d2ff0c5c264497202487a33ef8a63b60a683b687f7e91d78a6bccc8355f0ac59d1d601d1683) (s 93 (k 5 9 3 5 19 0x7a488cb82f8e4f997a35a74ba9c916832be997e291b53c9ad5c8f4daedcb9e3c5dc11be72e64539d18f24705ba98fe6bdd00f66bdd6936e05f5361307c28e78b52f7534ebb6dc91c30a993719a789d213a2f0b2aea0d966278943863b3c98fc771de1c6a78e23f85f09fd3699ea3c925c41ff8be31ded76a84cd4af4332e61b71bcd2d3a33fd9a27b07a84f19ed70c0db010939dacc7785da907ceaf864b5b5b2ea6d97d8033f182d4da75e8fd6f1364bd723b1ee51bd8e0bc539906714521175dd46f60a869b3e08e9ae48b050a1a1d73551c445b660a0f85632a5eec5fb6791f990aecf663b054075c8ae7aadee88fb3d9ab3078793af3922ecbb5b05deef99b6d2274dded9bbfdb88de6643bf268db68f391b65d74f1432799027e219e0eb30cd3e6706ad7665dfc69710bd9ca90cd1f8cd700d751bb50cb1b333c95fccbacd41a38c1ae81098ad97c60d7764b76c83347e3c718509dc244f7b5c0ceb516eba5ce80df6f916df43ca99369a35db0f870aacb61aac11f8d86c0c8be183b906714d5dbed28cc2fa05d0592eb9a7c86583fadf3c32da04fad2d940ba1086ed07b675b33d5b6fb2a1f640db5780f490635dbae17e92f744d9301e48fba067f5813a9a84e46cd1abe1017421d694d188d43c387b62887d90eb000e279e1db6cc9b4d4274590d9ae3ce36c5004a0215089d54be9d989b6c7f7376ba2dd6af103cc199ad11b9348f70e8f527595211765f8d66964a9a37adab) (s 87 (k 5 9 3 5 18 0x169d4a168c953a01a5114be533d6890dbad16ceecb2cd6bde0188e9f64285b991868130666b7e6a5f6575d0981194ab8e6eb8562ccd28300239a68ac961bf5ed6790e7093d8ef37a51f3249e76e934e1a6cb0640ecc1d66d9ecb5262b6c8bc4e06dea0b13965bece0d767fce9329b1197395bcfde7416e534e65dd0325d982db0ecfbe47a3f1e0d13b25ebbda64e08a3608e9f19910af766a5cd5fbf41a41bf8cd4c9c8ed264ba6a4e172bf673274ee9f64b9a73c513ff0fda7b7499e6bb653749b5b52c6b374f402bb4a97116bf7a97b6f81286e92e674d0755eed1cc1702193eb29a640acf9dad16e2be7a5b03a5b8dd3994d46877e02ccf85ccb6e574eec90a1667c727b348eac52f757350f15b55b24059749fbf808fc6ca750aa5c062ce47b9dda8583762e6e43d3e21e8c8a7f7a4de18508d3ad951bd903794c1ccb3a7a1f7f0250aceb00d0745a6db9bb7c8e1d0d4576172c9bb44fe31581fd61591de3e138aec7b67da6d275f6b398674afdc813998f6526640dbe711c2d324244745643ab1dfd62a640adab3db579ad839adf18104655bcd93a906e55d9e1b4c9679f0afc60e64020f019a5217bb496c112b35dbc5b83311f165993ed2ca04165a739a9384d6506e48183325a0dd28468cc8b) (k 5 8 4 5 18 0x3d247f9a06d2e6db48b6db29acf1191d12fca60667483bdec11e8a6eedb6fc128b419d393fed4af8dd3b96dc3a0d36d5e37d6a5ee3270444bd61fdaaee425fbf4aaff0070da95dabd186d23d2d52ed5cd38479eadfdb578ae97c6e63bf6e53b678d49973e2fdad7f1117b5c8c468714ba2872cb750ae5a8332410a75568a0dcaa097c43ca99380459f3b1c271fa5ddab25a5df862bd49a7436937bb32e897ae0874ca6913e4c82c6acf9bb3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x82021000400000000000000000000000, 0x200000000000000000000080001e401080200000000000000000000) :=
  (s 87 (k 5 8 3 5 15 0x6553aed8399622568d1d38cc8eb6b0d4660472b2c97daba4a9c92b32d72b7a8cd302cbae6c4107bb12562302cd25de3275d10ac56c604d1d5f4ebad775da5869d0cb6521d77916ed76dd470a799382ad7ecedb88c974e3cd2e1783ec3a7759ed0389d368f20bdd763aacafb43d8351c65dc8de0c0212e5210332ef6c011bb3dc99fb97abad40297711af5a32bedcdd1e9311b0991a0aedbb04763f1ee515059c160623f3eaede236eb508856d4742342a0f604603a2e115465d7cdc7700de6e872e2b3ac88baaca1c16ff74adaaa32d400dbad868a74e3c44e9d6b2bdf592f131ce9c2b11fb3b6773528cfba505353375e34a11d8c1251e69ee6e9f999a614066ba3b01b67bb6713494079b7080cd2b6b11c0c8b) (k 5 9 4 5 15 0x37245b7c9f56957a3ea6ebc8d1d10d6f991ac36b939ab26bbb6f88fe007458d683a4f0dbe4e0a35c67c70a07ce228dfc0cb64ed7a98023a2c9313786ee440d3f6ed5f091e500ba481e45bb3c74ac6a08acea86e1607f0d6a48c1d5f19528a86b6d13b5361b0df0b02f563bdb7acd9e6286723e1e6542520d523011b658fd4d910fd2c7b0118333689ec9ed624db2478ae3f111009390235f85696bed385f93bad2691dd8834ebdb3456add4d4d36822b0b05a6f5369a0762daf86735eb32ce6db3574b8b0b45e1a8c6b69a84d6b64f9c83d24d40b497e375a0d11edb349d777680c4675351a45bd302da692a0c156f1ef77d3ae0785e2f5dd8495af1c3ce6b537a7f339af5d32f4419256bbaf1a1b87ad6a31afd3e9fef77946d920073541a47b82e7b469d56f575a28c3146d34867fd2b3cbe6ab865d674ee3a53992a9fe6a329a1ddeaebd4a9326b53d301ba59912bf1b7fd865df8ccd52f2bddb30cc31c6a5facdd375b9302e4787d60a90600d7cdb1c9231ee95816f91ee493ae0623b1e347ad78623ae26daf5779a8f0cf59ba483dc81375f19e50e6b579967563409ee5ebf0d4caf2f31ae9a61a250cf021d4336acb68227f4210dae0e99da041ba50cb9c8f74a597bee81033a49d623867c369a43c3d0643bba4ebfe6eb4a80433c28db680ecb903068bcf155f65eb865d739da3e5489b4e9c00186d02803961f8c46c95be1e2eccd327481dc1e6f5e374695d8c4b))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x80121000400000000000000000000000, 0x200000000000000000000080201e401080200000000000000000000) :=
  (s 82 (k 5 8 3 5 14 0x67ce42d6ff1c9ef7da4b76f860168cc4e9d508651bb4b932812cbb91a6c26eed02eabdcb2ad7b403c569d380432a779d23924a7fb9e1c9375e157ca6c26e1746864e1e978ca7a798670c8e13533b4fc55654d95ef749f2abb0dcb3dc9d773d46a564b646ede74ccc93aad29a9abc58e5dd60b40f7e7492be81f85c33a9b078b7b8d035c9d352b5d510c0619024046c9136ab91c7981749ebc08e97c61b035ab2e7a35a9d987f81e755f640f45a183b9ba93e1976cc8f0d2363862d619639d70222cab) (s 117 (k 5 9 3 5 15 0x69ab7a6d8ae6405ad370be5a77f148c949237b3594f8f0877a5ba993125af068b48e4abb6bbe2474e45970932129530a02cf6def5cf2ad5845c6d3a1cd762170a05e20421d570aa5f17249343c051705d67b2dc861d2d68b0c5bc480b69b216f0dab7e8ecb19b4de1801cf45aa412b2c8b79ba1156ba04219558cd4390d0075d165c6add528456ddd4c9ae5c6917453cf33749c81f066b6991c43dcaa92885ff5f99730af537c2e212b0823a3416fd3be68c593cd66f1100add6db8d69731c3ff32723dcead2223f5c13f4e902445668d17eb72eafb80af31c2ff0b6dc57664d86c771665c6acd99ed19bd45a05bf7fd33268f96fd34f85a2507d986f752345763972f22f763348ffa915de8d1385b9e9941a66e88aca078be497474503bfdb5305ba761a2bfbdc334575eed1e139ed4ca76199255f9b50b4c8f2cb09ad7a32536a981ee7ef61b85a345aeb74f859de47a9dbf4b5acb3bb56fd1e1401e64382763) (s 145 (k 5 8 4 5 14 0x1a6d93d2dfe99a79941a7068b76ec3412123721b36da021945e986196b58d6ea2368f28dfeda3ccbf4b72d8d789292d34a983d663b52f2065ad70b09c66e374a08f4b34c9c8d156b161b302c76a1c8f2ab79b00ba1a69fd62dfa79c857fb7b8b5b942d66434a3664cdbe675bd5f56bc1c8ce994dbe250c9b3419a30b4cbf23d6d35d3e5fc6eae4431add30c0708878640f55864877c919d399b64c769b65e495792748864b65c1321ad982ec5b5bd78d5f4464ef805d8dc6811b77ca72ffe8e244d4c7f413c489876381acda243ce70b24d64e8d5f090619d6e758930be8fe59a64f26034cbc186dc3f53b5ee48fa928da2f93c50bc87a65c2f930bdae6cf5cf8dac7f6c3d5a63f90c76a7631c85fecec734c3b59e4ebd9b536ac4b) (s 152 (k 5 9 4 5 16 0x36b9edb5eb8db65c272bc2a4d46e434b49b9b91bd1453919b7ecf1e49e6f3ce422993a25ae54dbe8a0491e6a929be24e8086f5a5b668bb18166a65e896f6af8bd3348538da2d1acdb3cc994d03dd486f5a0919d385f8f40cf10c36f2a69a4f3c5ac330bd233b1b6d73e8beae172e9b5c8f4b1c0dd58ed4b3fa56ff4d8e54c9f0e54eb54d2e5169683466b915105675d915368b4b1a601e35625a64e9a7f5b14fe6a449c6f73d4c9f6b4b21e136dba97ac099a6ebaf50500d9f872c668903722d5207913cd3a01e4584e268cdb0059168d19be536f708e5584c09659edabec1e25d40dfc3976545f93b8ee12e681f0c9e7137b9fa40f567f7a60335ca97c25add3b002ee681ebc5acababe8955f60b06f5dddbfce55d5b4d00334ab81b9757d89a05b1eac51bfced5cb7afc6d5f41ba67c669acb74495aa5c09f32008e9957e37f944a495625aa60765b67f694fe169a6e4eb7a2a2dd2ec605baa8d7bd048ce9b6518a5ed20591751bca8133a72482ea6ad7802f659cac232a82590ccb) (k 5 9 3 5 16 0xcc9ea6f9c017106eb516b517324fdf5342fec3a1ad4d063fd4a48c46d1e63fe1c17535a6d5644ecdf25dc57a1985aad8699f3e0768f61c11a9a0dd456f9c025088e5c2dd2b6fc2db6f8d3aad66e9f4f21c8ec7b903e162f73d46243c327e1636af1c335eab12e64312e26ba77285bf721b03dc91433f08b0455b971943de9fbdc75ca07e1b6d5724c16e17b2c55e3519fa7c2d02c5e0d371368f3a3acd494dcb066a972e5ea1a73d79e3a5a27bf3e581d33aeedb758eece992370b816a90c80ce9b2d02066392e5c7f041f604a06f5b9b8fcb72a49321a28dceb78d4a10c271b4d30d12808f6322a4010c6894b4dba52984ca36b9b6c0dd28343da8dceb10f46795483086ac46ab83016bf302dd3036586765b0d45ba269d404d588d229077c17493bec799ea5acebaf9026034eb12fc7d992fd9a669934d4ccca5118a5d59c6d22df964436c869833f1a0b6e3087edbb4c34d833f1d17fcf7287bf7804b58be6d5e450cdcba648d5cdb7d2803b2edba69fc2e8dc83a9472ca7ae56df4a5974c06771db482da611431cbb8c0ccf36df967e31cb0d83f8ac20164d339a55eab29a072a07fcf692d0194ec736991971b5aed225c0f043daccb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x80021000400000000000000000000000, 0x200000000000000000000080211e401080200000000000000000000) :=
  (s 126 (s 104 (k 5 8 4 5 15 0x56fd3f9b42b48497e4148f711caed7549c487385f168c9f0a5709d08da9de7182b1ad5cf12b25bdac78a256accb2c18bb55e49e337bbe174ac87491ee3b6f6b975e6c3b8e8f7c7875b108c2980d92e40e6ed667a325d13a6d35ee84234da679cd6ae93a360bd8d498f75ca344d956f405368923821261e0cd58b3aec2e7e97e48a6958162abdce909af4dad7ce5a9835add92ac5393ae291b6e43441d3535acb205c175b7574787256ac4be593c24b23cc0bd1b27259025e8ec63575f0d1a9201213a7c25a9bae170279305ad5e0f756aca37758ed2bc73c92ad3e29e13b5026959ad84b57f214682c95ab75b630dac2cb7237960f17ad6fb429ff311f8d1c5eed723e6df047f27b5f25af761d366c1087234ab91ac3c623bcee06af85ec6f9eb27421fd3baeab) (s 83 (k 5 8 4 5 15 0x5a748f2a5fb893548882f6b57cd049d86d66c972ae9b25ca9a9e13e512e4797bd92df7936657f0de07348ffc24714f8be9a0b2dcebe2da7bb6efb2bc864a6db3d175fd3fbd132cd96957798a685a250fd1a24ef3576762277379f32fe99374b3e840aececba472228b0c0b71baedcb347f8a0abd1b77c53f1d4df1d78a8172bc1828d01a81d8c3e005a6518f4c736362980d366d4f4b4db8bd33200deadc6c0e798ef56f7a61d169a62e3b079e16b949af44cc0aed9d329e31fba082e169068a0fe3529eb5704dc6e1e1efa186a34456df0c71bd924a71af861b57f5b2d1fc53d03e09e1f40fdaa1a5385701fb5a4db8c3d2f2699fc5c3757a1a636f635d74e15bc9c536a72301ac7e187858b12d2b) (s 97 (k 5 7 3 5 15 0x9da8736690af0ef375dcef375f5d6dba58d1097dd01e898be0b367a358f07a81e76b44bb16897eec555daa10d604ed388135975fad8be5805c46a3c6734069b24f1085d87540a447b4c17c675da52f65b8407828d7591ab2c2bf12f23d2e15bc0f65b1491a5f5375ba5f74fcda9913) (s 76 (k 5 7 3 5 12 0x3adbc95e0aa36e37b4f8b14ede6ddbb4d4e27f26a8af6af326cc7804ea689e2444b5ff4ca8564f320286eb13d126cf49a24e9a17abc5140afaa15dab44dd7e4fb1abf27430f06c514e0258e748c762b59a6832d0a0b9dab345b853ca0675bc94504d3260f8f3291eaa14166cd2b) (k 5 9 3 5 17 0x166ced6adc6c07ef05f26ff14fc86b0d96b2dbfd94fd87d719eae2fe69b3863b4896d9a9d92d69b780978bc7fb05a0ed6aacae97825d56ec5878a70e2c06c1451a90b12cd516fd66ba5ca8e679f5d256b028d2ca76b34d8d4f4bb2de4b516b12e1a57434b825d368feb67560d36f5e43d6a0d6b7aa74f8a5bc29b57ab8de2f256bf02d0934b41e225c06b57c1965abeae8fadab12dd5f99414e5146f5634b59b3ce63962360e7b9f5c4d12f34e1b52d6f1da845d3ac5911a26af2c88c6b76dbeb358275a64d4773f1c361dbbeab44a3310ea5f618768d6c462a95c34db946fc8b784d5a6ad03534da43dc1e64d9a0d2c898a626d8692c53b5aa446a3b8ca6df86eb7d18a7efc3e9b71663cef7ba05304a20f323c5797994df6f3b5799b76a68f52f759a2ce69d8d3536f4902e0879f730695de6c3f53533834aeebe2ee6aa44774a38450eb1540d4cb4afc2fcbca3fb6cb53b0df17491cde4dbc57c5f29d7b4c979513ece08d5ee3ac341ce4b8579ab84b578be286cca90bd5104b78b3ae1caf0126a8576acd70fc7990968a1089522fd45e7568989ba4e09c00b36695b73bcde747642b709aa4cf51a374f6561b44c97c2644d95a917a662fe2eb267a8b0e88c89ed3b9b95d0a496cb447d37dbdd68594f44bd5f5ab9dbadf8fa2f8395e3c8914c66ade3f966adfecd8b14ecf732777ada53fb1be46a68cd359badfc983e2d0be6b5732cd9a6dee5a88d1e665f170d2b3a723))))) (s 86 (s 136 (k 5 9 3 5 16 0x8cc9ece4b05d2d7e414812d66d9c7bb873a82cb99ac9cf8cafc73e4e8a7cec6245cb65cb12cf6c1e2cc79c25cfc3d0e1ff88cd2f7e1ac538963dc3cd5d93920d124d44ed4d6694d867734e9a33cde89e76e1f63bd4a331e6134e80c918a4ebc81ad7996dd5c3a031c0fd51e176729ec5785b15c25abf0c2e19828873d6681e1b4e9c13918b2cb5ac26d023c823275d970f1648d6b055bd061e5903c6a0be1f4086af9c8ec6ccc9689d0806a331a69a8dfaf021a1645699b29da359932bee30cf7ef679da74e0b5ca97b2148d33ae15aaf5f4f82b19f381a936cf1fffb36c9f7e5a152596496cb21f5c13b9b65036999934c964cbfdb85ec8f9b961b5b2d93a760c76d923db2df381b7bb51b05648347be0682b2b263b6c3704ca6e1311a64f9879bbcadc3d76c59c8cd994d13b928c62f32665e9dbf4c85972e92b792d366cb6311c8c0b85a92784e9d061d6b453258cf9e2d5c87a7caaeb5a40c9901bdefd0353b4b0f0619be58c722732d3a0e18971b4969d767e66cff87b065496381e95b97aa04d476d91a749b09e67a7aa7c34a6af36ac369b05988e0b22c32d91a067f3b4e1772462ed09a24d7254d951bd30e9eb3d4a37b27232d2b0cd1185914d6be0846a129bb5ed4e3982e7b5e35c03e6d9ba6a48e3cc0689762ff9495a1ad47cb7b24dbb2e45d5c893b676b531cf10a9d24480dc8b3a7f0d8bcef6950e90311a4d125a01badcc92f1c88c72d5cf9a86ae19853) (k 5 9 3 5 17 0xd523df2fc1667b51b9ed2a01742409043b22292d162f8a0a4a366b006b1ab33f9b2db051b06641d8a2523c2a40d2c03332ed325ead9d89cf03fa866d9e0695a1733496c0b8fc5643589e6a1ebc8ae537a9b0acc4e857725e60ce06e91b8c5c916392f30bd96af7856e52db4db963b459c8c66dd6bcf8d774779d81d8d2b9da7b5d47b651b098ed5ce134be487995311b650feb7d6e22713cf8dcca874d1e6de3a1596e5f29f10980d2a52d3a70379a2cc336475d33dcf42d96c1e2cc8b019a654ea0bc5b2274282cb6b1d0e1991d8eb6ae57287b2774c5367e13071412e6988d83a131632196a7632db77af219e965b62bbdb0e0d330772867137b854f0b161248680fad32ddd46d76c59c8d6b85724216d81a5c0dadaf4d96e999319a85e04575b5336583f7b97234cc9dbb850b33668ad5dafd49b3823ee193af0c32da6a332cd9eea3dfb2c2623beed6db4dfad93d960315463a99e20075b419f0c298b769924852b8dceb6909feb4bda68571609c19b339268ab7acdb19b08e2916597197af0364649e083456af3445e184d93e0f08a8b5b4d14a13149d66cc94783534adad37b8e588d1efa5a56e3473f7c8e29a24a9d8f526505a165986e2c4663b745949dc86dc5690f653614f76a2893922d70a456401b750b56f82364a6e4961b8ac66c9c7ba2dd07b91669ddbf7e1e46b592d456be96b0ed36a37d68518ee537de9b79b9f3598d76c7a3b23677b61903ef65abcc29a568b8714f8f695b4dadfc952fb5d32958f32a675d9390f6c73b64e14b228d90f5049c836ccc464b27323374549a359d68e698cd745b0d64273bd12078d7a382e9237d24eb0a68b74149d6d96ae25d41a23d291e0d6b01c13)) (s 136 (s 71 (k 5 9 4 5 16 0x41a144602137c66c0221f25a68dfe372c67b88d229abd0ecaacf681116836dbff7bf3926c42d86f8e26b900ca8ea45d80da84ff9a8d5261186c852e6b84cd9da74eb86dc230c18434040c299cd22ca6f2e132db75fc21d7c946299984f15e9048bceb01d6da6e8786d2489675d93b2e4be480dec853d5367d5ccdb4d2b5498572204d9bb0e98e4abd800e7a31a6e1c0986db4b930f0e3cf26690db5dfc27739e237060f52e6c72ccb02d46fdf2bacedbe02558b8a5a619a11328df534cec76592dea2129bb4d72da6a33b219b3c33fc8ecd468365b958e069582d19b03c76b6ab2ee8b67666692a61fd982c669d0ea4649b3c81acc8b5d242a140be5f52b3a7ab466973421530a7736bbf84b4ce782d3a608a4b9d83a8659645a8e930454b2e45c9c38f026a97a2136da6b5e641aff5f240b80d2a7692a7d64dac992dd56be4beb2ae45f5395a4d27a9f2723764f9723eacc0bf26cba51532e757d0c952cf2de05def44b99ae7c1767d0a7a97286619b28180f94d4eb8116b24a8c17892482e00b0eb850ae84cd43681e091764e58e5989b53385ad704e0212c623) (s 76 (k 5 8 3 4 14 0x312caf75235e25964944635633cb5f3c5db55ed33b146190cc10a98cd01f281311929cd3a5f2c6821019f3aac55f8535cf0c88c07d90c88ec982341ac27848f1cb4af94098163b41506a88a60e968ad10197fb81b6fb49b574dabcc3b0dab12f0fa436c9f5e172dab8964ae7a500bb18a77132faec0e416c9a11d62a038a82c8b0cd0d4108f7c0d588eab151f70ab8cd8cb5624a4a0c07b90c80ed446e1c46959972aa7417b654468b70e35550432dab02614ca7ba7d55e77b9a29d6f942019f78da87d6d72d2b453ef2487a535e59421bfb1416659a4c90435d2f26e9d00c4709848571a6ac099b3) (k 5 9 4 5 16 0xa07c812e6baa25d46742582891578ca11d3c3cae1615cf309518937672dee6e2161c8b41e291e03f861a7df7215c1690eabe8afda9acc798d32a72a27893868f6c382d5614f720c66683c50a55e0cb6eaf3e9083cd86d8d00e78531accb3dbc5cb6f97e5d67831a027036af8a05776725d853b2e7091210f47b0f04b3adab0ca13b0890e2a19d1a2309aa3c1e1113d4c64a3fe48c947fc9d4c8749749c02302629b66e47808d6d5b0d1bf0b32ef3ca23849f71521d9074cb6ac564b067594d426b59cd861101f49eace6b5e74e01e5d98411a1188bf8f648c89e9c9c2ea374be106f68a30c77fcd36a2deac29cb4e971f29a8ddcbd9c8de895997fb42b91e0c8daf4dbd5ab235ac472b435f6973c13cdf680325aedbbf48a032e357fb5cf1640be1d6843e66cc6fb0068d40e759ce16f534da5356b1e4cd0023460a3782f75d72ef9fc4ac0b49b27cc997aa7595f96c8c467360b8e60b816e350be8c267ccd990d2214dc3d46534470b50fc239f7c39b04cf9d57b36072d1ac0bf819c22560347205c0b9a35a8fc7240353247b40d5c72079d209de586a3c11763))) (k 5 9 3 5 16 0x2b6e901366d1ee3b83bbcc74d3ada55d168130a769367444744b5e6402e8cc1754f9d3547b4cef19b8414a4a4db1e96f972484a7d55933ee84b2a79944b5629faf6194ed425813aaf957b8378a6bc0bca937f085b409269b3cc89ed414c69f2a0d327596ac09a572342bd54d20fe4b57536c654c46cad434991a1278e5f5af0262b426a56e5b2d1f03a9a84c4b49bca07e8c550bc1269de760e8444bd32541b33aa4cd660645d8f53b9d09b68b32fd325534cb11c162983ef27465233668590d21a436ebe0c27dcd125ccc1466c7759281e8445b968cd1de70bcab16961750439a63b70ec585c8ecce484a2c91ac5b9e4a85c648745d25f263fea28e46c1ef9b1890d2245e09761d43be6c635d28de434de07df2a372e097582a1f327599ba705c650f63d5a0dfebb9097b59ac1e24534eb19a833e755d4d34dd0d2535ca0b3af463368b29accc476ae7a5f7407a65cfbbce99651ba67cd08334f9030db01082336603))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x221000480000000000000000000000, 0x200000000000000000000008001e400000000000000000000000000) :=
  (s 130 (s 139 (k 5 8 2 4 14 0x2229c0fa968a9e65d77476b731daa5b59cd53c48c314d1f48864dd610b8585735b6cc5e99f87bc5edcee86236f3097badab1a66734990f726c246cc93f3ac896796c997159cd31e443451967618d335957ad37c26af562b92685b65b224df89353699724dc6e70d33590d26a9190ed32c3cc834f29ab0e70e1c28f3eb4cb53f2d7605c15e174368e17e573c6491f942869e8cd72f0ad6e0b85fe68715813fca89e0289724bf31e7343b5cb992d7eb3de863924ad679a1c5629d1c2d0fef95908f5f30cdd629a1ca746d5913) (s 146 (k 5 8 3 4 15 0x18a41d2201c876d528acd980d8bc84166b6e8d6f536af0916b2d20d81d7eee3ba6af946bd2a0e0b21a9df4841dca0b3ba6e624d13b3539742c366bcc56e36b54fb0db1369d263b8b019f96734c6f57f2fa6907d8f759238c49c670baa762e0c5e43c4f8a703f29f063114adb7e5e9339a39d13e8d3cbc24c12076261fcc6d97e38a4fcb4e60367879c0eeedcefa434feb9e093bcaf3baf6b25abdfabc7ea248fb5fe9e6d723a7659b64af329ac3729b0c030db5ddfbd9975b17d30db6d98989ed655c91abadbdf998db1ec5ecc1666b6c73ede1b75f32c79cf0ab216966297470ff43bbead7ab178d0d9fd301acc5e7d5c2ced026732ab602cc1ceb2dbf85fcbb566409a258d30473113066c3) (k 5 9 3 5 18 0x3d33de9439a345b60cbf4b9e09a58b3f234c321c15a030ac12e7855a92715ccdac81e8b35039105f0d2c61577f572ddbd8f1642d52e257587344f5315ad1e15a4626d68dde2c5e6dc927ab519b40c94c2b63ba728ec4c550e0732a2c83a04c9ea161590d6bdbbed58cc6bf3719a6958994dbbdb995624c8683719a8790e4bb640590ab349d714b73a2cca72496403049b7d2f1cb26e39db40a6d8e882868400f75d776ef21b7524d968f7e98e37e6359e47244c4e556790c7ea905511254fb658f69a2552990b348b056b8c96ca6e6681c2ac22dbee41b40f03b8ad026c4e9843daeb2795203bcd5eff404c89a4cc6850b30672b539b7f2e974e728cef93a382ce98ad105567b26c8c5d3bc90864365372b4199d1abf2f32e76220d6df852188d8ac93a336802e9f85e8166ce9a4da2c83b8257b9f574c2b11adcd06cb681d7050aedba47a2f4197aa17a97e96bf160fc56accb523da2b76b41d668e15ccd04d0e8b4b320d303d2549d6cf1070b6dcc6d37ce6c79cd2accbd043968913b7f51966cb5ea418d30e673456b1e342b469b1314d658ff2a18a4699d324b504879d65012ed76f31afcf691585604d16e2f493667e815b7cb6d85c0915da62f6a0518d515433a62b698fde920cc526dc79a0b3f59acdf3b6d4362799501362f826ace98d3226c3))) (s 139 (k 5 8 2 5 16 0x41b0a3cfe496556332d5278aa96cc338d32da27b1b2370370a34d98b52b598b455a0d1198ccb6c95e219ba259f8bd1b0458b3b258d617236eb4b5ae5699d886f0a7c58ab64ab1a5aba2270b3cf3fa9b3e783375cbe7925c8d85a3e9657c525237ab11c2d5ef0b4cec4e4f31b27dcd5efd588d6b5593eeb027ab27fe44745aaaf28b32b7d131e35f90739579aa7c9634236db29e65391afcaf9c679509ade93632658928bb2d52c7d910975a17490511e5f55874442dd3c87c5de6972fe2f2c173853ac3e49dcbe865b4b358616765b90134439fe438eb97cf009ca89ec92cfdf721b558d52c78738b42e6b) (s 133 (k 5 8 3 5 15 0xca5ebc6242524d9baa2579c4a46bdcd2366e5a30065b44f2497d6d50400665b2d9aee289490d181cd06bcd42f24270e1b3026cb6e90bf93271529ac926cdb9a1708573602834d843e488ebb65b776fe4d8cb60636d4843b0ed9659b41a8362633428cca4e56d3eef1b742fe42319a142da6cd0b6e634dd5cbe105e64b50620c921ffba6aef2c780bdf2b9e1e42a0fb5c3f58dcd84aa97621ae25e5755ab61c960029ea80eabdbedf15276962d09c32aa5d8b290994ed6b24dd721ee1f4f52cb6de649b8ea09b03b28add683778872922bd2cae26c4d29d8314134a7781b9e71b44991d12473750bc268d361b566ccc68973ec80e08d7d25ef95ca40ec590d301cd0e3b6ebc1ec78ac8dbae036190d03f907332c76e9c86870d3f791a7958ed2666ce8b) (s 136 (k 5 9 3 5 16 0x2e6cec983e1731ac7c023018247460d6d904474c4276ac5ce9d7daf96979e6c9c4d85e5a74dcbb295b208c07958bab6350356a4d8fd7b654be562aad460d149b0de6e2652e74fcb45a3df298e63419c0de6b062e12db25dd6636665933d48881b4268d313b5b2e3375a27a8133d0a06fb46bcaa190d63e7244baca766341aa3686eb363a24ca0bce76a07ea1aa19d31dac7d8d6ef033a5adab7781d974b6968df85eb156e9f3c42775d8d6b948d624e98551efbd2df3e0b04a33564954ed4cf25dff60867f253ea835b0d558faa0914ddce3a637b5614c06c6679c52223af1ab5ccc976a35b731a749a4e8d3e28539cc076ac7eace9ccda3e71193d0913a756091ae2b8ca12e88f193a7a97afd7b1c923594ee799e4f2e368715c646be96d598c83a0226f57f909ba5d25ebad4f3ca213448ef79967beda34225536a1aec6f360e84ba338adcbfabcbe957dcf4498f52e70a08f4807a9baf9485a24ce84358566cd1ebfc9732980ddec67442e6b) (k 5 9 3 5 16 0x8573d8ec7d2d1734c23039654bb1056b1702f8a5e63f2f542fa2f3c47358b8b569f5c55bfce504e96c3a1aadbacd5a78d33a6ab6eba95a997eb75f28d98d710d02b11b87df2dc31f2826a5e218ec5ea58ee18f1a32e162438d3a2e1e5d2c18272b45a53828d998c064389b2363bb2dbacc7c9816580dc2f602b4f75c3e52d052efa6ccc6b91aca51a25c6542d0abbc6b43c64cb36516435589a6736735442480b923ea58e245a45ac736663067d5fadf742ebc8db5df3a62b37bac2e646c4aa2d87e9f4e933a49323ce58bce4f6e73d4d0c68ccd06b1ccf0a7f99e08d22d159b341a83469d166362f134857cdb0c0c31fd6cb5ce14e1b05d928b5420a4d9ea5840cc665a0d01a6cb185717346a3374a8e74cc32d0ac09d8745bb04dc0214d541bc50a4cf4336634e76c10cf85a6434c0f4588c12658ab7d2e8eebddab7a256b4765c6d20d0a6701964cf159b3d4a26ce2a15a139acd3943c365adadd684c6a8b42e4b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x400021000480000000000000000000000, 0x200000000000000000000008021e400000000000000000000000000) :=
  (s 92 (s 87 (k 5 7 2 5 11 0x3b5cec4ac163669274ca983469e89a79b3b50357ea2cf4146c72f402eb9aad69b68e5c6bd062c32eeb64977ecb973c973951cb93352e6a4f299e7685412ec5ee4d035b3271ba768198341b8d3302cd768728e83f2c56ba40670e9a4d8bdef5480ca9eab9d52c43a6f31a623) (k 5 9 2 5 17 0xb1b53616e17415337eabd6acc2be24cb6f1055e19d58d4571922f924cae8a9e8d76985db0cf16cd7ea26f8434e139ded76a19b9354917f0695e1c1a7a332789c4b8e52c06bd3e12e9de3577a39e11af4b84bd4d1ce9b46bc2ccb8cc674bc4b9c6b0bd1d8c26b4dfac5ac5db835e182ce2b69ad34598334b65a0f56b1d317946d860c33de22d3406deef15e9ba5b9c578b5e9198356623a9bb4d3584276bd67eb834b0b951ae1ca1d2b4d16654b1b4368715e0567e5c646bd0ddee8cf52003d2e33adcf23df5bab38ad4bcae13a98670dd676cce6491a639965973cdc6e86eac92cd9e48f61992c4e5ba3364893f501dad2e7837512eeb4b9bd6270fa3b9c07bc446b32d46491bde85374638b09840799b356eab3cdfd75993335045bbf0299b2ebd6e89994ee19925487265dd3d7ca1ce1e4cf458cd463f3419dc2d1f5946a9b82d975d3695fa4f4de8cbfcc57eb45f352a6eb2d915fd0bf5d4e9cd64ce873cd76e2b1d16ab36a6bb6dbe2a976b65baed8ae8fb5e561b4cfa3e2f9e8b6eb8acd79be9794a435d64423acd8eacead6883a1a341ef0b46bb4d3a5d3a76fb1eb8c999b3f5c48b1c6b8c68a98ae3771b6c16634c79dc76a6ad36a1377a50e2b8cc3731470aed81e639a115c2d72785fadc4fc5e358095340616e724992eb8d6e91ee6ceaccb11b3b706e73cbcb3b9dee997957de83c5a609d15ba28da8c2c69ded739965cec6db1d399bac7223ba78b6cc3cb9e2f64a3f75bd3d1b8d1be8f17a0dab)) (s 107 (k 5 9 3 5 18 0x2c3a55ec80b3c31bd2520ce9223a9b4725aa4fb223460318a4b14b8d0ada8ab8a42f5a2ae637ad16d9e7992e4b5e9833c4c376bc460324b5ea00f834cfcda03054201a6c4c140bf4d9a6f50e3b580ed2f54915bb580db9ca40b8062615dc774887cd7750bd16bd309abd55180e8beda077aa9a009be16f345668f4c37a763159aeea036bd47edd3d0f0856d4dd5fb86da669cde0b1af9da5c9ae880d461585d4d002752a481eeb7a654c153ee916cd722e80d76b5385c65ad1a785ed629dbf2bd4d7e787a8cc72a67e814e1025e9b56cb474daf420f9569615ccd14c93657a73ce123fa08a3866e374dde554216f497e031e959da58b92f1aef830d6c930a2ab5f67acfa9bbc066a4fcbe9b2780b3c10677594d06ea5d56cf4e7e79edb3eeb91b678333bab3555becf62f6b05059a7bc856bf85d741bc527334cf35e13cc05ba6039260bd371da689e6de5898d3c9bc5fe9ce29f2e485264f595349b75f1889fbf6f6a41daad629da6d38c062382dd3edd8e73639b1e0a2b34edbba5ecfec701b8fb263d2a35541c263f0ae57f68560cfcbabedefc52e9bdde38fbb66fc5670bdb5076328089cf365d8ecc6b9ea680c38bcf2bae72ae6019ed6d946030534a67bae8ec68973a20cc2ba55180e19897892e092042b6ebf762be76a1f81496c97c3edad5c733cd8a2f3870080b7cc3ca9af364c3364d4d5e4978f1ef935e123de78bcd4663ecd911698fb2f5a3038acd16937ca4b7b5a8b499fd714a37479d89f2b80be954654cf21798d6ad95475373bd922b9e18d96921cf9883dafab) (s 87 (k 5 9 2 5 16 0xa4aedde17394db38488d8a218a58b84b24873b58bce674d1345dc89b616fd65c4e6898bc866364b2686736491c337d7a7b4e772e688ab13d1a6364e73a9ac07be15cb3aca151c0b90dfae2b4195f6689dc838d325af9e1cc532485d4df3d400c4056c92ae90f3feba2f8709078e49b6615c27958b44aed11a4df2c872ce15478a87b5be7ab046d3362b66e92aff9233e5d39d338733789aa90de1e59738aca98a64bcedd6ea0873b5c1d18bb0ea905beaccef097a654fb6bd3862b62f23b1c86d3393fd227ff25a946eebf4f37ce79683b56395711b09f3ca9df753bb178e69daaedf1ef314a77a3f0400311aed65dbca917e215e8f2e12c2680711dd2812e12279931a7235f91939aaccb969b8559b5c4d31b15d1047d9ee4ed720f3a2a05cf2d768d5d7a35241da274364b99378a9c3896eb7ca685cd4769e15df15c8ccb5db12dc57a18bbce927c3855e8af334a9ac33a7292af14f5dc77cb16144b5230dc7a9aefa906bf48215bd08e3275fef248ab0c0e84158335502fe039448524c87597e1d77af01b7cf1bd0ba4b2486a228525cca9d33857ae39a175dab8aa9b8366853b057a625d4d6ac58ad93471fcd4d0634ccb) (s 137 (k 5 9 3 5 18 0x9a37b0fe13799c3764f24c6fd38c69e0d8afb37bfa5b3df9673619e17c9c569b4de6f3b569d0f9367a19290be79745a785b7355f6f836c763f58a679df3155aedce56ed735ab5db9f96a953c972e15f36e433e1e22b958e513658978e159f6dbbf21825b6569d8ef1b659fe530cc4f5a1d3cda47624924fb3ebf303fa768e5e3a9b7cb6d27a167902669ca91a259537190d33cf254c299e7b260f204e4b99b17b3047d5b0c26ba7aff66abd7bd62d63983a6aa545e38f06fd71a725ba6c84fc569dd66340bf2b9ca988d59924117d81a4f8573d908eea2ba593c699b37569abced33cc58b4e1093610dbffa2db6665f2bd4d01305a3f2857c38ad06d2ad30f72053198b214c974f3215c998a804e6f05999fbc5800384cf2bd5e0d36cfc007f9e1bcc4b1a74b4dfa9b3adf8796aacdec730c4fb1bc169aedc5b44ec84fb93f01f2d1c7f157e12afd9634e4995a0f6b) (s 142 (k 5 9 3 5 18 0x435139437a3259e71d4294fbafae0c1bd19f5c2b425673649eea15f7a973582439b4db3f0fca96e7fcb1dd729ebc333a6caa78d6258ae71ace6b401d2f559c2a16bb3d703cb279b4db382e724b530ac4b32f1ba247486f0b97f97caeb74656acd76f5654c8694f48bba4f376bba1bfe998fef1cb327be52258829db4d3dcc74315a23c9890a9ff4c2b8601385e3aab54f08bf0dc294b01d4d0218df1fcdbaeb13fa18c48008d0015b2d049bea5e5634e12c5e32d571bce64b47bb5eb4bb64ff51ef9452e12f7f97094dfade846b595ba467f830b849884bd625e0de3aacd3c983579347be86be8656e3c4efde6254cfc0b8b5c2ac0afab2a63969ad5dcf8acc92e35f5133720c7478cc12dc6d1e79c2d13dd3d5e2f33086b5accb8ac568171ee99e0431c261205fc3d61cea1aca0a2a8d671b6cc0bd0d32d468d3fa76932fc873b8dcb31de8ef76b85639c660e05ca1e7218db4c19715cd7e4eb885db0cd39aeafca1cbc2f69a6371d91538610bf0b73c2a9657c370ed52a658970b628b3e65a7c2dca0ac6bc4ad301a8fb695777bb6406841c2e6d7e7d26d875ee3be36b567e9dbdaf7a35083a1ff34f33759e73720ee0a1b53ac81c4b61fed6bf8796e3f48a7eb59ede0a77a1f9e0d1c36f96c304d37dbd59e560873c9a90e6a4079ce96483909018d35a679d3f28f259f464b31aef37edb24e92f4e8e6bcdf4869c56aac5f39d27ef20c878334da3bbabd89ae9381fd3ebb49fe4a052d7ad2eb5aaee9e78697b5a900c6b0db67883f35cc6ede671ac125376bfae6761c249698d59f5683) (k 5 8 3 5 17 0x336e0d31d9d05224aafccc6fd0a3f65b5ead1dab55eac96ab0b98132ce81730c5c6953bcc69e6666cb38a44aae16a1d87af36bf379f8c33b470a35f0ce156ebc9ad18bb7f38424ac62f2ce1ebcab0485f450c9ac39fe697c528b3de6e34b3e34326afd75baaf0ea6ef0cb8af0327f334e9397f965cca9eaa013f13204f9fbccace9d25b987e3f70f8679b68f6b6ebd9fe8bb4fdde61b8c1397ed74b0cda6aba69b74b58d603))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x8021000480000000000000000000000, 0x200000000000000000000048021e400000000000000000000000000) :=
  (s 92 (k 5 7 3 5 16 0xc6b111c1f223bd68c124703b12d7eaaa034a7bb7ad2e9e171a196eb85d4fc51f254b2380fd6e2a33262e2699f6f7e6a60533c6e1eb9a68cac50a4e9d8a1ca676d1ce960a975e8d26dad4e7d40a6abd4ba36659d5223e9fa92bd4330b59566b5c11e6f53a90375a30b3aa7dd45f6a475199013574794b5c33) (s 142 (k 5 9 3 5 19 0xb156fd6a79c32a00665ca80d2bccb14f0c09da817b5e2c38a902e1c12ddad96d49dbab3de2bd547c305e2c07947340b870cfb6e8170e096c52d4e96cb35bae538cf3aec5f814b01e733a6cb6933e79e53af164dd29d9c53cc9d78b02456a3546916f1d932cd61451c33657a654e40f5cfce735187f7c8f4cac9a3cca14ef1394ce71596d33f828d62f8ac5ee8ab92c1ead4d29d0c52ea6ab329ef0d0a2b2da67f082f296b062f51c5398bd414ee1853319a82c4d4914ab4ce0a8ff315cd341ba2eb050a60a9f8f2aa5cd61592753640770f4d4ab6924b3ba5997db43987e970d6b01a079ae7283648d691edd786a403fc95e1cc43a5780eef8953e6b42c06a90afb9b6fdd27d45be19f8ef263c1d8c2695ec4755668da184d29d8e6838ef253a49c339caa56bcabaa386d4e5d14ecc6835c27126a9fe4ca6159b311bf5d12c7833ae2aa3389bc7da9b066b17bac0986debcb6c5e6ccc655a0d54c9fb55c62ef3942ad4dceb694570485d4d36073b5aa5cafa9b5cce6e541457e354c4d3ad98a9b15834b44e53b8a3018d311bdc85a0732d54b371c0f0a0732d47db6cf05aaa31a745ea6c6f0d3cde52d5d774e9624b3cb173a582aeebb5bdc34e8d0f7a21be36ce52d698ed16d0dadab144b6519d8756a4039a6d9b59a310c60f8552bc07de6e4ccab92a1aa79be52b9474258d6bbcaa64a8675cd67bc4dbcea17a5d8c17482b9ac8684dd6faac301aad3c99607de6ab50fcda59dc2634bbec80725d1683) (k 5 9 3 5 15 0x8db05d590f5f84e386795a67562d65780d7ad53e7d9f35faef268d9ba2ac066b5f9e99a753d6e036c73993f06ade5598d96f24cf2a8ff534fb9e621bc2db055ad73401de5e9b6957ab69b9d792eccd3f5f06c95afcb2d82409c3342cd668a34d980ef30c65c2a5e3e5653c5e87ffc84ce69aa746aa48b68c92cd998cc6b2d2bcc7471dee7196870cd6b8add20d1f7525c4d43f45ad93e8fc16b2af56e6d53db99e70bc90c74487a2d33d1706e21ee9f180e69a0e06a97af04364fa2d550857a12d643d43e69cd3a526cd1aad655fa7fba1f34d39f66f345fa668abc7f9418dc7ccb43c86b8e69de68f44b5d2ca40e8731d8bf4c759eea975c0e0b064f2abaf8a6794f4c7757a3f86b5e561769baaf960d736db5de19ce549392a661335abacaba87fada6ebe2c04978374ca9d6d5267f05bf79caf162b616ad78368b73d536580d966bca51e0d308547aad9053dda1c33aac9e85d94d306cf9531dd79943c08ccc69a24af36769ebd08f5dc94b4af864d3827324b92a6f0df9ca6f2e3bcdd287e63bb052bd06c97f200d35a6a737055d96ab61bcd2cb216f579bc9b3fcc9f34cc64cda6d9e84e9c3e095baa50be063ca5ae2b068f5ac7ed9f35f864f9ed375e9d96096b2ac66b175be6a8a4bc5eaea7c1a6792eea69a0d8b)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x21000480000000000000000000000, 0x200000000000000000000048821e400800000000000000000000000) :=
  (s 137 (s 105 (k 5 8 2 4 14 0x6f1c4f1b5461042255e7242198b369bd58a78fe085cd6a9864d22692da2ecb6cce5c654432cb2b736a49b97aa346ef25e6b88c0709d353c4002b750bf28a9fe62bb385ac8c739c2c51f00158b37af176bd3058cd15518cd1265cfb345ca325e3370afbed3a58697e10c60ba0462942ccbf5a0019e747042ba251c3d5c3d299c470d4eca2b44b9918d94c846158cd8ae113e5634e4b) (s 87 (k 5 8 3 4 15 0x1b50f88972bd7d63731a7cdf04a486f0768d716688d73a68fc6e955a759151e1007f92c952130055c59825507563a45863de7a95ef690da246732c031392f06c970f42d74b5f9135bba130e06dbfcdcde073cb5cb2a93baf95d80e3655af2bd689c46e577441fe7466492d54d64b42c321989b5db32597136cf72819d006a01180e69c25168310605c898f17295a4d0062b2dc18add6c528c5b82c9654c96a5e54cbddc78a72192d4be76fd7c78011d6d6ee8585735b27cf01b75d72fdeebad1973b469a001eb764bbf216f10b989d0bcd225cf422003167eac99a1664b60e2006f330e6500f79e3c06ba81c997a0bbef172c04e0392e8b) (s 90 (k 5 7 3 5 14 0x60d79a0dc39cd32d77e5ae39af099e6b8739aead16cd7ebea6cd685ea44aa6a0ecfb35f78a373e172664d7ba1dbbdf6b118edd4cd3bab2f522780dead0e2466f0cde54debda6897e590c76ef1c603b3ea9c69081e69e9baa886a689e6909a0f2b167d9044660d6b2671065f4d13d0b55acdee98f34ec88e19221603418e55606b9b619c82138deb9a4c9859ad9c73a8441e5634e4b) (s 85 (k 5 8 3 5 13 0xab4af8db25d16996c792cb35c63ed433524d385e402e5d5d3ddc419763c48ee5643c3d1e0c26c9030cc63a3c32d46d35d687637070b75bf307343b1b8332d56e01e49e3933c4855830ccb9aa8e4af157499a0d92e87c38ac4b69ad370779564322b99b27ef296e1c54eb456295195395b18289f63a19de4c7c20639c3c9f09570a5fb50cf87578582e1c546ff89a2b2ee0475149331044f2b) (k 5 9 3 5 17 0xf267f65e9ca6fba1379e0d4439808662cdac1a235c87226b900efb8df7d8b44266360e24bef29427bcf06ca439808662c2e6b95600c58bc73cb15a97d372021d5ebb2c9349a43c5b84ccab3e023e2e975315d650685e2a009cf24b6cea7880925eadf9a43b251956495db67e578b7282b167f924af72e097e7fe45992d5afb408964325b242a8bd0b8673596dc1b75cf22cde6b07a78ad38da878315688e4fbce66e9fb21e66d6032aed72c9eb12f47092dc2d68d36d255bf5b0c1e70fb717fd9eb2da6ed625cd775c2dbaf870469c2f31555469856973c4196d9a95019ed92c44acdf8e073ec8400c868138626862afdc83a83be64b58725c0de698d2bcc6df792d0990d1127b0c48e37a6b943aa66bcb69a4319ad0b55a2e51a8e8795b1c96ca17e2dce6920c680312ed3cb4f2c4f86b0cc72912096de0d1f0bf0dbe6c35610e532933a1331b2942e63619561913e19f57934996712e9461dd27c8dbcd0d8f8b48fbc166d60341b4d9bc0bc5795b33bcbf75da2ced3991a6cb15c9ee39da35ca84b44e8415c32798e131b7dd80d33cc5727f938f0b45a45d33d4e4dec08de1832f33cde9e671b8eed2e5dc997dc524dd8785f562bd0bc5bf1cb6b9cb9c26e9ad3a5d3e7841f0e52871b234e1698d69a0d76e1125c324e9f978cd073abec8a4465b5ce8731c97d9b04dd031c06ab098ecb8c782345a8711ae71a725a1795cd3))))) (s 116 (k 5 9 3 5 15 0x52d83d902cd7634caea6b474b4eb83218245ac144f3a6a6078b6ef0552ae4d2a6eb81ef323fadd41d690cc078cd7bbea6dde87829ad0b19a2487f3a37f4cd41e2487b2e13e72182a9789a47f167c375c57b046083067058cdb3d1126de878206625b64e9cd3d4c4d0268fce4366b2af16c33f2eb24742048e734e680fc9470913e7883bae521798566f5f6488814bbeddaeb2ab35d58a36d3b7b510fcbabee17018337a05fca9c2ba29ae0b554bc2f91a4719b953c31ef3050bcf26301ce60f05cac16f6bd189825b98570c9ae55b834c3eeb3dbaaa703b960a166340e63a2e062cdb6d9c29ab12c49e7c4aa734cec4d95cbf3a8cf6f67c7d95ca174906663418241b913656a45be3a49709945d25552bf4c0d06a368f1a22daee3ca3fc18d6a1aee54d46034ce44c59eaa094a8f44cd9ad68ab55267ad8ec0b5aaaad0e93e75e3969cc96b17a3e6a066b4985df54b82df13b6462133a2c49c2df5f54ad6b2270cfab) (s 128 (s 81 (k 5 8 3 5 15 0x1e61066de83948d2a6a0d544ba239aea5a8e168f93fd22ce162b48cf8344734ca90f8366b9558d2b866baacd7f2c9695373e492d33cd34ac89d9f6f22ca2fb2b5bcdb3d35a17c5b67d9e0662d11d5cd391b594e62735bb7f56835c7cae17b83389bacacad3395db10246b46751d6967be506765f966b71eae6b8aa94a7a906cce6bb3d535e9599d16b4c321aa9572daa5e1d15251ea526b1384ea7b9da7e66b130a60921e305e4e96e793744735913866337072c5649b1fd9fcb3e2942cb9f6d5a7772a1ad0de677355a54f09c131668c72cdd4d63d931668c717d9d12b25a85a0ea699e192aa71054c73b292cdd4d86257432278ac72cfa121c8963ac977bc8b10f4592d83cab8537dbbdc5934c69d4d6654d61e129703) (s 67 (k 5 8 2 5 19 0x5b61bd9769ae785638c633e7ba2de2c2fbbc2957c468b74b21e99700bc4b21a2d5ae24e7f289ac70611cabab41b33bcc242fb1c0d2258d0867b7af41b4d0c95f0c61833c6a992b3fb9c930cc5247223d109eb2ebd1d291e129c49a4710e30512c548e0cee693710472206546c386735927842cdec3166eaa7a39a7860a544641e1be168b12698e636698f336f9c0c96e5109ae579f56b5d8d86ef370b8056cb3ce5279be616fb5b980d23f0ec989f4898a17cf086ddc19853a501b25c22ce0b) (k 5 9 4 5 16 0x135089dc9bbf172274212f13c72a29da69139afd61bcd3558bcd43712e66b179a86f3453913ab5ae178f0abcf13416093a2e95999ad35a4354ca4eb89614e54135d09b5a32eba9bcaa3827e63b48efb6b224d69bcf16956e329b4366b972b3a37e2d634582f0f7980dbbe4b81a8dc3f5817b9278db786635e8e76ac574eb444d94a987ad22df1a8e19c289ee35a8e365c4b175e43316026eff29a64b78e549aca6d70496b51b2f336f6af3d0827aa74906c97a50bf4ed37a6094509fa5ab6a6e33cad341d2cdf0df4f345a226b9f2a3d971bae69966051f595ac5995416c3ba75b4bbf0a3c96cd3650a617825cf3cf14496b6a4da17b72ef9ae89f2c4fc5a3e934187e4e35a20ec6a0c1b479e75b5cf11a3356ac89e3aad5972ef1ce957f59a0562b48738d41d25cba2cc0b301a6711ab45c97059a429d49dec3ae415fa859c2dcc853718972ad743686715469dadd2cf329bafc68c96cd61368be12358eb5a0c566ff5f1c37e4ad0b325bd5e534c89ea573e545ca6698a99e8a4b85a67957c556f77c239745867d86316705f33e4826ff4d7ead3bbcd80db7ab166d971b289657d125acd6b9fe7eccd76444f89833))) (s 126 (k 5 9 3 5 16 0x31715e9c1dc6e1425e944ec9816e51b72053f0b424e7204b4d1301b0b4cb24cd71601328dae5e8b4b2d466ad4a9a27d933946cd3077a2d2cb34b93227ea734cff14a24e0a1699f15d8349139a6295bcabe0742b670a742d46053318b3a9a545b4568bd94d32a62747e4e8bce56e2d0b102615aad13a268fe34285ab58ed820a66319a559b4c0b32a7d9e48b731913ba6a9b272766064dd2ae605b85734cd71638c49da688499ae5451b01b65a8e9360e8699a75b56f6a302cc89d2f952cd32a24e8b382c79b0fb34b3596d5ae52b40a78ab109c9eaf5337851c6c3e49ab8c76f57d99bd6959a1149ea5ce0357ba13ecab37da85e076559a93a5427821b35faf5e845af15c0536195629de3e6f0a18e4953e484d822a74342685331b0c59e0e150eeaa9ce1d79ac09a6d438110a8fe33501b278b09ba2dc469785a81c570b059af8419536db3443d8c1549e70cba953b0558a74a10ae63166e35cfe026e73473b94e31a2dc617379639a644f2b) (s 124 (s 107 (k 5 7 3 4 13 0x69a2c66f340dbaa0cd9bcd30b838ef6eba0f3d0aa6d92a6a92c83cc968335ac06e8e0bd58a62e0b95e8eacb2e1baedd50bc1bf972942e6988db0891dc0358ff5972e9b65a6dd783d18970d92cf466a4a885ea6ebe0b5b64cf2a4c331f9ed92ae34b2e793261c33551eed9618b386c93419ac716623b0ee285e34cce640cc298a85126e5058a4f938369a67c5af9a7490a60cfab) (k 5 9 3 5 16 0x3669556636d57b1dc93abf4b8cce8c95b6ee032d5234f8acb9ccd64b6c8ab6461dd79489f833caa8b3ecb1dcf2990b2acae1cbf019d19d5a0d5788a93564f4eaad734149c85e653c9a526ab66bad5931e6790bcab8132b51aa34c62272850a45f50635262b35d564cf30b4af4d79a5ad054f2b8ac555bf909ee336e9d6964cd7af2a2ae3bdc67a93373f92166909b9de8b1a604cad07ca75e690bd4ab8d046add566ac84f867e4d3429c323549ebab50f4a2ac430db9f2619aad66e6371f0d6395e946769a549ae1255f8053eaf0669ca66eb53414fcf9e23aa6a89060cc860b8c93f965baed2cbf8ade8cfd668a7b2ef3bf58d86f162e15636988f8b876b82a566596774f35dc51eaa5f2985914f65aed52e89b26c04654d13cb953c0a9a20c556f9a5181301be4e3bb813d74b3cf1fd42f92153fcf12cb696ab61bd4d2a7d5fb27405dfe4b988e2bb6ebae0f29068580dbdfab7c246a91c43c502f52b16b45a47c58ac29e0d114b335a9ca378522dc5fc99a28c7980dc2da56656a4ec3b5ddb254e1406a8d06c56c4ec9e3aa54a04b78717900a761d86fd4b5cd187f99a2d03331f2b1f2a95d61241ae30921634cae768d73383341d1703f5f58189d19c7992e44fe52954e9f399d3c65334c698139553d9fe78b2173ab249236e912fce99ccd5640c4654e13e7e17e58db81a768d3166e0cb05f3cf22cf870b1502d34dc879734d720c56e8486008f55015059ad663e5eae55ce8890a2afd911d33022e528cfe10e54d3c55acc6858e595550634cc87297ea8d0c68c166b955b2421c300c623cdb94ca643cd0ba2e0b)) (s 120 (k 5 8 3 5 16 0xfca77539653905bed62f0b641ef949cf79e0dcda9cf06913866272da9dff244c7317f02af05a09af8c16f3fca77d5a4ddc113867658adcbcab96419badcdd3d2b2af0a9fc945f8d72636cb45fbb709a5655fb3e35ca51658e0c0ae19c5c270bf14e61991311c2d22f0066badcbd47f95e2b207736f6c5fa32b0625654ecb166fb5cfead76c086750d36499a44ca6917b2f520a9de19813f2fa85855c2d8a503dc1395b303245d2ff10cfb3d9c18ad4be9579ab012e78167b5daa4cabf8cac182ce15caf7566f3161564341b39b175b4db393369b75828e14b448b0abea7ab89f482b9cb1e198e7170fa59d621c578ddcda3fdcae69c2cc166a954e5fd4f69622a07d9b9b97dd28b8a26f0a5452c8683c6ef7144ca15b2967cf2c88ca9d10b32a82d0b) (k 5 9 4 5 17 0xf397b176097909ae27ec971997567882ae95c6b9df68b61ae2782c7b9aad60d49eedc2efc2aea5d982c56a0d2fec812eb10c882784ad157958b3c5b65da9a2361e095a2dcab2bfcfa54b8b32a82c66cd775bace84342e542bad15fc9c3ca8f7ca1a6671ca974004c86d35596fd2bd58245260b940370764fc68ade036cbf8e1b9132aeb174bcabf82c89d05161b728bbfe4e6f8df6af35acab9523b334265b5c92f852ff03cf294e592cd93d4af3c81989311ae7356a6979041ccdc4ca70bb7feed8e793560cff30049158ff795851d0895c041a1734fab15a594e1d3cbfce334880cc76ccd1ef940c9a6ab45e225d41ae64c5effaaccbeabed139f8e1244c47f919a44066e360866c0ecfaa4cae73e20f22033118b334977f39a508b5b3148a889d3b3169b37797198b5043cec9a8d53d2549b65c5932ee33747e7ecad795d2d12eb449d3b32eb06655ef3)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0xa1000400400000000000000000000, 0x200000000000000000000008001e400080000000000000000000000) :=
  (s 128 (s 147 (k 5 8 2 5 17 0x6ab67b8cc3ac97d85cd1688f06b549e0430d8aebc29d64b70f12760731a41c2b4dfa157ef3a77d737cd9625e0fd319e57a30f98056cc94abe809bd0f0296e9ae5b79cd730739baf191adf36c84716432e9e06d1def5cf1e16b5ded15e856342dac726679c3a0ee9cc5ae497a1ad3bc382fac770dd7629e6ecc971cafd592c28737a6a592dc3d6b3c91e18f95ac6be186d2512d6813ccf95c6a974363f2f2967d4ba3f336bd5a47ac88c06e2fc06c37a22a75361964137bf2cc13d9d4c83664b27a952684c593b5f3431a3a7288088d68bebfd90f72845047a30d083416297e95af8655d85b0b7037e16bc2f2b9529b75f577b973c1c5c375e769d3d304e0c2b95ba29e05dbaf425be11d75942173a22da34f2b257ee57d7ef94c548b955afb6957de90974c321dd8859f0e0b) (k 5 9 3 5 18 0x2eba1ddc92f248b0d6e1e64ebce835f935b858b36b0225b5cdcb866592da2c752cd73e202dcbbafa6f28934e43769a35dcd95a5b0472a2624dd70e958177bdbe75f7343ba2e0c6ae6cf33a02d0699862710984d35b91ba2fddd89f358ee508974a626fc02deb39a19c5b98974a02c0680d3a01b8352795d58b331c227a7742e3b459f2a776e79f75c355639f6e6449b734a02ecb6ce015bc3707c461d53a58f87aab1dba5f367e56e9b2b2fdc66c98bedb3187d9b3ec98cd325569cfc64b5ce2c48974a4e753920d86ef02af73919355b293059d28d855cd39f8c329cd54e60f8f35ac5e6bc1d6f5ea58bf1f3972f17cad759f3bd297835e9ca0b4e7958c776fae415921311864328790d5c3ab3a0ff54faca27c9498961b7696980d5291d5ba50874d1305b0cb6a90590c5aed344b99aab447294eefb586a4fab69a85ce9e0c57cb521598aafd2dceca9036c16e912fcb55b67bd0b386064c6037168b74e30fa6236b0bab01bd7bdee37af71ac342674f2b19bb7bcdfe65416def59d03986db29da8ac7b3dc3fa6d926ef70ab759b2c2fc70af5f38a5f49fb86dd2dadebb8ec9f8bb5b1cd6b1fab418d64355ba5eeacf8cfe7ab02adbc7e57678b2a49872cf6e5e0db3ad32956c170df208088f729caae617e301ab401b95b260b326c9ebecf39c1b85ad6b4ca418660f5a59e2cd8b)) (s 126 (s 140 (k 5 7 2 5 15 0xc4f11549bdb345d24596714a5da765539964c312879b4c116596248ccb31a43d681331a51f961961ddd6d565cdf32de6b574b41b258147ec8c6d0d54cf1ee982e77322db35496453b31ae992c8b86247c3454396de1f77cadd5f395cb72263976e456589ca7af74636072ce68ebadbc7c4eb10ebae64a3c224de53dbffd6db664423d2d5f8dc8939cb325ae763) (k 5 9 3 5 17 0x7ce6d56facd86973a57ceb34230df3831a26faa09ce3178abcda2c5fe8c362bda615aed39b579734270f23b17cd0a8b2f378b5aac528f761a2d778ac1a2e57b4c33f34462cb0df1761d1396dbcef0ecb0c8816716c36afb271aeddf2e586589b8d76aed7e3b34a016ab55baad56e3bb1da0b457e459d7f556744c464b436b0b2fe688e07b4cebd4b9d14ef5e59e29a74dcf71dae4d2b3baa5b1b975b66f31b21d96259c938539b05edfb0428db1329aacdbdf935fcdae6430e6eb4953e86ec0cc17f20ef639bd93b4fa366c372cc89ee41249dba11209d9137d53ae1e5695a586c132ce9d195571b6cb8afe9e6d9259f17b672b86d7b4e9179272cec370a1371827440e6997e09090eb75b39b2e091584d02825103bf1146f12750e57179cd168ed70359ce7251b1480dbace68c870359dc777abc451ba274a53dcaeb56fb85ba76b5694bc573928dead9c996599ce359ce09e06d947bb64658e568eb8533f88a368a2787f47be75f249992f179cc936c4ca6e1d80e689a395f0d81910d672dfa9962f04c36927d8bd979b7bb8761da043db1cc5744cebe5ca3bf804db1bb039d7331d6d0bd1789c2d62fdc0bf068aa4c03cd56e00a20e946027f934fd2d13c4815a0d1456f770217331c36a4ca975b4b8041e61ce56e5e3c14e0ff380bbc2589a66cf1dd3b4a7fe428db518e8633568bb917492e12d5e172cf7634e98f7b1b15c8d022483e51877e5360faccb98415c23dc923bfcaf39f168b67fb4fc2e662f5526fc59cc7b60b43851b627591dc6426f9dfb9be7871517b2d16d2143a63cccb7c8f7b9a82b6d9fff8827367ffe6179cccba5e3c6b18db7e8f320df8d1e4d61cec799a488626f8724e579cf54a3644d2b)) (s 130 (s 116 (k 5 7 3 4 16 0x3b71b1b9f06903a727c44bbf1a8c8c3ab15a87bbea0e0ecd15e8bdfb35976e9c5e73cca781858dcf8971aaceb5d5e17ebd4b7e56195eee7d4b8dc3b8e59d2a772135897caeb409990f387810586415bc7966c37988da67a654dc68b14d705b2853111066c1723b1617892a14633dab0f1324d06335bbd8e12e40599900b) (k 5 9 4 5 17 0x7afd37bd2f94b7e1e0d3ce57c0a9f67798372b227d9b25e74abb17da4cd03f87e5f2d8ff2b24ed9e94817cdb9ce162f834cbf215310dc55d6f89d2b17aed2cfb2796291639f862999bb43cb16759132b45ae710c50f26cbf2e922595e0d124b79ae1926ed2446512f1cf3c96de4cb0bde654ed4abef7e4e579cf068bec0c55e2be2761b94fd25b8a957c5589ebcb3da63b58e7971fe6d843b20a446742a67973f9101055ccbaeef648779ce74af4e12c5e976988faafba4048c7f291b8168e312c09b0d85ac5d8b32615e235dc2febd971055e955bbf08113d2e66dadad9387c4de76abcf2ec3b2dec3b1585605ff3a537bacb322724ce6f9654a636b11a7dc696628de76e46b9e32c3c4d957966966910345361915d86c134bc34569be5ca5c70df68d32bd29672994f1c09c5724fc76b6b24fc39c56d976dd0205f8b64bf570f972b4a1e5b3cdf55e9c9357abe1d272b28dc2e56736262b4a6933f1b81fb0dc302fca2ff6259e75c572a15e08828bd2da6c96947e09f370376b75bb4c4b4096594d1638f9274f69fe52b94dd0e8f7ecb24dd65972949bd3036c4e33e317eb17f1c7caeae96d3e9dd8b10efc97a5953b52af5982e4cca6eadaedb95ad5361a078d38867635683b6d36a5d5f0d8682409991d173d6d8dd694d2a6832596e258570ea779b0de1b82afa5ddf48ec455ceb2bfa663)) (s 116 (k 5 8 4 5 13 0x1d962fd9b8ff658984dda09a5cfabaf009d9319b37a277bbf06b04f1da8ea4fa913c494324a0b1d73ab75b5dbb34cc8b72ce6dafcd52fe25f2cde605fadae79c8b01a0372807b6784ad651bfcad317967858adc4816c5dcb1207b0d07d58ef487f7df43da4a3f2c52f1387f05ae96cbee497cb379910b331fe5cf19afcda680d43ed651fcdb2ce66ade54eb8355dd29bb5b6d810ce6b02f17ab7c101f03f327fcad70a57d1a639fc105cd62ced38941e3b4ca84b76f8631771f9643) (s 124 (k 5 8 3 5 14 0x2d6075107c26e73759bf096586ba5e29e2cb241f02613686b1729c1da9725284f69032bb215389a55eb990fb28481c7fac00a493b1a79b2f0342052b9991183c490ba254b8ad2cd85385a833279765e376cb03b85a083852183852bbd933bf13a3422aef150741c5ecdd0c75d63b80a68a13f4b861032a625d860d0abe0de29ac0988c962febc94735b6aef8a64334eb8ac06e3fc26d132a703c5a17827cb705c826a151a29e834ebcae97af99be5b170c299a5692b69bc1d8fc4e88e0b25e28bd4b69ae7caff21483b160d11ad7aad3441d625a13a5ebd88abd2f5ec495a0c26c12883db0b96765381b62655d06ca8513079907c7bb7df1ef9cd2b02663) (k 5 9 4 5 16 0x393c9c2d0137e16b6b9df2b76b7fbe2f07a15ed509a032656d342be5e44e96e86b04f17def6aac82402ae343a66657f9623ae1da8e762fce153aeee46cbe19c881c58b315b89b43b25ee360b7f9daff0598d59e9972fc743739d50bc716645d01bbcdc7e7abb5c005953f5a41dc8dde685a998aca9ced1cd69ad7ab2b4af8b3485316a1dab8bde4246b8b704f579591325bd358f92ec32bf190cb3c78a456cb7b8f92d73da7340b618b9cbcc39cb9695867f9e3de771d8aa5a87325f7f095d7186ce4697c4bc29992d57804ec64d4efe39ac66d87382499eaa5e404baa2215dd44bf4e5683427e58cd7181dae6d7921e72f624a257e379a3979e4eb2f39bc3e29da15c1688f75a52ff2945a684c59aad25b7d8a9c4d2ae6b61834e3f12a764c1682d05b8cf2b098ed927f3713663626999561f01c81355a642adaa27bf1870a434278b72f1666942607dcb4ae94c71d146be564b6ff1a573f1f57698bdc6b9ca9f2dc4c804c78bb0e3a5a87c40984cc6c4c5fa9c43c005aa4166e5612b25fca532c952c9f8e6686d62677f81cea97b3c2ceb991623))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0xa1001400000000000000000000000, 0x200000000000000000000008001e400080400000000000000000000) :=
  (s 87 (k 5 8 3 5 16 0x1b69820e571dc6f4096ebf9b7798e26927db698c0685516433aed9fe99ce37e1997e9e3e8cf6815173adcb01aab1577698c57799fcb92c73cbc59a659ce4eba038ad97468e8bdb15a04b80c901e1e99975b4cf0ad1227ddaf1346a2841f31bd30c8a4c77503738a44f02e1640b364d37e5a6f025371b589f8ceb7ad332cb5bbe73d962f843aee6ca6bafae12b5b7bf34645812668f45eafac2eb01c0c1a3e0e94637f859a64a6f3e89f13ddbe7cb3b5812780bad0987748be67f11a47375f1259c1863923fd1e8bf1e032b14d9fd80a4523df4586e89f10eb7ae18bceb06910e694cf91cc51b49d0f8691e35d8b8a65372cdf202ebf1ba70f84956d8b9e778c7c5e4259dd0b3f499e0c9f2b07863b74608344e9875b9623) (k 5 9 3 5 17 0x42712a5bad1ae6415e2a9e252ce5d1856162cb069e573c64b170ee957d974ba2613659ad68903c96cd73ed7727add205a2d73cabfa435bad7bfc7576315e3e14111c341b8352e56869d6142588d4219e1bbd3ad66297abe892911f44c462b45c0795be68bcb16be4c852c5c389608573c11a55b0f1c966375acb9397aec88ceba20079590e2b64957d9bec1ffe37d1f05bd1592c91cfb97c45af8f55e1e560c20772db6b961684b1e4d963ade3e4d3af2f5a68933a509d928962e23f1d8c6980d3392a2f16eb56b11b640715b16c93bef6e1d93a0792764e1675f164a15ecf31c9f2fa8390dd22607390afd59de23c4c80a4ca2de61330cc8ceb01ca459ef3170f5b68bc8cef8a250adeb91a1dc078d4b440f2589938d740e23abde32454e807bc31db978ba7871f223f1a24944f520176b2303ef30bb7ef1f69b2c37398d1e08c1b4d69dbfdd5ed165cb7e017e1ebb189334ead979c8bf2b5b8fff113fcc9a8902fca8998d5406855164365d3b2a9f3cd33e352bbb99763c4e9ad132af9d6e580da68029b85826eb8945e1bb140e4b04ad41c1b3ad78cd40ee588d9632a7ad4f345b630a34b9d3299b1896d3a5f220c09128acc60166ca66278f41d6f5bb3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0xa1000400200000000000000000000, 0x200000000000000000000008001e401080400000000000000000000) :=
  (s 138 (k 5 9 3 5 18 0x5da6346988d9269054518667cb81ef07eb12535b02fd084fc4550c269171fbc6260dbeee06c0744e5a0df063ef31bc588d53cebe4d17a38d374cb31610f6abb1f7844032ae947f0b2a329674c7e3efc776a1f44e5834caba4dc73259d64378b92ad04a87c582406d17c7cd4e1a2fb5f2d1efbf6580ca915c0cb6937c62731387d09ca13b1c2ad34524d8fb214d06d9c99e0f173c8853123a8586cef2b5c56aaeb793a4e885de49b2d8aef3e545f8be480d1436b8b1ef3160d362cb6d17e5b674bd88872cccd9af07c3649428bc57c5c381042d34c818ee5852ebbbcf27ae5786edf45e2b8180c56857148add272cdc8a990c6bb17c289fc1068be0bec72923ec78cd3152c31fd6f9e5e2f45c26f940a1a56b98be8bcb0c7e2a8699574b869a5bfd26d8ac9b9d6ab60a9a5335a39fae3ca3ee3f4c0e14a3ea42dde982a8d0b6f1627d6ab5a69f0a52fc8eb9144f899a487f8354bc1eb86216ea77b3fede14f3ef397f3a75960e37ae72746b7076d7545281d1385ef35f1e93a1aabd027c90fb5b1dc56abb37c7bcf729dc06a17aa62e499ad74a71840c07c9fbde80e439670bcd925101d0bc4b31aee9f8b07c4b7b9a07d19a822fd4be999d6c6b71651b75a47a12bbb07de724dcb0d4b72e0b) (s 124 (k 5 8 3 5 15 0x1d4b88443dea9b9d3a92e771a7ad1e713aeed0e89c7198639c952726dcb6bd2070e72aa54e8744cabba13b95ff1689277a1f679263426338e6cca526ecab5e379c894853c98ccf064309be799c192b87f09cd9c4a870a1fd4ccdc6ac05d6c6694221e028b09a9780319ad3ce930af06d9c2854c87c963d1c12b4e1aaa1ee28e39909ab013473afd6e170341aa8328bd644f1dee78e7837cf33cad33a174cf52f4670679ee971a5729fbf8a534b8ce39ce77be1f53bc7374e93a190cd51a3e39e378cd0d0f010382c1f4f240659b10454dd6bbb84f8b21e337d373cc56972a38f66950b6cad4ad84ad718d405650fb3458cd9924d0b35bc7c49d7426235c477e252f03c5b1cc6e8b620a868334a1d9998d698b) (s 131 (k 5 8 4 5 14 0x5ed8e4adc6f40b9d9d55ef4ee442c15b57bd12d4af15b98532db8df4f84e0ec644f26d1c49d6a9f47226cb1cc6e7b54be4da2472c66358053a1a568305b8fd52167f353ba57ad5146dc7f36581495b04fb2d51dc598337dbeaa5f647bea7c97966eb7128f977b18269ba548f1709ca1929d18921ab8e7e335b57ea76a4bbd66b4066382ceba4dc580326ed7865562931e0dc68be3eb2d286109634596f8363bf9c294382d8b74d76cee9412b3f94580cf95c669eacd3b7b6d649536225596635c65341982a78363eae399e4d3a7ce72c0aa618d0ee7b4899a5ce54c055613418e34ba5ea31d132192faf6db3f5685b648e8701b33) (k 5 9 3 5 16 0x4d16077ddbe7163d64a8176dc74d9a1ef515c0c5287bd63151ccd6d9d0ee98ae86cc2192d7c9d1eb226f371599a79d62180d738c36e1348f633da87bd1d6cc252a32dc5e2c864b4dbce40bf8bf422165b407038ae9602d2868dfd447b1a0d125adcc6ff8a490a64a6cec63334a0eafe9acb48fb171b423d64b6e3a9cc26d910db261ebc40c0644f6bc523db698eae55091b453476610dcbab9acd2544ae82126dd022d8f173b9735daf1e8317970bb1f578a35f96c78a8342685ae4531cc58e1ca1b3086f9b2f9d7e8acbac852ca8a4726469e15f4fd3f598df6bad9c288372c07cb818e827d22dd4c6a1312a1c809b0ed38ec614f5a574973c28d923c1403cd2774af1a1306d1eb29df49f9deb256beb6e0c59d0d69b43d3dd49bb5fc0b3a69f2bfc678e6cc671cd96c67872cd99158284ac14f5634840dae78b3c190f14f6f8ebf782c5625613706f507ecb68dee1ebda984da3ed6344341b6d23f788f895a47b2c36a77a63edfe7b4fb52bcda43066f42ce0b09b35a933f9ecba75f85d2cd6b1cc769d63a1e8b21a9006f9f5fe69dd06b4d3af48d6e13a20e46649ca6f56a93131cf89e9e56e70c966cacce09a166368e1407a1b05150494c85ab0c698439128fe37afd3c765aa5e2b2beb96adc0c887717dcb382dc6db089bad1a6395dae5e0c59c0d4b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0xa1000408000000000000000000000, 0x200000000000000000000008001e401080600000000000000000000) :=
  (s 131 (s 145 (k 5 7 3 5 20 0x15b87c2fbc93f7810c97bb0da673aeabf7f159684f76e6de3e9b94de3f7875d97bb74113ef11bbcb2604e6b2dbb5c1971d92a6e044ae80508515a4ebd508454ce8ac36999bff996d2231ca61db4dcc99666bd648a9f16f360b8b26f92a5427202b42f06b0dd7ddc3bfefe2b2cd69042e2c3180c86fdfe3b0ed37b490ec92659653354f9285b0e96eaa1694df6c5321badfc0a64b9a621d601eb) (s 55 (k 5 8 4 4 13 0x8de27164d90eef942d29cad1ec9492699c5de91cd8364fefc1eb53e29adb21b6af02ef263f5fbd0bf9bc7ced91f5fcde3f76fd789b1190db2104375b2a77be5abfac198139552ed99276a87acc725338eabeccd603121e2038bdc8344f49837334018906158538515f27391afce7472355ea5eeaa72b72bdeea5a2742b1da7335a63f0a1ad9063023a7a9139164b55bb4b3b4d0929b0d9adc6f58a7ef93aafde8315d24b08b31b299c763d6171d6be480b63689d29f587349dadb3d1cf6b4e62b487e3) (s 64 (k 5 8 2 5 16 0x2d3ca078b253e0b75322c516d32a38f944ba50199ad3ae0cf1d57d9702c9dac7a536b86d2a75598d0ee0ccd680c96f6539f8e8acb4da69761170d86d2a73ecca6feb1c8370ae168b42d95dbc4db182d91853d669410ac5c69a6d6da14420b069e06d28c35bbd2b178fb14f1f88f5337eb148d02bd265b78ec378ef5f242b74a1009f5d1311eed63d0b8240bf865418955769c6ff7912110b45126eec34d3e44d247139bd6f36b29cc0629daeb3566e0ea9bdf8c970266b58909d1331ba67bb0db3a2b77b083fad16280fa3441f0cd357c92768d6c56c985643) (k 5 9 3 5 16 0x1db49263b6a84a960e2917f65d93ce572bb29733ae13f7e09ee75dcd1694f4b99283097920cff9d26e9834b99d334df27b98332f5357c939e531ad1194d4bc87b91380f928b409fde0ce29a314f2fde2a2dbb0da2dfbcd6f105ecb68b6d49ef2283b5ce049c3a6f0c63cc57a63f527671d36eb1a9bb9e6bb6831aed52c8c374f14a2b27d614e91efc582d1ff98e3ae47e35b87435a6fdcceb3edd1d931dd56ca35f923acb9eac521c6fbf790f78b2e60b628b36cf0075f148d66c9129c325aca599c65dc96c2cdfaf8a47ccc728a2933e9107f5e21cc96a025a0491f0d49e338e7eb4a6792e669d76027b2c0e89cc6d9323d6c4e468b74da3cb0fbd7b9ee193da6c9b6fced13a13648b3bcbd695c1306ff799a27627545dc76a9699de48ee9e37cef7f4c9dabdcb13f82591306850585ceffb74c19f292d53dd9c3dcfaf8cc939ee0f00990f628f5d148db33787096a160b4872a9d4537aea8b9c730db67f664885d91cec499624c90ed4a537c932010b92406695b9a5424265993ceb81305b61f8a3d60c3192b29461e013f50a73b58fa5c3d2b62f2990988e89f13)))) (s 116 (k 5 8 5 5 15 0xb94522b6edef6066471bd68ef3a54eeecec90eab848fbdc88070b2df888ae58b320e8b1cf04586331a2c70f5ae65bfd78e72e7d2539bd5c77c6b960342c96bf725ae5b172a6a6c807d98190f7345d38e70652a160b70378e01e60e07748178b57bd38c86b922edc6218b3dad736906ee798166c346f0242c9409e35521ff332c32c7aaef70005aabd644e9c67123b9ab962cfd3a7c6fe90242e9374c73a1fa789bcdee180251397e4fb24774c73440e45697af8a86f933f136db440430e599695b2d03f141df887f855aade6735abce45a6d43d1de8678af4c7eb929a430bd076259bad43bf3868e0d1918170bc7328efead79970c0e58e6dbe44dc85e43da966eb6462cd4b) (s 126 (k 5 9 3 5 20 0x25bb9529265a237e7b362f13f4d7191699aa813b5abef8dbc4e47a913d0dfba11d689dabbaddae27fac8b0261986ef72118b17ba669639d8744e057592db0ffdee5bf31516117c5ee48f4c53f6832e702bac76a57ada35887652cd14a4294c0d99fc588f7536f733ae926ccb049d72cd898b747b89eaa96a8cf10a52cec37ab57e092e25cb7fbfdac5f7361baa7ca2b7fbc0f9d06b7f344e459661a17e98e62e4b6c37038acc689923a8a70cb78a65ac196b021dc2a588ce68df2594da2e53d827b0efa2e4b635bc534e7eb80d963629d33ddbadd29de586f981dd635db4e8d631b8c5682dfa72c1cc5665a1719abd835233bcf55abc5fabf5c262f9a6af5928dea2352faf49d0cc6ed7f0cf8e70db62562184e72bf54763c0c46f021cb38a42d5ce68d2529bd6487f5dd7e3ccb9d96fd78fc6f8b0fe0762bb0ecb332ec3a95febb9c16b57faf1dd6eb62bce04a58a7459cd1138ce0fe6d19f09163ac2346f422101396a5b2de523dd7e89f58a6eb8a54b0242e2eb6e170aeebd55ca97eb734cb5cdd685f83ac124df22c092adae6ef366293ace691e05dfbc6188c322cc06cac7a4e0e920b707d7eb64ed475b327e3472e5fcd36f2a94f19a6d6cd1792fac06b5146f89dadfbf7881aa8665f8d653ad90fcb315f5ce45438dbc5ee9168681878b7b44f2443f32a278ac3c1c562923dd84344ff5a2eae0c79c59a7868346abf7aa9138a7390508ab7c413ea68f3913dc422d98e96cae13a67730ad2b) (s 86 (k 5 8 2 5 12 0x265124059a36a758ad83b17b520c7565b2e8dcb31a042c319100cd337c375c4df9a34e40254cc117ad0d4b2db17fd7c2ec1d880713649aa91e959032d0b7c9d63a1eed918d0fc513ad9d22da687746362e4bbc8ed6216644f9a4e26c29435c8ad6ac7269b15b8321ba35ca1013648be27835c41e8744ed69885ed5c44dc3daa0d870304a179a16722eb2c8b37beedde116b962fa18f2401b9623) (s 76 (k 5 8 2 5 12 0x1163be343baf1a778d0b00694f4d1e4fb5a3ebbb2de0e63de00c86590381fe903c1eebacc1c8b1abcc575b7d2652cd33076394ea1dd18e1bbc6b5e51245a105865b8d0b95a072a42d25a3fb19c490a0b389ea7eb8528665e674bf2656f4dd2683a1c964b2de826489864b779a975596dbdb2cc4dbe407d78f12d429ca81f97a807bad8a06c34da55cc72daaf16c1c8b4271e32dcb267b280dd6a9fc0eb8192cb762f74ab77c960109ef3dc9650b98dd6ef316623) (k 5 9 4 5 15 0x35dcc565de13178d3154a45106a43b4789445a49fb0fc90f274dbcc755a10cb25bfc75a6313bcd4219c4f54658a715ab52d13074209dc49675daaad10b7b9a4306ec4db46988836b9f3b11d6035563e4b0cbad4cd13b3c7432e56e37b4d0e4bf59229755faa77a66314c5a34c34d2c8d8b6db64300cf99fa7d71361923e485961bc9a631e6aa875a4a60931ffedc5af4f0a0fe2eb7ce4d32d154b72e96b97843b6d91d0ed38bacd4a599d623fac1209027814a560b4f69d645fa4d3f8c62fa5d1689cb166235533e66c361ff188d32d7c852eab5c99d5495a809c2db260c11aa9df3c02e64aae4be2719fe22a5a501ea9192c16d87d17eb921a7f3263bf499e743c11b5da88737b94a1d0f319b96f95bf5688e9cbb5a3cb4ad663a89f13f4fa719eaade34ca62348b416ac00b80f1231e4b311dcdb5a63f52cb3fc4265922e57f88b95131b928ae83fa6d6a93920f6e59a9629c6e9580de6f253990aac521b639e5790c7d5466390795a430663392c96910e49be2dd3afd3248ae2744fe68b18be24580dda84e5988cc65b4b6ff34a43ccfdc916e7b245946f72847348b32c46aa6b713e5b6dffd4fe68592d17b2008d86e320111ed34fc52fffa4f89daa147392dc7c3))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0xa1000400000000000000000000000, 0x200000000000000000000008001e401088600000000000000000000) :=
  (s 92 (k 5 9 3 5 17 0xc62a1367ea161335dae7f82cb9e4303c59bcf922dc069d7f1d2c87c59a51235c4d23cd607aa916cb459a2d2619c320dcc257d587301b60d2b5a7a0ce8970f323564b6ef33b4d21cf33532c3e169d7fb864f49cfc656098658643258bc970bd231f16c34c0deb4de603c4b9c76eabd373f51d345a63c491fa9bbd28c6899ee74ecf060a54ae370a759a1aedbbd2bce4ab5c0bace2ddf6589499b96e37678b48b41b64ce53d6a7d4079294e338531a8cbb7c2d6b01a24a189dbd29c6ad7bac8b249ad32d96933a5c3de83c9e2d7baf56292845f4acc6d5d249b964cb75ee39f758126f3cf46a0cb2028b9965985cf7e5d6f4c0b0caaf535230dbac72fcf1761875d2e60998e4ce65b8f0bc47387933c52b75a65f57597e0d7637adf3f42c7bf78b7e2d24873557adabc1bc9c662b659d041a65d7e81985d8d33bddeb11dbbcdb6bd7b599755e29a679a0d3d549ba2db66eb19d3ceb8ca0f0761323517b568b4eb4f03e050deb45b57db76a2534e9e753ce280bde6a5f6556cee35216db3a969fc4839576f8b7b94b6a607cab57ca29e35d8e19717caf63eacd43bb9ed7a9491e08f706e375bd59335571d483b3e162c95d2e4dcef25e2a1b6b5780a198d0614fcb) (s 86 (s 107 (k 5 8 3 5 14 0x297cfe531aa95ca625dbcc94ac6930ce95cad8ae29d584df2d0b65a4b0df6f3a7332a49c488f2cb3769a97b1248e5f562394c304f94b4d62919d341bb7c9c4847d98220338841b1c21f578e29375a12d96e170392ed4cecb47663908c29c6d0252d17c0c85e4dda31e1126d3b29aa9230a6af4cf29f6cc9693a5027581d13a180db0a5c383dcd91ccd3eb646041472d2b348f7d1f78e6cb326b83bce9e041e7f5b64dbb2479e734aec368a6465bab9dca33972a3c3aa278cd17928dc6c4b398e4a3743627cb27c48b6e1271241438adeb) (k 5 9 4 5 19 0x312136c73b66f85c201ad3f1ad7937ba696137ef5a62d13f5057eb79d23fa10d3ebb1c8c87ba7320626b1dc5d769d27470ac4b1c995175ac12cdc9343ba70c744ab05849bbd13e5885609733745a66bc57ac0b41b75df2171cbeac33e5d1385c09f3f5ad34c867c9932c6e3c1e2eb79513d68b9a66c6f7800e69b68f0e7795bd5f091c5344d0c5ba61be4a9cad4f95abbe4877f4f469158d12d694acb7183249d6f95aea41cc86b8d3cc835d2d1e29c0c5689c5606e3a81327a384d5512d6b0b41ab4d86e94bd0685f3592d8380fa8a9337bb9a719ddf47d723c1ca44f5de69a1f8d3ad9a469e8d2b2e80c39faf8df1b9cc28063590d078aab14ff6a1ea7c96309789f1f12b4706cef3c7365e7b3d9e4cd7b48269b6b29ce1b951c71374fb231a16f4aa8780f1992d3389d13e57bd76c96ca80b885802593f44a643f95eb025e1aa1e03a26ca8239d0c94094af5e2a46cc242eeb4da478d306a6d61b8e269b4bbe036e25437c89ea46c5e5d62381fed439ac8c4f5a51c12095263cfd68fc11512835a6a435d2d1c4f5cddea5e0cb98a4df1749ce5cd138352c9b74279a1648cb6f566cdd445175ac87158ae571ae59c6f95c6be02e77459b937a6d5325b9ce1d1c564b8391d2c9c92158ac82670cd64f73e1fd45df13424715d2ad7260227a592eea478336619c9ba5e1bae4f439da3585c66ef6620d62edc1a7ab58e071ab4c96752315a592cc6b4d079370fd226f637f693343c39234521a20c988d262131a64993925c70c9f0bab1a41d8f46c9c54c6f0568bf138e4562b24835ad8b)) (s 116 (s 89 (k 5 8 2 4 14 0x119814912e404d25a0792d7a7a7ca5ef74c0c4b0af1343174f9665334bd303e66937eae79f2debdd205c2b52840ceb2cd179601fe4f7b8dea96e99b1f8d322ce468b472f4dab1264aea35c29cdda1a3ae46ecc26d1d72ece199f9360093afb1a43f5ccadc6774d4ec7af4c0b61aaa431af4bec81fd9a2637e384d657a74381b8d9a03e8e439e74361706d99668fde67cb2862584da38ed966c72c81659c9a9b6875b70643bae4683) (s 77 (k 5 9 3 5 15 0x2920442d6b9f794bbcd2d86b53c66c3446a533490dcbb1b85f7854b3e50be86034eb462d8ee4ba1cbc6679c2b3bb286c3406b53b1a04d4b4c06ad076b57858ed81d58b36b266d9dcd53aa89d8de1852cd86d910d61b8a1c6568c7d8768f75b1b5151c6e582db3e2d6ac4b48861346a8f818665963f6e2570c8930cdc681aedb2a2619b3896910f6be5ea468990dea014325ab934dfa4836e5ff332dd414efbc206592499e2d1274f56f9ea84e8d6639b8e6db4d205b13e5c7cb63ab0250cd3497ac58637a960c757080d16640064b58b72d2b59b4796470858d03c26fde154796616eb2c91d8f33b7c9dd9964194933d36e7ed498ce3b9a659897e5c6536d1e0781fc849e67d395c6bc531fdb00f6e3d3b1ca7e8e086b735674dfdb6cb2c0ba1bb5d648625acd322cda212ec681f09d2ec723e5121a467e8b75b9d76cfc6d9e4669a219f9d1a44f60b647b5e16490ad24a35d3c87eb7d68668b4add4a3e4312c48d59240801a834a5cf425709d0436ae78b4eeb) (k 5 9 3 5 16 0x11568edc48753c61bc7a2f53243afc9f0429cdeacb99ed42857ae13200624cdb83a704f239aefd1e0ed2247bf57cb94d57aa75c072376664f570f949df14ed27912f2332625a3bcc1a35e64d74b823a91f144bf56eaebd4c0bca60b7011f792bbc1238f15d5d749a53c005ded12f83abc2c99a274f73be6f6e53ead1211d7663473e165cdf213416a7322266cb695860b448c405b708aeb3cf97263a74ff4b9dcb32f33a7d302b4ade99a9770cdd1a9734a60a67b6e7721a53466cc186726b96b74afb6e1f8dc95cf31dcb0cb473fee7e1e4cc49c8db6eaeed4ac0b2ced38ee892db6af32c7275bb36dbd7b0dbbe6f42c86b87ac0892f5e3cb4a6db5c9e8cf0a218976335f9bcbadc7378cbac73b75a7811cbf5c1b3405e8d0c933b3c2a5fc3323a0ce90c7d592a65c317a1ba1ce95e7326e9663228dbd649d3ce84bcb84b9fd78b34a619baf3347bcf0684ccd6e3794dd32526785965e9bacf236e64d30d0b99a499e1631d265d25ef4dc64b5bbaf1f8eb45c4a2ed35cbdaed3bb78652ff27594a32f17cb71c8c49b568ad4758cb8f2d31c05bd7b97a325e2e8d8e6e6b71bcea1ff29c25c4c932ccd4e9d9a2cb703c4849ed7caec123af134ac99820c7a75a05e0d3a727cc81e25b2c9f087fa8b858d6ecca7a234a73965963c49c4c87a353c9678332d6b))) (s 126 (s 83 (k 5 8 3 5 13 0x734e6e16e71accaad1302fc9e4aa4ac10bf0258a88d8a18ef6c17327df14f1a2eedf2ccb969323bac421694c8683fe8bbe50fb2db6d86fef15b61ff1bf4d0f87c72cc4986426d5f04cd9f7c2d626236338df44b3f190d3234ddc55cfda5136c9df6dd22de30c49badebf0f2aea831ac860365c39b0c6a5333d57b815e644fc24a1b346134e8057b76b95e221782addedc06c95e21b368876559c7a588d324ae8216f77d3f07238a1260bd978fbe161689342c769963cd2b) (k 5 9 3 5 18 0x42c5194ef23d1215a964a25cad33b6d1a1222d6b8490778b8e6adbc3eb19e091c270e2599784e675bc9ccb85a75c73ade46679d7a93665973e59bc4c8b3939170e496b75566f28bcb38bb2dc4d0e7995762a4e55d93932867587f73987b65172ae8fff592ce36a5ff443ce8050c2b52f76b9f064daac96e07cd57b368f4b1ce52e289b918fc7d7f36f205cd98f10b95abb5c513aeec9f19b2da1b9196db7af36e03c5faff7aa917176cd0e2b0075b5624c1a385ea78664fc79e2d6eba5f81324e235c66df5479b57436f227c8a1dd6a96d5a5d7aae5b573c3593a2b972c5af0675dc6f9b40bda405d615a9e39bbd4f9512e76d1ed8ab47bfec8f199b3d0d59ac9c1bfda24f9c8e72c5ae2b21d6d45f19650b36f8b52fc9a75dd6697af3c5d3c6b25f9cc769d6d28accfe58bceb6ad57efc49d6b5c5129e268ea7ad3e792646a0af152f5521e2e46f3241bfaf1787999e68d9049d1dfb5732d4fa1db74488b4872cd87aad5dab0a790a64fd7b83b48ffaf4b852f1229f23a2783a4fd2291681395be331a6745f190eab45c1c01d55a6a4d5ad36d53e0635c2be5698a44f5a19ed5ad25345a3a9f8ad58909714a9e25033ad7267fbf14eb8a68395ada51beb2e19711b799e6b5817adbf5270cb9c86dd65ce32b5b6dfbe299b375bb9adb80690b8cddf2cf1993126da8b4c7f7c534192446c8f726793d17cbfbe29f0f16ae34f4f9a078d4f345acb2cfcb735942fc77301b9340f31ca81e3485badaa6379ef8a83f1fd723c4ce05e86b2d33d17e2775f5c56a58aadf09326cb63207c57eb433f5c8d4b01bad26f24b7b6d92f28a6991a59b0b4836cb15c8d4b14c853c480675bb3)) (s 131 (k 5 9 3 5 17 0x313e2084a4dcb985f5f4b57808efa4f399314098b24749f50635e759afd5e50f0accb893950235e4312e924b49815c53230bf064b49b84f68f8ba5fc62c91ee400571605699a04dd33430615c5875b509352e138709b1cbaa145cae8ffaf95a2f8de848dabbcc53dce7f6c7e2baf7353258a9e357eaf1714825017d52352eb384d43b476c8cb29422c9476c73baa2c52d5451496030c7f592cadba42c40a6ab4480e59a5d2494abae3064beb5ab32616cce5974158962b447df8b2c0af4b87514d92eb35798c5b2c07758b0d1689d3cc8c983f9a87fdf14d2bc542553add3f06a79edaaa2c8614d070b79aa3db256dfa80745c518b44e1e4dd4846c17f025c84ce120decb802f17b8bd5e164ccf6be50ffae14425f3484f73a344f8c4b44f9cc9234a64973ead03e570b266491ae0f9f19ef246c5e2cf0c88b40b2512c16b14aa578582d3ac0d52305b9dfc827baddbe55c7858576b4835f2084b8c8e64ae7baed659e97b9be191c12f564ce2883b1fac57325a5e69933a79347fa65ef7713b6fe9a1ed72734bad32ea48359b478e5d21da9cad57ba6db7bb53e2864918178ee4eb8af09dca0dd699664c46c1715ee55193bdbf5e4cd6956dbdc697b9f38f3b1fad02625bb3) (s 121 (k 5 8 3 5 16 0x14bb7804511ccde3de78e158a99f120dfe8eb0083766491276db6e79f1b6cf8ba530b91bb73cb1e945a664d96431f27d54533ae88d3380a1a1c1abcc9e314c4b8c950cb4e2b57803ad288373694bea897292046058d70f731901dcde39901e0047899bcaba53d5dc99fc5e89cb22bd54a40c48cfee9b78d683c2c11cedb775ba7d67b5893248935205e4e2941858d768699635d11a6d167bf040248a28dc96b5a24068b26aa92982d5a4182bb5cfdae4e4b44ee3126d58aa501e48564f3cc9e22ab71ee4cfd0f91aee16dc3ad0096192576f6a8311d50177976e1975c290437620c6bb1a6456801e352385b6de86e4e80b9db3b4ea87c247b9d3e7847808a47e1b50d68359b3c8c857adf984a27aa03c6b86d5158914b) (s 141 (k 5 9 3 5 16 0x958bf55db89246752a29f22d149e719aa9a65a94b4e0c8659f027448822c54caab126d58eda4ee44b12693a1a0b6f3558d3573c31c24f245b49badcadd0da2e78ecc76e376a2a6bb5a88b419ad2049f3837266db4cbdbf720dfb3fccb6edf09a1f10cbba42d1bbe6b47af422211be714735cdc084e112e808b42cf3eb6ef42faa6b4aed48690d12477c8d7fa31a5725d8d1a49b269083b7d283ccd11b32a20dc39b1d4ab2531ab1a252b892ced475e2b164cdf227d1e0b4ce75a5631db194a6d599685f2924d92cf1a18ed4141d6fde54f272b44bb5f60932ce8197b5d56434c3b75cc731499eab1d26b98e7432cf2c0d0fbae4b41b8b4b2832c9b3327d9dca53bda95b577b6fbd26490909d8c4615cad9e3345992185c88b422572bf5ca92c29ec8ecf1941bb0b691e03b3f9c38b5099cd6391695997e90230db069ea167934ae6b24d9da8f3679185103b2ab1daec43fad51142569a0d5ae24419930cdf21934d344b90aac88e908d5c24dd39d7eab9f0f8eab2cd5f449916ecb188d96c5f995ae6b6362d66ad781cada3da968838583a08af61d9c97c3) (k 5 9 4 5 17 0x2afbd444b932fe7e9cdb15e3d484fae5421a965340f804b6d3f548114eac2691695bb115bdaa92b4ec2065fcf103cc6d122f81e23790d4bc476a0eace9002895a2b4c0699ea4014c2eb9f8d1303f92a5e492b40b3a63d590d4baacb6b5f1784d126c4ec222db15e8a7bc0c93071ac5a2fd5ad10653d1be42d725dd764e3cebfe68042016095ab3e06b4c42988ed426e93baa391e4f44be50eedcd824326c344945ae46fea52dd708f34680999892c7698069eae48966b12ed65375e396ef450342685e2c5a79d1644848872cd1776745c53adb3a969ec3505164301bad53f66e0eb32de829f61077dd53f66cb7dac0f127d9dbd29ecda127b16ecaac166fc461ac34c981334f5e1350e25a13e565ad4f6996d160c958ff694b81ad0b3010e64a20a62347af0dab401a6d03eab92badcf511d4f1dad5813a4a0debc0a09b0d2007acd57f4f0be55a11ec42292752b54f076baac0b29b7ca5a0311d36872cead06991087a57e55a35741fa678c5a13044337ebf72200b16779e522f9edbeda6419b55584d86f7525893c5ba5d99d7d640b21b105359af5c48f2a78ada2e29d5f4d42621068a5a9bac5053e5dacb3b414a2f154f9e60359a25d0454724b81a67d203acd5e94cc6e2c73e9a1492250e0321b14317809253e063598c2b))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x2021000408000000000000000000000, 0x200000000000000000000008009e400080000000000000000000000) :=
  (s 125 (s 147 (k 5 9 4 5 16 0x259e3172ee234ef1a70b4d6fd7a33da636e362465825e8ab02f45586762ba362e8b58615f2c57cb25b64cf7a2773dac3550ee8c7a71b9baef69dd823fe6e36893bb004f9c18014683047aaf431b1399be771a642351a63f5a2ff9df6e59a8d0e36d3003b9ac431bfcd1ded5a06e2cc4759551e725bd28d10ffa7b9c37a53c43b67b6ca505bccd11bd6d77dbd57a277acb0c3692dcafb7b0ecb767db3e916c43bc369ea2b47598a7fcfd25901a63b21d70fa68f392f1f6e4d66aad62767d619ede593cc7e5aaed771da5dbaad0649e41d1a3b34e71b6b809c0fbcdb3ded7323ac88b5b4c4c470b0d01ac4c4603a2765db2eaad137679992ecba4aecff980db6ea56db6bed4900b5aa56dfbccf3bedaad1361fa58f0c97fc166a307cab233ff534dc95cdb3ddcdb2677830ba7da694c479b7c68c89b65facb13bfed1f472427460338a5d64b63f3a01e2c7bcd459618948935ed7f5a446261b48ba562325a8de66a508c19d6494c61cecbb71f5a35c4fa708875831d2590aa2dad485980dcb) (k 5 9 3 5 16 0x2e6a577bcf6d566a7783128bb93765923553a1abf3cac46c35cf9603716799a1a33f71ab4f16837b3d94db67b7055a744d29b656bb731cad15e33c696dc9695394d3291046b4c56fbe1e5561d8d2ba1b7b5cfb1acd5a7e302eb3444afa9da25518d299c2097a64d7a20caf76932f009b6dda71be0f44f76955bb432ef99730522e833898a997754dd2875db3f66acdd2a1f819da1de3c165a4f2d4e222674fcc4775b9dcdeed15a907b5dc67b5e8f6a933a36ddaee4f7d538d877352bbdf6fd2ee81ce8982e8019d5689d3b549225c00d12c4d28b2d577f0668972c47b58936ca55d016e6abdd5e6cb2ac768ffce9779a980ff5a849d8e42ce8dd68ed1ffd2dbbde336a7220e09ddf69ba512859c6db3ea8c9aa6cfaa4650c1996538a999a0cf36d969504f52a353bbb2cb02623d1bccaefa5049d6defcbb993548f009c22cee8c7eb8dd2689ef523fb5dad5a26874dd46884ad86d1efff8faabea44f35b4d398ed61f8fcb)) (s 85 (k 5 9 2 5 15 0xc36af62dbdb6d56d3adbbddd1d37db5df25ac4e4e7b4419e234eb767ecedbee4af49e8956aadb36a58ef72c5b5c732cd678b8f0cbae203ad4b170dac0c697a2a299731b16591deb2689aad62743aeeb112f05d04391d9efd96cd86b0db3c27fdbc77473b635302fd36b9cb66674260aadeaf445982c5aad922c4deb31a67c9250333a7a7d3c3e2420b73abe8beb058bd118fd2735b98b311aed62f545596432fc11b1e13c5fea8512b3f18a99db681ca8e9fdeabb7b53bac498654b91d46b280d8b7a79a05a64e855aa40667c745fcd76d5f65f7aa7872592f17842349f86a354d1166b1689d7b512f0ab331d115033ebbad26daa0eb98d60d0dbadf689ca80bb4a6d2cd8feaca6d2cdc130f6b3649b9ded6269b40b31da817fa3da03e3fad8a9e7171cb170ccb849d6ecf128fe100bcf7509922f15d7397eff5bf426dc4ccbbdbf4d41c995bfc19259d743f56a0d0b24b54e9113c970d96b8a301d1703) (s 90 (k 5 9 3 5 17 0x12bb6eb25be5d5ed992d56de4836944cd131196df3c4e3b44e19bafc9c55764cef3ccb762f9b7e98adbbd8bf6d36235484bed6a3a6c52eb25be588d3259ac421a334ce27c96833b0c23253c99677b6da246bc53c3e8b036c0c19c9663acd66b39cd89c50368d5ac002c19cd6aa928aad72c494aab2f2c3982ed7aa79e845db9b6b9db6c714de6e21498338a4d796ab5435d330573f6d7a033abe1118931dab36cbec4f2c6a698b8cc9d0017db46f15b55cd10cb6faa9329a0f3c0a07e345418fd7f0e3acb160b76f23b8d61b50af4bb82d41e8eeb85b82cce6a9ea2b86b25e247d5dae4972d0e53647f5855d635fae97a3c711464e8019a3b5c1315200cf188d62dbe4a6a56833167e5b64479e95f2909a4d6dac51cf36b0ecbe5b6fbf1c6261b5882762a26aaca35ecb92c46d70c0b304deff43ae4ee7aa7d72f7f2544c864b481cda2e2372d96b8caa5c2babea9755b658b3518d76482bd7a21dc57347eb0abae0603) (s 120 (k 5 9 3 5 17 0x99a77f172b538aeb9cf10aa0e23b9bc7a07095872d6a25abc672b41f96eb40a0eeb7cbb6296bb5f80293b7832cff2db325b25c9c44adb257b5ff963ce9e8d5c4c47d3495c09713c5bc5dd6fb4e9fb8df5369d7a01277c550caf6539495e6a16624b994d1eeb6b59b071a92d06dcc69ee4012df3ec762ac940c7f2e16afbf8aeb92a664b44f24b36eb25ac362ff3c7f05ae0b25743590ed4401305ae2b87d31879695a26f2c395a97816092bfc775678a9f743592d6cd336ca57e5b13b5c9b75815e54bb0d6bdad9f7494c0416459f970c9292a5466a43721adb9c8c5528f372ba9d00654b0e6b994e571e08deb8b5c91c43d465e6c0dcb0194d0e003da94d7365c008de99201cb3ac2b94ca6e98b4490d2bc60b07acc97960afce33e501f8a59a82bd721cfdef2e3c67075c816992e797c37668d9395306ba5986895b928ddd78a82132303c5fb8c6eefde0623a59007d2c0d4b39b073bd2a4b15064962dd550841a26cf1123f2e1473c58714763) (s 130 (k 5 9 3 5 17 0x93bcc4a29fdb413dcf87f788d53f16c5ea069f8c12340e6ca2996672e8c6c5f47972604d154b8179f743dd102529120d4b2bb7778094b74c9629519d70b78bb52a5c99968911add154b3231a579a94f3c996e4c46f105991345a9915da2512578c7086c4691fc49c8f9691fee9f98958c76e3711b2cd32e4d32558049a0f9349a65ed6396eff78d7b0e5e4b3dac4a5c0a3bf0dce081af61c99ed52e0455f97cb671a5a64f61d6ee34cf363fac1bef8dda82bbaf46ca748b409873c69d6119cd36c62c0b4561b4c62f671c6a2b344d2b730593b85668b497398e1a45088c431ed624c1686d93b26f7664cf275d594dd8856a7321e35db2b549ed0b3f2cb9a2512dce941927da7ef3c857758d769b4e106bbcc6dfbc474b7589361da6ef99a2302ef2234286f54a506f3a775fcd1a090460c5661c0da8971d2ab334816a5cadbdb2702eb4ed6bb25238acf6bd9a5c02cee94fca9755c4d826db6c5c36e5fef7493ba5da55813d4ded15fae47a9418ad4e7e3f2d7689743) (k 5 9 4 5 17 0x6cb1165198a78f4a3aec2f73c2e434a230ab2c9658b70f582d45c21d6ed70835ecf7a3ae323b58b72c066942e0b40e0b40f64f162e06fb528c4072a1272152acc47191e0e7369d7f581334bd0b1530bd7acf11bd080bb7b1fcd923c2bde92b32d53471a21cc83275a12b9c2c951b94ee77a98448c923b0a4d147b29751a9de0743f2c33671a6a64f63eb3cc8ae775f2dbefbd0c916c39385580117efae79743722daf7dd62306ce4b5e849cadb3d5419aa467a1dc188ccc1d36ce3ecfc9dc47e58ed62165d98ed2bf3222cbcb3a6e9be5ce71ab364e9f134d8e486a2284a7b47f6e4f2a5401b6cf18edc8558d3fcf1094af7afe68fd60ca1d5f4cf2bfc9d9c0cb9f8e56d65298999e95cb90f36a5f5c51b6794c694bbed570609f03b4ed7116a56e5957e3643d6caa7d5734c2f01a79b4c1d6644bf5ae7c80992d77faf1b509769c5b66936c72311d2d2bde6c73f624dc5c67c3ee2e339112b818b3c7efd4822ec87055a2a9713d93d9ae1063f54927402320c5d2a04a6798a68a8a2379b00ab3ad738a33100cd668ab16a36f7e878190f198d8a4a5ab5097e2f63bb178b40be3e321dadefd0f030e74360e2ccb9bad23f88d948962c81c2db345b1b504f3344f635cb2ac328c7a55adcd886b8a1e529da837ae09d72396ef65d2995675ae48e9471b018abba879095a3349a4765aa15604ce839e8c0b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x2021000400000000000000000000000, 0x200000000000000000000008009e400088000000000000000000000) :=
  (s 107 (s 85 (k 5 8 4 5 15 0xa9c3e8dffd8dc54ab34ad9254a3549de0c92dd2a97ae66addf2dcef38bd01b0c47db49ba3dcd4eb13b149767d52ec7bd7089c81edb3d8198b0187176a28b10beecb3507eb11a305c19d57b5aaea446dd7a59ad1721402d1f23867b4526ba5c2dd2d9a4b27ce7a42fb8a576d28ace36fd7025d755aede6e8364f91b174953d42258ed555dcd0ca9761b500d8852a7e1f8d1752dcc13cc3dbfde4a86096a6aced786097533ce9b57498a32032eb2ac6b) (s 79 (k 5 8 3 4 15 0x44f9f0c5aee36ef5d2f771ba633591a91b93514a5594d47c775b2a97264863bf036dd7cb432c335b2159bf1e88817f0e3506e5758d719b9c192cde1f21e8db5caeb71d0c56f6dd15153c6af79e28f0b7a39e9653b5c8cb9d57aa97da7cb111964c8dcbea95755b8dd491e98a5ee9bf06f5a428e7e812568658a946dc775e8f3222dbba28793264ed949337a4a68895f357bf97337a63feb2a44e65cc9746a9aa2cbd63cd69ca76fc7fd2b8d73e3edc94349b57fde1575f474a742bdc8a0583ce4645d5f6ef10895157ded51e00785b9c1441d333c5f72d3406e5ed72375510b6d3590c789d60be3d01c65439308762505dee30b90031ae8b) (k 5 9 4 5 15 0xab0cc2253cd56a7a1aa44428d0c9e2e294fee993147091a50f1aa629d686a7aac961375de80dcc9aab652855d5453bc8b098a322f870b40e4a5588251e6476bb50eab94f0d4f06e50c8b53aad915e209478ddf851c8be2e47b99485f45be70946d35c2d0bbc2d2e465c50d4f5582d5f293aee006228b91bb349b097e63384f1c8bc56107f63acf2fbd1c57763899be5944e47e644ecde89f9c0de9ba4e6d1f73475a64dfd34c13d0ca3bd3618281f48b846f3d099f0dc619c5d3e7955e2526d1f58c7e0d4f99a3a21ad86bf7651be96df77e40c99e2da3bf1bbb8e9619e176b73fe3c678bf330b7cb1f08c764c2bdfb70fd1b9247637cd06db44acd83e78f43d347bad136cf4f8aa785c0d56f1f47b61ed23f865926e69e61979b4474358f75b532bebb15939250e28e87a344f02e7a5dee1c8de6c8b6616e303e91e3f95947c521a3ed9cdfd247f0e477bda2900b57bd38f0bdad954f39d1def4c7f236ab37581f13f782759cc13c98d29d28a6cafdee8e69755d1635a0cf36013bc6b95ed5202870cf12092072a71d640ebb64b1acd21437aed33b8e1686f3754bd7e309c835925c63cf179a8b4b37630b12ec8e875592d871638d789dbc8f77e38b945262cbeed376b81d65c785d65c48c067b4d33c0c9d61457dc3d0635ba87eb4f83a7d9371d560b81d4ee77a0018b0968385b8f1dbe4623a2d4b))) (s 99 (s 97 (k 5 8 2 4 12 0xd4b9478ce9d87e72ce9a8d30e556d954d50f313f734711fb8c0b255e7906da3d6d7a65c153be8986d1eea3440334ac0b22eceb34f3a79d1928e464b57b6d7a22c92446da63f0232c87a758f37da742374a862bf445cc8e8abd1bedaa0caf7f2c7f86d4e645a2b8c7fdce02f55cf7cf9e55f8cb9b5659c4cdf8bdc22d9314d190f44f84933fbc79de6abb1a67cef4e36e9f79e4598f32e629574abd1b56f99db23ef00d5ee7c4539e759dcfde2cd1e5d244675b8db516e2f80fe26b25aaf1b1535d0d47c3) (s 92 (k 5 8 3 5 15 0xfc9d03e50c6ae52349b40b9d7198af161bb93b1e88d6e7addd4e9d45f1d651f150e46935fbc8b1864d275e19e37a74dd0f374f91736ae6b94937b3a2b579db2059f5b568810afb5e1b237ac4395d7290c95621ebc7a3357057da00ae335bbed8e156e7d4c99aa8b3727a347b8b76acd62bba91fc7987014098bf683d7f1bacf183dcd629a5689c61de4b94dc8dcdd2e5e18b112302f1593e58a68f34233cca7133ce86e4e76ba40f727089f2b9db3ce463fd72f22c693019a3bbe111d8c5229f034de922468de45bacde85cd13e43ce53eb7ebd1b577b72888f39bff3eae4e59a4eb23a1a8eab5c81f63d056e6b352f02d16965474391dc74733728f091e0e7687b5e575931de22faee816b791a2bd3c7ed8ddbd39973d5fbdcfc6e8b3ac813d699f19d381e7eb5c6b53dcfd7a36ac8b) (k 5 9 3 5 15 0xf56671d103e9587e739b0342426468ec7a36cf9beaa29dbf5b82ac38502e2caad56df7d8fe3cad564ff26372bc64cf2c5e184567d9336a132f11c6d51aa5fc6c0c603d5c689d99e5f8bc33ad1728c805e7275cde493bc09e315cbe7805eabe502d16e7e9c41b8fb8e430c77e78a87c362ff26ad5817328db37a2dd7c590e2bc4c2c53551a79923f3224058732db979e59bae48b326d40325a59b83cd0dfbd04fe445cd65e4b66f15d1b5675b29973503dab32d29b6d4bc08f7ae6080b4b36945590752f33f8956caf6b10d196492ac759562dd4bd526592d3ac47f9bae4b8799129b112d9ef2e4f29a6b9f87033cd9e2cc070b4d62d5220ebca1af1b332563d298914f0ed805f43a474e78d129dceb1a6950cf360e879d568b97931165834ed98ba986773b593813461bf8dd6817fca5749f18d3e1967147385b172725b958a786396af8b854ee797a62e001228b36a35be33afb6b1fc378f1a0f3aa3ab1cd765d3be8e5991ee40ac6b934fd0cbea9282983957cebf1a65f0eb3ea3cf547ba56d5916a3))) (s 83 (s 135 (k 5 9 3 5 16 0x57af455a9b44abb88e68a8eb71b14db695237301cd66acd3199226b854d66f8f96e2e17234ab8241cc86aae37c6379e556d8ffc63cc72036c7fe3a1b475a418734206d0daf4d56fd156906e9699e143dd98558970351d28f61a048730f5c634fc8cafbeccd4d646647278e241b2ac46bc5e98e60b82af1eb71a3dec7fe340f35a6e3341a39194d43b274684f13cc869356f0523d48f4e0644c96a895e84a8c32c968e5c51ff301af9d2dabd8d6a0cfdb690ed6fc4b8f0b52fb2b348fe32bdeab9f2f2d5735e5925e9cb85b4cefd56ae6422623d62e0c3198df188dd9fa82d1039f093fa89654e543910b6a8daa1a64432c5698b251f532ce871ebc841aa34522634425d6b9f3f1071eab9faa9c8bb63aa80c62f241a68a44c46c5bed5bd998bb1cf5ca1dd88cd8688f880cd0696623c3412d523dc14e34918a91dd82b35a2ad6cc55ac4fd44f91a3e67895a6671362fd6f3af4d3fb6b979191355b84f446e1b589eb10ecd1116b358264ef5a8c7982bb014328c766a4cab448b924d31775a33ea601775ad08cd06b9d5ae79d19f6619e7f54190d461ccd5dbe9e64757a6aa8c22e824714d2b) (k 5 9 4 5 17 0x1f6a97a1a0c64d26c725641062be946724a312e1939175074e96f37b621ed68fcded97bf43a930b79a4544a712e07b91efa1d9a2e47354f472380fca96f267519107bfe71259bc2e34a1d578b7791d13034390f6ef227a32ae91c0f55fb4b3e07bc83069d9e23a0e8b61bab49be6d41bf0868d16881f8c124c91c344904579a34ff6a0e8b9c90ecac2bee2346bcd373d1b1789c3ecf7283bcd62d4eccdd28941c2ecf16411344e2967f0ba910c0e492ae064962ec7b8b0362e1ad635e246fc4df781fa95e004b5e06441cd2c95e004b846b5ac15bc6f54897e3766a98cb0d621ae27ea35c799d00d0e785a246f90ea25c2378911eed44916ade2503c2fc6a30c889be33a35a2263963b563f47f52fa896c36a7670957debc1d4645c336da2294bbaa89eccee8ab44c97db58f9c99e143cceb12e354b37a27a63933ce99b8e4e96b12d460bd31e0fcac5c53d395b6d7bff255d9eed5880977d1e3b56664b14bac69f2f378a31e79d195a568322213)) (s 79 (k 5 9 4 5 15 0x91b4789eb42b47e23792ba515790b58e52ff0ecd14a7a67dcd91bd1d9e2eb74bc4b1cda7490e25dcd938971704fd6ecc8f6a94be948877ee41ee0b48516a5aa48ba051a97f93751ffd8fd4b5ada9af365d60f713c16e1092d76cc0b7ce16516d1ef44dddc60ede05ade4f59cac8ba28e7f4fadd29ad7ea0374156e340695dc6a8c4b07d40b7c8a816013203c71372cb367af04f2205a740402e6bc070ab91ae70ef742ee09d21e6a37670cff20b5458d1e60b416dd7a312cd646a6da3f6dbdf9733a78bb5c8f1f1be2f7fa4919a89605bb3f2c37b7557816b785a8707c21d2843a2d1515a9a668bb97d7a52951a53590768bd30c7ee37e9ebc0eefb6fded49a525d3d52248c79ced0541e275d160df6c4abf3d5265e8dd9b274f53d5325dedd2c3e419674edf53447521e2e24abbde9d2eb6a75dda2f7bdb1c434a616835ac6b) (k 5 9 4 5 19 0x16fa486f9438b3154e9452795aa48e4943a5302c52a5d065741a8354991ebef95c53a5423e88af68a57bca0d16956500a0cb3743cad26e5705a2ca985c0fd3a19943796c33c666a65e2857b5cbe71907cac2929dada48f5b32bfd0f3fcb338af86e5713eb536bb6484da35e869174520af68a3fb41897692e6df8817271ce345896ecfd335c5fd215a9f86993074a87714f37da8108d918df6a946defc0bdae8b41ee6c7a03ecd511499956f48b67205e234864d75b54e23d561377220e8b21bcd1af0c0c81d0f8931ca3a2f12a78a667038541d128160b9ea25945b6d009941e27494735bb352fc6956fbcc8b3690029f99b1fdaa93ba73df5746eb64017e2552bc121c01b240f77ba1a05996a34c99cb3a0331a600196b962e2e2bb9a1c5c80d29a27ef33813d29476017892bceca055d6556b0e011ca8060923d0dbdcece878f1fbb7b176b9df8b41ad619e9b8598e4cd1e837a0db37bad0a53a0a2c860b72b8d704681535de72b9314e828b81ccdfe14f54bacff00fe4d55b6d0ed6471595740977dc3cc807a2ed646a3879ba951e835af8635a64172bbbe95e3381caa1907fc94d03a8c16e29d707ca41d160b40bc2d530770671a4314e64054611760f4743eaa8c072545e80cc1e183df415016f589919bbad467e5728301dac9745fa4a9e80be1daa866fa2d989619d310786650151ca8b951a069a54cbdd72f2262b7483b6699838dff38ab556916f5739c33d5a2d5307022a78adb4a9f083e2d976202e2b9db0741e16b5a13)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x80000021000c00000000000000000000000, 0x200000000000000000000008209e400080000000000000000000000) :=
  (s 81 (k 5 8 3 5 13 0xc48de5364bc97b99acb3d5da446134439e72630196d2da4ce66a971b5c6d9643cebc531c9733506a1643d1e11623552055d1180d268b381ccd26ed92bd2b552a118308f7c8774254f8d4f443bc935b9312b9ae945884c925b60721a8597375364dac9995f6e69d3599312b6542401180d29e252f04584b499a5f81d4649715e252f3544b362b71baac931ba73a1ee519334864ce4b1a6c5a22c5522c33a9d2637fd4ed6036cb5ec0ab0458f9449be03fe6f903d936b266a34e6d09619e92e32a22d094926db40311913) (s 116 (k 5 8 3 5 16 0xcc8deb47e490ebe2dd32fe00b35cc98d72ec7fd5cd357e9adab5e88eb19331b47e8c07a34cbe844b961973ad006ed7559edfe58d324ac92a5a2ed7d5893cc8311b9e5d47be141345dbcc998e976b520384f912feadcb79a9cbbeab2266b57ee5cfd06435abc048f3385b8c76d5f89c6e2b5cbbaabe47b5c299733b651b956854ba9c0d937c07e06b766194bc9225d4b04a538f574f8a19c0b454a4ad8a7f1cf227b58b36cb0d22233f1b8434244a24d226e5dcd7ca566376b8552cc6194216703548de04d32c376f32aac03adc39100f04b8e6f002cfd60643) (s 86 (k 5 8 3 5 15 0x151b25d1f0ba5b7e9a1f2a47a16811b2d1dc925b280e89e177e887aac960239c2717864df17078ab5b90ab2593c688805d6d91a42232969902c3e15dc2e95efc89591e8411c3d43526d5b52f1bde9391b091619ada8cce895ed6032516e34934a847359132c81db32792d4bd0a6b01ba5f800f06634ab24da137e8d2c080edee5c471590d5389ba2bd1801d26fe42ceaf3762704c324dd8bb8d949ba65f24999562322db22b99b1de276b5a69360b950e5964663daeaf15cbe1e935e9c0e4b1263b45682c26b51bd5a57ea01180a3186636b440bfa9d6611925ae4280c9321a63bad8b) (k 5 9 3 5 17 0x6b9388f06e5923c462914fd334a56894277346b42c6fac376b23d19558b01235d0f021d0a9139acb69177fbd50932210a4910122df498ded73892cf857d0d7893dac060b5afb5b1c656ba4809391420751bd5a648b76257acd7696dea6c77630d6accb3523c7b88e6a9295df3491add98914b8ccd124efb04db6da612879dd740fb9aa435c6df3cd65926c034a669258bf03729926c5e3ce074afc2c81647a109ba03226b9a4ad116036924db0189371b07b4dde3596429b164ccabbc86744022ec83b6c804cca55a8c82993cb98ed4a1d685de6f3d4b346984d027f5a56295c9d6a7c674ed5ae4c980c535788d1b991189301a2781bb08facb1105aee0c689721d5d0ccc528a0725f6d73ddba500f703b4879dcb6bc59efdb76918b5d140c42d1b6f9710948064c074923e2c0e2f11b17cb2af5c80d298d6632492b50263f9a51330446034874a9964c09b25893d501b1492d8b0480dc192c5069c0eb6fdea7e17ac948dd9957c3a4e2f5f9981893cc917c6bc5667b4eaf0874912e40cfd7b814bb705a43338d613528ec22eaba4c50deab278938cb171933c0e3294cab4573a281647a11320b5c7b92ac6b42d1f4a57761168411d2c2e06b9d2173588d6bd488f9973ea813d78118d81abad1664464296e3ccb9f6b814ac28f266e412699abf410f4c8d44db8acabae7888cc1cc6f903e030d12ca43fb0db8dd980c2b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x80000021000400080000000000000000000, 0x200000000000000000000008209e400880000000000000000000000) :=
  (s 117 (k 5 9 3 5 19 0x34cafdfb5891e76771bf7a968582d4bccbbc880615361a35f528a8a15336a9f35830eb45f284759263841f8cc52efba35cab9cdb0fdb6ddb7dec9a0d12abf699d6446190d0514db395a15c4869970a9de46acfe543e6b3ac88934b3ef43bd0faacc8cc92795c6d2ae7415ce69115715924acd33792d9d480b221db75a16e37cd5e778a95361857b9b6c395acade6e80a39f64478d15375b215a3591110b6df753d6b48924ccebb27aa8de66b9f6445867ab4ac324782d5bf2acb05b6715a49a660b5cb3ae6b1ce0639b85e873cc955ea8ad72f9b63fa6755a5e505342cabfcade8372fb2d06dd6a92da34158170afb5d4d3e44f67d6e5c2e9e2cdf6993aae1dac495e159464c8b75fbd52e342b1a68b4546b857f92afbc1469e96a5c28d4cd93c6ad9970a98af6ebe5c15d2caf950accb1495083a2951b4cb995ee42b3ac2998f12848c621d76cf100935b1a165b45875cd7caccf969705b992abacd2f37da32645f9639cc916eae5d148f2afcb475932fa07847dd09324e915e2132443cd4b25a84d04b7448c7695e3df6b4b25a278c9568c42c2d6bb6e9e4d32895af4cc67b69b99dc1733a420ad3ca8339563585301ba7e5ea9a269f14e13ad4decb846ff292a6a9603cc474ac087f348849b2c7345d0b3adb24147749af8bf56cc3f79518ec955be7aab3559a74f3a9ac82287cdeebeaa30aaaf0b72d178be91686df6744b9e9794a36abe9fcd34fa52501691325cac8397a31dba78c99e245ae336733d16a268d35599361a09be7b9a276e5cf72e78e65ac0859873) (s 107 (k 5 8 2 5 16 0x6db7529ba24a8dce2b7ebb939f6baac55698a5c939d3ac8b2814d25a759d864c2c164745e670f657a72199babd09bb23d1b8c0739e1274e0b16ba2ed6cab5eabba92c194e2ec3fe6b64cd68770571af33da076677b76f54a8c3bd57e9b2e0c4602f917759b5df06517a36839f8f8bab041b88c51e037ccd978a8bb56fb46237523c5cd69a4d2649c788a178e646d233efe198ed20de29c58e6d3cce66e091f97d58a4a684d6e79fd8488cc9b5ad3c4c8dd42affe2186c105707fe7865f4793263d37191639e3c03276b5ac5736d5647a276f20fd5f8007aa2b8a76a85fef9ab20b8fe600dbe60e3853b966098a8308b0ce8db25fef56f9f56eb5780c999567b582a95727fad71b2099f90c88bacd5e41f3239ca80615b8d3dbf5e24428319d11fc5853) (s 97 (k 5 8 4 5 15 0x2b7b52f02c8f1ce81ae68d61357c96191ef45f781341166a55d080935b8eafbca542bdc68e880f935c5dfb5a7a21ae138b60b88f47b531a9e9cb855825b894ea64a54ccd4eb1ffdb1c63961917092aea4c0aa6b0afd3095ad0216803c9a07a297373954d66b5cffbfc74dd3f82ad828d1eee3688b8e5eae8dc645f0c96fad8fc7bb6d2e6b4db6e379a01a7a212df6c8dd44f11ba535813f2ec7a05f84decbe5936eb6fd1b648ff21e6b4c1345dcae9125599332bde8b901e5128eaf05018268bd5e0942dc88225dc78a39ac77ba7d3cc86af4d6845b8e941a2777e9c1345a2a7a265ad635873) (s 102 (k 5 7 3 5 14 0x20df4b9c0b114a87e270f321563592d73ca6efe9c42e64e192f0cad9ba0dbeeb372cfa4dce6a5927c0974580c86baf2d0e523cca996d164a69bf8ca869910122485d5215e5859d735ca7c937b2e900c4fd1fab29948d1fae1e6426ef4068f3ce8e476349b47e26e83cf0f21b291e62cd4b0e6a9fcfe786030495e358e55375a304f0d2ce8399a88d6b) (k 5 9 3 5 19 0x584395a4d71f2ad7de0387b95acbf7215c2b2a719c9ae3e3997a356af460de04c139357825f96c9d64929794e793acfd446a4e5f0d53c4b97465c31ab5de4c380a7390e2dec902d9335f28172a053f2a274bc41c9a72f19fe5c29eea23876364f1a0274aa342b32cd44e55fd202717cbe5b33c1b299e6785a5475fe4a82bd82a7d92a027c527ea64f42669c499e57f10531af92a90afb423465a7ab548d645ddf72f0af29c8e8addec56d76f2be004f72e5b4c7367f1735eaa3709a45cd78f86925094385b45a9f8b442580ed2e7f4e1f630e7ca69a5a4c12e7214f96e9b0d9611ed8f74af0a65cc1f29102ccdd54fa2ef27922c29be4b9e56aac704d8d3c69fa857167163ced3ea5587d8c39a56caca65dcd027c5c993ca9ce67254fc4d73b6fbd14e7ebb961f29f1d0d554fcbd06f16bccb8033487321a8c540bf89cedea26b03ea25399002f19f1d561353847b26368dfcab9aeabcb76f8cb9f0d94ee5cb827d7b92e61613459b81e7ea99d6e97c266f1eebd3bac3992cdf5563f21e5e8fd63207b666be2cb6fde4cf2d12ee3cd01cd544289505e2f324ce999af5e349cc8bb1a659387813c556445b7163255cdf2a45e569b6c710f2e16e1ff41cc79a96090135d792d11be5ccb0be2e338439265d48c398a7af017376a8164ab266f9002c11e56b5913)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x80000021000400000000000000000000000, 0x200000000000000000000008209e400880080000000000000000000) :=
  (s 71 (s 97 (k 5 8 3 5 13 0x3169a5eb895e66f05c3c49cf55faad3e5f2c8f77ced3440b57873056e66ea53a5f3abfc00f139bfb9d67f29acb9fa833425f28935ae1546c53c9aab7b9ded1e763c9b63d2e7897a64ac981cd0311914d42d329ec57500fdfedecef4dc6b92cea4d4dc6a9c65d156dff769841395b7cf460344bbad2ada2c70354f8fd267b9625917cab347f2d3354608354608b9db8d72763f4890ffdc9093dba311ce4b1ad006935ce55679ac0b) (s 85 (k 5 8 3 5 16 0xf5eaf513e73d590dd40fea6bf780cab7cf9f094f44998734a6b923d9b40fc5d281cc2d4789b142062e9fe4b3f9c0abb90d93a379bf12c7230f54e115604ab6110d1da2ad84c5f8ee6b308a41933a45026a3f5a3c8acb164a55f2cefd655dfa22e068a64f0a2b6daeb499a82524a96a0ab5cfde69c2dd6a97a7f9933b9a072af264914f8d46634a635fe46ffc90c9463f3921aac6dbc98ce8c6d9e11a320631d62e8699bcc0ca9c573b60f958975caa183458d6a3426ea070e39725ba7aa4c981f29de5f3f5810ce6a075cdbf6cb2292cab12df32589922ac39f7ded4a02d03c918c3864cc6d50139c8b391893) (k 5 9 4 5 16 0x2768a7c288f59a478f099f8d92cbe2943b6ecdecce3c96e578721ca9cd1af154362c6bbe7f3c451dc87374137327735289bf94534a66b48f012f3828333259ce5726782f205d1f1d0e6b8cf9cab0264fbbded23c69bcf4325b8322d478a935f984d1a267cb7738cb9fb8d71d0cd4b3e01f84cd29c649bd2804a7b92db5534e3dcb9f299308783c4cde6b5f91923df8f16001ee7a35a13c251e57718a1cbe2db7f830b3ad9b7d833a9c2bf34afab5f8a3266ab6c7adccae0c26e94cafb8dec7e85d46e302e54cf8cc1f2bf937511958ae8d72741e9ae6dfe27df51ed83303fd68b400c99f90ae24b9e35e9956f1a8c8b94f9d4e9491d8c124a77f3f96356b5ce4c4278ae48ac04349b7cc4e53d9be7f3d094351e2e035b94b9ffe6f9cd7cb4efcac3e8dea3a2e062ca549aa3c093657a8431ad26b9c5884c0b4ce263bbf257eb2ad63f4e78d32d4ca81a849be087a55df3a8e2a0635a0d502cf2c8b52d16cf9bfcf4216d63e13038ac96f68159c06b3509a534cc035b075a6095a03f5f363b4c81c8a06f44e58fd6cf4415a53d1bea35ec68462e8799d1a011834e7314a19142506809abe6a9357380e6929f6d800443b1bcdbeedb48f4a643cbc189693400132519e309aa2ab252e3d22ba89cce747f44cc978a1264d460c8bb56a609c8a774b1e5732bded32cafd591ee4d32398191ee5e97c50de9a65c6f93c12ba37041371b65fc847c0d9255e32ada64d6946eaf2be8c99a2db2fe4d1ba3bc8f3c2c724523b1ee6f2dcc5b7cd81162a84000b11b6b53851b4f6303c913354f875bf5e4d33db857e8df35567a20af8a8625893))) (s 119 (k 5 9 4 5 16 0x32692c97208c3e6e1f68d03255ec7faccfbde546e4fc6eb012277951933149f7aafa4a575ac4e0f9933dda7992c6908fbc5393b668a8c480226e73cc246bc96344348f5b71bc9e5ce28eb230099f3c1facf79cb9794d0cfb9d78b29267a4a3a24a227dc9995c2c2dd37392951f381be79502da2f14c53adc6353592d9be9458941e605a648456edd3c891475fa8d34f518534536f73a193582f236dcf40f10ec675532670d26ee30a795e0d4ba505a0b6e769dd9bd2cd70b0a9ce6b06f4fd275d473df296eb726737c4a52b91072a38e22c5cd64ce55ebb50b9c27a8434025088e37e511cd54e8cb84dfc795a4d620a966485525f2d2e2173590da5d1d15d67cdd5290bc469bc4c0d26ea583c2ecba2119d4ce81f51ad4745e3d2879f7ae605d8c142b82d02ed4bbdb3e1a1f8b9378158c10253a678b21b95db0868158e8625a670e7de3324004947093a52ce614564421b873ef14a00919227a5f2e258e3dd88d30342f6398bf4133f60d7858c7719943ee356b606d8fd8704c2d3237d29f9163e7a5e0f8b45ba0fb95f4b9076221a7df1340a903c1c565378fc3a8eb9da74fa5c7971d54719d22264a8b7480b9d1f30489db315b4f1496847dee6deecdec939ca179bd01c0df68d783cad6b) (s 83 (s 135 (k 5 9 3 5 19 0x1591e4572a21e8c7dae782d42df690e6b3532230169e48843ec911cb9ad2bcc897352260395518af5db80d8265370b32407cd9248c776256891ad1cd22d4ae39826fb4a9ca03d1c0d15d7dfc985d6d326a202e5186a03224ae68999571984995d6d3e446a544f9607f3605dfb407d522c49be66929c240e25c6987a8c86a33550f30e71ac866a0b5d885881543c68c79ae540695d670f1239f2443d28ab95cfdce1664319f30ae6695e7dcd51884192bc46194608226aa547cc8b15a8c0c9567dc80d70348935f6406ea3b5f6a5e24a1e9616a3e2c06970b2f5cc88b460646b9a2523e6ac7ee7a32c82435a5f8e54bbd100d83a8e12ecc0edb712e4762881916a348e3590dc273c6f223e75cf13b7aa937ead668e49bc88261689d1d579933bcdaac89fa71385967c6646ce8e6929d9742699d89ecd26ee026fd3d1ba9933e759abe0bf821bed9a559a3e60b48b81a8da3b1761e9d3e09924ab69f63f1278df30351873) (s 63 (k 5 9 3 5 18 0x3f2240b4af4e324712573e50afca4691f2b66739d2caf204f54f866657a3854fb371b90dcfcb78f3e761d2cce561d2cce4bce737589735d672f85ebe5304fa6cf41d2838a45c51fae8226835b824dc6b91a7e7ebe973fc2f31deb1dc5f3a5bac0e0a2492e172aab05a85897ca6ac472cd43bfd3abe1325c4880726b3e7438cdf77db439c8b7e96cf00635e575c6796eff007126399ee3932d474582d5044a5a3d101e4849d2a17d3a68f3d07cfc68972aefd7d03c3e66a44f26fd7f1471e28c8073aac16911f6bf1a9d2ddf404b05b5b4898aa8c06c9fc967439df306e7643470e4415518bfe57450fe7c5cd64ce0685e1c51a403bd5e0347aa1deaf922e773d70556a47001ce6b7670fd057b7cc46a5ea459bc9cd2e40f24347c9ad2d7387500781a64a06bae7ea0b25caca91186d401a5e8c1381a85f179b6688281bd369f384f561cd6b) (k 5 9 4 5 15 0x15337d513729a6429ba380c594fb6d5f3597c13568df00f994e338b89be09bea86777cf16af335e3d6902eb5013602d69b64e9b4b9877ae2e5cf0358b8b81b95d7249439351a25a781a25a72e6ab5c9bb335e3eb9037cb3522666532b81b0b8bbb2653725343f66be711aa555d93f65f355a44500a03121160a7781c481df8aeb267b921241bf728de487cdd9a3a773e2927ea0ee8bc5ad7acf6bfc937121dae1f84dc8f71990e1f80b804bd5accf29cab9fa97982edc49f36988dddbdadc18d74b83ab9512f2a41166b6329df29ee6c9809be91f97cd7808294d56a37766a0483b417f36db726fb7070322c3314e2ae6e7eff074cd7ab5af599af8caf4b7cfd5cebce53a34898908b0566e6b35b9f2833a5245c8b726ab7c88f766ab67274d86a1e35eae1fab125af99b0d36a57c197b244be2529ad31dbd5a252b8d611ddcc532676d1abe62b484d1d6d67cc1691e17be4cb12f564f1a01b27d9789cae5e54a644dac769118645e2f5cf0374fa21cd8675cf839aeffbeb44e3bad1364b46340e8c6677fd26e0b7369c71926ec39ac86807387016b9c39b5835c460930c8b2adc0f72eb947c23dfad55eefd6ea06a37f3a494c89b5baa1e947ddd529912f98e7700a8569253f489ee41264461e27288ff237d48f6e5fadd40f940fba4d22213305a4471c0d4a6577cd068974a1118655f2d2ef1df12ddd855e24c00d3ac0d5a5564381b57912330e6a34fbf97a3f5bfda4ae0709bc672bf2056bbe606fb60e406b55b69f229a12d87eaf95a60b473a53889e5639d4ee94501cf86d73dafc743))) (s 99 (k 5 9 3 5 14 0x35aa4aec9b52ac736972709a4dc26f96e4d92e5f15cb9737cc9d4693751be5b93227197c8d5d7cbb5937ae72f9675c53b5d3973b6977c025cc84bf526ec9f2c8bde409d6798078fe32dc99930668efe491197ea77ca99fea44db6e1010eb2af73344a6449cfd925872312f2c99828ae31643b2eb95644f32a9f3852478465e968b81f275d73519eda3cdea9d3dde9b68eac22d19af064920c45cc96e1c92c3d52b7cd331cee9df34ccebe48b14644fd7d62b0411ad4643a5b4723c3824ca7ac393e7d0ed6e0166c5c8f8bb1b235f365c736b3a1c5e735e6c34372317b9f043b58ada834e53a7d2a3c56063febf599a25471640df24dd0af431628d06d1d8b35a1375b94e9ac8b07c58ff457badc181a9d284cdc9c9538364c7302dbe1ad23c059355a39bd6653a8675cad8fc9b8856e53d0af37ab399d6536fb723df20029be7383cc99f25bbe0f59c659355c64d6b739561cd7697281f426377154ee39fdac8ba1913ddbedec8ddf688beb7250241c56c853b6f94c44eb2c5d0df28813ddaddf5bd8d56644f065cf2b) (k 5 9 3 5 16 0x3edcc85fe90e723052a64a9c8645da281e1f49bfab8cf8ecc9629d5464473a25f99f1c9a973343f1f751036abdd755a53ba1a2a726615f2b85b238f9ca9551a6d16e8766890ee67aa4019fc5a8f56bb9a8a6c9e91ed72d4fd587c5c56ea57a5305a06a1cd178bdca8cac89ad64a448ae6495bb358f85addb9f5db00b9132b2524811a9d72b40993311b03541d799bda45fce137c2ccb22073ca1eec978167bed22cd55bdd6000af37535cedc3c08a3e2d329350b15599975cd6b9c91fc348f34444975027e00b1e7b9804128b9638100d73e3667398bd149ba8f0f5af2fac7224290e041029a978324b9cb2208f02c14afae11e07b930c81e4a464aa37c981962368e045ddf3873ae29c25f343761300ba8dc3f1204ccb7cf8cabbe784e160384e1e75a8ef3090bf0664d33474cd0c2d148f03f07c5897bb45b99c3b92d3ee9916f841cc145b9b43bfd3c2e8755ee7cb5300ef5125957443ba5f9285c85603667d9abcc699eabab0ee9926ff78b046957e524cdd98a75b25478580e8bdc81077f1a2d2a110b5590d31473bdb24dcaf61f43cb2a15a67a385725aad75a192d03c2b45c3f584dc9bb433ac0614d4b353ef0ab0299a81c0bd1b47760081c0dc8e897e16e576e86acd5e4c244b1bca0067c02f4b4503d32d4f9686b9d295a025f6d56ed4ac89f59d091c97c582546db7d3e848d1703e4dfcced6d4c0f8526a816e89d181619d3f8daeab0e6b5893)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x2000021008400000000000000000000000, 0x200000000000000000008008209e400080000000000000000000000) :=
  (s 97 (k 5 6 3 4 9 0x18a67064b15d470fc8f69d35eb34f6b57c323dd325558f354d7253a79173a7af4799d3d3265d466547733c9134683a4c5372a78a7731e70e6b) (s 125 (k 5 8 3 4 16 0xcb6cf0cbf14805f92ad51678281779ae2f3f2b6dca5788956feaf7ed749f2c89fa82ed6a9d3d8df3d449190f36af04174cdb227dbaf832f6a35ebceffaa5daf0582fcbdca914ef7ab33603376a9e0a5691750f5d736b4e71b769ef54d962fd1a08cafa0be4b8cd5bed6bf2bf556e2419af5e4017835263b5d5ef22714f3207a28676983ca227046cc33740cd2bd54bc02ed1e1b07215e518cf6bd7439b00f5e1563b7cb4a6bb40a57dbc166c8da7467c3a9741ae40cf86cb737a1b6cf596ab60f0195ec6698c1e5703) (s 146 (k 5 8 2 5 15 0xb756bc792ed38723c122b9172c3aa51a28edfac0844d28f7a100b59b87f5b65c79d5a9970bc3519662927ca2262b05bdecb0af1ab8a2cd1dc29fadcbdd0d782f7235e132d472960c586f7f2c31ceb9140d7e1c0e4bb6efe52b09a430db0301853b5bc71af279652803b6ed774a1af2792c2a0e96470f0c06a30593c9e038bdc8304ba506d0ffa5102c9023d80d18d5c2da480d1995b33bc81f2be1ee85360f4a05e2a024b07231dbb9ee0d0c8e82f82c88e4dd638e44bee87680e7325b562a936404d61ab24b4407c38da45c8093d6c7712e03424e64b267636c7f04c49ccac542f01f931b6982b26ee24377f91bce4d9834e4b819b3) (k 5 9 4 5 17 0x692db792034a8a0f387e5a8de2e2ac7f29bd1844fc724069595829092b5bbc468c51a03e2eb85965b2e8863c87169982ec38f49be5a576a959352acb72027552a9358b4a1d735a385fd54fb4ee3a04e36a83ac6bac7ca82ed4653671405026cb4cb4ad28f5e8d9bf869b363d56ede24f221d64dbcd332292b01daf1e956b61de2c578fb5afdc99913da4a52b9aff3c14f3c05ceecaa3067256dbef4c79c538be49b0cb9ced0eb4a3d739e12921a6d12f3962edb7c9367002b1dba66f4a4ae573c4ac06a37c6c4e47ea5791e484032532e44e8cb0dde5eb69f1e2906013056aadb85c5747c5828134232d92d9682d1a735a568e1720eb326bbbb968caa3a018282db6e98f7f50972dbb42da04fd50b21f25126cdef4206d43e6b62fd529f278f32c8ef1e93700133236681ef15427f91af2370fc5cd695b2dca4bf92cc36317f9749b3aa2180f4982b52124af234cb2b352f7bedb633448298d9145e6e9da68440e9c7f8ad8e62ac3454057b65b8362f8bdcb28f795366f582a1302749426474cac3717b43aeb6e1736e1444b2deee6495b975b5410e52c7cde0555a3006c4c2b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x2000021000400000000000000000000000, 0x200000000000000000008008209e408080000000000000000000000) :=
  (s 107 (s 87 (k 5 9 3 4 17 0x2cdabc395ce274fdfc47b549c38a057e498fdef02d5327d246f0645708e668ed28c4f58716b15156a61c64b97f2c5786a2eaab2a7b90139c4b98f273390e0280f86e189ce62f25b0fc9e15de9c3406331dee573a4c3d5452f2f10e00e1b93350e7135634dd6eaecdf2c39f5f0abd96af026a2e7296e55fa315eb1e0698ecd9de4c576dcee7eb0e757d63813de5901c979386b5c8d56af1ee99eaa4bb5b51edbad63b13d37aff6b5390070b54f24c83ee0816498198ed140f54b973deb7266cd669b0cf27aed7ae06bd5563cd1606ddf8dcd685625cef8ccab31dead5ed5e8c2b31aa340856b9fc43e6a039867810754f4a6490fd120dc1cb31db505675d73c94c775cd7263fe38528d280304bbc88ef75f7857974594da5aa4dc6bf70252373dcaf371a97b2b9f27526c386dbbf207298676ddfd78c3d9b2d6005c07e75b42ffe4c794d9623868de6385ffcbd98148dc99644351726749a079971055f0d6b35ae5c73c5852976ac8b) (s 79 (k 5 8 4 5 15 0x2bcdbbde9c8abca6e8eca8bed99da6ddde6ed72a2f3c2dd4a3eddeef4a263d301867579be1e366f59274bb2cb647c58532d73d932d6639db9d2d930c06088f2e521c6224d0efa523848f34377620572b7cb6bb939fa6833b25a31d568942301df4a1749cf64036ca339bb64bbc8fcba2cf9de4f680cd43b8e414b9b775e18eab64a3068c5cc78db6b31c9d4bba919f9ba0de6fd43e10e7201236e67941ae791af336659000a8342b0541a159cde1b7364af331828770501b8e8bead5596e9726d0f0874b2ac969b99cfb9641985725de7ab6c9ad0671df8fe920f990957bf6769e97c1c7234ab01f132b971ef89d50ad26f14adfacc66ceafbccbda934799530a11ba5f8bb91c8c6c355565573930a3152ae1475aa9b74bc06f5853652a7a5e6ed6e67b54bb0c8b) (s 95 (k 5 8 3 4 15 0x79b0b25aa4068ba352fc488dc9aa42f3a52e78f594de3cb2558267859dcfee96fcf56a9b979c9927897b9771d4bf32dcdcaa855bd60933a97ba0da97d8e73f68c301eed7e551cbbde89aac398170b2c9e0029aa937c2e068bc7a2d32ffb54b338568a999395657d453268b458560304c502faacf9b25889b73383f224d29db246998ca6e1c72a5b902be5a0f81fa670a3ae2effb6357b8141372799cc99c2f29de64aa58d4e0b94d81aacf49e0e46f3606ac90738b8a70e8bab750e26d53cc8178a98deb84d1ea48b6d967fe147a66dbc00bce94bda609a2b20660304c2454c634c1f566a07073b9d7129e23070bc44ce46e3) (k 5 9 4 5 16 0x356bd28fe3cad5eca037a71b2e0f4d7017860349a5dc894ef58168b545db779f790c374b9c14af6e4260179b79b8fe449332bd897663ff9bbe5d38fb44ddeecf63ff6cd2b9747f115ec0b94c5766066d9200fe545a648b61b538532e079778491783f1be7a55183579d29f8999a282a72bf93039e27aba2f0bf4e852e0d1e4503b5b67aa8c364605fed2651fd5f0d070abb5c78956f85d5c293136b9325bec0b4abf5b27f5b830b51925a8e4deb14a9d92e4eeaab02f13b9d2d4f63679a28d0ebb64a8bfc7f50d5672ac30ac29ee6537c1ae67c4c8e4b25beea95399c0bd9a676180d999642f2601c0f56727923fb1bea1c98ec03816ac6a72903ded1ca8c39e1745a9673700a8e4399519ed98209bdb63f2023852b7af72670e6d4d9207aa339f34c8f775b15bde552ac77bf88c614d368aeb7e63dec36e10f74b880551f3954dbacc5f5cd96ea2db64056b1d2bd59231c1855cabdfc5d8dc12ddd6a8cf680cd65b82a3aac39817234c80a2d558ef7aa63b80edbb395398c56a912b4522c14ce540339aa7cdaa4bed9507302e070d6b)))) (s 95 (s 147 (k 5 8 3 5 16 0xbc89762b4a11fc1317c0d6a64ce9682deadd314414bc1fe60f4be29ef9225fc91f09b30075db4789926404ca7ae4baad275b274e3f8abee79d00d89d2defdb24249c2d5f03739ca4d42eca4b21bd58d354851cd423a223d7692bf8f258a5abd6d3a0aef30792a97c301c266fada030bdc81cdd98660f0a7109f6d8a595a4d63c1f0b97cadeb49b07e507322ef7a57b960fe06a50198730e492531d8a54fc1ca8316bbfd8385c89d35dbcda05a9fcb40857b9756c309a3ff718ac1e430e17cedf2f4ad4d103c9616ece963bb924f1a7d50c7796457c395ac00691fda9e4c130b7898255be5cbc193304de5cb8e6d99ba915e5c9e56630cf0d205a4cc66b9373a6d83cf8e781c2fca61d0d83d8b8ee066a500f25e4ef2639c839b31820825cc2fca72f560f727741ce8b) (s 67 (k 5 8 3 5 15 0x6dc3c47605b47ffc7f052e5b4b6c73b1dc160976e4485426fb559c2e90ef5dba2549b9c2b13da6c358b9872cd6bb24b5e6437c22e53983e4b5e7795671cdc6aaa7dd2aba7fb996636cff759130483108e44494dbb86d4a22499a5bdf6b74f426db54f9ac8771d624777bc04d451b20cf46e9e45cc8e90063e20239783dd3c8f0457cd2134ad12c117c913b3d94d6097b717988c0b074be1e5ef235591cf3205c030f66a1e00ab0be936cd1897638c8680aec17bb0abd2c335df1562617aa66f7501c8f8b857804194201d2d725ef9b5875587307898eac6c86d02e169530d580d56971ce73278a8af161caa6e4bccc67cc1b2e85fe4339f32231f726705a670adcf962b36562e0b4af3ee402b855923b3dc25cf2ca9157a352f1044cd5cf3e6bcfab) (k 5 9 4 5 19 0x192ac8db645421867de06d8f52fa639c13e6c37660378813cc2616d03cf337ab7daf28037999733e74bb787e81a05b00a789e1e9dbd8795bcdb1cc4f54b40b4206f4c7f8ccab54a618170e0b2ced16db1dfe759fe582118ba4a926416b1d5995853935db0408c4c2ba50e59516bb408cbd148d69b38fd06f6587f0ffb0dd6941bb900d0805ab0c67cdd2093acc393bb364987029a6e94c33ca5e05f1cb6e378a0acb8aaac2bfe5705db34ca1116175be300b7094ff209f5a5ccc76b505b64849008563d570ae7e29bd088590d21a9434c191956bb43990d0154b5de698ebfb74f018171b72330426acb2319f3228dae704f9d2b9e41e9d2e7ed0c605bb36a71cde6dad29ee1694f9267226ec6229eba997e2719773e60341304cb6b8c13cde4c7c5ee439bd39382ef22149920b73839ba5fbef237bc3fe114ecc77983caba5dcf9d179580d4ae444ce97826333aedc7d09f9d2e95fe42f1a10cc72d416082e70e7a4ecebbb97853698bd9b046109522bfb8c2f31a192e6433335fab89200c39ded9219c56b268b0c98caf7959f3b67f92ceb776ad6bf22399381f24c6988356b4dde15af5a709cd29c28e6cbd33b463b5a82e121342f11a7798f2b5515a431017cf0c768f1e89d3873fc870c6b59f30cb9f6a166fd2ce685ed537800e6ecda9af3))) (s 119 (k 5 8 3 5 15 0x2270eddd965467f74dcc79853cd0da630a05a67c2f833379b8705a63250ac7b8170a79cac170be1459270ee494fad9f1cd49d67cf8e317144a2ad1cfe78b0657a6b026e6a9b3ed4464a3cb5ae4f065e1b7861b58b8b9afd442978a01654d26de7fcf4386de18d705a3c02cc6436544ea972f298650bb9cde0b416bd3cad1856aa17e57e5a9fe4cf5c8e60b4ce4ae4caeb8bce56a27eb59a15c2b1ee4fcba2e0bf54cf0db6da70fbaa6b997a56c565fe4af7e556dae5767b55abcf076c11c8d2be499790d569f702eab5b3c45b715c1e56ab78a46cadb2f2bce7f9d5edbe1bfb6579ccf067dc08a766395b5c45ae4e0756df2ba2d6b) (s 135 (k 5 8 3 5 15 0x5a792202e2489a570a34b3faf0863cd1a2e46926cfb63fc3c8d9327c3b73227e96af2b2345a2b3daf086c96ae9b5ef31d12535add2470a74a545922f369700861eb0595abc4ac06752a44dd9b0d0a1d01e6a16abf49516f0e7c903f240f5463dccd2de1cc47b3154bc336403aab3d9f345e6904a60b6289582d59a95965811609766d4dd2447c40393ee446385cf2bc46c265bd788d26b4ac1387018281cfba50eb0ac72a7a5e0a5f1cd36fb3e19248e440018e7b019be5cfe1874bd87c5ba6b9a8ddda62abddb359f7056e19d29a4d5ef1cec98d2b357af2495ab34fbed2f3aae56e0aa6551cd6430e6898afebc75262b5c23c1680c19fed85b6f8fb748052d862b518401b9a4598efba47f1d828e8839c0e0b) (s 87 (s 147 (k 5 9 3 5 17 0x30d042b51aa9501bf6e19ca9c314e1dc995a8d0acf277ce4af09f72be0d8b44bcdee785f40330185365ece570b12e856bf037f87a2bfe58b6054debfcfe76f7e127c377596e655ce6b138eecc06b5ca6528e1edc9ad60b5612cd12c78ac86c270f6098e629baf8b94bd25306ff4759e21c8ebc3eca67a70e251fe4172b60b6efe2a59bd1de387bbdaa90dd86f70f95ca58f60404716c4c13876e634c13f7bde634b9f4c40901f0dd99cd13a839ad4c82241703734589f162a84d43ad1ee29d4bc80615cd6937cf9cbb110ad11e6a5b295010ac68a30e60be41b78f9467b22e10d9272b5f9a324bedaa5c1b9d19c172bf211a6571d23f95e72e34d9546755cc949549b112a32769d35361856032ceaa8dcf03f9073a2d54076d8a6ab7db87ec15b78f8cd4f5db6ccce937cb526935d9e79cd72ee46306657dbec1b54f7e3935551928febbf82a79aa56ca658ef547698af71b5fba9393a1b8372c39a4d49be9bed86d72cafe19bac1dfec173ee9a9df77a9744354b95feff7ab6e9a9ed66aaa8cc06e6e6a00ed9b0c8b) (s 131 (k 5 9 4 5 19 0x30d89a8a97e19736562e8dcbb873748775dad4dd27c8aee7a3fd0fdc4e56dc6c5c47f726a1ab85c6f2c45c48fe34dc9e8de6d287762635d946b98d66bb364b733f3510fdd314ca9973aadb28c03bd3a74e5caafc5d749abef1fb7c9597f96bc474b4469776adb99674bbfe7491c50c306c98e282eed5b650813a3b0f273acb176a59f520e7f0256e4ca9d2aa7b698e6a1e7dc526c9e3e734975b833aedc6d498b7628bcc79b650b8f21e80fb991ef1e3feaefb71f727f9bbef1783ca739aec54aee95073ec9b8db565ced4bbda91ef8723a5356ae1ced6dcfd7805d4bebe1098a6ecfb2832be88bd523cd02742e2d523ddab0015c2d376e0ad8db67f1614a4dc5d735d0d8bceb8157e1b3439d01f1c69928f14bc77b6f396a06fee9c30ad10db1dd7954e56bed4a13df33b698ec3eb176e11ec69856d6e4c97ef0dea978a64d8e6c59792b93ebe054df6d52d8a409a1b94f87fb54beb1a64b54b7edb381aa5c9419a96158a42f3eef4c3c185345a67827582977e1a2a2d960c46429f3159ad959612cdcadd2293dae16460384a123039b931c97750e40e4270beb44b9068a5e4dba7220d1275b5745c4de4b1cb8e91171f04d33f295e13e2e36a7119b9379abb60963b8bc121b57bab247c59ad466c306a956f0484b9272a3dae369772c837f171ff23931cdf6d665fc4a3d9a1c5da5cf4156a4dab8db75a508b) (k 5 8 3 5 14 0x15954a9ec9b6f8adbbfed6d330a3baa6689da62fd4f98adb1debb455a55be6eba67ea7cda99cdcbee77a66facd56a4c8fee93e05361af782cd6b5ea9d62bd71b93ccdf55c4c39c30415fb80aff691fc28b4a58ce18a54b91fc29096acb2f554b5e576cf7215c12c7bae12e9e66596198ef7257b2cbdeb5b538e73964f115eeafb9787389abdcc96de8cef30cde8ce2ecb15a55ff2d7dbfc2bcdb4dfd994d6a7b3c857f0523a5357b5bd6e9ae7eb27ed2e3a95d31c70b122192bdcd67cd79a256f4dbedd6f7ac126b5d925872ab253ee3951aa7b8a582541ed53d4773d1c5910b93582a95374a7b75211783))) (k 5 7 4 4 13 0x2e45bbcc248e7fd923519e473fcddc9d2d6eec2c6e5322e6f6cc1d2829c5182d1ef41c21a6dc197e140d16a41c29a9769dda2ef277668a1e8f1e0e5a98a9172145c3489b8ccf2b5566fe923d9f395aa0bba25421ccb8600211366a1c16a1ccb460b479dded4dc7093e6ecdab))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x2000000021000400000000000000000000000, 0x200000000000000000008208209e400080000000000000000000000) :=
  (s 131 (s 79 (k 5 9 3 5 15 0x2721cbae4c12f6257ef49ba5bb3fdba7d0468b41e3607217def477f8c73a0d2dd990ec1688d0e51fa9d3e96837222cddcea5e66ffec1e6d5e41c7b9cca0c0b766d4f11a1cdf71a66efb4cf4555b8c12378282c960b55b8ec61b64989417fb55a2be6e049e179351f3f2d2af5026f543d48f326789abd93e7127b92a4a65cf7324e74da45bb334ed70601c89cf648c11be5f52d5c16e3199acf4bd1b250a481855df2615968c2e6835a693586e65dbfd7c509c66e3bfefb7bdf9d373f7f129374d5ee3ba77bd9be889418a5d285c9a2adb6c13ef7aaad079929b7bff055c9117058cd5a55e44c9abc8a15dbdf0c9f6488a2af7ad934dd935590f197361b57fdec35eb51b1351855d3721e31e6794395066c9716c3439dd0890b57a53d1de5176745fa8cdaadd5dbc168c09c8fd6ed74639eca168b2cb9c0986fd7a5a37c88d1e659d3c3887faa2dd40fa30543c12338270b870625f79a2d0e6464d1fbf4b4e04cd68708a6a0bc7b97ac4b) (s 87 (k 5 9 3 5 16 0xd46a12874e213b4cd60f891911af64073b509f27ef0a21fa89aca6f822f06b9d381e7215359150ed25c8e1a493e5ce2c93a55fefd53a0ac299a60e141afa3a524d5de8b22917bd21b4dd888232d50f7bbfae1aefd9146f1f659a90cd69b957f9243e242f9365b8856fde1fde2ecb3acd6c370324c1d72e5cebeb0266b6bc798d92735bd74389a3df1e05e3dd721d59e3cfaf3399e2ecf053a7ac0935a8de3dd275d80268f3339819178392f46c969e4e45742e6a5101cd76404d5eeed40e45e3f5b7bf0274379a09141335f1b93b59abcd973a00fd7d7077bb7cbe47b73519a6e430704cc815be456c5f5b4eb327d614bb408e86b74f7c428d642b5a98550e9456fd614e4debaad103cd79c56d5e4209de60645f7835790a1ba31c91e07ca64c2b3592ecd56f5dad16fc5f27ba270488809bb3) (k 5 9 4 5 18 0x6248f99066d306ab4c9458599c1c2a2d51e1d99ce673430a6c8118cab427db5abf6d56666a99805e0dc8295ca80af2582cf78aaae87790503d539cd1f12a7e2c1f33b661624d15f307e668ab341a4702e732b44474a20fd303c2e15dad4f738c9743bc800af837272d93efbb7dc0615fc19c126f57d178589313ee77e495f4335ae1c98a6b6a1c7f63e0a6436c81698d1853d338510d99c2a1c2bbed1fc874e2932af0684d4b05b9dc8999240b55833669d1868342fc2e79db6af928aeaa64cf24df542bae20d1da3cceb51c642ff51ae14a32220dc994dbdc440a45d2955c958d626e3ed025576953c97437dbc910ca5e4aa946e4e46b4c156bb975ca2cdef767b6af2a03d164b1635de5f6d77db855c0f29a0d4aea0e9ea749933e5ba96e6b5d06a1726e35a73b1a75c9bcaaadcaf896a655a6daac0b45a8b606cde87a499e176b48e94d39e68a6a4b29b558d6832da95d4137c2ea960db335faa166b5b9b5c19558ad8094872cd1f061ea392dc6456b57917506a3cea115ae373501d57244cd33b903f46458dca6ea64be2f0723b1d8d0be4173d3878936cb803b2401576b55a57bce1ea3b1ea58f85a08a4f7cbe546a555d2832964b79b67c89aef23cd3385a32e1158f0625e6d92439d74eb45a80898e54b3276dbcd77f4b8064920de9971d0dbdc25893c4898e37a3545202f736dc4bb1d8d26eeb7efbce539bf97468372264b9ba68bb155f7bb440fd6fcad4e46e29713791a719158e450d69bb3))) (s 119 (k 5 9 3 5 17 0x51a07ce6cfbcea532d8e76c0bd8f8b4d9a7b8c874be294866304ad12980ed4b20799f52c3f5a95ece6cccad3718572a8783b157342ed384921f2009d09886ad63220d98774c94598e326cccd9d787dc7305e0623d9ac0c2162b25d0698d8b82e2cd303600d2d6a5055cfb247818933adeaa80d814e02d2b3a482cb36362d730485bd72b2abc6ac1629a90691e060d4bf1ba7a23521b034a41a0dc390d06a8ec68c0e3d10dac4818566cc15cbd805c3a0d69ddf47f05fc5190bf89ab55e3c94c0575cc1c16e392cf24dca9870468d91bf8b9c88d32133721967ce72672a11ec0a33aec5f5c9c8d3752a75b48e8c1015e25843878e6bc31a0c86ce68ec4e16b5e643ee639cc52930973e0c86c40a11f31a0acd9c2b73d40fbbda6639e1c162edc73af3aee85e608e3590d0255b4189a2f5f0e15c0d4ba1bc55c21b1de369376189a1d248fa362b29d8d66374e73cb8f30f5dca9ad7d9e3f1b3d1ddabfa8d6158ad305429b94d3b86dba653dee177e3d96dd70acf998d16fc502f71e0d55e8947b92e8c2b6ad3303ef5ae0b2542025a766a17838ca1c99a646f10734a7719101598fd54e4472f435a76b0e57c5e990c6f1fe90dc9cfb6099336c90c2e2298544a4261e2d4e07eaaa43057bd2b066a0674059270fba7b736222948395f5c2d688e962a0cd3732a59edd6e3644c5506b732a0afab732a59efd48f85b51b8fd78f9e5e6b9eaa9e993c89b79abb696436c8f0471936fd34b3f044a5acc714b3eacdfa124798e679b73bcc62cab885bed404dcb84b75f1e0d1134b859e75c6a67cc55a8cb42bb5363538bc2eb9e1394e127cf0705d8cab) (s 123 (s 126 (k 5 8 3 5 16 0x156af89a075615e2b4cf55bb3350a2d2afb1cf38cdc2754d1924578a6fb9d05305f9e26b5efc2a755d3307b2bcc9488accaf54e116698ec3a5404ce6953aad39bed5eefcc2e0a8c5a577d8927b18a75ecfa820ac755826a8b4eaecb74f6a113b0ecfc773d923100fc2e9b3c62b7e9b7bf2ab9231cad57353639eb47660321b2d003356f19a6cf56e2e5bd4954ca855c940e76adf8fdbfc53bd9a0b93b266c34291b98d5bd769b3aa6542ae26ab154099a56fd1c59524b62db680c5a44b1a336073) (k 5 9 4 5 16 0xf96246e9962d4e1e24c00acd3c5b1cc6ed77190ebbb65a5006ab51be3348a4dca72d61dd935cd8bc70968e7b2dc3e078b1e8f315d82b6db035496f98e628b19ba3ae603766d96cfd781e9d06ba7e1f549fd380c3c4d1f69daee14cc6435cf1f25fd35ce231b1725fcdb5bafd532a1a74eb4c5f3fd68c25641553a667b7d699b102c0aa2d007c92a7d993d3bf66abd3389b043211603b355e28c5f176b1369954df254c39d9683406a8c0fd3752c40a755c1964d33a7956b3e9cd327833e9850181e13c4eadd253301b0752613aafe32194d23d8852fb449d2d8a76e24a6723418544e683418c364eb554d8becc1764f52ecb2f8411a445e06d62e05941553857b8cd62c1990c0994d3c9b16979b107701b6b79bb55e3130981331a6354e6362b5add62f3660331a237e991d935ceaebca66c505e34677374f758bcc99b7474f322d73936e8ad6cb70f2b04ba53934cf92534d9a736220b4e12ceb08a107dab0ae54ebb79943c2a5c6df5a2371b8f3d2ed215b570b81da6e4ccd9ea85775e2bdf813322d72598cab99b243650d0078da9c3aca6913e9bb5d66b966361ad7892989c2a75b64961b6bb978c83b85ec355706117a4b081b55ec980cf6a7789b5df0635f4cca998d4d57f19074fbd57c0ed12abad0063b69ba70a981186f8f1698c99957334922452cc9b3ccb56e3c0eccd43e17d721b0c0f1b76bb0d826d7cda7cd865475c2ec05a4579868d5de76c3ff48abbd9e44bddfc9bf4d65a0373f68ecebbbf78d0c9aba278fd1dab4ed3ad5bf08893b5ab139aedf4a0d96a026e8d3a4d100c2990ca8c61973f24c61b58f9b418e312fc97e74cf52671dad7b8d39953ecb5e25d5225daf4e67ca4fd7218130aeab)) (s 107 (k 5 9 3 5 16 0x2a77831c869c181ec4ab2a04c47dd8615ae486e0d96e029a1432357a5aa856e3f4b13b3b3ea9ec3a99303ed6aba133315b3a0d1bafd7f18732e6cd8699781a0427933b5d2d6bc54f5ab201e6c0a705a9d4b73ecb0ef7a8dca8e36acab99bd9d2db80782f250fd42663344b6e19d801e15f66b263acb73e4f8a1aae0fa6e1fabd0a7590ae41b2a6af4f35bb5c19b4a9c2d869568c4fb337688365414eb2d7c14130adc72aaad7e0826e4f35324249a5db8070230c32fc39a07af249b8da600b74883fb7b56630ac9367e48118f968534b550acab3e61b566c71859723584930db24dad76ad3556be3981dd9b24d49b5b00db594173d6af063a7e06dc6e1293fa6dcc36c9086e30db2443c3a7c2a4c9324fe9c2a49241302eb27ddc74d72c2fc2668e17d65a9a0c4b0e755d2f15710f55a23b0e9843d2609fcd72fc72f2bf0c709b1aa09c615d56f373355df9f5ef8c3abec6d3a755df8c76e096cb569c26c71e6568436f7a0cdc6d5b6d7243eddfbd2d0c72d5f17490ae0b2ac8b458f42e5b84b4120a4051a7df94f874e015029a59655b9d7d39b2d429dac0c2b2adb28c11a0422d59d9ecab3a4c1722c464ac10b01b25c551863606c362f8bc5a47b11aab335c2df3633582dd95cfb35c13c0d2ae0bc0d367738f327d913b10515013c58e57d7156b1614cc67b6b263aae4b) (s 99 (k 5 9 4 5 18 0x41d1e2cdd1cd117f0f780b4fad63d0bbcede76bb68c4bc148b9d1cdaa1172e3730a11a05e08bbb3566bb7dbf25fba01261b16e0e6ab7e5a6f64c7b861a16f5fcda541992001eb970c46ced42980cab2ced2d50b85c3a854a881baa53c529090cc6c0dc68a17b1caa1c1b1603667d35298e6981e214d72437abc04ad46a52f3d1a2636066cc557ba101365bb798c7fb2aecf67b3502ad012d86c5da4d6af330c350b45d82341b27f6f8762d59c9643408c4ac0bd5335f25bba0d43852468564373b100d768adc276ae3c6bb4c70a04debc4da5bb8161b64eddce8acc8ba4d22ec5a2c7b39d5adb39d316ac7678961a4cfbe79b581177c4d9d16af46830e7559ed2be36b70478fd6be7305b8e55aaaf7ad5347ae787d65ba5b6566bb30e6b348bc125143d662af666d78fb72cc17b7d235329db35abe5b93f79becce8579171ca8c99aad5e54eceb8acec6e055b25c0c8b) (s 95 (k 5 9 3 5 17 0x4253579a64cfd34ce0461856aac0ab29ad7c829ad4d57067dd66951076e443532f09b1854f08183e6bcd5803609f4021f759b05c860587315b57877e23ef99abca887871bedd3dce1cabe06b50e6fd32c8532ac0b85c39f762953eea3769b4e3d1e25ebdae974b39221f382750af0bb52bcb3a7dd8aab327f4ed786e06cd3ecc2017f1397e18603abed9eaeec9cc3538b4db8a340260c2b3ee43529c78ae7070e7dd6691dc7c5af3e9a7de09aba28ad918cfbe0f8f21b179013856ace4b39a57d6654320c0aeafe5a559f305bb9b2327f5dc808e305a534afe2e0bf0c322c531422ec9da4601ee08673703e5f844e95299574b25aa4839d59d3689a3d03b57b055aed22e0421816ece46812cde29385362d1487ad4c5bdfc8df8acd66965fb956400b9dac7ccc9ee4bcdc74b5f8c72bc8b82debb4a215da98d71f177fd89b7f899fb0af9cad30cfbaa7898b85a2b3fa0d6268bb37180c12bd89e6a3248838deb9cc911703) (k 5 9 4 5 19 0x7650a6fabfa6c97eabdd8856d97bca1675957b9318a91e9b48855868e4be2fa6c9f5cca6b086b8b5d0461848f5b699d5675cab7bb18bfacd683e5ab0aed9f247bd0ecad639d10c7286eb4abeb7f22d755a29525b5304b1e088a9b4aba12d644a35a81555b0d92fd99adabf426dbdd85f6f99d3c1bd60342803599b256f853ee14eab9a61af5b0d03cd15ee9850a6e976755fb381a1dd92f379254d86a332ae1449692928ccc068a17d732390126b6491d6f22fd92ac54aba30af20ecdebc1f2546a56079a748715215c48f9d57eba414cced9da55bf652b01bc9b3dbf0128cc0734579e508fbe235dd8c403a5fbf0e034cefc6a6f5d5705dab8e2aca1e44d3dceece96d9f44f04fe965cabc556b1d8b4a14d89ba19905fe954c16bf32ac0643db65d6b24cd307ce0691007334327cc040d31b00ade6cd2ad120bbf0187ccabe9b65dccd53a2649d1f5cc981b3eeab6499ba355a2f2482643058f85a3ebe25819362c39d57f3626b160b54e97bf72afb297cad31aa952ab2a21bd76302f9543157703bb19367d5703cd157ca3ff85ae7130c8813b4dddd85431d4487af25788280729a729581248e393fd50f350a496054b47fe0344806a3361b1655c1703)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x21002400000000000000000000000, 0x200000000000000000208208209e400080000000000000000000000) :=
  (s 130 (s 131 (k 5 9 2 5 16 0xc56bf85176572e93689434e6cba4f150e3fdcaee4f1a3b935489a9193063923d8f1beee73a4cd29d47a2ff59add3d111eeb436a6439ab1ac56c5e021b5b04dc6d09306e764ddadc51cb9c3a50fdcb71b26ebe4fabd2ddbef76bb6fbb8e87cb48f75973b276fbdfd53bbc5cdab91a2d45b43a2feae4e93a7c570602922ed4e4517cd06636293c11ab34b9cd4937ac962b83166bde1c726a0abc709652e78c06bb4bbaf0af43dedb19935a74b55275c04d5281ef9a0d26e9e89f6cd79b4188701c1359a45c7317c50ebf5739537ad26a1c15c720c9ba632dde6b02605e67b6e882f7b4c9d8d2688d826646acf9e2e885e184c974f45414325efc27990ef99aeffd771b6acd6fdfe1ea8f24cf6fdfc2094af5f821a4d1dcb4fbf8350ae97c6727bee817327de7cc0bd9a9c7bd66e6fdefccd8fee3117e32e78bf7f9c0705ba6d3c1eb4af9a76ac87ba482ed243db0d40432513e27435696209a9470943f66b09a3e0332ac4b) (k 5 9 3 5 17 0x33d453e36db3044fecc56c6e7abe89f698bd9bb78642b64e96e75e60af788876ab245896f35f2c3bbe877bdaa97adb986d61a960b05e08dd440964da2e1b64824e5873bdae4f5ed70bde01d6481dd157803c2e46896a37189374aab0ca8382af7f2d2ee617925871c64a61960b49df1cfb7aa85e1c5e645ad3bc8873c264f6df6b0caf76cc8d71ed74979a9cbbd77d91c37794f7a6e3127ac06893df25893e5e3f2d71b0159251ecef3b3512bdede1cd79ddf5ef7488e4b07058a8abd7241c5a6acc9219c1d25cff66e7bda65c2833a5af33e643712a4a1c78902156cba782e57e2dc5a202be0a334f00a52c066925b4e92a86929dcae16746395618572b60d2ab83d2e1235d31856559f3b4951548b9d62dfae784ccc6d57c5526e04b99d5225df9a970bcdb1cfcd5823b4a8deb02d968ed23ec7aa465d5cf8b5b0c06e6f5b9a8d36674c12acd16dde29a7ce152c0badb8ca17b536f12ef6a59ed73cf9fa680f24bc51e4d28f47abe4d8a5ea692c14bf5a0a3ea653483a0799dcb3e655e9769be2f74e49146df138bdc76a9fd442dcb94d49bbfd931ce1ea373d240091cf490074eb3a5ed369d260b7cc79d10166b5cf24cc6392253cf6ed6aa447ce6852e00947ab75548f980e48c3f55390ed23ddeba9fe9519ad73f6b56615da71559907cf8b0df7cf099a4d9efd9dbfa9a586d1eea9fbd6b8ad542b8da75a978ae7aeeadf05a5e8e8d1356725c2d26fa4a37ac6b)) (s 124 (k 5 8 3 5 15 0x5da3795e4df85715237d96b91bd58236b9af3155eeb5d594a55f3241eb4f9bfc94d7cd56a7313b6705916bc12170322f26f1c29ce44b45cd921f49d3c290fb2718d735c2b9cc7e4ae762c2e0e6370f0ad21ae8bb51bc9559fac0f26c77b485fdc9da4c2b71bed4cf3de08e95479c0cab5c985c90c438c2b45a05f095bbe589c6d17058a39a71c61b589c15703e186d8ef693bd72858d63360ec5cad739522f0e56856ca1584c950acb566f59b3c5b0443992cfb483335b0359a55010f3dac4f48404e6b6582a2fcb) (s 136 (s 131 (k 5 7 3 5 13 0x1f6e3c3b94df174b42e9225336a9e1f68f9442c09ea466d37021d0d60236d52bb4d7ca434e9dff6cbbfecd600b9f8e92379f3953855d13e2b4fdc8268790d5a7659a971af1212e969cb8258f019da44645fad5759a77faa0fea09c2ab54c1864ebbab446a9f8fd607336c9bb91e04c0b) (s 123 (k 5 9 4 5 19 0x356b8496ef897a5069b3fc228fedb3e4026179995b67f8266495efa59964926fa4a3ea6db6b99f1866a7467a80ef5c82cf69ed5e629aaec3c6ace06b1e184cbf3e9769df3b11eb6ad6b353da3cdafd5aa4a1af5e619b5aa71263350a2b8dae7d91f750d5b0c122bf41718d47984c16c56acc8bd573c7be82aeab7bbaadd18edc2ebc63ad603353afa9b1da5156da7f270f70dab590fc7035436406ea95c72a373ecac982f8ceba5aa1ef22789a3e254fae127e9cf3e63ce56b0d3eb8e78316b318274f5bf401302d32991cb56a5a36555e92e5a8e6b3ca3f5925a98cd0af3385ca3fe34babe866e3ef9f67a58cd0afa980dd3c2a936993b50568a75c51d32207ee9e14acd46a2e5a100758e6e301b71a3bc0d4bccb5529d35304f5264e01134bb1aa5d0f45cf0618c9406159f3750be36c03ad4f4c803bc724515ad649d2b1c0d939932679926e14c59b3) (k 5 9 3 5 17 0x6cb1e3358f84aad5bcb90589159f8d73043b63ba512b1d4b10e3623662ba42b5871cb3a5eacb6e9712ffbf08a3c75ddb7fc712f52d3f0b8edb1fb8d3d2f72d41cd1191315ec937ec9377e644e26a883f8ceb252e52db6f9d082ceb336604c0bd493745a15c2bc808de269de859b771f2adf0c170aa35c92b366c5df752f11671262eb7b988c1a5194eba5b65e9609a94982c1352537da25ceb2e7aad50bc149ba782372a5130c952c99a448758aa53d1e27127cc36a37724ad949862969d6e4a5c0d0cb0d96a988ce6af336605b2a50769d607ad301c0db0c46dd690743c570b8ac3675a69764d96af345cf53d478d95ea001302e6b0491fc5702529a98305d5f6938305cf6a67cf57e6b714bccd9f32670aff69dec1cf326967cc66993bbb2df3d2b0f4b73d2b0cd52ced4a3ae066ce1b7dbaf2a9864c977b11c2e935f0404c0b957a1f057ae72be9f336659d2bd0923d82d23d67b81ae296a97b314d9ed548f78355abce0b5674b5f87b7d9b1f32d421e6896696a6e3d534d730ca5639ca28c401624de6990e5470b6b9bcd73d2b03db33555cb2e583179bed32a54ad457159ea910a694dc0d9263ac4684b4c8b))) (k 5 9 4 5 17 0x5c9b75a1a7e9cf2aeeb6cec44dd0b89a8795013673621f9ddb3913d2e56f0dc605a2adeb401b09d105ad3ceacdc5a757369f1e76b2dcd51b824c7f5f8d156f12655282d552f15bb5d8da84153959eea05682e172b3cec60b2a4cc32979882ee1a9ad36a8a2260b04d404c0b1da9352f2c9130231dc7c363b91701bacd2f26290802f52978978e2b329ae7819b37ae1572eb7b985e8846d35ca160c36ee385786dd68c580c1287fa80fa6a31726dc066399a53b6f529be153ccbc66b04b473d06ad73edb2dec3800301aa0d2b7937dad8b0e70340f9a43fd20362503c02073d2099acd26cd0f62d2dc7bb518496380c15e6c45caf703a12d713466d1679d1a300bd5a87873fbb24c60350f00c37a493c75cc12a2b9a00f0da6755b2de38a3c6ab58b05b3ee6b1301ad69973dc8a780d53c999b37ac6ba4acd2aed92260b5ce3cf43d719d3a160b74a0095276f64d96e94ef8ff819731cbde05f8d56855501807a2fcb))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x400021000400000000000000000000000, 0x200000000000000000208208209e402080000000000000000000000) :=
  (s 85 (k 5 9 3 5 18 0x103538c4334a6d5f609cb0615e7cc54fb9108013ab2cea2f0c0885618b61c0d3da747e133e0578cd43810c86715a25659f71ee891f7b0c594dd2e4334a8c39d260b4847627aed39962e237e99f72218c56891f7b2ed3ab04c86eb40bd8518773da4c55a08cea0e67dcabb499f6f34a8deb8e6335aab307b2877b1aabdfd90e71cd9843a1a220f39b8f53116362e86edf543380f68b906c6a64e06be96c16559f3618160b6b31cc564b0fb358b7be46e56541c3672b538f7cad4e197d9e20a72b95e1a8eefa9cdaf61df1bdecb945588d14e3df25c16acc66af2efb6ff6c8015dba429c11ab9e1dcf9b0d46c1ec730e7f80ee1936ee48ef0b4dbd930e4f04f5ed7088cf6e8dd23ef04c75e1562af591609aae1b5862a73699b5953ac98def7513e4b5672abb6db4110789d187705007b4f995781d22e0495a0c4c94092462e63aca91537adf6981596fc4322a6f7eacb750e96ca0efb60a2ffd3e849edba7dd441625a4c39ccdc8ff658b91229d6c7665c90ab6181624c1716c7edc4a76fd72000210eb2db5299cd40140210e39e4ddbc66c96a139c26433d51aa8102d33b9e14619f30499757638975533ce98ef363bb03a67cc92d4c7ea4e6ac2672a57f21f9ad2674b519d4d4f0a97c32aef24922e74a384f9e566344be6d56f4cd969d76269721b918d2aac81eac33a52c774cbc99fef04913021910cc8c37db090c0b6f91aa38e6a959b24a159a737ac6b) (s 79 (s 117 (k 5 8 3 5 13 0x79a9dcaf31d7be50fc5fbcc62b40617a2d0e6aa15df304dcb4be4b77d1bb5a737194d06f1dd5539542ae56e519df98248f7db29ffbf41b3cc9b7a09cdc635c2954cdaef8959e1cdd5b987d3ab1db2d73997ea619826a431e246ba90914d09b93f7e72d6e512099330499c2b2af150ed9d199039d5302e94554156cb41805b4cef04d285e24cc6817aa65dc8d980c11bfa9968d7a1b5452c0b203b4d87909b15a50482b05ae7b2d82673429e9655e518ff244d144892a5bed32fa0af72a06cc481cd866b5981b726d17aaa7b33fadf24c722a486ca6ce96db821ed22525f28e089199d53051a2fb688d5270786d4a2976dfa1b0d070d2da189e2bfb6b93fcc77a5b4b71989e2ae09bac9ec095f3d1dedb399331b8a0ccc6edf1cc469328f4554c66db7cc998fcb) (s 131 (k 5 9 4 5 15 0x297f6913124391bed4a2974a3527126535cbc2457709c671b4c7ee4fbc2a46536bb22c9f1a93327de6b8dc76e0e7aa18568382e964e25c8b0523fbd0708e25c66ce0ad334d8e04d3364ad149b99138cd9dd345d98b4c86a9a061491b6f7e2366b4439a0ca6d17649574dc8b82d55d20c30aa45ed633d82624ea98ed1db231da4017d2e4cc71a639bcd2ae46a4d3209d2878b7a9aa7172a6e37f7f0a3b3149a0c36d336a4e25e339c521920b22d112d878a87720df8953e1ed471e4d2229eed6fb646b5343b8c16deecbce9a978bf787f68e44f5c13121dccda388da38f0cea4f1559ed616378936da04149af10d7175928644d2944c568aa9712641c9faa1cc8ccd929434d7622655b6da38f146b4f154f11ae4ee7a2bbb49ab9395a6ef7c107bd12978cfd7ef0e787aa3d15d3ddaf5e3177de4ddf004b27e4a3cad7251683f4dd7ca5228dc21d349ba7a24191799e21af9f2b24be7c6f464facb9c175903cd02d163cd0f425a73) (s 135 (k 5 7 2 5 9 0x12735ef04873aa759528cbd58edd2dcc19a2bf94ab911ebaa633669e98694ed267057afc6b9f0f7a953a98730499d78f7e2251de16cd15289873aa74aa2b2a54ae4e96e24ccd3ec928da8e39b318643) (k 5 9 4 5 17 0x5a2a44e1c0942239d798aa9d8e6346698c4699def0e2738dac5c153b7361a4d6ef6923a88e60b77f4e6bcdc62a6b72f51bed51b5916b4c169ad35bb591314c728ef91e7a2793464e4d02af2246e022cc193eb95c50a08e48abd648250c7790a6832fe6c730025d223a66759ac130ad66e378eee9aa779e1a53b048ee15d1cc87b834e7959ad33c95d369b6939905187382d546b829d64b4cfad52275044c38b4d59f6d63c707ba9ea015ef2260973a1025cf63b74d33acf2d19faf14f82b1db0dd354d29fe42a0f220e599e982eafa4df838b1a8c26da770987335598534e7e905accfd3ab649e566b4eb9aa7189b8e17e057021b0891de5682a34e66304b977daa37ac8635b6d657a8ee63beef9c2afbbe735b27b6d51f0e46837201598d17aba053a9156c386bba29fa18c28a7bb555f17ac384a7f81399537ae1468ab0db55d39b7873566c9527536f29bec5e60a7b64b33bd125681cd39ba4af5db299e8b40e71cfab09bc709ae5d43d72354e5586dd20af59a63724704c37a2a44645e4d8cb70d84ce32f9c7d98ed964e142e0082b604d74933d20e152d372b3c6498ff1f6dcea6a355f2ea31beaa831dc6d9ee137eb06133dad9263f52d76c64c76f4d16b31bbab0921dc26b93d602ef60b4af54b77565a6ff6dd09977b52c668777ae480c18ccc2dad76a30008dd68f6986b4e66b271582ef6a907945079afde2fa4795bfdbc465bc315a6a65856cb499b13b4a06e60a45baa9c8f0a6c371893)))) (s 73 (k 5 9 3 5 19 0x4d23c9e8912d34929637e8d83c6b6bc5bd7bf709bb5893bc89774ba4cfe5d06c9751ad3dad8b648973e60904a1e0ab2077ab1d825b9a53557bf57ab87321acd33edec5bcda2d3f321ccab326352b39287782cf98160923f1dd207b7745c3a021fe643175952bee7cec68de4c91b5076db8da14d15eb8db15c878d18270582436c1ea5b5b1093f2c57c9d3471bff9eb5dd28079a2c66c6e639a253c6f078e0453c5114c1130e2d3156ef44e7ea366eb5efd0e9c1a875a241f8b195086e953cd3b58de8b6c7edc367a350e2142d34a7891e4f7dae98aeb2d4dc69b694860586d0dba5c878fdf17b5299f971b48b82d06ede220ad327865c75046b36396dc46d8f6b366082a3dbfd6a3476628c468ae10496b4cd7ef83e2f93e9741e5b160974c970a69e1ed65374b8a54f145afd4c1233506837298cd91a93f2ce69a80c38f5f40203d5dd5ef7e6734ce0ce9a670615ef42937a5b6c36f4dd26cc218162b2764bf34cad3a9b1719b3a00db05bd1b94c22c49925368770da647cfde14fd6e821f787009f96290bf286b82ed21c0a52858a9e693d10624cf9b0df3ecd5be78258e9579ba606b0d78ca634c10063734db8fb3822f381a47f067dafab1583d8b127eaa715ea22d15fadef9adad8b51af7edebc71ad3a565652bd930878fdca63b83da15f12833218dea4b1da099f48cc6390c19b59e72a96c67cc6bb5ae06fca3e59d468f7c7bbf5f052f34b34c98ad219992626d1b6d8137cd868a413348ad9aa1d2d86c56c537ac369a88e96d9e0924fc705c264f5d3992f9829de447ae1746d0c09f85a7e5a73) (s 67 (k 5 9 3 5 16 0x1648a682439a4e3623674bc7360269588d9df1799ed4446d7c5ead4e4952dc644dcc49aa426b8d4f8b6c65f7ce96df7793e41635cadbbc8bde44a5ba4af7023c3ec29d725c1f1912679323a64ba511ad3bc9b3bbec1e1cd59e37df0faae496e5eeece69e0a5acd56fc04bd522151f304c14bbe8326097cc1384913d675ced74a96258cc2f26aed8a310bb8f2598ad0ca941074d1efff24df3c4fc705f97c98555d20de21b10978c6d538ad51b4cd2844f12eb54053856664352c6ba5bcdd152797a289608282e9321a2ccc1f1b90d76fd7bcf6c1329b8bb29b64836499f9b4a8f7f96e911b1605d8c564a4faa8aa38a20e332469748563cd15cf43a5c4f57520d72414d4ba5020be8e3c53df2a4224ac7c9c5ee646ef6d1e49b24cb5189624c368a68fc952774c162f025638f46e8a1f7c5f23357be4838640264f01ef6a14f479625826486a36a304bcb22e0bccf9098fb457a83bb15b2cc8a3469e2cde800d478a05d06908a31a0d01c96b4f32794a3ad22705ab6c6237cc776649779e4e9ec9b2e1f886158a60b52cd99271b663f94f752629e7887042f1fe81e346352c49ded8bc2f8a32408643494daa57870c664cd9f29e54807990a18d140f0e6537688c8bcc9e78ad03a6d31857f5c1769458202ee354b1af2b3e6c3) (k 5 8 5 5 13 0xc5d2414b35aa782d12e36a9d01053c6be1b28ff42f0afacb626da1865c68578a75f26c76400b52e06d2b37a3da9b8da3f86cb47a6d664f38ab3eb2679c55934c9f06bc9d0d0624f144f2965f236fb5a25ca5bbd653990f06b50690d47cb48906359ad1fd595045d01bf15c62424ff6a9cc6f5341ba359c36be9b1c05f211a4dc998c58edc7e943518d1d44736610c0bb19e4d237b5daf4c524374cd0035b634a68b54e25c7b6e81f631278a2ad5e28492309b878feb19133c857d09903b3341ad359af956656535fb8eee0a59971ae756656a4d4e3988ddbe4b3397fb363f54cbda6d7d9e567ced9a6569de54f75b27a3dd54b0ac49a648b9e58bb19b3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x10021000400000000000000000000000, 0x200000000000000000208248209e402080000000000000000000000) :=
  (s 85 (k 5 9 4 5 15 0x56929a7cc6f9667165523666e2746dde12d43319140e2b4522e3d958f21d5c0d81b9c319140f072348ad4ef54a8c0be805e1d72d68ecb4ab50f5ab321bd92ad96a8cac5d86c5aaaad42d5845c0e0b81b6319bd951a34c15566bcc86aedcbd12af67b62f06e914d0d51c120472fe5e1d0cc6ab60bdad97e49958a80e19536533d728b65a3a73d5920ad2a605d04cbc542cc6ab68b61c0cb3acb43416792448af62627077e58d0998d61e9b087d73c78355ae1d058e4717f963fabf3c2c996ca8744ff32b05c37261340220c726c3fcfe6877ccc66357954c5be6c7bd769c4f8d7c10cdc7878e1e0809d0ce9a2acb244f8adecaf98cd6ef5d88ebb4f9b0e4609561f731a636870355b05993f2ab506a34b3f15c10e74b2ab864ce76bf982db285cc91594ed39e2ea59f8acc98fe584574319b23be66324e92308e7c6ca1e83b195625dce45f355c55b54d56df363ec3bc7a204e72632af529dcd303b3caf89b44c7304301a8c6b35a878df0df18b14b10dfcaacc8956c40d73a9d48318645da9a539a2992298635f0d5708aa37c0d62f09698299a752631bd8979c2bc22f4b2ac14d3a5aed62b22212cd4af11b7dc462a4588d02ec5c8d52cc05d12329ec5635f16d93621e8a67e118e6c35ac3ef874b5e7d378fc4c4d8b54af7d4d1ecb566f5893) (s 79 (k 5 9 3 5 18 0xb367a90af21a090dd287bf31ae06b2d126735486dcab567f923bd757ca3366b19b45f972356be2d1acd8478c9f37184d8a21cf897b64c7e75caff212645aa857e4dd0f86cdbbce5d243dac4ba0d33b70af75067744025d42f3c50f7a65a27f5e6b5dc739b3de8afd4d9ff0eaabcc859f481b371a136cdf7822bcebbf3d4d8e3a254bf31283151c4d21833ab1db69219b33db4598de86be55a389a81a24367eacca242fd4769b3a211bd2b381addd7825ed2acc26ede25c76af35618c26bf04bc1322e9493aa74615f659a4860b641da3d8b8a4f0e75943c319d74e80907a89acb28782a2f1825b7ecf4db7c43810cfd59d08bf2d39bae9113e1566972659aee95e35f941f9b569d83e50fa68aab75a3d707a83e0f39c95e044608acd918e66a565b70f020cf795399330719125a4564325c5be5c37060c21d2a2e0c1895a0d52b5d14af1ae33e589354897123e6ccd522abdf038c86b9d699e6d36113721bab49ba02bcc6431eed77c18673e635ccd5e6242b48c6578930a70b50b9900eaa35ca847554ad066a150584d3e745d2f552e0e26a516db274a032da63da1f3b7e95eb41266cc269b7c52f3cd33401782fcbe5b5df3ae6781b6595ed942c49916c3) (s 73 (k 5 9 3 5 15 0xf5068bc64685f599d8eafa0705f885d1f058d7235ce34691a3339a5a7591a3e3101014c9d792a9cc9d7a0e082989329a046ef8bb59e4869530a83d6935ae6096765071ff0382e8bf2c954fb10a549ad5495c6fc0a7c93a8a517eb44c5a131ca1e6754c1e24c669552d83cc7e5917199cf262b010fab15b23409c6509b1645bb44f45f3372f8be0a8782065b5731b56bc0dad4a0b8caf0aff0a4cdaa1c56336c2960de8e336719f2a38eddae5395d722b898b5dc683878b78f4b0774f9705cd669b50dae383c2f9705d17e9e3a1e32b4e46a1f16c0719f20b0a6b342bb30af428ca1fcbe4b30af7e783d2cfc1eb49be898b426451921b17e00da35c0eb205d08694bdf9b365549b10c6f5ba58bbf795fa0219de803a47fcaf2ba9381b176991b01bbb1116d08a18e0b45881303c188d33c56e3223671ce369520eb90276350b83e320b05c842e3e950ed4ec78f032654a50b8d2978893451aea3328342cab1b332dad9238de833e2237a110f6394e6f5c6c50782e8b650db75fcfcc8d7c72daa73260d06a34cf53c542a9d06b4db379a154ba0f29e79f20b058a414ae90afb4149a0fcf12614fa6812023036a1172b4719a58bc19cd51b23855cf1604e491deb49c2bdf64c4dc705ce402116d6231c566357824cd98268f43c0f8d89cfa4ce8ce0bf2d73079b35583e06d9e042aed30742c49916c3) (s 67 (k 5 9 4 5 19 0x5285ebbb247a56f01b22a17b7371f663b95284af2e0b31a17953ca0f12ca6c70a8f2a35a663652633a10e9bd79d049f053c481fbc7cf38f471a2d31a0489670a7656ca5b5ebf5573c4df7f3d0985e50cf44b3208b1b33fcacd23831bbaf188498cd81829910f9435c66b8672bd0a0e53d62dd2cc5054e342614c76f1d6b8ac1caa0b19be5da60f2bfc959916b9664720923508535599a60655e24969884c8a0e5345275c35663358bf9acceacc609422b05518c4c9780518dc66cd1b5b74e3a730541d8f6d729dade9b235260adc71ced3e70584d5af4368fe5058978bc7bcde3dc6256395a674a42f690da338989c1dbf9fa21d76c76833318d71921010f048a5b6ab96d1fda0d49f679b8fe82e025f962397ab3c9930bb1076a73fc9f31262f947faf433da953a2747e583d919d1f2623a655a16593cb73c5a74dc614cf32093a51523a94e0b476531c83ad4bb5a478cbe108dd2c14c99cd16d0e47520c15022a9e35f0caf556b897c36fbe1ee1b7dfa99372dae391a841220e40958d99ead202b42f3e70360699c4684acd16158860f9a718b9da836efea4c94af548567cfab4713438815c8b4ed129b203626e345af5e9647633660b63cf149d71e147dcd9f299ed255ce708858082f534c33e66cb2bd0849916c3) (k 5 7 4 5 13 0x173ec81a15c6bb620d3251727cfe48d6a5ca44be1eafe607abc0f204e3e5053cdb35a8d542b8d02906b4d06a17b9ed1c8f5ada185b37e59ad4739c29e51d45116d5a33341d8e26e365da6cbf928f94be6bb6e77899d0813a5c4bcb3e3105312609c6c78893561169b5696c7cc0c73bb44602d3eddabc8cf9c2d8ae1ea837d9db36581b168b14521264b97c8b19b3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x21000400000000000000000000000, 0x200000000000000000208249209e402080000000000000000000000) :=
  (s 136 (s 85 (s 123 (k 5 9 3 5 17 0x32d8ff89d507398ac48cb94634cf9cc76d8e07bb4ebc0aae8a72075694dd307c020fca891d305c821b2b2966c0a2b75227a3483e492024c1ecdf607745e1c172ac78909bf04199366d57421137cea488b36fb40b8ad95570714810847f9a422849d8741884226c3c565b19881f5332dd73b84d30e4f816dd3f0ac6649933c57a941f4d5da85c6df1a4db1fb70eb008b539e634a6c92daaa432dac3d2c89c3274563f531ce1f3bd811a1491b72d880e9893aee99df6e1ec70352dd70f04636d509927ab31c3c765fe15eec7a04c3ab84d319d099d0f17bb9d5a758eaac7eae4cc49bcdc2e0957abb1c4bc2dcf87a926ec5c8cc6b06531fa96244b912470554d97ab22e723fdb7d4463e965b6a85b4cfe0b344db3e89d4d86494e64cf57a8c7c3f4b876351aa826453de2c86eb68f6188c6d1f86d8c868355e3d16f7388c1d006a36533b128f15a4d339d0cfe105e822ae789911256d80b9e8c6acea66b9f546ca168c6e50ce9da88da49d7267957ced40a3998d4532e5d935630e469981a9f60fff530099df34e58ff21c75e2c039e0b6cb4222e26a6d2608621ead03e03137c81ed5aed809ced3b6485d3244c4becdc72c97395dfd28064066c3319f3) (s 119 (k 5 8 3 4 13 0x286e08ee995e72a15c4b8eab52f10c3c4d5723e57033e2b012951dc0f65acb6a9a7296b0d9693779a43a1c0ff2c13907c3e1f78f9555e26b0e0f43eadb35c8255b4383a1663a4f248eb962f07ab87cf10657d1521b54520b59a25929ac732bd1a42cf6230e0e034cc709bf10ad7345b95e1f1e1f5654d12e01d0b11e2ad4679cd9a5aad9e6fb50653c6d7c331469df46904bc430f0bead56cf036c733522e8329cad0c2c0b2512d18ee4a039a03d3849d3eb905f9516d17628e69c267033e763) (k 5 9 3 5 18 0xccd5f609cb061f71fec0d6a7034469f72260fd9bed4bec7d5964f8c5ba488334cf62d79baaf709b6304c7319b7cf153d43a44669e2e2b8504d5d8ece6d9ecfebc04c7334df36e694c17cfb331af4456315b15c522941aaa536acd9051cd9275fc391709a5441a2eb7c0ead5244a6db7237ed32e48a3d541a32c775d22e6cfb2008a0b61a572a6781014d8d51dec6ac92ce2b6cf046c8e78b67c39b0cf9230d2b0c8658773608d954d79bd62a440e597f13590fd6b89b499c5db7aa09abb73ec81caba9445db3f64364208fb3db560c31c22e5698cd99649be93e74f41eae8ca7aa4cd5d506c9b2218e118ea983357ce09d8cf98172b7d884594a36d023a0aa55718a2854e0bb53ae6cdebb3eaf0d69174cdd7fe8e79f3367f9c38af7596dea873587ecd92e7eb75e705916acc18bd1b981ced0e1621cd8a2b046b1654cc6e2e700b01cd416eaf5d7aad039f12996ab81e69b9c0d24dfe823ed61f001cade561bd6658176381865e6d9fe0e8bc65b03aa6eb91a96965cb32c3324d8607f658f0146a6bb2568a4df48f9b17c93af2342854c3295cc6866dba547e665ead19ef574a7e724d870eadfe1d362152a9816b90ce931e0196693a0cf4cfe3f13134ad8b7ae1e3acd61e4e18784170c8ccb65d251b2e86a4e08dd267b724e4ce93ccaef88938902d63933874b3e645893))) (s 79 (s 131 (k 5 8 2 5 15 0x24691e984b671da54ecbaeef5723548011874d76c7316fe60b4e65ccf6ba9d58c48950f671506e8c82c48e8c345b3a2c1754cb2ac23d91a519980628d82fe1863348f2729a7cea98f3baee9ea2cf895a415532e60590d9e2aced08da15812c196d2da345c4e71955ccdd85a1a44b21a8c950ba3106d91a4a78a3789324a65aba31070ba7a1353d5426a734cb0c4b3e6cce36a72f8873da694276596d1182d42c122475c16d8fc68b078cda1b3009cd6aa22c9144948f98e56ba7751825b2213bad322799d26c87eb1f9d13bad3d4ea4698723126434726310398266a05e09e139b6d1e36746c382c8b) (s 117 (k 5 8 3 5 15 0x12a75dc39e479ab571fda9c5fb53d9f5619b273c77e4fd25699c28337e4af378272ec98647cadeac498cd95a9c6aee7888222d599a5b2c1c74a85e2a9ec766f394ef85d88d5ec1b3ead0988d40234798cdb1a331a9ccca1e61f2e7a730c992a99d37cd92e32b336733708e7d971f4a03667898e553f2accebabb5f3c5d91cb218a85ca95df0520e598d8614c6b34a975f3447b2dda8cd584577d3db6712eadcb7cddfe66ab3376e7e278acb3af568de4463bee9cdc3ec9f1ef92a78922600268730db65e5303677e7ca4decb0e1d64966e6cd5b2b70f1d64594deacc754df3d9e3dcf23edb609853660319aa444edbae791fca54cebe483ecc66c73c553c4ad9a3041423d84d0bc81b331b0c0b) (k 5 9 4 5 16 0x2acde6b92070e4d2f341a14850aebcdc6fb52f93b1f86e1f56a53d5a44c12bcdc66cde6857e62815e0bd593917366f7ab3d55e59e65b1cb09ddd42ff56e6c771ab3068340f2b63ab51cab8561270f14219242bb85661c868578a695a0c269b7227c9b1a15ca9bde8505a1374f502bd4cdeac861952ec8051a53d4e224a4e26ecdb19d3ce5b51843eac02560b4c7eaf41c4506c66c266a5890da6c7ac3686d1e60c8a1b3ab21fabd00d0c9b2d29d531574a908b1d82af77be68860a8de554250147be82274b05a07ac326c39b0789317b1a301a56c302e46b57fc96428d4ec691ecd6f847b069ccb2c37da2a97d534da59e02ad4f598a8a62ee45effa75c428c99a732cb252faa62bd2cb5309aa7cad39af35a6136094a38fb5cf39af7832a832241396c34ac0bc5a9de394b5bb81699b3c712f619b322db6db76386ccd69b7f05441a8580cd6d297739a14d991cd06c25d79b9b30a331399adea5535e7d5a2e175e1b739ac70a6accd6965fb829d3b7e997f72551b8e39965d546bcc6fa15e094e1973a56c31045893c9a75c0ba89951f66d22bb53fd4e85451b8e9596a53121334507ab5d546d926625c8b7c901da9466f89d5a4dc8614d4bf50a1508908991ee8b330a5ded06d8e73d1825fd5cf4210fa9a8d86cb46694f7a9e2ced1e6a391ead8bec7727abc8c1ead638934ca5326777d5393066d3322ea9d2baab35da15cd8434a3ed36e5b48eccc29c941d4ccb24d9f540ba07a563307845cd3e4e8546cb67a98ed28ffe479da6cc614d469cf931dd12241273ea68c6b))) (s 151 (s 61 (k 5 9 2 5 18 0xc900692a213d5a35ecd7e75e435c6b5c488c95c3ebd0d6e17eaf66a1ee3b19ad53c04a5a6295025a133e1ad3e58d4efd4b3a909356b77aedab4f923d5b631a11eef982ad7651a29c4963a18d6cce86a177daa710b4e36b244998a311639ac16a319259dea384bcb2fcdeb1e7299af1d1d9df69823b250f0374e866256597af91806b4e96d12536752218d65939ac4def1eee34d235e8c499f00b81be7e654a76a0f870aa78cf64ba120f0685e06f1f8356f520eefbd7d531c21fee0fa9c052c6b11a97ced227a9a3caf5e3415a73d4b8d6998d73ab18b56a9e359f049853c7829e37c64e6dd75c3d772d2f02ec6293bfe846c5350e34146b05b6fb8ec624c8b11a74e7853a0166352f62ec52bcd4bc448ce844f56bf0e6b8ef3a97b1603348a42bd5b0701a12131da99fdae7d50898912b5222d3335acd71a65833db9591f0b8711b958a70f20c980cf99b3) (k 5 9 4 5 21 0x89af7a5fd9724657319a37e174679793d5e59eebdc2d709be5a33141374e76e53e1aa24635e33b426a0d4b71aa563426ccc76a52ab8ed33dcb46228d6e3469d3d4dd294a4e4e197bdc6243cd56e284d0189e65c660f127a7a302d96eb8f774ba9fd437c2c9741a65a121341eadb6d0aa7a82186da6637f548c768970414c950960699ce5d226448c76e94e777b4cd9c4bcba5a8489af58108e6b050b8d29e240aa7f90f7d005e39588d0a86755a65f9614e6b86f567cc15275f275daa5ea843f118e68fc7e570a2ed7384d7a11dd332c6685f75e97a894072352cb3640e0a78f8532663ebdd5178b15a1580cf99b335adc251bcd919227cb4dd3899ea66b6ef705a97ca69227aa2424f940a0bf2e96dffe383784df2c0b96dba078d5532a093518ed65bd58ed71e3677bec9d782d09aa349bd73272c0b4af8698e40e782500538c9921c49c2cf1cf30746cf5469cfe498e0b3e645a2ad7b6e89362f29b1cadb0c435c65962fc8488c94f529c7387a97610982a91c48b386d809452c4835b33d53a4a230685688c93395f6dbfcc52fd491b821ea911ef51be5a5624803cdd36507d9ccf1ad181643408197e2d2736351a653387baa08e6b2a10d43e3d799d69c116df2e422893c5b292daa3418d614ce681e8afceace6a139575f5b23e2d72f7c163ddb12b05bdfd4ccb2dbd50a5b7599a98e24c65bd6235cd28082c48a5cd1b3048deab41488f5d025e05a67cbb19b0126c2c8161b78f02f2e0be1aab6db3d32cc1e81b36fb0a78c8aaecb7237177a5b6edbae7a5605d0d1ac4991767daa11e87a5a15fcf7c8055ae5caf90031817058cd5223c12ccc2835ca72fc0a484fa8f9b93)) (k 5 9 4 5 16 0x3b6c52ad3c5bc966093f2b9bc91ac497fb94df3e1dbf6ff0d2431764d8d925cc86f94d6b90a705ca40e7c1ad64a46b86dceafb6752eaf6a83e4bdefb70ff670a756fcfd4287cd0994d0509b544a76374e9ea02683129d9fa994dea35b3a975341b5479bd4f49a0ecfbd462e0b5db30aa47f2f16977d083527eaf505fc88fc97bc0257230ca31c74a0779a33668780e8eb963b263979ba3b3c125719e4f96633e605b28de5973c0fb18908b4ca11d285dfbc832d3297a65ef9aea64ccb301f8a5ecd23933fbda54b719cd22cd9e66c2975fe70a48d6e11625c26a9097b0f982fcbfcd1f59679491734141ad56c46589e8f5e48d777b55b07ebc6899faf964346f6e6b4cd26905b3ae60b2e7d9d1f8e166b8c8534265b69406eb60cf10a514eac89f307d8260d66ced7c9187c31ab5f96d8c6b0daa7ae712e41aec684cd2b442f8b7dfcf94c16acb7ef5eb360b426b42e729563260b422d347e319a340b50a0f1af2cf8336154b427e26b74a12d782e5ae037a875552fab81aa5ec80342426ca85d0f943585365bee3b56ba9373d51a43e52d75661981ba7e2e295b8d70d8255742f2e0b22d7686d33c1d8909c0d31ae3620198d2097e28d0c844b06582d8a24d21a96b93e7d5ea448459b3c1a73)))) (k 5 8 4 5 15 0x85ca95ae68de152f42e15db05f5285ee6d8d86953340be2cf2e38b6ffe1379ca9685cd76bc9858eed5f4d61b8c87b1c43b1d560ebc6a5c9306763a4ce8c371c2c5ad3854a1f3af806b42fcaebcc7236fbe9d5606e33666b42fe067712a6c0bc87ae3e26e2f2c986b484c0643788d28aa581f27b758d64ee5e901f8b053e01f2b6180d08fa81dbcb499baa8c1ad30d1908ad72cabf4485d7365b696ac86a32ce6c34e0c7681d09ab4e6734122fffe6d30601d180b6290b0230dc6358ed43d8ca9553ec2334209ac7e50d32a100e84691af069cc15390d41a8d10b4f2ac28d100904e5304d0efbdce01dcf6f8070658c99f2e572e93aec17982ce9372ce8d00e8312b1e0d86134f8979e589a372ca170b4798dbe7964c709ae0ce94c92d4c18d6500c4fa41b8417020336afcb))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 127 (s 96 u0 (s 81 u1 (s 91 u2 (s 131 u3 (s 121 u4 (s 116 u5 u6)))))) (s 91 (s 117 u7 (s 130 u8 (s 123 u9 (s 95 (k 5 9 3 4 21 0x1491f2b1247c520c50dc2a2b9aeb3c01394262770aef4126b9bbdd52bd4e97cbdf9dada9cbac97731fe76f119135cb1ff9aa63e4ff71190e6884fccd771a4ddf8c36c9d0ab62d16e1c8e690a6ee73589956cb490a2642e16cad7bd3126ab5911913953ae917e2b31a4ccd2f5ccbfcd1d974b1190e19b8c074a0358ba5b5ce1d35cb105715da8cf4991c71893a5b6afc6eee7b19138573fe615ce24d13038adb6965ebe51d73498dc644e69bd68c2d81c5e290ae53f22c44d129d9c01a10b2296279deebb9dca700d086369b878518b46b9e73e40a6c42ddcbc0bcd0081c57a3429848c1c2bb8018930ac59e273385a25ce4c7a734c48b3a2dd62fc0e723dae5e2cc69c2ac9e00dd2f0e8b51bcd45624cad513e37a5a4cf1e9a90935ca7723e2a2c463c67aaf4ca71c56796a65292f4f28898a56b9a62b1791172c77da24119e53bc1c4917a9794c13ec5e1ad81e33462888b59ad110a96e32ac1464d0243103934c25c121e533cb170a11720271531a4752c0734e351b9423da81e6a2b64b179acee45889ad70cd7698d4ef67b522edc183497229e6710bcd5824f4699290383f33a1456420653d20221ba2d1cfe032f225e20c644e8859f56b9ea857238d4b0f0679fe44e8c74917d186321a004e49e3c1866344678b4ac42a566bb46998e071590f78ff5eadc64d1dc499cef4f1214e144e234c715c2d6686671672499a4d55e5a23c6629cbc99b8c69b16d9102df12c5b29779e5874ce15b2aa977326ab42799576eb85785aed8bed69939e3d381d26fbe90cefdd36d2479cf0ce2059f5624e8a4b) u10)))) (s 115 (s 82 u11 (s 96 u12 (s 81 u13 (s 87 u14 u15)))) (s 121 (s 87 u16 u17) (s 139 (s 95 u18 (s 79 u19 u20)) (s 133 (s 99 u21 u22) (s 145 u23 (s 97 u24 (s 130 u25 (s 124 u26 u27))))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
