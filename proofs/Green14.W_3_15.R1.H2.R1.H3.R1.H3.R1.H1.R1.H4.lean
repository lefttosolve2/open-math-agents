import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4`

Proves hypothesis `H4` of `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1` by extending to `218` sites with `217` set to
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


private def initR : Nat := 0x201000000000000000000000000000
private def initB : Nat := 0x20000000000000000000000001fe880080000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro r hp0 hp1 hp2 hp3 hp4 hp5 hnoRed hnoBlue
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
        i.val = 108 ∨ i.val = 117 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 117 (by decide)]
      exact hp1
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 117) ∨ i.val = 91 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3 | h4
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 91 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 103 (by decide)]
      exact hp4
    ·
      dsimp only at h3; subst h3
      rw [hc_ofNat 107 (by decide)]
      exact hp5
    ·
      dsimp only at h4; subst h4
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x77ad2c2730a62fafb336ab5735292ea4a82ba7a2aa53a5443965329d9833374b9ea0557f838c5c31793aa13d9f99a989389b3c4d9464a36162694049683e903b5966813f5e487a919c429a529686855d7c76466a7b508b975843458f95934f80475660545a888a8d9284874c78417d4e51828e4a
private def palNc0 : Nat := 0x352aa6b3b52e2f39a7aa44afa83a32a5a277ab2ba457a0983c9d335399373e9f9e7965a97f313d48693f6683a1893b94815538614049969ca34d917b649b42455d5262689a845895905e464b7c59764785608b504e8f418a7a5c6a978d437887804f5a8c56934c928e51887d82544a86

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
private theorem u0 : Impossible (0x10000201002800000000000000000000000, 0x20000000000000000000000001fe880080000000000000000000000) :=
  (s 134 (k 6 9 3 5 17 0x39bbc488e7922eb338232f17299699f1955c572b568db6a9d5f2b6aa1945811d6c1d89b66e3a2975dada9d55174348b5f73e0138719e086c415b47aca96b4e47c989bc24f0ccb90c93c5570b1361d96ea5c8ced18627636186723566c3648dc34b502986897d3dacd2cb48b78a5dc6b7032da4702633c9a2c1feb536b04ae686d79345903fa639f0c4c66c30ca578961256b8e614a90b259f4f26b57c4ff31adc0db3c7957606b3dadb6f374bea689604c672375cbfa082fd7d6dfa47b19b65b45824ae56c9d89ed3c552f8d0f0b5cd0f198d6bfca2dc6ca70970ca93e49d305c754bb8d127ccc36df6c3245f19b7dba3e6db2ebd6a4fd2606849dfec535b449d6d1e75b5c5f6f26f33b6da57899662786c45e40f1b3c26917d6be225a2547525a649052cfe278b4e7899afc7d0eab28e856136de2fc34a6210fd219e21c967cb9ad7830ca52debce499e5890a4d4aaac2893292cb14cb725a95ad665833dcb88caf085fec15d9a8de6f0ced3acd2f0cdf73e40c152fe065e2f5ef63b32fba820bb1b77d29d8b7cf19b66fbeb3919f3c7a322efad63b339992d7afd639da5c6b334dae37699166278f8db2c7e1826178723d4a0c4986646e77f1e128db3dc6e57636cf218ced2f790d1a8d22c97d560991ed30c897c1a964bc13bb66fb166d66d74bff28762643f545e045d627b4deb55bb5d895b489c3c1a9349b7c167b9dafc722ee17696af6461691912e06ba4c64d6a60cd9845b51a0c12e55d06ef5da628b4efb695a8d760e59bc1673048afc8b2d71cf179379da5f6cb7a0c5a116d2beda2b419b0e1c8e8623) (s 128 (k 6 8 3 5 15 0x644bab9726b8ad91d64ca884ce54b8fcfb2431433a1a89b59f0d9fa977ecc8f59b8c724ddc557a7b529b475afd6a0455bf6990ed60f92e26e85bc15a9936c0f8305e166305213348fc58503427ce8fa6cd1ab9d18e1b5998e70e936870588cc2b38579b434515b276635310dd936719d67a373a2deefc42795ae366b726d32668b5468adc66b9bdd8e73990df2f5e2b7af3e4b06da6cd6f12229335e50e07c9c7398a90d168779c0fe1663c57bc2c9d850d0b9523c492aa5d0a1a944dd62649026d936f61d4ad68b5db75885ce47c962e4189be2ad4ceb96f7d865b33daecb) (s 140 (k 6 7 3 5 13 0x3182e478cf1e416b1cade4b05f087303b2c430668b516f0d28978413c211fe48bb0721baf57b1b55adfc5da4148f03866ab6348804470552f25c1351a25cd3adcf6b553e6e370b11ab371ab9e1c90a4eb864cb29a0dd6b23828378292e099f3e69111752fa1e16635c81e275aadb5b52b7502c87f93da0de0b87b5b8d7502cf9a254a8f49b43c2c7371d8ccd36ae246cd548f25acdc7a3) (k 6 9 3 5 18 0x2e255bc508eb344ccbb3a756429cda5a6191143f4986210e07a3483b7dcc93f4b5169b796ddbc85aab742dbec9dd6fd6a988dd2e906eccb2f932abcc84331cfcd71a6de49d9e8a0de68acf6b2023a26ab466aad566616b1c9b7dbd7807d6787a35ce1706067596903cd2fce1e11b3daec6eb218bcecb351efee5899af0c866a47a92b7420e70375b44c5ecfc511d658f05c3b9b6d8b9ba56947c90495599683850b40ad06332cb05a5b4989b4c6acbe1b34efe942eb57c2188fb371a72b7d960a84439523c1314f9d93d433ada4c14c11c89cc83d08e8982d550e08ec8163da78ec16fb2da9fd0955915644ab5828461c8c6cb8c4b215bc486db94e5acd996d5aa270ce46c5fa2cb59a6d3dab5df046433dab7d9ebcfd5eb81838b1793346840de472ccc1885ca9331cc0ecb4da0a6d21e16091355a47d18f90f866332d499289ef8a5f0b3691f34b4c802d554bb4b7744b06669785ed649e3a57aadec2f98ce3215db0fadee4b2dfe78e957cc19fac6786db52b11c578a07aade3a509c9ba93c48244ea6ede05a9765d79addd06d785ab30c89c957bb8d5e2d36b6db437ab2c322714e1ea52320acd0b71bb9cbf4b6bdf7526a371305f08977c24bbb14b71a2deee7cdae399a21048e8416b1c91c40338bdb6a516d23ed01784acde696d3a107ccb69f1edfa67c6509b90e805fe54bcd51f6b0bb2dd6b6d56629c6f7decb71c0f8b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x201002800000000000000000000000, 0x20000000000000000000100001fe880080000000000000000000000) :=
  (s 131 (s 118 (k 6 9 2 5 16 0x2acae97ce5576ab5e906700b9433ca394c262e48c2d2b5b2dbc91efe90358818c1eb3c8370ae64955581315ab78ad83c19a38c83762f86034407f779a61838a5aa688e7c4079ccf6b2d82c197b60fd5ef7173c3eb1fa0cb87433e68acd6a7877a63f2b183d1dd68ef46ceefaa98a707c1ad70372f6281b24d86a1268b7b0eab6cc9760b7aae1ea98b067c5c6d73a91256fc2e9461cf93e05827c46cc956f62fa76d82711b30678305bfe92fcc31b3063d72596d53fb285880d57101f127394e73aae555601f371b8582d57d0074305a206212176e71d282bb6dd27d6c3664b1dc480cf07b07ae473e4f819c1392e46de76895b650bf0c172980f0619edb0492cb245d2fe0c018037ac461906f135878fd3753674714ba9b394c108be5781a0ce1b0debb2f96c9166996b94da77d52abd62574340903a9ac79281f2b11d6d0e5e463f2405a178516e0ee495905f064a198a6a4438426d0e70375c2ec37d0fcdc66cc8fa6c02f55ac2e0ada1ac585516534db578736194db502d0b838f1f5c026858a6b82b48984d63d0980d66a1763ed3b7ff665876db7402b51aab437aa660a1ce0619220656f0a8272479019707bac5e0c5682b16dc00e306643) (s 130 (k 6 9 3 5 17 0x4be95a239288eebada9789c0783d150660c1725da885ac6d9f0ef297f0c599e3b2d46c9ce6d97548aa36cbaad2659aae216599b937a2cf092f9a14b6c2066d519113b9a6cdc9bd06409055c1db41c9bd586c76af03305432c853bbd90ef06937da981f8c9b766413f5c3c72031ca387a9814dc9bd30d8c936f03eaa02b905ddee5229b2eb961b21d9ad701486642019f5334ed8d0182e100e1b6476ad616196200c4777d63ad2f705620950f5205ea98e69927d5d9729708c174dacc0600d89a8d03a569b7101f0c17529423eac2c8719b8edcd119b33db05c9714eb37f945365deb0c43b057381026bbc978340f54b8c078340ff165f539496d66eb358fea73c1325d48337600c869b448b376981d8bfaf8c465b6084ac4021b3d481d0033b2c16ab8836e0c92e29f732db5c1390717b6afc1f36f6c739208d53e7218a6af5a10340c61c3eabaf142ba33c950ae8468be3eab2ea6d1c295370b05b41cb8ef40bf04271cc06dcc769ed61215bfad82f75d5ad10f14e96b86392521a6d93f0ae819b0a21cdd133c5c3d6b11873) (k 6 9 4 5 17 0xc55c9af1f04ea65cccf8ee66bc7c10d4976492e63ce578f825d53391db772b1170cd733bd090996689287b9dfa32b39a4b76982978122b9701bc16a56fb488eb37958245f863c0b98641b973b99cdada14caf05b00539a0cc3395d8714d149b850b9d66d0980e53e1122012c30624d06e07b8dc2a140ea609f9a9c619b09763cf520dd801f36b1d0b75f1973b2dd6ef0e66bd37c6add66b1c3bc813a290fabbbed7a89be163b6b985e726eb35285786c4a9b7ffaa510446df1f548c6689fc0a6bbe29bcdb930cdd6c342ecb0ce1755e40bda53bf0f0879d594f0fb801bb4dd1f512937d4f21cd5c6bb94c475596da9b0deeb2e02c4c56f149189c019d965906f5b7a8a350b913cae231ce8e56d9795d6770fbb4c29d37e9f4dbdea136a7b9f60644f9d909d565b7d39cd6a862a43d4f572301b7345bcfe5663f8b16e77a07b739414b6b90deb040f1ab73cad5512d19a04db3c3bae4be6b6629a6d0e64b4b990eb6e3a4c53a433e6758adb4977b49771e48e0925ba82479e177dd04f733e6dcd182c81ce276430ea9e34542f4af3a45f890bc10ef357c84563e168f18604c1243bac126dc1809d291c970b7001071f85c921f3eaf23bc7fa8eda383360c58ed62629b1a040b69b5e7696165aa814cb9faadea37abd033689aa5880b4b9833aac52e49a0f0524314b8c4067a414ed5bb8f369c8c96857ccd6d29d8cdbe67c5ae0691e468f2bbfec57eee296e651d423775bf455769eafa3a8b98a774f95e0c06ebd78a78f59adde89d0d23dd5a17836db5a7eb3a5dc7805e23c6205321e8f2efda763606031da498437f7f6f0076e9ea5236678ed60751f0d9d96e3))) (s 101 (k 6 9 5 5 16 0xccfa51509a10bb0e82dc6fd979ca61b436b53ca2716f115592d1dab90e9a44ca7a35284eb555a13b523d5112c365651dca050982b55596d01ad4c1aaf6b9c8916a872301b73a5ba39c6ed3be65765c1cc78331485edc4e6b95cd0c6bb4ee394cb8b5cf90369a178e48e7b6ab752e7e355a4754973ecb148c06accf69140f3a161413d6e4dbe10fd6d564b4866d4674354e0c0649a3c4a81f3d1c0d922ad1af142981fc91ef4524c007c2c72dbeab24c2980cf875b8eb35922e4cf18b5f538df6843620c89d8809a44e6ce49c6d1381e56f9e321ab3ece2c37a9a2302ceb35d67893aa88c06d10207f1004990f473586d53ce6de606150db87376f75a1a962953e01d38cf98aedf410be4ca9d7a58244478b0db25dbbe1629a9adcf4b87a307034469f887facb4309aba5e23cadb2d9ca63dc9301c67370b91b87fb734c0e86b59a704ab7712586aad8b0525db547e180e2bcdbe7016c46f136b235e149305a37c01ce0fb36ff85abe3980d9268d5ec580e5301085bca5b996712078021b1ac8614fb21ddc616eda223f8d26f92884b86458291d6947c0d5af6f829828d11c2681fc557e3569c9302c12d360565b957b8d5ac86aa23bad5681e81576f1ad46e97e6e05d195921e08e6039a1262ab7ca519aa81c143b815d60a4cc2c460b77ae7cf036b71aaa27beda001e110c176ff382dc25bc6b077b56f1a2640e06e77260256b1201f0e8663) (s 146 (s 118 (k 6 7 2 5 11 0xa4527dd4b12381e07f78ee38fc0f58cd0ca969b47b92f5abbd0f762e860339b6c6154159a75a7ccc62b41c7ac008fa6a116f3a01e6393234c50c0673689eb32c36cd4707fab78aaf3018e56f821b0f9a205c1eb62e0b) (s 100 (k 6 6 2 4 12 0x21507805be740677a474b09ac0f9aa54f83e6bead52e7ea4e4471993c14333ae57c38549031b4df0f5ab305ac7f3e27ce1429829afab05a80732b58aa905c8f198d6b) (s 130 (k 6 8 2 4 12 0x591bf73342ccb3034860a07627a9f3d97a37cf8a07626230a70348b85a4414e286ab45bbd097a1c3040f8b6b372916719bbcab29c6d8cdb0df77ea62a0013c2ef62a02c362cc877a4aa4542d6a9e66d7ce03c63330488f6b91e2506e6ffe23bbed0b00759ba12f290a797d4045c0f8287843582ca6cf626b9a1c36183355b47890a89792d9b7916ab8b6b37d97be29e8d34ec811ed614e533569eaf59b94cd7b0caea722b80e82b36034d3a2392ee714c558b81c66e73c7b5d0e0b) (k 6 9 3 5 16 0x1b37db8083fd2c31da0b7aff18240739cae443bfc53335b4c3bc1203dae46b95522053426199c89303e90a6c30a429801af1c9c0694fc4b81f4a73b54c228da53ffe053f19b2830ecb1dbedfabda9a771729f01180e16cb384336268d3a7b3cf94e0040a622d6b344f6b3cc862f9c12b441eb3670cd2c553c294189d97893e7645732f339e79096e137af6876f825b85c983403127d3698f348bea7c65ce329c167936cbd1628de84b0ec32dbfa40362233403cc83ba701b5a96192e79fbbca70681fd9d9020785f3805ac2ba9d2d16fa91731e70ba71fec9007b5d0e460975a44def15cafc189b479bb4ebf6bc6a5c64f82fdeefa726e8ba734f56b5f8e46ed6174382e6b24cd3cfa7ea3501c1f237abce093ac06b1e0361e6413237cfa3561aadfa006c304a334ec4aeef9fabd282cb9f66cbb8435ddac527cc49e7eac97b45c8fc5e036bd67c3afb2acc17405e7c91be752cd74829dcf70ba6da2ec414c49df742f3e09e0ba3863cc286272860391d6d04e90b14829892831296f8d20ae093e29742475b7af4e4d14f05f39f28705cd659a23dac4e18092e7cb699be44807d244857d3d6769f8e992306596e3)))) (s 151 (k 6 9 2 5 13 0x43d8e56fd4b76d07ac532782de194dc2cc61b6ebcf84e339a77bdf2adcf56828cb6052860f178232d8143acc70b8c19bed157a0ac36a161910496e6f5a5878ad94f8e38cf1e322c3ee1cdc1d63b68f447368a838c180d0af447598fd2b5ede57083bed3736cf5fa36f7ae06d5fd582d7b3d4f6b15a8de888789da1b8c76cb28a802da00b6d30edf664cdebd4ea7899cdaacdbb8ecb01bfdf5367b8dbbf6b36d968cc29d122debdc50cc7e3619ab77e4dbeebc418d0fa946e25d7a1ea5d6657dbfe699a13f21cff24de1689ed6f5c2e28b3ba4218e0681e7c719d60b592675edcfb357ad02ede4ceaeb3a37adc6ddf8443f9cdad565356bdacc72bb7d5eb4ec8d756c36ab423721d66b7f437182d39a15b5ea6594256f5517b7b7315ed56dfd5f9adfd0dc6e3487f2b5bbad056d6636cb9c36ededcd0bb2fc723) (s 141 (s 134 (k 6 9 3 5 15 0x4954fb7a182466fb3b5e9130a72a7409b97f8a208ef84b4599c28e90f6829699a74bba4c414d00b3ab056bf549724a73a1c8c52abd7a9fbb6dff9796985382f26a70929dd3694eecb25a53f39a9cf6b15a7342fb2eb6e012f95833ada15db3959cddae0b14890d5892a6bc5dc4adb2c4c79e67bbfb7acdb422614fa6a9fe391bd759c4e1ecbc0ce4bfad8a12eda117266f74e6a77bc57d4ed60ceb3dde4624c7691762f795582f2559466c4c1980d62fe186793ced7e2478414ef6a5f19defe4d1e853924e113e4b091e3c4ed70f0a8663450670d25648bf85da64bd7139a2d25ae40670559d265067049cc0bada0dd809314ec308e7462e1372b65d1658b98ad13e29a41e596a23178b72be4dc28a7c98a712abb1ee92cb550b9b0f16827335cec76539ab2ed50b98adaadb395c1769b4fb05cd562b5ef06fb48cf86d0c06e12d3f1a5230a6e3) (k 6 9 4 5 16 0x69bd7b4ddac98f58c82ced29767b777a42c76d9ef41cd2ca6ee688c5d4dcd0f391da85a972b13466a336ef591db83f42e86830daaaadd6bafd3ed63b50b52e472aa7f5f05cd6249c8ed42e6faaf48df6c7bb4db988f487e359eb42957e765cacdef505daf538db3e86145350b91f8d36b2fb32b0e6ed120536b42213de59bfc8c0af8bab53bed7392efd4da52ed3be9da46614e478946e04220702bb0e6b3ad97164fc9c1a9cc280cf142bbd68475ae466bd053c4e9b7a1c66a9b83b4f6e26e8705ee68fa523f1b8ed3e5f2f497ac8371db23126e36475f7932e87534320c91b52424f27b07de6460a4d11dc92ebacdd03790430a67582d39b85f071b046c85315b9dd629c2de6dd097a1c339b424b066396e5082f078946e15d01cdaef65ce77b8970a5d785c9c9d37e15d05771b87d0e0b1c8ed8292b0dc8fc663)) (k 6 8 3 4 13 0x954509ea6fead4fa9aa7a1e83ec85566b6e1410865348f75f138d7a6aeeb439ae6865311c57835c8eda1b8dbad09723b5c50c13a2786f54ac7014f06630c99c36bd72a7c7a52e54d86bccdefa9a63c1af798ca6f90e719718533add68a429a9fb9d04def9837285b731da4ddf2acde6a9f436acb7aef3a2dde82b8ed914331f8dc6a3704a37a28c9331e7a91e49353c16a779a29e4b67285f02737ac4992d44c5c6c96bf3dc99f24adb5de408fa95267c324c077099ee992639118befd9a2dc74ba47b704df6826fbaa727649bc9a35b5e775bd50e56e359fd9426fb6f3fdcb5b71bacd67c4dc0f933bba136e649426a54f45b43ee62b6bb7738b9ae33195cae5c9bd576eb37dcd489ea84ba2d5f24db998f72dce6e29926e30a603))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x800201000c00000000000000000000000, 0x20000000000000000000000001fe882080000000000000000000000) :=
  (s 127 (k 6 9 3 5 14 0x326b5326c77eda67f06a60cd86927f992359ac4b5ed7795cbdc99b725ddef6db11e268d391af59ed96426dc19c3a5b1b674b8498e34e6d4db2d5c3234c336288d5d39e4d89be1a990f786f5c73027ca2bf74b533cc73b9c472c832df0b2163fd2659f230dc2fc6d170c36d71abb8d39c2c57b9fc73c96bd9a02a73058e7c3a1b2937e5c1fe0f4976d442e563bd8e61a0ce96c60361a9ddc774cc68370cd8f9619eed56576c7eab239c8ed24bb8013b4f1619dd66300e6cb9a0cf4629aef7993830064c8adeb4acd269727a71aeb352b31a87987004c95269176200cc75782cb8c19a249fb5027236590d5f76e9f212b9c80704925d813b1af38489c3cfd48dd6112516bd72cf36b57f1a4bbc1bd4ecb0dec09c344fdaa714d1301927c62b40e49f1de6e968849f1d76f4781dc3ee804b8eed7bcd9ed34c5cd19adc0ed76f461f64e46e1f748a724c67b3491b14c16b5314f0d062972e87809cbd7158e6c1714310397539f1ca7438f8696c3) (s 133 (k 6 9 3 5 17 0x52db8c07e3babad7303d8f0693745b03f182d520bd178f0bd0b7047df3a2f56635cf11960c7706476007c91bd6b92031fe997039cdf128a489a6f45c1aee35a161b4c3e35ae3fec8ef61d8efc435a900e195a6703ea619eee19967778d13724dde26fe31da657c31c6dba1a8db4dccb42fd371d5a7172ba301fe7ce6016d1236d86c070325d8f3c7103a578e2cdd4689d85f6c368f3966a34c6a95f6d2681079a5644f122f2922eccc26c7106c7702333121e769b1ff736264b4071ee3c7e92c9fd43cc96b13bce172600cc6830c703d499112eb191a099daf7078e3fc8f7fcf73bec6503f1973050c93742eb5c582f8ec4e63b997634976bf1763639da6ffe978648823d180d06a55d07b9adc2393f4a25cf29fb5c8d4c4916f0d6b8db85dceb9bbfcd7266d305bb4260f30192df065a1206a39ce8d31a28f9c418d0abb72b4ce4f4a0931a2a171cd164f8593dcbb0e54bbb978509ad3532dacce1b2e37ad70e061ccd41a2f42bba2f165c42cd60bd1725e017a8e2c9998954da44d369260844d2b61a944a6cc5385f26cc3e1d832f96fbc12d6f89b709e4766be936991315b5dc888b840a51342f1c449c116a86032499f5dff20f2896c7f646eef6d0286007ca3ff35b64d99c1c9c0e2b) (k 6 9 3 5 15 0x12949a53bbde91d16a73027734b885c2b94076356b4ad1baf424b53b0dc56ae04e537dc42562992cc65992363cdca2182a5f438add4a6a177497393f408e978bc5f1f57e61226e25bb10193c39f57e4cea3c723359616603dc0a4bbe33c6c4fcfadbe6fb7f364dd719a130a51a2a24f0e6b340bc566ccd6c6e913c063ba74643ab16c30147a56963e88af19c22781d588d04fd42bd503f0e4e196f7ccb9e0df1d5ca6c1a502115d6db3a8c2b554eee48e21f2a4ce018d4ef416690e2bd4a774100c665b3322e560693a91e5234c799a9921e00c6c0dc9da655590ca272352f92e2eb6a0819ed26e6925a19081ad6fb6ce15a8d618c959324d1ee9cb89bca1ddfed4e4107998d13dd136c0dc980f3ba4bb29a925c6dd12ccc92c342f111e28d20665a8d94b324fb6f992d25b84c06a3719a8f79a410b68d7aa7260a49d1a75cc4e4b4720b7a4d1afc70ab50331b54278124b6ea9c26eb087543cd86d8d21d2d5734c06c35297205d6928d98a4d8c332cc7c3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x201000c00000000000000000000000, 0x20000000000000000000008001fe882080000000000000000000000) :=
  (s 86 (s 127 (k 6 8 3 4 14 0x1aa29b722eb68f11be10d759d221a49a9deb99e489a1e8b35e325e428ce90b71f9cbf751e569774df34443e36b17cad2eb3a7917591c9370ac76e9734699cc93bac6b49b7bd02f44ec69b7ba2f099aa9b71e2adb71e1b7ba4660b68b35a05c4bc649ed6a341be6e3f3df4f34c905fa934298922f5e94f3258c986ca3353a272b7f6d77da621fc9a05d892279e5659625d56d30fcaf736851bbbf96d5e4c02f958deca3a8b75b532268bbdd05ff76844731502e9574a04184935180d12d5f81d272aa45ce46b41a2eb6d2c322f4b5522eaa35c2a810ddce498eda24be46090bcaf394bd7db4855f81fdac09e0d41d43b7037dc627e3) (k 6 9 3 5 18 0x24d8075c9bb041afce891adbc3303d2e17ce090af49c73b55680e5673d5c2b22d946f65ea7290a0d1ad03850d75325d48892c7363cc382b39ea63982f446b22e768a8d6ea0316625b290020de4b45803e1bcd1bce6a731489269d4deee3f9c9f2439ead0a29e4380b92686ad39260e96241db0316674e6b15d222ea0d232e546b85bcdecbaef9a180c57c19e8826a98106b15020ac8b651a329cae54ad324ef9f1781a2432d07e2b369b8c3db7512f89ba77ced2233e00c52e09975e46a95d00615f0dd48f524392c9565090fe2e9c4eb38cc6b44dd74a0573b45bcad93c92860952c0625d0d55bd99ae33807e1280ce4bcaa9eb94a60009e074f904fdb81f1ac49b7a170d249242b7a5c929c8e7b7a11b36a013078bfed32d877376ffa4eddbc199b734dd36268355b2575d29a59ed6a7171206e7b409ad11362d189c0ce9a8e551215990a4dbc1d41d381b2a17896479644eb9619d34a6ca83934368674eb2a7a6da1cd7a5166258f7452bc9e62922057c301c573971899e88567475b5cfb6a5ec0e814ee9a4d0eea09bb80bc494a75ccb6f42d2e69299ad2d135213c2f56ca934cba5a14f6b71e3cdbe76534fb1d06b1312503a67344969f18254b1ac92d5f0379ccb81e2857121a892828f06be6b8158508b8115a6d66ffb786b90a013bc8276b1628d4f53c4a8867395cf507b8b0298138e70a08e6f6858a076d1f2b6f8212bbdbcc25f85666673409f73fda97c292fd4333e1bce460900ae2414ca85322791dc8e913d9b4c428e2bbdaa27225e5eb693079dd3aca9e9589eb2f6a9cd6b13c264c1268df61fff657377bda60926743a24e68bba489d67398538180deb)) (s 136 (s 134 (s 127 (k 6 7 2 5 13 0x3b3a7627671beb34e6b6f9864f89cda743499e2dffcc318f26cb34e234acf32dc87ba7ca29d81304d5f69a32979d1cf3ccc69d0498a4c7d945b87b126d3415b505fe4e4b7c2ed526e1eff6b852be6bcc1980db6fa5f8dfc0822d74fdaf7a96476e8f4273e5e6ff6d1c52a5e161ef46390708f5ef31ca0c96af2089ad42166df295f88a62bd2142e84bb926c3) (k 6 9 3 5 16 0x31649243341984d23c9199d1d152f0bfc2970a1792f027eda5a24c19ced15cdbd4dabc734a09abcd998254fa38a449b0cd6dfffded3c5e498270b791ce8f8acb649e286a350473126e4cc6c20cc546b906671dff23bf5a4bc686347fe9b413b4c2a598d03305b3c8ef0a674e6246676bde1be0cae368f832c5db0e8609639ab1e4ae769c52d16689cacf90f6e7e8ae4f09dd31e7c319be9cef7ba09cd5a60b89fc993f641989fe4d1e179d66e9b419dded369319bf0f2724edfa4236c1f797cc983cee9da64bdedbef6373bdd3bda7cf69865896b66bbcedd31e71b7c76376ba71c77b5791ce862cc137406047705a94c49f6d8a8ee8c0e871356bab249f10264be260775f5295e18e70049867c2549759b15c0a1d0d8e0a7f1379b92f01c60ccd6e81b68643d6609c49b0ce996436c56d349ab98aef9fedadae049d081ba4083d8476341a18224f46ea3dc8917de7c66374f1b6fbc0ee98cde1a19ee76b6ff72cef317b331aa1de7d6b8f0bde5abb30e90bc3da624c19bade62b042b47c7792da27a3209ef236e8e01306ae9b0de12c1a74ad2781911a5199f648bfcc1a72543078ec4fcd916b8ec4c2624e47594ae9c352e45233960f719b45dae1772be2dba9bad2e72c1ef4574c32c422411c6d7b5c9f91099893ddad5ff249f32e19d2281de49f8a2b45c6d068b3a1b0deb)) (s 146 (k 6 9 3 5 15 0x972e5dc5749098cd59b44fb6598d321548e1960953e76c9e634db90d193c68e5f5284d6a46cc22c4b7ce2f17fdae4d87fb4199ed46385cbe76fde2171c884d1265b332db2b50bb33060962cf163847893f20dee99247bb8e2cd6dd7e229b75f88836951c09a6dc409f46baf019b0259ee1c06f74f8ac9a1335a6c25d6e39de2e6cc19f66e8a44b431230d6b048ab3332f861b7c01e136877c250214d1afe32c36597277c31a40b395daed61bbe73712e1833b7eb9096892c982786c35ae06dd7126d702426a352969f1996f5fed36e344391e13d568bc29cdd2a5c7276d97963170220c79aade24a5d2d9fa6498650e24c968708a9b732ca659c6643ac904da3de3991ff9dbeebe05a1d576ff1a6dbafa1f4a4ae9b2a571eef5a0da1fe6ebf1c7024c198ad2daa6e2c3b7c1ef6c52ee941152c541893619d3) (s 128 (k 6 8 3 5 16 0xab3716f6912c944f87864b457f6dc8bd361b478bab1c9f1c3225833b7eb93b30d1cf96fb448f727c361ad6295ce971e56da3c53148962ce268f7465066e637164819fe646259161b41bc872f234795b84f68b6b7e8b4583ce3845ae46bd55011f0c36a96358c746b9162dd79f0498acf6ecdc59820b0f8665a2d93f6586b7964cb2cb1f53232670b75d49c6f586d8ee896ae53a3b81326ea1fb4e098bccd373f8e5171ca9695fcd6ce28df8564dc9c289e11c37a1be865a9b8e76c71cb9160cd9689cb324fe63952cb30e49b8e46b41b0db9c6d5245a9441c712692cb38718204b2ca33f27088127c99274054554a32a4dc9660a21198f3151261b686c324a1e3827fa60ba10d21e392a04d683cd55b8a49492797d24a0c49e5f50a4bd0c199d3) (k 6 9 4 5 17 0x24dd49575a9ed669b2f24e38d3438a746bec5f4a17498885dd36cba48b55bc343d4d5a7e70bf5366b26689daee9b0d12ab40f0e10f4eb9b76267b78683448d7fd87b46b3ad9ac99e250fa485dd36660c93f2e3589b5aa91e0e38ee99274eba530ce460cc934494d12675d29d650fa4ca9c4124e1974d99eb3a9b598a066ccb9a3dcdbaac93867534935b9abedee91ee47f01a60ce55bbb0d1204ccc4719e1247da85b8d71b0d3afc46660b2325d3c90578ec30cc8c5599bd7e40be5b94a9bb4d00121719dafc18f0accc9988e32c76ef3b7968cd19dced61c86e685d4d79a35b8e19dd374b859a75d99c851a2cacc5116f423f491ef50cd29d1385ba786649b2b37659230d0b65e3913d0cdd3c299993344b0da3c49c361bb7b7785bb5d8b811d3066ab89174b74b31eeab4591753459f06668384e9735a8f5929d77a0670ea5eb66694ccb5c8de4519e3a56d722012164bc763c82671966fbb66986e30ca50376eef50b40090b8cb1e413395663071d135ca24e8c3655ced60cdf9ae59bae5848c4d1e24da6ab48f162ada24731a1e7c395e3ced4e2f199d650b987c1248c0b41b8dca11704cb891c5cb0c5924bce1be40b7ad271b25dc6a5ae76f22337cafd9225271a5389ac74a7ed96f4487ac837d2f875b5085992edf0a9c22dbc19b73c2f8b)))) (s 76 (k 6 9 3 5 17 0x29acdcbb80da253ee8243596fe1a9d8d1ee1b5485680fc053440e24ec9bd6090bcd4936cc3f5d007c355b24bc6651c96cdea59cd33f656f9af14698a95af04b8749d25cdf26006ccc59c33574e2fdbadf88d8b5838b158a57234c818c07c374dbe217c5bdd3237098b098034202a2d12fcbde49807fcad63cee982726a72ff3916b4201788f709a3fb34ed528b35b295a1e72ccd694e9677731a9cc13c4c3b27fb40f35a5146179cb7c625853b534c9fc259b31850d102fc80d61d9325ec501d99f6dc2e600fc3126f5c0c97a15e87833bacd603d19a4bb19b14c7b872b681e8e63e1864480e8393e36240124a4d3e75a729be663e4f9ee81cc599aede2ce4fe44b0a624baea4034482b52fd3ae5875439a2492ec9ea4f2412bd4857a125896d9a3dd049c301e2d1609e491e788adea7771609614ee3a22a8d2cc1fdd0fc6f58d78996ec40e767492b8771ee851699805c562b50f62fa374f4266073027add43bb1056e770eec483e3259de99d5a5331c64390356869065b5ef41c5f0e32c233c3c783a5c2143341b17a0d7ac4744c2b14c4d319ae8d487054c604c4b17e89e05c7bb2cc5a1ccda5cec9b0deb2494df270db3a037c215b33c610ac145bbe707e2cfa1a6618d7c39ca14ae46b268b10cef45cc56bdeb5c97e322c568ad15b2cdc63315a2303c6d13f8e195baf44c732dc56a98a96e1a01387c5caa9f7463f57fb4598ae4c33e5c282dc96c73027a9b6f5446f2c15b45d6da250ed6e9216c3f19172b2b2b2a23d65d3a266b1b5029217c5caf5662f22924f50dec53b4c99e33534021042ed68bb8fc635b73) (s 81 (k 6 9 4 5 16 0x244bdd1f36344992dba7035cdd06bb5f391739b039cf9d08dbe2d77e9815f883444c121fb578b5b120735c5453c4f1e834a6f39b40c7a9e3c76d339bcc45113ecf5e1de69d3899ad4b91b77d82e3ddf9be473743048033c2d8a164d624ee9033a64b62f03f8ba5af507101ff68b7f1e94de29318d6f985f000ce24ca6b9e864b6e9c0f86eb52ba3a58644f89627c7a16b3783ad31a230da6ce18c4e06ca81d59ba539bdc07329acdd2bc56eb49688f53c0cbc0ee9f75033dac5c768f70e6cdc76877621d34a66324bf1c215d02c0c33c946f2ca075f80b345a1483b8c398662bd3781b5dd7ab25b4541072463f19161b6d3a7e201dd036a8dd1e978e532dc132c6a0531244d2efc37bd32199247b926e3f4303c6df1e8f86c4dba7135ab8adb2614f53135a9f0a18938ba5a24b5b4303c5644d949bc571eeb58b87129bcd0cf1619d1e95d3bcefad20d8134693e58bd51738fd2d04ccc78c8b04f53a779bcdc27d9bbde4b2fc28bc5a3dabd874cf017cb26ca74fd2358f3052e22d9663de8ae9824569d741ad492e184b26093aeb52cc79d11160a69fbbce36b4a5853476d168b28f713d531a43259b53ecc2936ef2d4fcfd9e2ca7f0a7cdaf38e6ed76ff3e9764c29de72bdcd3a313701b4070c49a0d3afc287037ad968f78dbc3c243a36b50b9ad2ba649b2452e6c5379c978daa5a37db4441e96178e7227ae69f6b19d2ee9be6b3a5b0d106463418e4068d0dbed31ca963936e61a89ce4c46dc1f8d6839596e04c56d501356d103362697e38a22e16c971cdad5ee51bc1b0de2b7ba324eebce366d5eb705cd88033596e2486bb63913be54fa2117a3c1b648a09e49f8c89b73) (k 6 8 4 5 15 0x7db5543ce6a75d298a89e69124b281d3e1e7d21668b53bc91d714b1741d4d8e0a5c9ba81e14a080799d705a2cc078922448d2db6b9d268360be2528e4e86bc92f1e10225e80ad1e0b8a45bed3f1da892f34301f0cc7db6aa5513a5853125d775e2d4689709a04de6b981e8fda24e1f100dd5487bdcd3afdb6a84b0a75b74fc54322f1bd619e3fa876bf3ba713b469c7e3f56d024ec933a5d39da2ce3c910685fed0ca1f0b6bea71a5b2d318ed73fa78fa3b6eb249ff0c8d36d346a6db1f998a1835ce63b982d4bce8047ada637be2f1b73)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x201010800000000000000000000000, 0x20000000000000000000000001fe882480000000000000000000000) :=
  (s 98 (k 6 9 3 5 16 0xf58561b2c1c88352aea94f488b24a0d83917058974360ec705439a409a274b1258ce9a2f9d290ba5aa52ba24523503f1a14d226049c52c33e6b9baf35747cd2ce9b291146d1fcf0365f38d6ebe79a55d2c8b05b3b2c1674c4b7183d9ba5af58eb8bac34d8d20b4506fd31a48d06f883e0dbadaaec0493c8f918962b0b05c87583e450c48cccc7fb512890264b607a5942630cb28dc48f93e30c13a4b5d8ee6dcd46f43998d246eb5085991d87c897a035ce44b8dfe7ba6ccff6cacdeea6b46bf18179541bad9bf4bb18cf616c9ad11c9599e7ba72312c59c284e7267e4f9a7cd214a856eb4ef420a22763f53aff9d3c96c2d0a604d87f92077ce7c78a94d6ae92322d142b82479c4d0ae24a074df225e83331ac13a50b0cc16dd099faf2d34c74ec6f3588b58292f371a4e629b33c694a1c0deb449944c566e7469be04fa7a06182d207cba48c8bbde91e6b126e90e6b0b7cb9c9974c6b6e60b48ee246a8dbaebbb0349960934dc625c293730cac7baef7b0bc5eeb21a374db9a4da66664f25ba89d15d6c9c524bbacd68fba6f5a93) (s 122 (s 85 (k 6 8 2 5 14 0x1691be320ddcbb4c548e3363441b8dee46911632cb12478a281e24d2446b0678bde04acd14088a047ad02e74bf163e1a2718281a0d73837f55663590f6b14c1e32addc1170ab78a0af420e73683de2c56f19119172391ba48bd16b8de81bb97abb7d016e5990e31fea370af41ebb19f315a62b78a63b97a9edf0278261ab1683fd460573da25813b1cd68a2df5327718370fe89f6690662c0be948b1dd3) (k 6 9 4 5 14 0x1d227b08a7762e6f4da047c8d64335b3fab968a9346686b92db6d8723e6eae5f8bfae0fdc894f558fb07cc56b1f61cf74c87a359c1cfa142850132cb1742e264374c2c542b8c19d874f2b8e468c775221ff108f13469c17259ada4dbe633cc56e9f4b88a21fa532da34c3827ca3dd492bced61cd68a95dcf74d99917ab6394f9c2b1f62e9ced150664b231bc870bca2b50835b5d8d551ad0904c8669a037f9cb6a53ba6ccc59e2b3714b970a177425666a0b818a5cb850bbfe60b72c964896b658ba125e470a764c52ccc6b8563f2915174ba2d93f5b2f91229c13f5938364ed3278a75ce4b14a4d8174d26c1321a932cd77824d3ac8567635b6b932ef15ba60bc2d92cf8e3acc2cd67348b9f3aad861372b96646d5d98b3645971af166b14d36c352f86705d8debc5c4d8dcbb6c5e0dd590caa99b3b54982ac61d53932e689255264a41d9fa5878a6c06297acbb3c4b6589ab18764dd2614bf13426e905eb31b40162ef5d7391a25e3243b0210d54cf237c38ee3b471231068f5ed71909b438119a3df39ae0b3c90922de91e492b21efa64bf1a5ba79eb419a5764f95ef93df2f495c16eae7e5829af89ceda3a9049618635ba8d22dd731334f9c3714d8dc6894593c829360f5857c3)) (s 86 (k 6 9 3 5 19 0xdb602111fd41685715b6d23b8d06c10d4d6090be8fba773729206f16759ba6db81b68510ee9c7f98ad155027e7357220e6ba5658384d49a59b6562e463325ab5e380cdc774e76dd773c529108f9ba4088bac54edf1ed68360990c55cbf17c5aa02e43fe24edd2771929cd6db61507a525bac8d34d3507bad28ad26cd2441d473b5c6847ccd669214f07e1ac5231b9ab3371dd322d9417ce80098aade3535ced5bd156f1af1bad0524190d15581adeeaecc014cf9d28af8ee98b312df28b46be8ca3783324c8f3da76b4bbe6e3656549a8352c549adf6982d468be7d25bc68598335c0c5702916f45b05c56db61bc54d41dc36d41e287f91eea72cc871dd30ad18a72f07e26686b148567c42f860b875202c340bf9ef9ed2b374b6d51adb7699cdbad833bcdf36a6cbb57ce3c2b339a609dbe46e361b04340b0447d9e6d16f82ca6cc9a7ebb7f9d49743e2b24703f54ae0b549a16f5caf9d150f52669f2ea423fa6868306cb45f63daa21c0885e0c1c3d8d262b3b4fb790e3c2db29dc858748ef5e37da87a0e6b450a66d37d243f067cc5217f826eca8bb5f198240becd13f4b066e3ba6dccb3d36b204e438d13410b25bd99af4c861b59b374d0fd32dd7204e4f14cd6f5a538ca1e55ddbd4fd9d2dc6ab62bc1b4db1a8375689078a3dad598a50b41d2a1d954f15b7d724bba91b470a477525a1f3eca2429834a3d62a949ae0769aef82b4d62f4b905913a9d06cd65990e37cb8d2d52f5c0ee99d3) (s 119 (k 6 3 2 4 5 0x7563e3307527e79a) (s 146 (k 6 8 3 5 15 0x7cea7192784d21aa4b2c5dfb95761990d999162cfc9367ee4c3a67b4c6e026fbf304933b48d7a1f7c33e1b6d86ef5b2837dac327dcc06609c80f959af4341a6d23cd26d9ada12c969d35516694c268a507839da47c3f14b68524b4da479a625a6d0bfeb91f141988e1a9314a57523d715967e84734e977e20d11d5327faf108645896a99043d1afa767cf8cc87b44923ff12284674ef6a2da1835dcf97583a586e4352e5933b1e23c7c3ec91f6859d8d3a0d5dfb4f5ab3c513c314fd9ba63c178d5712279d129e00ca9341aa47ae2b7cb1e6a39f2189e2943e2c59d395ac47ac52c7d5a43e198d6b) (k 6 9 4 5 19 0x2b337b8061aa27cf8009a8d1a224dedc41b0dd6cd1468962424aa8f31251313a1db30c1cd6449b70f823c18d77197dc1841d8e017b1a8311f8d4739054e8352608548d154ba52bb84de07cadb6dbb6c7316e81385b07c3321da582918bc1c2a92940b82d4190fc6cafdd16b9c29b7c0bbedd2fb2fb46b86783a549b5d8db013d9b23f1eadc384d1a7f913edfa3cd6984d4512c860b4ebd6539c312613508741cbf71ae862909b75b7341f4d1cbf32660d62c144f50cc26c157704b172369a34e378437bad06a4c4791dadc27763f785615cf46dad411cbef69cbd869619626f4231c903e3d3170cc1e291e27e29d37a76253a5c55a0d1ea96bb733666b16748e604c73ab449b72820fc60b4731cd49fac8d6b31ce6150719eae04ec6c8c738741a5bad6269be29805dc68de8361c6df0a385a8149b6d91ab342d56e9f1b50b8da69056ae34c8858c59f32495744e0dd663d502d0906c34ebbd31f44a1a2cb66ece1b2584a93e68a4322d298a44997b109eef1ced70dc689f82cdaa36f1912f4172d5cc61edcc4644d52e34c2104645b0f06e3612c04fac9dac5f0de6c1136cd345a8b6bb8d3f582397c1f0c2689eeba0cdcabbbd725ded11878299f2969ca1b30562e3223826438db1b669caa170a95727c33e6a4e2b))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x601000800000000000000000000000, 0x20000000000000000000000001fe892480000000000000000000000) :=
  (s 85 (s 86 (k 6 8 4 5 16 0xf9b676432e7ba02eb374a5f650a869cd13ee7b644d67b69975882275376956b7302127650a863c41aa8500ba770708a7d2d420a7413b8a54735aad50ab546933e694ef27352685752ba92273d5821244924d27b59c226a2ab2489333a14c0b924299cda466b4c9353569a8b425aae42337cfd7aacc913502359b3df681521a969aaf8743c3ee0d13cc94b0cb37c629c8943a5a24ef28599829bd603ecfa90fce6a7302eb4d26b51680707805e0772734a1f6455cbcd2d37b441b4cf6b45a2c9afb33494b5b9df69470a00deb8192516a774ae6ccf6f325bb1412d3950ae244ae8bcc123adeb92cf2e340939c071bdb41caf3814ef6c1286c57b72889a801e3443a39b4139c0bae33ab54b757bc29866071049c9783) (k 6 9 3 5 17 0x26de3a372aeab04e09972cd4fb4e8f682e1b499d0cf688e21911c49c640b6fbe12d84f1763d115d05ace36d339205325a05be687095ce57d6196d30618b6694d54c20cabbcc93f244f62d5496f0a19ed2ee04b66b598d554a6d635d7ac56c344ba55daf874306675aa676c241f46f9d0d39aa5cfc2d980d4eeb5ef3b7a29cc0f1a66946eaa5cd558b874334bd60cd16e0570cdf7a1811958dfbe122f99fc3b4b8ed9cad8da95da6dbf435b9853322275580dcbbaebf0fba5138405b8f2e68d71206f693e2d7594ae8a73922aeab2a68d32124e4f322ce460360b02d66a2d9a71235572f05853acd65684246c1f22ce6824e12e1e692c9d870d06c131e645d664ed03d08ef4da03e1cd56d3502f8f558200dc6e4e879940e5d860cd388f34534f9782c0bb9e9f79ac3ee34cc0b1727c5e20a63bced301a52878b079575866424e268207e6f29cef353cedb71b53ba172715a04b6fd327be4750b065f778f62b6fdd750b11c1614deb81c65172ef7d0c52297ad4b6ce9720a7aad4da3ce6805a0c57487bc9016893ecd171e6d28694dd70bf0daa211ceffbb47ad26b9cd6a575b47903c511c64cb92296694582f7d88eeaf796e32f29e24865033c5118af6b6d0dddb8ce47195a30f99da5cf3cd6ba180c10599b0062d11c578b8ca9e6a24a180f06a3)) (s 79 (s 131 (k 6 9 3 5 16 0xc613837c8d5e39f4d909b509b0f8bc586fdea49cf0bb4e518fcbe8558de69d6845b616e73bdc34a103ada85c28472af340909e2d24deef299967ced7b63708f834d560f8216f60ba13c1c970926b9a175ab4f92092b83f054eed4f0baac56bae7126f17b24a9969ce4b0b1a7994205f275c758ee8df342d26175b4b32925ecb58704c860c9f4f94a1ae7833863132db097f2f13b1eb0d0a495584d4bd390c394f433325d227019d8817b58b86c7ec32180e76c1d86f12db71dec7b1cb6f96dce695b00ac79cae02c91e821ee156e0eb9f90c6a1753ed28a84666b3418d4dc785b0d4a2db1cc67a0b57c2f3bf8d4e755dedc2e6087aaab7b97b70998ea759df66d0c10ee868a113be0c06dcd868c742f1ed23ed111e062b57e0f523c0ccb6a69348e936ab3e604da6d0cdb7bd1e617b720691da6d08e665c1353666f35ce7b41884d36c0c8e39a5ae3008555bae0fe66d6effb89286c378f1480f06c3922adfa24d6afc5d4d5cd1353a19668a1bb372cd8d72b40ce088779d3a5aaacb6fad318c7e56060efd6a1725d838f996d25c5b7077c59b3e278b1358b3210d5fd5c98b89e3f5b969726a7734b6c93c1c17b8980d1418e55ddd94b64996d9183ac3e6cfd285cf6e5332cb24762327281883e634e15509ae036c12db66cd135dedbb04c469360783b4b924d1e617aa031a725b9369aa1c42556b9009b571fe99e959ac9d862972f03e2c14e43872ca177fdb2ea8c1826485b538e763d82f44a791769b1ce96c6e17b9dd0d2b84a951d86a912fa4d4a1fdb90976f23fbda6620603b1a5c0a5aaeeb36409188266926cb352b1003b1bc44b548070392deb) (s 146 (k 6 8 3 5 14 0x1a50829d3d279bd46843350e14058a5db8a5067cec3ab7a10c828c62a491221d479940058a98f940f5245458e66b200b5221e3f708094869b0d0bd065f4c7b48ef69725a4e6ab6dbb0e86031e6d34f88a9de12d5d79e4d1b90f487b2cd16c98f3459274405f4dc64e070aeb6a269875a2bb33e78ae58ad620cb558b31d0dc9e65f2a35542cb6edea7811f3a512f8365a0a6424c08c70a900c59a2d45b058cdb6d4c5afd68ee5ff2b5f170d865bdc98354d6d316ff4e773d1e75b4c60f5c8c3c98fff95cba1de538a580d724b5c7200daf6799c06332deb) (s 101 (k 6 8 2 5 14 0x159b6e27c900fab6498325a07c185be4f83354e83c281b8322d86d8df6566733571bf665304cf62426e35c6cd653420b355b95dbb8521e0079cb34516e7c92713552d4c5ba572b15b7921f312f1c7b36cfc82cc7945a96ab472e353f06b92eb0b060832eb129c42d06493e6746b477f8d1197c41b49775b7cbd66f6e44daea6e55891aadf628e9b9df2712efa6ed72196907c43b95a80a6a6b5b679683372d86fb725a2592e6cc8d8b0182d3bef38583d5323cc90b8b5b100cc743) (k 6 9 4 5 17 0x5b5484877fe74e39da6ee43c1f15ed2493768627d1f100eb2ddc56d30c7873e38d1e00d0972f59964b50f65a75e2566dd30dc2db9bd60dc6b0d1e6c357bd1c48f5d500d96d6d3c8160305cae81e2b4301acd32c59aae644943726d35996d84ba93d63352f30d94c40754e5712c1b734e7635543f667374e5c58059d62913febcf76271b3dcb88a34d55a9a2973dba2de6c4a87a319a2b74fb4a1ad6c37e83c45a636db8b39dbf426d8a479cceb98376793b469af249a5033c47894655580d57129deefa19df894bcc6af249aad221960331b2d24a73149133bf069252b3224a73a5a608980deb72d722ddeb0b12fb4c87805e254b4186dc2044be12ad023c94137269b5ebc182d1ef1dd56b03cbd73b72765348a36ff76db33b7ffb6cf58b12b4533cd0b74523d4496ecc72724e368f7163d69d697391fb6cc311d2dca05339a6d16d66ccba18a48919b9fa70798b14b01a8dc6b8d7a52ed3c78893d803c66d6feb69b7e671f62db663446a3d5ba506341c387ead6afedd08dde06bd661c6930c56c3e2ba4b59e76fba6e60b4805763c1e0d939edae0ad9dcb89df345be5d022d26df664ec0d9a2d11c17ab2187cd86b9d86be7332c8e7d786cc42d629ecc8d099d62bb7c11c99586a1a6a931debd53bcf9bcd0a50e46332c8b)))) (s 76 (s 127 (k 6 7 2 5 13 0x4b6888f252cd8d79534732dc66b8c8b76716a5f2a1e3353847d802d060c6485043c95c7c5a938daede86b976014bbf108b1aac75ab0d4e86b36c3b70dba34db7f5b6d4ad804dcbd8847892eca0363054ac09d57d9fa34e5129d9b0522cd4a0267911f65732cfe80b1a61b408a5c06ed058c36db636db1b6eac6237ac152f608603) (s 133 (k 6 9 3 5 15 0x6a14b9b1412b0cb7fac57a3b934516afe4b26f922097348dbecc29c0ee3a45dd5c9baeed12586dd5c9c17ca47fe6bbf2d1381ad6f93e5e6076246a1f6d80b86dda5e6458533ad72b9b186d51d672b18fa84d290e4ac645f2897a0b78a60b81a53adba3429b9346ad68b50f0ae54185d6f9b90b9a2dbe5882d6ab986d86b991236382725829af170c1321a9314c035aa3e5a1b477ac5c0c7fb77a0ea4d72a7c1aa4f12103424ac798a58e2983baa93ca7ab5de89c57495e177514a8f69d777335170a614e345bab03c1b639668f3c2e1b6c7f5cbbdb4d4b8449d6da1a16ac0420a644d36ed236a17f981da97736c42a9286911a150e554bc6d81853faf868a44b01adb73360347f6b7f6be954258a5d7337839a9e3375bae92fe69646ca304b0a7410b24d06ae3b88ec3446291223302ea9e24026ccec603) (k 6 9 3 5 16 0x75b5d601687761a8f7e4d1743e92998d52c544012eb41b37b6d63a5047859e40f354a6836aa86d51b139a93e2c561b8af17c9fbd4b88db685f63e53ac864b8c2e2177550b592d5a22e56a26ab468bed6eb9cc8053a5b6f69c6e89735a6189341b5dc285dd15ae86936ab6886ad8014e36a9e860359a94caa58112d654b02a18cdd6269d68173414905f3e9a25f8f3a4084cb9d66c4003df39dc06b974301b33167136c0a4b3f4075277bd023b269c296d4c52d5e39e281e56d5e4226deffc89cdb6f978e6d4ea691c6fa5bae771c8269596f53be2ff339bfdc6779b5a9c26b399b6da85c6d92695f2ff78e0133e67b76f4473f0d5742c8725aaaf365bee140a3e36d82e0492fc9f325de65b2c7e5717747c922caf3d64b25dfe52bed7fcc0c7b6058cd19a05d664f3e4b31ec44fb303b2839523e8c1f9f74a72b8c86e234497f5b0d1485eb494f329deeb05fa350267cc1ba8751a94c2f5a21c958c8b85172b014c880936a3129c0d5b015c8808e6c0ff9b112a116aaf4e7678a57f9ed60a4352c1506d94be96c72b67bdbf585331a41f02ec6db3d8a37ef70ecdf2a301b63a1f290c062cc4b))) (k 6 9 4 5 17 0xc342b8a5998b725a0801648c415fb343167eb7e88b12ee692e1cfd02946ea68fee698e6801d018d102f293e625b7314e0338933492fb019ce4eb8cf91c82714f91c80cd0bbcb8f922714926e120ce12e2af1a3732cc245d2ffa11c244eccc9419bd60345a87e65c68bde891704fd419694bce6b8debf56e60321b289c822d852b8e373c2d183e130dfe80cd18a7ea271506625c9799708cd33e6a4e129c8e357139884b5706e2b3430ccc59e2f47701d2ffa06edb473fa505ca6f80dff305b570599cd3948376af6a071eeccfd9bd6635f37ced2b5f1e0b44ec3a47e2c1a3d9bdec11ab9f269da459d0d46ed7b4b8d36bd11352c0625a8c2681d12f50dceb6dad5def2c89677c259fc64336924035acb324dcb09a6982bcb7a0cb68b4da081006a4c168002f19b4b5311b339528d57da74a302d1fdb3302edcfd568d8ecec8575a4da7c55aa05992fab337ac06dc2ae967c2b1183d90aeb5c4fb2dcdb30c24e8339e00e33802b02759f5c1fa917eb7f943d72589763))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x201000800000000000000000000000, 0x20000000000000000000000005fe892480000000000000000000000) :=
  (s 85 (s 130 (s 136 (k 6 7 3 5 14 0x2ab1f689efb44ff263c69b1dc498150900ad40c87a5df60a44faad584b216b025c82f8e76b041f0f03b7cd206f216f56497b58ad4da3e0cf9dd7e457b34c7979f0e5c5479c730ce2d4dcac468b5586457f9bdb2d2761ccd6ba1c26488b433ca777e4736e603) (s 146 (k 6 8 3 5 13 0x16e9cd22a17fb23c7de4946b110baf194c168ac3ebd1f063290a6049368799126f5b16b37144c16fdfd9d4d669b7ef68578ea6032188e86d674b9d677eb8975385a47d61a6e0f2aed0d34db0caba29faf59b34c072ae8a6b364ce47a529c1f5d8f5490cc6973d271f5669d2e24da39289314b93b5bddf688b82ee6857c534c4a5ce86c31da59e08c03e6505d6c582d367235662a25e80a7872b64f7cf137cd0ea6a530203e62bc325eae68f14cd3f434b980dcb95a073a41c2ffb54f1fe589c8fb2a9b600c73a5ce52c4f830d6b) (k 6 9 2 5 16 0x3b6eb484ff9b60f25bd0ebd29d64188de80a49777906eb3e4b3549b0470d880364b3ad53d4b40b2dec925f8f168970a1cd23f801315a47256267363b88e29a0d26e7a43287151511d5413218674db54df196f706b92241dd6737794c39b4229e912d125041c96b96c812d6c5315af7db74798538e7ab4794106592e650a78724c060cc121e8b74a35238af0f6bc4a5272eb5cd092cebc5924a60a3b6eb1da430592fc7236c88c1efbdf26a0d4ae4992df529dc92509341b243dc0691d582cc1fb1ddeb4e053b5bedc1cee44cafc94301c8c6b9db6ff152182d41b35ae71646030a68a8286dc1523fe5e165ad7ad06b1273a680e4f135192741d0f56d76d4c8c96e96a6614db2dcc89a215e86a6d942127cd148694fb28ca03c41e0c545def75bcd0a68b43f1916c345acdd033149f248b5e2646dd7476e0f10647ddbdb323af5a9ad149bf4459f34a7692cd5fdb6b348daf8659abd6a6b0592fc60a8911391dcf324e8ed9fbc8814cf9b678e7cbae4b0669d15ae393aa7e8e7d6763d4045c56e0c19d774187c49a5b64bc7059def780f30cb124ba5596f5325fc11ee870a24ea68100b7a2da9de4bf86e6b5864978f69467230c8f76e0910639d96ec40aedc0275580dcb))) (s 127 (k 6 8 3 5 16 0x49a0c7ca1d87a98ee87f180f8a301a34a006c91072356f4b37f8c08bc7dbe68b2c0d34bb7a70d9b5284d7748325a6fd9caf0673406a0f4a45bf40bb106f92774d0bace079ba5231324ee9b8ec669d73c806fb4aa53fe5b2ced9da5ce049cd96dd1f3ecea681744f9d2da5bb5b88e644c87a2f98681790a5b668473b1b24ed6c88e4b77ad39d8c54559984c593a011d8226f9022095ab5b96c35cdf7daa5b54116369dad266ab4f804f8bd297b8a3a779268386aad42ee2d9c92cbbb5431e2025b94b2f865a984d59f44ce39a8c06cb6b79b8d3cf2323eae7c9826ef559ac98e1198d68f9c92e79adcb4592787da83b1def51b8b76004f9aef098e053b668a7373c070af36a6cd763a9b23a9a379138ee9b651b9b69a46aad89cd29a72d1ba1167cfab) (s 124 (s 86 (k 6 9 3 5 14 0x1523dc94b7af23ee96cf86a9e940a64a05ef74d2e89b74bb9029c9344a1d16c93a18666bb9049fedf209f294ee350029a2a2a081d0c49d9c9ae4f4827f3249b65d6c98905745b24ef2ac12741898a91e5940a5b2a111f74b668953f8691253951ac29f25e6cb34649d13e741d0d11bd2bcd3f6d072724e174bb904992eed6857f9a27a32dbc2d0d060962200240ce6e96ca24c94f841d29f88e4ae7c727a492639bdae5284ab4688b6538e6cb74648c5626d310829c6d25ff0d1cda9f6cc09823988f55aa7db30429e97c98585c67b7b8db20385e1a4b84f1133ac2bb5523cba2fc24df5743499a49dc52141ad0b9260c8f4d76c8b8d093d5bbb6d839b0ad7961b04faaf3a9cde94b4db25ee9b2bd2105385f3ead4a6f424e062cec3a94f15dd4afe1c6b96cef3aec044124019250f537c685fedb6f248c8934433239250e06a3) (k 6 9 3 5 15 0x2916e5c63d8e291bc974e406289ed1ca24c4bb1bc8859c8e73544dd81b65867913c895493316757c8d154f0b271eed530d8b7593a02180c4619448d78ea6d1c0b9cf1f0248e304977e3d181e9200230ce6db08f55b84a27e7ce9415dba9f3a1cad21c8e17cee38bd4ddbd181d0dd4f3a9f3f0021ed9adc8de715dd0e5690c2a468f0e2e8f0a18530c06b5967b207aa5c6b58974d3f7c39a04f4995f9b280c93590a7c7e938c4955967486f5cfb78480df8a920e381c17abe7224adca12ff5bb8e56b9d6b6515a3850481b74897627b6b5c8b3aad877dd84da7f6bccf375cfd32e7091664ddada2f9a9ccc97eb944ead92773da0a7b48a7cb5737dbe997301acbf5c6824e87d1ad26fc93166e361a8c025ad127cc25f9679b8d059d570a07cad9238f5497ee7a9be334dcad73fd35ae47d5ea47ba5c21d55877d94c0ae19a62052c8fbc439a2ccb3c322f568ad328651de3e9814c89b0c0689f08a7e24b814d16e911692ee26a9e242e64a948a729402cc6bacdadead06dadebe59d0c76cb70a62b48bf046645c8c9327bcaaa0d15811752c47eac3c75368ea40351ab3)) (k 6 6 3 4 10 0x32a159f16a8449d94198de8c2ad6e5ae748e689009d8ceb5c85752cf4b14e55c2102b9a6cfcb5475dba5dae25c29bcc09f67332ceb215c9824e47c403)))) (s 88 (s 130 (k 6 9 4 5 17 0x18366fc2c08072a4c4f03555c5d613536dd38c8675fe4f88a358b5dfd11c03a8dd924a1c2d4d73c0605a4d1569b4239c90062a2792d49be64902911752832aea500949d737da7c924ae818bb6e8179db42892ba2a739ad468314920867c09b259d7a982ea723c960c8b12e14546f5123ada77b97593ac015dd9be6dbb66dbb969b408358cd91ab5cb446ba180ed237bb1172cefec90c1c27534341be5dba2c472e9586bb3a9ae5838dd6a4743d502c062583a913a0f141baf07ab0913812eb85219d665535dbc25cb84a9c68172d8809974301b33167a93bff2298ae24290677913c2b84f68723019cd83f0635a383f3f98e7a33327d1432cf37b6fb102980dcbd4d3345f752681f46b8d89dce2982d0592ef3751dd1d180c79a937ae568efdd735cc4e640b5348a83b39cb879ab5b978922ac893acd0e486b3af1237a8f2f0b6cc4fa2aee913148835a81270b14851660aa3a1e0d868d06940cdc491e15a34da82772d468d76a09d96ad6a3b489d69d9d0c66b93b00b01e6416eb9231a2701995abde4079c573db8a3dee8071309b25973158e09d6946a4f8619c27ee0b70ab989cc952a1c0cd620532eeb526082f0c16f23582e5dd68a7059894af0bf5abd6940ef59446e59f3a2a9aa4f060b83ac3a4431a3cf46294184d253e10d7234e46d99275352853ddd39a8d8ae59aaef68eeb9c438e69359be0f419af35260812af20bc9ae8b24a1bed8e60dde39d0ccb5e16a3848d75e1074b22dbbe6db46baf18989dcb01b73) (s 127 (k 6 9 3 5 17 0x3204c2650254d024d316de52a681722e0c12ce6cd719a87d2acda8d82abc6840b2f5a4d5e684d49f6d1af8b579b66cbed96cdd6d098b6d26810a70cdc3ed4d0e6f26987c69aad5625b9659e2251f281176af22ed5e831c9338e6a399aa3639e24a774b57b11f3c506256691df8b6abc801391bedda9a09b95cf6c3712ee99f196afa2e2791be49245e16ebfa5cd1244f51f1709baeedd48c59ae57c8709e84c1b94871d6499a8d1ae95d982e1681355b61a269b60228d139b602086c56b3e3b893644c1825de41abc6842f7af5af109a9399a279a52f2cdd0a769cd66f1772619c2e4c8e61986f8c5e67c519661bd50d72db843344f02cb308cc689e59b86e5a4d29c69523654695964f989d8a4603d19ae1d89ce0a9c12cdd6fabe4dd0800980f8a3766690cdb314e0ff18a4c9408a3066ca27c170b4813aa72f26e2a56049180d6b35a197db1c52e8300b009dd62943cd709ca48c4897b361ba5774e967bfd5d755b07e0cf986432a4d94fbe0f66b374a258e0b2bba8792feb984d0609efcd970604feae9b8d944fc0123cf5ceda3dcaab052ffaf5b3dfe999dd335a21ff51dd9ad66624f9836877e0d66c4baaea68f1b6c73ba76b726c734a3e0b1eb02759d517928d8fe9ae134d692ff8013ca6bcc0763) (s 133 (k 6 9 2 5 14 0x6d9a35b0df0f0bc5a9dc789350266acccb6c97d95bc98e11685026b882fd98a42845b961906feb208625f1288531e0966bc70cc9dc859d0c53141292c6b14a942453c58ad21dc764b42709a1aa216a4b267836e9224f218b438b71a933ac322b616c175412e2d4bfa86d34e370a91c10d619a6e19d1864bbf170b61b8892d499d685fe453c36624d12d72cc14f0c4819ae68332d7b1c12c97860c9723ada978124f2b47b8332c966fbf0596ddee048a33316ed7613eeb9ad0c492311d642fbc82159f28773d4bf86d77024e1322e9af346a395b0ddb2b59a6586993ef3eb9c8f36270119a7f6a5e44dc1a744b87a372ed35413718b5d2df7da08f0fb5b6fbf15cb823adab5e1f6f8b50b76b88fd982a38e7690c8375af8b84d290ee3b84dcae0459b7db2e4ab81e669fda9cef31cd4695d2af3d1a9301fab571293cf8ca1982c5265ed7ea3535b2ade14ca0482ef22c12d98cacb059260a5e70dc6735f244c1682dacd85e7c0a116354147edbac5a3c514cd49a160b6da2026a986e69d058672309a6404da9a2a5e042cb574a66684bce1c2473f4a39f6ce3725fe6440e6fb9e2488a2bb723c48eebae14aef8e763981312c0763) (k 6 8 2 4 13 0xd48dea5a7a045b1eb336512c59b0d5e30d1e73962167c3c4bb782e3fd58bfdb0b7c53f16699104c5b8e546f439cd52c999254e1bd13c91cb6513b9e0a8d86dd04ee78f3e1926c3e49f34f072c92a3eda2735b2cfa13f19c8e885980f468ae72c8b04fe0e786648092301ad6b346bcb07bd0d5b6a9cd174e35bb352ecb572f532322c4bb0eed057ba225999ed12d468a896378291723652aec37d0ccc16bbfabdd2c4b72c59ce58852e7c8d1a2c33d52591ad7c3fcd1675966c7a74033522e5285291542c79f676bace9e80736a08ba4bf22e8134655a9cd02b8d697d94191659aefc2a0e55c00d2fe8598970b0477fad12164a2c6a00f8763)))) (s 86 (k 6 8 4 5 15 0x26cf71ec5b86f147409d4da9be3ba20e265961c6d34d20efa53674d34d928124703b0da2cb0328ea178a97c64d925b2b0ec9fa7cf472521ad65928fe2c97a6097fb486538da22abe262a594e6c1998d76bdeae59dae174f6ac33e78d0417fb4493b70bff049439222ab68f44ed58f6b52f92b9d8aa7351b101195cb1e6d92199abc82972b24ba62bfde4943167eacdd09eb01ccd0262dc7c87e43d1ddb37d50262cea6a044dd300fb67b92dda682e7bf4f55aea6896034e7c4fe6a1e59adc69b29827468a234ac13a70230dd2e52848361d6481263e6dcc54076736b0d93d80f301d0c723dc966992d639168981c92e9e2077ac2b) (k 6 9 4 5 19 0x2a7d64f9da4515cce4362c46be4754d920a47559d7eb2054d26931b483fd375a3df393dcd41c247be2dcc586db4b6262d9124c073b46a0a322c9380e487c3adcb8ca17c46b54fd41695c588e968ee72622a59afb7eaee2070aa2154216602691fd9a1c0d06e349bc2851ad1217dbc0e1988619ab1f23ba64dde2fa5106fbbec9caba277a1aea77cc9b98d26e1b44baae1716b70698bbce966dc7e3446f8da37aa4b9c8d468de84e2e49fe590b9b0c524798deef477ae0b3ad72335eb068e81ea064b7dbdc74d316d4023cdb478cb73ba0d6c369772021b2276361b8881b0eefa844e09ff22c62e0f2a97b01be815d0598d723fcdf704b309587c5d8d83d2dba70cd737de892711a8e4869024f754fd706f99d187cdb48cd31574b3eca2d8465cc978f04df7d211d56e580f47536888e2083a379117785baf0ccb2430dac4c56caf1623618a58e6b6af226e0d705821b54bd488202cf18d7609869d89534460351c658fc7ccd53ee944d12357963973823af123782a38ca9f99a1c2dd36180e46acc163c8454536c37bf5902bb04b9fc4e8826b8f46b358f6b23b510c7c7ebe891a8d86967c1295c7966fa621cb018b74b37fb26fe2c3393e31b6198a4db918d64dd2cc218689251cf8e59d62b4763c90d9eadcc804e7473e4a7c010906b04d80a0f145bf8c8b3192f9e95c747b1ea967c5cf17c1b27d0c52a429b2c35c8d94018618f3156552d19822e769f24923f6f173e30c59e388afcf947a2f1a2b01e6f5c0d6b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0xa01400000000000000000000000000, 0x20000000000000000000000001fe880880000000000000000000000) :=
  (s 85 (s 87 (k 6 7 4 5 14 0x14901bd78718ba5b3c474a4b669d594ef169b7c51ba57964a8deabc481de8495da9865f6d5a2377c89362c06ea6bb196230278bd16ec014d9f6d0234e913abcf694fd6b4af102f45cb718c4ccbc468c3f88d14ef12075065e207550afab119074b3e97d6e6c987c09d79933325ba9166c362e56f5e641c30fb64400ebcc8a7705b5720d6e8ca68f1c8b99ad194d918d3) (k 6 9 4 4 19 0x57375bf236bf236dd7d7b8ca6a3716eea27916f37af71eac934a677a114dc4817902011de92ecb375f24ca6b16058ed42d1225e8bbed0ee05d5c9272c5b57a26ba9b6bade48b34cb7da67d97ae8ec624c2947893272c4ef32ccd71640f92c7b8b1a93cb1751e4d05bd4c59997ea0df587906face1e2dc4966e76e06ca36d81189b9724c06d9f829f95c753459e8c8fbd464c588d2d3d4a979346a49d299ec4b1d65c6d580e320765a85d9725ed979ae4bdc1fd9722e8641db5e66699f36ffa044e7237f7bc0b7161ab948ff40ba7715423a22c79d971523e96c8478f302a1e2e5fcb5bfb21166b7e8698cbc8c3f8b72809c16d5ad3eca2538b4edf7afa9150d1e764f93f4e611ee87c91be09f200ea7be508b26cb48f6d5f0d5337aa9d669d23cf3a9cac846a90d6fb9c67804186d6687278e453b81fabf79be9261f7afd407ea5388b226999d6d592d2cd07359b65a0ec5a40fb354e844a0371c40ad6663781b39db63d19375fbeae0d6680f5755f99d6b34f6cf09f78c0ef6302625daa9e142cdcdbfef704b29db2d82e6988d7268b3dc19b9b3b8eee53b2ce120b6ad3337a03a3222ed3a99b2e76a9ed32293fc99bacf30e664f5d16699cb939a5ff703f05e4d59a457271330592ecd4166b2cd829a40e849a7ca8dcb11a259565a56a913c470da681ce9c724e4b)) (s 89 (s 133 (k 6 8 2 5 13 0x4c89f63bb563712c94d254b1f56994512d696585f492e4572a6677338cd084b25a27b9664c5dcd82359a8da070ac671b50bbcb974b7d24ce86d138165897a309bd54b6596476e5315a4dfaa7365cb3226237aacac799dc3d102f42b2ea71d17c982dcd16cb6ffab4e8a29fa65bd115375b0d8dcd759fa71b9d782d3a3de893b92edd5d70186e729dc976e4d409605d64f374e3460663409a0999cd83be4c3f0b5c9b56b4e96a57355175d53cc8508d51d2e5722b21479b9b67716ccf36db518e6d16ab785a54866e2d55b9a68ae54267209f745873) (s 139 (k 6 9 3 5 17 0x37395f54a9153acce84bc6d269f19d2cd69ab2dea9a366bb5ecb30fe839c80ce84b4ad96a1c06b75224deefb4a306db55b8567539a2fac69a839cd255b856a149d2d69aacc077ddf226e1475d8ee86bf31d6e795a76ec1f9a0cb6c1e88adc2f5262b4b58fd04cc06743cf863b5fbad3d37cde6da973912df805739b57e6a381b1b787bdf7285018693351acec306626e37b4cbcc98fce6bb5ae4d50c8973911e1361a251b44f4ae86f0df99a57be84a771d2eeacf2b55d995ab94acf0f09a4d49a95ead9270df9ab307ab958e13c5ef0dbade4696eaced6a5362c0644c76d8fdf6af70a3933a52e836d3ea90a679b6fe922743060371f27695be5e8aec567965bdcaa3d2acbfa54b5a727bb829292ef3239b9e63ccf681f6bf4f964909b65e851c170fd2a925df94dea9ca01a0d9a5275f64159d3cdb1b410bb25189763cbe833083fd21f86eb6eec1e74b707e6b4e82a69ed64b50e14a3cc8579705ab46b3fb8425d8ff73692efd437783b25aadf28d688507992f6de5b8f37e6e4e298bf7a8f2b5eb7397a28af387acc0e8834acfe690fd69a356a88b9be7cb19ba3f405cca853ad0b6b50fcda98adf214ed66b4186b5cbd0b9f8fe8a6f9f2e576b7e7b97251e1332b41e625817e9ba09a2383d1256dbf60b09a275a7c20e8305b07bfe986266a4c17efd3432fce89dcf6bb7b21bd775f9c0f2fbadf5689dc9f99333db4c13f806499dd58e6bb5b73abbf07049b6ac33348afec81340889a4c26910692b41a91f99b6041364d6144cc66e532b46f9edb5fbc3306f9f0cb3e7c32f8fb76b198976351d2dd5afb699933bda0dadbd26999379cd139afe6e730fe9819e6734ce69f9fadb7a2605a2ced8eea514de6897544a675873) (k 6 9 3 4 16 0x55c074aaaa3cd547be6489f5355dac07b9dc817d93ac66d67060371f2d1c6a49e9baa2165f988920d017358cd7ef874606136cfcaa2c86e50e59c60778188db6d1efb4782aa5d260b19fcd52a661cc26cf7caa3ecbb1b90ff75bf925f24d46534994cba7571f257be0f5c83fb524a67c45b8f94a6b8dafb5c763966b3e216fb498e2c60fe66e1079e0f66965c834d7cba73e6a3bbee3e52e1afdcdb0772278d95b4c0e7656351a0c8bccfa6d807ce48980f9426ab79cbf3ba924802e6baee9d01e290ae0371b2dd5b2402c6a828e72fdca6bf7427d93a0194e35273340f7ef3352838a4c2f9c9d73963c07d900149c9de0149b8f72178712bdadb1d805cd6ab234b2420e25bad12a98736da7c7ee27be44fb2324a7a300a31fecb742ea326f71d825fa65bc93418f3f4be7479927f91ffb277cd0777ce8e298504b7cc2e1e8ae140e6b4ed394e7b0a5ce69f3a2f7227da44fa299a45ec9ee4386db51a0c8b2a7491bf6be00e297414b40b750a3a03e5549b8c521480b6d1d38a4d464983c0fa6ebca24503cf88bfdc0fa2ed9a20735a6e05a2a3a1d2e1c66eb3039d493b553c6bc9dd761bc80bc03875923f7a9a84d46a4e5284a9aa79f146839a629e4f7337592b372aca1c710b91a54065b8feb67536689cdd80598d4381d080909cabed3a5a1f00b7501b8c576b82d710df454d11aab8266b37e6537466f50f400a19b8818ad130064a345a07ce6699ac77e488729a1f00b55a5bb426eab5ef8e35263cf2faa5ce85335aa741246a6b3e217036c7ea14be0f732df9225ddf70f516a741917c3))) (s 87 (s 73 (k 6 7 2 5 13 0x72e281f12072586724d268155f448a15af2c76bdb14492e1788e7965c4d0ca93a512fea94d5506a9c79897630e7536950a19e2a11ed9272b0ceab09a87cf315b25c090ca2e331b406b3547a332f1456cd0592b0cd79f8d92f9986755870b33ccd6d66eb12a2e468b00f6e291299b5eb0afab) (s 79 (k 6 8 2 5 16 0x1897e6501ea43bd1406e37e814f949aa4e06993ac0433d5bbc4a6f6e1e70e8c727600f5438a4c48c5b0d6a00e1c6a926b23b61a028c399650fa22c856a354f6b35be40b5204d01e13756a30f92c33904a1784d51873bae79ccd6aeb361be84ac4ba5b2127636dadb679e27f98906996468073a125a90ec5bb668b435332c66aa5cac887a2df56c92b5e3564a07d59ae39986f36b5068dcb2328666abdec9ca46233cb773a86e00b299122e52b02186ec69994af70ab2dc84664c3) (s 67 (k 6 8 2 5 15 0x25b38839adc7a63c647bf5722257496bd29f568adddd9b8d03a148d02e14f5244426bf52d7b730ac96ce4aa4dd9c4d1ee0726ee5b164a04ebdd859ebdd84cd8a8bdc987d2f2ccd31dae4fb5cacae7697b5605a2b77859bf101f5f97dfef1c7dab350b503cdc3b36ad7992c373612c372c97701c9301a59038529362c92ddd86b5763d1aa40ee7aa48bd85074d7bb3c192d9d4e5bd6aeedc76acdc6532c6c495aa579b568c6d6be6b25b3a8db9873) (k 6 9 3 5 16 0x4b53ba53d48763fd86e43f4ae34e565469b4db1a5cc37b9dc89feef69789f468c219c0f1811cb9b1caacb8e50343981329a35d848ccb543835ccac68d5389c3c66816e0130fc30b98cd03f1385cad4614e22755f57a2950b1205b8ac81c4844dd9c4d22eb9c2ccb41a02f82df6b92a354f571636d767e5c8b1fab97a4ad164eb05a940afab19afc19a17d26f8a3bac152f5e253b1a0d5ca5e75b161cdab6a703426bac379004a23add468a30e683640102b02d5c18adb2c5fb921bc8c9ee174a14fc168d3b263b49ffb965a41bea25319ac34663df368d34baaddeee694ff0f60f2745c0daad562e49f2aa43894c0953d4e475a81262cc96f922da2e973385912af99b0775f66164462c59f2a8dc9179aee3ae006bcc66d9391931017abca075065e0c97ab8b07ba0d3a5261719227b5d7856d5b3361b64d5b235069c92b694dae7b96be39a1f9a64b2958b23335a84527fa6679bb3baf72d5d98c3b194d7ef441a7a6cd9c7977b06be48158cf7cbf2cd685f576b44995ef45a10b32ed53377a658735a2e54cd32667cb2b5af61a2edccaeb6a685b1739d3ed137a1a4cce6cb76056a0464accdcb9433024776cb0d11af751ac58b2b73572481b231e12bf097b95f2b5761e8c07aa59e532dc88b80c29afa4b5763e8e481cc1b73)))) (s 101 (s 90 (k 6 8 2 5 15 0x4cc518fe9223586e64cb5a9fb30544dc6d96fb3ca635da2f6246db514798b00654c92c37075937ca8a59a0084dcdf22422ca9c6d9bc0091180515d16b536ae0b2c8b794e5043be5232a745b0d2e29d08a6b85a8188d45a9a24db744c97b2354ed484443e40ebba87cd5138666c95a5c0231759639510f5c82a9ed4c08c7ec9b7e8b2a28ec68a38c36126c6a342c1a28cd369a45dab24b5e342a0f3b9a54b180c4b) (k 6 9 3 5 18 0x4ce259945b0ccdde07b7316a16a90195371be92cf4d5af29ea5a9aaa1fa8048ca9cad2aec3c646967cc3f2b60ff5fd335d89813c5a59fcaf346a4335561aa342c0832562919535a6637c8b33ce9205e4650a9d1689f6f348e14748926a97a29e703559b00260b559236e816fb742c048db8ca39e6c34c3eeb779d4f361c3301a3de84f7614be59ad639143341aa512879d4d009e62247c311ae1d5c05e84479f39a2593aa43815c09b731200eccf70e4378396f42fa2026a3548002f8311a41d619108f1a44b1d4b53d280c96a952f0ca885b8dc1a0c4ba500b40420acadc0a5e5b916a4db9d80d12e3bb6668b44ba2c06b8de3892962461b576345553ae898005cd1220db6a1e2a0362f320788caba2957660d391addcf8751c00e3794e80b8ff7290ce380079cb3ccd378e43725b61866d9391d0e269281335a845ae0c86e04a672238a4f946fa87d0d07c339a8b431220452ae05c17cbcbcb4cd471b58f71a17d8d0b3a19a03c06b5bb81e36bf700a3e5508442d132b43c1a0c4b5cde5fba1d496357b8f7506a442c7bb3dfd38301aa9d7c3440e740505b5795f2b658abb74b4cc0bca61996d43d0655c686b40bc30ab84d2e30d19acd626137782cb3818b3681702d030e1a8d53e645bfb339a2df1245c34275dd16e070ca8e69d16ab07aaf2dce8a333a2cb39b5a990e16f1c61c36accb)) (k 6 9 3 5 19 0x234cfca95b65e4d4cf331e65385ad7a56e14264b3ed432b2b1a2a2b564b6d6ae6b9a20315b79b1ce973d9dd72ad6d5d2b9e64dcd9992d9e0b67c8eac56b30cb8a70a2c90ddca9a3311b2dc6f37782c95c6ce479b842c069dc6803a59a8dd2acb2571b421f5625e3cb941cf52b941810cb71b6732b2c73b7352bc8c9689229e26c8cc6e72a3ddb854d19b2d65b77b06e705aa74f2aa1c528560ed5c806dcf739422e6a1cdd54e14e33a22c4b1a6996ee596ee24519d59d32b366b423a24b9c07296efcb50f00d5952c7d5a29434eda0deab9ba30ccd5898d146b5e2361ca72b1543cd6b17edb9580e86917d4763b2dc6aa5ab039d18d51c32ab3385ca549c909aa5a9db984d02529d4d3667b923fa30a9d8f131de1981da1bdce78846ac5796cd1ab519d31332e8b4c82833528d35da94943c3112a59b626356a33ab38207548d26f51e5ca4e986e5e0d223770243dd533b4810cd46998613006eaa712e1344b1a6135f9446bc0a36b5f1b79bc731a430075b49bb505623b2c63b82029cdb9a5c82c01a6409f28584dc38d32f1eed66c480362cd6e28331b0c0209353ae532a76180ec7a3e1a0d89be5e57b0f284e55ca4749ebf4626792e8d4685a92e790578154bbe500dc357899a48d32f4153c9a4bd4ac09069170a62e04e149d5e24ff1212fd2f02d1e2f9d19532cae40e95a64b7e9405d666f03e56be4ebacebf301f568e8e698974a99018974c9b712c55af9bc43bdddaf420b006a1cbe1c93)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0xa01010000000000000000000000000, 0x20000000000000000000000001fec80880000000000000000000000) :=
  (s 102 (k 6 7 3 4 12 0x292c43452f9991bed6beb6b173bdf9acc1c341a89f38109fc1c6b95a513d68360e17b576341b2349bdd79d28359a7879d28e3cc8deaa17c0dab82dd689687783785b1ce60fb077b570b01c6a4e4b) (s 122 (k 6 9 3 5 19 0x74fc7a2448f3aac38c3344049416669b60deb944a90f825e9e142ac66bc73ef95b8cd237f9c32178162cc19a0283d560f91eb45e8c46f510f12842e71d26e9e0505e573b6c6d5bb325b0a07cd7b8ea5722c4b852a6ea8982e8a66a1749afc9a6ea094a3931a22c4bf53c8568449b34221ad1323e1b8db6e0769bb104b5a566369b6fa962061246ad0a84cd13a7b8e1b44d0693302b7ec0dc9c1739e583f4b34c1f674a77ce66a5126d37262934274b5169be1781856fb4d473eb982ed9b6d265a5c80f7e6c4c6b6ad86e5faa24cc3e8351a5a4cebb2932488ca75c26d592b5394a989382eeba0ddca0f2e12f447aa9424f865b41922c3b034ca57cac61fa6f63a2e16e108b7ae4be573a2d73f0e17942f1a02f55298b351b391bdcac09375c7ea93724a794f5fe4d3218a06a91adb6e258921a9f0767496209fc24989cb34c9e945483e142bb1b5754e7285d4b80d13c1e4de06f7a0d7188d83c0817efeb69bfb3d2ce6c77ddafc13a5099ce709a93452bbf24f6211bc047030cc1ee5b57f5aac9f546bf46bd62993d89c7e358994636a9dab9d799ab5ee741b0349798331ac101a279e75326ea971910664faa0d7237cecd6bde819da58b1a396297a4489329c7eb456dd530722a66d5ae7ce94aca572271af3b19d3) (s 98 (k 6 8 3 4 14 0x7c91c92ddda82846f8ec7e344fd39a89f6381adb7ced499d2c4fb18248654d332289c6b5f37f821c16ecf96e9fb931169a6839302b25a27e2d05ba5637e70ba789fca3564d5c0e6b15b44ba11bea27d8fc7ca4789ed5a5b8db69a937e5f3e940dc416f5c96235cef990a47ae66a255d49e9ed5b2853f1b6b8db9fd789d213da8174f7eee1b9c288df3ad7394cc0c2b55a344ddc373b1dc75c09efb446c0e6fd26aeb2e2cf01eb46c0d37382ed6a31af7e7ac0d1f18cf44f2a3f76be4695169c7a5a93aa7934192c4f04e90274aa9b2af37ce9fe20705fe4174b918a9b29961d36eb34b3e2a41b30d75e9739a639debc6eafc0ad72e76ad3fc2f3b19d3) (s 86 (k 6 9 3 5 17 0xd1a8790a7bdb27b5efdf4b5c9d068b5c1283547458274f3ae8b471ac2a4b0489e940bdb954e322c070bccda2efbc3147ebe364b7604d53fab566993dd9c4e97c49eeca2f09e9655d8679e6bd193301bb97ef834f5cf8c12ddc2be1b28579e7b5fbe5091295c06745e2d3506e59e135d69e568b448c2ae24f920c6ee596eeb5c32c82419953a2aee817901588dd1896d4ecec693fe79779cd16e73467e4f8a989381a404b6aa54a6837c3f02baa6891e5af173db8cf2aea6bb2857a222c4b79bc5c6f44e9d26dced603382f870b814fe1eb3e3e5ab8cf87cbf30ae4ba5221ad33c609f454a4ff13fe824e7689577c134cc09c879a15c99e79da69066fcf01f11269f1a037a2c8b696ca14d5d774f3749dc886b4b90b9d1a51aab8bcce9b8e164faa4ad1af1a5346d8d92c2fe21a42fbe08df6ee4f86490be0a4f13c169539a7aadb57988d83e4b22ec947c969b7c9af23479896fdd2869925e116e335a21f3d95a51d6612d794b693599542fc26258ae1fc2f4a754c5986746ad6ab5482d0e7360f1a93fd46aa9cd749a225c2252a9e0da6ea43cb1bc79eedb44bc269445f3c4725856d582d4a6af13184bf5023b9a9983f873ccd6a52a9bd6999ef73516cdee2866ad5c178b6eff530f81279ad3f5f094d29bcd5478374e04d226ce312cf681759b3cd15c69745a0d71a7852f33a703) (k 6 9 3 5 16 0xc5a244dd7d794edcd3c2970ecbe344c0e0b35c1b3467b0cdd6e67c289b7e3355cc17c359833d1be791c97d952e358207e74f8e5dfe3b1b6346b06f026b62e331927db9f87a218d1109aa3d62cf1d2da2fadcd973619d646982766eb386496e368bc660f27fc969983ce9f588d476354e3507e254ef542bb397e78506a94f05d139ac544f13f84a22d9aa602af722c26bb7aa2de54cc688e1a8c1383f1ae27bb7a5c0edea98b39da270243a0d86eb533479a94d60c3793c2b6adf20a34cd30788ce998d11d444c9f35daa19ad3d70341a34eaa20bc5ae293908bf5bad83e45533513f80244f1ade6f9cd5fb89e942281825fbc6449a8e0b04856b7919cd1af3e2a8d49c969911bfdc8bf5a22ae24f2868fb7d549f6914333678c26d1304bf307aa752351f09f6b9a66dcd6794b9f3ecdaefed28f0625bb371e8e568377245539b383bed1bd4facdd6a9d1548e37af1c264b12dc7e641db2e7b519d1253b5a23f773ed79e156994e9c0d090aa406ee745065128e4b12c6986642936996076afcf0e4cc53c8d535e39d28980da28e78c99c0df3e96f114e85f867481fd7c341bc853852241ba9df9f88cbe689e1cb904ce86a93550b9d14e25e2f6eb5974aa51a4a06699526b4e8a072588ecb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0xa01000000000000000000000000000, 0x20000000000000000000000001fec90880000000000000000000000) :=
  (s 94 (s 85 (k 6 9 3 5 18 0x1505a2e2d7234cd307d201ba5e38b81a8c32d79d27089492e6b5367944c426623fac16e3558744f9222629f976d13f83d64a47a7689637d5a7c06fa848a7e414d5c960362be4d3db8c03a968f4869daf1e3344c4e65e286f842cf2634d9ace1bd00f56864db6950379a0414e304a164da1a6db81b822e4b35a7941a047f5a8c199a532dc15bc5a33d4997f37826729e11988d96011295ef9a13e32d5a5e6b49b752d70467c591f6f3b47be6af394e948f353874a3dfc68cc482323e910068914665d5301b45d79ade6ecca3d95ef3580446ae32a346623fad861b716fad6a7e7094efc5e9719f1928d2abfd38d59aa3d666961e3266ca1b46bbc7b5b27fd117acd46f96ac1327bd669aae97b0e074378e2ac4e95574f0179d5069e4d9a5127c9301b9609248ed22e8fd5467a5b2e28de8ad3c322a640d466a6bd5ea892974b52cd4a7694f74a00dab23ecad061518ecc6ad3253f66f944ca018df2d23e028d2d46851d5a8a7ef5cf3a2c13a7bde2a87e9000a6ae922da0ed5b34288bd2519ad71a33a5b4a94d06937401423927f5c65422a7a2c32a730d91758bb976dbfcf592bf79c8140d47a5c0de19341b89e2bda2d468341a89d2de6a173454f2e5bc436fe928f125a727cb51c2856d5c9763) (s 89 (k 6 9 4 5 18 0xea3dc13e5d0d1fd345ee0941e822df6b9ec2c0572cb7e51ae69bab8f08445f0e4691226466b632a6eb7c2ee8419a800760540f602b651ae46c2e8e881283b045a296d651ac02f384cb79a1f0b6ad116891ad06db509399a0d605c8d5abcbf71adb68f1b6cd301e8cc85204291e6db669857c3e5a38ab9703d06d860ac79aa832c728114ed16a93b51ae69f2a1f411654d46081d0af245cad20cb3406963720d14f830e53a08b8d7a913d7bca746a4d17409fc20fa4791389fc08bc2f1d06f9d180dcb8526f39fa223f32da37d13f820f40f7fa81ce7ef43a0d26e8b6fb86619e13d1de57980cc946eaa5de6e8c98e31da026ab301474344e37c8c15a03ace1c2896e58174aaa35acdeae4b944f70192d438109654b1fa4403760378658f2b41981d46936368510bc641335179426a4dc4ab81bfd2cf3f235a94038edf24a1337025ca931c153b1856d59a7852d8eb25dd12d451c8ec693742b3c7033bce1bf2a367227ca35b564a27f041b45c8c2b34eac2d8e79a215a2a9ec516ac3202c46de72bd0d52256e0c685743549e35c8de35c0b12cc6d2d23fa5293e1d0df00c6145e8deb) (s 93 (k 6 8 2 5 16 0x18cd0a85b4325443c2b22f122f9b11bd5269d90bfb0557273b48f7f38a4934f866b3b428a9f285eccc8b51a274f9abca9006a03254d1eac97e546f542a73b44f24e1a0d1695702c7681c76c84045a4d66f3900272a6a4db6d6446a3454f9bef2a006053900e0a9d8c2b6ac1b034a22804d8f349ba1256f1ed44dc8986d22d86634429781a45c8c93494a64dd1285b8b184d00a30aee6950c6d166378b87a3a5aa7b005b93d62ab4a2078a5347c910e0cd464ba2d6460c5272b42ba509c68db455a989e324de7245f5745e6de1c0d8a49361e2d23ecba2e3324937a52242d12e30ad1283b1e8d00e5b73) (s 87 (k 6 9 3 5 15 0x46b5e4ad7ef24815928d3462340b19b87d26e002b6bc32b52a830572e340582a54328ba1be2afa20124c66a571258d16f458d35541c2e3b45f832d192e6b52865856a366683572ccd1ba0d43f190cd3253f4a0265854e49cad5381f5294c4834e26b57e0c35b9b6d80bce368003e33e32a62391c2a0dc22ae2cb9b34160d72b45b8f006a355452981d9be4de615395a95b56b9a51601e8f4a6f5de469868d3152a6944a259cd4a9e6dcc938913d284cf1227a16a755a8792137129e37331b294a6f5d28a85ec2e834b36a44cd0680dab7dacdd284f259e6e30aec70a2df866d92e6b25c48ccc120bc5d812c5bb6d72eb913d832167c35188db39a89ec1970fe6937a24e4028e00f3c4e27682f15a85953a5a50aea999e166a37c0719acd02656106857a00624226d58ed718942f78db718694af8b95b23bcb561792ae78e5411ae469e8debe59c987f0b9ad42f4b91cb2b44f2a4939015f2e948a9a15aad13ca925c59d56ab44fe08309a2795186a374a11e8db68d36e6c37c917554103bc81e2cdae569705b92f0d3814ad166d911191a7241eddaa027de13251a69c8980ea689f4e8186f01a6dcdcb) (k 6 9 4 5 16 0x6f42bc37e615711a2c51820c6da3453bfe2502a57fe333441773097b0df99859536ac46857a4a1e8e972149da6ce4bf2a356dce944fb0b14ca9caa3167a972f8b48bfa936649120f3b1cae3667eb729618854dab19e8ae86a79b669c1536e68cf52dddd5296be4b7745abc660a4aa325c485372357c5897495c8b0a8a319ea978ae8b64db9c2d2a28d12ea316f8963b2d11952c8dcd19bcd1bc16062dcd50f22c12ea59b35866005ba245a8c93b276087e24cc36b8d26e929760036e6258d395a47a2081c89c06aef2dcd958e39fe0e4a9b1d98d5a933cb8deae464ac32a56f95f0134376b000cf52ccccb0db00d245b7069a8d10dbe454d46ca6c7f89f6654d460857ca21e99d2cd6e5e03d4857cbdc779256a08fc62348b7b146dcec745e23588d4df8e96d5ced15804c70b58d02eb305e22570b0cd464aa7f04a4b476a1ae4216e1b9b8d4047856eb0a8580d503eac8e62571394ad614d592a1e935cb2561e28de46dcc46891bd726a4b496b93b2625a8d165b89e16439096dcc699a9a80d1bdd0d72813cc0699d244a0c8ba83c7106b0a4ce30301a8ef3aa7f1d346fada44f14e6451ca242c1a4b0c99aad4c8dfc171135003c514d93cdc6dcec7c3))))) (s 127 (s 85 (k 6 7 3 5 13 0x14b55956765b380db36772d150f0406e0146e37d82ec7a305ae71bc8816d33c9569138e458fab31a88d717a74ca6587d5da827ab72ea9ca44e99078a86a3b1e94fd031cf947916e447db1e917d523fd0daa0b458e7c1bed8fca7fa7a0639f08b22517639db24feb) (k 6 9 3 5 19 0x152ab54b221612a1d89abc480f12e3563b7b3c642f56ff582b97ab0aa08982f3c7ebd1c9206d9f9487adb3b0fab0ca1fa3c486871e3cba943c10ad8635f2bed6666ac3527a272e5d53b1ef2af362d3f13409bf8db2bc33c96e6dc6e3f53512296af76ac9479d5351a59ca2334caf7aa4ae1e24b58f3cf46a5687d4d92ab12ec669b3fad5362d0b25bd354bc2f4b43ada97b65f8a72591f8d0bd1b4d5e59cd389f3b0f1689efcf468962dc6ecd32e38f5358f65a2c9b82d0bd8926d3342217a1f6b071a9379a17f2b1687b847470e73d7e870c746c791dd1d5dab9724745916fb5f6cd7cbb5f29a1efb5c6a372fac951855f810f5614df021febe3d1c0de053a7217a11c293767d6acfcb0c92a0f8f118189dbaa707d78af7ace84d4ac4fca3b34cfd7218b46a936ed7c8b8ec85a62a59f15026c72a25096ede26967c422b52d344cf7d2a2febb1a6695072058eddc8b297e1d8832fdf020ddbb2e1f5507f59289e342a5e70e34e1bb7725e623c4540bb1ca825aa50fc391a9972e1d6da2d79a674b0e9941fd76307668f12f2522627c13b37299a34867d7a301da7cb92a902ec3a4b1e54c4f28e88d5aec59a5a92be1d8d5227f01afebb340825bb3051a44d2a627bb782e2f462b68b869f66d8feb71829662e09e5b647286d62e1825953e4b1cd2958ad2a721aa0b94b1fc3f5bc2c3128ade0c389b04b1913354222d26a93fad59c932b)) (s 124 (s 85 (k 6 9 3 5 15 0x4a3dd73ad30c1207139e468a3058723d6e52a6889a68344f0a693048b82d79aa728e9b2c790037990589e49a3c641d09d8bcbfae940ee20f9125c2578355da0f04b2e648bb0ea9fd557f9f55ef25037514f8d7b92c1c06e57f0c3aa644f183fd603757e7a360e44b5a2506ed3a9a37e9301ac79104eb25d674a9e4c7aa614c06b1e43a912a98b371a0d0592d069172154c0beae120c34c92d7a37e8dbf0901bf7bf3aad6bab9c81f0be39cd5392d1ae40f5ce9c69a0dca9278ad762d17af41a24d1ad496d91a31553fa01b97399080f2834b7f89a6f66e4c8a0b79a234d3fe577b045463fa4c32661b504f3a2e9247dde41aeaf592528e08bb674b67b881cecf04117434666b586b1d98b4c194a8d94a99ad10d5e8bcb466235cbd2a5382dab13ea9fc806cf7bac41add283b8d23525392703514970e6dad069edd609654f93e5ae60f12b5148e6d724bbdadd546e5c9763) (k 6 9 4 5 18 0x66d50468b1a989d9c67ebf586fc7d77426b175cf1b0c27e37c48d376f336a8e5fd00fd6b1f85337e8699cd639cd82f8b71e8d6955af83f66e373615703a2b5625bb7352aec1dbc646b03c96acf9289570af078968f07a55daf83c0b76ff53364b3ac5429c914ab88d43f271bb169342b121d096ecc55a82ffaec753495ce4a34c4ff5927a3d489feac31a396994cb0ec7242f19b05faaf7e50ad8703554bdaf7a7513d87c7e8c960f42617aece5d5344d606446b634ce8d33078306f35a94278de9cb1ab392ee68ad6676a55c46b06ad19aa85739a45957450aec4e711b2405b57058cd6beabd85ce88a7ca4153a791b63c6615d0854e8b448f7b1c87f89551ea713e31af529507d9b61b6ae174ea992e72d7af3756bc29eed1bc282cdc699421581a5462f89e8d6a2243b10d76312dd9a651bde76f3b14d98d7bd50d8ae87be65ce720484dd64ea02bd5a566724d1287b8d1b44cc2a35f039258febf2cd4d6cb72aeb5ed4466240512d86eae2a86f046f91e654110d17725a3ad69990239261c2a8a5a856378f5191705e304035e7a70583a246f3ac1626bd534a34c5980e5245d4681ec984ea998d03aab168062aad6759a418234e82c725b962b24c3298b1426cf7caceb85d9a4b64baa21799cbe49c7e5baa64090593c56542cf207db3b4cf7aceb17443bbb4903ca164a5403ed9d930184d558e567459daf68f86f5988b42f130dedb21e89b2e1f947030db9406407185763766a9553ae66e2e33af2cd48f11f983d472006ced6bc4724c3d1fd6992213b1cf3690385f637666342f4ce5602c6fb561dad8e4b567c3)) (k 6 7 3 5 13 0xc9aa11171a619ed5265913e8ac78b76fc3a644e74c380dcb4543c8fb543efbaac42e17e83ad49de5abb30e88b2cd2a2d95c1d15782ec76ae146e4db64f1c6ad56bf07aad7d142d82c29d2e8c07f5d254bde73305a934ff5c5f6d2ef8c12e1871601c4ee5d53))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x80201000000800000000000000000000, 0x20000000000000000000000009fe880880000000000000000000000) :=
  (s 98 (k 6 9 2 5 19 0xf9d52a694db7eb85133fb7c39f32e72a1e6b5cf8dd9b645be3f95709ab04c8c126304db30abd158b03cd34d0ada6a031be7c7ecd145680fd66b10098d39e2a288f8a550ea5ce7c60e0dc6298c6b07525cd0b83e5b4d2638e72c7a0918afdf77b56109f16824d9c82198d499934c86dface98e44f49dbc2f21a85e1cf99cd02d3c2997ebe2c84ae1fc68f141ea665ce9875218de992a1cd4587b44f6c89e958d139d8c558e5452639f3a91e9f24812419b6659e10ec385339d3cea4f4d36f3752664c12a7aed24d343582784a4febb2e5656ab16ec50a69fbdab0af9711060c9e38fb379a67ee7f5a0d3685e4dd09326370a90bc7263d25a5d6a4c56fdf0424d1a07897036a986d9265d703554c6fd75588dc853bf793770db4cf7175c25c573318e44e5cb5ec111b973d688cc9fac11af0639d5362c066ad98448b980c56dde24c10863a51f2e00cc42e3219a61c2fe8d4c3d311e0cab) (s 104 (k 6 8 4 5 16 0x75aecaa02dca6cbb372f2c933c6da27f0cb2f5d4f97bb3aa68cd3e7d3da8129f2be10b814935c91fffb73a78cb6edf8781feaecf3d46c16d6490660911e0d4664c869d3eb5666babe352dbc1327523938db6b9c92f5f6bfaf97923471d53b2f54d458ecf57ebd5853275452cd5c293bcaed95acca2197aa0d7b5e29ada2deb997aa2aef75271debbb3eb11f4d223d7521977679659abddbfd58c3357c4d7a316565b77681290371b7e313d3e9a35a90c9aaf1feb067838aed5db852d5dbd26a9e24c9a974934e56ede9354fab1e0e1264526db5b6d533259685fa72ff4ad31679b3ad556edd52e582e8dcbf06a4dd6a8db6d51568b0f824ecf4603) (s 101 (s 134 (k 6 8 2 5 17 0xce5ee569cbdc847a34af1043d4e5eacc3b24410fc7a4cbf272b2a2d4862e9932e5402d14affafc63341ba5555be573cc3254d48bfc4fc2d22b609b015a275afa743b1a5df0664c320dc32accb26de769f75a623cae26ad31b89e6b0ce25ce769b79dab4f2b4cd532ac7fa579704698ccbfd10d8bc52bd5247911451dba12305ac06d6746fbdcd084360630c88cc9b2514599f3ebb4817c5be6245c86a737198e10209b2cc4795d5679a52bf28333cd0623446a71809048abb4817caf81f2abb1da55b8931aac97ac72e7ca25e2715867b487133e2e59bcb009d64cea344e0442634c4b2b15ac53b44012a868432b04bbcf18a2b2a7a3) (k 6 9 3 5 19 0x1944fe96231c1b215cb7013bae1ce356a97da6321a337d650bbdb42b6c6dda586fb2f47e614ef68b362d928b1788f2f452bfebec810333ce543344c32fceabb18562b6562693313e57e5a352e12fde890c26ce870964d13aac4e043ced3a75539ed2d301b55cd709badb227622dfb6dfe665ca9c335138f75f2c5c2446fce9508afa2643accf168236abf4dd6f96af8364af21d8d06e942fc963f0baa72b7a6ab5b204f56f7f61b6ba718b31c24a82b89ec2463d75dbf4279198463a4c4de4bd35dac7d51b36cbd71211e56e404eeb3dae962f4f5597957599c4d3d50ab3268d63fcb34d579ff5b129267d1b15de76884996785ba543d30287cffad896b14acc47a35c0116dcbdc8abcb3623262943d3026d5b644e5cb5d9ac5ad01093f7e8aac69e5aa5cfe936311b6e269b70263936fe863388f2b3e6997399d76e0626ff72090e8d132e6af4ea99ed6650daafeb2ad9355a95672ba7406cd9223cac867984aed6acae2ba4b8d33f50b72b2aca3ac7eb087a7c16ff588dfa2d32b5670972d53672375679d508d7688d56efccacd6993724cb8d8b31f0d9676c566b4d576a1755dd6d935af4ed48fef5f0bb58bcf2a36ac460f91f36ca9c28860e11d375ba679f0ec783e5e382ab2d7a43327350933c2e2eba1a6771b5f1e6bcbd1e3)) (k 6 9 3 5 18 0x9ba5dc80b69af896adb6a7328c64dd5a0d1860755b6184ae285f6352659918961e1e04694bc68d91bd4854db2c3b1a0c46d5f4427b3def5498e4ce21e99ae2469c0050633dba34261f978ecbdc9646ba1ecff2ca2a30d80db3f944635f00f6dcb5cdd5e58af2c4cc639e6f6bd19c97f9333a8dd6b960ac7b0f143ca9568cfd87375da47e0c598d499ed2bd1559d56257bade4d531cabacad6032e7aa5c454660715bacd92c92e68c3673582d74cf31cadfe4e522d2c598f87e9c3f3f60e3dab4067e9667a419a8d852982ac326772db341881fd2dff0d4986646231ce38e5efd304dab55c62b5a4260a071123f4a373db05d08c4ee3ac4c4a5705d0985a6d1bdc33190c7fa9de58394ef2c51820de40d713559e94af96cb386a4d57e94772f15b6d5745a4d903994b361d968335dbd6f33aa65904e5e58ac2a05da14d4975d25cf04e93762d6b0b3388e6814172c06b0c061910acd76a90ce499a00bb66800defb990f9233f20c67fe752b699cd9c0d0546b91ae476bd01bb4d86eb5cb35e5a6352765f8cc9b64afb563dd0e6b718caf3a17384af72e1be6ca1c9b67d8fd30d96c322739029a2902058373a3c532f6463c2d47b9b5e3a978b8b73b13ce5c29bd3f1eaeeddc886ae76c530b21bc325649b3e5aac1c18d2ff73b608e49dad5b2787dce599a4dbd56a9978e08d26973252bc86c9e270e0b65a57c83495f0b40fe2464345aa35b27b262394d8c4fb34dbdccaf1ca8ecb61a0da68d318e0a99313de2008690c7778e1d6842c10d41b56936cff219fcd199b99621ccaafe5bfdf888721993c2d9682d3065d07c35274a7cfeb))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x2201000000800000000000000000000, 0x20000000000000000000000809fe880880000000000000000000000) :=
  (s 98 (k 6 9 5 5 16 0x16a77dad8283bb0e69d735ee4d69d762d075e96c9bef09fce93aa133706ba2fbbedaae44e6b54e8fbe16bb24819a2d9626ed9a5a532c9373e52412af4b0ac1b5ea916f55d2bc298dc24638fc76a95e038b21669639fc8d62cf398eb3a461b3c7b96ded962f198f2ce9831268a6be5fe7cf90e4f15d6808e544e418bd13378895ff857f4df2c2bc2d14ab4f2da5dc42f7d0859a70b95f59dc2fe5856d5a29f3e4c1c085943f936ff21b54e062315b55e4190866321bbdea8d793742fcc5785b54e16d57838130b31d96a4c7269d0bc4e2559bdcb0d14d6cb63b676fb2f2e436b3623f1e2d51d9e5c0925f93ad299aa8dfbe482f11a2b0cf9a2f91d2c98b40934c9974cbed22f25ca9a7d9f5e0764ba6674f76c70eb957de0b57d531669935b2474ecbf354f2c2b064b4735a966a0993cca148e132eb926f27a67aa77e95f7f1f38e9387761a516799a4e99d66b4e88590d3bcc70e8df6daad787520af6b92d9327880ac39ada4a25cdd68137e675b56436d3b3ddcefceebafcdda2342c569977efe40ad144eb319f3a4c9e64c2fab7df163f373a0d266d9757eee3d2e92640af8bfc8d0b0296b5ceb333459bf305dbd0ac3b818d3fdb689f9556de4342bad38c498274fc9f16f62326699e2d796fcd4b14d77e1bf8daaf3327ad763f204721d3f2e4f2df9d7778bf3233a38ff2e1d6bf3a2694e6b41b45ff295d1e3d4903d2db690754927a5342df6c9ea43192636c9e94c2bb2c0b) (s 94 (k 6 8 4 5 12 0x7903cdb9e50f03c28c553e4c1dd2a14be4da51b89e02d940f81d877b2e726056aa75d46a5fd7e37c6817c296866bb59b77ccf77c81e95e954b3a744aa15ad392f8bfce8d33d0fc581930a80b0db40dbc9fa3d1a67d843f94998578bd4e2adaa6eafca3c96635267353925037eb934792d49c2996285ea4ea99642b8b3f3f5a379bc992fe8e9bcd71b53951bb5b8aa64b4db86569c9615a97e3) (s 104 (k 6 9 2 5 17 0xfce17fa4c8e549b4d02d46db7c734a4abfdd32a5f0f2327ca82127fac669a754f4b35f5be64be19a770f4248d3abcfcbd1c0c32edcd4f88354f3a7f5a65fb8920d53feb35a6dc8f496997ee254b532fcfeb7da2525f0e9492a79a5e795e8c47a05b0e8366b3e52db7c79d2c28d3034a016337dbd8cbe66897a7de5cbdf146a4db3e1405297e5b8f9327bb28fb443c8326476557591655feb57c8f8024f875e72c54599392ac89ee979a96d939ac5867468d67ee8cb96dbbfcb5e6a4c13da5dd6f1064df2e3874b4cbc92df23c5b0475d8a4fdda4fb54c809f05e634f2d5275c3305fde0b4982bd9095b5d2d71993b4ed5de65d578aec92cac0b3aff2d79df89fcb56a4a399b0755aa59f36cc261243a1070ac8685e79abe8b26623786519727cbc1b9293a4e31cff5a4ffe1e5f0ae8c9a9ebcc327c83aad83a96d6740b49877d57e37879619ea412f7f5a2d8aaa7823054eea40a13eb970a7873a6da14ab548e4fb214e06a47346b54a921306665eeba4c9ee27065d77393dc9955fd78b6ef4a34dc2f65b865480666b2dfd5399abad22f2cc152f6206783f2e4b02e2b) (s 122 (k 6 9 3 5 15 0x7b70fa7e5aadaf06a8af5a72d0734ab2b02fd5af64816c92e396992bccbaa623d1df9d724ef0ebb67cb36dd273b92686b5c69c360aab3daa7b11d746735a2951270e74f9354a49d02805d662acfa20b14b175588feb6cdcf42bed675c168f6108cc19f7e4aa4b99cdabe96857dac06a9f83623e734d5d0dda5ae0b6afa4d5fb59f324de6dbc93833ee6b72b7bb4d0a6d59734536f499eeb4f6f24dde7caac4605a90c9f65d69f79a6ae1416ab6fc16de68a5816a4ecc71afcda8b67b816c903c47bcd55fbbedacc2375b5575a96a4fad92b407bb3e1d258b86ae5607eab57abf4a58d610641b8885fbb90cbb92d70fd797b5eaad7e1b0b48f6b44a749dee7cd12aca84f9ee0ab288f61930fa330f352d302fb2aab4d4bc1df740f15b09d305712373fe95255ea99657f4cf2834e9b9eec5a74392d96d5fd94a60c86fd316cb56f4a04cbfd31709fee4faef8488eab02c1414cbfd0175903ea998f41377d7f9e32af76f9590c172326f77642887e79029d1336b9fc086d77fdb395ecb6b77aa27cdb3c33dc80990d21853bac0fb543e009c8696d11812eb526436ef65b77f8ed44ef36eb526a5af3) (k 6 9 3 5 16 0x3974ee99a62c4bd2cd69356a9bbf68afcaf25a3ca32abc5a481327d6302e93948e974963f0f31a812e790ce545f63428e381a55e96a1abe543c16d1fa0285377a165581783bbeef7a4e1f54c4bb4d0caf36ac32b799d538369a8abf25e764ab479b64fe5c2c605c0d0695ea9d1bedbbc53b581e57856b98ae92c9f29acf885d2445aeb7b511c0e88a3057bd57012ecc9c1cac66f0c2bd1639ca11560d4ba4e5ee4a9338cdaad054c2c472aa1962b0779c3810445e8555b576aabe59f30554e8dc2cc643867bd51ab17c3c5ae10de175e2e283321a238ac3219ba31ad7097531f24c9f545c248ee4d50c2dbed952ebc18a48629937262e12b44ef431690f0016559a9ad54e30419354fd78334ad3f2d92d47ca4fd6e54357e84b81b321a392f5593e4e575c6d82b5c2d92c9fadcaeb11d27e8f988d2afad04335bc3b1a938490d21abcd0b21abc8186449637b6d37c1e53ae977595659e177b25cab949bae4b31eaa66abbad03e2f92cab4a665e2b97e4cb9d196f0e66f1c3385a93aa2d6437094bd52ab33c26566fbafbce9f0b1fe54f05c3c4bfd4970f47ca8b4daa526a464c1682d9a52febd5c213cd553e4b9cc0a56847bebf55a23d8776725f97e3)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x80000201000000800000000000000000000, 0x20000000000000000000000829fe880880000000000000000000000) :=
  (s 105 (k 6 9 3 5 18 0x34bb7150db14c4b476ae0d60fd5da50fa981896eba350654fcb94d2a533a73350e6b03bc89d81660276ee4645499a25e568341920e998d142b8b26f0a83a960ebcd6444d61f5e61069b78943965f78995098355d89cb076b8d860315b23af11abe59852664e9224749bc482ba37cadf9549552a683a4cdfc5b96eb83d6e16e188096635a0762795ea647797025dad8215376715c2a435524d18ead73135862b4008cc20d144f44a4c97950be4c20dcbd12afdf090eb952c73378adaa31e9384a68a93eae86a1d48942ee65830a00252173cac183b34c64b81f25ee64dbc4441365a94d55889595826deab01c5315ea1da07226db40e14ca3cc54290698c89f5ec4d0692f6101a93ebf1fb04d23b3718ed43ba400d65380b12ed6a57c0e00baf85ab9eee05e2853fdee05b82c9970c96033a655c34b85a93270f52d1f0d52bfdc37b9b9ec9d1cb784af16ec8cd699f284795d3967974e503384abd18d68375013790d65518d03391c58a988bcd20de7935c20dd6a2f72f545f21f8a172e095684c1b24400f2b767c3b50db3dc55d9c2e8f86740c95763) (s 98 (k 6 9 3 5 17 0x1cd87edba9b506a444ef28bb315bf5b962a359a5dbb91771a825a81851abb3eac6b963c980730f93105de55355858327067bf965c94d5605b8555bc0230598dd980d84cdf23d689e7988da2e06b9a3e162ea82889b0d942b8b18f948572922f8463c71b7dd516be2b5c411782683b4da4d366906f2169be67bd508c0b1ac3688e5a4b879ea4a9e65fbdd17342e737ef6248fd54bcbf526607190f536c1153f231a933266973c1f225e89703446a04972983c56b963dd2a01208168a472598c06f101d03e4c417c9825571ea0395a07a0c198d664ce99a9ad53dda6dcc8434d1a6039f02f31f461c33dccbfd42c3b103c4cbe2436d8ea981ec6d8aae04831ac57e6d9fe89bf2d67c7384c0615e32464c271f463d252765aa6ab8174ae4bdaaff4c3920291b0e00aaa78a2986cdb49695e296fca725755620b3c4fadb2181a53faf12f9b64b2a9a560a1c17cdd64a444a615e6d25f8ce2ee4bd919a8144d2ee1444dc293939de80f37268ab423b998e4b1cd53eacf41a871c98fef91e4daa08aad16c9c6d9626c38a7eb487e8d84a62c6cd1691682dd9706394bc95c663845b9102baa6d36afa26da1584daa05a5cc418feb666b9d4d50b35c8e68b93559d7000bc4814df29023ad8b2dafdc4f1200d618841a91b681f4b0788570931993dc88c4d5f67e266b89a6a69b349b311c8fad12ca57067e520449674cab) (s 140 (k 6 9 2 5 16 0xa572aa42d71ea0dff30403d4a9b3089b89668df7b0d079ed2003e1bb3d5923a66be78654b833448feb475a873ca1f8a0b5186549b056727f286d539d3b4a9793c59c3fadb243d93fe836fd341b55c5341bc4667ebeaa92cde1ee34760a9c2d664b76242a496ec4226d96271d8caf945bc970dd9c568a365bbe0e54fb5b6d660121c3384391c8b6c0b766236da0317a907dabe70fa2ae905c91ee83adaac46a3567636f681f61bc5f660edee0bbb9700ebb2ec73d489b6db2ec730bf5227c3a5fae66b8cc7eaa7725671724107d9ad772ceb8732e2011ef3355bb3f4b886ab527e599365c4a294d998944d02e195aa8970b1b6597ca169977b4cff26da6cf212d065cef36c34c5734a962921de736ca0d6668350e25c13218ac0d6667411ccd21c2dc5789f0c540bfad96b6dabdd9a363e80888c02999e6612ecc4baa78ff00f0c36ca410b43933cb74a0de817958282e0ec97f09727f45a797aa59b562bdbf497fc48a2968feba4fa81fe888e5a562b0781625929ed13f46c533666b938af33546630a848f5258f52eb4d59f0fd40f438a80d54ef3c80dcb840b819674e4b07ef226ad7670c5408efd20adaf133d68abb9de5690efa413aa2d10e13c2c841aebe875208d46ca158e1741bf092a1fba932e6db558fc6511f9664cab) (s 70 (k 6 9 3 5 16 0xe5e54a6a36cf2072a341a92cf7cf1e64c052951dc67bc78a4b71cb33166f914db34a66a47619dfea95d86225faa57161d3e0832ae1008360a46b7c2b0c106f93e716a345b2152af94af64908ad99f0527f5ae48908906bb6e99d477943d44ae3364a33856498f7349daf5bd0d36d543ce73202351bf364db68719eb0cb865bc12ac17821ac122fa91ad8739226b746616774dbb5a8c06835c8dea1680fc58644e21d03982197016892af011986161b8da0783a598b661b52b0f9571d641b905670c408da2e2b44057c2daf384dd06e43704c02c6b3aec3a01432d0ad9283302b50f45992a0aeb3a3c01e918bdd92dbbedf6ee721f46a00a0a6632f69b6fba159887398650e60339cf2f64b4b97bb2186d9cd1e1378769a22e67348675b2d2ac3364b454e0880381a2331a4d4999354b6dd27405257c151321bc59e4c803bdb49d2715f96e5e54cc989872f3200c86f1659bc2f112ca32313b53c990c6e3d1ba37155914c48ab04ebcbfae16c39795305b9c3bd4177ccf170a77f1f9db1064c14ef3e605e6549fdd19a9f48376212ec17f9cb36da77988da7455926348830032ddb273243b16ee93e7f5f0c336b15e252825c0abb1bb3) (s 84 (k 6 8 3 5 17 0x2168ff52999140afef5649e1adf81f1b9b6fbd59a9327c81feb2e70a9156a961d9aa9811f5b33c48722d8269b56963b438aa93d9a0c3ac47de25957898bf13c42afefe1a0d8ae80ceedf8b2b355202a1b14f821db699f0951a256341d53b2d7257ea4460786592b16955469b508092efd305d08c4f92c7527d77db7cc1c9bbaccca9996de203dc097456ba2d14e6e11567781edb4d37ccd359e695ad468972ad069592a173bcbb8a81e6b2ff8903e24eb826842ad8bc497a07021bd480cd68efc40e6565e255856cb6f3c1078a3032a3ac12aea149c1731993) (s 147 (k 6 9 3 5 16 0x1e93cbadca72cc72b4ce07412dc6a2bc2f1773e470c36b9ea25b81765ded506775bc30906942ad13af4bc3e59cc1e74f84d62b65e0f5282c43957f5a6dc65121d8b41a7815621db9cc32f2a31bb33583e4f7601fd224178900fc5b27d606e76b7db8455e500f12a0aef3846341993859275f0d8202e08362e9b1c73f2ad2e41b6298dec2cb35f5b0731c2473f4638481675a51d6f043badf9bbcce6630195725a39dcef85e3e310feb95e5a38ac3255bb395e3e0e5b4699245c730332318520e6699ef30781637f52bc1426c5a52ad9683f4c0501580cc9fd347cb828de1e535fa9d3c50e55d9067d274fc9f20a75f29cbfa31f0d03b9ec06acb8499fd40b84f00a41be4980583779e0f506034a15725d2ae55bef3add846b4b51adde1496690bc49c580cd4c4a88d59aa658de3685660ab84c1f5bb24cb11e5a0cc9ad3) (k 6 9 4 5 15 0xdb678ac9fcbb3c3614b35eabe4eb31e277a90325c10832add6cbfac26c3c7056fb7d910a7713fadcb0f54c65ea4e0bc957ea16fde2592b16e42be1c4d823a655c96092a9c28ab4591a44f818c160f2a45856b055662b71b88f2906640365e2c1f4f537585eae4b8ab1e6c92e68c1ce681e55925cbf2ceb3266bc7b93ab97d7094393343b33c91703b9e8be93bc9bb15ce95803cadd9d50c6ab97b81ca1f886f06ee5c38543c2a80aea9fd59683448abf7bb0eba1b141203f08d3c393fd305e0f27c27fa60be9229c2de1817d6838db27a1c2b2ae949b850e69a4ef4af733cc0b55839df45fa5570acfc664c25a2c65a7c9803059397328eb41e656f566237a8b2ca82bf5321ca0dd8395bccb8e7598cc9d28b146f73d60e34779979e7998a704ac0b41a55650a64ed7ac982c6a4b3a70ac7f5612590d32c0f0b0a559d615e327fe4cb9d20bb4a9d864fc3387e560ee4f21b946580cf30932ce92998c569d185bc1339a8371bcebf2ccba2a860acc32ac25fcf9f8cf10acc9fab011f59576106b4f6b)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x201000000800000000000000000000, 0x20000000000000000000800829fe880880000000000000000000000) :=
  (s 131 (s 97 (s 130 (k 6 9 3 5 14 0x216c2dee41319b135c9d533cba489a1c76bb00bccfd7eae5ce6911cba700b6cfd775824126ce8e09f22a756937efa29e5560903f4bdde5e78588f4691756129ad4a82d16e1e00480bc5ab7d97d368280eff76911c53a182c5735b07827045311d50d9d260688d8923ab92c130b40ad6c122bfe40b36743b4ad19fe2ab1cf805ae3fa11a6c9005f5765825884bf9bbf08437b5c9472c4d09e938ae7b50bf73c3262ba5754d16490ff1be6943e6dd264fb1c80d867566514d89ea6f7693f3dcd2b827292da0ba2b952eb72e79d4a17ae77525a37b6eb1da84dd2e5e0704c138ffd4c57acd82c5785e174cf72f3451816d9eaea3eb2184df3b24cb04c5711fa4a9e587eadd6c5b2d8ae95e962fe8064ac40734e95017cbbaf069b7894730c234b7b14d167988cd9a2daeefb7a4c33d269cc3c46c24c3775ee41bad7d00c455689578a16f9ed8af298216ed96a577fb3db220bfad7035986c87c3) (k 6 9 3 5 17 0x1558fa254fd303d1e0682d1381d8beaf7269438170c455619fa43f2dceec571e20cd3a55f0f68d118160385a8590e1689eaa4ff12bad58158e4806f50e742303af3a4ab7c1ca64b884f2a052b4cd542909e0f50e050017e091099b3a196d1e147cbba300e69e1ca6cb5134b96da1a738b115592c57aa0e50bb175ce7742e0791ac7a540e09baa5e9b589a977fde1d51078348935c1062134279a3c05c9c0c0b3cd3314261590d3691f13295a0c80d9566c38bd1a2036aa5f99b3f490e4bada2b24c7993f360034268b55bb0e3f1e3cc88655dcbf140efce4b9a7838ad36f5e8c1dbdb70f46557c5c91281e2a2bc1764f5272a990dd3c4e942749b3a18282893f73bf892b0db992af325cd8b21dedb4e510cefa4f1755a2d6cbf7da5de3cf0f6e62b8906d203db35a27bb8d9f3ab02db2e9abfaa4b8316394649595164cdd62fb4c5e0159ca4bbf56b91fda7fa47f78fcb2513c0eac2af0799f03b50bcb8b24d5e492e677ea51954692e7d580d79b8c722b833979d50ba6de197bce6436483c2ab4dbc0869cd7239cbd82dcbc57e7323b27a6a131289c5572a20869cde6911cbcaf1fe269d0c0b4db634d9a7755b400b6cd164cf7267cad65a0cc07891e06840aff2090e0ba2db1b244209e5f5fb826f99f35674972ee3e9a24127eec16f56067e846030c91d5bc172af07cb78f2af25e6a3)) (k 6 8 4 5 15 0x99abc85a9b40bf1a07bac17de45705a0590c42f387af72d154e1704a4392cab35a2706db667ebe192ecbe4b949eecfcfe6473365325e5715dafd257a81189049f097293d2b01fa4b26ce8106241278adfbdc92b82655c2d23f578d82ff5aaad294aa87d525d97093e69b77929c282fbc8acc5ed648160faa169b70da43ead267b7aacf33aa9574392da6c367f110fabc6dedc2c57754ca9cd354e5f60ab9f1920932b2cce5b4c15f6b15e0d931587d52be9699ecba19b3a4a8a533c5707c8b8c5956f350b985cc1742e63069c8acd699e8f65ad399ae403deeee42ae66b9731c2e4ee0cf5c9dc5a69cc79ca5098fd16ae35057fa792c7e82ad92b5d937fb086ce8f6598e69c96aa7ddb255fe6cbb52be69fd7c3)) (s 97 (s 143 (k 6 9 3 5 16 0xecde40fdbd087786506aa77e93addbd0987418331ac369d6966406293e6e58a9f18b8ae970dd98ae91f1873355bd92d6ad17a50623dc9d781f676b8bd3e3f2f125a078d78e733ad9452c7b909c36ad60305d50642ad7b59d7334d681fb78d6acc56cb3672906e37c0d61bb086b9ba8205dbc001f1b76f03c1992f60b1ae5694e2cc4b80fc4e16ece122cf5a4b829b0fab9af32073e7678ff073401d6e5b2ee7c609e201e3d5e29d7495e70315b87ea21c17345f644955bb3718e50bd677a689e73acdf9b121c1622e793f7eae6bbda4c9bdb305c8ed983c6b863b64bdae46e16fb6b3544ba2bbacebd1a4c9bd0bcce775af2b3b48f213c440b3ead79898aaadc697997c9d3172349692d7e68535b2b8c7284db3b5d002d5285c99ba50baf32da778b301b64c9c222c42130078e1f4b78717ba50859a0f12e34bc1956f903f13eb3dce807ad3126971759167a6982c3a7e301afb41322ae067384d9eac212badf0aabbce1fc08f72b4af562d3dad06011787100f0bcc36a3c00fdcc590b87e3b7e11578b84acd07e306a3) (s 123 (k 6 8 2 5 20 0x216f305477fcc5a693e1b8c53a38b209e207ea33828c03957358951fe50e29d1b14d0e5b68b3a64da09c62d78036ab4dbd580f06c9faaa2280783e22269b51915ea963b627a35f2e7be4abc4a8f69fe4e936a6dd273401ca5474b8322695a2d32a229ed317894506f64982673350980c36ccd8a09413f277781ce66b82d10e8df00872463161d65b74b8928c18170b3340bb5ef570389d69d6d9781d46a47a351bb0f15d9aac9663841468e86565ce77bd5006a3f18a60bf7755c60bf570c96fcf142beb30389f6176725e3852eeabe02bbb087c992ceb557261ec500714c978371ea95107f06ed7f21bcce04aa34a3d669b71f23355a03406bf06b0241d0d4615e6580e53649de478c66c1e7203e2e1615072475c2e29653a5eff45f81d03dfe318d60cf07c3) (s 135 (s 130 (k 6 8 3 4 14 0x31717b9b248f437870a2972f57d62b8905355b437264ae78d69392f0fb15f19bddf9850b77be140c183e40d7d5f67c9f94e653bb23dd25d8cca73f32dbb7d66d2f59d16785bb3019a6cf21b9b2e25c1cbe07459ee56f518282d86c6b91a2db5e88f87264b85a27a1bc372f031ca8e0be4eb1f93493c33ab7f0e46ed7ee10dd9fa8013badb2c668f7e8eb5b97e3e4da4d9edf9c54f5625aa7cf5568dbedf0b7570b5e709aad8846c980344b07d542ed785ca76b3957bb3e1e1f5fbeac8dcbdbad72fe4f6b85eae4b050be8b63db14c18559e419897e673c7704368b04c6b84ded82f7bb81c510ceb) (k 6 9 3 5 17 0x1793bd59d5e903fa6df7a4799d723f4890edb2dd647981c97bbb78608f33ac19f0de216eede03f4910eb6505a5b5cbbf3aca130683e204eb067158ed8db279d6e3f5ccc8c11ee873ac5a75ca31b75e092ade1bcd65bb59d74239382e2b818cd055ae6cdaecb72fdf322301d0d32e205a2b9580c66ed1d715b4d3bc2ba71c6e59a76fc283a14e55bd17ea1cedf4426393f39ad46bf713d46c5f34234271b6b32b3a81d6f8539a0fcfa818acd38dd9bcb109a0e868ed13e17a580e7300a3a2575eed13ab2b24cd5365f939d37bc4d25ce5c29dd735e2c938eb2adeb6d97edf49ce975bad118b379a45c6bd98991d6748959db6734f0b3ac169de8299e92388438013f6b7084c195651d9077e92119788f3579d700f38371b24193a136b45dbd38b4f469a8d643040fd5f94d6ecfa69df65e93a2639481add9e309a17e912d839945e5571dda2155659ed83ab3455ae42e6e2db375be4e66ede9c1e743589c269bf34da79b3d58b4aadac851311a0f727cdc9f34b0be2fd6afacea77921165c4d66f049dc82b3f1fa50fc5e0d375f2bd5887f0e4fd287f134f06a3)) (l0 0 2 1)))) (s 85 (k 6 9 3 5 19 0x2095f140341ae7a5f1cd7c2d2e79de59ccba4588cc400f8156c965a9dc06ef37276b66981f818ed3d7ae68be91d6645894faf2ad73d7de41875a51f6f8dcb9ad4017aa77b2d2ad4b158bf5237b966757aba66826bcc9a56ba0cabdc86d561b3a4f57378de8a6b37d92d35e28f33c7cca56e0abd2633466c5ee0abb4d9f292ad463cc668324228f2062a6dc5569b9769d9af79727c9f3f1363b7d9de629e9ead26191af9869a60ce402f56894932c84f7260a0ab4cd9d5a4dcb9ad103f845a3c22729f09cfa6f91cf0cc17aa3ce0608edb2f8819bd587b45b4897c3c9b93b5a14039d4d31acc68be483f597e694faff542e7b406f5735a0cf285dc69f6b35aad31c8f488df2c592d25ff0d6603a5ab5df343325643d59d633508e30655be702d1a6f169b53b99fc6a302f7245cce2b15dbf40b79153435ee50004a6f1476944e97bed39f222bd59af4989392c47a6c7da94eaf320dfca2b19ead715bd598d56b94e44fa39b6f15f2c589cc47ab5cd8e5cd763d58236eb472e2c1db23930598e06f93203a04ee698a0f34894f32cdc599576fdb3cc277f3f67888351aa80d24d1c022ce54095477797e1a4d06db7254a33325e24b3bdef5fc587daae2c0dd1273167358ad9f7b45b90f749cd6a352feb) (s 79 (k 6 8 3 5 15 0x3a6cb27b04c94e7c4f36ceddbed985a719b8b304a77c1f951162f65b2c069d18e16a8f1b931583c699307d0c36a7336eab46969e09a725ba6690f0b89829acebf04b458e073ede6b8b26b14e66b2c67128aceffc8f704af9a683cccd71678dcb0540d4dfc5af345421e487e0793a1059ca468eff25655589a6334a80af7629a6795480e00b32ae14ef00e7c9156262b9ed9e677e566376783d3ca1fbbb27077b5a70dbaadeee1bf19cb4e4fe4d03e3b3fc8cfd0855839798cd53a1caf35a8054d9c9eec9ae69eacde5443d03a10f2e5159e6c10e2add99a952f3166a58a95e881508ac7fa4bf5a01d55ce7595f3534c122cd92aa072671f37954d3cc8b3d1aaa81a8be967bd9725893) (k 6 9 4 5 16 0x59bdd8f11d98a502f312ec904b2429b2709e8d938399a0992d06a5ee4c4549fb931f98adcbb00940a34da04ebf42f7f4d0d31e901ce904965581749923e6e9e4956d919f81cb6856390272db27d91e60731e5e6b8b6abb3e1f746558162fd3a99ab49bfcbb201a658a7595729b3e6f1fef330f55a8ccab52feb650395fe465c359690cebe2f009b2d56e904fbaa8cc09158ed2da79c2f499e6c9cd63b51be385956a5a286deab16595093aa70965bc7886cb37faa503ea8bcd06a1753dd9cd7e58cd4531a07c3cc607bb3cac56e9e074511a0d42e83559239ac66fd1df8fd2db04d14c61ff0b7663361c3fdb30f767d581741570fe2269f354c4995639a565a55a97ab878d7d54ac0b35beee5d457ded51a9f43ebb2e29ccd562afd6953378f3e367eb46af3764d7e58cf40b8c60bcf9c52a17d9e6b99b54d7995a8da552f9436a9d4b1da05d53b2c4b1669b62807d244c7e256e4770f8ae680faa57e5695d18dc285e62c1c8d1e41b24b734c1655d81a5134c11bcaf3bfc0f33c81f6fc06dfa869444d43a275e97d5ea83c684b2ac5285cafca03fcdb67ab15cd4afead92431ac79c965b4b22dbd32314c9e632ae102f2595d29e64faa51b9acf2555dd100bdaeddc8af9580fc18e6996d040e74590398f2b8476e829dc387b1da232ac59bb302f1472e2cf2a167b972ea86132e480e55a2fe6cbca310bd7c320ebc5aa8600cab503cf32a340ba53b9acde59858b302ea9953)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x800201000008000000000000000000000, 0x20000000000000000000000009fe880880800000000000000000000) :=
  (s 94 (s 98 (k 6 9 2 5 17 0x33716ef3273455be13109e6990a8159168360010130729b7582d220539323c4be4824468b60ef34af2cd576db5e0f345b8509baf1a6644f0146b40991654e120b1344c1d99b0d4811b344e1fe33266304a12260e6385b3413d947bcd001532ac14b8cc19ac384d9f83263340b8b71f2e1385eec942c57b1b42bb674b09af34003e5e5de61bf26e8443598c2c13724df3acf9a7473513018359f448826644c2b35639374d9917c69ba2489b1370a37eb319ed6c8289654618736ae52ebe315a4b6e8b304c8f6992264df950b05a031a056c96651689b76045d09754c81cb4cbc71bb04fc788d33182d7243795863561cdeb550e0267970083885a6dc233ef3078e397bbec1d2985d3331a6d5af1dbf636a1ee4f0a26f374644d619376ac2b7a69923cfb72975a1036f9116cd342e36dd71697ca87a201cab8c1698c3691fef7fcb65bf1b73) (k 6 9 3 5 17 0x52a23cd4a9e9a2d0bf86c3592442594de1ad71feb5116802212eb3a075ae182a5f3c0a3266cd3982d33a1324d8d40ad17588a1788e89a2eb7116a6cccf0a11771a0e703d5a5b44d46d34f454a6de4056038530e20975e37ad9343402cd118ad2a0a6480c4b6ad1656bb89e96060087a5dd478c4b7ad79ba59597198d663656a5f88d30e6ca84e179ba506dcc26c85ee048357b81517d2f5254eaee348f6bdd953baf00b519568b50e9dd32f5a4d09af5b52f301e0da256df66fcbbcc6ef2996b619825c6d1391b8d41867233de4b5ea89b564cc543ff95f99b1da66f00bc87ae24dc4e60b6b88b091dfd33a26f5a170af7a1f158654fa245f8ad580c2bb1a8d8bc2fa5ba70253b70d982178e566917c22e685c0e5c3eb3a44c0763606adf032da8580b0a32546197956adc68a87ea4dbe5771b735e6eaa09697742ee3a55d88b403a544bba1669e05401ad68cb6b511f748a8bf4c3b72c81ddd1343f06e30b7a95e59076c12f4b7f23249b311933a5b74030adebe2dc6a1f14398e10add50e1563457a3399bf52198af59ba0cc62b8b61ba031deec866356ba90ac8d86e814f1463e1f26aa16a6e933a0e1b73248524d31bd34e72a6214bd92608b2a68b44ec463ea7923ce1226ccd46de7970be6654dab31ac1565bd8119510fb5b0dcc797d43fc2831037a669db389c9b8ae397b4e65742d76c71a8ab1531b735e6a36f3a8b689c921fe1b245cf2c4c06bcd6681efbe2f4119ad109422b39b1421615966288f0653bdc76bbdb6bcdc33d4f0d4f0ae76da4bb8e9b181174bcb6b1301c0f0637accb)) (s 104 (k 6 8 4 5 13 0x77abdf028deaf1691fa304857e4f53f8458cdbadc60b476e02e72146f5f8a17e5ea82b45cf3222466a77e285f96f5ecdf6f4cbbfcf00dcd4016291ec168ef455eef444c3cb19a0507e572e75781c664e9692e369a65f4b358841a65473333c568d9a564acc23e95382f46f5d2eedd3a16e725a7344f6a71a134e036e795c250f09e3890168b489b9c784c8fd7cb0acf227f04e6194a62f592c469970a0785193219291e6a1a64b44d9d46917b8ed8ccb51b05f595345a9348b76e8b48897dbb519725632561f0d128982cd2c3f5611c6a64a2a94235afa689219939599be59576effaba084795e0f1e3e519ff46484f2c80a68a15c6899b168945b1a1f94c64ff2e9294c33f788c2b7ae2b) (s 134 (k 6 9 3 5 16 0x28db0a358f91e658f93f0db234cee6b578d33ba4d6bf172783e1bb36cc357f0e3254dcb71af5196ac76bd16dc2356dcba8cc647be3e6adb84cd8b71a4776e8b5b89dd46dd211eb32e163ba72e909d5cad13e1323e4f0e4b65b0b409d595331dadc2e6357874a278ed322a6cb61b96d8e7a5c39a6cadcec7b63db1b8fcfd6846af063b477a3535dc9c365bd535c76a171da631e654c0b34e1730234c32161711a24e3380c665e3f68b0e34767a3b5b56e62b795b9a86ad79956a984c51561dd3c389a04e04bd6658fee7256dce26880230d3660e140436ac09d9ea70e344bdbbfa89f87d73963c338359b0c318115665a36a23200a5e5dc72eccd697776fa36ac17ad79e5709aa72abbdb7f92f66e432da4dc28e931bd759dbec5dd79d67517e84fa1b9d675a6c5331c520cb7a2754e53287b60b458566408295728634ca1c0828131e73550acda438c77bb21927150b2b71a2771ba35a2a42027e624ba49a63c1bb3854053262ba925e2a234c794d89144339a8a66e7e44d89343182d0adeb05b0b4ab98f526048a38448e3c1c960b5bbb53267395c56b1311b8d7e6c192f575e0024276358fd015c0b038d125e90fe26a6d627ac8a759bf591b14c1b0d95345b980dfacc7d5993) (s 98 (k 6 9 2 5 16 0x1559ad5c38589e6690cd7d60e1790cd44e6b0721e17d34b7b0742617b56f4e54bbb5f2be310ac0995af357a759bf560d7d33f2c46df6bcd66d83f3035e736b3e3c79af4db985de5ea55b9dd60484c56c9024873902badc7037d46aeb81b0356b4cb1392df6f570bc46d137304ad6344311b7784690ede9078e61375b735a1198cc9bcd83bd2102f1ceaf04e6ab598f4813b077aeb7bf2c3102f0583907df68d6cee84366b3588c5e0323190c86952121b02f762421d976bbe142357b8169623c2de6e281ee179acd02e0a43100a1330a902e41c664d1c5a93738bc31b81e765d03feac613822ca990d0bd46fd3831bd6934d446dceebd4c57b0c642631ecb49b89f4b19a2b58b42ff2279cdadd67baf948bcdae5ea929e130daefad41cb357ef09988d88158b75b314d89857b6e9c78106fd66431b56559ede63b212ec367f321b05faa536ceb736e54e66e0cd4b88411be79566961a6df261533218c46d77cc697371acd9a3d6c9e4b9ca8a9bcd4ae1fd9ae85e2d81971e9e176ba7a118f5627eb42b21a55050399ac5cb9b56892a2cd30fc17eac3598a9571512ec775c96ea75e217c0261b84d5ae066384cbd31c77983bd76e40d5a32654c2e548f49a9c66e642a18fd6f7751d8dcdd5eb21ae3bac269728f5a3db63a97bf220976b64f82fd6122654dab21873) (s 118 (k 6 8 3 4 14 0x59ac4b3b258bf25a3210bb48939b244f649508bbce2fc7724d76e54e4f86937e864f070db629bf494e10a6219265bd74913f822399113f19e734456e73842a1207d16734e3d359a8e734e70c6994df264953e50efcbf58968b6dba3bda6645f0d26c1e54f43542fa649d63fc969a9993c1a0d0ee14be17707ca0b848911082ad69926594d320adebae7f9e0c7fdfca1cc33f795197cb0b17c765a5cd53f7bb04755f2d0d93b11882a4fb01cd53a0c49f61cb0cfdf6a55996f5b27cfd487393cb219d6679118ad023ac178493362e111b5384c72ab76649e3aedcae1f5c0de39566594d93d96f0c46fde5423b1e0dabc5b7b9769537995e5360bb02b647acf586e1dca695f6b50875a062c2685f4c83dad2af23ebb1dade0095665c1369a82cec42ac7aa42ac61cd9265b5643) (s 86 (k 6 8 3 5 15 0x52bb779a17c8fcb146825f921f59968c175de38932fd60b4cb11abcc8b65fad0e319a403385dd28d96e87ad15a688c87de658a21dbe85e6d59572a0af74ce0c49d9fd682bfc9b9b4d5a2270eb412c16e9e8457bd36a5e04dcaf21abe6d121537ad16e308d5a615a65bbad76daed44636bbf44a369a8595674c96bd6b8d33bbd057c334b5e441782d22fefab7a9a2896a383bab57268bc8d328342d93e109c66a094ae2a25c135db85a0d6aceb21873) (s 92 (k 6 7 2 5 13 0x125cbe8b30af016e0de9a6dba20f5ea40be2b4d026f4deaabc5af4dc23b336cc30cecbabdf0b2013409b4d7a86f25953d00b53b90264ac968cc6c904dbad3b9031cac3f504c83298baf07c351b5dccef7b8d0749c698f86f4c19eda25a357b521f9864acbbe2b335e6d5956e34af763d008d34afe1b8dd2402755a34e1e1709339d2edc382bccab6af2b) (k 6 9 3 5 17 0xa67d0b932f958adc19ae369a937ce4385c3f0c86c1ef72f21b91f0ba1b8126e1d8b6acc7e5aed3210d5e6164ad591c73c333ad70977d1bb34cd5e4361be1e6785ab557a64bacaa5da65d6bb6d84daa0eed7aabd3ce6435e10d8cb5e65c09c64cb8570c6ba5dccbfd4ad95b04c3bb33aa85acdd6b21af18b84bd77a86e47e034cebe49af9ff5b922446916f86abd7c96ae5482d9406b1f4b83ba426358df669a6704bd86487ae0b19b07f015f97499a571a6b5627bd2dba9b5ab0654f80576d0a229cb8815cc73b028981ab7af461cf14d4cef7c3d485c66b04e16af07a315a5991f5093af482c1fac87afcb8c99ce82882d664e4bb50a5a99ae5e5daccd92fd4eb91a64cea93acc6a0f2b39a34d58467d0eddb9e299ce6987bdaf2075c2470533b541306ecf328443d7a637825a8a18e4b3262306ef6a15a2b6ab5cb8c878a1cdca1234c1ba6aabc95a85baf8f5c089385b509d79ded19b275a118cdbac69faddaf44c3e9375b5172a8ef4c9abd76a8a664118305eea0f9c5e0e5a916cb579ccc684c590c86a895b1b74b30d5dade9ac7a17a5634c6d575e0dd988dd380db4d2329a6495b235a8ce8dc9964eb40b04b6d8d77a450e686bde979c33818ad7bd6a3323eda1dc08c0510dc8eb7da4719ab58f77a84ddc79e4319ead776a35ae1ab5775e5ad433c19a9b75a27705eae673a3499ef764a65d3990e55af5e60a4719a15ce6e90bc1a3046a33e0f6eb725e04d0e6f5b178a07b118d8492fdc8f5e2d32ff44331e2fde15b2e2fde64827758bf78e7786d5e0d782392cab))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x80000201000008000000000000000000000, 0x20000000000000000000008009fe880880800000000000000000000) :=
  (s 101 (s 105 (k 6 8 3 5 16 0x7363bf295e94ed43be24dfd8e0ab52f88a6d2d53f48ab80a3b1a69ac985f8ebb446ddd4f07cf0c87341927cfe2d0b2da534f245c3983bfe6439c68b7a5b3b1613e3aa4b9d2d9a377d211b8de2d4b4a2a4bbf152d53f861b58fcadc6a011e0d76c0e2bb7ef9e45c39fdc336ff29bfcec9a25ddf69172ad29e102db2e8ba1890df36b17391effc11956fb4afb221381cd62fdf3e4072dfbc347281c4a78a0b0df879b6ef11b881a379fe5bec731cf0663d482c545642e6aadc3155c2a922625aa594c382245735c364b515355ad0904d2ee4189b256b866911e5603) (s 98 (k 6 8 3 5 16 0x10371408c5b1168163e18b4259ad0531a8d15d7ba8b6251ba5e3b99f065cd72073a54a5731c383aad57490adfa15e2b99c56bf7b13cf5686986cd6973aad54b904c5cd6aa87c0dcd538009e9f960ad32be60639263285301b177bdd269c99458af4598adaa3bdf2fdf084f73d1260302d9473edc8803c1a6ddbc0e45d0729809370b223831993bcdde61bcfd65260ba2d9b77f9f44578d4a96ea6e61ff3e8a0b9aef3a46a329830fa15d7e796dd2516c35e9630272b4dbdd0175db0590d669b620c36292b44b026c5964548677e2a16c4dc6b9de6a1737d56b4a9a283bab8f52f9a2ceb54d12d18cb9873) (s 84 (k 6 8 2 4 14 0x3a95eea57b72c73794745721c39e7950ae16d685e6d5ce51e4a3769f5db8cd2b3cd56837685990d03f07ea6441ecdca167cb8dba40ce738670b633cd57041cceb5c96dcaf2296ab11e6d32e8a27166b962f0157c0152fc390d3beabcac060a21297b426ad65e6ddf9ed5d1d64361b90d11c0d147cb155af1688c86a1eabc190f4a6f0c2627dc3c02bc445362cc952a32fad4326a9e1c252faa82cac0663) (k 6 9 3 5 19 0x19a52232e9f8a8b038ada3c41d664ed441932bc4ae68ffa0005e82af943982ca4c9870c77903f1377a527d85c49babd3848930f0a01709024a1df99b1873cca53c6913eb2f019920da62d6636a62b58995ccf8bf122e8784a05095c5f79f56e663f2e122193a4c1e193388f2b84bbe569fc839d24ab29bc1bba83ab1a2c5e24e8c15e092609c444cc980c06e9cc85de5688f896b1cfb72201d469ce8cb82b595f28737da248e0ad5bf2b0e18c1f510c5eac44fb04c3784c86bd34f3004a336d6e5215daedbddd160fd6559b374987a31e579a4bbcf0b2546462f460364f8234b124f02633e2858bf5b562f8b4f50a5f96e964a56043931e824fae33dac4a5f1415dc245e5623044f1ca5ec5c32562f2fb68174a0e763f5013c0db27992b7e144ad8895bba961c5ada9e0c92242beb2b94a77b79739b575a11072b4bbf0bce8add60344b11ae58b3224853c1c57ca20af70a7a054c5efdf5b82942bc6ac7a4e6b8499425fba5384c4dc2fa13c170962f06638db872dad5f3813608c8b99ed3496ff2b11f4d2efea23c061bc263bd29d65c49eaf5ecbdeec77b65c485bf66693a2ef6aed01ad4c47095e65c3faceb74e1e6a46a11c677bdbb5b2706c5ecd570f61b1ca8ec5cd1272d76cb6f2a8f09c35df078613c1986f1e390f4c9b101caf1107b4c8c79494b03dbb1b8dec2e4c60cc3644c132e94bdd09974a693a2c54e808069d18dd2d416f1cdad26e0feb01e5f50f893db979060342eab)))) (s 125 (k 6 8 2 5 15 0x42e8f2fa3da1cc14d28c15fd961c29a4334af391ba43b8e57bd96c3b50e2f721b0782f5382a8cb8287361b168bc763c5f8d6480de7580327f58cdfa355c2ff4a722c70f025e765f1639b3c36cae1ebcb2d862362f8607d7059970b61823ef7da01696a20d9e0c18a0399556e5ae4d486a1635cad9f03c3c1d489f88c9bad6cf973591354ca8179a7e7d5c46b12cb5a11b655599039aac2d4bfe8c6dc1cdeed24dedcf2dcbeaff34b5789cd4870349569f16e4bc2a7abc38bd469520e178d75f37f96f95e4575426af321a53ed78b89befb585f4a372018cd0a8da658bf7086b42e56a6d0399333e163f0281d976362f2485fd7e0f54bc8779d18416df902c22cd95385e1c0fd48f07c075bae08bceb6bbcf5e43684f85e1952090b0e763) (s 104 (k 6 8 2 5 14 0x32d7cb72c6f9519ad9ec385b1c97a618534bdf2d5e122ce33c9d23ae1565c530e9223ab558ba23274abcc06c1ed57bd8c66a8c1d669d8af367856c3fe6a5ee60e6a51db3f44d644ef302cff2b1c8dcc5396f951a5369ac46aa97bc2a2ba4a3725cf7f54d76384b1e14f79045b17bde8366b5e72319b19d3f960ba4b9d1c648b85765c65d42bc0c515b0e4b84c96101e1340f0015c2e960a22b3e54bcb815aa59d335ebdebcb9adb8cb58f95a8fccdf63d592c54b8ae0b) (s 98 (s 137 (k 6 8 2 5 14 0x1f21debba15b98c87381bad9bcd66f0e72b7f29585d9644d872994913350ee6b359176344e10bba3359d772c73a7a274df2018b6cb125ffcb6fdc167399a84e961ce96d77d2a618d19cdb32279b1c319674bc1b67958b9bee3af5659b384ff3f9de64b46f14db27cce2998c89daf48afb98e59be071926779d339130acabbdafb509df7eda5debb7d133aeedac9620964acbd2c56df74a371b71b6fd378187344ebe8c1625a1bebae26d2b16735e776af72137bcdf18ee483cd615bd3) (k 6 9 3 5 18 0x1f254642e795a936c46f33aee6549b5a2136ccad5938de8990d2a557e6c9a26959923364f33addc2d7a306210daddf291e341dcab99f6d25ea33d52a7e6c12b32de6c9323260b852bde895e2b5f948b7a4255b95735ca5fbdde68772614d8a016148ceb770811978590d23c6b1c46b648d39695c2c777ef5497dcdb9ecd6c3d9a5c2054c5695f2a3599382c299af70af2ef2dd80ad73d832873c59699957895edcc132705aed60bc2bc390993c4af04c9bd0ca0b656e3295ee4634af0b653223a7853d38cd2d020af4814c7792eefccab7292f07f37182c66db71a61099e32d80cdcc9e4d4699379a56a37d9b4434b9c165590db05b5870a57eed61a5765e32bedc8857d884af721ae3275dc6ad77ab2d8695db75566b6e4aedfa4379ac0cc9d67db910ab82c29de58e6421a2509732ae4b01e4d23d980b579a8d166b34a76e4c31933394bf3bde91005af5f9897b9eae44eef75b2f5194a76eb6e9f92cc460b3049a56eb7eaf213707bb461b6a7a4d9b8a20c370cb9de2d8ed2b07ab802219382df3a4024b29a3924ed9f83d9ac39a3319b25c652f29b853580d01b2d92f26a5e436ab0b6208cabdcee52b7bc2f75a1df453058153591361a8d25fd86c4ef346e4b488fcd2f928c8c747984e982c924a6182dde1dde69137105cdf8e36db5a0137857037cd644baa6cb2d535309a4a53b024dfa42587364811d42f9afcb01bf9654ac4b35754ad99d967b546ae6eabb7549580d82db9d8d9513af35b71cb44a26b3057392519ff97058b42db994d3a537c4ebad422d2562cd36c1c2b9ae36b8126f4d4b)) (k 6 9 3 5 18 0x3343319d3b96bc8ae15535dad699ad152dde250c6f596d22f1981a8b0bcecb451be15be1d1c1664ed699e29ef74e0f9742f3203358b2ae72747bf01016625a6d56430bc4c2b9c78f5aa95e97d564029babd0b2c36589bfcde695e95ecd7bdb25cc08420b0a7ea645da95b0c2e96d12ed4bce8434a61cfd52bbd7face68294def04060dcbc60f5ca566aa59a6166b2014cd668d48694c72942bde9f594d83c69cbb182f578561b0382c92f7c8c56ad76a41ef34b6c1613aed49a61736b61b07e0cc362fddee85b4dda83d16698015873f57a7d6d376a368e7f6873a1dd12e6030661bfa72d66877d9b80a6ad37af2e1f2b02394bdf2329ad34c3614c59aad65368b2ad76b24ce6a94f946f1261ced680359199321c9675e2713aed482c940fc2db2f4a5c677bf53849657fe608afd10993d4a2bb0e5ba54f3aeb983e4d22761726b50985c928ecb85ad42240846b60eb48bc178af146c36cc6980912bacb576612d5705e17eb99c208e54e9f989066b1ea296bf306c352f32fc8c98cbbc3c392cab64b260bc60829f4d2225f0457ae546a5e5603f5a58bcc1d3ca2cca62f9498ce9b96bc9cbedc1daed6bcf5c5a5cd9843b18ac54a032c90225e4070bd07f03ecd3256b358a0baafd5899570babd62463b2ea4c655a8d2a58cd5e9d9694ccb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x201000008000000000000000000000, 0x20000000000000000000808009fe880880800000000000000000000) :=
  (s 123 (s 104 (k 6 7 2 4 14 0x1d74ef9a3ccbf08ca9c6b2fd1d801b8d3279fd59d4adc3a518a89142b8f7404368bca6435dbb318413712bd59005fe5c8abd8ff36790c199c38ad46f2e17b7ca7dbcd9dad10d35a753d301a1da44ecb) (s 101 (k 6 9 5 5 21 0xa533f832f0bd35da357ddb254437abb15db257a58b7db24a6cf36494d9e60db1a24edf364d8b7fb26c47315b06425b5da5bb29b6086bd2eb6435e849b06e92630d98d91af4bad92631b235e80db24c61b8e64cebb63b6c14d8a24daed74d85da6424d986b7d8d5f35db1c1a5da358dbe58ab7dfd38549b5db5da34bb6383575bfa7a5b5da5bb2264fb2da65da6bd31a5164b408cbc28362fb1837a6230494df063c065da699de990eeba529b222b6529a6365c3c57abe0cf99f0e3862bdac14cea1c5d664cb6c21ce422945202b1b5c2e2c5d6f4e4b04a6f95260663a4c9e43c6f5f0b31bea5932605a2a3a505b05df71af190d123385099034439ea55a34a63b74ee4e6b7cc2e0864366f20434097ba6fc262fc6cdfa352c962f3061f13dde393390f06dcc9257e563a76220594bcb2c3cadd29ddabb091b73554045e02acd76e0f1c82a05d4abe0c78cec364be09f1640f666597237354ad753137e7c35c867b571a10eb85466496eee96ae45dc6898d56a13518332603) (k 6 9 3 5 18 0x64839c3bc0dacd5765864c807c2f5c2e01dec6eb4bba300eab70b8634ceb61a9dc6bf1c06f0abce981f095714ceab40bc2c16a5355d05de16a5e34aaeb3a9dc692f61878d3866352854c46910468f34bd268d208cec4c4ec3d7ab58897f0d4a6a408d3e074c0655e234fe78248d2c3001d9665f2c3f4c137cdd6c576e122709de57d827daa982be8b21b75848edef5ec78c72f5c169566321c377aed2ac2c468965c6a56bb60bf2f0f1a6ed3af078d3d74875db895b046067326e16d6534a92b1a0b345e69d70e78de9aed46e64d4b64aa45b82edefc0e75b60bcb7a6eaf58bf40bb52d6bf20b15be5c699d34a735f2b01a69e634d8eb48bb0ec78df3e0122dce94434ff894ecb750afea3431d13de39724776e7892d70044c2ac96a5e340ae636e1d391adcb0c2cb2532603eae4681e2f1cba6c61cd96a9e2acf65e2803260b6bb111c8cfd5a0f721cc583cb9e73a0ef1409b2c121dec8a9917b90e0ad0ee45ca5c9f0c3317b9f29b2fd469083b72bf958dacef0e6f58255245c6f54a7301c2f9d553bef369ef3ae1407233260a6505e725f3ec966b2897079703999756f4e4b))) (s 127 (s 104 (k 6 8 2 4 16 0x6e7540780f36ddd2273246fca25d6fd69e4d1f3ce9e3b553d801c174374e019ba9c1367990688a464bb780d5e634b3fcac6897dbe5f56e483b5f284f9dcf6a0382d4f4a6a35d9ff5231594e8f76f975621cb49a6b42fdc91e9ca2c59831946eb4fe634b3cc979b168b1a97b9b3c8a3f0b15b3c112b3fc8c6a32cff222c668d2cf909cec6434d6dd416806821cb0a64342b8a8b3038aa36c96fc790bcd4b39bc32b07179cdc3aa5c64925b6e14c1a17e598d5abcb8d0b2fd1bb3) (k 6 9 3 5 18 0x14dfa428ccde1dd79a3008b75f26e495ee9c42fc8c6e169e49c28e7b58e6cb765a4d1ceff2eb4bb3b0b3c87b4497de6f295e0c16e022e34c96a73b5f2fc14b39a45d3947e16cb71816e53b230c48ccafc68bdd15f898ef1565d8c06a91262b05b579d372d92498e66b4e9a35180ccbdca77c5e83c0a51396176b8789f070a648e1ae176a8dc68c78c9572a35a2e5c29939ace6e8fd1bc773210cc6d9f168b187a7aed4a32765a9649b0c9c1ca215ed990db225a234e7a58e5f974623995e034ebb9603eace6a2b0b66214d19da8974473688cb74fdebc05a878733219a93539c54e53b80f12e5d3ba17e549f388dd6f57f0518d1ad36e64a78a6cd178c8bdaecbb1be42f42c5a8dc4acf9a22ec6cd109c91609b3c0273b1b975683952da87f563bd13811144e8cdd221168130a775c30a33f2fc386146643a4be556f9685d250f7043aba4f1c96dd663a499347e3bdb578d082178dc4d8e32353bddd5dab57025ee058bc782a25f0c86d6bb57687774f1d79cb1768963cc2975a9797dcae048dd4adbdbf76fe502ee443cc4102990e1e5224566413aa99761b677262c02775e0f07b65d681963981e76b2c52cd79365f31e0f0b51a05db225632cd5ec71a68e26c5ec5906cc5e82e69b7aa63e8cbb8cd13d2a08698423b9afb44b026b4432b01a2de2fdda27a334b41c355c62b1cac29ecd6af6712cd69b7b1a72bedfa2de2b46723ea1554ff3c0ee3e22f5bb520ae73588087999301bb3)) (s 143 (s 121 (k 6 8 2 5 16 0x6a90df2d6815a05f65c2a1ef92045a061df86af966b65d8d06f884912374a413df35e11a4410ebbb6f826900e7ebf5e81a669238777264fd7637ca57f0841dc869079a279570405e029ad5c8517a16a4b3acd217d9e0e5b5c68bc2ce6982d0b9589b440595714ece06bb7fae3aac6529bb0abca3596e27951ef6c0a3a30e3325ca47a4893f0c026abe4ed88deb2cdfa945a53b2ccb41b59d052b8213f6ba4f9c081215498afe78502ed9ccdf392dde017e4f6b55d0153343bf8e09c97598244d366de234a79ecb1dea37b259ec7a488f0b952bcd2358b0b6fabf31005e870ab7dd1a04a741d0b02f268dfc6b650b2f0aef2f7783b146466936f7be4e0b12ce987f44f10b5d66569bbf3bc8d0f7b4ee26b6c85c0c2b9afab) (s 106 (k 6 8 3 5 13 0x18955e3b30c96bb7a8db3d56944212e6b31b47890e6eb07a5c65566b89ef48360f1c3a7f9c27afce101664f86a1f9c8e0b39ac164f6cb12cb449371182d9ef9118b3d2fabdcc975e94d3ccb1c91e747c8b319a8b1fdb44f92cc99d006ff059816eb53691c59a531db7bf21b04d86a3086e12eb25209cd6699ccd68376b92deb3add6d67c3267c90f342f77d93fa9c643486c97d535eaba50bed1cdd2664c3275ce69931e675ce64ffc9979075b2d19b25c56f590dd0ee5ee5bb739b0d3ccbd4e7772d3fab068f0a693b316603) (s 133 (k 6 8 3 5 16 0x7ae1328cbfd396a80c80643bb90d37521ae3d3a251b8d2d51bb0dcacbd52dab535a0ddacebf532f4ba763b95960392d57d446b465f28e6c1ea90a939924b09ae5c566a77c3721ab580f36c4d0a628bcc925b97978a88ad25ee195a0231d1b9d344ea51bff01d2113e1a35b0c2b1a596eb7f2c71e70c56a3715a8de4879825c053129e31cc6b1c13a4a366765c2e57a3e2cf2e51780da204b29d301a140ad8765996f923ee91f387196db928539ae06035d6cd64a0a74eabcfa469348138605765ee773348cf7214f7335243cc39b0dcbab35e16b64fe3d53c7c8c66db7a2e1c5779f3c50d20d32db20345b1b4ce6a2bf317f100dc05765e29ddc9cf01d72b9ad978e94d0535381accfabc583c28eb0e763) (k 6 9 3 5 16 0x55c1a27916890bd6bcfa5c33a72891d1568fc3f976be1de4542fb1d962cf94e83bf2d97cb2941658664be2cc69de81cbfc89f77fb661d0f89fc8b24efb45bf0c2b01bb38ad1783b70db7483d246b38af3f18cd418ae3000558f123c96e6a8ceb3891a754028b66e4b65ba3186658a91e094e1b75a09725d972350f0be3b3a2413c392c39a8ee7b336ef7e6de3492ed76faa61c2a124fe1ac3ccfe4d955b590c1fd678f54bb33a6a625828d02877401494c96b0d999174369363f3cad920cf6ede936ab7669376fe2c4ffcdbe1a15dbc8793acc9e943ce8b8734cd6ce741decb7235f8b7503851cb39a3901d5e4338735d4066cb1b5bb3167b94aec0d603b06a560e441a0e62ac7b2c56a1c28e6c1e3414b41cdb362cb22c4bc71765812c15999650f025a2e09e1cf1b2c59f5709dbf8f6cb9e15e8869967caa86883596af0035c082c83a27951efd938ce6f900754b4c3ead41d39ac66f9f65c7ee7ab3a0cfe6475981b93b3c6e795dda8ca2c1a1f4a2b51b65e524ec9592764cd6a66cdac816d1a39a240942818d4160975a85b0fab9aeb240d304c3ab99b9972f181b8d9754eb8ac0669a215dbc068f179e0e2ca6e8c0024b51993)))) (s 121 (k 6 8 4 5 14 0xacdd4912dadc8de8acbd1097284b166495e120b782731a76a64b522ee5a2d82c06901ae128dc1dbf1bd304ba22055ad1949675c2d46ff349be9425c9e34a487376ed727e0cd6cf1a5247bc9f2cf1593e525dacde420b12d29f56cbb504ac93370ab5f97595e7932c87b6c46f2cfaac9650bcd7255dd64d33bac7980d5a694ee6fd42d05c5d8ed1ddede085ea209eed0259323a8dc5103bb8491d9be2ed1bc2471164eeb1e77348f45c0f03b3) (s 101 (k 6 7 3 5 13 0x3919c474aebc0ef946a842aca23aa4afe49d7e26b85f83df29d87f5a6500f8ad6a37960f7a22bf2a298b347322cf32e0101cd64b5f82716eca8de888b44fe42bd281c4d9a69f000780ab65a9dc687ba2ef348599de0a55030063e192f7f9237b9842291a45fcc298edb67928b05b3cca10779e407e079993) (k 6 9 4 5 21 0xda0edf25a0d8afb527986c368f6f720a538b0ac3690cc69def91a5af3f6d2037ad1d725c29de9493d46c5e83c2e2c8bb51ae39e2c86f9c8680ccf14e9da3bf89eb92f3247a0e072b7f225cad0c80ce88cec865d52b7f23dff88cc4ac9d4643db046bc64c815f8b1de81e4beaaa32401b58a6f1572f278d0bbe30eb158add2033064eb7ab30d8e529c7a2d3bf190977c600e4b41d4643db227b975b35e64ca2b85b31580f0191b215d0795f5b97bb68be6fd096e993c768ed23dc9e14ca6f5e2595323c16bab970199e2876a01bc76b9735ba78b3a6ebd79cd122af259a42924e7758af8b32659e3d3bdad92edbd66728477cd749f3c96e923f2b8b0a6f5c1669a20cc1e46e4f983c6bc70beb03c04a222fd063598e565a0f7347e17c598de3d03378232d47ea77ee52b8d02f1a1662a478a91e2c12c1439911e2c2a6ab4d64b41c38ac543b824cf0ab2d46536c92b9a8b3f5c1f813e92bc911e2c12f146f0ad5b3c065348f82ca998d93d070e6bdca771afea15b94e7bc92df227d6619a458537aec7f910890ac16cd0ff5cbe12ef8c90c16a7382e111eaf0799a688c9c0d2a763d726ad9abaadd90f5399164b66ad6ed6f5c97099701a45e162c3ad524b7091dbca905a33ab0c99ccba5ba7989af6a55c2bd119355a410919b5841e7258b006a9c5fef0455ce847928f316756eb47bb84feb4f85a47b0c6332f56d774ef65323a2a645c9694cab))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x201020000080000000000000000000, 0x20000000000000000000000009fe880888800000000000000000000) :=
  (s 131 (s 130 (k 6 8 2 5 15 0x14979a832b6cd05a32e170e5b7cff9a65d0cc9ead8e41f5c2e771e78fdbffb2d0a22dc83c8e7236f3b0cd88cffad52cfed7862edaed15a4c69a2d84de758bd1daed5db79b33f2be9f987b8e02f9e6464e8785e0f44e4ff79a478d5d7d35939cdc9692699246174391b6b639c8dd20d6b489bef872ebc1c96c932424eb39b2d22f7fd8e7836ae92bb6290a61b050e664f2be8b6d6dddb648e43381ac5993facac2fc6db328c81728cbcbfa6ac86391a8e5014fd0a70496558a45315b522d3661c862e3ee39e579b68ec046d1ccba510c2921fff2c8d4d084332603) (k 6 9 4 5 18 0xc5c18aade0689c06a3552dbe7e0dc749cca15f6d97177e942799d25ac150947b11332dab561ce858315ee52429cf2eb946c88d46ace96efae21615bd305b95d372b0f77b579709f3f2b0eacd53c7b561dc669d26a62051083cbc06dcdc6b501db3428bb6e81723c8d2281ae33afb205cc90146435d668644260394e9605f66a8f2434c9d684e36a8838da18d00fb2034b41826370fb5b05f4975d8d172beb2db0dc46a17514392e94c9cadd757fe7d6518d9082c6430ae574bd34cccfa9e099e54e432da15a54aac3265b63bd07267ce13a4d5d2a134916b57f366bb914e8b72f4271cfd264c06f37c685f6b40ba1645dad63d28b3e69aadb9c0d6aeebc19570ab5c68cba4dd70fa1dedabe85168983a2c1d400a1d54a469ca586bd7a38d206846598d8380cefa4fae5347ec801a795bedaa3268475c21a92c2b7523ef23586d01796bc6a59b2d62f4c827eb7b304e89afce75590d22a1a0d52a40a45b0050522d858d128b60944ebbb0452ccb9caa4cab9c13eb54a56566ae444d7379ac7b972282725f4d52a10afdd8653933200cf6d1ec48d8fa826799226729c2f035c99133cfd2b16a06a50aec972f71cdabc1c56ca14a744baa1305fcdd107e7f9ba1a1335198d44932060f4b2add4c857a2ad60be7f8dc68d7ece0f4b71b8d1ac563cab351a916342f948f3241d0ba6e91abc84240c2d16916f20f25b52248695e3504d5375f1395405a6af0715ba5a90b8a796aa8616793e6d440ab09ae76aaa2e61475873)) (s 139 (s 105 (k 6 8 3 5 14 0x11429572b0fb728485f60b6ce8454dd279d6582ab8edf10b7e74379ba2d46744ec9a0c14221cb686d71f2957a582f9efb6cf85d0fa455a8ee69269aed9c27678dac7baca59ed39595685a97caa795e4954de7cb737354e9797acd6eeb5638ad92a3c1a26ce57a9c92e455d2bd6ac715a24af93e6b7a40ed6fe446041eac0cc6936c8a5179549ea98619aa44b0e55ead6ee616b17ee1e69c188f2bb9a134abb9a548335a20a846a9656dcec603) (s 140 (k 6 9 3 5 16 0x365cbb8d22ec73dab59268b2490ff2e5c59f5a0c170b82a1d56f3724fccf995ee358f71b6365a0a23c68ac655e965344691329be4c5f5b25c8b4c4cac15ab1de48fbce1332de809e4c9f895c261247bd21b7a2cf699ec5e977b43bf92cd52c2e659ed4bf2b1ce52c6d9f3d89f7b16dce2b64faad1520f4abbacb4d945dc75cb932820fe68164590da6767e681655f2a1e2bbafd4f894c94a0e01689bad098af9439a0f2b3ae12cafcdc6e961365c2ec0ab65c5c26c0c986d23fd2ad759119652f628adf6dd75f9ccc48abcac06a9a489ec551f321b1475ab304b305f9f4344365bbb17f5acd36fb37cf8a62c46cd63d59e57b35c5541ec34c99dd6e7e7b16e5a31c2250cbcc8e403b7ed6ff7879726246792b30ba649659d294c9617f9d272fac886594d43ba68f73f29ae4d13e705d8d01fa80b6ea23992d161f25ad663) (k 6 9 4 4 15 0xf9649f1b8e3499f6739b42ceaf957cd9e181cc86a5d281f0362908f9db743bcd703c5ec90d92fa366f375bd8aaf94c886a3d4d8d659778fb19cd96de48aeba1b2d05b3fd5d7b5c56e921796af4381ba6bbd119222289996dddbbcc7835d875b265c39e5951e4a8cac635b59e4688685a0f4bd3f58495ab74bc1008f81cfe68f0fb833e86906c93201f391610d02cf81cf1257870c8833664b52a89133dcab3dafdc8839a1d86bcd9ee558700ba18f76d3fcbcbfcfd61be561cc86aa805487d98da84c48167cc5077455e28782feb8da57d8e540f4065d56759e49b9a459b1ec964bf7acc2dda9bacf732157d3419d1ad61ac36d3e55953ccb243628d992da1a568374d17b59e50ec956650164374b2d3271e83073bfdf35b2d3ac73b4a2ced375f3ace4d7895763aac07097251a44a3d508e26fd0d842a98b7ef4377b996e9ceefdf09e68ae5f5cde6e16d5fd5065e646cf6b65b55c2d054af2f32fa219d653592c95a0e64352b64b164b6fffc9f00b6a7431c8111357f232ff44381b8d2640c3cf2fdceb39911f6e64d9e5fb58e48b99f5582e65a999734ea5f95fd10c0663))) (s 127 (k 6 9 3 5 17 0x2542b6f16fc9b6054b079d6556f2f155fb78b34ab664a3cc4bc70fe97e102f2650e26d0b659cb2d4d5b2ce87170bcae4b4e46d9dca59f2a1f43bad79a9e690e4d14d62f2e128a3340be96d775c56342f94c942b3f190da5d2b3ed6431436dd50d79e7e24f6ce7d9ede3cc949479ede259e76fa1d8d0bacd126f425d1e46f1ee491e0960b68685c568355d20a3c8cd63b2db0aceeb60bd405f2ca626fcf6b95cad4ab3e2c97cf749519769e3e2fb1b92b119d26ceaca4a172a476cab72253a1796e464e5506d9faf2b0bb4cfb095da579e52ad5a2b30be5f6ef4bae2ba1b28cd8bc09b5eab1f54bc4ae2f962f4db67fa72e2cf94312f061b4cf20e9b1b0c234cb1ca2f3251c5bb164b76acff48ba455deddaa0cb3cd8b2b32017e963ea9192ad98acc9432574d0c4bc1aa9e6f6cb2698f3848b71e09779322a4ab45da5a609eec595d0d0759a3dcd5a09797c8d22f71dca45f4314b578bd19d8d7980c86ef1b33c4a6232f228f85e2d1ccbade4b4732fe5ed609a3dad462f36b41c8dbeeab119896df6dee7b14642532f859f2878334817419782dc23cb93150e2bc68e64c0663) (k 6 9 4 5 17 0x3b214adf17c9c783641a9d6842dcf361682f4238c39c2b66598f7a253fc2b770d9465ad1cfaf2c98f71bceb01b442dcf3cb215980d4388c799900735c0d964def361bc80af4b965949b3d17f923d19d0418a76ae82fd2510344edf2ccdbe5f6fa2ef6a335ae03406d127315901464dacd9a2556ed0b3aac06d110d795923d1459d0cebc4b8c2157e60d1f405bb2b8ec6ea8a2cd1980c8691226588cb666a65e87832ae579542150db2b404c5c69db3b24cbb2745b27950bc198d20bca221a67a9e96910574381c272a8f09fcf9346ff36dbf928b19b77ed50cab81b42a853455561b81b6fb5ae06cad56659d6f4c66c3245b11b8e48699ff525e4ed9458cddee799aa663cf1416a73c293d0f9347d0ddbd56e174332fe321aa9962324f325a643479096a7f9325a743848771a6bb6f7e0f96fa065fe886bc818281200e68e64c0663))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x800201000000080000000000000000000, 0x20000000000000000000000009fe8a0888800000000000000000000) :=
  (s 93 (k 6 9 3 5 17 0x3c8f72db0301179b609ab062f31ba3f26e64364f3b41988d82cc72994dd73355466aa2b57bd646e009fc416790ae76a1c09e8f434ceb3dba730f5e28bb84d35af48cc8dc8476b60903750ef17e0d23dd2fcf466cf3689e4600d8ad00171374ad71a3d09d52e455d4e45fa33665cd09c64d81de9438d34ea2bd19ed0ee7b43b9edc39d457a34265bdc23d7d3df382cc6e54655bc3e5e87a71913c08ac12f7d966344ec519d1c5f646cc2b44bd30f0df73d4d674349b6635a8b486ebb68e6a34f06b381c0dd10dc96bd0a6e872ce635e840cd6ecdae656e5833666990ca45cd1d54f3ce882914c6d49b6e99669bd1d239b4cdb3c188cab84540b3b8d34e5295fc931cd37498c3b57e981b65c0d8adeb01c968aa559e64474aca15e9bee8451e8ce9e9e65eb2b6cc64076a87807bc2bb2dd4431e2b40516eb4ccaf64bb709877a11856037000d4084d5487f0589eab8af1546ff7828bd598395c084228bec906236c9e9a36e7c5d2e562ccf2d769d64923d4e99a5f2819d3d3a4bd1b9e8d554e847aeacc131be46cf53620c7200d805cf344e5751b3dfcb560862fd3278023d87f56390fd5ebd21a0e7406b1cb99b3d1a65a8f4363328bcce57ccf1107a6d507b91b2ab8add4fbe15d001cba4f992d01b520cf6d1d691344f435ab9b6f06ab50987866cca2cb7a07b4d09a05a331a52d23c3441d56d9d3f868108d463306984d328cabc468d322e79b4d1a2b3d1956e370f011358a89a9a6d6a000b5c88f71367bd1353c196f7f20b749ba60991ec06c93537aff28169fae9d769918b82e43158a9efaac583a31a60346863518e5e6454ab9da64e0b7a2ed9a75598ccb) (s 89 (s 133 (k 6 8 2 5 14 0xa0ce3dc8f314acdd3caf4904cd8b74990f314acc2bf493fc8f45306fa5c9caa84266414f4ed7b4c2639eac8af476b41749aa41bda9b389a567b6d419ad4534db15ccbe545396e963ea419ab331ba80425975a324bc8690d21b73b96647f0daac9a25615bcddee09d267b40f84c8ff691cdabf4e52b414c359b85cc597038513ed2bd1d9689315de540774c4b6029b70608e532b75ab385149981d6986ad04e15f826eb1ccbb2e8bf1ac433a10a4ef953189f413307419cea19e0d06fe5a1c609de8417caa5e35d8d106e4ac3c6eb6a5664b1b4460c13ae45609ae3a6e75cd4ac6b425960b52f05b14c6f91a61aaea0bdca1381873) (s 140 (k 6 9 2 5 14 0x4a716f9037566a75cdb7a6025c9fa4068471cae9e97c9c739b107f5be211c7c5825cfa772de982829534daa3b506797ab95bd0c70aa419aa68b3dab5c35c34e173e2574b0372e92a26ba5f0159aed957e699a2cae548b65017598b5ec5750acccbada04a7d2c1daaacf4dc6027a5b6e1c1d93ed868d07352bd09f76cc46eaa7b195689624aa2d16945f988f4c6134cf44fd0aba27367a3a4833355aeb9da7e96b14c1e8e7d885bbb53227d9b382664ed5cb91425b5c3933c9175cc13280d5ab359a1515d3295e345c0d4a066c5c5aed22a258e2b09ba71105d1317bac5ed5ae4c69949b03d489fc6e8cc699311596f628d5d59a139382fd689d5bfa6bbfa609c56eb1dcf3ab7da8eacb265c8266342426fb526b1782774671ae56182e7c74a15733669b5960bcd384dbe5cb6fd71ab4ae1aefaa5ce0791dbad96dbe9b628c694383b6582e7cb6d93efb315a56cc4655873) (s 139 (k 6 6 2 4 11 0xd71566e517e0f498ac722acd7e81370f6245eac11ea9d7e98a58f2c26b289edb0e6e985587379a63) (s 130 (k 6 9 2 5 17 0x2974f4a65c478409b23099c0e729324a0e3121456f37ce64b981ea88e38fcb2eaedce6fc062edb9fe12e7b842a7fcc1d8920f04ca6ab0aafbb598cbbaed2b7f9ccacb11b142ab0e89ccacb0190d8e02c8e46a4d2dd95140508ed2e793fe892b648d63e02c3f07b04ee6c70a8e4e074a65c4fb98180c5526c5385a5486665b535db7fdb6c4ff85a0cacda83260a658b745ba4bb49aa3c1ec7229d9633d6a4576225b3d6f6216ee88a9c8d11b04ec8399b3a1824589fe6a59f11859ad736206f638134a9833a1a6df2be2a0fe2533b4b985b1046e5aac37463972a1b62dda7621ab24a9eb019d97291dde21691f1503567aa0e8ccb1a7436cfa5b40cb89a0dc39b27070928f9c81d3096c1f0fb4cf494b4695365f7e5e5f983b81e0f6b3ea299d0fd257bd09ff07a66738a76dd64bad72e839e73a08329ae5878d6ac570e5b6c97558b4e7e9ae00ce715ad3) (k 6 8 3 5 13 0x52641de845b68f622667b747e99cab7dc9310b8143dc8d30aed556f16e46a6ab4ed4d9daa7345a178d3b2e72ab4d999351d281f0a4df094b5399b71a68dc7990183401b28eb4a2cb6c5733d76a9e3c5a2739cd29d009e6c54302c2699e6b589cfb21a72348a868365a35e96d01a1b3d198d5db7b606b4e946965d29930acabc1aeba5a1667490adba35e0684d9235d956989fd50f4da7c2acd996d45a3cece100b398d311b1ca1c0fc28c56f246bcca136536e55ab3b340686df47836968d385a1c0ec9c61cc369ede3dc80bc1b844cd92158ab07542e458e6b885dc9873d526ec796d13a50739cdab10168a110b081cf88d9a73eca171a45070f49b5cd09c11160b9217905b6b9d93930eecb74bfa739b163bd361908d1c2d8f46b09a4e539cdcb85634e2b))))) (k 6 9 3 5 15 0x55b4b6519c0d8669515b652a18b5ab08e2a694ad57e9ba9b3a3da6ab7ab2dd60f4616eaa0bd05a51bd17aa39fd2b4ab3bfe8934afcb9db57d179e2a056588fd55b8912f25a0f503c5a23f3e100f782d7d57965367693fcd9acd21c0cc8675b8d42e0584993e60c734336e135abc315f4c1b28318955f96b362f34b8d4bff84fb5cf13a22ac1ba948c06ea5136f580cc868362d72a74c9338c9d7a983c269318685e2dddead7111a8c0639cce080044c0db3cc8b9490461ed3da032095893e5b3c59ba3b541d130c160f60238ae32c736597037c6dae4ff5854a2cf93b4f9448474c4d272b94d6273aac16c1e82864a8c12f744394ddf832ad26bcdbaef20364c5772f7780e8dc57c8a90182dd705eac51e895d0eb3b1c1251eb3a478d9a733db05cabe04e73755a8cc46a566b6ef73f16ad705d57492cfb649febb699a1617c06936eeb3db65ba4b3fa98a6037ad66b0361ed6104c87a84f9b96f68919d2defd186dd2b5a2198ccb)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x201000000080000000000000000000, 0x20000000000000000000008009fe8a0888800000000000000000000) :=
  (s 89 (s 123 (k 6 9 3 5 18 0x897cb574ab7a10b6a9dea2bb0bdf949835450b65e8d56a5ec54517a802e0633516c5e05e9616ab60a06f1f379e6ced4a3ce96599099d64696b17a7302d169e608f5d2d54c56d7a96ead7e169c5e60375aaab7dab11370201dab10d66374e45daa2a911674e6b0db27327e3d581a07de40f72d5919a6fb4622e4873f563245e8d79c57393af45bb40f263d6b432675ba96fd2a898b8f8bc36f2d1bc060dcc9e0f925bf7221a959d036995174a0cd12a17b99347291aec5f2d1ec447f1e64c1c5faabde0e34998501c57db48f1a06ec2d4d9a2569080179da4eb8d351d9683b4d65ab09a0484e16148f61e0e2f69a03548ebc101699d2dd6f9138f5c66411e84f93813283f1b5dc41d129eb1acebacfadb3e6e111639a38d6e3b5f273d92b147e30e77fd1cc1c8b4cd1c6835acd3c88d68ebdca085a3e8fc62fde623073cc465ffe59daa73019e4148bb51af07bb63245e05fec170856e1d07e08b05b501f84e777dc391eeb7c60147c376f1a0e5d6b133ae322ffd4f33d4a3301dad1d39e31cd8f48f7ae668cc18d60cd124346b83dff5380b64459ed1afc65b4e847bad8194d320d6b475f8dd4a7772cd6d15960391ba566e9ceb92e83be86837d0038adcbd5c3eb0ea148bc61cca6c322959c1679e6e1dd32bdc064be3e5b83f19f8a4668f385b3c8b6a6836198d95469c56f258a8a2b5005c6d03d4bc2751ca5f4515e0de6d1c6983576bd3b152ab731d908d6ae6c2e19517b924ad31a1d3f1bd3) (s 139 (s 140 (k 6 8 3 5 16 0x21ae5cc3d14dc1f916f329a07e17734cbc4d0e683e229bc4e93a419a9945e610e1b62f019130dbd9401ce06c3056a2873a321a03a4c5fc5a8d12802b445f990e763cc8075a77e56ea47b0f5119de1cc7277ea60b606372ca6995bfe8beac00d52b8eef3f9a47b24ad33e7098265ab5eb7e458166116c11101f634c785e0f6cbba8777232b5a235a6a44c23cd6df59779aa5c16c375579957578e96af34ee5becd707764f95c873a65ad361ba45fa7c52b0fa3219ce44625f5a0f56bed870770e131282f5688ff08cfd66a88ec30ed7a615980cabf5fbe1265f6418216b43976308d54647516913edae56ef7805a88ae99c5bd3) (s 105 (k 6 8 3 5 13 0xd524f254b0bd5d6623b5248f2cfd10cf73acc9223a2769b5b6dead77d676ae4c5e2e4b5d4846fceb3a378bfcb7a8df1b7d9159364cedd2fb96b4f54afd6e2f94b01a15c0f93c9a276b6db854ad133dd9214c3819a88ec62fdb7ed931ee4b17ad391a802b96b1e421f235c7359ac5785b2b2d7352ec7b0b6fb22c2de4de0503e2c06aa8cede6829689dcb35b67c2e576315dc85fa22be4e14d7ab95b0cf36ff5a21f1d2cab15b4856a312e4a4dc2d93a226b97bccc603) (s 125 (k 6 8 3 5 14 0x5341d4ad6e5e643bd8caba642b43b990c9536258b439bb6dba995332ac7fb1360b4dac3221a21b071aa5a55d8b1de1f54f02cc91783bdcdb61064a7c51bc1781da6cf8a304588d1e0d67903c04499655da6cf950e7633664b5183794de261d0d3a33f336df11a3168ab349d388341dec6b4f6b44aac1e344464dd66ffac72fc63c1c73a3a106ec1f98d61cc968de4b46f36765e0f600773bde6de70b319ad62e4b70b01a24cff4b2dcb7586e0358c509c69364f076d4f56bbcaead73ddb2b5cfd69b6e064db5a6893194c46ce86c2e16d45a08c969374200423065957aa6b07b9ee8e1bd0b0e789b7b2f1b22aec743) (k 6 9 3 5 15 0x196c6937acf8f26f5143650adadd6bdea58a67315ce74e74a5a4c349d3a1cd6698bf6fce4d05703d5a37e0f60f8581eeb836056efd2379139616630dac47426f3792d2bc0b8556e3972fe982518e196ff377845c235be4c30d29081cca696fed9447491a57d6ff07b85817f3606118da9d0f5756ff639da615ee445b287730c3557a61b61c0d8d70856c91cb97d9bfdbcd79ae5d822df2f34c6c3846b7a50de6877d2d4bd37be10163973de6b0cc78857b5ad3059bc46bd344e52b0e9a6da2f01d4ebd17935dbf425b93a08b4d4b2672b2a35db1d5d4ebd1793d552c99e0dadc47fa6074cc39c2a269889ce70325b44f54a6c0dd56f1aa275bbacec2e56eaacf798170b5cbdac5c869d7a67033186daef440adeb3aed6c53dfc92bfe69ed5a6f3a3f0d527ae6bd22662925b5bfc273e8f35e901655d2642d96e4c618359facab3c5ef5a6f321bb7e1635be607b9a3ed28c2ba1b0751ea8c83bed51b1334d1deaffe7b4cb58fc1ad859793d1a6167a29adc9da28d6c086c16c4f79c2c2850f3dcd66ed6a8f54cf22ea36bc2cc603)))) (k 6 9 3 5 17 0x16983e159f2b0b5cd4f9add42b750efcbcbb5e076cf20695903b2e33597276bb79d31a4572327ca8c72e75cc86acb51a2837dbb0c75eb2b58d4d7e375ba726e8509b3ec11f591ae09468334d16ed22acd9d59873d51acae12eb07a29d30a1a0e719e4837d09cd484fa2326e3d5b3c815dab3f2c8ce9bad73f9646b5828f79dba348c3e4350625827cbdb078f48cc6b9aceb75b6df76f57bbd5889564b3f5b6e8c3ae25c0cd275d894b7bd168f20e1590d3ae64ab7cbb93bcb976db192f4c348d583cf9247ff1588cfb349e23adb2ef4163586d823a625d11d60349683790258de034488b8241c56eb6b3c78f73a27325a03709e5397e91ee35cdf0a27b92db82d7511a31d53b8d0963ce8a2b01c2d72eeb53bc1c148b91da9d75a72fd3aded7c869d1dd640773a23382cd28b67d974e9a331aca6e8ec83705cb8d1733214ad6e59a8773a41dc91bf97a105bad9744396eb51bd00a0e7f52332511d6ab4cbe8a38f156c140f55583dc6b0198c922982c66ed0f71afb3092a35169b5af305022d130701a47a276b75a3dc9f51e4b611ee454cd19a735a68b76f71ab4112e888bc18aecd23e0709faf23a180d041994767992f339225b96bcceb45a8b44bb6e8b6dbd16eb5c8eb6ce5b8a9b6712046e8e0417436540624233e5a2dca334efb946f2c4da35ad3dce7721ae5db0936c967431e6032af7215155dcc8c3ff34ca89d2429439e26db72512e8a2bc1ea62fb4a8c2be9169bdb6538579712c93e5e8b442a87037dae475b6dcc69772a3a79312c9bbcc9ee74f2e4b6cd19ea9e7efe20dae4e0be573f88e9ba957ab1b78b5ae8643436b575ace945badb6237d55aa1d119675bd3))) (s 93 (k 6 9 3 5 14 0xdda47a0fd55daa5e1233a2d5c272e002869ca447b7df0a423d74664b5493834f0b36a7713ccbd8763305d4b75108cfcbba5439783a7752a1bd382f8b74ba4c50d441ee972fd5569f331eaa4759566362f46f457b5c85307a77524674475bd332c06b9f17c0d325196d22a391f68b2ad072996f4773cc6de7d54b64c54b71a60323e8f7649edc3eb1874341997b9566adc294a9634fd3a14fc282d1304a77241f16dcd9754c8ca5580ccfb536eaa14237cc0f8f3caa80f540f3accb82fd5ebb946477b8bb7cd6ee53a4f951b73f9aed3a36ebb6af56e7423c581c17c59aab7650a01b27c8c197f991f60b3accb52dd68d7e8a2f325a9b710a301b83f63d96822dc8e99209ae1e19d242b49acd876a47fa26af79510059b1ff9b27b3159d1884af72aae0b32d17e855dc19083c1ec5a0dab) (s 97 (k 6 9 3 5 14 0x3154f13e89b3e79021e9d7200058a5b56ab4692ffe09304af1a9bf3689f451592d7cd0c6f46f44eb659bad82db988d3391e2346b11b80e8d36abcb82dab94d25cb910a470395624d07aafdc2688ff9e441afc490f26e6ca02e7bc5ec92b7cc97aac79a2c3ace9806ae96b9e455b6cf3a66e1add2bde9317e0de9b7307868976a1660557b17f352c66a66798114f1ca256f7aa3816496afcb6105d2b5e049945b9a8dd2819a8f6bc49419a9c4bd252f06f0405c578a25db98ad6b953d9603551c91c6f726aceba483790a7852230d0b41f176ac772c407296ad32e7bd12b64bd18097c40713578b9710081ba18ef4127893bc03568cd729972c0eb96a3ad2b52e5274b98ad326389b47e6da1a240bac9de608f1a6ac94e8499564b7f90cad8fcebcc95764136e6cf3fe64935bb590e66d59add0d379989361a0c56940654394063a3aad64a830f47aa18164b0816073a8c9df9901a97eb47384e970ba960da6e9cd6a52d7b5e646fe4a54ff955a0dab82ccb) (k 6 9 4 5 17 0x266b377a852f16a9f84e3a48977a8be06d961198bec603c1b00168174b6ea7bb7375da5380d21266a85a4235daca2700dcee6a9c08029f8424c6984dd202c4067951831afc3d2bb2dd795bb89006aa25debc1c04169df19bfd6bd36bfd449e160cb7b2377126b744bbd782dc6d9e8cd4b7ad1aad3c837726ef83654d9ad0f76ac6bc798b91a645e213406d6ef99d0db6c8a8deb766cc72d781256a3b3d32a789a03699904a7726e73900d7cd7a324b26437374a9e546ad129c42f822f127a74cf371a01caf91a7cad8b64ad0f725a8cca6e464bc11a4b3dc81f6a9943dc8dff354b7dac040f3c6ebdb8f36a99434660d16dce46812929c183c8b12653654a807d334d6b6bf4edb729b52ac2a065372b57cb949a6c476ae4cdcd56847f64df7d0e564c073318679bdb64cbca98d695f27eb9a7789840bf832d7896db4ae36f1734d67e80e0540c46f7068a6fd38534d88d19b576341bed5db07a04ee2588d3c2ddf65b77751ccd7a724b77b2c49ee4160f4d3873168ab0d86a374a53e150623b2db9face74ef5eca721cd4bdc8730b4024ec76b6762fc66361629e8c5ea34fcbb1bb46f138ae111737e2bd3d1ba7cbe11159d36a7713c5688c69873e53a45fa0576f04c9d19a785d9c398933af929dc4863))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x80201000000000000000000000000000, 0x20000000000000000000000009fe880888880000000000000000000) :=
  (s 101 (s 67 (k 6 9 4 5 17 0x6372f74cb730c2f89f0ae57f588d1a58f94a6b66c6e4c369aa597d81a604ed4174ee579d9af9463acd59a45d87f5e5e333660c46de70fa362fa89397b90eda4a0d5295947a58c195345a4fa090e1bd96ec430c2f89f79f89cee499a795e0feb1194d6253ec9875ce1ec7abe7f2bd32bc3953026d5ea62f562275bd17ead1a67eb6c957935746627eb748f0898df46de54ec6637c9580fd6e58962d1e27077243ffcc4e6d35363aad160d3b1b0db394758ed5ece1cf95cbcbead4be531bb5a711b67fa41f97e39ad568d702ec7b28d711e5ee429a2e792a7e7a314ba74beb8860a1a7c90230ec7098d82cae92c3eb84d8cf307caa960a9ec5e8f067cf94d372cd65952e4471a8d4bf4f6bf598db1c8ed30c3db232c9b71a62b408c5e9fb24c0a14743331ca88311a6de798362b1957e913ce4c72a1b754ad31a18d5a6ccd6634f99b6c145fe979b2a894d8db6c707feab5a7d6544da7c4bf4e27deca56e9aafeb5a5a0d311aadb9b559ad1df94e5a67b70eb42a7d9160d30264b73409aa52853ae36215311a15d4845c69af3cac06a9b398d8becf2311ae91a7eb55a50ef7e9078a6c3de5a6b8d0869d51b0468c97eff1a042a6839482a5ef4b542719535e795a285a769a832b19ae9e57223db530654e570fabb356b6bb9f4754a58d3f2f8b) (s 71 (k 6 9 2 5 19 0x44dd263d5227d5a4401996e49913e1d523401e8dd2d90af4306a48152c1ab33c163a6db1c43fad322b54b39b4093473e62b5abc1ae4e68be61b1177c6abb8ec5600ae54c07a32ad76c23df3e01e89298ade9a3b521f5c8df3a707eb454b075e09804b9e89875dbe786624ca368c861cc13396476cf3aa5be5257d50a810c714c59960370e81af21ed90a86715a8c6180e6888d6e1ea9aff5a55d4a868c11e8cc9ba7b28ded73f13e21a43bfe11e21a5344e4f95843bfe233adfcaf1e40a9853b9a8cec997addcaf1e54e868e9e535c671f8638ad02362ba530dd2acdab86ef72d0438849e0e569628cf32257d95cf1735a305a88d3ab4b4c997d085cd316f932ee4403982d5e6a5be6b214da6ed4acd0161c6ac36d0d9690d06d9e3e6957c9a37acf5f63d73e8c8e59baf8849d674f2bc5d0fc7e5a658f31ac781359af46a4208c80a5d2c790d61da9536ae46b97824255c8af3f6a24c86957a1e162933951f324c5ea98bd52632a6d588fc691fc1b2777fa4f985723eb2a9f5b8d9b56bb5af258beeb12604c14ce852ba76ac66208783b57ef8c1391ea894af565e62b31836bd32428683b55a5510d62c86c5fa21854cb6aa5abd064ca10d63c37ba38a1b39da8a95a05a75423c1e89d6972c71064661b35a61ec7b85813855414c6d5810b215e808d127a3bcc2686144190ed4b8041a60324802aedd7fab90d066bb576b571780aaef6b5264536998bd0966ab321da3d4d2bc1b2e162ad00c0b1492f599c4d66dcf5ab4ae570e0a032a6f4d190d4e59212d5dcf40f05e8683e2f2b) (k 6 6 2 4 12 0x2c8cd021a60721a0a6dd880e04cb223c1e5e034abba46981cf385996d36a88681f018d883843c466b160f054ec6e93ce1d88a99938b))) (s 93 (s 67 (k 6 8 3 5 13 0x2524769a0069a50ef7cbb52ed5da4fbc9aed6a634f14ad4baeeced0e250feedb91cc6d9f34c3b593d0dc4d9f3434d8645a0c55abcf13da90f1b2d49e2a9fb92104958be46aea5f8ed40e2370ed5def5331415d96e97a69e0b90d49b2a66f729331b940251e6d22c584aa08894c6913506348b36d98d96e6348b60d4e6ba527fad06ba572549be7f845b4daa82c47ea57d91295f04c8683b1ca7b245c76bd372c3ea80e0bece1c0257d93af21b21583f99e6d6cb1a6a5a4d90548bf2bd72ff53a6a311bfc829159519168394e5e9b72bf2a97835590eef765f83e50ac46d108cbf46a4f8b) (k 6 9 4 5 17 0x3e6cfe7c4e0e2f9492a3c4bbd25875655a56c354fa4f5e136cfb1f8c13d4033cf1634e7367058fc5ab586df82c6a3dccd75e64c70db2361ac239b9fe634b19160ea6cfa4b1711b0f96ef1aa13cb562332ce6a559e47db2f4b57d935311d8cab418ed4a21a4df4a796bccd286867f500d768065653261c2ac7f806a6c90e3574a603b4c9e178a5f87d219f8e1ec6437cf29fff3ab6ac477bd49b85b5137406373688f99e18fd5d978fdc3f558eb5ce7cb953cf4b8b527c96395ee415f1e4d5517858d18b970fa312bdc829eafd2ab0b11eafa4f9b24466db4c95e7421a6488a8a695057ab35e96ab517765d5d56aee829e108cd50886acc1a6748c85780fab457a3975f63c64ac73a0d046b1ce9a1ab6c82d6bf0679c2c474a437cbe446408a4393167911ad5b26474a4474dc84e42c6836c90d2ac199fd4435d2632f32197d4036c8dea232e5454ba4c31f4464da6dd7d080e632b252accb51a2b95a670a2b916339a47fe5b459977a4a746c3ab119e48fec9ebdd367c7ab82643b1ce908f5b2c7e3b6cb9e48f704fe990d49fa58f1a10155db2ddc98b21238bfd22229f864e950f82d38752ef48ac4685711a15c9f6bb47776389bf48bc479592889488d7188526f4d1f2f6746934f8ace970e234c9f30ea4f5c89c928298a48f4176a419d3e2e0b)) (s 97 (k 6 9 3 5 17 0x1640f0a95bb726d8ede8c3eaf894fb5c3d76a56993e78d9b1cc2f1588af4ac07934aaef64e86ad9215d0fc50f0af126765e2de7d38c463256209d85a72b49a85c8bb10c603526f96279e64d370b95d201812b05ba7a2f8d17cf830b22d93e7e813e365c25442bbc87393003a4e1006ab2a614ed15ee473245ab01ccd49f57a920abe5e2b1e86d9f2322c1c3d49824156cf2e033b49b149ee73b82659ccd878902accb01a9952e544454d3334a5b1683d9b6443a55250ea40ccf287c291a9e96287295bd3dccf29364acc46a5f95da4d823527c5d178a654b1cb515313925abdafd3a39b26bbcb13f96b9454c070a135e2749a6713812122777b644e04c2d49c0d3382f268b0219eebf1826701aa3409b1e55aad59a85cc16d0498c471444ee6c2d4672c85ac4cabb85956c3c5afc3eb551623686a3b52c99d8b54d1645c1a3d5616a4db245d4b825c51e560354b93022ea0f99960b6144fa5cd32508729c3189cb98385c3e6bc6aac780e12a85968fbadabcb1ce8c4e39d003527d5b6d522532f17922df9fcee3af5e4057ae11ee744a17d4df6f521887c0dc3810d2922b11c0d5511aed0a74af4f1b4d5391f70f54a4d2b567e78a967a9dde3b679a3e77ae34a159a4d56f4a85c2c56233a759538ef5cb913d73a61e6a2b59aadfc9c7e98a42c154b80f2be2e0b) (k 6 9 3 5 19 0x1a585122d9e0006d9e41069427dac16b993b1ed254b99190dcb43d04f04ed14df175cd11c041634e538101104d901dfca16ac0293c5adb6466354fada832239a23c48526c36dbe5d97459cd13e886baed23cd36668b80382ce9f568a35fce0a97350ae201a26521fa9d2eb984d248d32899dad53c0ba16a11d2eeb8dbdcf26ad3299be6b48624dbbcd36c4d4b504634019aa8949314b915d6c4418acacae5ec9b688ae06c16197b6a7e3b2d321dcc6a708966ddec40a425272a8355be3b2c46a378daa44e5967401f5745965b6f56d14dd034d810dd6c500e0bb19258ef3469b2655afda15e9962613658c46bee889a649ff35d137404ecfb1a0e94af3005e1ea2cdde20c1572a632b6aef379bed823388809a1ec96aa5b3dd64cef3a813863eab2d498aed62a5eebb3fc71935a0cc16a975034b192b110be5e22ea5c1546991bfcf2c795d2a9e8dce9a653335c096741a66cf21796bd2b4ca3352ee3b3decea4c686350136cab01d16592ca022e072eec35da4acceaa8b1dac952fd545aed52e04d5487e59a751b811cfb0a00e74e0b32dd3079cda5418964a346db27f2ef7b77ff74519a9e94894196597c38d96ef01a93b1d9e492db34bed65caa4cad0ba5520375cd9ef7e0df2b0199745ee7a94f46ea37c00d50a625bed04daa9685c0dc2e249dfce6b54b71d2dba1201c541674f8b))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x800201000000000000000000000000000, 0x20000000000000000000000809fe880888880000000000000000000) :=
  (s 71 (s 97 (s 104 (k 6 8 3 5 13 0x127cf5eeab55fe41307f2fab75020bfc2b381b8cf3c73f477801cfd1de0349f555781aba4f826f59d8493307cf5e6990aceb25f3d0b3c80debc4172bf4e5ee555af1a6b4da2c0b15e7e5b8fd202af7556e8407d0c13bdd4afbab701837a5e28d96e52dec318ae8326e1d5ba57e59eda4e50f2b5e3316a6b360030d9e0e8be5a94c582da68bcbe12c59299796c2ab3ce1e138cd2a3395f4c582e1e8b9e63455588e2b) (k 6 9 3 5 17 0x425574d35ab13ba68957e03e7b366bea6b309cc6036af6aca806bc84abd357af30b13e205e128cc2bb25ea3391b64bd0531180e922765fbfc84e5cce65344f7c7adaba4d27499f33afb2a1a9e976e71af7a3ad322b5408f46bb4b205f9ed93bd8b2add6574bd567de2b11af4d457c531fa04f19358aed546c374b530fa97aea8084eab877a0279580f52f4d50b58ba2d5c1dbcf17782d6a70925fae035a9dd7a96af07a9048e7d0aebd480deba4d14f2ab04936f2555aeefa4e826d85af311b4d49b77805e779bbc03d604cc665ecdf3e168575525d9426dacd32e171e3eda4788f2a7a0afcfbaefbbdcba65b7404d33e79b6cf9b27cf474fe47ce06e9fc9ab2e7397e35e736921cdaf42c72f5e3952624d0afa089aa4d884c1718afe5fd5d777d21cd598c471963d690bea44e0431825933b88a7192e7a344c31ec3eb01f561bdc1ec0db7dd9391a078714bd4f9fcff4ad79409c3f56eb3388d14ce54035db2944e8d46e01728397348715046633672aa770934c7734cee1400da9d0ed4a8b3707e07cbc884698eebc2d64b7797092d4ee691efcb3cd282639a654b5ac13e5ab31214b510f68b79c124694d826451cd94568174469228a6e9fa73b689a9a966b533f4e569b32a623c19ad1195479e452230e6141368f622d526156b2cdce4975a7cc8466d8c6692222e4926e1cdc3568912cdccb611be88f37779a067d269585209b2d4bc112228a74467baea16e2ebb527f89310f2e5a0898299f438c06f58257c835aa7bd51ee3f2067b8510fc5b02881c9162514e88c699baa3fcb53740b50bf0bb74b11873eae4b)) (s 105 (k 6 7 4 4 15 0x1f92a5ab9ec49ef5e0f7f305ee9c99cdc1e86ee4f1fd96e6cf2d360d323953a5baa223b33468f468f23d8eef44b53146876b68b8a70b493a9b2613629e532da8462075cc87b9bfa4c84ad15a984d0fef9714e09c96f587309b7791c72a930dad60ef3ccb5cc6d36cab0ce0ea40971f5e656209dd11c69a24785ad432cd3c7e8de6c12e8407361bd3) (s 89 (s 100 (k 6 9 3 5 20 0x2b734a9cb90fc9723364baa131fdbaf846ea575e2f8b5ea2d4662b8fb31e0f7b915d73a523d6d23e0c94977d70a4704e0fa94bc569a47c7374a975ce699adae0ed2ee24c5f9243f82e43349a619dbf6cba945311f92cd30d6381a2d81a55cace607bc22e469b6df3974da45d9735422af460982fd79a6c69b7474cd1449a6da665689a5e4c0e09b26ebd2e565b891e69339ce160ad13bde60e2421c138ade9f261b98d86f4ccd33c09a232ade6c17c5c2cd37951571d06ee5755c2ded772cf973c6c1c5374ae5ec378c6982442d395a09ae7846cd96d40f8a41346ebeaf76e704f21f9a77c84990c8b09b4a2a0dd686ca19e6d688f460c1fa45f410fc870b68fd5c138523f9432b9cd32a7491ff9e5d559886a60953d4ad3d267b6d8275a4cd60f443ad23ed09b05c8a0744353af3990ecd3837498d6433c9532f978b44f639b721a395ac461bd4e186734b173c91721dc576a55a5930462348feb4d3ec7392bedbb03d8e4e269322b89b15d16b5331ab3c19a760e8b0a43a26218dd50b7dba59d3ab8f5215a48b50b11f56d5ae61bd8a2e841496d06ebbdb0496e24aedc3331ea6b9752791bc422357837aa99a8c1ad5a3267cb399a573ba42e151610ede73bce1c92e5cd371cad2d26215ed31d7304d9c9975c0da69d5120124998ad216fd8afc4f548b890990ceb99cd5c88c97a148a433624138adeb) (k 6 9 3 5 16 0x348d34f63881faecb05c4bd39adc58a705cc7d5c642f8ce9c2b8be489159f968e1daf354cbd257c592d13dff7c678b91b2db4fd721cad4bdef11c2f7b966bc59538af548bd3870a404425e2da4460dab25ed1eb9c097d17169974ef00b0a566f4f3247bd353875a3566b4abb96e97a1ad2a7f598dd2499ae159813da6984be7854fefb4f921716f5e562bca9b6b9f5b968f068053e38095752f21fd6e5d534cb7bd417b4d2095c24269962242d4f38746ca88e5074b4f8cb75e10173ce1ebcca29d2fde29f32d191654d11db8514f57a897efea21896d5b2e2c8ce092296ed1679a66782423abe9a846a56615b4d56256ea048ae475a750208e418f155bb2e1cc1965de4516234b9495672a47f22ee5432f46f4e53c4fbdc88fbf7bab8d2a286365b4587753334fef0ac4697147dee5a37acab)) (k 6 8 3 5 13 0x63436b3321e8d1eb94a37b51a3033cb9f253355d9c8fb55193ad03162354b0e2cf6e97223dbcc12826d92cc2d8d5e6e73b1d631a7d32195335bd9b389643d3ef67bae91db223b395322e530ba487693463705ee886f5ced13d9d96f510dab2add30b561b4682583c440a8c7650e45b67009c834d33cc6d59530da4ff15ad586d12c96389427c47da5b63f4a256d59537af2b549e766883af66a244763ea3e68a6df2e5ae1ed4cb62ea11b56c9cabce72d42b3255e552de74ab99715c13d3e87e39a790fddbece6e1ec3e87ec9f673b562826d5fd3bda137459cc98a0990ec87885ec40b1f23ace950ef4546736f915e57c5bd3ccbed41af5de88a0b90ec8ea9139a74d7339cc876436afab1a073)))) (s 75 (s 97 (s 89 (k 6 8 3 5 13 0xc5a5b4c968a9b4d7a8ad415611e50bb29561ce9628a6831e9a440ab11a67c04cee1964fb19e9ed218583b1e597b4f5e0b146cca9c3839101dd3d6c9ebc134736655d86c7301b99f0b4655cdeb22e321b7299173da40f98b75873de714c52878caad3668d67cb69738a7564ccb68281d46fb40f15a25ce55e0e94dbd9761b65c3f4f348ab0e6a5ae7d2a3057192d2a15623716ad6245ca960e2b3cade243ae5247c52a663b2ada55c8f11a24718e6e88f2ae63eac0b) (k 6 9 4 5 18 0x44f3003debc55300af06bab5e170b4b975b510cf8ab5a8bc5503897555ac8683257aed4f5396bf46bb6af6be12f59d6a9139ad107cc92cb2a5cd4116fc6ac958885d6242ac93471490c2e2b44925ab50bdd021f6b5040d469330205ad4f59559709d4a178a7bde13872da97b27eb266a5da9e62b02c0793518423204f7240a7e3926f953e91993ee961254fb9ccc8f1523f7839de14ed1914cb24702cc665ca5ab4eaa4df5af2cb24df0509e9c1f2f498add11fd952d540ed5a7366a35080ed5a7f2aaf0649a1acdbaeaeaca503c477bdf5af4ea66385a673a2480c49d2f9526efea62411cb48f022cf98d6b21bb3249ed02cef35b2e1255fc8f6e909f779e66478cdc0a5b57392da4dd59e2a1601460a47b2c7cbca4a71da4d84929fbb11947ce5576923cd423c0bcf3daf432f2b52678052f07935296f022e4f2b59b360438af8b7da5340beaebeccadde7c21d908fa22fb2098ae47fabac06f9fc5826cb3dac40780dc66a8be385bbdd4806f5acd0e62d2af33678acf2c392a534b3e0c0af489f6235ce1ce6645ce7432d2a42e66937d1a5b249b80f04a87352dabdc91e04c9b3c8f0216d966c99693ec16f3323cf681659b448fede984780d0a653666ef38e777aa80c4691e0e93c2e2998fab)) (s 89 (s 106 (k 6 9 3 5 15 0x21207b203d96570e0352ec6ba499c2579a5d0a5c1f8ed727c354077fab0ecd4aeb650ee7b469f59f36551a2cb22e123fdd229633596cbff0776537898cd29dad3f49e48b05801459a4db19a234a325a6d4f9213579b2e1c18675679874846bcc807319b43619d5b298c18071b0dc2cca29b566b7076e7f98f31726896d425c59c1d8a3cfe87f68a1c3db6fb35a1decbf98f2299164b6efb202f26b506840f6dad0321a642c998d9ef6fb52d32e9ba6a267b95ada691eab6ef02f4b5a6f4f157865a2cb8902d27de0d01743fb29a3ff74d73a583990ffd4aeb22ca698629b0cc06aedee17315b65c48799e439b578356a2b34ecf7de6b4d1ead11b4e9195e266b0ceb9e2c1eeb0e66514debe491e89838a6f92ecf956bc5076e333669440168076e39ba0e669b05aede01b0d6ad2d37ad10ce73d5d540764f48ad2b8e814f786665953) (k 6 9 3 5 15 0x94a2707137eb7523e298721c584d6211feb8a2a47e989a4c69a438bc5126a56715a265363508e9ab566bc7acd69ed27d8ad34629812b35e18f2b19ae5eb92723ec68284c8f51f240bbd595385b091ff81f136298d3b4e92bba054309ad406fd44e6b4de9e6d72eb3419c88afc92a22c53eadab840814cb4989456336d3200e4fbc1b03c75190fec12cb47fe67265d6bb47fed5916084d61828337485f6332f0b4debb2c26c5f09b79043ab6536e61a1bc8d1d95d267b247a93d3dcbd623cac5a47bd7567c923f28cf146b48fa640d1267eac46f25ab7184daeef58cd3bd7691f658470255a8f98341a77f56136bbdd3d684cf6f518d9e60a1785e7a515cd68934969b932e6e9ba3e60d9a7cab5dabc1b75222bbd7c4cc6c5752757ae546a9e66372fb2c4ccd3b0b5c9e52f374e97de0ede1b5ceea29a93d615873)) (k 6 9 4 5 17 0x6a40ef405106385a497aef4238c8ffca847bd74a0278a5dca985aedb049cad89ab1cb5e032ac72578e61694ed29e9f97c98625086bde994997a084af2d16b1f52a7ad1998ac2d066cc2a6d7e4dc251ac4c8b55a5929dd246991e99a6402a52de9a8d22ff348f7a6c4f0e47accb5ceb14f25a45bd764f374047ef0a9dbf5488892b4667495ae54dab24937b5a17a24cb42d4787ac92235ab01d8ecb59b496278f938ec35f79ba23d49eb1ce64031323a8dd3d4ac6342afab35f3c926aa43f87711654bbf08d4142dab219aa9f2a45ce48fb2d93a788ec6741cc67b673ef3413e9374471c8f70195319b1c66f8b14dab69b7b70457e6556344c95732d922786d0054ec715c2d13b5e6913d8d33eb4abd8f410c39e65c2aa8e29d4e88e2039e2c5070a9ecd4c810132c98611ca90cabf1aa405e5f0d1208041027a47cda6906af8b46134bb926ab44a90160310b548c36495afcb54e29571454ccb7a6ece721b6aba19df045e6396cb99bd902d487686dd3e59fcdd8458961b74bad702559a653673c5b27afb2c8b2a7c3586e0cd36795756c34a73b07f74b73be08bec8a839c355361b74966c36e77c19593351a2427b22e71696b4d86b30fb95f64a5b56c34fbd9fa869a2569a7b4d83c8bdba48adc4f729a47e967cc93cab4dab35b2f36e5f9926f2335b2f8b7a63b4a6b5e23b2b5ab5d4807994cf5ec929f886bccb22cd6ee40e1fb1dca593364f5e49b1cb37afeb))) (k 6 9 4 5 16 0xbb7a913cccf247bd069daf479d5cb9095e0c8a7a038f423ee5863372985d46d450997168b6a900d46dd64385f6dd7080c8fd5c257ad12d9dac4e2f3003ba23a0d8b94bd152734011f06ea47b202e2b2510c0828f8b327e345f0316916c19009e264e2c521b48bd0aaf2f69a14738f34665c06ece1ccb9c4698c36a8cc9aa99fc68fe35ac4630a78de103d48b9bd3f1aa58c2e21747c6b823c08c75ce1717587375c6e2fd2e6a729aa1c6478254326f565a242bced03d09dcd2394d071bd90c9e0d0bdf209a0dc3b1e85ef9c5c562a9489802d152ccb8397d9453d60392f7202c7abb43993b29b298261b4058ed76873277f4f27a4cf721caed986f72200033e57ae34f15eb92d5da030847c404cbdd2f40e58c9681e1019594db190ca994d1261bb3dca93b2bba418f8bec88f2a76b436b908d4ae2b94af7b2deba5561e4c679f24ae1cbfc98b7a65b5d8a4e9d242ef4e948020c3663742ee92e645bd0a9ba5eb0e725ad3)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x201000000000000000000000000000, 0x20000000000000000000008809fe880888880000000000000000000) :=
  (s 123 (s 89 (s 71 (k 6 9 3 5 16 0x19aca07a3835201a4db596434c6741a275873cc99e6b2b3ca1ce83be87cb57f3d95abc8d79c566956eecd117d274f35d0d85699a76c88dc184396843f49b3ca4d0732a66b7143bb054d9c30a7590d57ab0e7735d383b4ac94369091c5faa97c5e39d4aa231e56e9c3ba5f94434fc395a0eb3ecb0ce43475da4b7f2c1a61d58736a64b33436b9257a22b9a2596f87749e4c683d56a42ad301a434a1d61cca9b563b629d244df36ccf314e26843bd7d66d678e80d779859ae2ac633755798fb29bbdec98a8012d4669d710733cd7a54f60e839ba669cb866bab6ac12add4e69d27ff9ce9c68ac5cefb9a698dbe4d9581dd0783514d360b5c75bfd541f8cc63b5596116b129814c7fb6186a3ba97e79ac8b3a61b64fab9586d9acaf2ef3179dee90af82ce0373da6c2ef7821170199fab3a6ab5cf9cd77de2706b75a9c22cef0e6f5ba6d5c253a4c0e962f748739e5274769ca5178376e4be7dac0b5f2d59c38ba7a62b30e7e33cc5f874be8a33a3e2f97d24bbdbe6f30092e68933cfa4740231234cb2f9ce9f9739c3e9e62b3c9a3d76267e30e7d5bd3) (s 67 (k 6 9 4 5 17 0x1ab7fde628e5bb04e191321dfaad264ec86b0688cbbb3e5a094539d701b473267348b8ed71a281d46f5bb3175af57fb11b979d6bd5fec8f7190a6b4e66a365d43a1315b3c06d5ccd8e050c9e24340e5c62cc4a58f67af37afc7338268b5e82ba51cfe9a99461d78c853226e981d8d0690d11a8cc7990d0a64348f231c9e07a420d67346f819945b837ad39ee6048b1c4eb7c6a302cc6d7799a45dfbb577467d20daa3dca9f4ac73355bb83ce962b7968d6c3a8a6b87666355438d0522bc1d6d43a177498dbee8299d206ca85c6b5629eb2b99ae520c9d8d15d2427cb50e04c5ed835873d5b080e99d61b66b7ca33414f737ffcbd7c7cc9c2997329b37d90d6f901bb941a8ed42937d8d52f90a6e59d3f19161b6f834014e8a8ee6881d03b7748d7a4d1f082154609ea3a0e645d28aa9ec6f962623974a0dcc9f28d79e6f04a8c8b3a61b4e9142712f980a55a1d36ad4b7524e0c9364dd7012705f37217375e4c5f3494c06e1c8f3185345ba7a6ec4448d6895a18d27f8fed3f929674fc76ae90a78ddd3a0b9f16490da630ea415f1994dd4f8cc173249270776d89ff4cf3e918723a7d5bd3) (k 6 9 4 5 17 0x2b3c7d2837919587186bd78a6c6bdea320586de5a046cda9872117872c9e88b2a65b66838d7925c6b348f1da0598d12a58736f15dc740f454b4ca9e2a53f02e060a677ab0fef056b2f4d4c82de843af888b91aaf8d36fa942eb4008669b2e22d6aef40ced3235199369a8723f66a1c0b1580a2ff4b752cca022ec719bfd2dc76f7752df361fb1e7c1b03c1d645c8ce99ad33e1d96b0d1fd8ad32e67e33ce9f838b31a422f5107c1c7990178b4bc5da97731a74fc66409e2c1a96f4f18629cbc7cb79a75d41ce1416272f869130e92c7b01dec9bd7aaf7ccd7231fa6d2e4ac6af97968b15c3bb7b0c591715f959227782a972f525de9719833b045f2f29d6d596ddeef5d90732a70a1c95000e26ebf40e743b6c7fa39074b8305039d18d2bcc8731ae5207ca70fa515d2d03e8f7196d518ae1fa8e839b2da3c16ed5374719ad64b959411eb0c6ecc522a0de865629ca697ade6b53397e512bcc87311b9664c46ab0126365f3e0fc7f506d8bfa813e5e0e66f831a56234924902f0717e28bada95f065f0be7c5f35c5f862c76c2f8c39bd359b95d4949d50d6fedbe7b2fa8920b6800d19a41bcabfdf7096b510d8ad263b7a995bcc76f532aff63b7b9913812cc869dfd56445dadbfc37d30c64ee72df07aadd0e45a8e53e4434ebea4cd97b9039d45635833ccf80ef29f135a8418b616cb039d4576341ba798c5ef52b1e6d760265bd0a11ea464f4bc6f4ce9ad3))) (s 97 (k 6 9 3 5 17 0x2ae3ff57ab8a09a33738f808c791e76a01d7f1237d5cc91e4e55d5a56a5b27324791826cf00c305a47c48f8a636ae26917624172da472be40160362f153f168315e5b05c18a7830398449d7992ee21182ea4039ad184dcbf430dd9a241329e240c898655d7d2f160932e978f7a6bb40f55a55d7992969580d23cced50c8cf2adec801928d9404a51204d59969962cab4183acf0754a63c08f5e3b70623cfa1b0733c280ebc043bac548e5b4c89f7cc23e1238bf44785e680594d15ca752dab39a046a53e6ba49d457164926ea12c7a4a69b2da23c04384cb02c06ece8bd4aed44b0fc6d40114a88f8a23cb41e281701a15d486f7a1d34af151bca718ac12a341c8da22c8534af8b04a374cb268b04b0ce88389a872af440de5281488e55a5665b0d4602996aa07305903f11d795ba95ea7f1037c39ceb2da7349f012efbe4a2c0bc003a5f0aa77f8800b83bae68b204033190dd9ad3) (s 101 (k 6 9 3 5 16 0x171d46e078a99cb267d2d8cab150e6b4f96c175a096aa3903c29d797ba4cbedaac02e42c735c340f17f17e169aac2db208e53026b074e6443e282c139aa7cd7ca55cb360ab39a5961c1656033c81e2fe2c4b9a69b72f19a5bfd3f5454395be57b8ede261ce0be5d145f2f8d22013e521ea99c0b0b9a74f17e1d38794d854656439ae282d5247e26490e29ab19951654d46d9c0bb0d516b6206f36d6c797e39af972a2b8b12c8b01bca1c9ae67cb5197ff22e2849f9a2a3bb0fc444aa5f3329bcb54b2bedba38a6c30501676c95732e2fe56652554cbd114cab85a540e7458ed556a19eaba32ada6e9dc8896ae38add287304b17e0edfa074a61e2f9ac50023638e4c198f0b85d38371816574941a8292473acd383d1d65808022ad54308677c4de6e698abacd02118ab976ae04e948783cac144f8506b5321f561ce0b6af960bb266fd3d81a6f911c409648514b6481763448cd23e0663cf2a32e8b65c3f518f3caa94bbda760ed993f563b58b9add64e23e9aa09becd66f3503e2f4705cede3e8f29a5454d698e59b9516bba42699084a6aaa7f160a5132a38bdc60c46e1e2731c1795d2f884a8cb29b6341aa9d1e532df1bab8d39928dd693958331c16534960fead9395ad321bd3) (k 6 8 3 5 16 0x1367ee4cb7208d153a2ad0879d273c06e42e08d32f33992ad090b5e8a8032e1e4cb7211330d80de3fc59fb92a32c19b2dddaa444ccc3691e54f73d5e1e98d35dacb529f8dca9a0034ce998d2ee02c8c741a35fcb11a83c58ecf15520057a2647290a31fcacb44b37b19d3abb481d4fb93a31cc6f42350f9952e16951e8e83401956f432e8b1dbc5145a31ce895d1367b242ba53ab649d634f7243afe4b16c7bc91e34d06e412c769d775a1c75a77c275fc7d590c73d7a26c62315a09d1c2d73983ae57f560394a526b6583e9debb0a2e2d169d794837440eba537acaf64bd332e0b)))) (s 101 (k 6 9 3 5 16 0xfce4d3e15e2ced40e2b54b36eb42189849f36acaff1b65ff94a17d8fd7ebb9ee9c2695e15631661cd99aa481771beb65298179e056845a69b852348b6b93e1151e62c018ed3ae480e6b1559a04c8655be7cb2a6f93e69d8ac7290d9742d7c9aab3c91de5364f8182d656af065921957594af6a7580db3ad3ccad2ceb790f96ab91b2db005e45ac8ee78b03d26af4e9ec717e5bd386956b89b97f26fc11175764a666bab1dab43ae79a251ead15bd69a383d4a8d59acdea53d66ad3119cd362cdbbfc1c17c6016998e4b44d95571fc12dd5b98b9aa423d192513800b824b98ad9759aa588fab04a9e54aafcb59af4138b7707e5431825fb82a3aaca577c1d1e734498eae22c779347f02799a672716ec564f5a769f1bee1355b0554e84aedfe7277307f0dfd33938b76b4b4de66cd3b9493f0ac760b7b9e5d4c40ef4d35c61099e660eed7ab4cb6f736fcc966ca998d6b21993) (s 97 (k 6 8 5 5 16 0xcb4ef0057bae0e3de98ed52f26db139d795e5b78f51e169965cc94eceb83e5d24866b48f106588dc9a475bd4b62cab250648e4dad91023da52244156d95a03332d46834cbde801950a6acf682b4e92c455bd0ebf000cb2c9d7f2fa65c0004657b2f85205dbc0703eae1215cef2ca96f5d32e21384a515c0cf3136eff2cf264b5e928c07170582bad31bad71c52d71da2b4eb7ac174f7ce9296e99a151683c2045c923f4b419374bbb110f5349836d6dbbfc9584d9eec44206993114658addbc96b5662eb084675fa92da09cc800cab949d628f149e8f69a6e13a7997bcf9c0e3245c8c46b5169b79270642c8920de471719dcc8fc6a30deba47815d69c1fd24452f9691e1eecb5eff27c920a59d6f4e4b) (s 89 (k 6 9 4 5 16 0x8d55a4565a647691655ce9cdeeb42bcf67e53d6835e6bdfe301a759d74c9dfe02b0e77fdce4b729b2dd6a064515ded96e4c34bde9ce1739a60dae4cebe2d029ad4dab87ce74f5c0cd397d33f8d071456e5eb8669f3c4fafe25a3ac8b91a665b811391922cebe662bbdfc9eaf1c931c51d381825ef91c176aac3ae8b61cbd97e9b241ba516cbe2d47c91da1cca5aed4c16e1306ad4e00d14ee2952ceb1da83503fdcc94ee58d58ed74e958dd2fcf021c769d6458968a9e0ab7ea418ff47bc53997fd12faf1556603c5c55664ddadff5675b2927af25dcb0cbc532b2519d315d2664977b85285fe9663b65bdb39a7ab479b29b7e47521d969d6459533565c18ed9a55b83fb6db58ed561963335ca61a74c675927ddb33adeb2af155bd902ad081d735ab5de8815795695a101489e0156c9f2ef7a94161cc7faca55fd6d346840cb3acf692db1fa44a2b24d2c0c1bd8b2f3379dac81b24683701d657c5bd3) (k 6 8 4 5 17 0xae0f047d9cf275ecf220b07cf15b199156a294ebbad8af954597c5be441dfea34e2de9a64ebd96559dd3c7c8e939934a0ec623d25c7dc6733228f46595663668efccd9716f4e96c3d2c8f3c5c8a5b0f40e591e78b9013b64ee6c72143af1ef4c384fb64a809b63901cb2e251a95c69c7bd315dd2d89165c41c7a5b364d9e6f7c80f9446f4b2ccbd74e7163dbc6da28926f724fb23e059fd48f918ad9cc8abf51a71ef4d41e6cfcbc7c8f94c8ab0da77993d3506dbbade737cd9f33c4f52375a944a82c46a1e1eac67a659574b07f1ef4f724527502a079bec699439943d59568b9507b571ef4e799337cc559e0806a075be5d5e240e65956d4a388c69e78f4a6f4f4b)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 95 (s 97 (s 136 u0 u1) (s 94 (s 131 u2 u3) (s 100 u4 (s 118 u5 u6)))) (s 119 (s 106 u7 (s 100 u8 u9)) (s 83 (s 127 u10 (s 121 u11 (s 139 u12 u13))) (s 87 (s 131 u14 (s 139 u15 u16)) (s 79 (s 101 u17 (s 131 u18 u19)) (s 127 u20 (s 131 u21 u22)))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
