import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for the remaining H4 case on 217 points

The general SIMD checker is reused from the accepted proof
proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H2.lean.
The branching certificate below is newly generated for this exact case.

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.Green218Certificate

private def Goal (N:Nat) (c:Nat → Bool):Prop :=
  ∃ (b:Bool) (a d:Nat),0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t:Fin 15,t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i:Nat):Prop:=m.testBit i = true

@[simp] private lemma bit_or {a b i}:Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i:=by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i}:Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i:=by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i}:Bit (Nat.shiftRight a k) i ↔ Bit a (i + k):=by
  change (a >>> k).testBit i = true ↔ _; simp [Bit,Nat.add_comm]

private lemma bit_up {a k i}:Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k):=by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit,Nat.testBit_shiftLeft,decide_eq_true_eq]

private lemma shl_eq (a b:Nat):Nat.shiftLeft a b = a * 2 ^ b:=Nat.shiftLeft_eq a b

private lemma pow_dbl (n:Nat):2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n):=by
  rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add,Nat.pow_add]

private lemma testBit_lor' (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i != b.testBit i):=by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i:Nat):(Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)):=by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n:Nat):Nat:=Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i}:Bit (low n) i ↔ i < n:=by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq,one_mul]
  simp [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private def joinBits (k a b:Nat):Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi:i < k):Bit (joinBits k a b) i ↔ Bit a i:=by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or,bit_and,bit_low,bit_up]
  have hnot:¬ k ≤ i:=Nat.not_le_of_gt hi
  simp [hi,hnot]

private lemma join_hi {k a b i} (hi:k ≤ i):Bit (joinBits k a b) i ↔ Bit b (i - k):=by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or,bit_and,bit_low,bit_up]
  have hnot:¬ i < k:=Nat.not_lt_of_ge hi
  simp [hi,hnot]

private def tiles:Nat → Nat → Nat
  | 0,m => m
  | n + 1,m =>
    let v:=tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n:Nat):Nat.shiftLeft 512 n = 512 * 2 ^ n:=by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n:Nat) {m:Nat} (hm:m < 2 ^ 512):tiles n m < 2 ^ (512 * 2 ^ n):=by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles,tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq,Nat.pow_succ,show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n:Nat) {m j x:Nat} (hm:m < 2 ^ 512) (hj:j < 2 ^ n) (hx:x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x:=by
  induction n generalizing j with
  | zero =>
    have:j = 0:=by simpa using hj
    simp [tiles,this]
  | succ n ih =>
    rw [tiles,tiles_shift_eq]
    rw [bit_or,bit_up]
    by_cases h:j < 2 ^ n
    · have hlt:512 * j + x < 512 * 2 ^ n:=by omega
      simp [Nat.not_le_of_gt hlt,ih h]
    · have hh:j - 2 ^ n < 2 ^ n:=by rw [Nat.pow_succ] at hj; omega
      have hle:512 * 2 ^ n ≤ 512 * j + x:=by omega
      have hzero:¬ Bit (tiles n m) (512 * j + x):=by
        have hbound:=lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide:0 < 2) hle)
        simp [Bit,Nat.testBit_lt_two_pow hbound]
      simp only [hzero,false_or,hle,true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x:Nat):Prop:=Bit m (512 * j + x)

private def Fact (N:Nat) (c:Nat → Bool) (b:Bool) (j m:Nat):Prop :=
  ∀ x,x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa:Fact N c b j a) (fd:Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa:Fact N c b j a):Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m:Nat):Prop :=
  ∀ j x,j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N:Nat} (hN:N ≤ 218):low N < 2 ^ 512:=by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq,one_mul]
  have h1:2 ^ N ≤ 2 ^ 218:=Nat.pow_le_pow_right (by decide) hN
  have h2:2 ^ 218 < 2 ^ 512:=Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g:Nat) (hN:N ≤ 218):Masked N g (tiles g (low N)):=by
  intro j x hj hlo hhi h
  have:=bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m:Nat} (hN:N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b:Nat} (ha:Masked N g a):Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b:Nat} (ha:Masked N g a) (hb:Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m:Nat):Nat:=Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m:Nat):Nat:=Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m:Nat} (hN:N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m):=masked_and_M hN

private lemma masked_shL1 {N g k m:Nat} (hN:N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m):=masked_and_M hN

private lemma shR1_at {N g k m j x:Nat} (hN:N ≤ 218) (hj:j < 2 ^ g) (hx:x < N) (hk:k ≤ 294)
    (hm:Masked N g m) (h:AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k):=by
  have h1:Bit m (512 * j + (x + k)):=by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt:x + k < N
  · exact ⟨hlt,h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x:Nat} (hN:N ≤ 218) (hj:j < 2 ^ g) (hx:x < N) (hk:k ≤ 294)
    (hm:Masked N g m) (h:AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k):=by
  obtain ⟨hle,hb⟩:=bit_up.mp (bit_and.mp h).1
  by_cases hkx:k ≤ x
  · refine ⟨hkx,?_⟩
    simpa [AtBit,show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos:512 * (j' + 1) + x - k = 512 * j' + (512 + x - k):=by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r:Nat):Nat :=
  let d2:=2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N:Nat} (hN:N ≤ 218) {c:Nat → Bool} {j g d r:Nat}
    (hj:j < 2 ^ g) (hn:¬ Goal N c) (hd:0 < d) (hd':2 * d ≤ 294)
    (hmr:Masked N g r) (fr:Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r):=by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha,hb⟩:=bit_and.mp h1
      obtain ⟨hx1,hr1⟩:=shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2,hr2⟩:=shR1_at hN hj hx hd' hmr hb
      cases hcx:c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true,x,d,hd,by change x + 2 * d < N; exact hx2,?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2,Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx,h'⟩:=shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0,hb2⟩:=bit_and.mp h'
      obtain ⟨hx2,hr2⟩:=shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx:c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true,x - d,d,hd,by change x - d + 2 * d < N; omega,?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1,show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx,h'⟩:=shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0,hb1⟩:=bit_and.mp h'
    obtain ⟨hx1,hr1⟩:=shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx:c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true,x - 2 * d,d,hd,by change x - 2 * d + 2 * d < N; omega,?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1,show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2,show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N:Nat) (c:Nat → Bool) (j d p r:Nat):Prop :=
  ∀ x,x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p,c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb:Fact N c false j b):Run N c j d 1 b:=by
  intro x hx hb; refine ⟨by simpa using hx,fun t ht => ?_⟩
  have:t = 0:=by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN:N ≤ 218) (hj:j < 2 ^ g)
    (_hp:0 < p) (hq:0 < q) (hpd:p * d ≤ 294) (hmb:Masked N g b)
    (ha:Run N c j d p a) (hb:Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)):=by
  intro x hx h
  obtain ⟨ha0,hb0⟩:=bit_and.mp h
  obtain ⟨hpa,hca⟩:=ha x hx ha0
  obtain ⟨hxp,hbb⟩:=shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb,hcb⟩:=hb (x + p * d) hxp hbb
  refine ⟨?_,fun t ht => ?_⟩
  · have:(p + q - 1) * d = p * d + (q - 1) * d:=by rw [Nat.add_sub_assoc hq,Nat.add_mul]
    omega
  by_cases hlt:t < p
  · exact hca t hlt
  · have:=hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (by omega)]] at this

private def Need (N:Nat) (c:Nat → Bool) (j d p s:Nat):Prop :=
  ∀ x,x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p,c (x + t * d) = true

private lemma st15_need {N:Nat} (hN:N ≤ 218) {c:Nat → Bool} {j g d:Nat}
    (hj:j < 2 ^ g) (hn:¬ Goal N c) (hd:0 < d) (hd':d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))):=by
  intro x hx h
  have hd8:8 * d ≤ 294:=by omega
  have hd6:6 * d ≤ 294:=by omega
  obtain ⟨hx1,hb1⟩:=shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2,hb2⟩:=shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14:x + 14 * d < N:=by omega
  refine ⟨h14,?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false,x,d,hd,by simpa using h14,?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N:Nat} (hN:N ≤ 218) {c j g d p q st r}
    (hj:j < 2 ^ g) (hp:0 < p) (hq:0 < q) (hpd:p * d ≤ 294) (hmr:Masked N g r)
    (hs:Need N c j d (p + q) st) (hr:Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)):=by
  intro x hx h
  obtain ⟨hst,hsr⟩:=bit_and.mp h
  obtain ⟨hx1,t,ht,hct⟩:=hs x hx hst
  obtain ⟨hxp,hrx⟩:=shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_,hcr⟩:=hr (x + p * d) hxp hrx
  refine ⟨?_,?_⟩
  · have hmul:(p - 1) * d ≤ (p + q - 1) * d:=Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt:t < p
  · exact ⟨t,hlt,hct⟩
  · have hf:=hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N:Nat} (hN:N ≤ 218) {c j g d p q st r}
    (hj:j < 2 ^ g) (_hp:0 < p) (hq:0 < q) (hpd:p * d ≤ 294) (hmst:Masked N g st)
    (hs:Need N c j d (p + q) st) (hr:Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)):=by
  intro x hx h
  obtain ⟨hpx,hsr⟩:=shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst,hrr⟩:=bit_and.mp hsr
  obtain ⟨hx1,t,ht,hct⟩:=hs (x - p * d) (by omega) hst
  obtain ⟨_,hcr⟩:=hr (x - p * d) (by omega) hrr
  refine ⟨?_,?_⟩
  · have:(p + q - 1) * d = p * d + (q - 1) * d:=by rw [Nat.add_sub_assoc hq,Nat.add_mul]
    omega
  by_cases hlt:t < p
  · have hf:=hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p,by omega,?_⟩
    have ht_eq:x + (t - p) * d = x - p * d + t * d:=by
      have hp1:p + (t - p) = t:=by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d:=by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d:=by rw [Nat.add_assoc,← Nat.add_mul]
        _ = x - p * d + t * d:=by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha:Need N c j d p a) (hb:Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N:Nat} (hN:N ≤ 218) {c j g d st b}
    (hj:j < 2 ^ g) (hd:d ≤ 294) (hmst:Masked N g st) (hmb:Masked N g b)
    (hs:Need N c j d 2 st) (fb:Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))):=by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst,br⟩:=bit_and.mp h1
    obtain ⟨_,t,ht,hct⟩:=hs x hx bst
    obtain ⟨hx1,bb⟩:=shR1_at hN hj hx hd hmb br
    have hf1:=fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,hsb⟩:=shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst,bb⟩:=bit_and.mp hsb
    obtain ⟨_,t,ht,hct⟩:=hs (x - d) (by omega) bst
    have hf0:=fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul,show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N:Nat} (hN:N ≤ 218) {c j g d st b}
    (hj:j < 2 ^ g) (hd:2 * d ≤ 294) (hmst:Masked N g st) (hmb:Masked N g b)
    (hs:Need N c j d 3 st) (fb:Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))):=by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a,br2⟩:=bit_and.mp h1
      obtain ⟨bst,br1⟩:=bit_and.mp h1a
      obtain ⟨_,t,ht,hct⟩:=hs x hx bst
      obtain ⟨hx1,bb1⟩:=shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2,bb2⟩:=shR1_at hN hj hx hd hmb br2
      have hf1:=fb _ hx1 bb1
      have hf2:=fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx,h'⟩:=shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a,br2⟩:=bit_and.mp h'
      obtain ⟨bst,bb0⟩:=bit_and.mp h2a
      obtain ⟨_,t,ht,hct⟩:=hs (x - d) (by omega) bst
      obtain ⟨hx2,bb2⟩:=shR1_at hN hj (by omega) hd hmb br2
      have hf0:=fb _ (by omega) bb0
      have hf2:=fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul,show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx,h'⟩:=shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a,br1⟩:=bit_and.mp h'
    obtain ⟨bst,bb0⟩:=bit_and.mp h3a
    obtain ⟨_,t,ht,hct⟩:=hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1,bb1⟩:=shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0:=fb _ (by omega) bb0
    have hf1:=fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul,Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b:Nat):Nat :=
  let d2:=2 * d
  let d4:=4 * d
  let d6:=6 * d
  let d7:=7 * d
  let d8:=8 * d
  let b2:=Nat.land b (shR1 M d b)
  let b3:=Nat.land b2 (shR1 M d2 b)
  let b4:=Nat.land b2 (shR1 M d2 b2)
  let b7:=Nat.land b4 (shR1 M d4 b3)
  let b8:=Nat.land b4 (shR1 M d4 b4)
  let st15:=shR1 M d8 (shR1 M d6 M)
  let st7:=Nat.land st15 (shR1 M d7 b8)
  let st8:=shL1 M d7 (Nat.land st15 b7)
  let st4:=Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3:=shL1 M d4 (Nat.land st7 b4)
  let st2:=Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2:=Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3:=Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N:Nat} (hN:N ≤ 218) {c:Nat → Bool} {j g d b:Nat}
    (hj:j < 2 ^ g) (hn:¬ Goal N c) (hd:0 < d) (hd':d ≤ 15)
    (hmb:Masked N g b) (fb:Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b):=by
  let M:=tiles g (low N)
  let d2:=2 * d
  let d4:=4 * d
  let d6:=6 * d
  let d7:=7 * d
  let d8:=8 * d
  let b2:=Nat.land b (shR1 M d b)
  let b3:=Nat.land b2 (shR1 M d2 b)
  let b4:=Nat.land b2 (shR1 M d2 b2)
  let b7:=Nat.land b4 (shR1 M d4 b3)
  let b8:=Nat.land b4 (shR1 M d4 b4)
  let st15:=shR1 M d8 (shR1 M d6 M)
  let st7:=Nat.land st15 (shR1 M d7 b8)
  let st8:=shL1 M d7 (Nat.land st15 b7)
  let st4:=Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3:=shL1 M d4 (Nat.land st7 b4)
  let st2:=Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1:Run N c j d 1 b:=run1_ok fb
  have hr2:Run N c j d 2 b2:=by
    simpa [b2,Nat.one_mul] using run_join hN (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2:Masked N g b2:=masked_and_left hmb
  have hr3:Run N c j d 3 b3 :=
    run_join hN (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3:Masked N g b3:=masked_and_left hmb2
  have hr4:Run N c j d 4 b4 :=
    run_join hN (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4:Masked N g b4:=masked_and_left hmb2
  have hr7:Run N c j d 7 b7 :=
    run_join hN (p:=4) (q:=3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8:Run N c j d 8 b8 :=
    run_join hN (p:=4) (q:=4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8:Masked N g b8:=masked_and_left hmb4
  have h15:Need N c j d 15 st15:=st15_need hN hj hn hd hd'
  have h7:Need N c j d 7 st7 :=
    need_left hN (p:=7) (q:=8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8:Need N c j d 8 st8 :=
    need_right hN (p:=7) (q:=8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4:Need N c j d 4 st4:=need_or
    (need_or
      (need_left hN (p:=4) (q:=4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p:=4) (q:=4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p:=4) (q:=3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3:Need N c j d 3 st3:=need_right hN (p:=4) (q:=3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4:Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2:Need N c j d 2 st2:=need_or
    (need_left hN (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2:Masked N g st2:=masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d:Nat):Nat :=
  let d2:=2 * d
  let d4:=4 * d
  let d6:=6 * d
  let _d7:=7 * d
  let d8:=8 * d
  let b2:=Nat.land b (shR1 M d b)
  let b3:=Nat.land b2 (shR1 M d2 b)
  let b4:=Nat.land b2 (shR1 M d2 b2)
  let b7:=Nat.land b4 (shR1 M d4 b3)
  let b8:=Nat.land b4 (shR1 M d4 b4)
  let u1:=Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2:=Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3:=Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4:=Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7:=Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1:=Nat.land u (shR1 M d u)
  let t2:=Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3:=Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4:=Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7:=Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2:=Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1:=Nat.lor r2 (shL1 M d r2)
  let m2:=Nat.lor m1 (shL1 M d2 m1)
  let m4:=Nat.lor m2 (shL1 M d4 m2)
  let m7:=Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8:=Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f:Nat → Nat):Nat → Nat → Nat
  | 0,acc => acc
  | n + 1,acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f:Nat → Nat} :
    ∀ n acc,(∀ d,0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0,_,_,ha => ha
  | n + 1,acc,hf,ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h:Bit (two15At M u b d) i):Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc:Bit acc i → Bit u i)
    (h:Bit (gatherAcc (fun d => two15At M u b d) n acc) i):Bit u i:=by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M:Nat) (s:Nat × Nat):Nat × Nat :=
  let b:=Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r:=Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r,b)

private def advance (M:Nat):Nat → (Nat × Nat) → (Nat × Nat)
  | 0,s => s
  | n + 1,s => advance M n (step M s)

private def StateOk (N g j:Nat) (c:Nat → Bool) (s:Nat × Nat):Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k:Nat} (hb:b < k):Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j:Nat} (hN:N ≤ 218) (hj:j < 2 ^ g) {c:Nat → Bool}
    (hn:¬ Goal N c) {s:Nat × Nat} (hs:StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s):=by
  rcases hs with ⟨fr,fb,hmr,_,_,_⟩
  let M:=tiles g (low N)
  have hMlt:M < 2 ^ (512 * 2 ^ g):=tiles_bound g (low_lt_512 hN)
  let b:=Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb':Fact N c false j b:=fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb':Masked N g b:=masked_and_M hN
  let r:=Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr':Fact N c true j r:=fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr',fb',masked_and_M hN,hmb',land_lt_of_lt hMlt,land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j:Nat} (hN:N ≤ 218) (hj:j < 2 ^ g) {c:Nat → Bool}
    (hn:¬ Goal N c):∀ k s,StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0,_,hs => hs
  | k + 1,s,hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse:Nat → Nat → Nat
  | 0,m => m
  | n + 1,m =>
    let v:=diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit:∀ n m i,Bit (diffuse n m) i ↔ ∃ y < 2 ^ n,Bit m (i + y)
  | 0,m,i => by
    constructor
    · intro h; exact ⟨0,by decide,by simpa [diffuse] using h⟩
    · rintro ⟨y,hy,h⟩; have hy0:y = 0:=by omega
      subst hy0; exact h
  | n + 1,m,i => by
    rw [diffuse]
    rw [bit_or,bit_down,shl_eq,one_mul,diffuse_bit n m i,diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y,hy,h⟩ | ⟨y,hy,h⟩)
      · exact ⟨y,lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)),h⟩
      · refine ⟨2 ^ n + y,?_,?_⟩
        · rw [Nat.pow_succ,Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y,hy,h⟩
      rw [Nat.pow_succ,Nat.mul_two] at hy
      by_cases hlt:y < 2 ^ n
      · exact Or.inl ⟨y,hlt,h⟩
      · refine Or.inr ⟨y - 2 ^ n,by omega,?_⟩
        rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq:∀ (y n z:Nat),y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0,n,z,hz,hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne:n = 2 * (n / 2):=by omega
        have hdiv:(2 * (n / 2) + 1) / 2 = n / 2:=by omega
        rw [hne]
        simp [Nat.testBit_succ,hdiv]
      · have hodd:n + 1 = 2 * (n / 2 + 1):=by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1,n,z,hz,hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven:n % 2 = 0
      · have hne:n = 2 * (n / 2):=by omega
        have hdiv:(2 * (n / 2) + 1) / 2 = n / 2:=by omega
        rw [hne]
        simp [Nat.testBit_succ,hdiv]
      · have hno:n = 2 * (n / 2) + 1:=by omega
        have hsucc:n + 1 = 2 * (n / 2 + 1):=by omega
        have hdiv1:(2 * (n / 2) + 1) / 2 = n / 2:=by omega
        have hdiv2:(2 * (n / 2 + 1)) / 2 = n / 2 + 1:=by omega
        rw [hsucc,hno] at hy ⊢
        simp only [Nat.testBit_succ,hdiv1,hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z:Nat} (hxg:1 ≤ xg)
    (hxy:∀ i,Bit x i → Bit xg i) (hyz:y < z)
    (hy:Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz:Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z):False:=by
  have hxgy:xg.testBit y = true:=hxy y (bit_and.mp hy).1
  have hxorz:(xg ^^^ (xg - 1)).testBit z = true:=(bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le' hxg
  rw [hn,show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq:=succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i:Nat):x.testBit i = (x / 2 ^ i).testBit 0:=by
  simp [Nat.testBit,Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y:Nat):(x + 2 * y).testBit 0 = x.testBit 0:=by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b:Nat} (ha:a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S):=by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor',testBit_shl']
  by_cases hi:i < S
  · simp only [Nat.not_le_of_gt hi,decide_false,Bool.false_and,Bool.or_false]
    have hpowS:2 ^ S = 2 ^ (S - i) * 2 ^ i:=by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    have hdiv:(a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i):=by
      rw [hpowS,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow:2 ^ (S - i) = 2 * 2 ^ (S - i - 1):=by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)):=by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1):=by rw [Nat.pow_add,Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S),testBit_eq_zero_div a,hdiv,hpow,
        Nat.mul_left_comm b 2 _,testBit_zero_add_two_mul]
  · have hle:S ≤ i:=by omega
    have hzero:a.testBit i = false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle,decide_true,Bool.true_and,hzero,Bool.false_or]
    have hdivS:(a + b * 2 ^ S) / 2 ^ S = b:=by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ha,Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S),testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,hdivS]

private lemma lor_split {S a1 a2 b1 b2:Nat} (ha1:a1 < 2 ^ S) (hb1:b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S:=by
  have hor_lt:Nat.lor a1 b1 < 2 ^ S:=Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1,eq_testBit_add_pow hb1,eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor',testBit_shl']
  by_cases hi:S ≤ i <;> simp [hi,Bool.or_assoc,Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2:Nat} (ha1:a1 < 2 ^ S) (hb1:b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S:=by
  have hand_lt:Nat.land a1 b1 < 2 ^ S:=lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1,eq_testBit_add_pow hb1,eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land',testBit_lor',testBit_shl']
  by_cases hi:S ≤ i
  · have h1:a1.testBit i = false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2:b1.testBit i = false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi,h1,h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2:Nat} (ha1:a1 < 2 ^ S) (hb1:b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S:=by
  have hxor_lt:Nat.xor a1 b1 < 2 ^ S:=Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1,eq_testBit_add_pow hb1,eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor',testBit_lor',testBit_shl']
  by_cases hi:S ≤ i
  · have h1:a1.testBit i = false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2:b1.testBit i = false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi,h1,h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2:Nat} (hle1:b1 ≤ a1) (hle2:b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K:=by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1,hle2,show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b:Nat):b ≤ Nat.lor x b:=by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0:b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv:(Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ,testBit_lor',testBit_lor',Nat.testBit_succ,Nat.testBit_succ]
      have hmod_le:b % 2 ≤ (Nat.lor x b) % 2:=by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0:b.testBit 0 = true:=by simp [Nat.testBit_zero,hbm]
          have h0':(Nat.lor x b).testBit 0 = true:=by rw [testBit_lor',h0,Bool.or_true]
          have hm1:(Nat.lor x b) % 2 = 1:=by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec:=ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n:Nat):tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218):=by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles,tiles,tiles_shift_eq]
    have h1:tiles n 1 < 2 ^ (512 * 2 ^ n):=tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2:tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq,one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x:Nat):Nat :=
  let guard:=tiles g (Nat.shiftLeft 1 218)
  let xg:=Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h:Bit (firstPerLane g M x) i):Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x:Nat} (hx:x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n):=by
  set S:=512 * 2 ^ n
  let x1:=x % 2 ^ S
  let x2:=x / 2 ^ S
  have hx1:x1 < 2 ^ S:=Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq:x = x1 + x2 * 2 ^ S:=by rw [Nat.add_comm,Nat.mul_comm,Nat.div_add_mod]
  have hgd:tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq,one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1:tiles n 1 < 2 ^ S:=tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle:tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218):=tiles_one_le_guard n
  have hle1:tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)):=le_trans hle (le_lor_right x1 _)
  have hle2:tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)):=le_trans hle (le_lor_right x2 _)
  have hxg1:Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S:=Nat.or_lt_two_pow hx1 hgd
  have hxg2:Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S:=by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S),← pow_dbl]
    exact hx
  have hsub_lt:Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt:Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles,tiles,tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd,← eq_testBit_add_pow ht1,hxeq]
    rw [lor_split hx1 hgd,sub_split hle1 hle2,xor_split hxg1 hsub_lt,land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i:Nat} (ha:a < 2 ^ k) (hb:Bit a i):i < k:=by
  by_contra h
  have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega:k ≤ i)))
  rw [Bit,this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z:Nat} (hN:N ≤ 512) (hx:x < 2 ^ (512 * 2 ^ g))
    (hj:j < 2 ^ g) (hy:y < N) (hz:z < N)
    (hby:AtBit j (firstPerLane g M x) y) (hbz:AtBit j (firstPerLane g M x) z):y = z:=by
  induction g generalizing x j M with
  | zero =>
    have hj0:j = 0:=by simpa using hj
    subst hj0
    simp only [AtBit,Nat.mul_zero,Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge:1 ≤ Nat.lor x (Nat.shiftLeft 1 218):=by
      have:1 ≤ Nat.shiftLeft 1 218:=by rw [shl_eq,one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub:∀ i,Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i:=fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx':=hx
    rw [firstPerLane_split hx'] at hby hbz
    set S:=512 * 2 ^ n
    have hlt1:firstPerLane n 0 (x % 2 ^ S) < 2 ^ S:=by
      have hm:firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S:=Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv:x / 2 ^ S < 2 ^ S:=by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S),← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn:j < 2 ^ n
    · have hby':Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y):=by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge,_⟩:=bit_up.mp h2
          exfalso; have:=Nat.mul_le_mul_left 512 hjn; omega
      have hbz':Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z):=by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge,_⟩:=bit_up.mp h2
          exfalso; have:=Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2:j - 2 ^ n < 2 ^ n:=by rw [Nat.pow_succ] at hj; omega
      have hSne:S ≤ 512 * j:=Nat.mul_le_mul_left 512 (by omega)
      have hle:S ≤ 512 * j + y:=by omega
      have hle2:S ≤ 512 * j + z:=by omega
      have hby':AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y:=by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_,hb⟩:=bit_up.mp h2
          simpa [AtBit,show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz':AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z:=by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_,hb⟩:=bit_up.mp h2
          simpa [AtBit,show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n:Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n):=by
  induction n with
  | zero =>
    rw [tiles,shl_eq,one_mul,Nat.pow_zero,Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S:=512 * 2 ^ n
    have h1:tiles n 1 < 2 ^ S:=tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles,tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (2 ^ S) (2 ^ 218),← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218,pow_dbl]
    have hprod:(tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S:=by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos:1 ≤ 2 ^ S:=Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S:=hprod
      _ = 2 ^ S * 2 ^ S:=by rw [Nat.sub_mul,Nat.one_mul]; have:=Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b:Nat} (h:∀ i,Bit a i → Bit b i):a ≤ b:=by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0:a = 0:=by
      apply Nat.eq_of_testBit_eq; intro i
      have:¬ Bit a i:=fun ha => by have:=h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv:∀ i,Bit (a / 2) i → Bit b' i:=fun i ha => by
      have ha1:Bit a (i + 1):=by simp [Bit,Nat.testBit_succ]; exact ha
      have hb1:=h (i + 1) ha1
      have hdiv_bit:Nat.bit odd b' / 2 = b':=by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit,Nat.testBit_succ,hdiv_bit] at hb1
      exact hb1
    have hle:a / 2 ≤ b':=ih hdiv
    have h0:a % 2 ≤ if odd then 1 else 0:=by
      by_cases ha0:a % 2 = 0
      · simp [ha0]
      · have hbit0:Bit a 0:=by simp [Bit,Nat.testBit_zero]; omega
        have hb0:=h 0 hbit0
        cases odd <;> simp [Bit,Nat.bit,Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq:Nat.bit odd b' = 2 * b' + if odd then 1 else 0:=by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self:∀ (g h j x:Nat),
    (∀ i,Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0,h,j,x,hh,hj,hx => by
    have hj0:j = 0:=by simpa using hj
    subst hj0
    have hle1:h ≤ 1:=le_of_sub_bits hh
    rcases (by omega:h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub:Nat.sub (Nat.shiftLeft 1 218) 1 = low 218:=rfl
      rw [hsub,bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide,fun _ => by simpa using hx⟩
  | n + 1,h,j,x,hh,hj,hx => by
    set S:=512 * 2 ^ n
    have ht1lt:tiles n 1 < 2 ^ S:=tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles:h ≤ tiles (n + 1) 1:=le_of_sub_bits hh
    have ht1_lt2:tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)):=tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt:h < 2 ^ (512 * 2 ^ (n + 1)):=lt_of_le_of_lt hle_tiles ht1_lt2
    let h1:=h % 2 ^ S
    let h2:=h / 2 ^ S
    have hheq:h = h1 + h2 * 2 ^ S:=by rw [Nat.add_comm,Nat.mul_comm,Nat.div_add_mod]
    have hh1_sub:∀ i,Bit h1 i → Bit (tiles n 1) i:=by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hi
      have htile:=hh i hi.2
      rw [tiles,tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub:∀ i,Bit h2 i → Bit (tiles n 1) i:=by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi:Bit h (i + S):=bit_down.mp hi
      have htile:=hh (i + S) hbi
      rw [tiles,tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega:S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_,hb⟩:=bit_up.mp hR
        simpa [S,show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh:h1 ≤ Nat.shiftLeft h1 218:=by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh:h2 ≤ Nat.shiftLeft h2 218:=by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt:Nat.shiftLeft h1 218 < 2 ^ S:=by
      have h1le:h1 ≤ tiles n 1:=le_of_sub_bits hh1_sub
      have hmul:h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218:=Nat.mul_le_mul_right _ h1le
      rw [← shl_eq,← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq:Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S:=by
      have hsh_eq:Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S:=by
        rw [hheq,shl_eq,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (2 ^ S) (2 ^ 218),← Nat.mul_assoc,
            ← shl_eq h1 218,← shl_eq h2 218]
      rw [hsh_eq,hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt:Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S:=lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq,eq_testBit_add_pow h1sub_lt]
    by_cases hjn:j < 2 ^ n
    · have hltS:512 * j + x < S:=by omega
      have h0ltS:512 * j < S:=by omega
      have lhs_iff:Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x):=by
        rw [bit_or,bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff:Bit h (512 * j) ↔ Bit h1 (512 * j):=by
        have h1lt:h1 < 2 ^ S:=Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq,eq_testBit_add_pow h1lt,bit_or,bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff,rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2:j - 2 ^ n < 2 ^ n:=by rw [Nat.pow_succ] at hj; omega
      have hSne:S ≤ 512 * j:=Nat.mul_le_mul_left 512 (by omega)
      have hleS:S ≤ 512 * j + x:=by omega
      have h0leS:S ≤ 512 * j:=hSne
      have lhs_iff:Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x):=by
        rw [bit_or,bit_up]
        have hnone:¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone,false_or,hleS,true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff:Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)):=by
        have h1lt:h1 < 2 ^ S:=Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq,eq_testBit_add_pow h1lt,bit_or,bit_up]
        have hnone:¬ Bit h1 (512 * j):=fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone,false_or,h0leS,true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff,rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M:Nat) (s:Nat × Nat):Nat :=
  let u:=Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2:=gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2:=firstPerLane g M pool2
  let mu:=firstPerLane g M u
  let has2:=Nat.land (diffuse 8 m2) (tiles g 1)
  let full2:=Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g:Nat} (s:Nat × Nat) {i:Nat}
    (h:Bit (pickMask g (tiles g (low N)) s) i):Bit (tiles g (low N)) i:=by
  let M:=tiles g (low N)
  let u:=Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2:=gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub:∀ k,Bit u k → Bit M k:=fun _ hk => (bit_and.mp hk).1
  have hp_sub:∀ k,Bit pool2 k → Bit M k:=fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g:Nat} (hN:N ≤ 218) (s:Nat × Nat) :
    let M:=tiles g (low N)
    let mask:=pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z,j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z:=by
  dsimp only
  let M:=tiles g (low N)
  let u:=Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2:=gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2:=firstPerLane g M pool2
  let mu:=firstPerLane g M u
  let has2:=Nat.land (diffuse 8 m2) (tiles g 1)
  let full2:=Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt:M < 2 ^ (512 * 2 ^ g):=tiles_bound g (low_lt_512 hN)
  have hu_lt:u < 2 ^ (512 * 2 ^ g):=lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le:pool2 ≤ u:=le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt:pool2 < 2 ^ (512 * 2 ^ g):=lt_of_le_of_lt hp_le hu_lt
  have hmask_le:pickMask g M s ≤ M:=le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt:pickMask g M s < 2 ^ (512 * 2 ^ g):=lt_of_le_of_lt hmask_le hMlt
  have hmasked:Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked,hmask_lt,fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub:∀ i,Bit has2 i → Bit (tiles g 1) i:=fun _ hi => (bit_and.mp hi).2
  by_cases hhas:Bit has2 (512 * j)
  · have hf_y:Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z:Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy:AtBit j M y:=(tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz:AtBit j M z:=(tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory:¬ Bit (Nat.xor M full2) (512 * j + y):=by
      rw [Bit,testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy,show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz:¬ Bit (Nat.xor M full2) (512 * j + z):=by
      rw [Bit,testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz,show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y:AtBit j m2 y:=(bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z:AtBit j m2 z:=(bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2:∀ w < 256,¬ Bit m2 (512 * j + w):=by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w,by simpa using hw,hm2w⟩,?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide:0 < 512)).mpr (by simp [Bit]:Bit 1 0)
    have hmuy:AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz:AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M:Nat) (s:Nat × Nat):Nat × Nat :=
  let mask:=pickMask g M s
  let off:=Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g:Nat} (hN:N ≤ 218) {c:Nat → Bool} {s:Nat × Nat} {j:Nat}
    (hj:j < 2 ^ g) (hs:StateOk N g j c s) (hms1:Masked N g s.1) (hms2:Masked N g s.2)
    (h1lt:s.1 < 2 ^ (512 * 2 ^ g)) (h2lt:s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp:=splitLanes g (tiles g (low N)) s
    ∃ j',(j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp:=by
  dsimp only [splitLanes]
  set M:=tiles g (low N)
  set mask:=pickMask g M s
  set off:=512 * 2 ^ g
  have hoff:Nat.shiftLeft 512 g = off:=tiles_shift_eq g
  obtain ⟨hmask_m,hmask_lt,hmask_uniq⟩:=pickMask_props hN s
  have hs1m_lt:Nat.lor s.1 mask < 2 ^ off:=Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt:Nat.lor s.2 mask < 2 ^ off:=Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt:Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)):=by
    rw [hoff]
    have hexp:512 * 2 ^ (g + 1) = off + off:=by rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add,shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt:Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)):=by
    rw [hoff]
    have hexp:512 * 2 ^ (g + 1) = off + off:=by rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add,shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor:∀ a b,Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))):=by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt:k < 2 ^ g:=by
        by_contra hge
        have hkle:off ≤ 512 * k:=Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle,hbb⟩:=bit_up.mp hR
      have hkge:2 ^ g ≤ k:=by
        by_contra hlt
        have:512 * k + x < off:=by omega
        omega
      have hk':k - 2 ^ g < 2 ^ g:=by rw [Nat.pow_succ] at hk; omega
      have hsub_eq:512 * k + x - off = 512 * (k - 2 ^ g) + x:=by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1':Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2':Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1:∀ x < N,AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x:=by
    intro x hx
    rw [hoff,AtBit,bit_or,bit_up]
    have hlt:512 * j + x < off:=by omega
    simp only [Nat.not_le_of_gt hlt,false_and,or_false,AtBit]
    exact bit_or
  have h_lo_2:∀ x < N,AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x:=by
    intro x hx
    rw [hoff,AtBit,bit_or,bit_up]
    have hlt:512 * j + x < off:=by omega
    simp [Nat.not_le_of_gt hlt,AtBit]
  have h_hi_1:∀ x < N,AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x:=by
    intro x hx
    rw [hoff,AtBit,bit_or,bit_up]
    have hle:off ≤ 512 * (j + 2 ^ g) + x:=by rw [Nat.mul_add]; omega
    have hnone:¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone,false_or,hle,true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2:∀ x < N,AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x:=by
    intro x hx
    rw [hoff,AtBit,bit_or,bit_up]
    have hle:off ≤ 512 * (j + 2 ^ g) + x:=by rw [Nat.mul_add]; omega
    have hnone:¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone,false_or,hle,true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr,fb,_,_,_,_⟩
  by_cases hex:∃ p < N,AtBit j mask p
  · obtain ⟨p,hp,hmp⟩:=hex
    cases hcp:c p with
    | true =>
      refine ⟨j,Or.inl rfl,lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega),?_,?_,hms1',hms2',hs1'_lt,hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g,Or.inr rfl,by rw [Nat.pow_succ,Nat.mul_two]; omega,?_,?_,hms1',hms2',hs1'_lt,hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j,Or.inl rfl,lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega),?_,?_,hms1',hms2',hs1'_lt,hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x,hx,hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size:Nat
  red:Nat
  blue:Nat
  tailCode:Nat

private def leaf (s:Nat × Nat) (next:Nat):Block:=⟨1,s.1,s.2,next⟩

private def collect:Nat → Nat → (Nat × Nat) → Block
  | 0,code,s => leaf s code
  | h + 1,code,s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p:=Nat.land (Nat.shiftRight code 1) 255
      let bit:=Nat.shiftLeft 1 p
      let l:=collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit,s.2)
      let r:=collect h l.tailCode (s.1,Nat.lor s.2 bit)
      let off:=Nat.mul 512 l.size
      ⟨Nat.add l.size r.size,joinBits off l.red r.red,
        joinBits off l.blue r.blue,r.tailCode⟩

private lemma collect_cover {N:Nat} (hN:N ≤ 218) {c:Nat → Bool} :
    ∀ h code (s:Nat × Nat),Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size,Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0,code,s,fr,fb => by
    simp only [collect,leaf]
    exact ⟨by decide,0,by decide,fr,fb⟩
  | h + 1,code,s,fr,fb => by
    rw [collect]
    cases hb0:Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p:=Nat.land (Nat.shiftRight code 1) 255
      let bit:=Nat.shiftLeft 1 p
      have hbit_uniq:∀ x,Bit bit x → x = p:=by
        intro x hx
        obtain ⟨hle,hb1⟩:=bit_up.mp hx
        have:x - p = 0:=by
          cases hd:x - p with
          | zero => rfl
          | succ m =>
            have hb1':Nat.testBit 1 (m + 1) = true:=by simpa [Bit,hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l:=collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit,s.2)
      let r:=collect h l.tailCode (s.1,Nat.lor s.2 bit)
      cases hcp:c p with
      | true =>
        have fr':Fact N c true 0 (Nat.lor s.1 bit):=fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit,s.2) fr' fb with
          ⟨hlpos,j,hj,hfrj,hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _,j,lt_of_lt_of_le hj (Nat.le_add_right _ _),?_,?_⟩
        · intro x hx hrx
          have hlt:512 * j + x < 512 * l.size:=by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt:512 * j + x < 512 * l.size:=by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb':Fact N c false 0 (Nat.lor s.2 bit):=fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1,Nat.lor s.2 bit) fr fb' with
          ⟨hrpos,j,hj,hfrj,hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos,l.size + j,Nat.add_lt_add_left hj l.size,?_,?_⟩
        · intro x hx hrx
          have hle:512 * l.size ≤ 512 * (l.size + j) + x:=by rw [Nat.mul_add]; omega
          have hsub:512 * (l.size + j) + x - 512 * l.size = 512 * j + x:=by rw [Nat.mul_add]; omega
          have:=(join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle:512 * l.size ≤ 512 * (l.size + j) + x:=by rw [Nat.mul_add]; omega
          have hsub:512 * (l.size + j) + x - 512 * l.size = 512 * j + x:=by rw [Nat.mul_add]; omega
          have:=(join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide,0,by decide,fr,fb⟩

private def reject3 (N g r0 r1 r2 r3 height code:Nat) (s:Nat × Nat):Bool :=
  let z:=collect (Nat.add height 1) code s
  let M0:=tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0:=advance M0 r0 (Nat.land z.red M0,Nat.land z.blue M0)
    let M1:=tiles (Nat.add g 1) (low N)
    let s1:=advance M1 r1 (splitLanes g M0 s0)
    let M2:=tiles (Nat.add g 2) (low N)
    let s2:=advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3:=tiles (Nat.add g 3) (low N)
    let s3:=advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes:=Nat.land (Nat.land s3.1 s3.2) M3
    let active0:=Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0:=Nat.shiftLeft 512 g
    let active1:=Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1:=Nat.shiftLeft 512 (Nat.add g 1)
    let active2:=Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2:=Nat.shiftLeft 512 (Nat.add g 2)
    let active3:=Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N:Nat) (s:Nat × Nat):Prop :=
  ∀ c:Nat → Bool,¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k:Nat} (hk:j = k ∨ j = k + off)
    (h1:Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j):=by
  rw [bit_or,bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega,?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N:Nat} (hN:N ≤ 218) {g r0 r1 r2 r3 height code:Nat}
    {s:Nat × Nat} (hchk:reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s:=by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z:=collect (height + 1) code s
  have hle_b:Nat.ble z.size (Nat.shiftLeft 1 g) = true:=by
    by_contra hne
    have hbf:Nat.ble z.size (Nat.shiftLeft 1 g) = false:=Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le:z.size ≤ 2 ^ g:=by
    have h1:z.size ≤ Nat.shiftLeft 1 g:=Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos,j0,hj0,hfr0,hfb0⟩
  have hj0':j0 < z.size:=hj0
  have hj0g:j0 < 2 ^ g:=lt_of_lt_of_le hj0' hz_le
  let M0:=tiles g (low N)
  have hM0lt:M0 < 2 ^ (512 * 2 ^ g):=tiles_bound g (low_lt_512 hN)
  let init0:Nat × Nat:=(Nat.land z.red M0,Nat.land z.blue M0)
  have hs0_init:StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0,fact_and_left hfb0,masked_and_M hN,masked_and_M hN,
      land_lt_of_lt hM0lt,land_lt_of_lt hM0lt⟩
  let s0:=advance M0 r0 init0
  have hs0:StateOk N g j0 c s0:=advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0',fb0',hm0r,hm0b,hl0r,hl0b⟩
  obtain ⟨j1,hj1_eq,hj1g,hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0',fb0',hm0r,hm0b,hl0r,hl0b⟩ hm0r hm0b hl0r hl0b
  let s1:=advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1:StateOk N (g + 1) j1 c s1:=advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1',fb1',hm1r,hm1b,hl1r,hl1b⟩
  obtain ⟨j2,hj2_eq,hj2g,hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1',fb1',hm1r,hm1b,hl1r,hl1b⟩ hm1r hm1b hl1r hl1b
  let s2:=advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2:StateOk N (g + 2) j2 c s2:=advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2',fb2',hm2r,hm2b,hl2r,hl2b⟩
  obtain ⟨j3,hj3_eq,hj3g,hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2',fb2',hm2r,hm2b,hl2r,hl2b⟩ hm2r hm2b hl2r hl2b
  let s3:=advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3:StateOk N (g + 3) j3 c s3:=advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3',fb3',_,_,_,_⟩
  let clashes:=Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0:=Nat.land (tiles g 1) (low (512 * z.size))
  let active1:=Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2:=Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3:=Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0:Bit active0 (512 * j0):=by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide:0 < 512)).mpr (by simp [Bit]:Bit 1 0),bit_low.mpr ?_⟩
    omega
  have ha1:Bit active1 (512 * j1):=by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2:Bit active2 (512 * j2):=by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3:Bit active3 (512 * j3):=by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq:Nat.land (diffuse 9 clashes) active3 = active3:=Nat.beq_eq.mp hchk
  have hdiff:Bit (diffuse 9 clashes) (512 * j3):=by
    have:=ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x,hx512,hcx⟩
  have hxpow:x < 512:=by simpa using hx512
  obtain ⟨hx12,hxm⟩:=bit_and.mp hcx
  obtain ⟨hxr,hxb⟩:=bit_and.mp hx12
  have hxN:x < N:=bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct:c x = true:=fr3' x hxN hxr
  have hcf:c x = false:=fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N:Nat} {s:Nat × Nat} (p:Nat)
    (h1:ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p),s.2))
    (h2:ClosedState N (s.1,Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s:=by
  intro c hn fr fb
  have hbit_uniq:∀ x,Bit (Nat.shiftLeft 1 p) x → x = p:=by
    intro x hx
    obtain ⟨hle,hb1⟩:=bit_up.mp hx
    have:x - p = 0:=by
      cases hd:x - p with
      | zero => rfl
      | succ m =>
        have hb1':Nat.testBit 1 (m + 1) = true:=by simpa [Bit,hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp:c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))




private lemma k (g r0 r1 r2 r3 h c:Nat) {s:Nat × Nat}
    (hk:reject3 218 g r0 r1 r2 r3 h c s = true):ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma b {s:Nat × Nat} (p:Nat)
    (h1:ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p),s.2))
    (h2:ClosedState 218 (s.1,Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s:=branch p h1 h2

private def rootR : Nat := 0x2000000000000000000000000800400000000000000000000000000
private def rootB : Nat := 0x22000080017ff000000000000000000000000000


set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
(b 141
(b 133
(b 155
(b 73
(k 8 8 7 6 6 20 0x5cd3f2f433949b9a6d431ea63c0c92996464f99a931b28b555cf54652d2e56b2f581978be25c5f2b82cd13012b4b14349117ec93685b98e5ec04c98e8c72fc5726d0319c65a5c7a9365f4cb343d4cd7c9625ca06142f92d4b940ca37995a888cd204b1445032e4988cd3154659973012b57a0cdaa96a5691250972f92c4794450316b28cab9fa93010bf3158e6594655a06889ea54a9522870b9334f99ca3b1520e4b89cdccbf2a50315d4faca7a2ba92c04992c59a2b303334b129f012450e518acb1cf533515a1abc259564e51d2fd368395e81a6251a860fcd12f8f9444b52bd0ef7 (by decide +kernel))
(b 123
(k 6 7 6 5 6 14 0x2d487889ea9b2aca52229722cbf2223d672a6a3a222d15e4f9adadf2317233d1d495572d5365790e476d64e69ea311148cc1818a6c922268982a68f634546918a743 (by decide +kernel))
(b 161
(k 8 8 6 5 4 20 0xf2c74fcbf5544b2644b9424c9825b97e2026d59a0683b3480aba60a94495ea564f50f55597b395250d266028aabc3364a19b595793225c742adea8ea625996a8ab5c5c59a98b2c56531295154395e6bae4334d73e4f52e6e22bcd73d4952fcb95587aa55835e46b474b52fccd4c996c90d74c4a5438968e959bcc445599ec18fe608ac962f52d51d15d5e6589652e2a5f9f2d11f2808ad3d4bf518a664981534d12953535d8317 (by decide +kernel))
(b 87
(k 8 7 6 5 5 20 0x19b25264d131cd712ccb53c4e5192a43d96e3a9221ec9109d64b799a375b5362e73914b9c933a34655620252a2a7d32e8a8891140491123452f5155b4c125d6a1ae689829b196971ec1829b2b8913daf63fa78156912d4cd11adc571acbf45c0c17e8c9a255b1da73d8f5444f90f555e4a628b545c04915acb934480d3d1d5b95aa31f2569929289b1accd25c675a8c2334c1534c5459328e8c94648e98a5ec0466be5113dacc2f4974b4bfa2ae6869726bada8e992689ea6589655c5c202a79967d2d4a555932202bf4599a569113e466ab5015987ac0ccd304f9166328ef011ea6291aad20660a454687 (by decide +kernel))
(b 67
(k 8 8 6 6 5 19 0x31e32d1a5ad74c4a1554f918266c04a29729a96e278ce7caf46bab212f39a794aaa8ce80c4488ab450ad2638c7274cd4c8c12b4b1274cd4589e14c4307aa95824f4652e116c12c51760d562ac7a99a7b28552464f94056a334b31ecb4a8a669ea8b5c86394258982bf2d4d725c494b563aaca9116b948bcc4059a969229c98255860b5d01244ab5156a1eac13351635ccd167592ae9e6047ac054a23325524b5548d78a8c12dcc78886b97e8b3344569e669aeb52dd722f491202c7335154cc0c2d6224b90d223594c566cb05ca02f31b5112f5662d6065589b638c7568c740d22405152ac912b54a0f360a4a9b678b120319605153d4c76683e5e6cd40cb92a515244f54c8b92cd8a334c74e596a3 (by decide +kernel))
(b 129
(k 8 7 7 6 4 19 0x4db041573949475609964899291a7ad114d3ccda62a921595aa6cb3588abd64f53167a1e6c9284c54a8589bd2ed75145a9eab90abc95ea5aa22a2a92bca2aa92026484d8ef01454c95a8f6cd02deb27a92e79254c56ba8a2b2d7514c5495525f9194559a55a2c5499a10160a1a5496ac190148b5ccdaca2a990fe59a224b9965ca5e3b97e101104a1495153d475344ded728cab1aeb960860a22689967ab5ca32ad452e477548a2c05152659b4f (by decide +kernel))
(k 9 9 6 7 5 26 0x15d4653923497274d10c13364aa29a27c9225a8eaa112580a1a5ca327c96e6896abd06bd74d160d246b85ea353d4742f5f2809ea508fa649ae3d8de971dccf0f55f85fa850a5a9f22d52e66b05194d880b5c80992a29a27cad5313d41369767ae4c507b1bd8ead062bd58e4da92b145bcc6b85a4c94d99ac19894a8c81e5aec13256a0cd6396b31305f230545294cd808d724a86a9242a7a4cc04f9ab86092ed72657a1016b9363f8ea7ca2e6f2dc5ab34bd1ed722ae5ec053131d2d8eacc689662fc44182d72e519345253e5452d5368e8ce6388ca62cd214c119a5cbe5664c4f522c673e47caccd191a225baa448a4626e02a2aae3cc4d8f645c354550a2225d5d514b75e9f22aea2a84b7166799028ea1abd1dd9a7ad3c1826697a889624e92ed719cf92b4a559a3b15119345114a8b5214a9455111ad6235d1d26d221dc8d7a97e1e74f3441fd7ef531c3ccb33f917311e663966b160aac6ba22a2a3a7a97eab85ccc4b32849d2c47766b2c798bbbcd83988b35749762c1e92e9b1e74f12e31c977996e910f547de6a5609192ccb93e417af998a4a869966791260a326d6685c902c13e4f51592e4c779b34609725596663cd419af998972689ea80a943e59a80863afc972e5e6914c9390a180b35118e863bcd111a288956912b46899b1d5484c536a79825cce51d8a94549515031e729b17b363ab0453e021b6aa65a3a5c9f2cd19a8ea2268982a9919011d45f8ce3b85ec04da4c9018e9626596e91b356aa3 (by decide +kernel))))))))
(b 123
(k 8 8 6 5 5 21 0x48e5e0f991cbda29b41cab098a5290a3a8aa2268a6e46a709bb195a669ae8ea2a9ea06b50f52d4f9b7c956b45c81d5c8199e3d8a64d97f4f0e61cd4e88a0635d6a8ba9f5317e5b9924baaf430b77a9f29295a6787cd6e5e8aa8a2e51d2b4bf26c55abc1a33998a4b2323ac74be5aa7a8cc38de19b1721c9d344af35ea6929465aa062d4d1299318ea2283a5ecb131515928e9ea325a2928aed0d495e4af2ad259ca5e93 (by decide +kernel))
(b 85
(k 9 9 6 7 5 26 0x1034647ac7d23455071927a8da3ca32abaee4560e53a465fa6c372425fa968ccfc3d64a689728c92e539e61925396e68bd6ae2e67e1253990a8a92e9b17cb93460e3d45ccb62e242732cc80ae4bd1a23f8f2f540ca355cf345c3d592809469097267a5e9e0c93fc5d07192798c93ce6291b1c53e4692a32a2b3c98a3273232b752b045c9a28ba4625511304b14f5171212c58e8b9967ccc59231de64b44b6ae91a7e48d3658b1d173ce3aa920e9f9034dac64b50352e3e29e6897a7aa06b79924b98eaba5a8f87ac34a14d54333d313262f4925a7aa62649626d21ab7a7e8fa06bbaae4b98e9917eb8c1c9892ea51313d4e67997ea99468197d821a234536c72e48b25d1753d529102dd018c98ac1a798e8f860be50d96a0e16f4b4e62e870c5929a223a8fbd493464c941d8e79868932f581a465f8bf514f952d193067e5c8486029c8da6290151922c13cd1d41cbfa78b72333f55d074b62a296bf1ce2eaf0773c9363595e659f214e7522d151e51741cf918231c93358ee2e972afa288fc04bd4b51931d154466227e88b1d5716f3d4b63a2bcc12e5462bca74c49b588b92bd194b4aca3232a9e5396e5ec04f3294222b92a5665b95e3d244ad43ad44b52144519599214a488a2ab3aba46d7 (by decide +kernel))
(b 96
(b 72
(k 8 7 6 6 4 22 0x993442dcc71fcaf2fc971bca714c4f6028a9f3291ea86c1d3f91850adc6f31c972fe062c56a648b7324812349733e2e2fc1fca6668e657c8d2d16ccf4c8d72d54533de69b19e4a4c929c532650d3d4af9186b14ccf16caf1f26794298cb5e615f4b137232fe065652933d01a1a2c50a22a78bdb1a1a4948b344cd2fd03808bf284f51ead15ad454951f6384d9fe8895e2be46bf1cd4e1729929d1f2dd2e25eae4384bbd4af1124b9023a98a67cb62ea3 (by decide +kernel))
(b 150
(k 7 6 6 7 5 18 0xf322222281a328aa42d73e5a23e64a7f8a586a844e6925798a3e4a50dc894a5154ca5cbf05cd8d316b89192ed7889f2a2ad47aa1a4c83d5ae9960cf99296a5ba2294b243d5329aab6a1a53070ab95e5b93af5495532e4cd535f294a429ca6317 (by decide +kernel))
(b 100
(k 7 7 6 6 5 14 0x7acc52146696f34942be96b48af88859d154f50e4b290f9798865aa4a91cd4889e67a87abcd2947e923cd230f3809eab32fcb757a0f3d2b6aba9e1af2f4d4b5a5c34ae9194e61a94b5e92a6a3d48ca97019e99521b1931c335129745a642933d57479599954c9f279ab24f68a4c49935e529adc44865e92b2ac4ae2a9a6a19aaf3e5459ca5226a794a68717 (by decide +kernel))
(k 9 7 7 6 7 24 0xa32cc7b09bcba9e6295ea73fc14ea32ce9e8198e31d5e18e4b2bec6f32dd0728a35d0158ccd978da166d79097e9fa623ccd7111455296b9fe7ad24949e658abc6d4fd312fd0745859af2d74054f0afbca9f4516ca358cc71e666a02bc9462d98ea2a845198ebf1e6ac9f2a2a629aa7f2114f799b58741d4e09b2fca346c0511455a21eb312e45b2631531d211314ba6a669eac0942d73446b92ebcc0532146459734d335655146bc3515444af31c668b64c9ae5ae42435112f549518b328d6e63a5c51916799ae524af2937b538ff3d4af21ccd35d32639a2a19c89e9ea9c9ff014d5153e64b192a6a282854ea3404d72cc809ea7c875405669997826da55d26ccd4550311657aee538b729d36819ae688db015169e242ac9424bb06a5c0535b78f534425deaa798e68c067e2f49d2149b3446b9a262a2459a648b2c99731ca7cc4992cd255fd6f5f853e62a1da52183c8c6b9f286a6a4354f9c886b5e3e4350153d159784d90cd153d1592a22059d35114d4b186b5ca33fc6bc05254fc6b9354954d4550d3e9e614eb335d721025791ad71d486a2267ae51616b45b5d014fc754bce6324045bb5cb32069ad341f36d2e5664d94683a664640491a5e88b5d353ccf9536b213d809f2a699eb93fd3549427a5ec467290a4a7ca6a8ac6497c8e8a404809aea7d258f4656521a9ea4a838baa29ff2329488a4a90c7cbf34662b5 (by decide +kernel)))))
(b 90
(b 73
(k 7 7 6 5 4 18 0x33453923214d497bfd1d5bcb7494285f2a494a68a9a5ccc5070cd514f32e49cab29747d2f80a1a4e52f5654f888b8a1d4d137033455a98c64668ff334ce0f250be51540ca948866dc55a2b69a528f97995e21d0753572689318ecb4464b928caf66a9e5f921464224792965a8cb35157ca028e880c860e9925a799a29793219a81abc9b598975ba2258996c9 (by decide +kernel))
(b 121
(k 6 6 5 7 5 15 0x26b5712f4d5192c61ac7096a72ada6b0da58bf52d6d9ea4aa6a2acd25e9ead68b92f7ca6a92a5a8ad151d30ebbaae68a973f058b5d019ca5e1f257d2c9b454bf669a28ea7f4f (by decide +kernel))
(b 67
(k 8 8 6 5 5 19 0x3ac64809727c94e8395e23f190d955204d615e33c054a5487565acc2c4a78c95e5b932a31014b9464ca6c4855a35d218694b2d0ff35d0108c465433f5dca9454a5a92a2aaa96a42a697e8099f2f1fe6b9369959b1c4660288a5e22232a2a86a84992a56640511518b1404bf4bd2d515114d85b25c8092d409523ba84bf26d72264b94452d60e4215b1950cbf52cc77fc0c35d0119cad2ee6b8d63ab1d66202b933535232d7495214b457bfe062b50145d4653a2c35cc722497818a691 (by decide +kernel))
(k 9 8 5 6 5 21 0x3aa426b2fe3297a5c7f12e5784b8ff4f4bcd72308c234894b9ccc9066a66465e99e5329a3c97a2585eadd4d668d71013a8e23ca9ab7294e616f3f58d575c5393fc97a72588d6bd2434d2960628418e7591c454d2e4ff4c42f646f98a83e596a68ee750d73a9962d9928c87e44ae24ba2a5fc0cde1bccb8b86b98e589fe9fc0ccd202589d463a0689455329b14b63a2a10139a248d06b9bc7635b1d4e5f84fce67fb342429c9f3713aa2e509326f4b8a73349919a97578a1192892a52326515103286027c9bd3614e5ea7b013251d46515434cb1963793267b1cff9893133c25cd6908f25f98e67c0e22b324644a32988d6aca8a6494a55479224cf6687ca7275284b333c5e53d90b5c45d9b31869a2136ff09b2cdfeab99ec788cb41ccbf534f93a8b71dd4d638793fc5d404cf2fc2970148ca93e52d2fd9ea6b35661ae5f93ab71ae5fa3a58a5c912ccff1234553668a3a6b99e368b74e8ff5f93d4b56635d574bc58bfd2e755360631c731225087926d39244af8097e7fc0d15166679f2a92c5321f2204c92a4a1b98f9c9acd154c62e8b1625fa3e98a1a9288cc7ccb4494245d724050d63cb92851945ccb9c8226968156a2a1428ad94cb53646554a5968cf4c92d8e88ea465fadc972e456bfe06a3 (by decide +kernel)))))
(b 87
(k 8 8 5 6 5 22 0x2ae5bade7fa2a934b41b32d5340d43119324d163a7a3b9ae5ba2c64a728a942192932847326c64c7cff66a866596c275f2818a331c51be6326494a2862a2865735c86a027cb34bd26464a3253c7c87598c9465e74b0b340cbdbbb1ebfc8cbf2462cc47265234b54366a2b0711963a0e15d66afcb73fd19345035de96316c75b4f5515494f4bf455030c74da865fb464648cd129d6b47d5350c93464b73f0a5ce53d48dae9f9965f829e4236a4ab32dc26529649e680d2c4a48d3e642589432332cbf66d3c53c99484d732d1f2c52d3feee5b84e962b72fd5329c22ca7469425e88b43acccb26422d92f30f36489094e8547d355ae32589329310d90cb59a9720286a6a9c9f25fa8665a5a404a52653932cb71f2c921d3a5196317 (by decide +kernel))
(b 84
(k 8 7 6 6 5 19 0x3254f2969e99a29ea18c96236bd51d4547a9367fbe42867283a2a7c95a1ae571b46ba5ca141d254fc9b6384a962a2a523dbd4913fc9b0489372960dea86b3592a70b3d0a0e51a3a0c990c35254bd293151d4552d81a2c6684d9349316d3141cf5474cb86890a6263c64869eb2d4b8cd2f51a8a962990812dd1d454792952e0dab324425c6d7aadd2164c5c315123da0e4b53d29d5d64996d10f535e52678932cd19538c9345154752d81c4450922818b63f8ee5188b455a226cb33fc5354f4a5eacd538cd434f931e4a495035e848a6c8b29c909fe9f95a45a34868cb66916818f69733c792c5153453323 (by decide +kernel))
(b 102
(k 9 8 6 7 7 20 0x4fd6f3fc80d5c2dcb36494a46dd43a8d6519018192658929ab9b4909014697e989e69c8b93c8a2a43192e4bf28d425887a9af2940cf325279d5cff6485cca457564cf16ebf2c4c924cf3488949b50312935eae81b24cf41d233d4a119e9128c98a0281afd174f19294a32465211e6499967340c5b9ea8b2fca3a7a86a98b32b4da32431e4664c1ca316d1f1b56213d809af1916683b246daba2b25155605574f6022853f25cc955d168aa5b1d1f21b70e8e996a7b3e2e65a449160f55b97e9b648b32fcbd5eccb2632d20298aaa9d059b2603210c9399e69133c96a865ca3a80a8d2e17e4bb24bd32cb933c96a8d1550825eaeb33cd63170b348c8935cc78084ba8d22388e60bf51c04d71668931d7aaba423d4b31eb19588c70c25c96206d6b9bd2e919feb36482c4da7ca022ba5cc962d431ce3e12964e2cb941c31c8522c974863291c0515434a32fd428e95912d2926c94ac686b24872cc4a59256a42588b34b97250c6526a70ea31c6d55d12658c9499ae1ccd72f53153853a32bf24ccb7a94b5353524d6f4fcff53ca741d197c822ea329cff5fbe4a135d1a0f331d0d498ea4eafc569425e9732d52ca71317ca1a9099696942a347490aae63946338e6679af194b83d536c921a32e9ef92e6463e529235238a8f5063a8ef7232456299 (by decide +kernel))
(k 9 9 7 6 5 21 0x3d51d96a4280a32a31197fa4c5f9fc808ea5f95a8e99e475113e52d91a6c5fc54d71f21eb578c8b3485073cd9219268cb519b9a3a919fe5fc940de35a84c95981eaeaff5197e0a12c4deffb18949bcf333d2213a8aafcad325364fc48b248aa7264942929eb1949a9c224f551ad64e99279851c8e2a50966499153e4cf4852941e3297166799ea429263093135cc513b3f508648ea6ba151221cf558864bfe86809494e57335cf51af2d68810b495095a6497eff2945fc743ce5ed726d4e92864a3279a154b12c9b25b7316662b5eae284c914cbf4fd112466490e79963391266b90eab9e6614887f9e66b98aa148cbf4762a2cc933451583859d5d231ecff14aa122479ac54324c286227cc54486325fa464da9d2e8b0ce3aa4a4697e2468097f5d5ad19344d225ca122c9d4b5ae3e523574d14b54a8a8ff4fc7fc05592c4d74650e32d25234d129c25eff5fa4c8b488d72f515234bf1f2809ae914d8aeaaeb59a2b4c85154b63a474914c46d4059299 (by decide +kernel))))))))))
(b 123
(b 73
(b 79
(k 7 7 4 5 6 20 0x404f53243ee629aa4f0d19f3925667c853717266826240ad4befb4b4cd1ccbd679ea64a4f2f0f544d6e6794a458cf4a95a3b96214268972cf2dcc95a91f214b11dd5219e7d294a93d4c94ec445c8bbae59e58912649527a99a5325e5a94a89be420268a22b55b99e3ed527ca6c2ddf6a712eaf (by decide +kernel))
(b 151
(k 8 7 6 6 5 24 0x8e992976598e32ec6c9a06196cf334c71a27d922649f48742ad48899a949a27a8b5336027ca56446c664829ab5335378ea5268bed2d4e5631f72b67ae43ecc925680a2a21ab9224d11fcc94289735a4eb531d9741031e3a9121d272645922c673e4a35a92b4dd494c4a54343eeee9bb3c773d51f5ca8432c50a531d26541515227a848a5ccf1657231d0a49da225acb31df2bd11115266c74d15052b3d4c95ca025e8cb7c93a95086a14f565ac480ac62f9927aa1a1659e52ab453cd13d4f94059663880b2d034acad5a8196879ba945f25d62a0c84284cd16c735c8c71fc6f26e95a0296a859635b2681a6c2c5f623efb548809924e8da12d52fb1f6d14298e3d563358fb40d2d344f95a864ae4f51ad16097225f645ae4f52d546101445f664ae46ba08cf3e4f54c642b70893f56b7d98ea7 (by decide +kernel))
(k 9 8 6 6 7 22 0xb5b1cc4f5131456c6b9c754d66c2fa92a5b1d2b537570e686a0e818cb4d8c7539014b9318aa522636340d153d498a9d7325e234f0a9529625a97a649728f92eaf0a54569f131fa7aa5a504a7264fb4b5428a931454332027514a21adea14363a29c432fa21a24a108663c54a58882262331535150c764886a19a852c75273d5292a443224b531f261fb3144d2b4e4a949c8697e4ea3e63cb5f228296afd5e262a2ae6b4be52714a5cc447cc34fb1d49a90a25a4f1d4b85083fa95136397e57a1b4183d4c869132e50d294cd56a568e8b9255fa9284c6ee9ca86c1c45533f42228525d8398c042e662cd26c68cd52b7d84bd8c26e3a68a9b8349c49d4f5cd9b8ead688aaca31468705ccc501af83f346229595aa5088d8d2295a3b3511157e3a8090efb0fb88a6b433366ecf15612a638daab17ccb2fc973368209764d7d0115f1116cbf3e5a22ac8ea0e5595e81a275f4ad161f28eaad2d9294e1226695e8ac75114b55f494156fd8ea27315a94f4c41726ba7c74c7223130b92869f3924a5a9f32d5190d3e4cd6789e91d44e629294f96a8a1318ea02912cddc0a3a7c74c95ca5233a02444d14a471325228515f5de2280a1c989929cb345252d19e3b2b7d85fd041234f4ae3a5cbed1324a94a8d03588444cd4069efb32cab4b4c7344af2d42aed6f964d03262b5a427ca7295d8d3654d5748525344f54b45ae82f94453d2227cab53958d43136669f255a9e3eb7 (by decide +kernel))))
(b 151
(k 9 8 6 6 5 20 0x172b52749f49ccd29608b5c922b5439ea3781d59a6793a8aa235360d4158ce6cb11d67868b15ae318d75c880a2298a1c9a97296a22405833f50ed77d911484436437f635830fb5a50e2d28755dae67c0435d9e7da2e96a631d1116ba0233e3a3ee4ead5a9f2474753e416dae7cd043345ec60fdc1a529699ed7514122873199e6bc9c525aead13767c74f5508c1a5c3ecb5454a514b6d5ca5a7aa1cde4e4d7534cf3e545474f5a9a8c304f580a2205acf622529fb7d1d4a11fa91679f228c733349749d4b458df23025ad122c9950a2ecf1bd4612e3f88e95a80a9b5f7db3e46b5867c045a91667a5a4c90ad7196f52f42d55a80ae4fb43888d7cd74f866ad52d25cf581a6c10e37a85465a8b5658d7a99ea64b1c1f77351a463798ea723aa5ad69e84355d536734f3f41194a81c758351a5698831a1ea6202a314981b34ad19698aa71d5a91d335927a8b9334e61113d54681ae4cd0fd4455351a071d2d43d596c960e5a29280a9a9b1ea0b5509e63aa995b8082d53668d6d631cc8b50662a34540b2aec74cd594f54d8e6a9a9703197234bd524c5519167daee64cf646b7 (by decide +kernel))
(b 77
(k 9 8 6 5 6 24 0x54a2b1d3e491304a5406824e9f6ab02f54da7d7df6cf47d2b1f295a0eab91d199ea21829efb889f3394ad9e2ad2d3d4fb33ebe0fb67c44f53e55b1310158d6555cafa7ab60fb889ea4b98c7b60ebe2849767a6a7ca8c1018e923414b4ad4accd52d6eb507dc44f956d2b67abe57cce404cf2b546659ae8717212b988ee5eb051d2bc48d5d567a95266b0621a80adccb25a25a1b1d2b43ed252bc4b2fd6eb5d8ccf1014762a428b1c056a5490d96d5cf551c5c7a9526695e5b850adccf4b4f54453923a8547cafabca919efb899ae9f2c65fb064b9a26bad646cdca5a26a7a3e7d8b99b888a4a86d2d6f03202475015f93e67a8a7ea7a060a45ea8eadc992c4cf3e9f2404b727ccf234929dd41122851114891a5fa3a5899e92a752d2a488a5ab59881eb013e9fa5ec5c9922e4cabc67a750713e9ca3a3b99f252a5424043456941cc12e4cd2d6beb7a82b74f60615eb733d112d4bd28480aef175148e8f53e5295b99e8a82869298ab667a2f394768aa6d7d4623a68a033928acb94a68a2e94ab2a6cc535495f6203034747b23a989824c5012353db18964faac28a8e8b29ec447ec05f617a98c04d15189cc059a92b3e6e0ab4e96a66a7a7dadca33e55a4e537139406be9aa4aad95296a0f312b42befb80b34fd0b54c6be10b49132a6ab666ab24596b3741d03505778095207f428ce57cdd7740cfa92c758e15e818b5889ea378f68adf44557a67946639ea750cc5a9a2519329a9eaa13345760325159594a140e924ca4a3693e4aa629abedaf23 (by decide +kernel))
(b 145
(k 9 10 5 6 5 24 0x19b0127d43324809ec2fce6cf5dcb7057a3b11496bebba4e9ec0cf9062abcfb1ac939427d972732be93c0d9213d80b0b2740cf5486c62024e98a734f9014f55a1335b54c8b57c7aaba5295e9d8e8fb45cf5574a513ec112e624047a9355d40c86285113f4296229d67839c5d635050708b9aec73115b39982a73ed6e15f7da2f110e6b75481d6c6b92dcaf5a9632dcb527cad3ed07454cf4764a2029ec74f925b312d480c9492bd4fbbbaac2e4f598a821eaa6cc53da988aa45451ea9f0f94070aa089aab262a4c84a49a33d202afb183ca427ea447ea62b913d4c46f80a6449c6fa0abe9aa8aa18ea4aa19314f458ebe39aeeb7943394045f94eb18d61ed0a117ad8d65b50d251ed032fbd42f4539cd4d4b4f517cb1ad9313f5454b4b5496bf1d117494d17a95b8e962af5b95b3458b50d1d6785bd8d21275772029eafe94a3a9abd52d40c3167ac5abca6a8b5f4947a99f43528f9445014d44f6028ea4a29a86cf56a8c2b71d4c556147630aba4a4aaf40c53662525014895e92c74cdafb1c809823153e679a227d4d5a87b56cfb50a6a089be8ea5199f3d475534c42a71da4a63112b4f555b5c49e028899e6395e0fda0a8b27494404c1aea2292bd493a62bc8be25a927a9a2b91a2b1a14cf2028ab1c506e6b2ac616a8ab3e227aa4a33d42142b131cb92d53281b5c456027e98e88916679f2a50c7adadeaf9114fabd46262bf33cad2d40ea7cd8d0a5eb4658ae480992474c5a091d6393e5aabc4055f25127404fd22e827d93a5498e2fd032e5271ad5e2bcc73f5322be4aa117e678bf1dcad4053d2d480c96c6a5080b1531aebd44554d3ab265083798e4adce825287ddf4752847b889ea92b5d5737 (by decide +kernel))
(b 155
(k 6 8 5 5 6 17 0x2bc88a9eaeae653caf909524bc7431e221b95e60a2a7cce4889f2ad27c5c983031960b5286e6d1b5d4504b5aada86916629562d54a5f9238357c2c711a7aba92c754d3e546cf (by decide +kernel))
(b 81
(k 9 8 5 7 6 25 0x49d355ac5ca6293aac8732c2225fac7175ae4e5ba7a055963172259662a1cbf5354a638b997aa6c5e4a2a6a1bf653012028f853e02b95b98e86ce453d6f1314380b0633aca8f822f0d5756ea68ca8ace4bf3f41119c9ad6e5fad76340c202634a56ec197f4347d720c655c044894abf9398e89bec1a2b944e227c88bc464e7a8a6ae5f72d045c45014956e65a527ea7a909152e4444b998a8a92a6ab5a9aab4a42862a4a98a5ea06a2a4ab74857e4a5174048bcc465c9df62067ed7c2fd16b745d153ee5a3153131ccb4945bafa92afc3d56e4c8ee6597f2d25afb22f272c54a12da09f6b74f5272fc0fb88ac680a534f5ba442e5111f4bf3156e65afaa522e96aee80a07213d4b14b8af1565ba9501495273ec88cb56b1d2e64753558ea67d8889f696ab72748480c7496cc493a5c88cd62e1a2912950a7a89696a5fb1a90a735f0b5a094af9085b18b65ea5b170b95f96a7dc74f55b95e9f172929526898e7c91124e405115fc5c7b44cd17dab48e8b52ea579428e88a94d054d29556d722289932929a22b54a43825e9f114a5576baa6495f2cf (by decide +kernel))
(b 69
(k 7 9 6 6 4 18 0x9a888d2d154750348c4c73226af31c27b114069e95aae94a4e6693a1aefb40d5f4e49d4a4cd4ad3519ac73e4bfa1b3c335f65a9f2253114748ea62949f2a596a56aaccd0a9a0dacf589911294cf32ccd4052b3d6061a28ea9e5691cf9081d05565adac6b578cdd7d8340ce6b72ae9382e4d7a1aae93b1eb5956cf44c81ade227ca7c2bd41648b52bccf3d4c62e4a92d4a72ddf717 (by decide +kernel))
(b 85
(b 139
(k 7 8 5 7 5 14 0x52dea939f244972294f54e8a54d5214355ebf444972a4a0abe4ea728e95e4b9525069ab7192868667a8ea4e9423d4a50a5a7d6c2e6927aabe9ea52c15f99e0db2b4a5392f4969929d0f5378b2a591d3261aa929ea2a62975b85fc349521aa13d486a3a50a955e5054b3ec97314cf14c7749c0e6915b9825898a93a967aa7465ad4444913259629abcc753 (by decide +kernel))
(k 9 8 7 6 6 22 0xbf4e50d35c40d7e5395e869ea9e9ae9ca64cb07ea22c798a5631e3a81857c44f9938262c97ca2262b1c9392aa28f94cabc9f9a8af53d272e4c11827347d1340d15949014367209c874b888bf5af411415b559949f20e76332c87989410e7318e91d9284755e98d0487ad8508ea7cb24b90c93e51d4e5ada9cc48ec94223454e5928aca69e3253129d2527c772742d9bcad89d7c81a22cf05f99f1d47c89a52bbb1c5398e4f18e87222b935d0da9a5693835e2294ce52b0b988b0435ea68189c8e71d4f6229d23a5c9312e62345a782ba9cca4899728e87f11436a74f60d273f91d35d2efb11d53ca12bd271fad733cc1a98cf4a626819ea35c3f21cc747c5c8da914749f57ccf88aa44d50d6594e89a4e5253535d5b53ccf3ed5f48435ccb3f46bc4d4ba999f3111f35ea690a633d889011f5030cc2e50380a227564c44e635f10380a22cf8ea4a44cd74855ab51925ca9a3aa8a7da529a831d521b973531313ed1331ea6c1a0656ad6220add4ccf40ceab5869214c54d275357a8b92bccf222b6a1a6798cbf2b5f292cb439a0254a063e5112729593cad89839a267d15358c7d40497a093af92027d92a2197ea599232626c1ca66257c9e90194d055e2bec97a8a7b1c4ea02c93d43ed3a7b2e4971cc7d9927aaa43da26af2fe3a0638e90e549f2cb5a889a02f9474b509cc4df34b3d4cf4b4fb9286b2826493a8e848d04b54747b2754b1ac9531d4d133ed4eb7 (by decide +kernel)))
(k 7 9 6 6 5 18 0x22f530b7296962db244b1dc4714d032fc54e96bb9a28f82d10d3560d452fd9e45c45d72569a27aac6509925baa4de35d6390917578d13ec93ad49d2dcaf3d53581819ea937d4ca697252889f2508e664a065c9ea0de16a6a64c5ccf26b033e4534b8af98c7310d399eaa1c5d5e14a578ca7a98d8e8707ccb5833ed2e7f (by decide +kernel))))))))))
(b 143
(b 151
(b 101
(k 7 6 5 6 4 22 0x499aecd15355cb324c9f61c3aa329c8a290a2a9497ab193e4ea5d0d668fe649330113e7fc444b95360d314ad39448ae54d5b49aba4c6c612f633fd329b8994fbe4d104ca8d032c44ca6e819fe3eacd11439632033134cd1514ff4990325c9357d372cd6ec7 (by decide +kernel))
(b 91
(k 8 8 6 7 5 19 0x4a5213049d669fe7ac0c5a9f663c4d6316a73080b351531d398c98a89a0696881a32a125c18a67df52d56542a0a449f405a20897e99c374e5033e49f27281a748c9a27e94535e93015a8a6a8b0114580a7212efd319f291206899fe9f7da8c404ff46497668cd3fe063343f5195c9fe81bed632d4d1518b5869037a95f3ed3931e26345034ad1326e2a931013052e63a1a8a97a508e61b4c128572caa7a518c622a89a06cd304f91acde8888726d6b5cd193e47ca2254cdc80a528c8ce4d9f25695281a5df6b31015182da96afa8d6a649f6a7 (by decide +kernel))
(b 89
(k 9 8 8 6 6 22 0x33501275fb371ccff34c19b4b7e9fe5aeee3366e4051134d3681a5ca93e40aef327cc54baa6198e6c144c1117ebfd2e898ce69a6e2846797a50dad5d6b9117c98713e9b3ec871395272e7daaa8c9fa976688d21467ab67c8d70121c7f3fc3fd9aa28ae56833b34ff4d8d69334c50a76423fccf4545ed2cf91fa26d7a11a2a1f7013e502cd34c3f6327f9a7570fd6b926a94f4809a6c99884b90e2c9923fa2426e62869fea2c04f91494b8da3fd4c7fa7582b51e604bd64c11cd13669a70d515313fc9c9e698a26f94488ca266b992798ff0d3fd623ecf96284f487bbc34fb3fd13499138188a9aed188a92eaad64ff5aa6e45662649f630b73094a6cff4b90ef318d4ba2b3603410ff4990e899a615a873fca1404cf19e6b1375f10e899fe21d4d3fd874dcc44d8d619293989424e887a999f1907f4392635843a6d1998a5d6ac704ba8dfa9c898a26fd4356a18a69bf66e16b01284754b529325ae21aa0dec7f81f954a4649ea439ff011194b9a6b144c7f9eb2d039a7d2e43b158233cc140cff34c609a6b14b47ab149350642304f5314937c88ca5c4b9fe9c9e662cc52d40cd344e2a27c0fa44a5d82519ac3d52e5b34ccf1a6b124d3a13167bf4f52c47db04649f6c53e49d454d3548fd0f92b52e69a02ff2027e9929340c42c54cf43469c4d8e990cf08c4f3048d21e326389f69a267f8a6d8d2e18379798971f2c1444c70ff3ce3244ad4d3a083052ef354c3f27ccd19d131828731cd36494503fa1ed67f9e7877d81528d4ba225ca93193ed530cf1355c874996b54c2d4978cb5c934e4f312e799ff631117e9823f98a69b2434cfd64bd67aa7 (by decide +kernel))
(k 9 8 7 6 5 26 0xbb9fa66b2e4daa61fb314e66ed344c6b8a123582379f633c285e6809f6c144c6727d367f9923fa06d110d28d1945441184ff66a2262952898988fe628cea2a269f1bcff699a3411194f90e7faba9b90212efd678de69a827d8a33354a1ae3fbf4753d5725684c51967a52fd404d75e8564f34f529465a668bf4f5589018a80965298a976b942a34051340cc98684ba8cd3183413ed5299068a4280bf420298aea4ca247d344b97e8daab89f21cff4b51560a8dae819f626e9b6995a19e80936818d67dabea30b14f9e667b4c7ea654225c292cd295ae50a6a37a2289982a31fd0334e1ab50bba22fb40d2eab94605cc05212852eaba5acd515113456a079a1d9a62a2a51ac69755c4f3466e1f6c0b34d1315324da2619c970ce3ed2e67d544bcacc95143ed2ecf8ae9b937114347fbd5a69306bbf5013d52e304cd0ea0ea89589a25e90d5091a56b3c6f5189cb3529444750f37aa62295331921a89a72a2a22989e6b124294a22b92348899ea1136898c12c4b93cc88c3529aaaa6a5d7444e1b416989705d20511434f3504876b8dea344c31aa64d9e6d31a66ba0279a856a0ad9cc9b98a2618c4b8899ad35ad0154c8728df628dfe2baa0abe7da8a8983698a96a9a22d321d9255c4f5457d946abbf4c5434232addddfac3a1a7a886d5d873ed363f50d258fd434f54baa6d349a9c1f64da4d5316a4855aa366a2650be464a52678b525cff1a25aa2a7fa26b5a4ccf818d133d461ead135ccd3fd41454f9968ff4c46112d3958cd135c7ca02878c8ff33d03434f569866a8c869a27ecb4485014dad44db24679265299a869f31934d32c7 (by decide +kernel)))))
(b 91
(k 9 8 7 6 5 23 0x1fe7ca029cc65431fa7a915305197cb44889f23e5fa6687f9f3194b53757d45504cd4da1ab50c755c6ba993e64abe2d4d10cd44545a9a5d5f39a6e3fccf49b2c31ccd274b510e9611d4696c4c8990131541434d7a99ea21a7aa275f0d8a992257947134b4f5455f2ab0c915f9ca62c7484c5305f29e8c988acc2229b63888a8a899fec759880a26afd351931458e6289c44ff27d462627fd2d014dccf4b8456227cb1ccda9a7a4565654ca39689b92e51a56f957d2614a67926898b7312e4971521b93a60a452b5dc2249f52cc798a8dfafb0cb64a5a8a9f624caf3d4d126c90a028a96a689963d22680a5a8aa72ab192809f69ba72a0b05f3250b59a3193256a7aa4a9ca830308933cb519667ab4c909544a7e6099e9b66866a26b528dfa136b52b55d2ccc13d5254e9bc324c1afb06adaee2b35d5d4ad2752180857d14d7504f92a69a9ea5a12b032072d2f53d2c4f944501485ea026c6b24ebe95a2a6301669390afd1531649f70135c80bd64a262b340c9328cc97eca424d2b1edf6444f940452dfe7cc64fb3155f2454657c80ad491398fb27c7352d6628cb33ecde4acd72b6520932cd9af9444ff64821d2188b04cf52d2917556a7 (by decide +kernel))
(b 101
(k 8 10 7 6 6 26 0x3f501504fb296ad94b3f9011fd32489a24db1d2b066d04fd4d5a6b1d5c3fddcabb5c4454d3e56a64d0c519a6639f6405354c9a2928d14d5119ea56a1e0ca18d339e6c445a67d90eb1a56a1a4c96a924554d4c4c9344fb496021a3193ec5a9f6d3098a82a2a5668d655651b1c080e3e62c734ca155b26b8ade4fd2e22254bbbfdf286d4c14a499fa9acc47c9534959b43b062ba866988cc05263e48724d2268a5654d36969faff6393e336ee0995049b9895e69aad2e1fa4dcc4af9ba1b5f09ea32afafaaab262faf24f6ba68c44f95a9f6cf14d8c89b689a693a6b0328aae98a579a64ca8292a5a7c9013f45158e7ecc6be6799b29 (by decide +kernel))
(b 148
(k 8 8 7 7 5 25 0x1450d333cc198a262267533d9363b0e93becf50526ca4497d3f1d46399efb7ea723f5a689aba90a642327dbcd2144cc7444eaa7068a2243aaea67dd2ca28fb3f55540cd329cc144cea2aa9c9329ea06689d5934851379b24ac96289a96938fd242aebcccf44d32404a33ccf519ec72f47aa75211a6932a5193f4af539a2a10a15252b34e0290a264ca0679b342a6b5a6ca5324af3d4d73ce0325064b356b35d2579a97411352be2698a327ea42669eaf918e7c9fb2d14180a327e8242c956499809fa96d5d3f495a6899f67ce0c7e869a8301464f928e6289a227a901285193ed113e5316884058f455dca94e5133e4fb92869a425c9f660a6cf944c87538d3464f931c34e02cd19b3919b21066d15432ae027ca274b0336b2d380c95034b48cbf59f5f (by decide +kernel))
(b 175
(k 9 8 7 6 6 22 0x7f9353e503c3af2345454349b96957573ec9cd6c7cd0c58d4355d03a6d2cb1936121b1be66a89a4a7f8cfa19354c52d21eb67d957a5accab8284fb28cb198a6a9ca2aa72d50d4969a10198a6a64d5dfed30699664d99a5894655cc54b44d45abaee0b57995619af93f59e92d5e6b972329a946a4a2669a62a590e44d4b1fab37c93f5307ca6a96b35214b8ce1014bb36b255843b368a1014bbccc19883fd9aa2a6281a5d52226f91fecd5387f9394351554c612652b4ba9653c05214d5a74114e51682cba4a9a95756d157f8a7232569ea4da5a3cc9a9fa2a936358775750c9f908669724a93757aca5c8752c2d5fe3334d66af16344e969aab6a1a5612eaebfcab43456a564da1ab5131898ea95a7239a828095ea719efb6986495256c4d39262a19fb590f533f0eab936569f74b1ea7ec856711122649fa8a8809fa7a956d346662404cda08ff11264acc4728c889f2b68d1a4a8286ce525a5939484f54d4fd1563fd312ad66f9ad866b3cf516a92a82ff96857aae56064b35fe55accd10d17ca8c334a37fd06862cca31f27aa5a8a9fa80dd47f94e68a82b899a222ab3fcd35a946239413465a4c64a95d2ea6464d1504cf4560646440632f54ad2d344fd13643a4264c450d49b1c518ce56a42a19927a959a6a8212e86b4c0cd498d6b32acf92952eb7ddcf51452d6c1d0521808cf869ea9b21a7ad8de64c5594843f662aca427aaae224455f37 (by decide +kernel))
(b 87
(k 8 7 6 6 6 23 0x12e518aef30abc06825aa4e7a88ad04cd2d40ef01a0a849d2b5fe16aa0bfea64a90162a4a5dd2753b4c506024e98a14f19505fea99a62822d5419e93250642ff3cd2ea5acc464c94e98a68cb4ab9ae8984bb4d6b2cc7f29cc140cbcabaa08ee9f96696a4b4dbb9fe19a9652cff4fa6c9394e40416b414b59a4cbcd534452e1feb9315251ac954fc4b94aa769a4c93a72a9816b5766bfd532b4fd26cf54e52ea5be41325abfcf34ba1c445193d4776997a438a9b4d19296a75188e2cd26454d352d36c71ae4d4a096a92b4cc13e48779aad37 (by decide +kernel))
(b 73
(k 9 9 7 6 5 21 0x13f3f55b39ddc7e9f68acb41e72755d6a7d94d28c90b34a1538f34ca6b192ac1fb7761df6232cd40c912954662856a020a8dacd232fd3150e6885cbce7a4b47ea02b52acc590a5d0d05cbf50179956202cd294c551cdc52a424da267fc4449c889fe569f6671b56a1fe4dad4334b9184fd7996b3722327222ab434ee4dcfb3f94115393bfccf1fefd2a5353250d16a7dc453e26af33fc88d4d271627f99262a2290d050d4b85cbfd594652b32425d378aa427ec05323fd537a85366e7fc04c95bd534d50d928a32c5211317ea82869ea93bcd253354ed307da1c5b799fe2b8a0c0cff3e4fb3f433a655210e7f14280a82674c47fc856a044cb6b5799f66754d3e0b57999c9954d3a0fb669e76b66d4154d4e202404be1190ef31015a8da8cbfc56a32a9d1453602a73d44f4b1335e64f9f680bf47f9630319a9d19a819ea0cd5ad5d417f98b214b849e922b9feb588acc7fab2679367aa4a66a32908f54b4cd4d4d3958cf4b4d1484cd40c285571326d63488a0a5648a06699a29761e72b5866dad8f9b87ca1d92c7 (by decide +kernel))
(b 77
(k 9 8 7 7 6 24 0x80ce53d4947ecc519125809fa90a268acfd631fa55a275b0c1204c92adfa7ad5c2433d28dae899a6b50d1304893249d066cc512a12d5fa92a268ca2b3524a6496a8a8c96b85d6eecd59835eb2b54c4c93ec77b5d0463aa689a2a7aa6a28d0331cc94f4a94d4d34ca5a2249d4d4a6c85752c5014e46d5aa4a09ca574d63d2df6296d35cc913cd2b49682ff2aa52ea69aab6119519129c952b189aab4a989a6ec73ccfd1cd9e5c89bd246f5dd2515c9b98f5b11363a6463d2c673f5662a6c73f4cd64845626909522bb1d375a818ecd3fdf651b3c4059a7faccf54b8226b5aea5a7eb1c951dc63b3d373cc7345556f91ae19246946d75a8ee509568999e0809aecdacd058f58d4d2accf4b8fd30632699ea334f57cc341a7537da827e8974ad631ccff2327e9ae7fb459e1137d87e8a8ba9faea95a96c755c7d226cf34d561451b6629ab1d151ccd355c232976b98eaba8244e9669bfd6a25d2b58c7304bc654689b446f110a344c992358e588f36995a0f569bcd5364888c4cd74f50d28c875a858a96cf31c69a54679e71321cd7c984f531a6bcc98b3d3f44cfb1775c9e67ab4d4154c28dfec7264ea2429c9facf3cd2b7c95355d4b35cf334e4a54d5b4e52b61d1366a9c16d191ccab0a1234d689accfb33c809fa7aa6a53a3298b4de6296d734c674aca77f829eae3fd34b93ec799a6ff19cf95488729ea62aeb529cd716669bfcd133cfb4de229f (by decide +kernel))
(b 83
(k 8 8 6 6 6 20 0x978c9f2c1504fb19a60a92798d74e4f93f4ad3cdfe688f35254218eff3cd1a2350e097a9bfc0f0fc19acf50a1c9c942a0d2d324050d3f4f33785b52c223877f8ff3e5314e535435112b632cf5a9f662a8c7aa7a3399a3e4608f67328c7f9ac54d5b7f93e5b8c8fd3350133d534fd3d7d8cd1923fb0eff1ad8e465531924fab6fb88889a7280a429ea22ff1f27dbce82334fd102202cd3f6923698a4ca42632b6a1a02572329a93d1bc71214b12547f609f6f34b863b3e96b324a7ca327a99e64889a32cf639ae304d733cc74842458eb14956a2227aa827531d533e467a552e073c1b3c8744d0d3d696ab1571cc7daaebc92c405274895b83679212824f5315050dbbb175749de69299ad3 (by decide +kernel))
(b 85
(k 8 8 6 7 5 21 0xb551cdcb36797a63aba5099218a9897ad1405e6fd0f33b92e1f23a9ccd3678b52a4d359941438f36b94262ae4869fa68843b1df29e82f9f2b57999ea50d32f4c115d7d5acad5a8a6435e649df20a39390ef935d0d63a44888c72b49f1dc4f2a4a3344d7a08de968f9649a7131e6639f260bd45ca2644cad12c95a99ea1aefd34d41404f979a640ad324a94b5153f6a7134ad8363aee9b9e693946fb089a953158d554d4c93d52d63aee379351bc7367a4279c947aa9a5294159a1b03 (by decide +kernel))
(b 89
(k 8 9 6 7 6 18 0x8c93e648cd80ad49e962a99ae4858e991ae35a1c96a6a27b194b49d4e5214d56a973ec8a96a5354966d04262fba6a6a80901434b51fb194d5219b937202b5ad9153f5214d67e1195c9829f1fd01ab9ea1fa909f66293b354c864ac515464c504393e8932453668ff01a08cd0fb66a32c1206335fa86a846d15960aa4224cda4cf466ac52119a7e8a0b360290aba58b2420260a62cd448be50962b926aa0a1a58a642766af54bbcc939533fd21439920c629a4eb18f65187f2dbfd8e6088cad489324c13153e13f19224c97e9ea464c131d37224fb52d5344c7fab4f54c834a2433512b919a90850e9acda0a6aff19b532b49c95ac73d54b4bbe43fd8e7e93e2e66e51982115638db6b0cca2a269ea867dbfc35cff9ea869fa63535aa821fe974dcaca26a5a7ab55057b11 (by decide +kernel))
(k 9 10 6 6 6 23 0x6b9a263b04bd1a26f21cad2743e59e3fdae7e867a027ca82f39b8679f231e824097a9934632182992b4b1344dea103bd06027e9210cda093290c05194e4fd7fb4c293375d4995cdae6985c982d7334d3868d780816e96d7143014e5fe7c84059acf34d5ab505698aa0b3e8a89e43d2d8e79a6ead8fe9a9fafb16a3f982439aea09f27e8358d77e9a656ad59f111a23fc7f9e6408ff5897a548fd435729914ad11a26f518ff3141726f15cb115aff80d05a62828ca1ad3648cf34e22334699ae28d3d5ad32819a2ffa981cc5f246ee7f98ea594b88a6a3ce6e3fe4ed35ac873e4a320288d8d031017fd4df6202ff345113046b0753354b4b4ff44911509f2688cd5694acf3ed6a9705aa652ea08b6929214d4b5525194043d6629c96a8aa329ac9c972a6fb18a66d05a608c99e51b04b5a68d12d66b57494fb0fd6896a699f619b013f4b5528de0cf90a6269bf5199acdc34c7b3c9a34102b56a46a26d75745d4946f51942699eb0d15a809721829bb5d273f6327f9ea7ddac5a89ab5e1a379fe7dd8de6484b116d132b456bec893153750433d6aa091aa99a6629f6a38882b59aa32e4a1445133edf29f (by decide +kernel)))))))))))))
(b 73
(b 87
(k 9 8 6 6 5 30 0x49cc70aec52b49b02ce0262dcd032c64e7ca4289abe63b240c1b34a3a0c9cc780a4258ad47a8a798b0144e4a5a87d2c62abf17e699ea64c348085fd154f49c485a664dddf234d012fd4a22b5722ac73d966a72028a8a75c9529aa4e3f65228cbf17e59a267ec547ecf47e95269ca6828683ec950d22d6319032b1d7e2eec54344fc9963afcb533527080d3df25f91c963e93f2d96645a1c3e88699ab5d5d7e2988abe4c9485293d50d16a4c89efd5995f4049fa1ca745a5c68a3aafaae869e60fd315f2649a25caef414b55f474d340cf52427c9e648a9468c64afc465223a2154a9cb1c49d32489724dbce0249e7a2528caa6c726d621e696a3a95b143e468cb5196390e58afcd310eb926e2a172628aed32f8a53d4b90c569901434f526d2513d8e239731d9b89ea42b92c45f4b8699fb29435151a71d4660eab068a32bf7ea0634503464f3495398a8a2c9d2b242b5254d160c232b33e57292962cd26e024f5254665a162a7494f93458a18a5f9f280acd2e56d0107b25c6d244b58095b5524a7cb15a6ff088ad5015c97a9298a648629f457254672d49b69a6e9f17245896a6ed11921a32123a2c325554f51595dad53818b5a9e7d22d46226d154d79434f553cc78c9036688395245a227caad2a3150d454b14dc62b1ccd9283e627151b5214f4975a93725d5a04f4045fb5abe9ea1aab40d361154b946468ec6b26dfeb7 (by decide +kernel))
(b 91
(b 99
(k 7 7 6 7 5 17 0x7ca82669ff010f53e58a809fed10cd3fc9b40d0716cab4de02b52029699e59912899468b0ff80ac49585ab2c9526c66acd032acd180c6419cd14d9ea458f9444f543a9ec910140c81d5513504fd6487ab44fd969414b55f26e0e4e5017c8c92ad314ac9b44c66d04a93452d8cca4334f94e5213fd1928cb140e028984668a9cbd4f994a1b25196688cb48946629562ad3626cb550a0e4762715 (by decide +kernel))
(b 90
(k 8 9 6 6 5 17 0x1013f5150652b602202a7988ad908fa25d96588cb2c5128acbc446066593d3e4fd4c4a18a94e80842c05f63ed031b56283bfc2c52254a5a7d8d63c9464445f8f258a452d2b60626e7da259a2c5415364264c7440642ab1f69f95681a0e7f901444d12c4ff41d0316e7a3352f2ac96a6ea69571d8aa6c2028ad4c7d95a4da0665a2b2f66865ae25eb363a196cd26d630d0a37e886818fd2fd1d41e7a3f62a4d9560c944a7f3d4561b13 (by decide +kernel))
(k 9 8 6 6 6 26 0xf529cff2cd1d2552144c4a513555653453d7da324f9928505ccbe02678575730144e3a11daec052a7f84bc75427c8b95241492fae5f6a0a7e7aaa71d9493ea32020af01429fa14640a822d9229297f013e480cacfd232a0c852d7f84a8fb5e9729cc043ec7da8e03194b4bba9e8c9eb0d1f65992e5c8a34f480a1abf464c942cc42e57ebb90254a829692e64c84166978094e5f9927d978bf33c79326260855c886348f264a9256c04809930d0fb42aee64a445c8c9598c2bba824bc8467aa52d8e9213f596405133e4b325cad1f4cb08980a263c95298c64215fa89b252d94b3412d4ab448b444fb3f65222668c44f54750aa091d1fa404cf8ea2d371f4fb6688ca26889fa7dca43f6528099a7dc75461f668ca53d19e42b348999a7d92e5ca8cf517e54cfc9eac621a26549ea4bace5e1a2fd7fc0c7e8c92a49133d9a3eccd215462a4972ad5d2181ecb33fe02cd92a744752f2ada25c942539f6449fe9e8bf286522e489504ff4a52e4f9f2c50fb429a22e51d7ea1a29d2d13140c59afd169694e436689c9fa80a52b90fb7e99a12d164dcfa96c747dbfc7da9c7fb14a14642fd9a7e90a629a235a7d463e52b4e4ab4a51d4b62615acd3f4c5214a32fca14ec5416d0359a264893a659111fb2956d017d843accd128c33572549a281becad4b98a1fa66bed138a9fe242b8a531d5097eb114e0cf012c5f62fca73ee2a2025894efb8e8488f2fbb58a7475159299e9b (by decide +kernel))))
(b 127
(b 129
(k 6 6 5 4 5 20 0x4f5153452b474912842d4bf61c611f4a1574673459e5996263a2a69a8219e8aad47d438b593c44f5 (by decide +kernel))
(b 88
(k 8 7 8 5 5 19 0x1118a92290afc466629093e494bf5144567a4f6828760d2180a22d3093aae9fa4242c05116994ea32a4265a6a29ea51a324e8d39c966548a7a729990a22244a316cf34383ce02c7459a29708725e2a88a4afb2323ec9f22a4b966bd196adabe97a1ca731e027ab3434e227e95227b194845292e66937017985f9430119c7726ca7244a943901445631a67e942a18227d8fa873451d13d80a8af344898aae4893a97a3b0133532b5 (by decide +kernel))
(b 83
(k 7 6 5 5 5 16 0x33c2d48b265358c901a091554922c74f4336027ea229090e4042848b25e02cd4f4bd4444b916fd8c93eb3066c058e7ea3a4755f50642888bf10150a63198a9014895a405153f55f5ca8c4558e54a6c40546c522a10a892e48b1b491524a319d2750e02fb (by decide +kernel))
(b 131
(k 7 8 6 5 6 20 0x1cc432049720341315252027ea448b1f280a64f509d5acf4a9302b79529e9222fc69ad52d4ca83210b59097e485012b5a6b9090a7f0169ac69595a54966871fa4058e549ea9544c80a827a869c055f494ad4d52d8aa6c31c8b5f99e5492ad1 (by decide +kernel))
(b 67
(k 7 8 5 6 5 17 0x33c7dab628ccf5c94a549e6d3444fd2ea33ccb4c8ae36ad4ad0286a701699fa3698a5295a21afc1b59ab315b2321675f52672c0a4e4ec04798d715315422d47934ca31ad1224b011418aa4af919cc514d8099f214b5320a18abcd634acc55482fe824c98a369470133d2d25a88c5522c71153352150a325ca7a7a87aacccf19cd32e5211a6a380a567e93f404f5798fb44452c04b53cd2228cf33d55a97 (by decide +kernel))
(k 9 7 6 5 7 26 0xb923254a4e96bcd63474bf1a6668cb44ccd48a329595af91465f8ee4d996899a234e7b110cd6591156d4328d3d49531474d1938d128cd36392f464b544ccd9c82858e9399f1979c54f504656acd1259398ebf19e791ec3356aa516a9cc85421425fa7ad329522322a7a5ea14484c5a71d29572294b94aaba14abf1f495689150d64a93ad34c9454e4954f52f50cf313d2258169d5cd14f850af2d35688517e698d64ab1d362d492aae5a8fe42819e3aa6a4f5754cc7496aad317250c644e4b5698bf2d63297a654619a474ea112a179ad43ce4e97ae4d11725fa2a9f9a29119a9557c9b18e5fa9469a4ea1ab4a1cf41f49b284ad494914e5a699a0c048c9393e5258a87c8eb2f26c9d19b250a137ce433542955747f8087cc052d908bf5745fc549533c4f2a52d4c8232cd80b1c2824c94b0163afd8793acc3ba422b98e2b532888c7115638eea2c05115f90148542549a2c51015fa7aa0a5e2b6a1c059a59bec49d5d10c8b5f8a10bd9cd3471515a633c19f355fa8c50a7297b4df20f38c9f3157e85c95af9548bf33cad22cfd27d3d2a4b54e8cf0b92f5f6d322e22688bf1bc8b444a934468ad58e22c99345ea2641f3154ca7a88b4ca94b497a7afb3458a063c04fd8ea5e518d331ca928d3daea652d19a7ead467a2c5a9427aa7ad1506421197ea7cf309cd056a8c8b52fd5d63c04c527a992332108980ab4a7aaa36a329ebed6697 (by decide +kernel)))))))
(b 79
(b 83
(k 6 9 5 6 5 15 0x7db3cb11f6a93246f334475273d49533602979354bdf229e73335392a4f54352f90862be521ad886cf5653ed01037274e5533d6323d4ad26c52936bf324b1888f9204892a4c58ab4cb3 (by decide +kernel))
(k 9 8 6 6 5 25 0x345210975cd94bd67962659a664a3afd17d1d5466497245931324a51967d0cfac993251e68b668754f4cb18c459a292b3c58da45fa952217a58b3414b4144a44d1428bf34d25326421a65ca06f39c94d324a54ec04242b967a628e833cb291504b12b4973449b8cf4c57eb919a49c773447319cfb8e9e46d07ec853d26e5fc759e589a2a0a949b32602b517e6599255cfb2d4973d42fcb126c7b3ecf5254f2989931d69d6d130fd699167d92e689725a8d3a095232ccf12780866c053d679a698bf466bd65e9ac640d39ed35920c58ea83370b9679a6a098a65a5e422e4cd32c3f53d97b3e3224ecf4bca532c85535413cc909e69b97219e5cd5d273c9127715c69db434d9a5fa423cd165a992974e6030d0976785ca8f1a0cf51afca9428b59a9365897a0a996a7aab88a8e8c23e94280a325ddf689b3e064f4973146792e33cbd9eadf1d20327136939d4f5698cf315014755349cf5adc442fd9e33d367a98a5285f97a48a32648cf5c90a4d997014d59a898c534dfaf912e33cbf7ea4e62825dfabf32c5fd056b16a334f35f962659e415d038e9e64b972a534c9b808d3505352fc404bd57d9a434a92e48b32d81505015293689cbe32295133cca12a4ad26ccb19e97ae4c57c8a32c53d44d2f26c576884dd9ea9a82b8abe3aa5d570b52a52e9bc0c4ba4ed326c26d7a5788c544044b55d4b8cf2f54cbf32479c94de4e99e3e4939fb01325211b4cb3e83aa5c142408c2494e4bd0ec7933d9b272951326c0795ca6d1949e028986690230a3a88c5521275017e99c2e5e6a99023aa4e5e9f2202978a99e89d6c4869280a3a528fa4b53993a264dcf4c95aacc1035fa4301344c92c5134356a659f307 (by decide +kernel)))
(b 136
(b 138
(k 8 6 6 6 6 17 0x29da67e91a5f8d39799e2a4bf508d39683f97f1d1049725ea7882a13c9354dd3d4b44b63a7ccbcab27a1f4b32865ea9956795aae42fd6a2fd5662a5e9e8972fc4baae9b946b981a442e5a6658bf55966b105a9970140d22c724e7c8ce2ad9318e8b1e455a24b18e8ab1e4cf2e4f980867a5ab53e48d29c97b18bf31d033e52233d2d4acfb54cab34d6f2e479202b158d4256a943eda668aae63863c0469cbcfb5a869a82c73eccf8e9723e501344ce55ccf2a4f93ed4e9b (by decide +kernel))
(k 9 8 6 7 5 21 0xc97ea06689467d95b294f433e3a6497f5b0ab57cb945936399f7010bf6795628d013e54a31d62851469cade81abaa0a7a31d5b4f5a3211466590133d8e2a60619e5fbf5f6a9a4463a5239a06678c75291d56d014f4b12fcf54584f59e58aa5f69719255aba659729e99e8183254b292accf4751363867c0df6b32526592e43aee589f43f8ee4da429e8c59784a5728e8ea97094ce50ea310e9b2fc2a49b40572958da62a3a3167a2e54a5697ecf7d9ead304dd7d5650962678cf57d1d44d163ecc94ad03574c75487d9dc8733c33d16c72b54621cfa0874da3b2f2fd5369a745c94a4d51321e7a50843952b9295a6339f22e4a97e8659733525cad135a49fb6523b3d2a5220873a92e33ae4f9344fd0fb3f572914298e0fd4b885449667c8cf34c796c63ab92325c916435427ca9417ab32fc8d32e5e69aba39aae9b0cb639fa5c8873f59e5591d5dcfd9e8c740c975293631cab33c01294f942a46021425fc0ca332c4daac1a72f98a073d44d62b50a321d9344ca53e49b9781737921d135aa32fb2ac713e49b58d9e64891080a44fdafaaca92d51333d8e0fd51555bb9369c95a93ca4b53e44a47338af20b94dd2527514d62d4775f946cf2ac192fd94a4e8689b2952b28d9e214c555a1c43815df6c398b31474f59faae3d4eb3d6987ab4cc733d133246997eab0736999255c7469ad5414f64229eb52425aa3aa098a8999ec721d66a7 (by decide +kernel)))
(b 151
(b 83
(k 9 8 6 6 6 24 0xb9131949695055b594cd5569e0b244902b92fce616995ca55b439ead3141798ea66ac6aac6431546d119ea90c51644f31c87699526697ec911667a623a9a27a9533d1fa9c922564994a5533e5491cc66cf53f2627ca7eb5c8466973410a1668e63597243c6547010668ead39e98e678549fa66d6d4219a52cf4c7a09f219a5ca82b4a8cc980815a7321eb6d31a6bf062d6da6a519b193d54190c3422ccf2a5fa7ca7233d2719280cf4808969ca14b166849e92fd2c4a93e50d488fd0735f962cd22d4a49cbd2024499ea132494a1aa58ebec434fda4ae6689e65eaca36939484634347da622e4873cd7e2bbf4c7808aa8ae69a62fd0cd404b933e930d9e833cf380d246d5753520279c3541345213e54a4f5012c4c7172549632149c9ece4d1324bd8ead4465f623a93a8d7e508de95992465392a4b53258e0bf2d5f250d54b94743e59efb324b166c4c102b9504c72c5a60b6c78985ca3a4e4cd2a51d33e7a369ea7cb4d138683a952d35aa024f44c5fa2ba927c8c67344d2911967a527c93c677da6c799132e4cd2b57e0f92a50d2c49779a7280b1ccd8c9391194a5e66695a93a7365475a7150fd66952129aab367a909f262864a52fd3e5f6252cd33d392aaf5486320a563bce2a172f32951d325215a84ba5267b342859a3597216d9eb519af5808473ccf54550eb3 (by decide +kernel))
(b 138
(k 8 6 6 5 5 17 0x31c80a6251a7a81972b54b45a94667851ae602958ad97e2854af34e50163c64466027cb2c8685fd5d6532d6a4daee818ce404714c4a13f46733c9b8ca5a8eb34798bd1f29932cc504cae5e697bb90d63a4e56a3a81b4c23298b4d39505726385f9bd355accf1f2d3669013e4cd34d2b528f94ad1d19b014d8cd81cdc434c56998e8090122c9718e6998a56d0463a654265941464d344c9d5f8bf43463c051d3356a81886b4eba4c5912cc7d50652b12064d901466f27c97a98996628fd50a5ad1 (by decide +kernel))
(b 88
(k 8 7 6 6 6 23 0x207012528e99ac944c648bb97a5098ecd80a267aacc4a50140cf3264d144dfa48afc404fb4ba9289a067aae4a309924541334c9948fa3267a21d374db4c63ce4cb04b98ea7c0531184ad4e46d26d9a4898a51821c9764cf5a6428c76597e0d343cf48b54c3417e64d3c8b12cd13cc5d639525192969a7265a82202c72a4cd34e1b2103cd26021e67a9024a97ab32fd13344b926ca3192d37ea723f4cd2b61a53cd190c641370d6997e6888ea1a9cb1cfd081afccb514d193a724d8ce6b08b5f9968519a8cc849728e02b5 (by decide +kernel))
(b 89
(k 8 8 7 5 4 23 0x2fc3ede7293d4c532463853d92fd464fb26652a10c93e46b7e95a9c9f614ac931d8a4b97341262b502856b197ea8a7d92a9ca1a94a7a0b54499377282952350a5685a9967db342d6aeb690e8516a6b5280f32f97a94a5d9a41315725ecc74c85ead4c78e9ea18ecd192851acf52e557604994d8b53353b010cd09b5ac74ad4f4bd25d393d44d99a6797a7aae44f51d7e9ea99809012846b4b55531d133d6522d4fb4e98b030bf4dd9e4da8255d41949ea19a4b9728cad60321 (by decide +kernel))
(b 101
(k 7 7 5 5 6 20 0xad4359b013144059aa50cd80d8c9b49d350fb80c740bf3ec875194a56c059b3d0a09f693afd5326c7d2b59b45203211f65ea726299256a74f518f5d12e93b44204b9aa936939f62348b1cd0a90a3219a93d051963ad4cf (by decide +kernel))
(k 9 8 7 7 6 24 0xf340d2d4653509944c48be4c594a1a4c448ab642a2c7da070d3e43edfac531c4ba3263b459ea91fa669325290a8e9925c9f619a63cc4a0d5cf519a4b94ab918e4b94a8534428ca12e59a639e67ac646390e4ba66020893249942c0480ae4f54b4172a333dfb19b2812b45a0b34a0bf4f91fb2d0a37ec6466c4cf505cbf5136698e7ca3280a6440c8548b44fb948f9635350f55364e9b9dc40dfa9687ea02a13e6521fad18e916c7358971f2c7334731032959a68b3c3e5463990e67b1431d3268a8219b01a7ca642bf1fa669ea0da66a8ca544c850d122d8e7d9ad651ea294cd94ad2969a289c64cf3e46399a8c9eb215fa740b93bc043260240572cd344c55fcf41013eccf5c9013e6429aafd9aad0f99881865286a4e81a72b9325f67aa4207990a48a3a66ca4cf7eae527274c7324a94c95a264cd185031f682434fd484c7079ae4cf31cc97eca6323f5033247ea5cad37b4c252fd5953d316623ea821f7314b4fd1a63e9f6c52aa968fa7dca5f22e4cf31c7d8b9509124eb343358f392b60233cb2cc5412b49d31cf510a4ead3010cf51c4d3d8c9a2bd08ea4efd689a69887725d2728eae2e519668fd344f92faaca6a9ca937931ca1276421a2fd9ea06b28a2a7264ac6cd1ac7d345271f28510c6f31c2fcfb939f29899aa50971dcbd5fa8c484bf5c9a26389bb3cc726e4bd654a0eebf5197a64c748190314a59484975fa729908b529f243a744c6aa7d9724c87db3c972647da263a21b1d505313354a19e66a63373e642102f31bc8b398cd31e32a1103678de46642ad80ad405cbf652649ea4e97e87698e6808ce6383e65254992c755e26504fb17f0181863afd6a9b (by decide +kernel)))))))
(b 129
(k 9 7 6 5 5 23 0x94cb5192f513434a115667a4aa08f54383ec04b1162c5325224544854180a2b1d21d355c897295012fc3b202cf11d53e435f1e68723b154c87aa65250ab809ea9c9931da991d7db4c455729aa9a19ebbabea98fe3ba0e3c95620f3d5dd3f455225894b0120279a8296ade7ec85393263ab52028a86b08ea52a1809fb552a5194b4fb679eacd14a9e8fe3792944a2a10f07224a523b15559f61019bbcd7e9b19a5298aa1a269aa3a1e69b8ee6b50d132ad7e7da8c94a0ea1a6a404a7bd5371412d4a3358765fa4b2752a2623b0186867c054353d5344d652fd9a54c23b59359e69099a9bc053533d222034f335134362a14d80a2a94bcd4344d0eaf84054a773f4bf44d1521d4f43536c7093b3d9a4a5012c4cd2fcf544d8e4d8f52029e9528aa52f3438b92fd3d4b84dbcd1d4b54f3eccf4e8336034153466b25452fc33cfb25e031d44d6a33d4321d374d4f553e42b3 (by decide +kernel))
(b 90
(k 9 8 8 8 6 21 0x52a93011e50eab9fa53d648aa1a839a290818d4ecd2e53f26507496025682190b534d52151830ae47545489345facf19e8aa821491b5f3154f4d193831cb3a0c559a3f592436424568a2642cd12a795a519a65fa56928f2cd0ad34d9a938fea28fa55a4466a6c2923566972b69a292a573d80bcc3359e33da240942a0825d0acd1772f5422fd32d32cccb31c63a4a5e9361fd151cc475f8cf2fe7a4dcc72cc9bafd3d1752ef32ac6794a3ba8e02066a85a6599325298e2bb377995651879b352f0186893a92b93ecbd2cca334414995afd3d80bccab53a721a6b9184a52ccc72fcfd284cb0cfab98e2ef3731d2e4d8cf2cccb668f242c0479854901a4b3ca541da6a75052d9090164c7467b16af9328a9428687995b190852e4bf79831e82f33463256c54c93edf23ee3a23afd83c4c0bf8abe501938cf8ea0e90a32475361a250bf521575390f53d8991d64a7454c8525e029093668a2608ab1cd326ccd25c998ec043348529e0264a9a89a2a8cc35e6b1 (by decide +kernel))
(b 138
(k 9 7 6 6 5 23 0x548c24c9fa538fe94880be4f35fb4c405f229a9aab6fb57d292fd574b5e665b3450a8280a94334bd5bcab1f55f32da63347355cab538ce9ba0e9b0cd79a569ca52969563f97f13015af97db3c9b29ccb66a6e9114233626202cd5693741d3648a74939667eaae5f93b3d04a5315c97af33e5a6969961a6f344cad2452d434fb32e4e33eae9ba8c1429729d5741e6217769aae9749cb319a142cd45922abb3ccb069a5d46ab41c6794a9fa0eab96655a9e0296a269cc741565fbe4a5404cd24e97202814fc2aea7c66265f99aa157cd3798f3406564d85f9429698af341d2b57ccf4dd22405194c6722929baaccf34e3ac70d32e45c99c9d33426da65f94e872cc31d463f93aa124e7955e022cd254c50d8c88698ed33ee722ae9f94a66c049fc355f4e48b4b95234d652e4cd948c72fd374653d0b96998e14e4bb4cc722cb32fcfb8ec050d55ac47ca3295823a9cd4e82ab4b5192c58e9ea52d1 (by decide +kernel))
(b 134
(k 8 8 5 6 5 18 0xad19a335f29ea3296bcd1d4844f66290bf43f5e656a728e98e48a6a96a4292b144c5e623acf4f5520fda7bcd1d4281369eaa5a6cf3cd1990827b573e4976998ef348aa62431d66a9c0cd1dd5d4e51d4849729da6599173d2a5e663a6ab123a7d96663863ce4378c2349167daeb1d79992050b3d9a3e9563693264c76421f2798f2cd31c9919a892424ca6ca542831cbf668fb5063af349ccb54d2212e5194a63cc43259b41485fb01 (by decide +kernel))
(b 131
(k 7 7 5 6 5 16 0x29e43a82989622fa4ad32ccc726c24a736998ea784a5a630c852f1d2fd13101a092e54a321629e93b01202f9475a631c344fe63ac4734d4f92fca0cf4971528744dfb532024e89baaca14d56f90a268c95a31c8532d134885294e54a42d343a7a1f28ea4453bf52d4857ecf (by decide +kernel))
(b 137
(k 7 7 5 6 6 19 0x2acbf7984e5f2ab2fd2b94a42678f34e632055d05f298a432933d2264b1c96a824d9f6cd0c779ac4055b465af5a799f1d1193ed9e1217c9faab464cf2a4c9639193ed9aa70232a5244cd53569484a163ca52d5bde69ed5c7ed7c0a0ca5e6f93d52d33c53d9f193258e1bcce0cf79a3a64b1d321eac745abe7d8141a7ca5e6649fa67b1c673ec8b57d3d4381faab79a3a7a992c74f47db354eb3 (by decide +kernel))
(b 140
(k 7 7 5 5 5 17 0x19f294853d19667a8c1f6f37ea5a90a826787ebccf254929494f9485ea1e72933d215054a0a7ae4bf21cf55bd4179bf5392a54ed329e1f34f4953980b069094f33c505fa90c054ac707a9f285484a96998e9ca6c2852b4f4b957c793e6027da629cb3535 (by decide +kernel))
(b 128
(b 78
(k 6 7 5 6 6 10 0xd31b44299abf17eb31665f9a29717ea509769966ad3ec3e59a8eaf4132d312f372cdea4d9213f54a10ed329537489f6ab (by decide +kernel))
(k 9 8 6 7 7 26 0xbf49cc91278e8f5295e6afaac9b33c4b887505562f93625d420f2b958b4c2fd3d4a497295271cde667a821a6f33ed4143a8c2fd2b5dc142c734e83293d4f234c699bd6d2c49fbecbf4b87da5cbf29461398892e5290df1d5183ed2eb32e4bf17f57185451f71d1125fa92a39e83ca7f37c08a31b5295051d1ccbd9283d489649f643accad2e4a3458fb5148d2047d9e6971b4790fb53c753d28c8b051c76aa799f72511d50967271e651a4a458f2368bd11d2528e3b3731d9ecd0a76999a6390e18ad331d9e14ed331d561a663d5ccd2cd3f07e932d35c90e529166898ecf043b4d433cd3f346be67aad2e31c33d56519e6970a167b349b9bc844d94a67879ae4ab1d47a972a0a3aa76983a8d2b6bcd4154d462cca3664612549b29459a2c529625ca1c5396629d12519022beb94694acf669a233463b24f90f333d164ccdc66a9e42850bf2c4b931e3a17e4387a7e8d362a8cd11cc69ab49926ca73e44ca4e7d9a24d94e7ca143e9f6938fb9f8ea539f297a08fb1a73f3e4a53c85694f413151a23abf2f4c7224a53d4504975fbf4f91fd422fd752b53d564fbb48474eebf21d272044754efd2f429cbd6988b2e4bd49439a94ad1a67d9a63a2e5f293b3434e52b19f2a31f22fe4f6931c669465e9fa4d94a569a24c98f376799623b2725c85294949f25ca9e5390e9e8718eb4cfb1a6688ae5399e5fbf5561454f5692659e7a9e6d318e3cc0e6a769a6ea7d5cd131d9e65863d7ccf4dcbf215571d90a441f6f33e4ab4849949448b1c3d4f99499aa717a3ed8aaf9622c4cd3e54e63a15a61493d4bd79b34ab9b863b35455644feb23690abaabf651224daae8339 (by decide +kernel)))
(k 8 9 6 5 5 21 0x4a4d3026d7254cc529679eacd0bf2a559948f52e4d355894a5b31678cf2a5228715732aaa969424098a3cdf263a5449e5265929314a54b481245f2a301e667c76535721d634dcc7a49ea0cfaea831d629f233e621731da7c843269e519f69d1218e8a11e59322cc91f6af99263aad27334f594ac412928572a09eaf3474c569a4e0fb94bcd6234ca94a8cf34d0e33c4a541398bab29eaa7a7ed32a6423ed4611d5cb4cfb66a9c2fc9d3ee3a4d97a7c98e0bf48c74c93ecf962a82d105c99262a646f25cfb29c7517264afc485a6cf49c649f6b3799a33d (by decide +kernel))))))))))))))))
(b 148
(b 151
(b 91
(k 8 6 6 6 5 25 0x33414f80a26b2982cd52d5d51a23554ac45c0c8195c6b2ccad4746b8d7adabea7a96818fd2f4f94041f56c8090a59a2c974ac4b54d0360bec314b354df67c99a7a9fac195a3363a3e5a28acb4808da7c99e14b7e9f6d760a5689853a9f0144d554ad9a304cd4ad135881834b7eb5d2b44c80982cd2c53a33e5a8a95b19053d4c3344d668193a968732849740d82c92b6cb0a33eccb25aa61fab332d034e8fd4754e3ed41464d132d628a88cb34c17caa44e51d6891619b0144d2b8c8b340d92c7 (by decide +kernel))
(b 100
(k 7 7 6 5 5 21 0x1663ed03589ae14f514971526fa49127aa853d5393afd32c29c8540d67010505675b8094ebf101a0aba688fda788b2cd5d43a5ac70cd4b5667d9a71d069e64a96155918e539a64e962275529ea1dfa96c64166669a74950a7a22eb31ae66a9d3d80b048199b130fd3d5274b497698fa45982818974ea022cd7e6598f11 (by decide +kernel))
(k 9 8 7 7 6 23 0x17b317da2e939ead309ca1ca512c8b2ccad32df67aa06a909b224ad4acd77d9310f37da2d152847f7e9ea4ac3028788888bf4f5508de67b4d4e1423aa064c92a368de7ab4c8b5fae5411a61423c922a08ead34448eaa5fa7aac41fa7aae5a67993a3f4f35484b692fd445392fcf35981e6d35c952fd539626bc8467b444ad39455133f4f5698262fd5099696a2a89a427ab4cb35295af90a55c8de5897a33cbd285115fc042c5fa89922aca42819ea8894944d119687cd552b1fa7c94668a06f34457e3e4b140cf3a0845a1ca780b1c524bd2e6027ca22818a51bc754550356511079a85117eaaa8acc53949da60f34d8ea5187cd769e12aa198a2ab949c8b203035f87ea96820a53ce8aa6a723abe5038987e8fd50a2ef3445532f5136b87d8a326d4ad731ca12fcd319e689391d49d7d9fb113e515968809e6b935d152fd13172f959b043f62e5090e7aa063e4fd4757e3f6b2c7a5a0ee65a27314f4d72b5215551d4b51552833ea633ed6c7abec1a83173cc8b564a780b345c99e5e9a67ca56202fd6059a96a2a3f4d3454ad35ccf3cc6699ea550879b3cbd4acd32b4cb33499548669529597efd454d75881e6fb679a67c99a9b44c53d9e6994a5e8ee37a8c2552e45a2693afc79acd823f48d34cf91fa80859bf5133e52d52d6d8e1a6fd1a651a94f3a08cf27a3ce5ac132ca9455a2444fd34c18301519f67e8fd444f56995a8705cbd5fa8abcc809726b99a899f28a8fd44501335427aa941bed6679f2889f6285e62848b274fb529012d92e69acd4f19 (by decide +kernel))))
(b 136
(b 83
(k 8 7 6 6 6 19 0x29301324294c94a9625597e3a972fb44c3ecd755a267ab1c8ba4e1237aa4eab24e872253f44cfb3ab4c24f1769abc35d5348c7b7da26a90f54c49722e2e5f99ea30519a69395e5f8e6873d62e678fb4ea2663949304fd18e69ab385134fb33c4599e7d35d565ea841395c9ea8543a4e898d7324fb44d823ec6b9f717518d74b8919aefd304cf638a53053a3d51333e423ed13548639832325cd321d5eb31ae08769aa4b328cab305f715051a6cd77da2a35cfb52cc92a5154adfa56a26b7 (by decide +kernel))
(k 9 8 7 6 5 23 0x6b97ecf19efb44c48d1652a26819f611791ae52740d1367aac1ae5f942fb918be81a269b22e5893a628d74053f55d27cb86bc5cfbad8d62e4d74597e90a2681accbb95557d3d54cab48d57045a29537dcc5278ba26d33d48098269a729090a4e9225faaa7a82e62e7db05133d48b9f6fd0575f72360b5cea1a65c90e969ea5fc5c69aaccf508fb8aa062471735d5f043b3e027da726b8cf35d2121e2e59b051656a8c6ba0214655d5d3f45cb64e94a2293690b448190a9aa962869ec8d19305033453980865a5651a32fd35d033456212364a5b1740c7b44d3a8a88bc049d455035991748d7f5c52b35d6b465ea0b380d15a6af08b558f60d38ba1c7b2b48b305668188b429a24b5271b4ad21cb334cbd53d170fbbbbf428d16c1678d333c972bcb32b53a4acad34434df67a916819a260a7536146fb48c19e6ba1df72b1f7392b47d984d18a8cf554f51fa69acd3935d0334562a927eac992a58cf1ad5352ca34d9ae33d49898abc1855e4eafaac7b35c898d74fd3651bed0124e91b2da20aeab28c3f6029ca5696b3cd744d167ab1c4f69e9f99e3edaeaf9620fba7a2e68a8c7d886d70d7404fd91aa643a6c0bcd733d464b90e405568b2b30329e8ba9443c4c6b8f24bac44052b4d89189a729d1faa7a2f211013eeb6b313d98a5a7ea2681b258214f7dc052b324d1455133d444df753638639726b982fb4acfd45c52a7445a5668c54f51ea7eac55248d1525d431cc3062e6898e459ae8aaac3f4f591a5aa344c2275dafc0d5eb7 (by decide +kernel)))
(b 91
(k 9 8 8 6 7 26 0x1165edbd395757717c459a46335e468cc0448c1ad9291a43171eca5809014e8f996a32b30bf7cc4c57d5533e03030c924465c8cbd80c94449724897e3590348c514cba9a4697206951856617e9199c8b2454a1f2cb40c7556d04218d6909f22fcd753d4555cf94586ba2e7dc04f9598fd96881a2e509f6a7c04974b592344fb53c7da82fd3e6323f5013147540d56564cd4f4399666b91691bf66289b04819f6a084e5f713335f27aa5a19b015052d344c10a9b3602c94ad0360e32059c06a6abd6cc560d0333d4b3e4c14adfa0c98099ecd4e6463d5239fb1c23b0332d9240d2e32d03a28cbab881b35ea1f6649eac7305fa3f4613ec404f5599f6971b4d18c8b35097e89ac46698a5ca5660840daec13e4c7474b1245237ec5445df254c91a8a90a7b4f1495d68aa6a9e9e98b57292bac645ea92292cd3f4bd2c6625098a5cd0491a8343808fb48cf53347dc5d572ad136b81be82b7a4a6892335d9f019fabe8a8f93d5139c8ae9eaaaaaeb7a4267c04d14547eac5138e9014752d44d5f45606a31f6524fb8e91264a5681a46a088cb34ab3ed314acfd305f212f21464a12acc740dea47412ab332d9291bd4cf35d6268aa41f4d60a0bf6029c95a8a9ae628c2638ce4631e8668848e424aa7ab5c05173d480916fd455561f2ab334b1305078983f5153ed3d5744cf934455a326b9166b3354652ca5dbc4aa96509569e8abb7cfe06af113518a3526028399220289a8cb33251d02feaaa0a44b1304bd35d46599928e8eea5d259a292a33ec7dc752b35cc97e83256691bf47dbe507548fd44cc12f480952899f34941cfb19a60a152b8c8fd464c11faa135d4b2a43f5422d9f2b3398fd2fd1d41e2a1fb493ed153e5212f5135595aa7 (by decide +kernel))
(b 100
(k 9 9 8 6 6 27 0x4959ab145c31c85579a68ea2e9e88bd4c79a469090a26d17bda54ab92179a46a10abc5d66a79ae81a4aa534c45ea62ae69c5cf3508bf7aa9e971e652942af66c04fb0d3599728b8b329503026e2f49599724b8da8931d9a24881b34c73a8b326d162bacd34d4348d210b38ba4663afc69ae47f5089b35cf51ead3559173ed963cd5f35d8d1ad5e10e995153d245413ec242a5244f327aa61b48b3aa0250abd8a574ae92e36a0657c04a7bd5214d412f236695657996819f662d0c22ea0d4d5e7dcf562fd069bcc871b4bf22d237e99a2c48b8b9a23f50122c7b04541cd3669226399d852fc3f4cd69a1cf30cda493542404fd3cc2c4a17e8c2cb98e4893d533455e202cd9295a334fd13cd10cd80a86423f4cd2bd363349122c9b1bcf51eaab1ee3a8985fbf5f69ca9c555e6a9a4615658874d11550a17ecd35c9b3ed426594e4698a34cbf2b47d1b503264a75a4d110ec731463a0665a4727578c72c45798e589361f701244b124e4c9e9a6750d38ba467998aa11a66b9f65f936a72028b7ea7446a7a83a3a56a5a8b8b32bc474af4856648996c531ca133431523799367da9dfaa914a2959a1f6f345d4f1313362f255149d19a5d50a06334d348d4e558cd938ab2967a31d2735c29de73d578fb2ac9d484153a59f7496b59f2ad234854257c053d4b5fac10d73d4d32e4af2e260ac46985249ef35794950a9dfa0f32ad66659f66b942fd5495a0f357d1479abea796291bf53144ca94e90153cf534c9929d2566a5b19 (by decide +kernel))
(b 140
(k 9 7 5 6 5 21 0x4954f19a9f982b919a9b31cf51726697e49d66639ea7b0b36698e60853e8acd3ec995d54949d4233546cf1727aaac53d25344c791abc33d9a40d723357951867b3541264872e4852ad6619b23579eaa51826698e3d4af29523305569d166206c134cfb5ca624550150a5a0c17eb3d523f54d4c4bf63a267a81b5f2b799e20ae24c542295a74f49480b4433d4a7aa02991eaa94e8a7c05255051549d5ef32028a913405594c4af60b0e54a06638a7a75ea40d9a7e83f5012bde75b60d3f57c5733cf53354b2b1eaa2a826392357845d054f1d4a134cfb33de69585194f91ab292c059a13d3ce474f3ecadb065e9a34544ccd33d3a2bcd33ed553355215f450bf5797afd3ed3144d825d4d128cfb2e4378ae678f37da82fd3d54a06a81bce2a9aac47a87e99b6b494d144cf5ab8679965792ea999a5e942fda78fd43866aea28dfa4eb3e7e1033cca32cd9efd548b93ed7950487558cf284f596850d3ccd2ad418ab5c162cd809fabc9f67981f2d379a46852f4cd19aaccad721a65898e5ec042fd826999a91ab2b9508f389a6a2a5234c53f52535335ea05d48d7e939a6565429abcd5f54d5e3f4c1334fb31c751647a99caf0a13e48b1a4af5ca267a87ea84973383d5fb6b48f0a67bcd3559850bf45090a639365982ca859b010fd3ecc779a028999e66cac515137999aafaa6af1e69fa92f552857c04c12f4cf3ec7ea8419b019199e9d2a487454ab44daea70a17a95e83a0614f0124b23669f696a82689523362aad (by decide +kernel))
(b 150
(k 7 7 5 7 5 19 0x524bf4f4975c9f2fd19e6998e7ca06ae9f69d0a548dfa8184854afd40cfb24523555395c9e69a98ec50cf938fb1163d9364ea95356b9f2aaa72c150410748d3aab1ecd73ce067c98267b4414a9ca6a83b1da25cc4c14b639825f99b272e69268a7315 (by decide +kernel))
(b 82
(k 9 8 6 6 6 24 0x23aab3cc49ccb53df6a0bf5211fb230fd919f689a0665ac45052b0fe5f92358a85fa56922d3091c05217ea6a202fda0aaa0cb8b9e655bf44333cf523516a311d2fd42519161a6a128c8b4f5411432311691589af5d050bcc8532c794f54121d1748c9149cf57e924489ead1052cfb98a4ea140de62856528d036ba4658840e9a91bf5214f5451625f55cbf05f9af21a6ada31d0e22d2aa180b0460a3a659eb250f324abf809ea90890c04f5919253c9a63d4a333d0334d629d02c59731b491aa09224ca926093131cab3049135d2350c5463982304fd27e989313888aa1215e61fad344e56316428084051b494e84c54579a42aab1cd359996569eaf92568e82cafd1334c9110163901a092e245a66baf9ae27ec755c3f5f2d379829d1d3cd554868a569664ca4ed334451b04d73d62e1fa90c05450f58ba4ef31662ccce6889a60a9c8096268aaa92a7515202d710190a2aad91abc9e8489e6fb2468b7ea4a15ef3245f20f345a7a48bed9ea91e68e9ae90a922beb5ae2a7d153d0d667967552bc572ab2514659d04a70cb28491275218b895a0895928a153c8e025489532d353f4ad455f2cd (by decide +kernel))
(b 154
(k 7 10 6 5 6 20 0xfb45ca728434d4ea9ae6af9967dcacd71fc6995aaa966f53146ba2ab1494a4aba7aa4a7da2614255a96c3a4a7d98a79b4e563355aaabe4539f28a963390a1538fd58a4a8a869dad07334fd575257cabc5257945d452bde6af83cd7262b4d5548d5d7ca4a6bb0469a26819e65551350df2ae9fa6bc844e58e5faaa659ea79a2ed1 (by decide +kernel))
(b 96
(k 8 8 6 6 5 20 0xa3aca2eb590ea15553d174a5aae5fb069fada9e92f6927b4514b566925ea46fd2023f555a4a827dab291890bf4cf234319bca2c8c3cd23a6d654213d564ba37b4d23838a1242acbcd3d59879ab2a18aae50328a156bf3151a48d59508a13e4fd79845ab2a2cf6aa262a18a95933cd34f481aae5fc05555cc9c809f2239013cd7ea082cd558ba4a4a94e22c057a203494955550d4181a2a2fca79585396259b4c90c8d034286117f032cc8b9a691a8c90bcc14f01a5a825990191bf542cd10179883c8c79a9c3f62e83a02c52c4acc557e246fd41d594058e29e22a0668c8c202b340e46f3247552471554e4eaf17a698ea3dc4c66a2e91a4e57eca3357a6392757a0644ccd2bd237cce437aa65e87e962509dd252f515aca26818494cf25d46a12c53d29c4fd4fa6a4a3594e4babcbd27eb340c27546b4c9e46d7 (by decide +kernel))
(b 102
(k 9 8 7 7 6 26 0x50966aac04f928ab9c5cad45433cae1e9e72540cf550429c892b4ee4b9fa598a715cfd428a491253c04994e5252b59e79a2aa0a067a9bc1f25ccc52b476aa9f8cf4fc79cc4a2c96960a392917011e4b944d2b3da822033119e4047cd256553cc79884897b019e8b33cd3a81d553f0fd3cd9ea68b39ea7e1e70144e6281d2c43d04debf1fa4ca068a9e61165545f2b5272e4de52c963c97b012aaf35fd6412e5fa7e2e4bfa7a8d0731c790b37aa6c81a54d380a2a05fa4602a34e95e1ecc72cccf4e444af4af538bf2ccaf41cc79289e8bda795eb6c05154e545a087ca2a819ed5a17a3c98f016b8b90b916e0267a8cb30912e453a56020915ec059e9b0bd80b1c28cb337b2c091a4a8cc780a74d798829d0a578f7010449223d98ebd1e602243177a9ae57a5ccb40d155884c5e6aabe4b13f53933cd74c8b140d153f53935ccf548819ae63c04809fabd15f2be02951474914f5760281c842560256a87072a412ab335d9380a0e6989aa71ea992ba8b89192946cf4554323 (by decide +kernel))
(b 87
(k 7 9 5 6 6 15 0x2029924283c0c80b1c7caa51529c9ea86bca82fd24e6392b4860e18e31e732380a2648d3d50d2b35dfa8a901454fd7caac27afd4e515698a2932f9101a7aaca0bf51535e47171fa899668a8929ead33f5f21d4c61fa24e6b95f06b79eb3f45ca71eb5b13d7ea0254d3e464f54b4ad1d2976b56d555e5251fb4f44d15acbcc7987eae4ba7ca8287 (by decide +kernel))
(k 9 8 6 6 5 25 0x3d57e62a6465a84604cb33c2f25d7e91093afd223da7426c9763d5940d7e6b99e951232848b5f96667a9c3ed4950ab267932bd0a140d7e6597a438a14fcc52ade68e9aeb92467998a2f94e439236599e7aac4f922e6797a588aa850ae60256b3cab3ccf54951d2c522818abaca5ea7eb94c53d21c79bd5037e8f98a82fbf4216022e4bd3eccf7ea444057a9b0b97ea1c405153f569165724d93a569f6f31f292abe569665ebd43d603030215f2b92f4f52b4b148d54de07da859e55a06929964ec043a9f6678be58972fd456b240cb14c4a7c5d5b33c0eaa77a9425c8f22fa828bc055591b4c344b157dea2265f9e642aac8d22c7b1567dabe3d99ea340cbd2c51d48879c4e2a7e9013f50e6b87dbf4a7575134542c5fa5f9f646a268a9f2f333c67a6c206ab33e025e9628ea2a9157ca596667a1cd12e868bd51d33c7999e34cfb8ea443c91afd456b214f80a6d1535e46c718a245727c8b5c05ea1727a92a569669ec054e52cf9a08508f2b958a4a8ea268a927122b29969399e42c05033d55f4751563ce4315432accb7a99eafa828e8819d45f3e45d504c505dd3301a7a8aa0c8c41eb6c199e3d54289d641232cd6b21cf37ac05133a9627c8475727e9665d52422a93232c542a76988707abe6268ea7e43bcccf1ea5f90e89d6523639236bc84698cf57cf30a750dad2b48d3d7ea821e4952cca59e68a97414655c4d224db1cfd1467a92a7ec8df213648a467abf56235da234cfd33d131eaf90d33f4f991b2c3f646aca92819a267a8642a9 (by decide +kernel)))))))))))))
(b 83
(b 87
(k 9 8 7 6 5 22 0x284bf57cf949c4057eff2c4f65aa8c6489528c91982bf26cd743521182a09363d9f246ce602485133d4abafc0f6755fbf4ff9e829a7ec85359ed5d273fd2ef30af9017fafc9d3d96a6b84b09aa56992153d5f9ae9293a7b16a899fa86851d2dae27a2de61ecf344d0d08d2fcfa5b3353607babafd2f15064c34f32d4ff04533646fd4467a6383cd39a0c65111e688ad51d8a8f944c79d2d1141d4257caf992fd52cc131c11a7b22c9fa8c6b8ca0ea1a7aff1fe46bcc469faa598a9580866cf4c5214274041752d2eb3097254f92fcc728d5780a6a52852d5c514967a1f34f8a82bc064ed324604bc06aa62a1b3d4d5153e4809f32b1029aa1a64a468ece480c4428ccd80992889624ac9c9e96da64584553da289650a4e4a98a9aa1a8eb4cd709ea6e4692a8a7ca6aa30f969ce44e4d780c848b799fe2026496a12a51bcd172326a2648d3197a5b0c6a5a024298279a5c8e85e339324f4b6404d6d359c5c16a324f91e9421b60c3f54c2034b54d354ad25a2ade9392da660a26459270f93d47c9ce9e93b4cfd2fde653cf624e8b9f2d34455f54cff5188ab4cb687 (by decide +kernel))
(b 105
(b 146
(k 6 6 5 4 4 12 0x509829ca42aba9af948c9ca8a9fa42564c71ceaeb29f29187998d3f4851d7ac0448cf37acf43cdf280a4715 (by decide +kernel))
(b 138
(k 7 7 6 7 8 18 0x1d4f92bf132c5314051d2629393149d4a0ba62aea7e9139788d5f8b940be531958f92e672918b55cd2708c9ce9259ae644df23f912a54f891a82b9d3d274359d6053145e022e63aa1095a852f4e467a2e9b98a4e22e67cc54a8e9019195a4aeb61365fa3a54d7d2f1d5273e53e0b92c4a1988ea7cab293a1ca5558b93f55b1d51d4be7b112029aa1a528734fa3acd (by decide +kernel))
(b 158
(k 8 8 5 5 4 20 0x1e6f529219a59d26463d5575a69a5ca570114f4fdeaa6c849183352786c5d23a4ce491a929cb2421b23a4a62bcc6424293ae4cd86ab452632989fa91864cc5eb2f0808eecd49e9264a4341107325eaa487aa2f31464774859b3513986a327ac4c809ea2159aa2a72b49931d2028c9e68e992fb1394359e64ade31aa68ea46abae27a95680a2e16b873ec678ce31a56a9a1a7aa472f27d17c98fb4acb93d49b60c1c4b997aae809666093a09c92df71343b06909facf54d231136790eab1ea91ade9f45ceb11 (by decide +kernel))
(b 139
(k 6 8 6 6 5 15 0x14266cc4ad08598d25730cd318424da56b59437d19ac93f498c8d4b15713a56a9327a2a567ec443248150afaa6a472124e88972b9a4739 (by decide +kernel))
(k 9 8 8 6 5 23 0x37902898b92452f43542f903e69e6b9899e8ca42a2898c04cf2627a98ac12a49d2d4a494a7cc8480d1527a6bcc43662678de4850d574b949cf9334b514f285324499afd8087a99f013267f23089a5f495cd277c8a7a42a5a5e93acb4d799921eb212c4cd5dd3f564b549e4739050ae52779d043f50d55c89a4e86a84ad67cd44359e7dae67a89b334730913359e4ca841464650bd44ea0467a467ac9e0264c7489a7e8e848be4a546480c8d42141a7ce53549cfb26d1d79dbc3ccfd1e6868a9cacfd3cd0db2be59e1e7314743d49d3069206f22bd54998837d2683238082069248be41634f52d4180a6af30fd7d1eb23476723e55f4d52f56c679ea9b080c9cbf679ea5b2623360262a4e7347412df3132b8a6a46f315cf949ccd8c94a8511210aa118c44cee93a25212cd724e8b2c4d27275222e47539886a854a162899dc9c95a8092d231cca54dc4424572202c7324b13152a1ea50cc5394fd4513f91a9a67be47abcd41908a6b3cc95062648442a1ac5097186425890b018e83b8c74853639b3d0154e22274b530519294f53e41bdf3133ce4eab1ea0f5799729ca26889fd2704cfb4ad3f978b625679be52f257113352707524622a69e68cce4a7c3495aa686a7279ade0388696e4f5b678a149c5d1bc85123113f4272a0a564dd3527a7bce02444f329e1ea86c9c7ad7e222e4f57ca430155860a84f544d2129e93b3e0e871354ad0126d9e7d957324f9514fd978f9284c57993544ccd54d2f7a83d58398a83011ea52a5ec0dde4655c516eeabb3d010f9989ea9b0cf899eaa98883755c9b3cccd0509cc6198a563259a59a8b018e867a02f92029cc3433e031d1234760289bd4334b67dacc294914054b67a46a9a8311101489e662a3a7aaae4e9f (by decide +kernel))))))
(b 89
(b 136
(k 8 7 6 5 5 18 0x3047f8c9609463f5317a91b0133c3054246992559ae6798e52c8c63c842e4d75190e558a12ad8e31d1a296a12360297c542257263897bf4ff3e4c78aa1a15660a1c8531e0264ad422c611d4855a962628809ae5aa2c9f246a0ada7ea6a3265e8094749314fb60a3b3d08b06d6a55a6258ab621cab2c495214173393f6933d6098f190609f4c71cdf6529f2aa8a6a7a46305ea3050131ca518ef58ca749e8559fe42962752e4d7608ab639014e8d715e2a4bcc556d3d8e85cb04c735c5e3fcd7518b933a5c7aa7a8b9ae43864cf5231b55f25cc56098ea9 (by decide +kernel))
(b 140
(k 9 8 7 6 7 26 0x4fd9a3364ea5c049f043c05127c9e64fad48d2ac60946a496a334b144a0e2e8863368a559f219a7cc04fd0a3669832319a7ca26a5ad4f34e5318a99ea127aaf96a989f224e9e96a9095f143492c581919277c96e46c059a1f30160a1450a7a0a128ab2cd2acb53f4a58099e7ca74678b56b8469c9923e5470d0ca7e9fe469f2588ff1e691d24f91827e97240a1a7cc555b33cab41d428b10d405826494a4c513485f29fa4b5709fb34d780a1aa7956798ae335fe7c8cd1d4f92028a9f34955c809aeab429233ccfd3e5450de7f932409f31550a5c3cd4292a7aaa99a9c9925899ea90a4a4e4bb235317a50a432380aae7c9a40d79fc8cf33f443809f289a624550155a421af1533d250f38aaa64e4c6b6a28c14859249ccd1f749266723ce1a3fcd74fd390de559ae33521a4aaf0142b1c35de643a72649f2899ff3511a4c4f328d694e45ccae4caf2b29470133d429e8cd147012048b33c8dab8669fb3d284284856049f5659a3ed83013e521a49152f48133ccd2353d19efb2953a1e69ca853d3eccf548fb1045b33cbd4f46d11667d5c9e90e7da4e4854a899f3495a992334b12e48117266c54b50669fefb19b4135e02404d73ce2a7caf419b0135e4eb1a9e7f9e635a146bd5d2e14251a9242963013e4b54855b324d233c5e6027c90133d4fd095d494355f2028aa641b49922de69c86f2d52780abe8563cbc4e65e64a8a799f2a695619b5328c8d0ab6098f39516f24e64a1467ee5e92324cd5152ef5 (by decide +kernel))
(k 9 9 6 5 5 24 0x1ea929fa97a1a90a0ec91fa809313f55d64cf42269e9fa8397b4155c547a8d280b144351d5046149512116a5cc4ff7a8a5a63173fe7a12116d594e54947489508db014f5953e480a2a8d91b34668cd839132c4cd1ad078a8f33e4a557c16266a250750a9e4698b23429253f55f7ab1c12f98a268e9fe7eb25217aa2a7c98aa9066a86029e9fa4692f335f24c9522a47aa86429d18e0c71d4b7449f3012a54f56d4262982a319a182cd93a9e334465898e6b90d05ec9e02fd5e4c131d5f2d85b3586b97a7a9830156d3d3f5fe0632c4953f59a4093a60c062e7983a96d1633466c74f343521272549fe7eaf73d31592404fd079cf50160bd4bd55a5c28642142cd1ce0255a2a7eb3c3cd175090a979fe22e7fb34c78085ec04c19e93d83821e92929561125cc5e7b014d5312a507a582f4d7449827e9025cc048abe4c70bd809f2a4cbc66a9e9ea0f0d9187ea03493e44060e32a864264ad4335f20ae4c8cda483eb352f27cb105966963252ac87b98cdcbc04f944c185a4a4a5a9fecbb34b921e027caf493a26a4ab64c72eb99fe1fa52c0515398cd435972f5f2854490121d4158d1d05ab3602bd3fca99e8cd1746121d92fb (by decide +kernel))))
(b 81
(b 91
(k 8 7 6 5 4 20 0x1eb5b494cd4f47cd8c1cccd3e6624fe42429728ba1a262cda0a7a92c044f5ae66a027c8da3357eafad49eac64c4b94f6028b901468cf50901928b92345cc0539284d7908a13795229292c04fd5a9017c898aaab513cb9314a13d48d3f55f1b55b86c8c285fa3f43f46fb98d7012e5131833d4369236ab67a9f2524a15fabf1925e8ba968695227880cbdfa50d9a5e8daafbec1aefb88a1a5e9fe89a5e379f25fa32af89196cbf284871bd0d48848e225ed8d5f4fd71525137e99a35d31524bd42c543ecf636a8254891679015a850c051733c773d5120b51dc7b0f692a092a5ec042c491a49125497b0d4559b1d (by decide +kernel))
(b 139
(k 7 8 7 6 4 18 0x16d9e224b95f8bf2845098e4633d2e155a4afcb546c044d0cf35cb51de02ada2a5eabea09a2c10c1939124b8bd678c6409ae68bf4264810fccd314ff5f8853059e102bfababea0c841bc81314cf2b57ef91014544d378404c6a16bbec80a7a7c9727a9425ea827f98a369f6af87fb3cd73edfb110cd7d91a629ea87 (by decide +kernel))
(k 9 8 7 7 6 25 0x30455d4fa6a3a3e66a92bcc50982a59028987ec055b19f3523481203451826f1ea7ecf5e72f0536aa92b06029a9fa9e8990dd8eff07353c7b4fc8180a2662879cbdfe9a90186880bccff4343ce5e98ae696a08c19ec841fab979a029295a688334b91a8fe27a848554cc13468315122468cf19f0150582638bcc062a4ea4256c440cd305624c972bd3d44893677344669ea6099e5eafc488bd609ea1131d66a848d809521314757e6399aa0aca4c573011333d7e91d5dd27ad8234bf5eaf26b98231ccd304bd50837afcd73053b018a901305273151533cbd3d43ccd7608cd0cd304b63bd260231cd733e4297234489eaa1868cd49c773141369950ccd60e02ad98a79b1df235c609fa474bf4d8a16b97acf88c8c3cca118e7ec444dbe59e7a831cfaa14c47326d0d182d74e62a2857228298c553d61cc131cf55f8810cd5c98297234cf0cd6b98eb11f2469a24e982bd282b1a8a93a9e3fcd6a10bda84bf608928a8c1929f24293a1d4a149497bd4f9274cf9093646a66024f5014555b190fe4e93633cd71625ec051d2028b20542284b91425897244a7afd3e50a3b8459feafa2635dfacf23622b51e67fa4e9f96ac387f8f71514b505393347b7fc040a12f469334c64bc04ad7fcfc50a447fabe8ea6d8e09fd249958d434951d7fa4f016b87e9d48b284892027e952669f27b2d50a0a5b1cbf8ab06469626297aff2d55b8887b3ccbd9e831bcccd9781ae463d95a8ec9c56a1a989fa8e8ba962a5846208caa095b3f4757f246474fdb19234e88f2780b1cdefb2025680d37314c8daaaf28893701434fd3ccad8c88c8b526602a7962a105acfc4f2d9f711234f56b98a87 (by decide +kernel))))
(b 91
(k 7 7 5 6 5 18 0x2d4b95eb348ac4cf509e9727f9ae8090b111dd573d5826682341d1d2ae264052b0c6fb62889a148985598e22c13362a8b157b18b909ba99634fe4692a56bf0a560d2b88aee5aa1c5d1f27aa62959924f683211f27ea02406be36a0f17609cca9 (by decide +kernel))
(b 84
(k 6 7 6 6 5 14 0xcf8ca8250a466287cb3ca1214c51fd82639eaf33253d149679927c98e5e8cd0cf39962bd44cc74d8c13f4b14650a16a7e9ce7afb19e091bf59e33c7b4d9fea99cdf711 (by decide +kernel))
(b 77
(k 8 9 6 6 5 22 0x7fbcc68992d73e40fab53f47f6b9f2203492646d57cf97aa824286ba5d164048b648f93fcee4f42c93eabc4485111989f25f90acf558a9d24570d75ebccab20225ca54fc6f514ff679568a9cc7f2fc0f6559ff114c47739e4cf921435e5e588d788a965fa2df619e3ba427c9fe8a9cc8b92b040c69ca4b013e55b454fb91b1c1af234f4b521d7a4587c8609bd1248d724ca6abd39b3422d0a5e83e57aff638ee3ed6552cab44485679eb13 (by decide +kernel))
(b 102
(k 5 6 5 4 5 12 0x8ba46cf258f66b9ccb1454c718c8b9fe33e4639a26a1 (by decide +kernel))
(b 125
(k 8 8 7 6 5 17 0x24ec119c244891b477608a9c4c8aab6a198a5297e89c9d5f63893b1c872d4feab063ad5428885a9ce5e279ae19e62c44b1202c74a87fa22c73062a4382e4ffa48ee36b04c54d57e0c78a97ea14462612427d7ec125418eb14bd42438e6f30ff8ac4d0a8b11664862c4ca558c411ae899e697d25829297b3d1825e888972b135d3f25556509f29797e1626b98a2bb046b9e6a4bf5152e46b2fc6b96c8545a5c89a7a809226b8305f313508c758e227997a4b90e4a8bf25487294c744cd72e6f3458cf3e5112ac6b31cf69d (by decide +kernel))
(k 9 9 6 6 5 20 0x54e029a89a7344c4f55d134e6406be2bc4523088a45390855fa2c97405722227cafe4e5096289b3c80a426785fa94d7202a19aea12f646404d712380a54bf484f544e22c70d7589727e8b11aefd1ae35aa70d080b1d625c98245a1473889f22467cb3d019090eb507ab14192b5589fa52a425f9eb0163a7b1d0c75090a31d5f2e4853f4b5a08b918e58a84ad4e4bd35e4631d132e63a18252afcb12e448d7e9ea8263bf4f92a68735d6b88c546b9629183f5014f69236a0eaf8f52691543541494f50ca42733152324a7c888ae516508b629691ae64258b3d8317080a2b855053d13489608f544cd7122a096aa28f59ca430117e2e9ae218a12450d2c4bf57cd71563880cc535434f945513091295218085f962a12f62ac73f84a90ea1314772ac256a0962a13d495d5c309ac284ab57c6da59aea0c643fcd7509eb3980b1c8d03d4747380ad431cd70a563aae029e91a24655a94b93fd1321d6a0ba3590268a7a5c91a43c048e7c93a8527a67a4662abe55dbc31c8eaf9564399e18f1991912589234e8405825c90e55ad4c72329cc4cf918e9d42c55160f54d4a5abafccf1428b1236497e7f10145455ab8a13fcf93f83e679bc772f44490e89aac7aa2a3d57e469f29099267b1cf620286abe909f2c74f4529ae06b3ed258233d4b5ac6d2ad774745757dfa8b91d35cf5869fe214572ad238aa2c8099e55832696aba8257d163a9f3014558e7b1155bcf5285fe9eafd2ef3 (by decide +kernel)))))))))))
(b 158
(b 122
(k 9 8 7 6 5 26 0x57bf4c5040c3380a1aa326d11608be659162647ed3d031fd66202c12a4c5202cb8b88b93e1eb04a79fed732d3a3f4cb20668b14b157a5c90a029c91740cc57e9035747f26c8eaa5666baac306032506b4bd4f254a335d3f6087eaac8d40d5e40cab2358a344af40d622cd52b7080a9f715f5074d62e62aca81aa6a6a3a978c9da48ba4ab3045e42ab2cc7b27cf360ac490b1440d3e3d9e6971498b901938c14ba7452582b791845d8228d8b212e43ab2652afa2d679b04af599ff01a59354851d316220fdaac0549576b224688b0501234fd202b95a460a03255668a2029901e66b15d8a5899532bcb054598afc91a7e598408fe59c8d574ae02a48628b3c48e2b8a931154912167494c4af495133cc2baa4995574c52b8ba9e9283cdfa594c92a45e8a97c05829cb24192b335c9998972579963ca924e4b92bc659668ba926ba5ca4afc9189726de6c92b72f80b34908ab3fcb34bcbf3cc48e42755f53248cf32751d304891fe93966c38ff3aafa90a3a99247256760288b4c2468b8b6c1515212b26b808fa07ea06b980c8d6e97a6a8e828c9b60957016b858cab35e47214758a0af91c85960d791a3b2154860a8b0164862afb23868cb474d74042fd8a808f246a922acbf4047935d82a38882469980d550d4bd11495a648cd135d2f11191a5ea69e68e992c59c82bcd75249791a5e799930132cd366cdc2fca32ae469ca5e3f4a92bcb744cab45da246992699727fa432d (by decide +kernel))
(b 136
(b 105
(k 7 7 6 5 4 18 0x1170fba9a5e6283de5c575984e4ea24c5c8767bfc8b95219f5554d4b4d973310a28ff172aea6b283fd4d2f29662cc43318ab92b726a50a9bfd0148e2eaf0cf97cac3edfe5c95e5aa8b5b263592027e98a7dcdc5ac4c4e5f65044b16a9b282af5ae6f1d0af4dd0e919fe25d134ddf73f0b51f5fe62a3a3fccfad8adaf48bb3d6f0c13ae0d01bb95b304cf4b52b2bd01ae9554de7e4ad1d4066357 (by decide +kernel))
(b 142
(k 5 8 5 4 4 12 0x2e4b167d3c53d9ed75bc67adcff55c8ad04af0a32dd2f4fcb35a9564b89f4daaea9 (by decide +kernel))
(b 87
(k 7 8 5 5 5 16 0xab40cbf3445f95759156974e4a91facb3242ae4643aeeb5a2e304ab5199645cd752ac417b0345cfd6ba56a2ad7013fc2e98a4b9455e4b135c7f55828ccb91ad64b956d752d455a9fe3fd7e3fe5b15010ac97ec5cbd6295222ed73fe023fd16b316a68862a5d3728d131ecb545468a2f23465017e9669d (by decide +kernel))
(k 9 8 6 7 5 27 0xb148cff1847f95659c0c5992340ccf4d94a2469b9f8cf2ad57326264bb048c97235d3117268b3cb11625744c35e9ea28d72e49f29535679628984fb5c97515572bc0d6b7517248475558ca2c97e45cb921c98a268b2acbf11698a432b2cc43a2e90a46a2a633960992c51720cf6b91a43956a2a625f966c5609fe5ac5467aae9b8cf6457f504b7464bf609fab895a3168a588972f48d3149f2443ed03435829b24616b609726291aa332cb340e6eabaa7631836d1233ed9e6291a112c14dd643f5825aa6b19136a989740c1e51944a422ca8cc560966b11595a98aab6b859cbc3ecbf40e5e9fadd6f52c95d5e2614f8bb5d450d760b146b972b148c5ca464fa8a448ce48b3c7ea8a56c654a22e5592ea2b05921facf159b1c8d5345d6d5d42cdfb2f0a7ac6cf2cd17234bd609573914f4fe46b59fa64a835d809ff4911911958c0d155aab2a498a609572c4d1898a4b04ff314cb64a7468ad68ba465e95a4d9828986bc0ccb5dc5345d1326cbdba83edae89b0481a6e17a8a7fa154ba482ad167ed3cd13ec19efd7d8fb4b5414c4d148cc142b5c19e972adfacb3fc6bb258a1ae55c0d3748c97157315d4559ae81b1435df645867ce4973048b2ae06a29ff49588629fec940c6b5c4cf35c6b99f172d462ab5661126291ad733c989fe2ba4646a2c4ddae4b962ab1727107da068b6bcac5c98abea5a2e91a911fe3fdfacb1622b95633cb52ac91566c6b88e235c892ad9695a941ff496b855962d74c4cb689729b0d73fe92988e262acca4ab62a314ff40d554e4c144cb32b48d3253aa9 (by decide +kernel)))))
(b 142
(k 8 8 6 5 5 20 0x5bda4d74842e4352ded35550c49eb2abaaa90acc3eefa2d4fb55d81496b2aa8bf555722e45adacbf2947940e82206abb0f5517f6b5ccbdbab347d8cd55d55244953c8bd40d329099632d535b4bd40d1519e4a9323a8f290acd72d324e17eb50b74d8b29156caba4966ab903aa996564d2688aab4d375ca874504bbfd7281ab25b90391a826893209b276469b94a4b9a2b5264ab6b835ae47f49517598cda1abc2d69257b061969f1ac66a5c9099a9d2549969b2458d4f91a826999ac0881ad4790fc97206a4962336822fd6eb99082e57acd988a08b166c85694c92126490ac490b3d8165866a42b9524ad116bf19ab716acb26481d0434c8b1a4a32ac8532cb790ab29aac52225ea7c0ca4b34cb265f6648cd3cd17265411215d4c966aa6b15798a0af58cdcc540cfb9c92125469b3d69214bd31491ad7031fcfb225530d (by decide +kernel))
(b 151
(k 8 8 8 5 5 23 0x60a8c3053205a982a37dd6c5748c13651d956a58a16925cc051502960286a26fb609725a9013f435e03655f53544d0a405393ee068a90128eae9884db5ccd44e32cf1e651814727acc060619a679e64d9ff010cd8095a3fc35793269219b013053133cb144d172bafc465462026795e06202d71cc334c15150d64d4180901648e68540d2b051db5ae7fa0686ce692b706b4c99e9b9921ff0144ccfa487da82799830181acc4e4fd58a62aaa564ea0664a2ad32620fb9c97ec186992c5049335827d9725f8c1506925ba06ba835d82992e56908d465815653659a8226cb3565823fd260262af433cc5244a5594b91fd1332582a08d744d2717281b457548ca0b15fb2d1275898a8b99ac1ac66b99e818a7c9d572dcab897065a4a8c7da44b155d55506b65cb3602cb (by decide +kernel))
(b 154
(k 6 8 5 5 5 14 0x242b534d413445c9a22b93eac9aecb162af305651577fa6e6ba264ec0c3cd9e7fd2491b243057d8aaea578cf669f63cc66aeab498abd3f45cb2e6222eaf315930d (by decide +kernel))
(b 134
(k 9 8 8 5 5 28 0xc14f9224b9565b97f034c4cb2322e54d46515a7a7f752f4a7a6e048d3d2724966d719eb90a36badd82091a7a6f976059a07b6b972c1334915e54a0b58097290956d79f94124552122ad982cd32da74917a819270a0a14cf5ca962b8de4d94a48c0d312f4cb80893ad4c18a98d8c860c0519203534c4894fa650719a5c8a31464dad4952cc2e692976b8b1c65010b3819966996f492e575293534f8fd48522065d24b980c9cd7558c14851546466a7cb93f5322fcb383921aa8bed25414647741d7a58cd734cbd5752130662b11a63b9525ea5a33cb4ab3274b56aad069c9cd765b24609a6bbaaac492366abab597235ccd34c3356e609a68554c33527a4932bd2e69eab84058299684cb2e50798898ad5920bd5aa4f492e460aaf311a6c9588d332c9919e4b532c1102b90cd2026b91659b069f49182a9028daf015c4ad2cca92e491a4a62b706bad69e98ac4c99cc5c06a598d23a99a9fd3c4f6b87ea82668fd5cc066e1aeb133d4d90a5a64835e9f4940e7235c485ae53d5d1de46bcd252d528d72b4b32e480af4bf55d2d3262e1392e59abd325213f52d17a80a4667962c14fe62f30fd3064e0b359524c1182d7334f3169bec5c3f4c14ca2ebe9165a99b4f91848ed2baa434fa69235a6820c13599a65a07235b860d5b6ba0e668ae99ad74f90153d6f23149506031707e9a666d74aed24bd45e47275892345c79932608a449cd791aac2fd63af2467f0cb91a2e60a441a62e79a9491ade2a1aeab45ea61173fd3d271ad015655b2de7253c995e4d73ce32af0458ab2fc91204b334e5a5bb04c92f6627d8a7a631756672818fd2fcaf2b4c934e42c5064956d7ab8d7485414c69b13 (by decide +kernel))
(b 126
(k 9 9 6 7 6 27 0xff35e434d34c02fec659a66022cd192a6cac1c9e46127baa46f344cffa69233ec4069b751fe548ff6891289a653a48d6e8a880d3c9d2c4915657983c0c2e45c9215293723808cd41d3e4892309767957213ed15549231ccb353480b4d4535ca9648ff2e5a241eb2cb22eb892345d712468132cb72b82c90a4d8f65f956b194f5bc8cd75acd6247191215dc592a55d4fe4689d548097f43564aabcd62093c8cf3aa9670135cff3f9233cd432ccd71015f96eb14a94f4fd1545c5954d44d632169891a427fac49396ea2c04a911758a553a101aac8c91a4e7fd357112780af2a1d647f35da2af24627ad62a465e2565345fe6b87d34626c51015362eb29927f98a534f34056390d241674f5e4d1162af3ee328bd4c5a4a5809012025890ab3345e60b358c65fe2cc80b2d0704897ea5c9e035d2027f99660a5459a2aa9057c9d96d10b157aca218aec195681a0eb791820719344a3264fa52952ff50ccd24642057b249928ca935cd17f857b24a93449991c852762d0459af22e6aa35cb9335e66285056d52d5da7a8a850d73ec7760563515278098af3a4864c1cc5455175659620341274c5486ae404b1167272dd793158314d80b3462aad4510135cb35769ea2c5d5f37242315ff2b12390aa6ac88b9fea521413341595fe89c84d122e7f992b7282fb2e58a8ccb47f9a25c9525596e83aa610744c04a9484d12024fae44497295bfd9615b54eb32396825e5b232fcd350458cf391b058b31 (by decide +kernel))
(b 160
(k 7 11 5 5 5 18 0x2061ae925797b231dc938b9526dea35ed574c40d7234c4822ba4469a4e66866a6e939474948aae3fd2755c7f40cfb2445245766a4a5cb5c5ecc72e1a6bd40cffb58b528d032fcab34d5e2bd031fd4a68c549387fad532688f298848cd35a99b27ac8cd6483354b91a2b2756d57a491515b34d4b2acb750d6a3f9228aa0668c8d5e2ccfb2dd1535d5b5ad179bd7435cff5aab25ca6257da52b (by decide +kernel))
(k 9 8 6 7 5 23 0x9b6b99e559a65f893a9eb6ad4d3ba89b8382ecfd3741cb952cab598a32bb553ec5197e951724895656ad45cb4c6bacc0d6c16ba6ca516a5b4cc8c5ce2eac83053620b5ca334d17535154c4b93fd3240c34e73233ec5a869c5d23b9d5515ba8d35348bdd4b740cb5566d248c992e54d335594660ebd0578b97a41d725f9238c88ca422bc8f06a6ab245c45d07c0cc4ad883bfd1715cba45c864caf655acca9ab22cd924b92225cb34c973556992727ccd1bcb760e06146d749cfb679a2cb0b4a438954e2e8c9212f4d14948ba9e3a9a2cb455694ae9a81ab29bd5c66922b594aa99567984ad232f62ecd4d893bfc1bcbd2c62ec3b359629e48e7295b356e48d635366e68a06051a74adb35034853791df56302f69e9ba2f2360d34b1aae29a4bbcc4e45a941474f4dd5b32d7d91ae2b702d59b397996e3cedac0ac681dac6094f574fb4fccf0cd4daf49927ca7adc53d6acb0b590a956d91d9465b2407325df651a334f66ac681d4c909925eaaeff2adae05ec5eb6ababa81c9ca6a2eab8baff19a16abd16a7da8c9f2664ea5956b6a9b6506bb04cd536476315b5a4735764eb6ac6a6aaecb5143fe2e9caaea2d4c28cb51ccb10d6c922d9a4ca95660b74dd9a6893f0795aa9e9f9935d4dc9ba7f81264b1a6e64b45ae19ab53055b599a652c8d2b51553acd2448d6a574b553e720d6b92541ad72bf246cb66923818cd15c6b608cd40d6ea289c99b23ac8f31fc990f36099a3fa6ccb242b5aaa4ea6f170cd2e47f27477256468ca3415c7f22c4752cb979b2432cf391a5cab6b8519335b2148bab260a9a909ac9d1274953f91ded660d665947951dc51a42be9562ce2ec140e86af (by decide +kernel))))))))))
(b 183
(b 121
(k 9 9 7 6 6 22 0x3e47ccd43e56a7da4aa7a1a52cd749d575766a21b2152d4f1f519242604911f5fb653ee6ecf05fcd5827eb14c90972a47548dfa3f58ad13d47ea1a81a326085f9a6f5aa892d3696486ca488fd35ccd2147e99a9d574913057a0b5266aa68c76ae157aeae27aa4a60d654b4669e47460a9a5fb348e982a69a28553c8ebd4205698ea2e2eaf54b2b3273e5030d17ec6693011a6559ae90aca5552552d195e9825a48ed3d1949e921171d46499ab9ea122d33d4b95f9013f42fe024295b5511d80d2412f1d5ea92fb15d80ae2a4d3d4b6798a6894d2d4fd48606b124e9aa4a33466a4ebd2146697f8721d25285f23f87e99235214af11961d4993dd52526e4deba92ad25a5ae55c93b4cbf4dc2f7175d24f49066c9e2ab4ab6d75546a0d6cd15d5266e93b4c9bafc93ad2d757f0f595b47eb449ba4a49d37494ea4debe55d5f8324a4babeab9a27f9fb4b808455a6649834f2b4d12fc246fd80e0c7ed2c8add52d5958b410cf8081af49495738097289484afa5850502d72cd593fe9e93891a9aa0c066e33e5a6488140405ca06974f8ac5ca5a3341325350bd2be032344ca5a42ff49d822e70145417b013e4b54095e5c9934f149a5a4aff47527698a589bc8cff669a6baab293a930144eca575250ffa6d3cd17a9273d4f9224c9101acabe58a4693a269aa2ec162ce46b85999ec1c9c2d55966ce453e734b496022d5414964216692c9c9b2ae062d4c53ecab688d748d27649f25f856abc3ee0249e9264a5da64e525295212fcc91f23f5733354980d04a0bfc8acd480c0d0e23aacaba60a72598a4c7642438334b24babb1d21d7ea7a97019b921494cd53cd122c90accc113725da6939af397a8a0ce52133d4b1ea62a9e4399eb9cdeb73f (by decide +kernel))
(b 139
(k 9 8 6 7 5 21 0x519a691cdc28ea6abad6489f63d50d5266f8149d251467d8a39b9233ed664dd6b392929389cc04817c9013ed82146a12d4fb2469b57d227eaae48cfb32cd326cc121c4b9b8a12d4d329265a9f0155e631512251aaaa6a468e84064656a8c9d33e4aa458d7c9ea64880ce44e6034f699fa44466ce414749938fe98aba889fa406724064668a0f15a0880ce55b506be1014559ab315f50662d354eaf7510166a9e03062b493450d7ca23633265aaa98b22296ae6b4adb4f0436d6d3a7ac62d56655a47019c9010aad26d664b355b5b54d9b8247419c9930192973304cb524fd16b506924dee665c552d25b5b25aa0aad536b92d405eb4b13748c919426b33d46648f5524c935d4b15c7f33d82122a37e966ab857e92fd3e4f515548a969696737123324b555e03313fc32d237e9f27fd06b721111a5a4eaea9aaba0e59a729186bd2ccd0c9b44b9335fa86b3cc541cf5adcd410766ad35552cf52d2d729267c866e4dd4b49682aea4e26292b4d4bab8cd0b6a8cd3a4a6a88d2d235051d0d340693311aecb5752714b4ed5e2b83 (by decide +kernel))
(b 154
(k 8 8 5 7 5 21 0x13f4dd3126266a5a83a3256be4bd1aefd5b5230d760ae298a3a2fd733e4ad40cd761623152623e4fd4e89691a92a99469ca1ab68aaa4596304f94455948e2b7924202bd7f1d559fea5c450d4644f95686a32f90f92c59a6997a55ae28eab469a3ac512f3935e2b412aa96a469b8c16281a6fd5fa6f313e4c52b62a818f9b2d7455a4e86a0e9b9ae605314855b2b5571494c6ca8ac459e272f9434c140d8a222cf3156540eba0a4c0d314e56acf54d0d3150f6b02d4c14893e8695aa132df3250a33fd137c8ab28c6735c9732d2319693b26919f27f9626ba27157eb4422c69a447d35d82f5 (by decide +kernel))
(b 142
(k 9 9 6 6 5 23 0x49d2517e67da54950c96c551348491a2633d132bd0aba8860af9ba7f2180a2a5888acdd2741c7f1cd7e133013fd1520289992b522aa919280becb12dd664dc68a224e9225ca5a22ad1218eb8d16b68856da2b735d431d6eeab02c9ad2d5b9666b8fefb089204992f6024062a40572b51565aac453e6293a7e9ba42a197a2ddea59a921ae679f6c55d65a344b55fa5ca9a2a96952688b5264b335cff90a84628b75353133d4935e027fa828544d46156b513faaa62a789fadd467d9323d53f484b39b8b542c8c5adac8085ed6662689fe839aed6a6f1544c2fcbd265467da26cf16e689fe5599e549f689901344ff5a9929d13768cb536fd048d6aa7c0493881c0646ababf5943682405113250745457d577e883d3e2aadd651398901445552a55b324889015264e7a8fd83d65139f8446466797abeb1e7da93012d4a94b66e0cf456b293c44c944e72193694c64ad31555a4fb33e6e2827db4ebe0cf51936bfb187e90b370bf69a06a0ab24bd7d635a903909ae53549ab851b3e86b59fe2c5595244de467dabebf35cff1379fa5aa0a46a6b4d031a7138ae0c3fcbd48d5f60d2516a45b027d8cf34cb54957a166b52248b4f97748ebb373123ee92bca4b43292598a321089519a6599727f89157d374845aa8c9745a4b3f80a5a16b01042d2602548286925ec053f55450c84bfacb3c0b5519664bd24952e6022d62ab748d2d98881adcd355d252bd8341c9ba62511f6a99a64fa4b4d64898bed59494894dc9ba6323325214ea72cd (by decide +kernel))
(b 160
(k 9 9 6 6 5 22 0x91bf64e48e9686a4aaca62cfb06bba6e0ff93d253748d25434cd4c523630f966a2268a6e93ab466a1b3935c49d6a16665d658314f556b291294a10a7d66224ccc5fa13758d6f0332c368d6bd26e9f8ae4b8f264af74d66903a58a7aab272dcc54c50705d5fb274c56b1116ef9a9858a9a21a4650c555d52dfe246bd254a143451d34d73ee73010cb2f5494c56e6baae12365bfd0735e962729f9335341eb217b015666e334c552cfd35d5741e5a3fe435b179525377cb06819ae888abadca4bfc51bf503808b14047fd4eb76b098adcff4959a7e880bfc7f93e88a63634dc3e59b3960e2a22aff3149f44521ad9635cd032c55bac87ec45575f08ac05554e493c45567d99a4c880b353149d2d43525203079183f4cd41e4688a4aaba9a7fc052d14f4bce4405ff71a58534fd28e6292bfd4f2027fc8c0cd80d4e2b2710166cdf3e0fd9190a48a5d0755cf93ed272d5111fe49d46889fa98a0f15ba92502d602ad9f6a149696aa99b3156537af888c044dd0749e03231ff06d3 (by decide +kernel))
(b 156
(k 8 7 5 6 5 17 0x3fe62cf4dcaf2acb33d4c553cd7222a69fe8aa32649ea3bc4c15d7aa632335d4f2d60289a2286a4b2112344e2a33d0186a9ab10cf3e6b6939620b77ac8c51c44b549e02899113e62a3d5af59296a6a425dc7da9a9f96690adc8aac73749e462b4af202cb1f6b30cb4ba467da6eb55c5214c4c97ca2653492c8cf97a913564af32d4b3261acd0a37c9227aad2888b53e54f3ec88d651393901153cbb0a4c69e7a8a7c056b5755baa98af924f11bb959444919b82d50f7719e66cdebe16b014451549646d3 (by decide +kernel))
(b 159
(k 8 8 6 8 5 19 0x4450d2961fe40f134d2d5278ca1a8a89b9ea7cb0319aca222b3275b54f5d54b3fe9301092c04ad7ca0649e227a9017e9637119f7f0cfa49fea699ad7156a19a6508699f6ba946a59163edaf118a9f29283f603118683454351aa7113e56e7a99b311fe9195a3fcb714d7faccab16655bf4cf605315260321090b356613659c64ff3ec7f43521918b7888ff3eea67c9233e5565a4cd2d4fd435113eda6c92923e4b74551952d5f3366290a6f5b (by decide +kernel))
(k 9 8 6 6 5 28 0x19b5355d27214d38a992f907fdc5f28888b264c1244b32231556ca7b35234959e1f7113fd1562913689ea455ae64d2c889f2a5a46b2962928d33ed53334fd48d3e1f7113e4cd07ed75a341d85919fe909965596e7c8bd668f9a985d53e2b957233e4919f2b741d2155f3f4f05557323295814959a24323608f563d077e8f9a9d347a97253488b4eae559f693e0c7f9324baea7ea2248e9e7dd2e02149a5aeac9a4ea7c44992c5190d329e5f9729749d572dc8b8896701434cd8a923444fd5dd5352d5f41c5b946bba4e2dd7749e222d5237cc047da5b15b19014542a759a7c44ab335ae34c196992f69e92c8d1544491a2cf912353549574f98096bad916889a3550a321a7e8b980922c141e4665a2a7cd8c60b5d8a1622ba90c8d1154d8160aea7c87d9eab748ca166923444cb35d75a5c052d64cc4599015657349c456c62e2a4d65152b5a6c7c452167834c9b2ac9d7aa1a5ca4f0158d554451919e559931015599e86966c1aac845655d5ea422bb014c52167b351591888d5467a4692a9a7cc0467c5491c9caf24a405254b515a6996cd14d91bd45352548646c90fd4559ed719e4864763c1848450c95ea4859ab196693c060607ed35554955998a06b4925335ea1fb4daea430124266a9a7dd6d1520292a5aaea2b63afcdc14f51c8e6296aca6b992aaa9229a45be5236688abe50149498a4a67a2b234dd49a583f602ad9a2b1a2b31123a6de569cfa061fecf4c52345587404f54de22262496ca3ee9b012b465b24495fed72037703e5017fb3d110b48552eca58dc432dea7f9f651d7f0625a98d6cfb49515222d73262648d313354d3e55d0aebd54f91c052540e4343 (by decide +kernel)))))))))
(b 63
(b 87
(k 9 8 7 7 5 21 0xab1f46097e2ae4249e721564fa7f214e5412ff565ec046b97f150bf80c9426e02950c1509a6559032d4ab34d3e13a8c53d434fa9660a429fa72296ab27cc148539316b624e9bc0462e0d398a90192ac41a67eaac9f0c5284bf558b54957bab80b061ecc54962a9d2728e8c927cd12ee8693e83c56b753063c4d078a9390d348d1d5258e83c8543496020d33cc04c53da4e48d4624ad32d469af4f541c7b083b4ccb80a64c958bfc7ea2a4ca4a8386991651cfdfe9ba1c3096a404f52a52117495316964e93943511504b14752548cff55c8096288c55a60b3699ae52d83012027c9a23590a7faea4cc545697a629a2ada7469ac49b9a687518405674b3f45b48cb14589f274a34d90134d832b57e484c5202c1244b1145a5a4291a2ad355c5c808add3c773d4c96090181956404f93d557698919a6aba4f013e4ab5190124a96a6b454757e1239c9fa93c052a34c8b0eca32ccab25aa79eabf43855c9b2b62aaabe4f535e2649464b5c9cd148ac34fd2fd5744c80c9cadc7491a4af55893949d2552cc50f6912648d272ab294bf1faf92a5354b4c944d3a2467ace55d3f50355e42f3 (by decide +kernel))
(b 84
(k 9 8 6 6 5 22 0xb32e468a6c2cd2e7d8a16bb147d92f31cff689e691c556505945cb322a79ce58216a5994292b3e4281c347f863b3d5b7d982a088714b569facf434ff3ecc13454612efb28cb30875a9a233d464dcf2918872d4ff4bc55365e8911664d9aec18bc4433d365298aab97a5948919c86c54c59c97226d220fb679e697a43133147b49d07568a34fbe43b9a24ca0e4d912629ae35cb37d859ad49f26cf30a16b99e2ea467c92279c54773146b9e6b2a2efb7e8fb456068b0b94392267848b3e421fa81c85274f848d9e59bf4f38e85c9a252c549f33d1d40c67c462651aac48cc57e97726cbd09f5192afd31e222e4a37c825cf9b298a50b3cc79081a32167946fd31cc555b2c26da25e9664a9f6609492f52f48ca51572140cb58685a9664b92263b3c5992a62a1c8aaf4599ae5ac5c48a1a62aae22b107dcc4c579a2ab295b44cc534458ab68994b1d45c9f22aad888f32b4c544ca527df247517285153fd656ba74529aec9055a2c7b59a266598ef5 (by decide +kernel))
(b 81
(b 129
(k 7 7 5 4 4 13 0x26e6bc445c95667a424d90f0106d80d945097245501439fe890d721d21476029911d80b069099eb2a7433e024051d5e56543622909363bac46ba4e2fd9e2ac9ba2ca14490135c9f314752f4bf33e224064233d1568825e465a9423b957013454348562fd (by decide +kernel))
(b 88
(k 7 8 6 5 6 21 0x4ca6d6a4b9723490a215122d4f217a9b4e9fb0113632b042e46926e027720243a5e7da729bb2c22e8969a9e22ed35592e1a67ec5d13475832adf6404ee5a93732efd6584c62f0133d354744b434fd305233ec7b4dc4426c975099625e1a898a17e9821fa5a9835b3fe232122226f013fe2a4e8ee6294a89ab4d119660bd425e22929ead7 (by decide +kernel))
(k 9 9 7 6 5 24 0x284852f49734c34e029ca92609014cb06304b3182969f315344df1724e4b9ecad27c629a28a9f233c7b27cf92b622344b94050a3ba943f565444bf938ef130d1808d1295e63a9f65696a404ad1d4d35989098252c04751a286c74809a63a982b98b84557b171ecfd3ed2d3e51155cce3ba269b19e6988bb4c9f295131a6fb3ce9e07f113cca1448c10cf176227c90a4094a4cc046711180af4753ec2f4a180ae5134d95a870c1808a5c54872cd65a788725d367c95a44a26445413ed131e68985ea9a5ed33f72e3cc2d4c169a428ea7e91a5ea1a4b013f756454ad555253ef06ff0c13f4f34869e2fc8d2862e689171fa3dafd3917ad31820f6f31bd7e5ea642cd832517e59a147ea229297ad180bd48a899236024485062ec7c043cd1d8bc542f1d53f7e95a0ad3d496b92955b0f580d3da612cad6792789911454a544d1743aac2434f91aae9793e7f92f3fd0e33c5c94290917013fc9f1d4f97eb2c13292c8cb580891a2f013fccfa58a7af29aa8268a229713e422235d4b4773a901445f614991c04508eb4b344ff8aa26296b532cc53eca12e43152733d35adc5cff0f34c5f69bc55fad70bf938ee0ee7f89f277e9a61fe7e97a65c9e2a19f133fc53404cb3d4bd09bb4ccb8aa6cad43880c9c2f64e4386521338bf22a3997af34e47527d8333cff23a7a9156288ac05327c9fefd1fe67b06529fa7ca3ad32027e9ff212227c93e2e0c5509eb0122e96aa67f98afd33ccb2b5ae2025698a8e88e3b9f2899eaa12648b99f571e8f9474f5264449425fc046892180aca7c8414045d2362a6bbf50a9d (by decide +kernel))))
(b 85
(k 9 9 6 6 6 24 0x458ea8d25ca121a7e8fdb2860c8d1780c84259212150d3269e88ac48089ef92fc22abf32d312d4d37c82fe2b23246c15ad031f2b9044ad5456597240d7f1d8083460286b1cd37984049d434cf508b6429e6bf34c6b475758b82b58e6097e305734947491dd5171ccd3888d320288ac64ea2a60ac4bf7e842a07014448392345e02b990a44679e64b9a218e575f9f220267a4a4caeaabb4c9fafe3a2c5722c4c73b90d344f90b553e460b591d263a7c97265c0503446424944ba428ead67c8b55c97e12334c85329fc042c6631583880a227e96b2122a80a229093a58992bf22a80a9e5f92f4b8ba6c22f731ac96329120fa4c90b013e69e39880917212250749d1560b1467a06404c91928090a3b86633d1745662c12e57e69880901c389e4e90156a8b235ad1710380a4463a2e59a06f39082ce4e9b97e8ec0469ab48095b172453188a944c9f2888b1a99e6869168b8d3324cb54cbd2429cb4448e6e83a4e68a6479a2ca5a469b96279a9a8ea432507ea457f1780bd43e6b27990a5fa423e696658d33050720f172fd2140d7234cbf31d033cd2222f491b4d331cf341c515274d4bf5ca62ba9e6526a683e5e2a1f49f3ec8b1cd8a1e6c734cc9244ad4b50d0f36391690bf5032024889e45a4256c4481a7480a154a45c92925799fa9091688a2f017a87cc54f5c1a1c4d4a514f4fc5b799a2ab95b157ca4227ef967a5a0f396b448b7aa223cc9f33c9c85f90ec72cc852f52d79a0f156093f4b51152c4c6236509ca15f28e9a281a5b155a883be4fd40d2d445a713 (by decide +kernel))
(b 77
(k 9 8 7 7 5 25 0x45c2c4162a19895a8e97317678bf484b914da5a42ff33d0e3d8954f91d3e4df012627f931678faac8ff5a8de405112d46f4b63a172b50ff80a745c9e4c1142f9476721f46f294b51427922f0d3e53e14286c055b1512380aca9aa3a7f9f3251398099296a3a19301429591fef941cfd8aa644462a4c9827c9924f0d34385cb4e721fa609ae873fd234b88b97a7fc44d731d0a085486029289eadb4d9e33c793fcfd1fe89174b110e4dd4152c0631ea65fa47111ae919fec14b41bd7b56da660ae62a4544296b013f4c1294673247fa1cad7c8a11826b9fea9aae8bc543d22e92b3cc94f8839826b9bd11214c73dacc31e2234cc73fca14752f80a4622296b4d232d58329691cdcc70b127d83699fa875662a1fa4898315278cf3b83b9fa5998e1a6cf2872e5ab570160c8bc549797e33cc73fd668722a43a750a04b54c8758d9e37c05ab60c33da62d967152467b2d4ff4b844562c16bbec2d602304bd2747734d7512421aa160b3d0a27406b4198a027f9f658b062a1f659b04c927891850ac4bd988bd7fa43011fa254bd346023ee2ac12d42160268a24698bac94b8a57cbcc3ecd14ba2e6b9664846f15c2ce425ea5e6794a34d72c1117608d34a9ae909a2fd0d34a9ec4a96a978de35a7602262d3284598de978a8fb2d4809221996a4063a1bc975c993175f84059e37a2ad3839cc2726f6998e4393e978e6080a1dfe4fd4d831ae63c8cd11ce2a67b2c1aef35a98ea287993eb52cd0731f563fcd731cbf1aef31f683a1a92e0e2b0303e50a99699a23e50d4447cb1eca5f863c7463c34ad3cc31ecaa4be5078ac4c21da66b99232e7fb4e4a459a234d8e9792e52cd74de2ef5 (by decide +kernel))
(b 69
(k 8 9 6 6 6 23 0xcf04350a5ab989390e7fa84d1358a6649eac723a6b9fecb99e908c73e54a4a98a58992294c135c958083fd2380a860e405ea1eb0156c753155a404cf254b135cf53f4c54eacc35d9e438918d15895aa11dc5698448d9f11638a5a5e4a98262994b119e89275012aaad59bec08979e5d7341cad2c4b94bc9f35d2d3462b1310e3d99e21cb344cc77dafc4047fc8d8e5998a67b2c4f1014445c9dc5d67b065994a4fa266b9fe799016899303 (by decide +kernel))
(b 101
(k 6 7 5 5 4 12 0x1e4bd1752f012fcb118e7a93a22b0334d7e59a1c938d12e52e3c9667e9f2cf2464a93a6798c8aaf691a5a4ea067e98a4a99eff1327d87fd5c9748e028a95a9f (by decide +kernel))
(b 61
(k 7 7 6 5 5 12 0x22a89bcd6b54c50a023fccf92821d4ac7304ff44df6b30ad284734c850a22298ca56ae59e0d6993edfe3ec991f2ad3d5e6970bd4b8ce9b9ea5694a1f693d6cf535d2560ccf0a14c9f65990e52bcd829f090a73014b9428198ad1 (by decide +kernel))
(k 9 8 7 6 5 22 0xd642bcc8094a83ae480bd5131012f4913cc3a97a508ae799ccfa33c5697b012fc2e4ff7e8ea9c982b14c84bcf967d3c77224ad3fc404f9679e6405fe6b1cdf64754555c8ee34485727fb3e2e17aa11233fd42b92942e5625f94b1d17286ab48e9fe839e7318aa5c399425a8ad1f5152023b2c5fe162a13145694c732554a898ff45d374050e12ca5495ea4550122ac2ad4ad23a7c698ff31cf33f41fef915cbf41d425c9fa8191b655a82fc6bab90ea535c5b2e4ff0a1679ff0727cad17e8ea0e6993e1e7314451d41d5327d2334dfa7fa7256d06022e50135c96bfc429fb1d0ff4499e5fa9f2320286962f3172a58d75897e35d1d44480bfc5cac4bfada5c21ab56085cad59e80a0e9f1017fa262d9ae86ab43fe72304d34f8a64b89f4497e56be42856a638b1b8b2a474d72fa9a79844b1cb934df25047c9e680ad50734cd6a58a911304809ae608cf3ce267fad4f54e9112f49f29456d15699824b93a4fd3d8a16a69c541f297ae5312c50d8aa8495060b5e969785b2eb2a7cc0430603072fc25602f52b4508bebaa426499e27cad69a943d6965f8404c554cb14f85e64897a4662bd4b6c1ada5c485a6a59826b95a4497e9792d285ea9d8b869bd4d716aa5484ff05a9fef9509623694a4492a4ea5acf92880a3a2e53e5692b1149c5c9923ca3a80af60875a8f2a5639faa116c639a6628cf2fd013248931495058b68525c4057e97a744553e80b0480bfc44501429378a9fa3fcba3fd113258e60ac41f288ce69e939731318e93c0df6b3 (by decide +kernel))))))))))
(b 193
(b 105
(b 139
(k 7 8 5 5 5 17 0x6930462ccd5fd16ae43aee93cc54b04ba3a669112e4af18cd62ed14615eebe6796b5a696b9cdc23a9721cfbafa96fd1315568a7ea6e4dae241cb52641e92a1b28c9b35ada91d0415f80cdd23a29feaea6a96901989414d5255ae4e97817f5fa2cdd2748e224dd4148c4b946bc98a7dc452f4355b15 (by decide +kernel))
(k 9 7 7 6 6 19 0x3f5112b4ff137a2c049ba0f151159ac35131159a88510b11484a99b84de2a818d70133d3a26c9f64c74838adde6ae56a1a91a6e639118acb41ad5e678678d49d06d3e202cf2bc774448727c67ab4ff518cf44cb155c9c594fd2e6aa28ccd27c9b2c4ff8087fc062a4046949d1527d194e858a6ca32049f184a4a763a2ac9b4fd573fc5f99f4532d1232d93311fe4d54daea5a2caf327c44d02799fef92b59e1feb5a7f31465274dcb580879a0e67b14b516a81a6e2629ba14975f95d2d54633c6b4dd2a93c063a2cacf48cb523a439367fa068ca4f015891912380cfd0744d372b4284b59fc7479cb42031d3fe92b2a5a65cc62a992021324295369604cd48480c1c6fad849ca64dc056d9f9772bd2710eacad23b95ea28449ecab16aad0ecae30b3749d19358d5872636d149435319faf2c3c54808ea3b8fd4ca1ac5798475fa89a1a88a2ac52228e8353e66e4cc04809bc639624da42c39019b86b26eaef3afd049084fb15f26593a8a91256aca44dea3f59222298c556a3f4b93cc56de715a09551157e9ea995042659e87326d63cd1d37cbc10198b1ebea0898a2256a3acf324f9978f35355b4750d4be4e2628e93b014b49f4bc2029713d9e97aca4053b8511d5160228a89ade5c19acf80ab6ad455279bbec10380cdc6f295e6bfa0e91891cc45160267a433744ebe7f8f93252110179a0f4148e7e09899aff80a1b4d506ae142f99a855aae91137afaae649accf2663a514ab95e6d0af9baae6b2455d48527475eb25 (by decide +kernel)))
(b 101
(k 9 9 8 8 6 24 0x33501495315552b03f6831d334ff95a6231ccd91a8a35ab616e83aa59e8b9475f28231e6248d2e5184c4d740696ff8a84b67880d6d554c4734ad5f33e2f77141455458ba0e67abe19f5f5155b506577f2b64451943466be64698851c74b1c5487594d767abf370c73ed41af92333d039ba0e9286ba3b5b4052b8bb147c8097babeeb6afa82a2b346b12340e824cb1c5568a40e824cd8c8ea8b2128aa69ead145c6389766a2e9d8095252d4d5047fa3a98b451718f5d1012a4f94bd8e2a40f0e40d0d1cc6b2784063a972dd9f2f1194c52d8a8fd67a6eafa02a08334c75b9464f9930120715202cf97a2f572b6aaa4a9a92326a95e3d7161dfa31c95a4692c06be4046bd2caf15eb1254872ad59146afb1c56e2a96b34989ea5a8b128cfd315fe92d96ee1eafd1114c4f9adacb1557e6e404f93f4989925fa5aff1935f2aeae1778ea5d3721cd726e6bc546bd95214059f43 (by decide +kernel))
(b 85
(k 9 8 7 6 6 20 0xf327d82549faf92465ea1a9a83e682c789cc47aa2657a1a5ba6a5ccb43ce827cb243e58e7e9926bc845b98e31d21a285f962c741d253f4f518ef310e5fbe46397ea5a8e621faf3485ae24690b5d254c44c5e75b2e5039f87ecc42461aa095e574fd5057e6bc8d2593c040f3939f2c72dd3f4dd460dc472dcc74fcf35f852519939aef3438a4c9d2503ac05ae4da8a5ca07235890120279abebe2aec718e5f97a3595ef940cd789892af57d2842fca144a025895c6098f5b0c12e4bd4493b354b663150aeb04b5809fa4c5014664ea2b1abf82dd82b944c39a26226c131cad25cd4a37c9aecf052e4695a873180a0657a267aab62bcfb31c52e025f90e62992a1cc4146cf7eb5c3f4c767aa4f540e6e57d230d77e98ecf26c28a5780abc6793691a748099e6bac50344e7e0ae359ea6bc041a2fd80a5a958919aa1a12b98a453a146b556a266bb3c8793835ce65198e6895a81b3eae2fc5f99f234ac33cb72bcc715d167d9362e56a912b4d7146870af2fe029596a7d936569aeb113767dac4066e9a95b038ac44575493ed132fcb1287577e8ee508d12629f992afaae8392e48d8e19ed1274d790bf50d6284ca06c709526489638d726d6ab10264b542d24f563ae681c844dd2733d2324667932370f59ba7e5ea5cb909bb3e22509ea4fa25fa81a8c6390a7d91639a4e67afc26f4940d8e16b373ed9eafa4a90993458089b0fd91a06af55c7341ccf080a072327cb55799e4895a629726bac4939ae48d2d504fb57d8e81a8c51dac49d5fa4a56f32ae96a223997e4dac73144e2b1d (by decide +kernel))
(b 125
(k 9 9 6 6 5 24 0x454eaa69628b88e3b99e9b88092264982568eea14b467a54bf6389bb3c6b12a13780b224ea84c1324f95a84ae92a0a6e438eea1589a2202a156b1de60d62bc8c67ddc67a1c17ef963a2e4fbfc63b5e86898b91e6678bf60952a14b58a112d144cb92749f2a4773f491ac67ea2662cb56e067a9562c72e4bf0cf638ff21cad314fd4dcb94751731a46216b7432a4d744e220cd44ebeb749d3735e068b0571dc6735c66b1c66952f340e6e0b54544f91adc79b3ca906698281c051591b1ebe26b23474f3b9ad6a5a269b101455039b97e9583b8d7359fa2bbcc63a586bbcc63b984de027fb3c9f2228e93e5698eb60cf2dcc71dc80bcd039bd8d7352d360952b58ef32fc23b01798c681cdc9b5acf610ecf2fcad27cff35c45e567e9424495a4fae663a4e6b98e861726ba062bb04a962a5c35d3731cb757e46b593e7986bcdd314456b21c9f2fcb7060d25116b96f2f808315018bbcc4de028aa22d740c5dc80a44cd35c7ec702d691a6cd78097349315979ba96a1abeb7063d251d24ebf534c126503809bc5ea069f24e1af5b52cbf16ebd3050349e032f0a6d2d633354380bfc6698ea69fa2c50a464a49d5435ea062923c9324d9bcf91eca4adc9f35d038a8fd4758a474bf88a74d6a3 (by decide +kernel))
(b 137
(k 5 6 8 5 3 13 0x8a9ae5899e9f96ac38d6afbccb70fd334bd40cc718e5bd04af33d2d8aa6cc9 (by decide +kernel))
(b 98
(k 8 7 6 6 5 22 0xcf2a4d718e5b880c9cc72dcf92bd7e33c5b94a3da7e9397a7ca5c49dfa5798ebf16e2859e57a073717e6b95257a7c8d68867a1a5ccc4f9123294a17ec053520668ad7152a425ca92e6469a94a7f91b214c85b9febf19c8719e5f8d6972bcd71ae67b062e206c113760a628bc552192a8c7c95e929013e525345428b9fa101455173599ea32bd2521d7e45cd14950315c2a51751d6e6ef30a57e9527c9728693e4391a2bd27475172e4d735845946c72027c982bf17f3779d040d145d7e22f1d4b96efd434b92bd5d51a0e3ce2b2d022e070157b24263234852b80ab650e5a9a85097e3f5013ed6c3f602f3a0880c350740cfd2a433d47214b4c94c8262bf224d76095ea33ce4b65 (by decide +kernel))
(b 178
(k 9 10 6 6 5 21 0xff404d7274b1324918f93f59e9ac8435d2d7ea8a7ca6b1919e8084ddfad72b55951c44809f33110d3e56e3d89a9695a4f8b94b4988d5e635e0635d038886bc6531262f358850d8f270a33aa22d72e4a2cc4988cd3f53f91a8a26c95435192fe067cadc6ba8a91db6034120249ccd2d59e56860c34fd4547cad4c91fab6ab657936464c78ad0467a029b97e7aa1a989f2589934d798a12e4ad8884457ecf26e35880ad59e2028d1fa8a8dab55b9013792e8198e33cb956d272757e7aa8c57978a34c50126cf37fdac4ad0368de688835e822fe9af348d11292b717f2757d07809fe10481cbc50d3496949464ff49e06988fd2846bc44f91fe4647e90a62ab8d688a079722280ab546b541c7b67e1c3ce5690a4635c3ce829f9fe6bc9d5f40d2b0d745a8a1426bc9d5f51c45214be921e7012032398898c8dea14701485310b751a8427f0198a4e9799ebf8693133d4d2752b9689fc8c31cd2f356d9209fc057f679ea35c8d2d5055fa1d74304cd80a7e83890c05e67fa3219abf35c8d2bd217a890b359248d3f50d6d49d31286ff5aa6a33df325 (by decide +kernel))
(b 61
(k 8 8 5 6 5 20 0x12152c9731d154dc8ccf27c6b0aec9d79345254fe461ae48c44ad49492a1a5495a63a071d678cf2462e8d17aa5d6226e5f916bca4a68a7f2333c4057e608ee63a655f19af920267ab4b1448cf5ad0e33d2d1dcf511d67a4619b01428ee609eabf4fa8c63946132bf35ca1ac91692848d2ec1334bf31ca5494d62646b9425498e81b4525678d70a366c04f9202d117f252a4c71525721c8b202639a292a65124051522ca1434bf19b2512e5f98e45a4af55885f98f01578b12246b24a90932352149b1a463a2c7ab4434b0592f309b9199e5798e359154046b20267a34995193e0cd91a3263c04cf3f5e648cf34c49f475929d (by decide +kernel))
(b 78
(k 8 8 5 8 5 20 0x284ae8ea6e91b1c16ac750a5a9293f1506ba8497214a51dd4580a5a405314b4cf3e62a13f2bc055e9b2326b9e6ac91d3cc919a297a34439ae2dcae8b80c0d4305fc5d6b4bcd1a4ab24556a3c8c13345e15749662bf50c44cdd2f0bf48e9317264792d4d6405152bcc729257a8458e9280c8c991e45fa47252d5f21012dd22bf2d4873fc6b97e79a3a91917475238098e58a8414b015f96e58a1480a925fabc6896b2d7e84dde691c06060d75095e7e9a242a0663c04ff908fd4053156c4055956d8291a07273341ae02678fa5e99a990b78099eb1202c78ca8c2851d1e4d15192e638ae22e8eafc973ccd745932264f935d699292548e3217e9192ec6a3281b34992bd213451af50bf2dd162922d5fa7fa3281adcc70cf45cafad8d69134440d9f1d2b54711 (by decide +kernel))
(b 91
(k 8 9 6 5 5 24 0x57a1a8895cd70d7449621ae7d4359e5697f151a29296a39a0ea0a5eaf92566a2248d2f334773189619b01304b134511162632bc4b8aa6c6ba5aa2a327c82f5115aa47312e4d135cf5494ff27e98a46a198ea6a8375098afc8d535454dd9a5092f7e9a28898e48d8b21cff4b87eabb3119ab4aba6ba087eb34f5515813463281d2602445191a4852e57531cd140c7fa324c6d668d2452cb1a4a1aba8da66a06d78a87ccc537137445413f6628ca4291a9a92a5f011726ba225aa466689bb3d5b4952d48d83151174bd37adbd4ffb1abe3442d4509acd13d5032366ec7aee7fc053f4b55e524f52bc4be9257b04bd45c3d6ae4b97a2f47748d827e95e6b15f1540d3ea3 (by decide +kernel))
(b 87
(k 5 8 6 4 4 11 0x11127e95a8a90a4a2c523255163fd460b16ba6e06439271433755c8d25cc950d3f01 (by decide +kernel))
(b 79
(k 8 7 5 5 4 18 0xbd66a8c1aecdb69a27ea06838cd338142b52c50a68a32cf1acf524e398ce4399a25e958d59e2bada56936282f36bc0d5b45a8622433525aba2e7e8be93a6e6b1ea68972469fad726e43b3c97893afd195249512eb5aee1b5b52335c0c224bf6797a8192a68a15470111948d0d678cf35cff1376b97f01819f2224b12a4c14b48b33c872469296a7f96d80c0d36137808ce869ac123015faf55b5182470167ab76d429a315 (by decide +kernel))
(b 67
(k 7 8 5 5 5 15 0xd73fd2ecf0bf809fe9b0b52b60216acf1d4952b4f52c57b4b88e06bad4cd43531b68d30106bd6e5e35e7f1513d3639bcd43282ae9f2292889494462ab531cf56babe9683e4d744542b531d5d4b4bd24488a5abca244462a809127cab43e69a9ac959ea3 (by decide +kernel))
(b 138
(k 9 9 6 7 6 18 0x7fa229b33c202609f2b55095a4c91a203414b5034642d4c180a62d733cf94dbcc809127e9574be0633e2219ec742844b1d32af8f31ae639f2cf2286ba4f191fef9474a0a8b0149480d0c33daf0da6856b3c890c749cad6791235972355b467b44a5a86aba82d7c791d3362e17a3534445de6890375f8a65693624717bfb3c52cced7b18fd3e4ad31d1d0cf474c72654233cc70bf31cde754457a429a30140c899ba8c19ad7338c72fd1628a358d78c97268a85462fd82080b3cf335d46a12fe62146c735cbf428679fea388ac42857928cc1799174fd2324e9ac652f2072b14266cb4346027c8d68c97e56cdd9e09ba477749e024d9fe44a8c8b638bf202689fe8ca8c8b4b662292cf0b52959e44ab6a38895d2e4993fd8745cb69a2a0bf51116a5fcc5621a2aeb3d17114ffa184659ef310150a928188a404fd2a4b1334ad679fea305ec652333de69b8ff81a6dae97 (by decide +kernel))
(k 9 8 7 5 5 21 0x977eb443457e5e96a669226b9117c9425693735de6638c7136692b4351bcbd868cd8ca8c669fa2948e8a6959a2a2ad4f50ee609ea6bd749116295058b3542688ee4892b41095529226ba647aab58e49c93893ad52e95b3cd781a868bab641cd725c6099eae9eabba0619d872c5036b88199b375de7e0cf458e6d1336ae17a6b15c68b3c344d6679163456d37b5d2e22ea2a9a9fcc52b4bd375acd134bcc4331d3635cc1264fd2b4b92f5031dcc7444609fa66c8c2859a81835a069197dae5e8eeb507ac75119781acde67d54fd2234b0f58ba234598a7e06f216c64c8364d9ad2719a3352393b3e6e52c678ce8198e3bcdd123f4c748d3f4be9abf0fd3365e9fa2e9b86897c771233794abf31cd74116a97a420cda4afd0a7ca227a8434de40afcd75095a1bc75444f55e833cd703444f5448989aefd3d5214ca345f8cf5a9ae7a81bde6fd334cf13744ad63a33cb53e4755764216a4097a4b1dcc11423b18d321ae7cb462219a8e94a88a4e91b3e2e971416ba6e93a8a7a8cf48ccd9287eafcf931d414ca23192468ca3a5fa2293855d7f314bccd50cc735bfd4701 (by decide +kernel))))))))))))))))
(b 203
(b 136
(b 139
(k 7 7 6 5 5 16 0x2cd125498a8719e3edae7fa8c679ae2b9ea7fa6c51992ab0cf3fc87518ff4d8b515cb726c8d35cf555a4416e671accf4d546b1055a96919672726cffad99e9d2929ba03792969bac63ba5e156519cc7735eb6c114b80af27f9313fcbf35b4c18ac12c553adabd21 (by decide +kernel))
(k 9 8 6 6 6 22 0x28cc134cff62d6c5f84b9aea32ccbf6099257d3c202a344cc558c51b06b6d131c6798a3982fd0ed33d8ee404c14a95a3054a25e7e94a21cff5895ad32cd2e12ed34889c8c660a566b9221fe8eb4cc744f1acf4d8659822b55d4c50d554a532d2b35cc118263a6cfdb2b3d5256d46fb27225ea35b9967f8bf69a961a67f95a8194a6b8e62d652b4ccb2b57e5ba1c12e069712d3f5ae8997a232d7405fe5f8869fb014b539449013390169abe56a8d9eb505998ac132cd749ca92d4d3ad8a5ad42d61aa29fa4898eafa8cfb1dc80b1a54a6cd367c8c273137ca9680880b069e146c7aae9bac62bc9760d6da231c7325ca34ddf62e4a535c9140451a275f54d6a1a32720268a5a58a827db04a934cb52cb3f4dcd731e46ab0ad4c49b5552b4d467136a57d856c65634acb34b53155497294675a9fa15658ad4af29eb5dfd2b44ca7ad65899e68a26c124e0bf80bfd534beba95a5a7eb4c4ba6e5ba7efb122344ab34e025795a7da8c3f59e55b1eab95e809ff6304396f0133d465a9365799eb63052b2a56b2ccd335a74ad84fe9eaea6aa0bed62aba9234ccf0d695a0656ad4d132cd71039badd2d9786b4c52726232ec6958979c87d9a3314db3d53272958cb2cd728195ab72be964dd4149c49d01a4a734b35d753ee464c54f40c57df63e95eadac4d3075246be9396e2e55f67ab69195b4b558d13ed755245b9f655c74ad0b5a4aaeaea6a969f660a62cf29e9ba5ea2ad2a998a48e926b19e689f655d2d7f15 (by decide +kernel)))
(b 151
(b 105
(k 7 7 5 6 6 16 0x4c44c521528c659aa63f6d65a90d918524b37e9f2a997e873cd8b5b272256875aaba4cb0221a8712ef32fcada08bd98c548696a49de6434f30bc9143843be626569fe7da8c4d99649d2b47531359bc4adf298c5c324d60fd244d68728d32f5 (by decide +kernel))
(b 129
(k 5 6 4 6 4 18 0x20240418266c0539a7b3ebba2ca344ef224f014393a2d4fb59a6a1014369f654b52b90b3cf5 (by decide +kernel))
(k 9 9 7 6 5 22 0xeef317a55cfb2f4bf25cb9921529f2c179a6c28aa12f5271435766acc6698a309f24c96a14fa69f2cd2457a19a6bd350a3e4c516e85484fda294aa30ee2b8c12d5412828745d468e9f62ea53d31506928ba8d6e14943c9d391395a9f68cdb4ff4fc535192b57a9ca5c4c5fa7fd0557598404d75b9667da8c1f6d751966284fb5ca4e8b9fec16287ea5c48d19989194046bbcd371187e406e67ca8d1d3ec969428eacc7dcfc809668e9f32717d2dd6b4d546969fa5ad3759d5d9e3ec51b3cf5334771bc9b899012628ca42a5a5a7ab34c92c42cd41306028c95a649fe974fc259465acdf2716691cdc4bbcc4c60267c5c5a9fe7a8c5598cd504b551a27575fd6c8ca421413ecaea6acc990c17d96a59b3ca38093a21acf628cf334fd3243f4b56b99f0119f1910d67cde920f39ba324cb3c9d3fcc5242a9a6a86a328544eae2325c9f659a26cf325393365a232a09ae21932b32d4434fb3f646a2a5a9a9015aaba26d3744ed6cf315395e879b3c4659e378967d8d7270a7b3cb579aa6629fe37a4e89d5c570b36793a62cdd7e4047e983411013f57335d193fd5742a268b0a7a159a609bc142cf80ad48099efb1f65a8fb3f4b567a8aa0a724e98abd19e64a725a99b2d5b826290a8e9e17f493253962a264dd6deb6528249e3286851c65372cd0d44d9e296bac64d75e4cd232cf203692a539266ca5a5411ac51cc5812724c53f35e82507026059ecd11951a8a5aa264885aa47392a536958a3689aec15e8a2a62cf3fc465fe938f9434855191950516f34ad1d02f46d4bc64cf5994650ab6d716a519a2899e69bab8f915b33e72b2a4e232f37cb04d13fe5b152828ea428b94145e2acb (by decide +kernel))))
(b 137
(k 8 8 6 6 6 19 0x5198ad74ac458b733cc52ac5b9fe62bee720a36796e4593655a855a31cbf1accf34d2256eae08627b1c673b867b4c8bbc8b73fcad57855b4cbf2dd92f90a0be5195362a7d935055cd6cb5b3267e4b46395e558de64d04bfa785058f15bc85ae827c98a5797e96c56ae454cf4b5357fabef3069b16b68a88acc5217989aaf295a9eafbcca6a6a66a9295ab43f5425e95e7f8d6912a64fd537da6a7fa4e66ce4d3325f29d141689a61318ab4454cb4fb614d32c421692c92836dada1b1d1e6a996e7fa428e916f5 (by decide +kernel))
(b 207
(b 144
(k 6 7 5 6 4 16 0xd12cd4f0b54353f79a9265931515394fe46202b332d038e868d6e6a18e66a9eb332df2cf050b1a9f9af235ae9e7fa4a68923a0a6a56ccf7cb14137235ae9e3fcf343901928ffa0b4d17 (by decide +kernel))
(k 9 9 7 6 6 22 0x2e58a80aad7328a17eb72d4c966d342dd9aa2880a1acd9c98a95a7e92d4c19b4f9ca576b1015d541315a63ed8143541668a9c04c59ca5a7ecc4b28b9b3c3359ea5daea66299252a832716e7da8298ab633cc55985ae9acf56da6658ab5786b20e9fad693b3caf66aeb77093c5696baa621f63ba44ad49d2b67cd424ea6c05634b5450bd52466d3cfd49e03315fc26d9aa6a7e93ce59e0cd6058e5bc347ed35754e4506029c82dd7aa699ec71529649eea7d9a6c521a49e02bfa72cf41eb628c9b2ad3f324939562d260d3d39adc05af230a59a7497e99ac0a0e869629ca625f94b5fd232972d6047edcc5b32d9e2a749048e925ea8cfb66ce52b2974f19a93d14fd32e03172629699e9ca0635a2a21b316ba7e1ae43a736b48d5f0fd4556bb2ae69698a13980b355eab898a5b4f55daf5ba082af5b989316bbf45d54180b34b54945ceb68cacb394b435e9eafaae96c543267296abe9a58d3f6047c91531ebe91cc5379a85ce46bbb3e4e8bbccbaaf250a5a68893a567da4b6926581624cd5e4abcc469d247da9ea08cd32f1233e935b80845957012a61a2035b578baaacb73359216f5b33d8a9cc74143014d4fd4b5232746b5988749ccb1dcb73157e2cc08c6b32c4f10d668718c9b638fb2d4c148d6316a8b9e67da5a65b3d16244f335c45d258a91549458e2e63c04de0cd8cad52543b3c77519192575b5791581849d17a9aeab5abe79866d16feab8bacc53f4db3ca6880aea79afe6291a3a57d6da6ff0d13fc989a32354c49d7f1d0a322e62cd0ff98a6aa9a4629b4f809318e886cc65a1a34b9cb16b6f5 (by decide +kernel)))
(b 144
(k 8 9 6 6 4 26 0xa7bfd5d3cc34cb798996a2a6e798f34ca7f1d48c8c923474cb8091d5961a1019bc752dae840ccb4e53135d658093aada2cad8864e9e6b334c871fe9b9a65969aa35a9012028690d3f69f2321aa79969693a5753f604cb40e031d069c7602659ae56a4532bb8ff0ff98d74b7214f30ff2decab532df20ff50d945090a79c04fd436d6cf2629592b4fd317ca5a83a1a1a633d661ff4f5fd6e3a818b2a62cf25b5b534699ea7ca067faa53f91b143fd013354932d0d67c944d8f66398a5199648ccb57d6b292ff4fc8ea569fc04c541eb6d112d594798ee65be59e81cd47f9329184cc8e1a3fdf268d0452cfdb5a9a658fd4053726cf34d480a6e589927998a91504af41cffad89f17 (by decide +kernel))
(b 81
(k 9 10 6 5 6 21 0xa4d3e7292a7f013f5274b41b4cf5260292a33313d4c5102378266033158c6b5b52d4e4c552eb6bad042e4c598a729f8cf7e93a939eb3510131535506b6d109bd35e6285314042f57e4aa3256a6acd26d9e14179aa75b33d8a31492936a290198a32cf43842b3d4131477284f522b391e667a443ce2a67ab467b1ea094a55c04408ee6294a7aa1d1219af322aad51466ce4a9c04f54ebe493abe9c8c74e42eb4f98c0449e9e35a72af9e6c508aaa69a8d66f5de4eafa7414d809fa7a9674f98a6a9c9a2b1202b19e741ad8f32b47ea4b0151539678cd33cab19d8713c45602c7119869eaa09a263c9dae465734e4b35149d9f8cf1ea60c04ad3cd3f515032727c95a3d9e62f4cf80a7e43532cd9bc8c8098abaa96678d64dd0d555395dd5f26eaf8bc80a72cf1ac66b5c3360268a72a2cfe46b71e6465257c96e6b82de4a6696af935d392c50126440565a7aae7cae6afb36b18d3466d775679eaff19a9c9a679a621318a99696b3535037c04d719e2a6290f2722a7da6e8699a9a962989aeb6202609cc6b4e4f934c8095a689824052dcd880d6cb31b9bc143491b59a7e9ae659f2529a267139a5a62ba9fa65e1c868f99baba7faa69893d9f17 (by decide +kernel))
(b 74
(k 8 8 6 6 5 20 0x18ef30d118268962bd35ca91d52d23a91b166214b62cc51786a0f5b494c90b9335fa334919c9322474b60834d0ab13151722c60becb33354234cab1e6572cd5e5d54bab94b24a4897266a72bd15645966a5a46868699567753cd72ce724c866ce4b9264c15c4f2a123a9cc0d9f012727ea4ea289ba8b0143481a5af367a6b19091669822ae4cb34c16785ea0286a4542369966285e95650b3ccb3150a33557494914d4b4982abd6e5a56ccd285520c559996698d65b9575b578d1262c52bdfaf919a464324c15f99aa5a32062bcd8f4d9c9314e647011453f69a91a6a6898a57a2e22f313465af9ad8d69d2baa9a9691a2e68a3af5 (by decide +kernel))
(b 67
(k 8 9 7 5 5 21 0x139a299a93be4ff2c6d7156910ab2ddf3531f2bf1566598a22ef93f45ba7e7f93193c04579924b952c559893bfd2b5dda622e7ccc47fb35074acc5a9d6c334c64d8f65f5271a659b36ee26c205a659afcfd25a93aba9288198d2ea6244c19a9962cca11314b5a6a6a6a56afc9b101669fa9a93658dd4cb7fb3d03040be69e8c96286a02648a4a5a8ab1eeaa59152c64e578cd2e5375d527a0898c55034dd5b464bf4366a5046b4b50361ccf6b898a935b5cd4b5de7e7a901535353d5fe1f3154c46b8b92d2964d4ff5057e8bd6ccf08aa034b63a2c7f94ab32bd8af3 (by decide +kernel))
(b 122
(k 6 9 5 6 4 17 0x2fdfe55aea79962a9a9691a2e68898afcc95263a0c19abe448d566996645aea869927ca2f3122e2eaea69c0498c745257f2d4e58b5b (by decide +kernel))
(b 78
(k 7 8 5 6 5 16 0x79a928ecc479464b33152b11979a2e91a3b151e76535cc922a6899e2b4c53ccd33257e23260b3c6b66be48ba92699e67f85fda5173cd4d4accd5263a8c927a9a465353757cf954ccd2dcab5254b29a7ec8cb49f2fb45e620f934d4b6696291d347dd4e7301 (by decide +kernel))
(b 121
(k 8 8 6 5 5 17 0x50c04f95253548cc134c1aa728aa6d2d40c26cb35e9f254982398f92a4b5454ad698cf96901578af64d6c98a1a96a0691a727fa4a8e90d31e2a649ac40cc55599a101abbfd2e5a9a6334688e6cf40cb52af152aeff45d3657afc809f2b6a06699369c89b4554f45eb61facf19ef9285414e4b531cd6579922069cc05192d43ec972d6028c9fe8ed6d1714d526629c9926b5056256c9ad5c809154053f63db54145d7e10155b1c8b26d032a5a208aac4b534e329c98a689acc9c3dd4589a23c8e69197e0a135d35345234bb3d03458918f2b1aee8bb5c1af413e62a5fa2e67d3c3e5318aa0327598809ccb149cad6989731cbf294c51ae5f917a7d6d562734145d2d4d55f4b (by decide +kernel))
(k 9 9 6 7 6 22 0xff4743fe022031d1ccad2cd6acf31c48e02a48f99a8c52af0116af958e623f4c5969018c8f94c54946448cb350a5ac12d62b5b0ab58c9b32cb1adabc7c9013f5152032722b2d495fe3e501505259195a4063257b4c4e5272728cb3e0296a6a2829fa6b190cf63ce54552565918a0a56ccaf281a46b98e90120263c8d1998850bfcb755d9233c808fd6796a65a6cad19e65aa40b344af62b231a6992bdf2cd19eb5a82cd8e6259154fc80a7f4f61d4191987202cb27efb22b355056bd1833e732347535645413271a2f531524cb247015af2627301265495747dad68a891ad4fb2848119d6d41b9848e02cf81827ecf4569f231194e6468ea62fb34491b25415887cb34b127e4053fa7a832313148e02a0a6a63e6c93a0e9f92c48eb6ab2bc49e036b5f9231fe91a5cf923a3e65696a476d1312d54549d1567a567ce1c4f1fe8ea4739202af12380a32ab504c9698509a22574d475451a76b80b3ef2247311ae95b3d151f33514d80a633f16e5a9233fccda6a6b4904c46b91d3cf92fd5f66d5767ad787246404cf7ca0627a6a35ce458d06ca2627da72a0c8d3526286a6a57a5a35992a0afd8b7504db3da69a8792dc335365f66265b3ea622a80aaccf0d354d9e65a02cdbb82ad9ed314ed613780b3d411ac33d9b395984c602cf5e55b19e80a832719e8090198966648939365cd6d0333d574f1398a99eb7080d3eb68389e93ddc2ae1a67855c364ed714d80cfe474b1a2649f25b88b5f96214945acc93a575b0cb4d94a4cbe4404bd599624068b31166c96690119a809ccbd2c42fd56599af5b6098a4c4b1344669ae59a62629626b07cb35160f967a2cd13ec7732e4e4dd6d52296404f963d733f4692152b4b5363b8cecf698359635b34d5f17 (by decide +kernel)))))))))))))
(b 173
(b 138
(b 136
(k 8 8 6 6 5 17 0x4ba4e5fc5d711d51d16f5f0eabd26e9387e17abe9f90eab11d5b95665ac4a4ab2409425c949474ff196914acd72ac97a46c29f3594495958ad43ee9e68a4693a5e9ba9695aa4acae2b19ae95a6aa4aeaaf17e16f1d7dad62dd1d5a8fb54a2e689fe57a74405125c896bfa869198a2031757d714e5774c4ffa589b49d6b3ec4e69f77ac8bf959ae22ec557cbf20262accff978bf54c5945d2d49cd1314f93fcfb1a25a8faa54e85f9f56d3146527562c125e12e9f21d535c55d3ecffbb9562bb0193a92d3 (by decide +kernel))
(b 105
(k 7 7 5 6 5 20 0x40413739809faff18b134acad4750d23a439f68689f29e43ad6baa8aae93abd202cb3ed2d4752e31d1d5156b3ecffcf848e02869f22c90e6b57ddc40646aeaeeb59f6a6a6a97a565163b270509fec7605e69c93e93a0206398aa17999635a08a4c063a96cc45ca628e9fa3352f43463919f655cdd07 (by decide +kernel))
(b 152
(k 7 8 5 5 4 20 0x16f4111d506924b996a993e19c9722d6328d6eb29fe45cff5a91d5585ed2d6532d5f97d3d2b050b1d35505e665a7295c645ea2e1fa9ca032f29e86a336b1ecab3ed66a1cdc5c95732d32a49665e98a3ccff2e55957d354bc5caf4c5172c17eafc2fe26a9abe9ba324b9f6a191355ac6d122f2d (by decide +kernel))
(b 156
(k 8 8 6 7 6 21 0x53cff2464050d44eeeb73ec338bd36882a495ed70fb65abe798fb32cf35aca360499505425b9565355f264ab4d91948d815e891d7d4f5046b5792f2f497ae6519e691e45771fe2b56d448fb48d3a5ea852d0d189aac8d2bf437c92f334a0a97014d52d4661ac7141978669aea10d797ab25199abd808c70fb66a5eaca46b6c052d4e866d7d4f578d72ccfb25f0d58b040d7a0d96028696e8c86ba3ac755851bccab35df6a4cfc48df217266d3d6348c9b4b4cb3e56597a9655a3b371f26b9a29fa6a21abe9ba5e91a5a44cb935d3f4d5234dd2f26b2d60a3ac5 (by decide +kernel))
(k 9 8 7 6 6 25 0x1815097a3494a5cbccb70cd2b6c679c34cb5c432d0da092349cab29481638cd25ea1215451a4a55c5e69597f5c5fe5053e52572256b89e749434c727c28cf366ab522f922ea9ab23cd1758d1d95a460659e6c6cd31ca554d59a08a0c8d2751481172b7246a697aab923cfb34a6d2e6eba88924e9ba96c72bc5741cc13f575a191d3fd533cd2b9f86b942af9166592357d6e4cd0417b41668d61858eacb034d3065f010809f279bf4cd5092e558ff48c80a15826587fc0480b05375c4d74752d2464f9e69f9fe979ae5663a96d3d6a465355c53f4dd2d7d9273fcf34d4232a19abed372332f26ed7b5848d375197e3cc06ba2028cc9d2d4df020b380956a127ccb25ed7112a4c752d45849d23a5a87015b52f8b83ee4e91a5e9bc05354b5222fc8532c7d1e4459014b53749c9f5999719335321f64fc6552302a1096dc58e9aac695d249f26e2be9a95a5e838a4c8d373ed193e59b0156a743ed2393a5652e6e31cc1978b317e6b2e4cb4c85fa64aca4697966c12465cbcc2fd832b13a5488b28486ad117a289251a7df2c5066d055f536469b90a283234de962855e31d7e474afb1d560fd296474150d6aa29376091d9f8cd31de63ce5631ccb2830d0da4297a4c973993065e334a5292334cab6a4ea2c057121aa4a8af31413ed965eab52b1f7358cac4404f99ba5696a4e22f493e66a7f8ab2dd2d3fe26404fd1494054654a826085e9695f1741cfb28b5f44cffa5848d56bf2dd13226852267ca858b35cff4b5363fcbd4b5354ac9f2d4b72027f9016393e95d2d536590135c80a565bb1d1d4b6ea1f256a268e93ea34b480b2e5ed1 (by decide +kernel))))))
(b 121
(b 139
(k 6 8 4 5 5 16 0x2759a973045916c12f314dcd67ea8c649f6918989375748e92a5a8a4c66e439fe10acda0acc8e9f65aa82243373ecc9505fad72ac66a56af2ae7c982c5 (by decide +kernel))
(b 98
(k 7 8 5 6 5 21 0x80a1ad31a29fa6a96a727ca82899424c84058ebf34eae3f5ae31cd3468a1868bf34cf97da8c3d50d44d8e3f4f932535436ae53ebe9faac699426b8d71f4993599e202d32a53e0ee6b93e6b15d560ab98bf51d5fcdc3fcf5638bf3ed464facc304fb639ae34cf5326723d66e54899505fa28cd3304f5868c93d65a21a1c8e9faaf (by decide +kernel))
(k 9 9 7 7 6 22 0x429ae30b1c4dd4bac9127c97264a9e95a8ad11fa4c52f4651d2acd34ba6435d825cce4cd29e53eca53e3a3f63226efdaa95d52e424756a07daad8e519734d434b59c8fd35d1d5749caba5ad9682a117e3393695a32979a20377dcdd2f2fcd1519375a52b5754b4c52e2628cbf5325a8639a7312d61a3f51d57531a08c735c6d264970c7669af412d58134672bd18e8691d4852e449828c85ab36724c4d748539564ffb28fd52d690b566a975d57cc15acfb3fd7a7aacc7f88534541a79564c6c6334ff464f54850ea2842d3d213352f958d13d4d32d4ab9c9414c4ff474fb3d4669f6649314e52f3358e4fd3daf4923a1edfeaf9732d65298f1d9ba5e3fc4315cab6b96935cfb324f94e47aae7375153a1aeb2a1a439fea12f4ad3d5673f0d34747ec8e9e484d79f92eaf87b2cc9523a992d4d709cd04ff63a1c972babc9ba9e6691268a92173375a6d6bb8a4acb554fd4f979374669a5355da585fcc5372ba7f95ea28d4d1476835725e2028e99b4f5ad467f92e285a23b8973d83f692a6a5d4b19ca12cc80a1b4f44cfb3fdae2028ca1a9c9fea2abe5aa5c96a2698a728753c96a1ad7bb8a5464f912d66a3ab31dc6b8c643a324354669ac63f5363f4bd5aa5e6e34c9ab267ccdc7f9aefb2fc35d3780a42b39f91d132689f3315148ea433f11d69cac9091dc7ac6b9cdc1a34d5c9ff191a25a9ff6b1497ecd45acb44669e4656a9f8a596ad69ac36aecf (by decide +kernel))))
(b 105
(k 9 8 7 7 6 20 0xa7c04669729590e4d893952a14b4852033963d02cf15d5ac9d49c50ce4852267ea659f351369f98e18e9b2fe62598b528c999c8a7af262d650755d4c1527ed353598898c04fd5aa9e3f5213154f9f9014856944d4b4d4b19cbfc5169e54d3757d6a515fea48cf3fd9a2ba3fd355ad2e4053e25d625499a99434b59085a8c94c897a4ab233d9b012a4143214c8d296952c50abc050d2a54266ae6629cc74ae92e93898a0e7ca65354358a5254f6b4a7d358180890a6293c04c515d3149d336426797eac8aebf507464f94cd3c65ad66e2babaaee3cc04c55fd4b202b52428c90198a4e9aa6545588485ea5ac0673231825a87d464f954dfa24e63ad6260871ad6aae9830d264fd4ad21b5890a728728ccb0f935890bf4ff3e6ba25cb328cf9b5a72994358a37cbc44d425c89f2e61a7ea3a44a562255a7f9272157e918855750d52d235e4fd24f1d14533eeaa59475780c441928ea9495304a37ea0e9a8fd4894d90a72325211fa90be4352a5392e5328695d246cd4ad594fd692ac3f52e3f58e83aaf4b0ff4b98e9fa6e91ce6034125a3b901939fa9784064e57bb90133cd619f2f404c749c93bfd2e19ea290eb8a5d5f4062223a52a6a888becf2b5279b946fb (by decide +kernel))
(b 125
(b 88
(k 7 8 6 6 4 18 0x6b9a2a312f518bcbf33c2634f2fcae3f59e9a98a10b01325398ea26335fec714a4395a5c99a1a25699a3712cc521cb917cc6404d144427cb7918bd6b5197a31cc15587fc05669718e25e9cac6cd80a267fc6447543669496093163a6e7fa7231cff4d58a8cc9c35e5eafaa6639ff3f (by decide +kernel))
(k 9 9 7 6 6 26 0x16689c7552b716ed3abf01324c50b751966629533717a628a95b90a912fc8c92f4dc65ce442cc5192fe02cd19a1fea5d3cb30b3a497acf9898a059a849580a1acd101315f34f47672474fd9a91d3e65a40496d64d732d4b9bb1c474a4aca65a5acd4469e7f98a2cc3e428e63013248d66a965498a898cf476734f6393e978a31174f31dae0ff67a5eb314c7328d0ebf8b74bc9f1dccb3fcc7bb891a8c5318ec527cb39be7c28e467fa3a5c99a56ae28b851c8cff47571117172f5120f6a321cc7358ae2b54b15ca4a8a21cae51a25664353e1466598e6b62c9c3fd8e3fcc531d669ba226b946a9cfc28a8916ebaa6267c360213191a87014d4d77e84dd9a6ba4f01638cd2dc7335cbf16ec727c6399acf172c58e891c06721a2fd315522ee93c8e3248ca331448d9ea945e221d56d504d74bc31cc591a8d820a1318a68e96a88c05feb5901345112a4c531ea633d232dc35a8d6b54cf60bc8719a7f90a5f98e51866a1ea69f8c6a5a24c559a5c9b82160267c7487464f91f313638519ae6b938c188851c04c18b937444d75aca39f8519ae1859bbf50d8e96a43a235945d2eab03069a8ba4e5a9fabf80a5a5698a050d259a5a9fab69330133e3a3e66a14265c05920ff52d37a6c052d4767240535474fd2f4246a352e027ca852d3d81fe97ce69a7ec05358c8c133c9cbfcb52f53f21e220f955b1c88aeec549ccd8985f8e69196aa5a6e979829cc053544d2d44420268902732dd3544692404cf4c992fd2027ea9288cfd229d (by decide +kernel)))
(b 137
(k 6 9 5 6 4 12 0x27df27ec64bf35c7ec9c6ba4eaa98f2d15633c1c9398f0d0c15b8c753d1135d57434d6085a0d552b4757e57c7ea5e83b465a2fc5fcbd1d214a9204ff4c992c5 (by decide +kernel))
(b 134
(k 9 9 6 5 6 23 0x25d22cd65a4243946b523432cd748af466a5448d8e9918ea12e45ac742b3492e46d51956938d731ca11af272bca0b2d17324ab179272b93732d418eac45b5575a91a25d372eab4b3f234756e1164cc8d6b63826321574c191b1d574f2727ca2e88a4e8e8cba098e097b2e7290ad4c92823354664b1ceb851425c95e2ba229fa728e8cd305234e4ab15d622829cb352f3f47b31c3259a909d70a98acc55a46282b32dcab508335fb415ad4f5e94b0cd91a974942949888ab58d82a685598ea355e625cd116054954e728916e91a6e648c95785ac74cd1929cac4334a32ad425297a8963ab450a3a285165e88897a305432f63d5f51a86146cd4e5113f49ca2260d3d798c8304a5519569b8f2b6a3288a427ed3e462847750cab1434dd4659ada90c8eba080b34fd2d4ad4ba8d572ae2e484f92845a942c126250accab31c52a4698a235d3f65a35d3165b3c48d9e4f9665ba2e658912dcd717353e026bbf463aa6962470135eb2262fdba8b31af4b468405826b98e8eaac0d6469928642304979f25b9322229796ea32cc9960cde7232c8b98e60b5d392cc59a426b9424ca729f41cad969232dc9945d4b4bd92c5 (by decide +kernel))
(b 131
(k 6 6 5 4 4 11 0x91c75210975792363932c533c6098e58b02101acb44b1939215a87cb1552a587ec747c9fb352d4afa9867a3a4b27d4149e86ab (by decide +kernel))
(b 139
(k 9 7 6 6 6 24 0x12332ccf8094b62a8c3d60262acc48d6a9b26e2252f4854248d374693aa58f2285924052b4c59ecd23a889235dd7f50cb532d11515414ac48d213d57223b814494a408ea23b8116efd15ca518d22678f264b344c523265464596695b060223ab93445ba92489accf224485118083cadccf48966a0a56c13258a090c751167966b891264a56a0bf5524c4cd484cf0e53a2ff014d5632d5413f4cd7fa5c3e6c688a967f94698a561965aa9755445412ab314ae020ae40ad667b04ff324cb6280ab48bf59f35a1d5c445015f99a989ea5498a296c150d231237acc51d08b66a4639b3c45b1418b117e982a9598c5405231f27eaee80d2d5652cbd5354548c88a5a6290e9117a599ae5aa46c4a75353e41495fd554b80a5acd0a4cc4c552d354b57e6b8f935d0167b0547270aaa9f215166ea6a9248e824859aa5921524bd3354d28d829592110aa34b48b2cc42ae46baa448cb390a4e57166c162abc28d2352e02909fe474ffa092147541644c92d52f48a6a95891a824c545475415caf215a97214f5648f3016692f14b4bcfd8098b1103f52ef5534cd80a226b95f214d54109759b2480bfd82b1 (by decide +kernel))
(b 160
(k 7 7 5 7 4 18 0x3f5453fd4308d97a3abf91947546b8996afaa615e65a56b73fe8acd091b24bd6266e7faae7cd7448dfaa2abf4b2971102cdfec765a6eb29465587d25e7f973aaad6cd3e4aba6a23390559a31d4c48735cff1215263a95a8a6ba635d3e4afaaea99f27fe05fa60859bf4cb4065e16ea9a5e609f2fd3fe229c848dfaa3484b3444f92e4af3fcab57e961ae9792295996fd3fc65b2552c5 (by decide +kernel))
(b 181
(k 7 9 6 6 5 14 0xa331c51966167378eadc4dd7a6b8993f4b7599932f17a6693e5796f5f146293194dd11809ae465114868a26efd9a8a34b8fda690163b3c42a8a93a9a7ca6a888b757ccf2653515eb39b84bd52b364b145fa5e9f98aafa722652eff (by decide +kernel))
(b 98
(k 8 7 6 6 5 16 0x143232fc07990b463a7c94267aac45b2cb33fca94b412155cdd3132ccf91a5e166af33c33d6697a2ca1a78af35ccf3e5a21a3230b998d34872f4cf246af8a597891b447522cd66797b1d0d1678865e90e9135d4628ca148d2b24635d6e2897a8895e57d2b54d56d196bf467abe19ea118ebf2366248ccf4455f9090124e5b69f11534574b94460295cc55659888a9aa32cc29a55bd54568d5d68c8e720cf68a9a3a96655bf65a33e6a7fb042ce422ae7a9667cd35822ac59956a52845289749cc78e8bf48c8cf97e9029a8c131dfe6599299 (by decide +kernel))
(k 9 10 7 6 6 24 0x16b2f16a68868adcc70b72d5fa9c9496098f235187ec8d66bd29ea295eabaeea19fa2f44e6bb375b5431798ca465e89ca432327d1968cbcf95192359d3431dc414f98a72c75dcfd9193e438e63fd6660a6e3dd7ca18fd0f56896b214c457643439ba963069e9ca9a4e4c70c768d0cb3afaac939ae514516ab19688f94455f246668bd97bf56a1a27fd35655158d564cd2d67253d5f35c2d64664b1c6597acd8e855cfd7753eba3252f4653959d4c52a3a6b95e31d313449718d434e47335c4de427eaa6b6a869c8fd4497a688c7588bf4e89b97a8cbf5212bd8f25cd735a8c4de629ca425598eb6acc7ea96a1a72b59187ec9cc72ce5e2cd0e17f232cd53464c906bc8c6f519667cd353e17e5ad75fe4851934413b2390c7596991fa8ea5a8c9f29390e334c79b880c9d1d35d373183363b013f52d202bf98ec61fa63ad566123492f4d123255a3a59a434d444a7a425299a26ca533468c863a4c5214447d24eab48bf6461670128ca79a37364c68d0c2d4b3335012e4ab7ec76be4652d53d110912ae027ca324664e4051d44567731fa1b4c6599564de3b630ab9f2d1bcd0eee0ab5aa8b1d3053918266d34203273449b31d7a3465a9aa32bb9ae7cbf6a629e852f5117f820323938ee43b1e6b9ff4f50d7f24f772ad5f55c3451122e5aa5a4690a5c474d75e56aafa93354642432350e3a93a327caae6bcdd96cf (by decide +kernel)))))))))))))
(b 136
(k 9 10 7 6 6 27 0x4052eb9345152ccb78186ba72959228a943655498e8b0a7ddd354b9665bb2c45840d153f54a8b5a88b2cd5222d2214262a94b94bac41597da958e4f8e68188e9b8428e28c942455523b96f032cd1628a9ac0cb32c5961775a98efb2ce8640cb3465373ea1c2a4911f6ca7ea542d606599429b98e938b30a565a024fa4e5c89f5995a4bad4c616a6395ab3244ffb588193e80ae52731c961275abf4a12dcc74c6474b045c0d1d244c7549ec4596622cb32864e988fd3e868a2cb318aa58aa7425a8e8ea86ae4ff16e9145824f034f93a439feb5a2cb37eafc5ca965f8b99194b399ae9787ea5d573fcd72c52312eabcbc4b97f2781b04405726392a8e9625e51552d750e64a98f235ac8b489030bc5b5f9aeab0a5bed8223ac722d665884bd828aa3b3731c952b2d752e463e97e9b1018c9f240d011f50d3455d508d116e68a623eb057e115465fa81aea96a1ad73fc8aa034b2fc4ddae6893a8e97e5496644a956a1a2c11125fa322792ea531c428c2589426b95263a4429f01989ae9b9186396e8b11c6b32cad26ea593a4895aa535d56a309890a9b2ee97808ce2c5221ff4b5693e18e9b244b995a3a28b312b65e5f8809fe4e94a8722a54a7d1d24e0f3275e4a54f9fe5ca44c72ac7fa3aa317248ab56ad30c134d72989fe0da97569ae305223fcb348d363152f4c53aba85c6925cd2d2f4c452da7ab50d23549234b5374c4ad51895d2eae34d63294892542635769a6c910bf2e5a697a5c60d0cb1a6e6ba8c6bc8e031704bbf50d35d3fa7a8a7fa56638a49f295ae4a13fd6b2101ed524293ab327cd77d82e65b194ac9127531284ad2fcc72dc775a94f558b727ebe0ad63bed3713 (by decide +kernel))
(b 144
(k 8 9 6 6 5 23 0xf39b90323aa33f49b214b3979a68b8565e73734d17ae8a1c75327cd5d193fd234e4669ae0a1215e7378e8bf8b917598bf3d8afc75561bd172053969869c75fe206d5a86913fe4749097c75451e49950d394ad193e4ff5ab2c2166e69a470d0cb8bc946ba3a69a8629a8eb1cfd0a368cfc50a066b93659a32cd4bcd329a97c5e92929978d24a19a42cc54b6145ace4cb7c9fa3e4fd22c8552e7e2e4cd34d134c93f869373f52d52d454e4434ffa79fb3f918fd32d0317266c1eb22934f2060b92cd16fd5aabb5734c4f0a19ba32699574649b28cd37edac34cd74b5fa914ac2d4c15c8934597834d3a8ca8a5ca6260abaa14b5373f4cb40e6b65 (by decide +kernel))
(b 151
(k 9 9 6 6 7 24 0xc72452713966a2652a4f0d119c88f9c0af4464d752c85519fa3e56757182899232d1137cb450304299d6a24e40a5d1719c5097e49e064ab349b9033cc534ba2e93a9449e067d9822ba6e8ba4481adc49d424b9a2c7142d71f640d6a5b98eb34582d4cd8ec8c91515394554b12ea6aeeb59f2850bf48d9a6b8cd8ea2a628d663932a106b50cdd195188aa8493c0c8aacc2654281a8c48a5731146a4c650e16f0314c873ccc735c4e6067998e6be34ee09cad59a4895a4747635a8cb935cfb5e88b96c6699c5f2646b23a8540cbd294335428197a87d5c04518989330d45466d354552ca5112b3809f669869946bd8c9011e659a926293253cb927cfb86a8516059c07467e9e695cdd3552cd317b19ab85092e6b9729abccee2a686a6a8ab065a335152e606146c134eba5352b4650349d559cd942cd6a7d85aae4a3464f91de6219aa335d82548b935d31091acd6a60c048c8eea54c880e34851dd2d3ee2e2c65fc04f94b4d3488b920640cd71a4cd808f398a5c2d4cd81afcb72cd1673079a327ed950153d0e28cfd3e4235774dc231cc294c6589723992ac180bec14301464f9274a97da2a7ea2d2e3ec60a2d6e4042cb192dc914d51d4c5f659ad6aeaf51523aa16b8406634f3f51d44d8e0d77ec65310b10fd4ba72a2b04ad2ddf6b5c051331cee285a24c4509a25fc545f9f6399730119a50b5d32264d10f35751d86af268a844b8ae39aba4cafc3ce9e68d24d3ab835d83190c1a7c55493465a1826bc34d13f412ecd2f71a334c14e5152f43f52d4659c062e9b1454e4632dc8ede5654554b4ae02cb (by decide +kernel))
(b 139
(k 8 9 5 6 5 17 0x32d1d19a19b6b4f96e518cd489fe56be4b10a132d25315f26ba5656972589a33915766aeb3109bb351d1faa1a6eb34f956156b52455d17b2553459957453f6961425e949cfb34b947498a96bba9eb1a4a734d85c54d66a96336d7494594b454fd24e5fa62525554752550ef2a10cd9c966509365fa3a98af45ea9337519494c5392845895a37d14fd1752fd4b17e56c55315e8bd5094aa326228cc1a48a3508c1474d1554d348a8a23abd7ea6c50ad43354ba4a2cab4b93145543ab99701 (by decide +kernel))
(b 142
(k 8 8 7 6 5 21 0xbd3455740d2748cd314a5d4ab31ccd525421493c966cd2e47b35cab1595d4b3589565ca9440c856695665a7d161314dda655ac4bf05ca859a62a06659565fa2c7d344b54b85cb345269e7f98e970b766a2c7d494d14d89fa8a9ba2cab04deb29197ecd5a5166596e55a8417afb285536552566a6c2fd169f0cd3f5624f87db353655996974484dbf4ff13f2957eb5184c74c863af5435e4850891e6b2928a121525bca62cd4a868a6e5ad64cd0a1919568b247754944fe2a7e9366ba6e9955426f232da8aab9968951898a6ed32647d344b545469a7c40d3e4c94a8b206b732c1454dd2efb22cb76698e9b17eab050b34d31f5691e4d1ac903554fd48d31214d1496f2950d3acaea66a4a565692fd124caaaa348c0539 (by decide +kernel))
(b 145
(k 7 9 8 6 6 21 0x61cd12b3255e4cb3f60343119a690a4896ac4aea939faa98acb5c0dcd3ac8a13449952cbaae6aee369aa9a4a5ca4f01202fd8a853d9abaa96c295a4c9225f8cd35cc186d2525b2a6b3f19aa484959ab9ad260a32a6af23bc04fd4d6b265cdc595e7454b4574cd0b966d352732c60ab25cc36ca68a333104db1cb7214ad66a622934d565035fd435ce7e565159ba4f39 (by decide +kernel))
(k 9 9 6 6 5 22 0x19b4d63bcccb2acbf2d50334d572e479aaa7fa26929a6839012a65bd3d71345253fd1341e8af91e6256ff53d454942e59a7f95ac0c55f268cb495ac6c0ab2ae93e798a6aba92d2cfd0cda69fb495a4514f93357e1f2aaa4acda6ab36532e02133715f62b310fb2d4fd5a5194b507456630d12552602aab1a96a9a95ab22142ce2a80d152d25634dfe5152d5c88aacb5348a848ccc5f286c9c98a4a96863d345caac56a2a80acc245571325acb0ad2d49fb2a6280a8df34305ca4af32169a0b2ddd578a9ff4d051b1cd389c941a65fc56968c8ad5248abcd432729a857c82cd7b157e854df36598844e4a98be61b3f098b351552e02568cdaca4e22a968c68195855e6292a32b4de5452027e97e52a1b654b5e737179596923354953c692154b8aaba9286694628d7acfa96acdccd1525650bda5a8a1a74f52d46ffa6859b354d494a356452d5f1667db36a63369b150a499afb575255d6bebfab289d941a6ff564cd8aa4a5596f3f27f3149c66cddf265a0618f4f3e466a27534dd2786ce409baba7e9731cff21d1349de616af95687c937875dd574dcff2b6c66b8c195844cff49e9265be4c54888995a96be5316889fbe6720c19fcc418efb28cb58aa8a2856355662156b5605222d4cd6087fb064aae85abfccd41d0d265275765a65be503182fd125305426598aa4a2b39b296335 (by decide +kernel))))))))))))))))))))
(b 147
(b 149
(b 125
(k 9 7 7 6 5 28 0x27b15254f70f345927053e445d47474f94894a56b4c4fa0a488923da8a28f1547d057e8ae62a829a9262b5412947ca84035a85012f68e37be62aa0a0a8711e829e69f04793ef38acd482a4c2028fa399ca3a8a21c9f8aa7b6b14182a45a62d71f81880c0cd308f24da7153463a11e9e982a4a5b47334c55dc9f60e2ec305c983452451d4640a701bfad717698f6970fd4155940ce66b962ab20a8ba827c9824f986339a630c93b589330cf655a06bf0b930ccd4c43362ab1be5056997e336860d38bd251f3372605aa4c6316d414e5692451ed322cab9f882a7ec9a2ed317efd4e8d73d82862a8fb4cd722d1d45d491ed52214d71e669a023f58a5a932a107ebce8e58af6a5ac6b5b26a099a339f31f6082860a4aa02fd2d4bf5e8d324cbf2ad2e34cab2f5eea7052bce026b99a10e378e635a848f06c5b2149d19a58bf54d1ae619424c9a6b9c152d3462a81879a5aa5202978e88ac04b19a861d1d6315d1552c3f25d3534e3e3f4589a7154d51f475492fccd53b1c79986ff (by decide +kernel))
(b 139
(k 9 9 6 7 6 25 0x12d5cd1cc55acf355c29a227c9013e5112ac535252dc997f5adee569e69f2ae31a92c6901315f28e90182851d83054d58d3e622aaa9ca3a941f2c57ba5c98a822aec54b5f28ea033d0c529cab1ac537c92eaf0b579822cc4a5698d3398d35794d2acc534ca11a6a512f317bb2c4b5194146b2d516318ce3999666962d7033a44cd254ad2f448c440b93199a67c598a98822c151928466c04ada3a9c33a5c82aaa8ea033d2aca56991e65a86cf27a33e025794a13182b4c50bdc9733d96b1a267cafca38a5d1c405425fb3d77668459564fa62aa94a88a265fd1c80a225fa0a55b3da60d37c81e5a6f9296025fd1d5e1827ca625fd1ce64f4af20298b4ccd2fc69a624097e34cfd495452f67b7727a80b3d4ec30829a6cb156a1b4932292cb5298a34ccd27d727ca22415fa0b55098ad36083e68ad350cf34b85acd6673cc530315a67bd1e02cb244fd3055e11e39bdcab10ca927c9714d2d688334d30b580e74cba5a84c53f4d150d05618a5a0ac33cdae0a1b4b4c0a131c04f9415a6b53f46296c6f06d69a5c889f2b497a5091e7e9aeab142f73454e202f730d8b3152d34c28f4965b34c13e57e187053dd433ce631522a0a71acb57e860da4f908f5dd6a82c54d74595e2c2f92958a0b519a3d9f4b19abf618de4b9ef831ee2034b2b4d104794efda597e11180d2d052b4cf115a5a5a67a0baf45a853161a26262f730d1333d192fd561eea93058aaa860b0ccb335ae2227ccb555335192970157896d2cbfb192f5b (by decide +kernel))
(b 127
(k 8 8 7 6 5 16 0xf656a7489296c54dca598a9b926cb2e6cf0c366a2c3cd0333d3756c9365ac413d82a3235982579cd86a70c38ca3a8394ec5a864dcbd414c12d4cb24c5b57aa701105ae890c15198194e9704167f213f4c5286b1c0d26143736195e0f39099a2ddcc9753840642f347e9651d01474cd3f480b0d2d445163354bad85b0f3a3d2d2d2351f65b1c50d3d8188ea428ca92cd1ce02c5a622230362864a22c37e84059268a3288abd4e27afd40d533147b405627c982bf (by decide +kernel))
(b 169
(k 9 9 7 7 5 22 0x33d0127ca3aca80a3ca28fcaf1652bed6a6c555d4b51f0a6c7d1f412033932525058b3e3209bb3eaf5d53d414944b0b548aad6b809ea52c7433cab5352d56d1e33caf0af315564b99e6694d2bd494954e8f8aa62f911e4c60aab810ea3ae56a62a3a52aae185228f9ea2d5393054b13c6325d4e8f5590525d5b1e4af4551d29492bd56b4f882a7d7e0912e60a8e8fa6758c44465111f525699ae4148c95f152c4c5505fa415ee233050fd8ea224caacc55249f3deb624b05669473ddea3de723248aad6a6a86aba7299314d13d42fcb17e9ea62c466220a8cad54f34434d6a68932245564fa4a8ca6b151396996a4e93e971fa7b99a4fa948a8559fab588cc6024759ecb105124a7ab9055aa8a18af913e4996a4c99260c14bf7e9251418fa2298c154529449545414cd80be40d6b57cb3a8f99a82a6262aeb15222caa3357101219051d4f9254cd51d573590510e5f94eab9accf6b69834cfd2fd434388e48c54c91a71f1975b0d37c8f624a32a7082c557ed13055e40466c554d023da7018aad45f94e88a0b632263a232cd254bf22a92a728cc141ac66a0a8f456031d0218da62e3d774151e876788acdcc94b53911eabad669cc52504795e6b2ad426b95a4494e4052b111158299b1d50d8ec3022a9392a827b9158eaeaabb4cfd3455604168b016995e88a4d861a68a99657a4c32cb1555a6a598635aac9f5a8c322a5fa4d8e66892c5549504f5324f92027ca6288aaab5304526029aa6282aaaa0b0c9f53869996a6c5434cf7346031d32254a8af9678a2a6b695d555524f9adc1c1f39d31d318a98a20ac71ed353d4f933cf7107639f288d2d5713 (by decide +kernel))
(b 142
(k 9 8 7 7 6 29 0x5495e9fc0c3251e29b4c15e5093f01445a67ea5b1508f32d55559ae4fad420a6d699ae7ea0634cb53dca72bc6b4fb347aaae658de4887aaacd38199ac71a6081c44fd62a2b215653d20701464d7558d34fa94558cebb88e9fae783121a68334b582c851112d5585d0150597430f71dd5531d265793e295a6c1afc0cd69a0a4f92265a848f2f4fd4641750cab196479723ead4af29434e6eaba9f974994f50d03c18565a701534fd525193363e28650d6980a9b054b62a27ea7a870146535554d14b434f17374e8455a6819fb01629013451f9e8699fb0134469c84a1a3e6bad53d53bcc3ccc5455432fcab3de024e95234e22c19ea9693209f69bcd611ec9950cab3dc2ead3a3c84972a511a79a21a32124296a2a88a4481a0e8aa02a5224a933490a658e08f4f9e6a7a0ed3538b4933014854f0abac2a4d754347d633450380a22202d34154340c9d216429308faea9e29a0eab10380a228b4f481d556a3dd01658699968198e5293301524f59296956cd147c9293f5aa3f014452d3d632cf1fa8199e4dc9d50433cc56994a66a42a1a2a0d47b274cf47d05509e469a6466bf60219a34d03678cd52a86321a666c051127c6f4147ea029ed1d9208b24542a1c051f264c94486291e8fc04c94648b1cca51b48544480a23154b57241d156888cab692a2b0520afd1fa8299e1eca54e9e6838d38a912ab1a73707ed1e428f99a82b253d54919035a3ea1324cb66a7aa1c04fd1423e91265972acb0e8fa867ec54416025ca866baaa9ec85110b239b5e57a869eaaabf20282901818aa9f5fa9d5a9054b5113f51519eb1c847ea2a9088b4b6878308f679e7373358ec3 (by decide +kernel))
(b 154
(k 8 7 6 6 5 23 0x4547a9137c95681a7a52de64a9268fd1d07113699fa11f154450744d4b55df28191547de61fb131f280c552d47e8e47d0145537446d63f42934b5654298c550740d551f31f4f56ac308a8be98cf5fa9692a62a3e819ea88b5c8aa0683a227ab2c69a0652d7ac1ac48aa6e62a06c18f645ad6559f22c455983013146993a96a02888f6f9a3afc69a06899133d4c117d035590144d869c880c55e6c7079c54c37ca3e81962cd3dc0f5bbb4e228a8f9445034e69e07cd1ed29ca9e98c4d154f5573ced68087c9629e997159b9114554b554cd4c5011ecab0fccb5757e4460e31da22d6d37bb3c1ee89a7a68b3cf3b4a0266a7325 (by decide +kernel))
(b 101
(k 8 8 7 5 6 22 0xb5c449350449b358f4f42630580869c152d8a98a83a6ef30a7932d34b62a22b5d1a67ed3ca934525828d350cc38881576b69c14fd444c352cbf20b1934662334d35283f52162c44f3336823cd113f54134434d114962aa6b1555294d70aac1511699fb3150d623f4af1fa68942a1c044995e82882a2e8629a8a55aaa6bac433526404b188cc56a29701143193d4d72a5554b4d111524cc534573799a7051a62da963dc441431149afc55d04345564590569cc488d0d8f47055c1562aca5a9ea92689a67a8b152c0c0ab81a2515a6a626994a5042acd75aa8254c15113f4d114a88abe8e14aaf40d412258640d8e2acc3a5882ad4994049f1213469a52d0cd34bc7c82a9a1b4b122cd108ba3a73115aa7a7aa02cf242bb8b935c499ea3d99e81c868e57a8283a3ef7 (by decide +kernel))
(b 99
(k 9 7 7 5 5 24 0x30642a0aaca11443f4c14b50350d563d90f113cc1e6fd40cf52251114ec12d5255588996a369129299af344696529033797e16b05699112f4f552c79d04cd98ac4c32428ca82ae9fa4c4a29e690a62d350d0307ec65e6a5a390544482a8e799fa3ea86c1119a3a82a519aaea8b3161c04496220c5acc1549534f590a8a0a77ac450330d453cd4d44d25264d19c90553513989114c65a06dacc15118c99a3153144503808486ba92a9e486d64156244505988ad80b4c92dcc82a32568a6808f661a86ab334445a68cae6899861ed5668d2d2d2668e2228198a4ca932144d733d423e0a7aa23194b537c1b3c4960253d4d55d598ca62839010db19098bcd07508da559a2a695a47aa44c5e6c529eae9526198a68a26af262ac898d654d50aae51ee65ea660a263054052522549889212f5492228741ca3ab250a0eaf44d4d295a65f8c39b851cf398c165b1519e5dc41e8b73535867a96b14d07455a62428ab4d8a968b5b3e735b1562ad014652d5cd4566d416192e28275699055554166d474647319e61b4e231f (by decide +kernel))
(b 95
(k 8 8 6 6 5 17 0x4553d405410d3438de5adad031572850350cc590a2a8986d40e321658ce2d554dc6d41d43314854c52da6b3c2bdfa9885e95a67454af69a5aa1d1c25b4727d0769a0ac18f60af2968ed362b16558b5b3c5ada6a4b067e8e6c34b47b2ae6219b3d33d2d40525bb8cda1be414a7cb0cb15792ea196a286a4aba9098680b3cfd81a2a5dd4705aecacf51d3b2145451e4280a2a5eab55d304829f2b5aee9f05299e8e83cb5a711 (by decide +kernel))
(b 136
(k 8 9 5 6 5 18 0x18219882a832144d4b244b5304a740556c316c972c420a96aac4b556a4aab4767a02156cf5895e9b921465494052f03024ac5829f3479692d0f9a3ad280c9467a8e80a84f54e896b0d2519ec1202b55e90140d2d4847aa0a808fab9ae8a51f4bd2e55d3d482c0454992c54e4a3cb46196a64905809ea9d5685268e98a721ea82ab2549b59f5d28e6355d1d59e3060207ad757db2b3e729d12567986ad538569ea50b27474e4c38f85ed1c9d41ca398a5694281a0ec7c9562d320a525215651f25b472ad6b2bc50a9ccf60969405494dc3e4db4b2ba56a925ea6e96ae43e64292a5a20f2152d2d41586af295a715 (by decide +kernel))
(b 163
(k 9 9 7 6 5 24 0x15703454304cd2bc22cf52e4932bccdabb4d1590a7a89858c14cf534a54541e48f47da70144cd179a5b5d3e4314f92428c99252a26af6999e68882a32aaaae5099ed335d133d5493dd621457c9e6d3334d14057b5e825956d360c942ae0a79881a4cab6b9014945ca2c48519495ea5ea06ab98b285034f555315e6ab20a7ca7aaa92144ca5454a15564aaf1f3316984c96c8b3153f6b0a14149d294ad0ec7c87656a7cb58d6af6988a95f0544c69b3d4335d562d6d3cdd3c57a5aa4a7a7ba6229aaa22a80be54213f05554a15684155a16b8abe5055c9228f8da52b4d9b27d4b1a67b8daab678ab6bad47c889a3280be4ad29447cc5829ee8994aab09382972899f23594aaf169464ad2e60a52ac5a741022e0ad77995d16b8ca0262ab29e862dacb9234a94049d4f4b5455170512431636b3c2e69a9ec55010b7133149fb5be422b694158b554f51eb31a6aba80d3c509e6ae9ea80a7aa5aab2520a80a334119e315594048b49448ac51f5060a24ab5a611e9322ab921c990324da5496d26ad12c112674999eb13048c9726090e67a1424d6260992c591e8b2bc82a3227c24cf52d8d6cf47896f966a9c8c9923047b2bd4e9898aa099a96a06232ab2754f2d4304af79a9d41829f27bbf4454e64591547d035495e5a99a4645663256542b0ae79d3153d50d3128b1f5060232450a423ca62488204d6a12149314d3a4593d52b4c27aa7304f314da63f592a9101455a6cd4b51f1154f44b6999a8f86b12cbd3cd0162a5a7eabc183195a4998a9fa90a96baa8a5791547c895ca026694b56ad5f2c3 (by decide +kernel))
(k 9 10 8 7 5 27 0xaea424bbccab41c53a6545033d01b2c84b94f6d68a9454e45f3057a9684ea3c99bba3e28a9ea7301ae93d55d2d92b4c569a627d3223ec33694e34eeeae880c1d1960c99929aecd1014551f698f6609160a7a5c049d324ab34d55296559a71f0f969cf464b14934dd86af0d336849b0cd74c94e4b8c31ad5eb5232515433455d4b63e9ec0c8197a96b1ec1a0ef72d61198198242a5a6d2e4c55d53182903335ea1f2899627ab4d038394a34420aab655873988e66b0c20a79b24a561abc30e0ad30abb0cd73e4cf64d315ac5b82a9c206cf829f2414f961841606c3608ce5793169aaab552e3e20a908b64ba96fd3d50333c486d661a3ed32d5379e83e542a91a634cd725c9f44cab3cd5d498f344ae434cd7335f2bd1a634ccd5c97aa7034d73611b5574b4a14f60aad0d355d1f7cb1490a3214ef94851f285a6484fd61abc52eca96a923ceb230d2d4f60a1a7611f4895c4a708cab6c30525d9a6b88924dfab50d335cc54f60ab141c464af82b444f932a49020b5a4be499ac8f3628f35786f264c52bd4953b048ca962a1150df574de0a5ea328fdac07a9bd612c48582a6f6b6994ac1b3eb60f5b5b4d037bd344fe3e105486ee37c7c9ea433727d1952ca753da67ea260c524e3f053f45a99a8f94a98a7aaea72819fb0111f4fda623f053f53d66a9c4154f13619ef41 (by decide +kernel)))))))))))))
(b 125
(b 129
(k 9 9 7 6 5 25 0x404669ef6334c86ca4c723e9e98a2029c9a28c9674f8e90d464b08fec919e526f13758cee63a037763c9486197e65aea29ea58c99b019ea5aa2901a0851a2d758e9012033d275053152d0c3868ce5197e6ba0a7bcfc1471da0a1b4f1fb37b09053de9a060b0cc71f9023193a3d8de5096305465019cc8d43146549ee404b93dcd73a94f524f750861a73015a99a32d9211f638c855972669e4f7588d7292a13353a40461c65434e4b94b461b3461946649014ea844897d822468e96282a1a649d46b98e64929415825aa84cda691618719324d12d4ab4989ea4d73060ca61a89ac6a099ac322e7e1966692624d6aa122c5598f43529a60b627a4cc12ad2308980a2c80a0a89b1c66905548cd31d422a5169693a5a880ab5967f082a9a7b66956415265494ab114aa359d1c7b8ae698fe252a334c7f178ceb1a9e3dc64a6f29bbb06808892ccd140459ae486a44a522d4344cd30c72d4a35999669c168e87031dfa9cc8c63acc3275991a8e50a9461ad7450c77ea72978099269830d235763a9ca7f014e9013253934d695756b47cb558880963472e4d34dd0e2853d64d7d5554f2ad2666a4a89cd44584048b918f659d1d46649eeb19a648cc332458992b542a5a4888734d4a405634b901324912953a193232955219255d1c4167296a8323609239b85a9a67b94b472a497b5901a1a7c122b5335832f4f74e4c318332e471d8098a30d4d346520c994c351d69894c351d344fd5854144d52264692032944d413454a09f28d4d6197f0d44d82050a829394aa5012d45723acd34cc159929246c92cc94bf45ec05254e8b5345254051d32d23202a5274a92e4cd28cfd101669a6549821528794acd632f (by decide +kernel))
(b 143
(b 123
(k 5 5 4 4 4 13 0xac992ada0294a830509eca5414954d82a6a4563aadac69cdad13 (by decide +kernel))
(b 165
(k 7 8 7 6 5 17 0x45531324c10c18caaa6899aa08c37cd3427e0a2d47b2458d4958633566534cd63831df2b1ab65ab0c1d60ad3056be586cd19b3f2cd4611e61bfd960c761be4974705196a9915d8620a43b0d8e339960ad404957ca4a98905649968cb0d9a4bdacfd1010ea48aba64b0f4760dfb29 (by decide +kernel))
(b 177
(k 9 7 6 6 5 24 0x4e4993f5310f37ea6ecdaaa98a72bad25051a73f27a9cacaa682d5a6f3588fd3fd3f19020a8998cfde696a728c9fe8e84e5e67fc669a4055a232f3a4898bcd3eb907fc06ba7ea72c90c328de6d122a8c8c39894e3392280be480a0ac702b8961ccd319c573590ef31fa69b0cc7479f21bc668cd7ea3a4553169b0d460f9584c94e549634a37998e19896cd34d6630cf3186465e664a753f19c79b4d4e4fd1c16ad3526028ca9a9691914a3694ec3225fa1fb019b8fd9e8b5648fe28da2146f32a4a70ae53b0df225aff4653164c8f3f58f831e68ea722e4a514ec3344cb5bd4660c4f21d1d4e47cbfc1f280ab6c24c9525393a98b0ccb2e45868e3ccf99ca3a9ba7a9a81dc04c329e7e465013ba8c7c9fe8ca3a439969766901415374d53f32d8e4653f6b0b33f9a6414f92d4fd1867f8ee668ce7f0ce3b9a69f518455e682b0cc934cffc983ccf96199a699ff4dbf8808ff30d4705478f34b87ebccb534cff538c34053709f828b561d1d2230c96bd8ff63851bfc7f95cb527c4b08f829e67c8966686f27d473fd151fa3751b0cc7b5b046185abcccb2cc3cd867f31d1d18f3523c475865ca8ca3a94808fe8e94e82996917e92eab (by decide +kernel))
(k 9 8 6 6 6 22 0xb38ea8094ec3202b311d68a528c94e65992339293251d59aa4a3a7e9ca62538ce59879c64d196ad41b4535cd3d414a56196627f195256a8999217339992c3295529d161b5a5d370f330e324fcc94c513a2aba94a5a54a4a105a2a7e949d5935f539082d1575284b14fcbda392eb7aba27e75ad9254aa72b3dce02d30b14154d6987e94a82c0494a26ad0ea50a72911fb7b17580a92bda728cc7525a39291014ea7e94b0d7b3fed634cff5ec8f2ad929bb1c5644ea5a8cab50124583a39fe82956f9079dcd052eb414c55da38d39b8f39f859a62f39ca921867fd1c809fa96a6258a7eaa89556a723fd3254d6c619676b25e32404415a6406e7454e4fd31c4058663a75928987facc3fd66a34b4d31a6ada3265a5ca70f34fe026494ead5c816cfe9690eb3a6eb34fcb91867f92696ab497186a71525398e5192e7fa7416ca321e8e677cb34b9ad6558d3618e6639730ea508c37ea4a34e02a35ecb589655a2694986b318659a7a9ca4a7f9053f53a73a3882b0d132cc30e8e7fa6296d844660b4d1a6c91864fdad39ad880c54fd9b8a367c2d68eb331d014dcff7c823c97a2bfcf307cd1d393cd014dc79a02a161966a31e6a394625ded9ac1 (by decide +kernel)))))
(b 99
(b 83
(k 8 7 6 7 5 20 0xc158d3918282be5131831962c8b1fa28cc32ae7eb19167c91b73474a68d666898b060221b014548089fc04c136c64ad475463051d3d93f3051355af4203614e61aa6a4a9aa26619012acf34c59929a668d4a6a6a799f2bd0ea489fe79a8a98a6aa5a14bf1f24f5d62a52d35534c97e850ec7014563b4924ac7a629cad65254b2fdfa29aa12f4ab1ec0c6ff51956bf28aadaca98c647fa9b252b62a9d15a524bd2b6027eaca9cb14305233253f8ca3a4650d6b94a5897e10d7c9627e94aa15a48d14729542b38a11b5492c4a36ba1b19122bf474ad8aca4525152b6528e83ba8485254912951d79a0ad3 (by decide +kernel))
(b 53
(k 8 8 7 6 5 22 0x405152749715c18c913e4c1509a26ba526292a4b91a37a2c5ea3a9a9021826f4e8a12a6520f23f5ad62a334c455967ca263b8fe4652e4549d3450a4652d8e8b1474b5104c53454269a94525426b9a2304951b4f935cd11f4a54e912113154044051d44a84950a38ab44a5ab66892a51a3ab1c6434e6e7747952c320212b018ca1a5fa26588f328c4528e79a272d5ac23485224cb4b68e79ad69d4de2aab08928d4f59c7f25c92acf19a58a96197eb59473cd6b559ec08aa034947be5052a54268896a9e54c55e662956b1896996a4a9eb3d2d630a16199655c063244cc54a49534516870cd80a2a9c9e68ea32556964070646431c54cb65c953147b4e86f314c11ed6222af31467c98219a048d56ca54595b15c632fc7b4b8fe16b809f252b4c733cca94388b30da2ff (by decide +kernel))
(b 127
(k 7 8 6 6 5 18 0x80922d350c404ae96a7e428b0c047b2a48d4b4f90b7151cc953f84c92b013e52d2a4c9202a13cd0eb31dcc98feb5a865ea5c8ab0c17e3790f15318752845ba383dac4cd48d8350d4d142f30b33d8c6799a287254ae11db89e6828daa2c04f9050a256141602689f3153f91996a2c1bc5b8a8b360cbf2b632a28a6608c33cce65254345a3a0cd96224c52f47732c36a3 (by decide +kernel))
(b 181
(k 6 7 5 5 5 14 0x2dace2af32ad63304d3186a30a38a87734cb36198a55dcc8f08094a9a95269bce2acb0c3179013e5565f851c551e4b90e9a85190e47b0e52bd1433cc80af525437023c9931d (by decide +kernel))
(b 193
(k 8 8 6 6 5 18 0x2cc43b0c7734c22a8b050a2c6f34e2a618ef4b4756322b137987ea2e86214bd30cd32ccf657146458ae5589d1e44b2c4c11ec1b23d7a1633060258a8c8b23c3cd9a4795260956b3202c3146b1a329d0af7ba481131979a86458eb15475054365a30c912c5134750569d1c2b9660d8f33465a4b8f343851a841b2cc971ed2d2f47d21c45c4dfa69b146692931447c54cd5083d9666698656bcd0da584c4b18abcef6b18ee7f (by decide +kernel))
(k 9 8 7 6 5 21 0x156cb30c454ab2d52260af48541451e968e8c12b4d25fa7282a847e9e62f44f142571475e86c817c8869874715d8251da226e36aeaf932d228e8bf1e64c9463d956851a655b2c182c3518f28e996349664b8cd2b97e55a8466982bd0f35d5354352934cbda3a1e02891461fb01091c062af321cae828fd254b3294518bd7997e2fa39191aef34356f0459674779a1a3792e57509159a8a4996cd3cd812ad158e82867ea1aea60a0b473ccfd949a6b11296999a808809864aa8c9715c875e8a3a5305488799ae573d9019282bc6513558a306b95c99295164bbccc31664b946619127b1868f0a123cbf3447b06e8e870b12baac1425ebe4412c4cd2fcaba3c9451e92929315a60282a445096228586689564052d918f9405029aab62a1ed2930d2d12365a5b1525255a84456029134c246a1255464b91ebd3ce3a9d0a4c054a689e68290e89889d1d1d48e722ccbd1163992e5995c1b32c2acae598f60d99652a7468cb468a5a79c744590e918a9a6c50b3404cb4a408b50b36027c90a404f94ea5a608509628b48c54167153e5423b8a642a942cca52a62a871962ba9643a5c7379850a2c730732fd4242d0ccb0f38997e5899282996fd58d5616c334918097e3995654b2c8528e8752cf60f3898f92b45b3465b154058628a9aa8e5fc04ab3445656780d250d30c8acb63a7f (by decide +kernel)))))))
(b 89
(b 83
(k 8 8 7 5 6 18 0x2e48b44cc54f451e9280ae65897b151b44690545c6519c449fd425eb34293194950d80858913499ea0a2863a19aa11728ec644750122573293153d7e8c13f41d47487234798bd45c5d22c6f6099a8ea84b1916858aa8c2859a5e8bd3f5558c992608bd9e8d215d3d19a43a7f492933127c6d4762ab506f669feb18cd8e8b97988ec555b183295080cf634fe46cd3050a202589018b9f2469bc9655a5c8ca9261a969ea264f850b0c857e94a2922091742a0b01050ac76980c75651d59a9d1fa193194c50d2243f5e68ec54b5509f266aa44bc9620266a3a674bd295091ed31014f4572528e96a80bf65e8a8f67f9e619b2f3cd2e93 (by decide +kernel))
(k 9 9 7 7 6 23 0x27cfd474338f62c8ba5a8976590a5e9f24f9a613f5e9963195a3db34ff264b930c9f34ceb0110127c6d44ade6098a52d3d3162e978874b46f3e4c1285163049504f45b44bcd6563c6380a4665b3417a65a24c58b9e68719a6288f3cd6f3157aff0669fe79ade3ca24ad809a67c972a14b8d345434e0262a1c955bce6571457c9525698a9885e9d4f90c2284f2b498b6b28b2510e16cea458e625ad428ca17f97285809492948b4346f2fcbd2845192a2846f214bd2551301668a14b50d13e399865c917013148560d1c3ce26325017e8c1669411e6c11b4b927d1d3165a043d8d7522d12618f686c0464952fd4b5960ff1f4f37c99a86b04fd10d4c51d5259abdb26828ea7c9567ec05427f1a6608feaaa5a404c19c9920f360c545b8987f6187e95b155487ec04f34b8d3404c38e869b2c851fca152ca4608574bcf314640a0acd30d7a3349730c7f4284fa24a30f2698ce4bb359617a65b363a1463fa463db35052d45f9195259a82c544130d420fe7ca928ec55521fca97e8fd9482862a7d3152d2f4cd89865c04fd27c992d4d352a746980bd2862b47698bcfd51850a5f0132692142cd9c875335ab5dc1a78b3fd0e5fd6d0a0a121602cd3f8fd3345706c7f19b4932451cd3669fa9e9ff399881fdfaa3a8cbf23d4915e523fcfd335820a7012b49f0508b645c04ad14d3d669a65719a7ea527f0286c697a6ecd34d8180a7294c752e05f191736ad9b014a4fd2944bd5566a2a52d253a3f4cd54ac48a91a58a7e292790948d2d88290e33a3297d1c8d5dcf344c798ea36a6282a328e97f1520a8ea32ff45880cbc80bcc5d6031d4b8b94765a2028c96c254e84f6d7151174f4dc17298a2c5b335524e88b4756b2f30dfa93 (by decide +kernel)))
(b 85
(k 9 9 6 6 5 22 0x17c6ba854122c754c4344a1245394c47535d8c35e8f8f115689fc284f20d97b011af3722e1fd8679a1c488828eac43f8a65291e6b9232f4fd9ba8a1495ca3d011fcbd30d371bd452fe5220ab929265c0537988454ba52c5d454e53158d0522a3da6237a525cb0d1343832a2b31245414753796bdc27a51b17010fe3bd24bd3c9622a94e45926968cb24c455967f2f48b20a1970d64a0292917317bad41ee7715d42278488f67b9cd4e284893787328d7229c9f1d50a4051e3f905968a5214b90a58aa46808c913c8b4c8820e74328e5262a842462b2d5ad7ec12528b84552292a8a98c5ca4c8ca54a60289861ac71744c5e8a4c5d232662a147a49331744d3168a8c50e926494e4ca2698ad505196b17e8c2a84a55ac851f468942c3608cb5ad25304a744c5aa5280962fd9c894a8c5e9224590a4994b614945ea530507322d234de020f315112689225ec05465a9014aa7282962fd4b63a0a3d252d32c85284b15191635d263cd4e438a322d4afd8ca744f8ee98a32439173cc7721c9f3983cc548724cfe20a9897a529cd134e96245d0523a919423db243f91e4383fb0cd7648d758a27297b877265820a3214f3a3a2efd45aa4405297b94e49ad63795268a3286915315012d49d3dd6365982970d13f87f539015f98af9 (by decide +kernel))
(b 83
(b 105
(k 8 7 6 6 4 17 0x51c9f8aa7a86a6a79be52f31451d2f7c8b0922f94c6b7490593268e489ee5cd0d4c499526024050d9c8978d519203394f84493a8cc04954bcb1315e6a10a5a8f4951ad61174658649a1ac58de43a8df2274a924de67722a4f5e64f9229ca622ee8aaab49869414d5154360230cc14053a8522a79a5e4351551cc953480a74a9a490128b495cca2a9a8aa75424050d9cca44a501a4ad71d080dad86a0b06b9a32335327998b05 (by decide +kernel))
(b 73
(k 7 8 7 5 5 19 0x28e618dafd16219331669221fa51a0a66cfc8b54a730d19a809527bc745890e22552988891b5052c59b192ee22c891b4b12a428e0acda3c54a50de6b97e45be486a863357e971169f3fc458623e68643ad6117014f65e4f9fe7bad4f3 (by decide +kernel))
(k 9 8 7 6 6 22 0x26305435254d41872382ce40c986b05864393a54a726ba27293fcf914751866b0d322b917150c12d62a89bcc869414e54551d0115c8b7e96319272948b9205fa898a322a8eb0d4580b0a0cd475869fc053992880b34c11047e9cc57294229025aa72d72c632275f3730cd2e4fd379021013062a89dec80a0b232a4b918319434ad19b1d131454571b5825495a448b65fa7a7331486a3a8ba6a5ca5ef70fd514a3608b65490e0daaadcd654d53a7cca5865aaf41f59f6c4712f542a28f312f39b0c4f5014a45d2fd82459126b90ea37e864d46a1a46306ef0144c28d2f619167f8608cec3809dcb918250a3abd2c59a3cca321cb11dcbd5a818266a845b182bd61a026ba8c8b11551a5e62bfcb59f828ccd19d5b8b8c11b5252f51d97b0cd722a9c96a66917237b87ea866b9ee6315c6f2f52e30c205864bd7e628b3013e4304fd1b4893dd295143357f31475864baf4404c1245473dd231b546774e8a30c189a2a8cb0d3d0c11fcfd1b53161c3553490cd9193e6b9e64fc5e8cd508de46d3479a7280e3c1d581a695abf05b22e8ed721d464fc4150d7e92a3f5451f57ac1398608e666b0c8b474d763c8727dee304cd19cf72fd0d5ac873fcfe3fcc12f4d715d2e1027e91a4cb0c970bd80992899e6408bd6b9167c88ea8c5735c813249722e32a1314ad1dd3a1497e99aa12f4ad3ccff1ef1d3e43cce62a8b66695a8e8ce7bc547f549ec459121726d35c897b96230c8b145520bdbda72b4a8a8cb0d825292e0fec13f4972953a28c874e4bd5a83fa26c37c882a3a8cb0cb122cd7668c314d669fb492f47325c9f3cc7e8cd6b9164f8ee9d3dc5fa1c7baa4f685 (by decide +kernel))))
(b 95
(b 96
(k 7 7 5 5 5 16 0x19a7ba2691a8c8b1fc3393e1392e7b8a3244671cc9f25cf734cd61bcfe244cd1047534d3aa1045c5542348147234ea46523f8c72d22a949eeaa962284a52c4e27b09d4153e25f011ec9f458fe85142c9 (by decide +kernel))
(b 78
(k 8 7 6 5 5 19 0x22b614c4a1244a492f2967a9a9322f49121ca5334a3c962b011eec90d34f4bd41525449325087c912659422659b478a9931926ab5b44368c197aa321e024b9168c852ad28cc065e98a0a64bf44c922989ee9699a64942629354be927cc8c12317808a6a8d2f22ca5698fe4b87ec5dee43aaa689932903f5233348ba4932911fc9325c4592eff34e022949334c97948c360c7948c8524ccd34cfd8aa5a524c9465a31d0d39499213eb58ca92b1 (by decide +kernel))
(k 9 9 6 7 5 23 0x3f5a27cc5c4998aff22e499f2829fea09a69f8b534d6b4bca530c9338c047b8e24953545c8ab0d311c602689054369a1fa868b71724d2f3fe924058a28c91404a57c8518f9334b93ca269894a2f485534cb2948f153dc5193f171015194a3a996989ee9369d1c27cfda385a9424cb4c7f0d2cd1a69729602629a287045da64b99a91ad4a3294d180a275513e4898a26b15334694153f809fa689ee28cf934c454a52e54669c062e0f9a4a5a62c5c675accb3f866c049127cb93dcd13f47f1469699aa69faa19a25ec5e8220af73345ec04f95accb22f2d344fd98832cbd0bd4650c05755350520a809173125c405faa4b14f991d8c4f65ab091508931b16414dacb314a12f44956a9921e02ad0c33fd463d93e4981d4c51a6c6a324d7a28a9a9c50d58d41495421264c9a49f2d466e1cb1a9692265a645cff34c7fd8d2e58c9361c8b112554b4b568c74187635193e3357a4c84f9a68934499a48cd308b1c75655d50534d2526461508d3334a54fca31a76b498174b8cd524fd1a46b0d3b5a4cd142834d0ea126451da69f1255e99aa490a50aea4f5fb01101a393eba92e68a267ea4c2e5fe415014ca4a7ca46ad8ac64808ba89a3268a5e03ca863afda69f20a382ae4f9514914bd6b3148bc05a72920294a32a6a4a2929f404cb4748cbfc65a9297ac691a456ab11163c891a02b5a268b986a1295eec9 (by decide +kernel))))
(b 75
(k 8 9 6 6 5 17 0x7b24c3361b2f5ac86842a8c938a9425a9163cdf29f0f34bcad294569e49d8084a5e715435fa62849c05ee3ce2e203233cd3d3153ecb14a9e95a2e4b12f54517232e02589e67c98a911637b876a3162629ee65a962e09ca4e527c9554e6d6c9c358352cf39789f2b54d1d6b6d30b932dee3f5175a8f238ac6698d734d3a13aa6a02799fb2f45c97a2e69a9543948cb3ccb1315a21167b93ab19468bb2c79b4c7966c745c94a66ab6978698cd509464f94b014bc52a75960da51c55835bdae2d4f34984557266a2e52b4c573f5631919a4068a40522404c52024e98b8f20277358bd314a33e526245414c539524a1254c131562ff (by decide +kernel))
(b 96
(k 8 8 8 6 5 22 0x13d4148cff3e4f31eca522ccd34c5191e086a8da67e916774149f3581ad3e898aec334c47c5dee1fa4c8824566e228f786a9aa327c5744880932a323cf73fa843dc34473435ee51a7c358a1448da2ba3ccd13d86404f76989bb166b8e22bc052a1235193e6bc04573dc7baa4f6bd03f9f2c322c5ab4c954f99a850d33f54235cd34e5771ae6997b15405735190b290a394a828c9a23cc9f414572148f0d147a6e799524fb0cff2d09f5190a5e82d4fd2946f35ae68f0bc573dc689129f1fc7d214285464c8ae3f96af93358611961a3c4169861a84c93e4d3414a91b52a9d1aeb1115799ee3ba1a97a2e6988b2c46b1dcf728c52b4d3ec5 (by decide +kernel))
(b 105
(k 9 9 6 6 6 29 0x5cc040ff8aad6b9414f3524c51729945e02a31c4c91f2a9254a501b512ad3e4c526602770f91c50db08bd1127c844a4c6b36a3aa3524a497a9980a3c14af9b0861ab499809925aa7c4fe029104793e629261e65ca3d4715324917c937524b94643491a5ebe49aa8a43d6ca39e647cfe02a1050a6a8723e2a9fbdc4145193e0a35ea7c8562c54cd324917c850a931580831546f920292a6f45499018e8ad196334ad2f4439e69ea9a4f95a931ad47158cd043fe1a8ba8a22e89808a17c8ff45d6a8e856a828ba2633390225470158596a4a5a11744c04b9508c95282670b015e9012d5154f879a2f01294a920a86a9297ae69e16a4f9e6cb324a52a67a595f2173058ccc4809154655226a8b92648c056a45428e2b013dc11f1545d2f3dd8648a263bad441324a9509158e94a4046f4b55a9d024c6f39a6e876188909347b1679a2e871278f4dc97bdccb5345c98b1505c97b4548a2b31519014e88bad2a2a1af94042e61a80ce486b251d14686992a2a0319509013246d1d50522c45a3d4d32d5a45cc31e6f92754b2919a19a4cc05292a491448e2474f33e94a64843a531522513324a56283ba9acb314bd44cc94a4a52455a314cb10565a9286a25319c92a28c8b4e46b45d0d0cd809dd4d244c9474a51c56a0ff3a92289a2e79891a4a8d720ee66a8c9f4743fc934bd470d29542b1 (by decide +kernel))
(b 124
(k 4 8 3 3 4 9 0x5065a36a024ab0c852f48b (by decide +kernel))
(b 78
(k 7 8 5 5 5 18 0x82689122862f4321ed24995a96952a5264c045192a448d721cc32652d22a935aa520a4ad5963b90a648f70152bf42f602cd0cb30e921eebd3cc8b4a6023ba0a64a85390c3325fa529fe4797a66aa422a51a5264926cb8093e969a2ad22a98aba9c88ac05394c5fa3d952829fe6693e334334a1659925ec04d12a4b56bac46193e30d6a0f6c335ca522546459620b135e024ca8d9b19 (by decide +kernel))
(b 88
(k 7 10 6 6 6 23 0x23a66a8c4f0345ee45a3d6f15e0256a5264a3b4364c19a5747c8c919ed630cd47bcc0d17b9e63ca52938a8cd98a463d9fc459463d8a63c9261468b8cbfc24cfd3cd1d58d231328f8099294a447b88ea4e1a828aa8b9fea927c498630a149cfccb4347b519920d12a54666a4c152a349cbd231bd132d5eed7 (by decide +kernel))
(b 148
(k 7 8 7 6 4 20 0x1960792cc550148ccb5088aa852348a62b92f475033a4cb68b996918de47a2c06ba2c59a3c55262eae280a2e898c3918de1a31548c7b5e824daeb93454a26ea6ae63a9c90156bdc4b572648509cd8651a6e192c524d0e07f434a11bd26479c53748c1cd86c93447b1928a926449a28720a86af5eea9 (by decide +kernel))
(k 9 8 6 7 5 23 0x224b9234918a89119a9ac555a1af1d45c7122e79ab287529152048d24406a0dad5125c9a2a5478f63ccfd918a5648a1ad4b94c93ecb23a09f61bdcd18a96a66a7ebd1464f99a19acb24d156b851992cb27c79b4a149a861c7517414d74d4992e56a4284de3b59668a37e822d123c94662b2cfd324b95968a30d3ea10bd2b4a51965097ac380810f7363d658a8cb2859ab93f47e99abd2b47e8f25c9166b94a56b4546036926fd619925697252b45521faa9294ad2e51d96d040a96193e9a8be65c5c549ee6497a5a91765a253f3cda26688aa8c30ccb8aaea30c51b2c3d1fc77196851868724dee66ad432cc35f56a32cc3669a2a522a6b92f515353f4449e650cf38a8d56a52a8452a2a689ee0d54291932474cd4bcf76ba2c7eb153f80a4b491464c95a19a5aa94b9186897b85c99a34b2d16334b93c866a2af73f492a6a7e91ecb27d4235c10ecb8a8e6368f6f748c935d422a8724d967906a8b316929fc347988b9e6cb28465669fe0c344aca65c35151ae61a46329fa48c15ee30c30e2e91bdd0514acd11748d9724cfd434ff2f5124d69eb580825ac32d4cb82a26f76885ab2cd12f67a20aa2a026692689bdd9331101131524234be5aa0942809262f99686bdccd47546246c9434b90c913d41345136190d6b90d44d41438f692a3af75482858665a9a4fbdd2d3455a45c7f94256926cd4fd6b3930635d46a097a9f8919265297aa33253f6690526479932b5082b2ca379a4661aa435d2330c809ae8f2b52d51b362b19 (by decide +kernel))))))))))))))))
(b 165
(b 123
(k 9 10 7 6 6 26 0x2028f1ed1341c4b082e354d3d51e8389619b5d245075047b64e032354c5a8f667a4a439ac67a2243d8cc698b170ad654912025a9ada62d54145413d6ab49436327c5ac4d4520ad7919fa44c7aa5a5095a44d6a404ad3d6235d6785aa0a89c8d5e080c8d155159b5c5a74133cad8385ec8cf92b477435072bf2692a9e44e2eab32e9ba9ea6a4a899ae45d834dd161aec6b0f2360d774950153d5b3db0c5b057be49e9f27b6496a3587b4587e96a94a8abb97e83b248f1417cb5d5622286a2a668ce231078099e3b9ad1345c35ae6c309aa7f0d315865311150529b4bd46188f30cc954cb3c5d5653d773597b45080a1c57619eda76b09f5f8ae07bbbb0e5796c57649ae5a8a71ed1522d012a429cb6cd305452d4888c1244b580abc4e99aa495e5a9426b91a6f430a795d8707d8619886454a53249733c294cfb8a9aad0cf80dae2e05ab0ccd8aa623d95e5299f010a94b45761ab45a8f65f95e52b2497bb9ae07723c32513054d56a5693294897454a52b47725288e6e2eab2fda6cb262405313243e96aa6a48889f36913e91b3637986c969880a229698cc930cd725c324bd2c50ed365cbc406b68998727b6b4bc98a5a9e8c562d313da3c66c14f569889a622e4ad5aa021a701ada2e8f25288a036b5587cd1450b1655ad5312c2c9a7a7a9a298c4e4a2c31311189ae692aad055787b4455b4953135c3f2d48f869112228ba4a529eaab19c8b2fd9747 (by decide +kernel))
(b 143
(k 8 9 7 6 5 19 0x27d7b19ccf31e6264c154920a929eaa493ecd088aad8f2119248622a4ad430e0a7b18a6698e5a8da4cc5448482ca52d33d59524eab394266a263d41ea9e9d4a147a2ab3aad0d538a354d134a5830c982aac3fd63b0aae949ac54e0a9f51c1aeaeb083dbfca18aa1a82ace5859a161a2a1a8aa626bc3c0586187214b4cd156908f554ab22be2a86c45499288cc0429d3d67c154d03b93a57a8e0255c732bd1982aacff5ab4c334ffb5a5215b471014c511aebfc971154358592a7c7fcf4a6c652969b2c4096a2ccc366ab294a227a925584b332c92a7d313342f491b09429298666a53013d557161494cda38c3325292448acfe027ad4d4d69a86334315213346b829924c60258a22d37fd043150d54c893343dd1d86414c94f863a8e9299aa3678a32cd412626b18659b256af9 (by decide +kernel))
(b 163
(b 85
(k 9 8 6 7 6 23 0x4eb0cc7345632c5e64fc648c931464bf31d7a67c8c465e662a46c94f42498ecb1969e94e5889e996f3b5867412332d1a663a627e99e1829933cc54c54231cb334d7a968a135cc765848b4cfd22660b14bd9ec144599e488ea31c649f4332e4a527cc333c918988997253996cf31c60a5aaeb4d2182a2b110b0c45a62c2d3aa9192b6a0942aac8dfa4653556a62122d39e9311256156d354f4508eab5bf435b1659b057b011a6262d3344cb88a7a26a56a531116b69982919e7211a67ea7626252d332d1116e32226c748c9eb4d2d486828bbd47a98245ab6639018ab16908fd485654fc8b3d70a444bf11145a7ec714648d16c14151789c34223454860219f112f5314899652a26445455054d4c482af5356382f62282a26d360a5a0d3a2c64c94f52d2a5ea86c947a92d18288c552182869c14f54564a2bb2355cc94d5054651161d17494cb868c734ccb2952322f5b445252848a8cd0d80abc276323fa42265fa8888cc14cb67935465411973d04f4ea45ae4c32bda663d142447d324ea45a7459ab48cad2bd808aba428ac4468af54e415111b52d2f5359884e97a69c0469c14994b434e02af928539f4659a3551a2a697a51cc4d75887e98f234161ab5 (by decide +kernel))
(b 121
(k 9 8 7 6 5 20 0x45468abb87306ae9fa9fa6a90d04b0aeaaa828702b4d85315d60a66e544651594acaa0835997195ea62484fd575ea9adac7aa5a5793d66a2a325555996a4b4f560ac7171951176b31c284f97eb0b41142c11155168259ad6bd0cf7ecb6322c3411fa51aea629ea57a2c5b3367a4f52d554fd19e968b39eaaa7c96d6a465a211e6398652967191163a9673d116cf658c3285613d4af0cd9e96c271facb27ab34b5158bdcc05ed85578aa4260d054d4b55545e3219b61989a27e8b0cc4f64a535346bb8b19282acaaa9fa5553518e6493a5399e619a26288e893059148d42192c71667f415ea17791a8cc730d7a1eac9454a111c1625b334c9b0aaa62a7b6519b23578a14f48ca7abd2bcb15556b1320a898a18a8da629ea2f4a92c52d3145cd424c952118a696c54a56990156450c54bd4b59a0adb9c8459559b9996b5b4c404f590a2acd4b489d155557963414809054055d6399b614f52d5556b25 (by decide +kernel))
(b 137
(k 8 7 5 6 5 18 0x265f282d85554d4315fa3f50531525519a7731fa34cfd3689898efd628d32fd2115cc5588c32d55a94c4427da65f8fe3b9ae8896a66827d629498ad382885445fa3e58f571422b93a36a6262836a8c7f15cc545d117e898a7a9196af9414c7345220f658a228298aa322a5093a3ca0ad34f95a3f5aebd115b09a24563266835946d39e9ae0f6d331e0aaf094a9b614f62a67a226296192a622bc9d15cc523c69a7cd72b57a28365494c1605310f71182acc639ae5999a9ea2a18aa14c51131d7e4c4c14457a29ac355d2545d1157864acd622c60a454b15ac3429c7b679921558ba46a0a4a9e95ecd21cc7599faf5 (by decide +kernel))
(k 9 9 6 6 6 22 0x444ad454aacb4c31f25993ec58767b13a94aae82a22aaa5a6b56c55d16515851acbd4a6c222cbf4fd85252cd2f6aa061e0e8a5fa0a598ad67aab1122315adc040ed4648aae3164211780a0b5728c8f3156320b975955b485153591696cf48aa222829f405153d986ad8d62fd5b1248b5852290cc467982809f261a6218b1733c9929af950851dac8ae5cb362c1ad86c593e1d9669aa0a669ed7a19f7358d15968c55296b2958b55565244315f210c914fa6a7b57c948ca4a28ca9a6a88a7e02282acb17052845ae033d4a5254462a04c9ee2a5996b01ada9a52888dacb8e1ca0a4b8b56e62cb18a48867c653111c8953a82446ba0da4cb3e4a446b69ebd47aa328baca508aac655b88a9a97a6234ccd1118ac052d06b5097e64b4629a5a88c34809dd86334d319e6188c9f066b3cda3f9826191153411a752b4c93f8e6233d8968f2c29ea8298a8d6634ccd1fd4d1a666a9ac316127d6622b0145d0d3354dada8d9357880b0cb32824c716d1e3c3f1867713e4793a53962c9abc4ca02619f24461a3b8c357a2d6a2c5192bb2f4b54d45c51b0cb62c30d5048a98b9511561d34cf2c3053458e555a3222d5ac6b2a5e436ef5b14d2d4f5fa1244894a9f4c593284aea42a0a32b28bd4145797a9a8bb341b4572251a5898a405315083d9228b648809624e9b57e4c5a3a0bf4d10a0dd6025eaa6ca8fe57a9a4cb46b50dabaa7a5aa62b498acf2ee88b1d9723 (by decide +kernel)))))
(b 137
(k 9 7 7 6 5 22 0x19ed3252172d331cc15259e96aa68bbd531091b4e528bacb05252b298ac314988851b14a951559adbf431d4e9aa9296c346799a5aa0e989fa33d31172fd559533d0f545cc34b4d19498a4a5154c4264d131d4647c8c5ea5298c648acb43f54666cf59e4546f30c7f050c648b2c62a67b1d3d1298ab048a882c54f54a582ab5385198b150b5902a12153f4d53118b2d8ab1cf520a9ea5290982346463f65acf18e2eeb59fc46679463f5194c53d2e4b622aa13d71e3f58fab8c15e8fd96acc4556667a0a5c8ee96a7acdcb88ac14ab485230f6a7578cd2f4c74b47c8a7c3a7e3fa5a92c553d0f98aabc5791696a7428a50c563268a7ab15abcc0f355b062a66a469698a3c96a2ac85284cd1ed1156d9e48ca12927cab6aaaae62b04b54b511599050cd2d8f6f3554b1664c14851111566d6cc5e5d460f350c5485554bf2c5114590506d1122d5b1175960b556983e5e6adc54d357a7c074fe678bd4fd2382a5a869235044654291c550d2fe4221ac32536b22c4a6d641e464f98682d551769882a1a4350591a6a5f94a61ca482a2a9aa8291be433d2394a2a52c659a15ed33ce7a115335425794e9ebcd115aab445e1a82a327e9e6434672bca93d44595a2597e638de69b342bd87213ce522ce8f53c314b32fd1717344c70c55998694ddeb6c91217e9f28c846942c310550aae35a8c7920a51a7cb54b62a146678f666c14c94865229d1731d5e32e53c556b28d17459212c23cd234fd2d33e32929059895a90c548aa0a67a2e64a43292c56620b15053b1ca333e2a96a2efd2bd5616b233f55345e1a33d0d3f47ec147ea1a47ad4c92ae7a20a86d9c68a1aa6e54869fa6887ea8f2e82c5d3f55eb6d7 (by decide +kernel))
(b 158
(b 90
(k 8 7 7 5 6 27 0x32da642c051902f5a6c393a2d9923b9837d80a32b88b3304a532d5f6b1692c2ba93a5793260d2466e74b9604c395e5b107399defa19b87b29fa1977d50cc11dcc92145270f0d3f6428ca8b231232f41ad5e5ea1aad99ed316c8532cfd4de033505ad433f5891a665da49980a33714d62e09db4a937d434fd9197eb134434cfd55e1a9a9a34d0cb246b2b36025493a196d364869a8651b2d62539a2ff06b699154ca1aaba0e132d33f5712bc6bac4cf8c9a30512365859af4cb29da632d9a8aa5b3114ab8a0a5e9a2988fdb599283852c05054c5629285cc059a7f9870d4914c5750eeab8b98ab36fa90a3341 (by decide +kernel))
(k 9 8 7 6 5 22 0x1eac94648ca8ccf192808c5555454354723414a90869f227b0e4e9dd25a4821a9140646c1485ea09d13e2e8531525485053d68ad31a65193a54a6a869fa23280b06aea1a9a82c54a48914147f798c14641ad726798a98c5445de682d15a62daf445c94c8d0d7e905584f53150d4552569a62304c92fd4334d05a0cb480ac61fca725d214b5192ade645d7755cc1dac8a98ab13d480aab0518af312e5994a8aa9da62dabc556469691a5fa0a8c9a245864c5d052c68c93a8299e8ac8cd154a927995b45cf369b2c214af699aea18b69185fb0cd35e9ea5992330448d66b38b6a1c055b33df20b364bcdfa504b906b9e67fa0982b8a9ab5af5572bcad05f9a7414fd715ad7aabc05313f62a15eb0accd73f45ead69aa2eabb4e1a07cca54180a1b574954d454cf48cfd8c88b8ae4fd6c7f2f4f358428cb32b4af80a32a6c5444a923ca32b0a749920286a956b091d6e2e8121b352c596cd053642a2996cab4d2d53de64fa3286a2a829faa18292c1539625e9ac8b2cc172f553b3c5297daab34fd05ec059acb1f2a92bcb4aad67918913e4fd404485a6f3a0c1c584fd33d0534d1961a0e3f5013ccd35f469996addc4699976b8b8fd334a72f4f53e69a0b9669a721435493e455d0790c066a688c341433586a734e82ff (by decide +kernel)))
(b 148
(b 100
(k 8 8 5 5 6 18 0x484bf2b48b83f8aeb330e465fb345690a50a42d31234bc7730d9a334f37e8fd888fd3348b82869c34fd10d6998e829323da84435a67ec46423352122cab2da9c45d9a8c83cc574fd66cd9197e444a106d9099a50a9c8556da6b1091869e67a8f242a8a80b140f369d160234ca1214994b4c5829197ea74cb1ea88a5e43a0a4350569850bf5053353a242fd1431ed867a9e6489af2334d4e1197abf4cd21a82b4d5b16666a2e55c8ccb35d62a90b0a4258c359a88956202c345ca7698cd465e631ecd21c972acd382996af034d12a1445663b95e2852a5f953528cd3f4a19fa798fd1a8823ce0aa119a79abc8c8ab918fa5f96657c454e1a6a730ca52245091e6b9fa4494a3ead67b2fc3e97eab4e8bf334b335caf2754d3f562c1 (by decide +kernel))
(b 86
(k 7 7 6 6 6 14 0xfef929cb128668b5d7144465a7e48d8a7aa92ae8a7c8d372fd5ea0c84908f54de2297886c062e8c90d968a2c053a2c62a485e629ef54650d2f5154b52f504af8292f65b4c4c8da5799e3d9861052bd864cb4ccb576b2414cf574c35550d536465392356c574b51929cd333d4a4366acd (by decide +kernel))
(k 9 8 6 7 5 28 0xc125d358698a18291c35625e9328bb4c5756153d214651717b4127479141baa7e9abd5fa222a4b05212b653a4690a928d021d131161a465fa9eb0a428baaf0d3362235d485869d03497e6d285827ca42cf3d44350561a2ebd69a5f012427ea62ac8809f260949274a0dd54231c9d3056267bf63228b1950457602d38b8254f933e32fda6bcc18a67bf50579a1b2d0539326b22c86a34ab45d2d33da6414a112d33e3225b19233053169e48d2f5094f9bab2fd4854979aa444646142f32f4f54bd4928cc7445fa9ba5a5fd0c7983c98f233ceea9691156d41698ad9e6d3534fd909754b59ecb10141511919e64148ba47013cc4ea1aa769abc1e4f580a5e7988ba0ad31f5370d38bafd4121a45e02a72bcba10146c5d0d2642ccf64ca847a942b1202bd202af31c57603411014b6c2a7b0c4062eaea82a7b2c196fd80afe462e4cf287234c44dc874be030daca6a4055510132d5baa9130d4c54a45d5532d8f48d2f294fd8cb34465055999e919a633c7f26549658f920b310b17ec649d34d420cf50ae5493e4852636b2c2a5a1865c152333d4521549050be6935d5358a0a1a4be65a4155e0c32963255a42a4a6aa1037a46a17eabb0534d4f150f533d598c8c54c559524a53362a9a8cb99ea5564ab344c5335059687729c63b0c7c901466caa6b02968d65eacc285051ec9746566f522aab2a64625f0545ca34b51930ccf242a965880a0a96a32f325c91aad535794d304c34861ad7 (by decide +kernel))))
(b 173
(k 9 8 6 6 5 21 0x1454d60298c455953519654568ad314cf3d69e3587665882d74c5aa861c351132d932f1faa498e6099a4c4f9465010d362a02658d72f19280a3259b06fd24311a7880da4809faa79478366c80def3e222a6a0a8ccc549625654d6ce464196c32acd3a7a6b015a92d32c80aad0d3f5458390520297992fd27da243511404a6d9d3513580a628ca0a7a94a7ea22a2d3cd11fa41d613452f80a8ab55889925aab10197af497a22ad5343e65a9a9fa4be42c4a9a35202979fa9d414d1465458ac8c1012cebb6507ac04d74559f2fd85ae9a36762d2f91d0c8a84beba64a46d3c1862aa4ad828619a28ac8c69c45455e882b2d2f264d15892348501345192b4cb6794e121b2a6297d7448ecad15aae2016b015cad31169d75074366a1a66198268b14a733e9aff262c19566686158b0d20297a62b8a471120a80932b10678d6c332e03350a2c053188a5ec2c553769ddc335053fe0267a22a69454d52d101bba5acd1128cb04c509ac05fa60acc50e02489464d54d4b5fa6baad4f2329699acb91a5f17 (by decide +kernel))
(b 161
(k 8 8 5 6 4 20 0xfe4593234a4230cb335cac972a73158254854a0ea1524505425ea926b5a8b617ac12d498a9341295563355e968f9a6c5417a66a8a348b6b52acaf5362a7ac94057d06024490aa297a56ad54d495498ac5c22ccd4862a2852d3f4f5678b68b85cc5417b4966a427aa0f0155496b1c585018aa1a88aaa7ea94304c741cf580abd665f8606c2b3aef0161833d217ec04af2fd5522ac7558a4a826899a7aa0b012fd5533d5a2ccab3f511414f564859b34608af3e4c1a0a9a68a0a90a5b1533daf23246149596c6aac4517404acc8d695d54d4c52d67992cb (by decide +kernel))
(b 88
(k 9 8 6 7 6 24 0x1fa83c64549faa6c147e974ff22a8cd0480a32af22aa09154060a62b041fb418aa0aab45c8088cbf5055754f97a2e197013468a05b97a2f0192a7ea487ea326b94701a08acc04fd55ad4a09fe1fa66ace5e2da0a65b24a4860c7b41d6535ae629bfd0526b3f3cd59808a49e7019882f5e6539428ba6a7fc068229d922b301908505e68b9ac8694c4b27cab3b98329c117359570127f0653c555e0b92feba1acbf4e98259c049f314244af80a9c6293a456c6aa966ad16ac913e8bc362265b4c86a5e8ba0e8c831ccb2fcd380c5418f153f6031941e8219669a0b0145427f618ad24455a67ec4465a2f0d5a8658d67a9728b2bda20cd659a7156b44d3455d554fd4153f5141fccf659e633e338f033683618ad250d3d47ec469e2026b32c3bbcd465252f515351018ca9a83d0465916435054462a64d3c5c9ae990cd80a6a6999667a9aa2c5d6614f83a8247a1a9fc04952cead22cc9088c856924545698fe67ae42026995c9fc1996af0659e7012bb5cf5558912e4cd23c5394da31fab3163a7a82669e659ad2aea0b8332e6323 (by decide +kernel))
(b 145
(k 9 8 6 6 6 22 0x90a0ebacd505465971e68babacd0cb3053534e9e68b1c4d549a79a2aea2e9d0cd34d35869a2aea0a8ba32b54454117a79a2e889195950731d833ccf5336825055d61d0d2233f274a360d56fd21a7990130cb31e719414ab17580d9d4d5843e4cd79a1b4950880b0cd332ef31197c9414fd2f80e2c69e8c40572618506c297c04f353880b34c13f97eb35e87e8c72fda3435874bc80c84fe69a0aa2e5d960bd809429fa8b6153480c64cb57a5a0914fd1729602a2d24fd888a79ac53aaccb68853b4ca31fc524bd2be028cbcc61845abd11a7956436325368ca4a32a7a5e558f9404ab414bd444feb319acb568a094e478f29fa0a7b4b4baaf663b0c0f29a94b49465e686a0aa6a7e9792f29d3f5ea5ab32ac0f380a0a7f4672ecb6bc547a9fa3d5493353519a8c9fa8b3598e11820f21465ea11e2c415197aa2a41e026b6985ec65494d4cd21545618456929aabaaaa2f015141eb01458b64056aa4ae4a959a5a405150b380acb3f5152d2b62226b012026b232a2a5a8f20296c1cd7559215151158d2d65b3c619e6a0a2255941444d32ac55ad54e53cb330d9e282b3d19630fd88d7569504cd414aea22c3a9e41d56b5c199731 (by decide +kernel))
(b 105
(k 9 10 7 6 5 24 0x414a91115253535d8c8c9055152d524f959cd6c5a6a62bcc5e935295429695e82a0e90a631518a66aee3cf1624b6347888afc954859e2f4224bf2f547152228a9153049961a6a79c95190c35766b213354214242b3c1b4145e91a4299a79a0a3cca1c19ad6a08723d866b86887445255ad6143451b3c4b888b3e6acba828b8b81a90d314a15ac8723c4798a50c548ba5c7b35a0e9fe0d5f0111150a0a929ea4aa424c8cf59ca09469aa2e2eb31197988cbccf6444f946505c596611950be62a1fe7997a23a2e3ccf541d255095e45d771bc8f3cd6a598619fe8b916a114cb32be0e029d20a314b9524a54d5054c5078a89930c33ed6a99ea379e65797ab926a33e2279a8423298ae4a1c1d05178088ca2ecf434a94b52a1eacf45d66ab1567989731caf314412ac3c99a7fa74692ce0220a88891336028ac94b9264ff30c244b52e47325e22a79868b932ab67ab444521266028aa32a699a8684459ea098701454af8285c8ee8c93a435552ce6aa0c062e1eb1141ccd0ed8312d8b3ccb32142e4878890579a828c99a1354451ab95249d335418bc050d0b93ce03150f380ab5165153520a1224ea1ccf88a7e4456a8c9115691186c0421e02829723794a86c554d111488ad8a982a6d04b5aaf1755a9c4054219b0145480b0ca54159e2988bc052f3cd05539051bc77434f912c8b28c53a5a532029692a4e96a912f4af559663cd214d488a44f69f16a8ca1a4287660a42669fe3062e598299728392a7aaacaf53b24cb (by decide +kernel))
(k 9 10 6 5 5 28 0xc74b4ff5252f40441d19829fa7aa6a4d596ae931554c109160d3b353fd874655d3f6032116a584c35149959d2d8ca92326b59aaba20ac34d55d9880acaf4d78f5ac8582cc4f94d52d32c96ac28caac5ad269f15053d6a518a6b99669890a82ac25e8448d63561c854148f2cd5758706d5c05072a4224a13fdfb1904d6927f5a956b5a0a839fe54a32ad0fe96886549fe82a0e8cabc98ae4285054499a9690a839fe578fa5c9f2c18aa43411fa989825ca0e183313e54d82a5ac50a183883a75191ad5d80a82a6896ad6408d44f275212bca54062a04de0b593260e209ea57a8301143154d59b250c5b066aa2a8260d2e555255059a20296a827fd25214962a65c5c7e9153f5415092f45541405173fd2e83a624944654d1164cb1cb98a84cc65faa11fa304fd22d425ea14585551ccd62996697202f5829595353558c14341515492f4a58a9ea9ab05562027ea14cf22a8093a415194297a6b17aab5a84091a4b8f652c55353155e284fd19cb52bd92a7 (by decide +kernel)))))))))))))
(b 137
(b 95
(k 9 8 8 6 8 24 0x648917c97256b3507024526cd34c8730ca1515f2889a264a74c114730e82828d33f5054b6b6bdaaa60992c5082a42aaa328695a9ed1d26a7107639a631ac4918931fac321c8ca0ab334c85a3c54618c649a82f707e698a6519ef1728e218a18a9261f2c5454852854e58891ad75b51c91e2d4145dee83a7c2523b4990ec5982b793e7bc0c3f4f5a387ea527ad1d1683a0613d538fefd41d036099e24cfd4fc89314c11dc67a7c7f5195a03abf68e7a922a364d0732451d4741435ee0c988bdcc11fcad31c949ee8be2e5a28c31c53a64c521e0a569ee86d1d078a82468e61a6a86bf4a3c84a3bdcf907b98e58a2e8f230f73e5162dc5c7ba1a2cc555eab20a2b4a77c849a86321fa7c98a8691747578f93f519654f7444539fa7b9423c98a1197e99aab88aa6ae6f961dac7c8b9204a13d59aad51864b35660ee61c8c88962ad5ada63dc1eea32bdf27ea0a69dacf52463dd9a69ab555246c51025cb24b148854cb3a39935b6083e58a8a9a6af224ad4391165457566c199d0721c51b0456a9cf715a3f4cd265650f447518fe1f2a3b9850a8c460f548a8cb16094e499ef6b67829c7f2468ec130ccf28c5ae2291b16b8a1a7ca5af709182a6a94a1b152b5561233d5f2888cf8c9233b972a32cc2ae9ad1df298a328885cd9e62d1c67c450db5b4d3e7b (by decide +kernel))
(b 105
(b 79
(k 8 8 5 6 6 19 0x105a69458888f3dc5b918f9435590fe6b5b51c2cc894850364a2a325577c94223cbd454a11b9f4f503729d3c224996297a609623b95aa32222e9ea6496286a3e7b8c92c51f40cbd4a87aa3d4251a44a3a1a25a0a59a7a8aacea79f28b83ca246d0fd153e5172d8f951a1c3e58a8f942af2d6504ad114829eeab554cda38f90ee88aaa58a064948553d21455574748c7ca468cd6cfa17a66be4ab066be4f52bd4fadc8ccf2451f4c87bbe4a9294ad2c4ab2b72347cde20a7ca92c510cb140eae7b0913d622438fa52a06588f786a0a45c5e1f4f74f4b140ca54655a102c511ef75087aa0a88a9256a7a5a9634748ca49428f3dd4e3e5058aa2c58a2261a2a509112b8f52150343488a628c9f39507d17456d72f (by decide +kernel))
(b 205
(k 8 9 7 5 4 18 0x67a93113e5050f95e95e889ee4647aa9b051d4b4be51167dac283739ccfc19e7b466d664adec590e16b5b23e6090e3d93d2bd224955a64aae0a157052860618b6b4455d494a7111558f694a42cf7a931495157bd1c1ad0e252acce59e050aacc3b4daca35bd99a3d3c49488e2d1564e8f8f27230a90ce511434f52beba83a9e04e5335d30d467715d07162a7abd113dc8cb98578ef05a3b171728e0c17ad55199ca2ab48a329d11aea9f2f (by decide +kernel))
(k 9 8 6 6 6 22 0x15af733c5a875a09325794e458cf504c519e4c9ed2931dea1eb117ba2b4741c8296b5745c1f29944505b0892a85052cccf2c2585195688abfa3c92a9a5322257942a345556284af1ee67c45866281dc852f4af82a428aa6aab30e7a2f51198840c9d494cf11d4d2c722b2aacc32d6aa156598de678ce57c14f98b8555390f92961539484b34d68e51aac30d0d94a8420b473dcf955af42ae0a7c8ce8396253abc315413dc0c55c5e9e3e517155829f224af95dee74715e4c6ba5699290a073d2229ec1c94a7a44a3292bd50dab883a32873e46f10ec707c8f4565f6b1395bd7d67d7f59d4d91a8e415454848c8f5464d614d9cbd532cf30c46673673dca3c549ca8abeb1461c344456982a1ab0afb310cf326d25eaae0c561be55f3d28e9c99ac598698a2a86cd42647d6794a60a9a11159d9e949624cce5714c54582a0e415859e8272b967982f59a815b3967982648fa4596257415351b61b55b58cf1499cbe498c44c0c554d4343e50d9ca7ea4aae32ec1be68e8a891304b32c4af4a623691237aaca58aae8889ca52b4aac62b3e8f050f59191156cb433e2219e9edaca55253f1f48b5f57148e1a4c89199f391b494d1d3f4f494a660a9ad56ba222cf3dd154f5554344f60a86aaa8a9ef5d086b3e728a9eeaa992c31237ca1a96ae68caaa83a8464a2a8ca0e4c8f74551650ab56a10e61b15152d443ac461b24b4a9c628a4ce51941d47618a330d3258a2a4e47aaaa4798f5d30d072ab0d0c1439869d4554e10d679624cce55541d6a6b97891b244a5ea82aba9aa2aa4ac347156b302f6394f2f1227b9ad2d2524be1a50abaa2ab27b862932b0a52f518abd82a5a9ace44399e3d95e55c669f5b (by decide +kernel))))
(b 205
(k 9 8 6 6 6 23 0xab1f23d8f36794e6baa4a1186cd3d43f5054549d5551913f8abccf54b4cf55a5e4799ac718667bdc6187ca1c771a25ab5c7f2c4a3a42798d18ab1d5622aab358ab4f9ee16b9eb0a8c962ada8efd3d4f7a6a2eaf15e639ef8b15696a0a44982111968f27ca0a79aac673058a2d46f53862be467c44c14e9054b4c1225422ac791bcf55882859e7e8de9a9ae33c7ac66d64f9e67b2d59a414bd2925ecfc2f6329d2d482b34c1055b0cba449053f535609056695a5aa852d4362a10a9aaee67aac6f3441f325454fd4f54f4a5393d557417b87baad2d1e719414851565396a6888e8b917ad98279b5d5e22a51cfd22b9f3d6823cccf8ca5aab63a8c888a323ee6379927b861d4c8f35d829a93e57830e5a186c1829627aca4fd0cfaa96a58a4a969ef1107aca51196a9283b4521252829867bd044f529679922b5864a53a222cf4fc655697c0cbf9ae3d94d1fa8aaf5494851119ea111535d1961a744ea5acd0f75e96260bd461942af53c28511305773dd055bd864f9ed4663c8c2aa6b9938753ea77b (by decide +kernel))
(b 129
(k 8 8 6 6 6 20 0x20a94b3c30443946378ee4895e7b50e0a304b353507324fd4f4c33de82274b53dd5a304d14a4ad2759e4a4c955c772bd072b63219e4894a9aa1ac12a4ad3dcaf478f74f905504f74643f837a8cab10f1923cf69ab3cd731c51e0a8896a7b96c33e8e7b8b69fb9830e0acf4d5413dcab5bc2d566679a28ca420b147d5582a4288accc33f4f7a094a9a861926579ec5b64d1c82851b3d7f325562d95f43c38c93045b2d65f6b1877b (by decide +kernel))
(b 123
(k 7 8 6 6 5 18 0x1fa7aa8c186ab324b545d0a0fd42ac2ab33c4335e22222c333cfd2d57a135456923e5394c6c2c328ecf2d54218aa4af65395ac35785b1ae67a42a6a2ea368868a8deb5b05c9465a9dd211ac9f14691454ad3454dada2c6188b28d49187734d45751788992c197a48aac88a2e86abd4fada2a7aa5244529c5cb54116ab3a868faa6889a2949296b9eb6b (by decide +kernel))
(b 90
(k 7 9 6 6 5 18 0x889a25b484c108cab0bd9f9190c345a8e67be692208a1116518fef327ccf4c882d1cf34943451655a4c45a9d5e838d73e61a35e5a3e50d31d2d344ab56c5445a8264a5a91896cc5213261a828a724cab30d5e22a8b83cf4232f935d05304a12b52d8a99e8399288a741ae53b1cc15594266855d1c8f284634bc6f4582ad17472857b49ac420aa1aaa96b1ccf20aa0a8d571f (by decide +kernel))
(b 87
(k 8 8 5 6 5 17 0x61b34c503168e4f9eed68fab69fa5a166619e658882cf5197e8d68b90f6bc396c14d2f586c518d1928c8d0a79427aa9cfd09cf635b36b64f962639e72318e18659d1c9f18a5998eb3a868b2d821a7e9ec9fa39af230bf9325996263d1cd791a5aa141eb715162629f2a0a0e7995d7aa324f4336151164c5b31cf5116c141ca3a46d118696a0a7cc7cadac5fa20ad15250d4a4f914794835da3053e6836b1fa6bd6d2d41c35d8e61ab65c983191f260a7e2aab (by decide +kernel))
(k 9 10 6 6 5 23 0x5b1293e59e7e8ee43a6a8893e23a2a6b98228505a3aee27a66a74f521c5d5865c8f25e9827aa231927ed6a3324f3192bd8ee4789d3e450c547f668f3314b10f966a22c307f24de628f05466b6b5c54798b6a7638829925298ec51e6a719a518fd335429d18631ccd828fd41543156b91524264b5cb1314c760a2c22ac331e7e948b34f48d166284bd3d6529683d53ab330e7acd1473f5863e50d51cfd2b6bb1509d314b3a3d3c25aa3484d12d82611b3c61b244b5461f347555867e992c7adc8c5055d6698a9ea9e439823146b59d866b8991dca3c64b31bc608f58cb342d946275732c47966a22609fcc906194efd3050d509667a862b0ca73065ea1a228bb5e1c919e651dea61923504f33d4b68c99e48d474354611e573cc9d3d47721c09db594e0a8ca5aa0a467999ec70f952479a85174452d0a9a0a4653a14c96281d4c936912919827ad1c79accb95893e4886b98e68a464f992c52c53a3450761a2c304c5524f98b9265c93a8fb2a6397a33c20ad73cf3248972d12f71618acf1fc6b9dc8731cbd262f3b58a3dae8231e3233c9158a8dfa31cf30f3829228c905ab8f31e68560862d05052654934523305528b067b460a9e8a68c9126191e5c98a232c71fcb923d3f48de6262a0a928ca7efd48daea328e588ea3cc3697b6b56e32918d148a7422ca37ea6aa9a3eada0aa3a469f1468f89d22e0aad41ca4aca7e97a6bc346b98279cb62aab (by decide +kernel)))))))))
(b 123
(b 145
(b 161
(k 6 9 5 6 5 13 0x88e8c415073b8fe6b93e851bd611454fddc526ee80ac24f4d642a8f171119c9ae64a9c405478b97a83a9aaf (by decide +kernel))
(k 9 10 7 8 5 25 0xb5045c16730129c31572b38fb3d1f280c54a54dd3102bdfcd620e6b9b8f69fa5e292468ea2d9cd5334d6f2232d4c48aa227ca0b950ee33ace9a90a2f4fe96c5c2928ba427739adea9a8440542b39f2ae94aa6cdc1055ea2395222a6c5c5ead488cb5464155d4465e5292f1c53750a7ca4a2298949445455351dca9498ba9c88a7a96acf0713e9ea5ba322a829154152d62a62455054c4c55372ad191140535534ad134fd454b7a8cbf8b90141511b387c967699a2cca9b9583a2c508fa98a22a689caf499535314b485445465386053a90a9a9ba8da74b45ec44a54c6ba7b1374e54220e6b27cb55e96322e2ea6abeb6c340c649624e9522229b92d167a4c46b6d32fd72529672c4c95788b1f48f5d58118d4d2027a91e8aa92b93e4fd294b3a8eaf4c8809e4a53f53d2037b5356105366ea31ecd6446b6b9d9d861214450159d4647949a6d6d8b34e2e0a25499eb92bcfd4fc454fd9ba8e9fa9257a64a517f586b6909fac9b0e9b9491611d4433c9fa5688e5872b5b51b0d1750890c15495a57b4b4a95341dd464e8f637a9a1013b94a0b88ea3adb0dae0a56297269c5c7b08928b6188b0c45eb6a39eac5cb480a724e6ba4465a7ea8464a6e45ec6bf0cac1586d79881ea9d2c4b925cc11eeb680b169fdfc8a9828f35d4e29298d4d4d59cc6ac2a6d6c4c6a787838532451508ea3ec21df0e61a9a8bb4c88a6214f0ec5a2ecf41caf0bd80a62575314b622a6b5c40622969f2ad1a631acab995a3ba7ac9a2e5ea0ea75a94923a96d854d3f488cc4a72c69faa628e6e81afc13f8ea8d7fa4a627a852a8d7f4fec2a6b5c3e6c2989eaa6a3e82ab (by decide +kernel)))
(b 129
(k 9 8 6 6 6 23 0x27acf111a9cb45734c416222d5214a53d4152d8e9494444b61a82d4cf56491148425d223b91e65a5ad317290922b511194a92909ea9d56867a7e69b0d4f23d2530465b267219e9130d494f539484c14a4cb25e02ab13d8282c2a4ddd9288aaccf404406728fa9aa4a6a969aea6c1a7e7b15629f394f51f10d446a72d16ad36589ea3e94ce4d61971180a1c8fa0e88832e3a9aabb014156aa4953294c14a54f035c455e3fa5251983676bd1f414d75353f61d0488a022fcb51a6c5a0ecf559ae931115050547cc91ed0711f6355a7c2831d4367a96a2219773a48cb03eb3e0a9691152a82ab065ce60a96d369f4705ab3d3d86a4aa78a3c35074f52553e5a10e82a868269883a86032f0c3505053599651f0ecd9565f9924bd1141d414b8a0d3e9a4befeb3a7e222a0b4cc9414334a32d5253d4d15053d406ba83a933f0bf34ed61418399f6b55b1f4f10db5b3690a9347b9a2c28c93344d74a5731059e4fa5e5f856a5c470d14ba4a5fa525a897a8e6297f1196b3d0147d974311121ed2a6a0a182c35848f47c7b32cf5202a52834d13588c1d5737 (by decide +kernel))
(k 8 9 6 6 5 21 0x8aa625c99a5ab0c8f3d4a32f44555a7aac636a62648f666afcd713a5197a8096a6b98a56467a8a43986a9abb61614c545ca3cf62b730b92a59e8f992971722e4cd5a4d730d32121b99e4973688adcc975a890ab552629932f19ea3949509922bd493357e2624d0cc812d888d1e9e4452e22361314d14f4f55265e445495a91192a3f2d020266a1ca92bcd723c14fdb997e04be0248a8c93438e3732fc5197f312a4a58884a68e979ae82c5642648c94052e8f8b54bc5f99254cc45fa94974e62e3252f3d4bfa6d044954535d3988a52a6929a98af15cd7145b0ad4bf32433e2290a2aa0c14855348aca482a72989ae6499e8ad4d8737 (by decide +kernel))))
(b 129
(b 163
(b 161
(k 8 7 7 6 5 15 0x2ac9f55cff5cc122b5c38b54b49155b3c1a30590a5a94d348b1eda320a80a228e95e96d04416428899e5a92279a8280d3c96a7aa51465a9012746fb98c72d49d558b535c829fa88d050d166378666ba5ec960886ca50144480a427e95288d054a242bbe1cc716a7aaac9d2d866c14f34a69a104b521a7ace54d4f52967dac2b4475593a7aa7a948ab9699a6388b2423e98e579927aaad82324485425a94696a7a45aad4a1054a5a245aacbd2d69a484b79b (by decide +kernel))
(b 205
(k 8 7 5 6 6 16 0x1333d4863257aea82dcc20a5ad6a47678854f45bd77d198e64d743aa7a2f8ae5eb44619a22b8ee57ad646cb24c4a4851629e8b7cf74664d74d1033b0cb154b3c67922b5918aaaca9ea0a6796b73b5a2c32e46b490e5ea7e196d758a3e8287eb2ca54feaa49d0413db5aa79768d2f404aa962a4afe5ed345a9866b98aa4c8d978708740443a9a5729a2f47cb53fd96d30f65191e58a8228d050589eb0d41404b19f81fcee479215093a24b0cc717d4a4149edac8b6791f33ca564d96ab (by decide +kernel))
(b 167
(k 8 8 5 5 5 15 0x435663ba3a4f9466b8c523905305854d4f64151933d414d5012028e93e8b69dac7aa3280b2c22c9db5c4488a5aa0882a8cb507b82daccb4d4d3679213148cc158206e7b065bd64288a1ac5598f50c59ca33054d69a41569444c1059ce60a7aa02992d4599a651a2c82a23414d4d15894d79aac4f95e7990544501628b32d4d7678c72bca522c3d64280a6445bf4cf344b55882e18a908fe772cc5716a639a617558232a14eaf4b550490a64b3534ab4154723 (by decide +kernel))
(b 85
(k 8 8 6 5 5 20 0x8ca8d112c5214151f09c9e701314a533d7561d8773121292d10d1a4e1cc72c55d919a682a3e1870d47c5f21cf5a68a134d4a404b133e32cb105659a2699864848fc14d34d6e6ba852b2d0533cd34654510164cd6ab6b196414cb405734fccfb5848a0a5eb2da2534c15cd5d3cccf25acb21b6b34d873d0c721ee66591990a7a31cd33d49f18e4fb2cf323d2d18ec141532b310165880b2cc15acd311d5ed738099e7921d359e8cf17acb5ad461826594a599a70133e424653d2331f2be0a20b1f525111a7010b380c8c5999f194e87558ad4294b34fcd380859a7f1f8289fc049351a42172b311d42a92a13f5620b191a4249982755a51f9ed04316aab090d3167a47a0a588c134c90c04933157f1fc9d2d5665199e8b (by decide +kernel))
(k 9 8 6 6 6 22 0xcd296320af80dcd9333489274c563485202909faa1918ff4445799a4493a6bc8cc526a9799a8fa870e41523ae80ce47aa59e5898e57c8d0147da2143811877341468a028c99a82e1d5d47ea623e57b0c875759220b21405532951169b2c4ca2211a509fa998c8b364828532bf99ab322cde688a299e86b0ab2c6535105678c946582ba8c95298b551294c95e7f8cf1ee0b3d1218ca0b1fb99212caaa986a2a231909327ca51229f9d480a3282e4ccd4c9873d69dac464da0ff2135caf244cd4750d4452f809620bd8c9a7014145853d7fa02d7aa6a49225253d1fd0112280a1c8c8febaa7aa49228091ee6cf07fc7e32649a74d2949e9a2a9a32b9abad187f5fda33ccbd35caf122778098e2b9a72304796c91679926994a15e46b165ad4699960d365a5ebda730124c8b11934e0282a5254a422ba5ead623855991f5d52f9fad26085d6aac8a927aa5ecb9188299a90acc2660aaca42cb20a65c7d7b197490cb80cd4a4a3af53f56216b013f42352965c8d85414c147e7b41 (by decide +kernel))))))
(b 158
(k 9 9 6 7 6 25 0xd34757d5c4f390a0a44a828c883ad29ad8ca533d4f0aec7866d85356197e3f4bd67841c99c98eaa0dbd895d57d59cd7a7c8e02232b99eb214a541548434ffb7a42d31fccf2fc91a0ab5588a6bfd0533e3e097678fe8f962b511ccd296f62c69caae66b36bda4aa0c04a934d0597b2c33cc39f8af12980b0d3f33e32908295866592f1d06b90aba869972919f3f04cc04ad94acda625cf54f879a0a8eac4f5a690d474c532cb19a88ec048099682b3d7e29b212c545555fe1a705555013f52597841d6b01414fd1668392ecb023ab5b49fa3580a0ac3166ff4bd1fa0dac484f362922a0a32499665a861abd873cc358b3b2e5fc8d96cd941b5d8c2d49d4863a9a879ad6474f4fc938092150505244933d5523d4fd2cc34c9ca64b565c8cbf5882a51965c8d574156b4a53f20ad31a682e6d9eab2322ae462ac8caaa69867c1519242828bf573797e2edac4dc9d6195e6997e6ba96524852933d392328698a908d39497f6b66e9a3d4799ae47a5282ac4a930e821a76b505239a89ca030d97b04679268fb2635a5e123234bc6798a65c14f52b552196f3525414bd392fc91b06b5923a0a5f014156a465ae3064bc8cb5a951f24652d345f35d5e079c152194a46529eaa0894dad2335aad2f60b44183294e51d4950716b21335e6141b59a329979fe41e0343 (by decide +kernel))
(b 205
(k 9 9 7 6 5 23 0x1fa66888c8cab25d253fc0448d2928d9e2470110191a3294aaecfcbce467cb4525253fcd57f32e669926396b5065269cbc444fd50692b593f2fc9f30d234bc91a2e02246a0aaecb5dd252ad632bd694fca0865c1ca54469291ca72e8292f2ca10191a22cb2ad59ca90192965b5ce492a322536b24b11294bf55a933f6787e9a645aba66c057b3042ae03354b4cf19f3fb7dcc2cb114a4993452547428c9d55a9aa48cf3f67867a336b415e67f8cf414c7978406a6cf4a56f91e2c5793950464cfca52544fde6a9aae52b4cc733d564652d34c67e1c79a029750505659394d4af5fd4931cf32a667b2cffc5c7c50652889e6b195359c91dbd1f17f3f55ee609f65c7d23c586199686a0ac597eab48f2e7fcdc5a50727cff658bbdcc8fade4f946f362cffaba5e67823301678f6239fa6fa309fa8c8f41d57484bf5259e7993f2bd7f459a67fa6e9309788a528ea42c3a0233cff8f8a0a0262a3ec7252b2b2a7a868a4e5aaea02cf20294a827aace518ae8699ea54455632c1e49d55a4d3f304a322ca6a7294b3ed623a6696a8fa43050cf55b1c5aa3ec7abac3a4280b2c47d2982cff562d6c73148b57941445291e667dadae44463996679a257983294dd7f43 (by decide +kernel))
(b 85
(b 143
(k 7 8 5 6 4 14 0x82a42c94d4476a78b60caaa0aa09ea49a6b6b2823696a4b93a69ac679ac443972619054052124c9d4756a6998eb31226984c9729734cd17995e50586c11412cd8b50d0154ed73f20250a4a3b9ea518a0dac68b2cad5ec90a865231e3a30d6b495412a4d1244a6a32a0c852aa507aa0ad12c5198e882ad4a53d55a20b294e4cb52522233054fa029a9a6cf (by decide +kernel))
(k 9 8 6 7 5 20 0xc9aa886c85972d6928cab32314f52646baa4a12191d3d97355ac0d383dae3a9ad1448cff3915e30a2247ad2459113ce6e838f328d07474d32c56a4291d4456b1faa2a95229cd042cd62ac9463f97f3f23b43028c7e6990e4f95550ed66b5eede0b588a3ab1a876f25cfe9fd4c4fdfa4fd8226e6b5ac5b21d454fd469c8c734d963ccd130e4223af3a187921432586af186458dea331c2852161aa5111e6c108b9ba0257e3c54982c1905b58c1c5b458a07f4d55e991bc873d43255e9f9166994990d0463a8cd115e9199243a82a93046999632cad4c91e458579fc8722d7e9158ca4829013c89ab049ca5256c16d62450553ef64063218e54b0cd12d68a0dc575353520b6325d161eca350c9158e7e464a9a8656ca583969014fc9cc844b53d6369929414555227aa9a569a76b60c2feab3526b2329a59cff16515434d47ae2c91a2cd323269dac48cd332d6b9aa7288a87014fb3c0d17aa0b6f30597465835353f48d5d79aa64fd2328ac34e5371e69fa86cbb06b59ec689825a9465f90ebd14353cd390a4a29e9fc8e3a48c5f9654352a2258ed69154e02163114859e53d6b15d4341c972de3fb065f966618c15e92341c7f15c8950d23014fa7496b16a2ad2aa9a6828584c97ed04d18ca7288aba86850ed6c761d5d4fd3728cd379831cd325d5d3cac6479ac9d50c2c657b1e8269a6aa794a94a6e9f946f3809014a4ad244bf34ca79677b18a6397e69e2d9e93 (by decide +kernel)))
(b 69
(k 9 8 6 6 6 21 0x2ba2baf3abb1f731ad9350d4134415ec6485e694aaea1c04444f3465055a8f651aae09191ad6025de52a19234a52ecf1e6678c9294cf48e523ceca5a8f39b9a65fac42d59e203214653734de6a7a1c809a69f123505ab18648d1e23a454332602829054a54154901669a72f286ff0de2bcc11a66f79a225ccb9c65054341bc57314d361cfe5220aa7a6b450d32fca324cf34d6033f58cd721aace1c94a429a97f4d11969a0a36a4a434f54667eb1a9e68ce59e0aeb32bc4a57e6ba02cfa1882accd33059732d074fc7aa1a9a9439497ecf4b8bf3cc5b19e16661e1cda5f9bc8099e571e665b4c2fe023cd223f50d2c4de56c1c405e6888cf3ce7e67121336025fd8c67a32b1a9e83a1a88a5c94a024fd4d83b063d9299aa750e4a494d0d35314a1b25390a1b34fd515399496b0520283d04252bf67b0680992a0b044fd5551652c1a4aa7a82d39794550cf353488a3a6253956569aba5ec3a82a199252c053e23339515432fdff6b (by decide +kernel))
(k 9 9 6 6 5 21 0x6f31c8f23e47c8f8c9014fcc5649a657dcc37e1c22301698fe82b0e8f8b68712544672a2a028f869dccb361c69cfd4d9492e1ae80c653249686133554954f9ab3c9c84492f414e5878f98aa2a7eff1668f9fe51a7c88a0aa19ea86a32495433d6729a92550d2f435112184656a92c448cb4491315072665a5c4c92bcd33cc35e9e8699279a9219ebf2f4c93cd49aa9a6a2cd48e847966569a2f35894a5f9324b946335534387921d57244f325caf34c994fd0491a822c6c3ad4af3c93a639a73950c4e9572449d15cbd5044eb3497cbacb2f808b355c2a59e64a865b19e3d90e3eaba7e95e9703f99f5361afc5568a9aa73230a9b0d5e96886a9aaf4b4fdae86f370cd619e6578f53f53721cbf58a0a96d04619664c9924b99aa098f2f246b5a5e82b4e524dd434a4d31a26191958cc5828c3869634d4057729aa09a27f07fd34b39ba8c0c95aa24b6579628694a59a1c29b059b9fa809a69f1869a9223d9ff6b13e3e9864720acf0b5a6a0220a8e94a86ad69cad529265014d47d67a8233d3e4052159a5e3ecb (by decide +kernel)))))))
(b 145
(b 85
(b 90
(k 9 9 6 7 5 21 0x7f7e9a64bb2cbd4fc3c8fe8b4445cd961ae4282982619aeaf0d35c94a3798268b065793e3f92e6ba8c34ca3344c131d0788a7a1a2fd41d1d28d0d2b4c7968914748525d2d659aecf0809e74990a0a32cc73f4f94b5321e6b931cb3a795e404ae32d49294f35ecbd09ac04f365ab7219e87e97a4ba9f0131ccf8c86598e52c04f96883ec84894445c9a24ba8c3460259a22574f63a444af3ccd34f8c728d5a6bc54659054747727da6529ae197216397a3f4d39f89eb4c8b1fcc3414c735d5e1054f46e8f27c6591644bf43f912c735e2a23c689434663a4cbf4d731d9e2e4d11fa63b3c9095ea49a2639e64050559c55822148099ecb1bc8931cc14161b470ae3f8d6c197a689fa34d46989825994a3f505678ad4f4c11f2d1196af4662a6ba746991590892799f210a63d0d0717283a2a63c14d78897aa721a3e8b69ea2a7e8fd23d9612247a32698da23c912889268a0ecb578f36b982b1 (by decide +kernel))
(b 87
(k 9 8 6 6 5 23 0x28e9fa6e88a0f0d504d10993161b4d23453ccb41eb71d11daeb0c4898ec39a26291751c45aea4cab26189250a728cca5874d463cfe0224459e2e45986249a3013e4c59e8bd404b11ed834f8c94e48b27cf32e4c1008b47a0b2e2eb10bf8b986469422f5730108d254f928682c19f430d174e48580a64808d61f53d619969c992d11a297202c72686b03fb1e023f1a25727e6e143aea82bdb0e50d864fa7f010bf625692e53f80a0b47203190d1565875047f3d60247a5a998ebf49093da083ad1ca13e457505074c81de8ea9a1acb8b8c54858696b4c32a92689f279b16869ae60868d0d3f34cf31a2a3414c135cc78084fd3c31e0286a64913f4d123c971a28b1971735cc1588b131537474f34140eacb809a662a3b5b35cc19e8c730cb945cfe0cb949f2c7147171ad635f8d1504c12fca331c612c4d78cc54b09e6689fa5e859da6cb35cbf284c530d7b1fcfd828fd27c7f31e0e28f214a63220268c754f4a62234cc51f24fd6c26e2cd73cc63c662a22a9f3247992e3b97a5fe1453d5344596d335e2e9d (by decide +kernel))
(b 138
(k 9 9 5 5 5 26 0x2f4cb31c7322c63bf5115047e911609a690a8c3f4c151a864c84798f5b4dd86659a64b202a288f67880a0a916399631c908b688d242857e6399ebd996991fa5cd34c551848cfd2d4155a1014799eb969d1c0d380a3cbf33d65a49967e961444732147d3058ac988f368fd2c4d332cae56cd38b8c134e9a11e575694f630cb1b82bd9cc52cc28c8f5149a9b98b5b609a656a7c29e8cb4cc7c5982bd966f313f30e027999640505699fa09bd054f88ae665c04d12c2689fa9927e69d24f351a7b1d0f369982968d33062232d5a17b013ccfd32cad4345b58d22970c5518a72fcc7ad8a165831e92a14f4cb3f45726465c5c50a9c1fabf32ccf5198ed12b5229d0c5798cf414b14f52219e65ae5453ccd32453e4163a2428c942fd274c52c53d5252d68aa48098e549a6404cb79a3aa68c77e860c04912b4d38885fc04adb1d6334ccb23cf350a943da0a51a5a4b8de2c4d13e4a34e996d7 (by decide +kernel))
(b 88
(k 7 7 6 6 6 13 0x32ca31669d2fca7146838ae3f9524a92e53a4468ae482a32a0a2253ab612f1132c99254a19099e17a6b146678f6a797b5b21acb48982d32b66582b60e27d3cf34154190b1c80a1a4151d4369e8894e9fa82d7 (by decide +kernel))
(b 83
(k 7 7 5 5 5 20 0x33e42f530c24286a6ab3aff4f23d417aa9248464aab0720eaec1539adb4c0c9406434f54e0e6baf6b3b26a195d50ee627827c3692c70d333cd17a879c847ec151945cd7509213f6029d18e698c78292a6b8d3adc4431dfabf2221077aa235b404f369af67ec74bd (by decide +kernel))
(k 9 9 6 6 6 18 0xadb0d413453d3d4cb09f618d188932a09e64ba1aa32424593296a0a2ba1a888a9214f94e5614447961b4c6b8fe7ea82c710569a1a8897e6394ac112169a0ab798e34d05524c71a6cb4c9ae20e9ebf52117a2f5a688af75d61ccb6188ec1ca350ccb1420de4fd6e42c7b4e9e0d66197a9fb0e2b92e6598efd6891130c232cb5eedec198e9f916a34f68234cf52f46d18e30da71115c909a263c6469b0673010d130c619a24ba8cc1888a329f074843d69f8306093e47b14b37aa225ce2da6122689871150d8e3451150d55435071d51d15d8295a7aa0ea7a3a4cb4e5a20288a44a52cc4f84aa324ca3cf541d4f27eb6d350d7b508a93449765b3c4e4ca9ea86a08a1658fe2fccf18aa0b044f32434aa5ea27aa0c04f352813547013cc519e7af3257211e32cc1445464295296b3d224a5015e89cc049f4f4f3c28406decb69c5c8094a4fdae52573ad84cb1596619e6a0875414c93ccc1196618ea4597a17ac33d5829fc043a8922d9961224f94aa93048b8ea6f1bb3c4058662b1c1012da3290a8cc161d0430cee33d522b98e65a5a4654a7ac75fa53d11121a7a3a9ca830110131d16a7b3ca530c1dd971769d1c06b7aa648b13ec3699fa53cc327d293ccc71fe0e0d3345374f97e6098ec35754f88880986d38c8c3186c75ccd10c351bf4444c36998ec58e8c11fa69a9f1146507678406868cab694af53d324cf142910a1489e7850cf27d467d0cf48b4e2e31c7e9ea5f9f32933cb30d3889fb1d404d152848c04f9465ae9d (by decide +kernel)))))))
(b 99
(k 8 10 7 7 7 20 0x1e6c1a6eaf4b511344c33fcb2a0e8690528cb1578c34287b53a5acd0232f3508d511a0a1a9b9474dd8668c541fa5e7ea2a2e915404b128480a2ac322affae828602c341d2951453a782552980b0d5e2c4a116c430de3bb0caf518c6538d362905225a2405492bc829f26ba8c202ad3e5325f9493fcf95bd734b6c29ca9a7ea6e82882b0d7b5d1495cd2d5bd86839a62cca32fcd357d3cf75b20a98a0ea08226836353c44dbcd31e41fe4223cbf4bca38aa0e990fe219a65f946bd4153980a3220b0128c8f688458fe2bac515244a920a8aa3268acea1bce5224480a954f11e598ee2bcbcaf0af4c9ae528fa0fd5f99a8aa2c7d34d62548ae469eca3a38a1c04c52c44054745a62969a67b2861a2034f41622cb0a7c0434e031d50a5a689fa3fc80aba989fa96b3429a3279c56f6cf (by decide +kernel))
(b 90
(b 88
(k 6 7 5 6 4 15 0x12288c34bf41507294ff2f4af08b3355e9cb2e6b8d7518fda197e057b7abd0734de61013fbcd5b14c9934dfe0b645a3e8e244ff3447fa8cbf41d9ecb1437b (by decide +kernel))
(b 78
(k 6 7 7 5 4 15 0x91658ae4bb07013fca722c774b448a8430ca13fcaf28eadb2ca78099ed31595a445b4cf95ee0246582968a4c05611fb195095a68c544151580916c194ea38cf286c311 (by decide +kernel))
(b 83
(k 5 6 5 4 4 10 0x2859e285fa8aacc772fc444a167a2a16caf35833d31a4a230d3e505699a35b (by decide +kernel))
(k 9 9 9 6 5 24 0x56c751bc5f2247f25cbf2cc65af40d69cb0eb69960c9f17a619965694a9f8bd32d5e0febd45caf509392bb06cd20a17282b0cb33588b1acb323d96c3b4c3f51135a7eb79fe4bc65598b327cd72fc8096350a5a4b5a67f9fa284bf555394847527e228b346b623aff24480a3aa5344bd2fd964bb3c2028b1fd967c90a67af67ea5a167213e519344d3548cd4b4bf34d4a32c1fb1d24512678b33fa2c34e0288869c0511619727c9a28f5088b32ca54fcff4b4914b83f91e969a68b25ccf5682660248dbc24288a025719c6b3f92ea99a269d6d5e0599feb696b34d34f9af151a620ac33fccf265969baf63fc9f22d5e32d7a32c8b4e49c8fefd34d421964f98669857d6ccb4cc046790aa9202679864b932405fa405a63aa8642202d31fa8b9a67fb2d7b2f4699fe61203412b645abc06f35987017e9fe698cf86a863235d053f4cb0bd86a0a69c0662688679865cc04659424599c75082b0eb6d327e221154e53750cd145eb69ac04ad3f5f2a31013f59eb789ad04d1575050ff432c72f53c35c9961c3fd0d4f4bca58094f8cc5480a868ca9ecf65bcc888599e6a14f52d444d12fe2a405151744151167a7a8a8a1448eed314288accc92bb391864b9665785094ac325caf4885725d3e4067230dae6b346b6c108b52922146cb05ca8d3d6589a348eebd90a9697e4ca2c6797e4909929602af14aa16193e4051553565414fd4b4af202a1aca7ea0a30c8099c375950545a5b5b0bd809524cb2cc9669114e496a230532da62022c2b3404c32bd1112e9e68a2f5b3f5f21671533c6197e5793e5982bec24299cd715c891bcd30fe2a679a2404348ea2ce0a5f9a3153f5175b60949465553f4af0a5809a25995e67b2de747 (by decide +kernel)))))
(b 87
(k 9 9 7 5 6 21 0x23d1980a1a2ba5395cff1adfa83acc25257459fe1430115d3d668d65f880c544062b4f435114147fa8280a6453cee4bc5c798ae5f92e83a2e8bb78d35049922c573ce8ecb0c9284ae4a539445016597a2524cc359a243016988b19a7ea64bd50d4d315397f88f18c13a58922358a645bf4ad3198a6bb2d478b822dfa699f2868c55994d4e8fd34d6243632889218394e7ba791122c8abfca3d3d1760d6c3185097ecb29c8b1014368e45aee889fa7badaf614fad9ecff609e6a312145d415646b9ea1a8094645e22434fd54e3210182a650d44519504699662a9468a8d619d426bc5c3d932c9a382ac5c4ca429eb3756534b33e4a31012c532d3314c14e6b6bd9014f51522a5741c9728efd28d169f117415154748ad1d6213ec98092ed116f51c86a0e8ea2f5b20acb27265a820ee488ce40d6ccb324573a8d61ed410f6949d5425ebf4508d26899682c5415ca158cbd4e5417ecd602203154a5055548ac6507142658c9202454e6521425999c578ad6c80a32ad992cd4e81fd92cb07741d935b435010f680a228e95c7ca724369a8391594a0aa16288abf4cd4e4c511d4455541c7f7eafc51d5d4854f668ba358a1235775195a3258a7b53901465074b5454851122a83a9f294e54d13ab3a2243511aea42a7a2a518509accea69eda6c3 (by decide +kernel))
(b 101
(k 9 9 6 6 5 25 0x23cf648a2c47a7288b4d170794f91e112b122ea0a5e9f64d4f30cb322ea51d427d42ad45882ce5355059745d4f69c0441480d750743517698fe29a82b248d335fb3d101479054053e50a2e234d317aa12b4574847529445a8a48a822bb05434f67aac59a08b9e592828a6589228b0a158b34bd7e834d05459323f9228f79d1c4c847a0a83a2c9930d4246899505a63b8416ea2fa2c5049947b4c4599a69ac55222c5051ed396ca4464a5445174f91147827e0ab130cff14234ca1589225295a5ec0447c5c4798646a53196683d9fe8b3d4bd7ea744594a292f32f542828414994fa82619fca590822d6321505452951123da60fd34cb14f96721415523f5054b4a4a1a48a3e520d366c0529444fd4e82859a69a9e8b2350d8cc548a93286b5c88a028b88ec05450a1809324ec6507017d1cf63593aa7a2e2c53ed345afca78f31ed16485a627c416ba4fa8aa0a0e88b4c7f6283355a5e9fa7b44480a5264a235d4e869c05054448093a7e95244a2c90a02992827e9e7194362a34d532035b3ce2e9708b90545e72cd0b95f9122d92e8e98a3fbf48b916b322e6986b48b2a3fc86021e4d34146997a4f9863f52eb919a82aa480c662a404892b6b7afc9735c7f5085c95a5e967013142f1fc33577809525091262b0e8e19b17294fd0cd34e2e3a8fa3195a910cd3f6023e91e6b8fe62a853a34d1535cfd1b4505173fda69f1a64b588d30d669d25a13f4809524497296a2262a0ac3948319ad4716250ac66b92e969ea4eb3532a30c54896209f5c912479668d14fb094a974745c98af32c552cf23a5092e208da17e6d47489464a92e53d454a11dcb14149712e9f51a0ed1 (by decide +kernel))
(b 173
(b 104
(k 5 7 4 4 3 15 0x4ca8429d824c5194f4cf4054606767aa4c12751515c8f2e4ff1d50145992fd (by decide +kernel))
(b 167
(k 8 8 5 5 5 19 0x2845099eba9212c4c14c5462932fb492294c343165e9ead2a2afe3da53050b162c04518cd3f542428fd6799221a82a9acd3f57328cd33d8d6b30a54a5a6669f23ca022539734ca5404c50d33357d34a03491e5733e49a935b2ac2a2a62fd50b0c6798a8aa527ca8e809053f4f940529253491e5866b9662447d10151d1d4653d4144951b0c2335cb333480dccf6bd21a6b99a64a2e192fd536528aa927ca5f2d202475012c242a2a8b1ecb325dfb1106b909f294894a026b4ba5a3d8a1464f9274ad1a6a7445293249f4058707 (by decide +kernel))
(k 9 10 6 6 5 19 0x7ea2ca731537122a29f2404c57ed948684059aa13046f698da42a8b491fc479f25f9426287ca45a60cd3fc04c534cf64faf43f532a49490cd50a661a3698a428993160a34d49435398ea8c4a4c5509925f822d227cd150559d0d69c4440519434a934cc519a7c9fa5f9a61f95a7b5e91d50a9a28ea1949493e6231504368ec19490d889119ca6264cb45c89d1f67aa2a3a98a1a4c69a5288ec04fd334a74353159869c34fd414a6a86a3861b360b650186cd9cc16a6a2a1b73508a125c1999e35a02568f6d3090bd5a680c769227305474f9968404ded31a63f9667eb0ca71869f1a69e8c325cb327cf2be8be7b475494c57a33cbf30460a52a9acc9704bd45beacaa3b3dea829f28697ad38885097ec117ad3444a198aa4a5b1d27a809869494a2cca34051127c48446c3514a5609fb4709d29d3760a443e57aa4a5a8893e29aa4a85112232d45d8c80a5288ab62b5d03d60228d3e678ae339fa9696d9a3347e8b70123d2d0dead32511458369329d53521315634b496a3288aa496b34889424059a1827cd246d2fd05202992a4ad8a9151b49915c8f325314e9fe222968eaa362a2d871722a868d646a2254949484576192e4ca2ed7 (by decide +kernel))))
(k 7 8 5 5 5 16 0x1013d4fd34486a5a568c99e8f54f4cf7e879a0250b062a8887ea84f53fd2d315470854e51566c0511a0acc94a2213aa1444cfa382860a7eb3cf915a8296701668509668e99489344ad314573f482a5e62a7c67932a6a6e7ea3e2ac30cf669fa359328883b0c950a5a7cb347f6194ebf06699e80983474556159d8717 (by decide +kernel))))))))
(b 121
(b 61
(k 6 8 4 5 5 15 0x11d45489459869ec15372754f0a12ba9761cb11e53782b351f4b4c70de6488ec04f93258e0df150c9619cd3710d824551f18ecba394a105a3a5afd404a520ac957a0eab (by decide +kernel))
(b 85
(b 131
(k 7 9 4 5 5 15 0x1374eca4c122c572dea0b06514c1a7996119ab9eb4532cc194b4c63a024faae9ac545556190a32439828aa5c405054c4a5639fc484b52426098a9d414352b24bd1515698ff3d04996a876998eaf121498fe59a9a2995f3f1014558e618e664a5b43 (by decide +kernel))
(k 9 8 7 7 5 27 0x4fd470fda39a6a0a9f194d44ba5a9ba327a96a4f5474b531465014d5377ec7c8c85ea6e9ca83194c60227a274753048959cb34dc43c169a80a6b1f04ed9d714dc878ca42809472904b9ae51c163f3f0b58fa029f95e5291961997477e89fa8e56c058f6b13709d90a7a94987058fd0c7e861c14a38f9fc0f99096a9f95eb5b4d4580952bda872509982899344b9232a3245fa2329892245ae70547da620a8cb4d454f48950e4a34d6a282fd41582b10d330cd78ca3e18245966639413e602a7c66c6416862870558d6907ab4ed7191a66b96663a653a4649150d1f92a9c30c8932d012cca7305fa92a82c516b699fa619ae405415254d50c6bcfd2e232829725a96b8f8fefd5998a2d463a8cc544831cd3b5cfd49224b528e6a16b5766e96bf54a5ad019ec740bd2be32f9b5a3a2330118214ec9a1cf48ca8653a54406c6a3166b17ea5b1705ec052152441572628e252a251f69882c048934d8e4e869a86b931d5e414292b9296cec598a8fb4cc74c9432e480abd4217321549412027cb4cc7089a0a0ab0a3ea791f53cd656d8d461734f27a5ad8c5d31d1f50c226e6fd20aa0a9321588a085d51c93296d665b4e4a34cb955d435853d082a826b2f557b5af6a31a6a19534f98905082d85497ed0cd39487e994893145d2bd7d2f54d0653e91a8291298931225fa5797b41608b89974f2946194e6b9429893d32e8efd1a651a3e4b97a57b0435cd3b5ae60a761bf4b325c8f32cd30cbace5d6ba0a62b38b5202c1a78a192d8cc78c8c131d294665b15 (by decide +kernel)))
(b 101
(k 9 8 7 7 6 26 0x2f56b15a0aab013d4c73153d534cf4c51f46423d550cd474b95658d8ad05214d6027a98a4563e1895256b01aea721525091e9331cf527e6252b4d2d344555a69a98e1a73dab869cf68e9ca2e8f882d1d1541c80d5d3d33d1f90863aae16980a4263c568e4fa2ed3989554f483a0aa3a2ad330d17949a2105a3c55553d4a511731285178cace16a7aa3293013c550e1b8ee9a9eb474751727e9f6b021cb6a123c9317a15b218f9ea5a42b642c2c54775dee70531d2d66d0c4891e5794a1ea36922932948fb5a2ec90fe6898a465434e9224a87f50a5a20abac568e648ee4f88cc54cf4c451d6f8ca3ab398a8fa6aaa9a29899f631928ba3ec2aaa3b9ea68a63434b70efd119414af7e98e69a0e7a82d68298a930141d1f4b449a3eb7b4cc7346c640498aba3b96b949ea7e9a3054b4c9a193d50d015cd2d67a2e9725a62a824750562d495a898a53053d52d66907698d350d8f37 (by decide +kernel))
(k 9 10 6 6 6 21 0x62b5ccf30d471dd170f95aa0aaa99e96b34a3b1c67aaa59a5e8b8ee45746bface33d313d52d3251766e1c35d2d66cc58aa0263946334ff31e8e18eb33f87ec5501c18b33459b5552123d9e6f19e298cf35c8f60d0745d9a63a5c2d4ad699fa2ccf518ea11fd32618a530cd320259bd53d8e835ae4a13d4ad5351d152a28b6a09ea609426194efd8c890b4c14eb92b5a6f5069b0ecab9882c04b134d9aa0a8490a8aa90a699af9415414f6cab51eaa2a829eb042854d14d05b2c660e19ea393e5994ef57f87eaa53523c5994653bd62e286a7c14a94951923283b4c829628c9a65389135cae31d1934d3283829b0790aba7cc156934c80ab469c9434e8298c6483a747ca865ca328f2a543658a93734c989a24c95a8ec1420ab99e9eaa695a52a3a33d3d404b551c7729dfb190cf344d659919a3bfc55428587913449f358764056ab7966536829e834ca163987012a4b93d49f29cc53463a30ca72e63307080a9c9f4f56731547554ff699eb170d6639051af1930d0731ee715ab83e5a6598873457750c59c7489828d334632415af29232cf0574753d7e96a63a0aa1ac66ba9c5998e538ee50bfc1a6509eb195556faba871711934c991b5725298e6b8a17f9192995a8ea0e4650535e7b154b91951d0708751e0a7ca7a649ea83962cd2865989092a5751c7fb9820ab92a4a1496e7153e59a5896c0ea8292afd539ae9722aa7a8683b1d5f6b (by decide +kernel)))))
(k 8 10 6 6 5 24 0x45cf51ecc305ada602202a3dae2a47dcc2029397a2e9722aaeaa75b15a4492f1f272929e4498baa3a9f29186a3a2e24268c56e630c486c268a8c8aabcb51a33155917454d72d53119e8b4b8c394a7afd2027e88a99a5cb0b4724e3a115315862c268c54b10d11f62aaf3153155bf447889058f882c54a55353d47e421faab7a861b34ab294c73d50147e522acaf4b84852582b365e1565abf45894a16d9b69615318bd0419e94a8ea0c451f4354f19eb54f5fa66cb410e448eecd4b4b663a9267bfc8ea7a988524b95ab3eaa07f2be9298c5529a0ad22531d43475969492e53e25a86c545056268ca4996384150d94aa6933fd9abf1a2aeacaa48a4c74d74162a8f9114c6b262a829499a10e6bbf58e9098737242aca7aa393d0599fc4347d8a58abcd12d60a7f8b353517a091f4487325c9322d4a27b053fe5a9b97ec9 (by decide +kernel))))))))))
(b 159
(b 125
(b 129
(k 9 9 6 8 6 28 0x61d1157ccd1fd450ab489faa28b64592f234ac30ca9265ae4eadaa7a025f99a2a4cd1af233f8cfa2966672d5131863d95659835d2e7bc150d405232fcaba98df7f0414a117495678fed7335867b8f7335263792359828477534b9561ef1157d53465014a68a28b533350e19ed789a3cb1aa66b92e3f9ee69d04afa46514f744d1e444ce66cd430d137bb0e0b6c32cccf19a445239bb0eb39666744f2630ccd19ef761d1357d1e9586199c8f54d13bf8cf2fcb34be9c6b8d7498b6458d72f96622c3dccfa9e4d0e0d795ae6a5b3d234bddc1736bc45eeaaade3dd01334774e4d791a96246d751513af926a3089a4cab4ac25a92d95630fd59888a920c9d4965244529a2ddc6ba035316b353359f431111dc8f86a2a8ca562a4835a4b558c7e9195191e9e98243519b696d92a56c36b919495634f5675fcfd4ac525154ad1925e52b0ae68a1156ba56c32c5594068216b15465453f5015069e1866b9fa30f2692ca54f9a8f723ca38f88fc659b6b1154357330d1ea58335877f5dc8322cbbcac60a0a6999a0f666b0cd74450534cb12e45f7ead35311161ad54bac8c3b18d7b585a4b566c8d294456654d2b23cb5558c323c8721a8ca7a58acf6b52ca6a224990f5947cab2cd4620b7f0ce30ccd4798b730d321dfb5320a9ea02b311f8ca8280d8c232b99499b6b115464875ad867ba02a3a2a2644c8ca1aa147ccd9ad1c24561948aaa46226898295822365498c6419a647982cf26e260cfa39eea49924dc45414a47bc968a0715d55256c450d2e7139e811e916197256a57112534128ad15299a3360213d4a50188a26875f83dd0f1122345494cd44cbf518a2c450d2228744d6620256c452f2f (by decide +kernel))
(b 143
(k 9 10 7 7 6 26 0x3f552c5bf91e56a7aaac44415eed11297eb2488a8269ac692894c45fa8a87ea52c754a5aa4d144443f62247b1cb669911a5c4c638c344dee96a4a8a9110c33a8ce95bf5394942862282b4e8f31054a5264cc58619e3db1e4793122648c92a54e2f8de6096a22658afe23c45051424a926a73dda7771a2445eeb7a2a5090528696b191e4152b4d461a72ac9a252bf4b1988cf6b11548dfa9688abf52dac820afda3a85931d4c94e52d98ad633c646994a7bc0414e7e926a9a6e4a8be8f3dda6b90a4d2c733f59e64830cc95051354d4e8f699ee92a5a0912a4b144d1e2ba5a7b992c791a6acd42c136cd82a029bb3eb388ef322a124a11fa95678be438ce5a88a9fb771fa9698e5296a1a679c55423aa52cf98867c654108352d9e28af354da633c0416739b3e4682901a2a6233bf52d4d59a0d382ac69aa46338d37eb3d4e0bd9b47f8095acd0fd40536a2aeef3444b531cd321d66101bbb4c8707379a2234cf629b3d263f4a99e6b1cc556859ee9718e628ee5de0a4ca5a3f6523fa6e9a9050c12b623155399a30c3ca2661a1c974d45ae6e4ba2667021c9b33b36026092e619a71512982cb4d179861d1d7f344a55053913653c04b53cc4059a975dd1318694aea6897252894a22a7489e629cc780bf64627256a2210f113454117d131d6ee415115dd41b5a62c37b83de228299ac3405260913dc7f1d5fa8ca1c44c998aa6a949477ea3251d06c74055685a8c51d8243a6e5a86056d929a2a4a6a23d9f4715c6718d7d2959b48cab28e67a5a48ae210ec348ccd9ca0262d658e79972296b1b3d2ef9 (by decide +kernel))
(b 123
(b 151
(k 8 8 5 7 5 21 0x4f5fa5aaa660c456d5cd2b26d23111435aebb8e65694a4ad234597a44553498d74dae6cf21a2227e9646f324253112f61b4b284d15ecc12d6b24e90d20b394d4fd4f5471423aa16aeca66266b0c3261aa4a8e19b4e592a3a7a4b9371198a5666b4c16156e227e9a2c3aca0a66cb45c94a569fa325111053f592a3d758622c7525cad69a0266d142233986a8e9182e5434386f110b986db5ae4e911a2841586a1c466222287809113045f5f4752654d2f5775b5234154585a8c5ea9296a46698aeb0e8b25 (by decide +kernel))
(b 149
(k 6 8 5 6 5 19 0x55c8dae66a8298809b67b36c7239c949a68f6b5926a192353866c8d0b24d6b5fa4b053f494a0219b595164641a8298a1747066a3c94a629cb3cc14b60ad3 (by decide +kernel))
(b 146
(k 6 9 8 6 6 15 0x1052f60323445292273115d88a0b4905754b56883a3983134dc67a463d98694a96228299aa911388a623d89bc4552405329c91396911a491e94911b9aacbfa9294a8e80d144456d24dae9ca8b6b (by decide +kernel))
(k 9 9 7 7 5 27 0x19e89192a4a159352c9e92645acaa95749ece461d4c519929cafe1f8a647b366398667aa6ab0a3619654f47156b1aa790aa593a9a94ba99572d09e9173188a0a061d647525c7b2fcbd96a2b115694e0a79496ac32fd3564888992c354d4d26d56454c14c69e12964a8e96c468a3252d19223d564398a41c454a30d132e2a2a8e249164b96aad325722a4735154320c4552d435452e587296799a17d48c4565b1861ad263c442449b96a7aa5ad2a9863aba3aade67c454954e1a25ab982cc49eca563094b0d6944d3588d3ccd12944d2d518e6b799a939cc2c4368611267b0ccd15b52d0d98b169499aa7ce61669822339619ae7b42c8f273a750ea654d2d7e814d870b54d5614b21d86559275953d7b08761abe5ea8c61b4d49b58c34c434d8655af7652e5493f59219f11b1cdc45652b191eb8a729a97b4b54b4e62741035d42b3916cf28e52a299b0113982a22223435fcb6bd86ba26cf29d0b1ae7b222c3418d716d134d8d744d561563dafea6a6a8ac4d0133d1625b111394a5866ba9b3d1112f6b237aea5fd0c8b2944a56d314d1295865fae5015182aca56bc44cdb186796c8b324ab142c32e49ea8d2933563a28146c39ec44a122ccd09ec45159cd8d355356d3f5459b9113f4b6b0b13a088aa0b113242beb6c553915cf627447a6c7330d9e2d47b414bd29ca99e87b5fc3dc4529146a93248f55b5c21602cd0cd82982252c38888ab5ccda180eb018ab5d577713d519932854d16992b2afe0572860315b69448a858e2b5d2f56d6ba9a6499ab91af2d091889930b2224a4b964b024b99b4517b2a48b9ec4e9323 (by decide +kernel)))))
(b 133
(k 8 8 6 6 5 20 0x2fd1315c6f5eca53fcab1e652972971313a87f99f3144e725ea52a725345079a5eee5fb0ea3cac26267a392e2b90a6787e5e9fe911fe95cdc245112f54e96a6e479e6c30b3465425e8f9438a1a2c7319c8c9f22b66aa1a8d237f8a9c4c23e26a49ff4b1fe8b444bf1cc9cad6c5a46a34d852d199ca62a39193e51f1324637a6a4d5fe98a8d111f288a1c4466286932a4a3359619133fd19528bf3e494a62a10fcb12f498a1498a5252a24415867ca53394d5e62b4f35268a0d196ce4f92f5314a45ed15593fc344827c93948e92a29315e98a7fa84b0a925f98b1148829ce6c3294b12fe56c70bd7c962508c71f25caf44ea853712d594c786aea799625c8da3f5188c8aea11b4c73e5162f463d0c675ad194bb3422c7ca5c7f1bc5721d7e549863996293 (by decide +kernel))
(b 149
(k 9 8 6 8 6 24 0x25e52d30203455f962d32b245b348f4c6ef1557c671dd254652d4dcd7047a5e87336eeafa0ac32acff0aca7a5fd96221e73134c23d6a2da1c43a9aafad679869a86459e6872c662c748c2452ed720220d2d3e4b51ed2e20a91a85161e6a12a4c135cf9a48459370548d723688b499a6cd14d6694a9894d4a4a129acd43898c158f451a6638f934d294451e3dcde2acf079b1dae28ad335df280a220c75097a4ebcd45444b54f4c3988b923c989e69294a4587e8711d2608cb4cd731e9359069af6c22f4a131ecb4514979ac33130d9a4f52f4c44bda71148dfa33531159889e6c708f8883e5e68891e8cd662a9298ad3514fd969ff47202252202d358eeabeaaa9e8ab31d4730d4a4bcc622b2a46a28d322cb518691186a5098a3da6b924661d0d630c73060a7cac7732461a6b926ca93e4c18285aecad331eb29ed1408382b3d16699473e46730ca149b34a19625f956b9af4419266bb2e1b936638bf31cd72ac83919a6978a9fea7 (by decide +kernel))
(b 155
(k 8 8 5 7 6 17 0xe21d5623ca8acf0feb30ff57d7b82962a2a2ca356c48d9f3d0d73fb0c30e62919aeada5a22294cc4d756cb1a5ace51b1c293012f646968c7a99869a923a08cf98b3498aa661a4c4456d82845d0cb331cab324f394a8a28b1128d012f64648d9a0a7b5e53653366a35d454c4f396bf47f9f244672a7a6a94929569119e847b4e4a94662ab339535352229156c61ca43fe22ad969314b553554a5335fa495e6d3 (by decide +kernel))
(b 151
(k 8 7 7 6 6 22 0x59d7733427a92d1d0e4bd150517788c4cff22208988a328744d7221d6a6693a44cc52269e99266a4d4e4d9136097a54d195ccf31820d1114c1a1b5e224e99a82a328b48d13678cd5944452262a5280a2ca693a79a46a332466dcd7e405233cc80a8cc54a56711198a26cf3f95b1fc6f5b4f348c44d315392e51a4679acf3d262cf31479ca56606d29cc15349da39e69cca5131a25cb1424e52a548c918ea799fd8611352e22912268332451e26aca96a9ae75511357c932e4c930e22a494262ae694ce427a94c4662973cda64a55948d0544c6b8a961a729199e5994a35c875cb1460cf44a6daa19e682a5e5a0c564c449748ccd505294068afd (by decide +kernel))
(b 145
(k 9 9 7 6 6 21 0xd720a66b0cad26c40529829f266bcc182d753ade61922a399a2b9ec1cd9abf50c29c9b2b4f34057a1f3194050a16c9b50a3c67a025fb4410ab320c9d2dac479a0219a86558f642850c04c134545678336027ca85293f8679fea15897e18e5f96aa1067a3d7f1ed427c8ea5fb34b2d168e1fec75146796a224f9465fea153a2c18e890f6a118ebd11cc51bcb317abf0f30de61af52d35d8e3d8bd31d7e2f0c12d46f50a1a7c9867f05e8bd8eaba3880a8e37b1cd7334335876322c6198a9d1012ca6a5898e37accbf2d458632a6a52232ff5649b8095a5c97e5aaf54e44cd710118529a685ec64892fd3a45a9cd14b50aa30c32fcb32ad46a78518e282a9ed72cc9d2fd4563c4466986799ae23cf335cb12d9560f66198a378c13f9565a96347518cd33d1635cb12cc8f26c38a8a6b9cc6697a4895a42a22305aea30ff33d828b2d54ea918231d052d57728dae458ae5c86b9ff052fca33365a304a931c56a0d434a49d3444497e3fdae6295a94972a2a9d7a292f323c11a0c7b29ca297e8b1e66b8f69d16c6397e3f9363dac41ff4d5397ea31feaca9ea2acd420b1b5d9e2ba8ac188a5c1467d2828cafe8e6796696a7a1d482a747f07f59c5b31e8ea33258631c4046f63986a1668a3c4ccd3cd01528c333c575c90d2fc952c4a5334c94a4c51923a8b955a5267a2c888c3a3a7a9497e5ca8c30d4667a4409b5ea8ccfb1c054e19f013cc80b352d4e52efd (by decide +kernel))
(k 8 8 7 6 5 21 0x2ae7a63aee6199ea9a9250cc479cb56518e9e916c50067d665aa151d8268acaa4cc60a9a8a0cc61a5581e749a3a726b90a8cacb314b44b5827ea6a429fc8c8feab26296a4c98b454625ac13f4874d4d14641e73150a5aab13150a9c98a5a68a4cbf458d72f64b150cf4655b4f47796896c466aaf87b28e6225afd3fd223fc82c5488a9d1e64b4c4e42b539604a9b98fea48c74891624549605e6a2d1ca394e558fa48a8a3f9bc2a545a3afaa0a04a50cf2daf6529fe5586ea1d4c31cd329d651478b54d4ba39ae56af64a66926f9 (by decide +kernel))))))))))
(b 149
(b 123
(k 9 7 7 6 6 25 0x1eb2324d21454f951466896bd5a24152367c0c22a7aae4cdaea3ed319a68afc4bda6a722aae9a28f869a17155759ab50f568abaa525a69b068fcc434d9e9896e85a5a9ba467e869c1537b5c74126819be0a20b032071d6796e63d3c8eb5c5355db18b72d6066385cc1503244933e56b295a68f9fa3f54958539296466baac1830334e0a514474c550cab91ad683a5ea594b69265895860268a5a1a6f535e728a9f290c949085956191b07253450b7c9ae98a3a7ec4c5a8474cd47c8da648c838f58eade0640cd35fa626b89b1fa96a428e97eab31cd789d04242a19184762a8f23b6902d4b9809828f2853643d751311d3d65290a267cc948392c50afda6858bf62868a6ccf19ea144cc581891d7448e92b49169292594a424059296c751355903485133e5ae9888ea47034c498b4d2f226f94148749443b14207013263a98a26ab206d74868347 (by decide +kernel))
(b 105
(b 143
(k 7 8 5 5 5 16 0x1e6c394c1501465211265785c3318696a62908ab1bccf30d6a2429e99afd14b809867ad74af4716a6195e30e467ab1c415fa908fd474b14856b1128e0cd7eddd47254f552d3944521c39394453128e91c74a51013a94298c56ba11548cab82a3d39484cf5aa9c9188ec05294c4cd4ca5c5151d3d479a5e06618a663858bce4253a2341 (by decide +kernel))
(b 152
(k 8 8 5 7 6 20 0x25eb5bf52d3e49692da5ad6c9d1cf304998643ae56aa298e2ca79ae642089b5a9ebaabac4a96b97ea5e18e50b0d2d15230c9683474bf576228cc544660a88a8e2748d1494457d82c56d64c829ddcf3a78ab99a8ca8f058ea26aeb3ca4a2261861516ad9872f2aeba7c9e68399a57482a22b2e4c14943d2dfaa11e6bf47450af4cd515198a9932919a6798aa785c8bdb28bf6b33d4f0fd7d8a94f7eabaa08aeca54b314a5c5622b11137e8832967cabeaa96afd33e22b291596888bf6bb3d06198b07284fd90a3229652649294f6225ebd42cb052beb2a9e2aaea962e49b2845f20b935a91da796b41cfd3cd5d669f24568a222ab3ce52a0c04b5aae5ad574b6be9ea2644d159789ebf4c95952d57622445ea4563219b054f55d3d4fd3e60339 (by decide +kernel))
(b 197
(k 8 7 7 6 5 20 0x1ea41d197e9f29c90790a2225905485373e62ac34044462a1fb075748f4548ab0c4389a524a411f058a87e7edce8a2ae024552141d5944d9a15266c1c30e2283bf4897a866c1c58a0e4e98afd11f151fa90a94bf8e83d511a0a4ac5464fd3e65b47051d52a599b075251390894a8a8f20a94dce2a9287ac1d13404ab11e52a0e4bbf4a4c563a296c32fcb140455ae25fc751388a9c2251561a268091d4651341d4b03996aa93360f2117347c5447a2aacbe462cb68ea7861c551d24ccd50519bb8b8a3d07c9e5ca387cad4c7475294057b4e4b0abebda7294aba8edcd1140cf547b3c4046f4b4ae223154a473404af3d54e67a0723 (by decide +kernel))
(k 9 8 7 7 6 26 0x1eb41090aa4ee439f2c32bc5b2ac484fd61cf50153cf34955d090bd4ab3cd6183a9eae87e3d622929f26680fd4bc75255b73aaea9e62bce02a11525aa0a66830d4280c75fa7ca3c186fd47a0319242ae9f355242484485ea7cb0cb5acb5ea299ab6a4a1012773a92a3d218c8ab14181a4266c1c4e90362a94809b63a4955d40eaa2a54b575038983f683132bd552d4475117e95e8c93a44a4679a42a10774d843bf6aacd4956347052a0e93274972ae3a576268c95daa84768f114055f41d195ad2919b4553d62798cd2c4b514b3e58a7999a3352958d053d4054f90d6c184a18ca922cb26b5a9eaea224751364d11628ab21d6548c8ec4562475232ae023d54f4151341e9618ac9aaab1c44f9335074067a12654a235552d232ac7cac2a2a0aa59fa558ab30d4b53eb6c50c37a8a79ccaf11d82a22a952d455358a66ca501061b160e6099ac992e55a9691cf642a729ead8a952d8aa396a8091d88862c151192a2630cf54f5115556529e9751d1325e79a1e06cf11d2b6d68888ca3ac321c99564889f279a8ac3a6e93119b59f39d50836afabb9f2a2a6ec362814262bf68ec3898a3c45193e462ab2afa329bdaeb60b6578964ddac8ea0a7ca2656a0245a8ac55388f52d2f584202fd5c95e61b159d44eba11347a5e7997a49ac69bbe5113364a29655b150346537a7c542ab05678be60a9aad9e67c94218ac35754148d05495013cd1940c4f58a50a068caba92b3deab6a2a33c9ea2aadb15036be26292819ea89b169e3cc9e9fb5566ce47c87ca3d255755753f3a19eadc15473cd1d3f511629113e57725d3740d074655d8a883c85114952344e832d (by decide +kernel)))))
(b 95
(k 9 9 6 7 5 25 0x5898a2c4c557c4d012169e9fa8ca0241d5e60c0c50830e330581ae2aca0288850c4d03609574455940d0722661a068391653a84c557949594c5404fd9bc5415f237e88ba2a22499e692ab3211194453d31491abdfa8199e8594955cbd7c915909e6455234647e9e7875ad25057aad824996a859e6f94868b93019d5efd2065ba853d3cd01554c541d2518679be479c868a73088942ada0efd2bd0389d2c42cb53268a7ca4260957632aa7e8f34855e9716e5c8e6ad99e30dfaaa92e818ababcb944de74f049adc7741c8b50aaa9e9150f348e02889a28c91689a8e61a84a7555fa12c61b26919ed773cd371429741c405e683c0d5f1d0b553e3a2adfa44ca52bd631ccc1186ba1e71340450a4662c7444d195098b0b247118a880a2af326cfd4b883bf696c719e8c98229ec3d54c730616b9867d55f22dc50a82928da8eca56581890a32a12bcb7142a71650748dfa0539455ef99e8b942cbd0f6aba8e49a5e53d7263a0e7998229dfaa14962a19eaea468cad47b4954f0fd79d04a780b34182a7a0e8ec0e22649e6669f242cc34953d9091d325453358ea08f98c941484a553cc37ecb4485654f5725899260903475253445b948cd3994e1e639b35f224ca77e84b63b0388882a0e7ea2acd224c53451133d8640d560cd8ac8421e16ab94e61ca43ccc34994efd24655aaf111fa88c1d5e049c2e2294c74cd63d0c7e92e80a2228f13226a7a33154843ce2a7ecb58e017260e1e0b152c53630a427c99f135a913575414b59a0a3bcc9b3e5fb134854f2d6964b4f3304ab31d11a1921454e6126a7b3515b187ea2a83b34ab4458731 (by decide +kernel))
(b 103
(k 9 9 6 7 6 27 0x20a7fa84f50c38296a80a16d126261ac685dac5558b3160a80cdc41587192232305391a459430542cff61a6c798aa52a6e4ca8a8ca03250a14c60a7aa974f1ea8cc4c619e6106a5b0e3212ef330d5f5a8afb0e5a0a92d60ac39b8c391852d4253a6e23b16a19ae80c164a89b3430c9b1c452d868ea14c55cd1f334bd2c44da5c6309742d1d20d5d314d1292c729c335e6b150a2c30ca7186bd214d75ced6a7ce422d8f1182868a1662a928899a8b495f219ac322c9742c5b3d8bd916c73ccf92e5261a2c3294b71e697494c509cb0cf382b1ccd0d76192eb996847eea5a84398e4191ea12e5166b8d7335f25eb0e3208f21d166294a2bb0e6e13652a2d4b25d5f4c525808a14c48f574c53ce271514249a9e58906898c323a899fe61dc552315232dd55494ff44c839c82e47d2c4b7305451b62a8b20d1f0b930cd78aa4d69496323fcb535cf3274c1a386bad483047817056b906a7ad24ea5ca142d1d48cc316a931ae4995261d5d19045adc8f5a9822d49d21d8620eae126b52dad7478891930c6d2448caddea2dd252c59a173592c4618c348e8a58a7260a4aa917258b344ea3311162f5948335271958cf352e03030b55ca528893a608c12d5862e68e4150152cc153c972745b92e52aa4f24a9620c7619722e6062d8b9b1c145cac49b088a33058193660a969717261a969baee4dcf440cc717285829630b2962a30c9190561a322da96c7908c740d4d3455d0c782a9619d3d6d9c831c9b30da3494e5252aa60a7a8ca4b1196822ac3639722d92f05406626b82dc0d21899f2ab (by decide +kernel))
(b 137
(k 9 9 6 7 6 23 0x16f0b21d5f3cc2f29c58a2a1424d9bc7d23cc120d230dec51dd86fd0485317eac68e858689830b56c830a14e94e9b119265a29313a5391ea92c4c53cc4653197a4653a425e90548d654848f4da3a7998a41692fd8ab1c24658b265b9365a94e8b1873d4e4937eab623a1631c3a8b742d06c5a5a5388e49a2e2aaf0c13441e7478a90afd3258e479153f50e3b8908c79ca82549722c992c55781a2c782c54c9304f953d21506b6122fd3ccc94e4f942d2631d5b4f6223f45931d4e15da3bf50b11982c5562ab09e98ab709898af3a394e61936c77e8b741cf31e623cb73ce0a83b1c7cabe2a96d2c0f590a62b13150b3451647936888a4b448d574f33f55532511485263cc504b5a3992fd2171148ca75596c829e616a629831529dfa7f8f35748e82ada2f362b0697bf4c948cff4458e0f32dbf468a4b152d4a757962d71216395585a72969195252d414082a16a18c982c3c59f25be1c48e334f2e5258a92523218ea17e973153e6961865ad567a1e7152c50b5055d989aecd2321264ec152f15c498ae54ac52d554c55b8829ff49444b11ec5b6b849c559a414b1315821fad12d592116b7a0a7303 (by decide +kernel))
(b 83
(k 8 8 6 5 5 22 0x60919669563aa46838a1335058f905464c157d1d41ca51ec4b0431ec734794262ac663a8f2357b0c094c14de41a463d9cd6325285a3263a46af52d8658861a6305474933f5560c564b0e7a30d1135c978f90548dea24649c2e0321091bf44c92254ab623a4d2a56d08d90d6c35508ca3e95b054944154757ce6a58f65290591a0eaf61a024596a0284e6c364e0ac720c9358e1607d20d425691248a0e8590524694c650742d3d494f92b54b57b0d9b150454d7909fac75582168ac855694a4b113fd861fa829fe0cda5a4b7731cff91b0d5e14aab80d0c45493859fab7 (by decide +kernel))
(b 143
(k 8 8 7 6 6 19 0x26de649c0c26e06558fd24694a028e88eaaf46abc0d2d5bb45210913f4e6559122dc935483f5569196e9d52d2124cc157b0c28e919cd63619ae18668a72a5ca51d28b49455191a2b1406079504cb5cc37e8f54c5823d531575213cc9954af62af035ed214e49b25e336b1262de327993a1ae7998705445234c5fa7c881c15313e5112bd821af053e4fd4c69690835e07053f56240e02b528a233453052d0c137bd5870b286a59ae14b7e90591ad69d619261870544616c718630e5241926808c34a5393e4c14055e3f58e4b8c3858c335d4b9090330c61c66d6cd0c30cdb5a4ca2ac4a2a7260bd4a2c06068898f41 (by decide +kernel))
(b 173
(k 8 10 7 6 5 18 0x18f19325529c9bc46552a7a729d41c88a0ec52d4cd2bc3d58e5796a96bcc18aa79ae7fa32aaaa4c12d53d4c58642d012344151d42de661dac7350423a4ec14b152cc13f73ab0a032935cc553d8e126c342c61cc4d75559b211726698e3cc4799a8898ec3b58c725da216ba2b0d634c4978c818e9d58f2ac3a588eac688b0e6e12e2ac9798a22a5c15194de9e30d8a20ac32356b26e8e905a798a8b58c976b83060aa3a22c358c973cd4f968c324cf3314d731cfd1871957882c2cf316e8592ea5ca461cdc82c06bb15 (by decide +kernel))
(b 163
(k 9 8 8 5 5 21 0x4ea961ea9d88a42fd41c274cd4c521475fa83c5410f111bd1554abaa5b14445fa9699a7aa0ec11f2890f9464755095a5e95e49a5a44a0eb53fc20249952c7909052d4cd265253e4c34b482cc498c062a4560ef30935b897c8d2d4f54b11550a1d86b5a0a1598a98ad73fcf56091d6687ea8ac3344c1296acc56322527aa22c54649d284629267eb5c629fa66b0d5e1ae2b93ab73ccb924ccd30d11565455a91d58545a0857a5f9d314c13360222296a8a7ab46ab030a2c84a2c55594c4f563a0e0b65098a931364c9262d96ad781ac4619ea1015a95e88c74f5222c3818991868311c5b1e6b53252318e4198a819cc619626398aaf608f53fd4523aa2c56ba22ac348c475759b0b09d8198e6291942c82a031548485a5a8cb1d2520285ae4c3a2816b033f5a2a0a03050c3504b564c937ea0285c84829873d246b18e88aa3afd6b831515304b561bf48a9153f5a2416d64498aa5a0252e825896ac72de62ab (by decide +kernel))
(k 9 10 7 6 5 24 0x2dc50ad5869199a58bf4ff404971213f60208b5cd42cd35de65b97a839ea1197e9ea9d619fe96b1c405452dd8e404f9799fe1faab61abc22b11345454bd2d5099a10e97c456a2227a8de68a6cf35883f53a58ca632344b5444c54b9562a55d344af44592a084d91ecd2bcc5444ab80c0c4046890541d4394c858e9ea4a3d4214b126e0a979ea80a7b1d27b113fd55272c50afca56e7fb5e06444fd3252115760d77114bd37a626ba229b81ce42a94e5374458e579067cca4b56187ca848520c9b2e4d70af404b5b5986aa9fe6bc0d3948632080c85555092a7ab1c9b3fd254f4465011f4b516a85554b95ba7b03090d7e0a7ea86989f241b0c8098765669034865a034653058e8d1b5aee43a7292a02a2adc1aec782bcc0c75495ed1444832e60abb8a92bc3d4e529444b97eb0cf91861866bc1642969724bb34152d1444b920d86389e66b9f32f0689aeb782837cbc5091663a5e31e626bc14f920c3451eaf61a03198aa4c4c6caab8f6809238884153161a74752d499464c59692e262f330ed62748d464c524c50bcc09325d263ab123a58a6f118a95d111554a53256a16268abca92942e2ac671d25eff04f5ad5c8eae4344a15b9564e52d455459b9194a49d2bd0e36817a4545b091d156ab98b594be22c3818aaadca931d150909f5922c88e9ba2a5892e6396aad2464658ea14b42864296cc4b92464c69eaea6f016682a6468eb45014649755d45274cd142688dac37a84ba4c2bc9d2149326d06c32e5157cc2c50a024c5014e96262a2227427a891d5165eb0caf2c4c50c3aca9e9bc462a27288d66062dd071752d4c52129f112623ea2497404c55c9037f84396ec3315f2105b4adcaf2452f21cb125d3d7a89b206579eac32e59ac1 (by decide +kernel)))))))))))
(b 161
(b 129
(k 8 8 7 6 6 21 0x5bc2cf38eabe7a9faa2cb5253fd6b4bc0cf5493259a4b05b583452582c75560456d6b742da266a4b054355e6085f9ee679e6f55165a2fcd13051549696475fb2910b33d160c94dd16b77fa4a55a2644cf711656b3d522fcb91fe89a7b5551854cb4d1525372fcc92e4ad52824aff56aa4b13051558cc92e566494b95a5493255e556b23252d8e8bbad6cf54d0ba78af94c447baaa8590b9b9254bd0b44464ca4992ac6695f1d5999ea7c0411594b45113fcb353c991fa7ba2a8b82a6a4a51f3d4c944cffa5b5ca5a0a42c192d12ce16b5c7ca5c95ea889fe3fe2654d56455531ee68c94c94050ba78d155cb54440b785ac60a7a9a2889fa3fa3ec935e3b39 (by decide +kernel))
(b 123
(k 8 8 8 7 6 21 0xaecb4828416d67c9a329486e25ac428eacd9a2a48b696ca51103f15e533706396a8b61aee3997222c7366a4d5d6488acdd7f05bbd6525ca2ad10c72db599bdad2125ca75767244535524f554d2153515898648bf28d457a8cfabca521a7c2c2d95a1ea7717cc705adfd92171bd2f16ab74597e5fd4e5768a44cbdbb8c31165bd863789922d754147ab06babbce4bf2954551c8c19a48a2c4899a60a92830f59c94cbf4b53194a2a4465e16b0b57d25899ae8f87aa92ace35775b4f907aa0d6f3935e460a4d665298c1444d0b64c452511185c35151959192392a62afa3eb5ce54f4b0c390a9eb5a9a66a5e4be967ad8d01 (by decide +kernel))
(b 145
(k 8 8 6 6 5 20 0x51be529434cd1a27fa9288b049e8b0c452d53453a2b956184a622c768a9321063946c37c8b329ccd2d5ae86a028884169280e1cd144430e1a7cc4e427a863b0c8f99e888af3955577404f525dfb4b22680858c7513434bf63a8a4e44bada7cc7d0d5fd5540529068ce53d556265c9224b8e6bba034b7e8fd404b9305450a31dc7f10529254831ed8e9b868974952854ec31155c98e6888ec56929695a80ad64242cfd12d5d227155fd1d4055e1467cc55294b5aeab1834a56f3448ab3e96f3055b5c8b4469685a3a222ab8087eb987ca02c719a88a028ad2d0b908c71e6c1ab27c9ea8b45497405fb4f2261139ca9279be501a5a22a29ff25 (by decide +kernel))
(k 9 8 7 6 5 21 0x4744c52db1a6ec6a3acd1f2aca2253a0eab95ec10d11a2c720e6294a3a4a51d66a9f390acb360a4451d15a7ca6286cb482992608c97ca629eb34abc55862aaa5b0a80a638729c2b5876b105aba0e61a2a96b34c14f56a2228ead6b552486b0d7e202c768843556a5a2ab5b1d0520282a2a8eaae4b8c34151f2dd6acd1a260a2a82afc82a1a68cb55e15982a6a59b3511a7c84116d7576629ca6a8f91f3e5055dc9ea2c35da21776bc163eae97e58a8ccf5589ccb4c92c51fa595d97860ce47ca9266a166095e187313e67256c149ca6ab2a4a569f28fd2e2a0ad2ff0e68b0a62a925661aa6c2c2ad9efd3346896b073d48599e5aa96a6a4af919b5f4555b90c4c116c58999e3dad69b8d72cd298f901344f55ac86a025a9af4b1866b9ea97be5372d66199e55c31cde41856a7a8bab97ec35ae16ad8f6cd3f430ec73e616adc4c63c947a99ab1c7e422acfd35c7b030e0e56c8542499fa7fa2697a2c20b4990aca4be4a98d2d2d0a12145d4bc9333cd782a1a7e97e9292f298a886a030b1ec2fd2d5ae16c74944854947cc34050e6ba7a1f94f48507a5a4a53e5b15043b0d5d2d556fd12658a2a7aa4b1357cff578414b53464296c2c42d13c3a9eaead692ace6bcd55f0c390a3e96a4a689aea7ca496abf1d3fe72f3 (by decide +kernel)))))
(b 129
(b 133
(b 167
(k 6 7 5 4 4 19 0x48eaa8aa3a4752e7b84452e3bc8d525c891c452260a8d633257f0cd4dd638cd5c1568321caf26d463daaf012336b0b5ddd5762d052ad634dd53556327bce4f3 (by decide +kernel))
(b 197
(k 8 7 5 5 5 19 0x4e48ed75191397aa3ad108ca726490558adc97404f78ea5eb526e9ca024ba644756e16ec3264972d511476ee2231d404c1326ce97e1c4451947587450d18ea8ab89823460218686d74d1086bde3a80d66229790528a7aa3a4be5519abe0c16eb5aaa3e27280b45197aa8b530c1618999a9a28aa3e3d6722728c9eb295b4c14bd452bd1f82dac30d6b20caf2ccc1649625c8618ad4747751a843f2dcb13063247602cd08cb0cb5919a288aa666ad6ff (by decide +kernel))
(k 9 10 7 7 5 21 0x16355539464528da7babb0d12311454b0a928caae88acc2855238902ae9824e91f25cc95b8c54a4a9675554351f41891a52c359923324d1809572ce32f5097222b12944b51f68a3289404c95a8c90ce82992a9254f70df293458630e2c52252ad4f74041cd194b5055a9eacf4195d28d671d07a96a4b17d6e438c32e54b132f555d6959dac94a2279a5eb1aea8ca2a44566628c125ccf0b39c9e6c195a7ba8c7f2d60a3619a3396099e7be7c67a455d1928cc05ea1235b8aec19ee80ad56b5751f2cc86882ce5694a67aa95563ba3094a0cc92c5a3405a28c8b530ec9c141b4a55a92294a22b11a2951a288a8e3a6194b2975d20d87414a34dd9360d662cc8354d6343816ab78e9235d4b81a305404c98ea0c8ea52c3afeb330ed6af2928c93748d594bc91a8cc93de224152347d014deba7a919b5d146885765b1148cd15a891b44c1e1d5dcb861ad668c642d54d2cd6f39044697875aaba689ea87088e1d6aaea5f46464d13d44db0c88acd5d9b82bf07113d5232651d64861c64a4c450d1369133d82ff1468ea1a285915c56a30c932c4af4c861966a2a3257b24b127b1d2e4c19493d5148ea46b580b3461a3268919305294069a336d659840652cd304b5455e63dc62aaa82a45154648ea32808b76933847602465865cb34f3232b53dd15a2880b34f5314f70b725accb90d15b9e64b9ee9b1a2c32bd4623ab528a5b92eb499cb95ac2d63a57986a323a339467bad69130622404b525cd11eab1b065ebf (by decide +kernel))))
(b 181
(b 151
(k 7 6 6 6 5 17 0x27a92afe565254f4a3c74f50dd0d126b7454f76183d6c3294451d28e8e926bfd24476528ac94f7bb88aa4a9304760ac3a4a4af719abf22a7f404cfc5894c35115150551cf558d0e25345564f52fd1d838a3a7ab330cb762dfe8b (by decide +kernel))
(b 143
(k 7 9 5 6 4 20 0xb9ada5b92e419eb292020897aa3a6bca45d25cd17e850b0cd19c9068ac65250fd434b54953d3dcb14563a67a02ab01fac3599075994ada55d2c475465acd45b9ea7b82ae731d584d152d19404f5948f592a2aaca6b4114761bcccd (by decide +kernel))
(b 154
(k 6 9 5 5 4 15 0xc986a235f1015850d4a55619a60a25860c366a2280a8b292d59eb78d78ac64f30d760a2a22b1d69abaa59ea7e92966cf4163197aa228e9e64760255a727bc949e93d8eaca929ef4f (by decide +kernel))
(b 197
(k 8 10 7 6 6 21 0x16f2947417cb63392949501066c65051c50d94a02b35ba4c28cc1335ae19ad782a8a041c15aea2ca51592b06cf094a3ab3259066290c7f019b0cb710d94a4a8899e2382a02f704665288b5d9e5aa8a8e9ee2f95ea08fe8f106469426492661ad2a2afe43846929eea7dbc2c4d15b8fe8095e6099ebf34c4664a10147633295b8ff073fc0d154ca5012d56e5f9a61a729a2851c74c32dcaf20e5bc9505c199e23c8e88e95a64b0cee30d7e4788dee1ef49496de4969eab (by decide +kernel))
(k 9 9 7 7 6 23 0x1a2896453d3d433d9a60a8e7b9570d19e61c551108299a8950a226091d2ad322e9a31918622d1eab8be57aee2d9e633d772bc16d30c335cfd54aba7b97e2a4fd6498210d8eb0da621ac335d9a21ac34c8d37a8ab1755f5f1a65159134d5e439ea678772dc872bd9a4649915cc916e318ae649e657ade3fa2dae8311628511434bd3056561828e3286a1c972deee22cc35788c95c7f09930dfaabd9dae21b19414c1334bf2bd65048d7304afbfacc8c919688a1c89fa8a98246622466c220aa1444c1598889eb453f50d232669eb013cc4196645b250e2c30507a8ee7b2ad3223a3a688bb19bb87bc147d5a461c64d16be8c126a35b9862bc3395e30adcd321cc3669522cc2ccd38695ef308eb34a32a68e86ade4986b92689d1adcc34588c90659986fd5585bb35ee839828a8116b721cc366a2a4b95224d4689a2d04869467eab255a7a88d2c0f71db788cac6d76791d49a2233d055fc7b2fe5b55c12982ac4c94059a60add6612961a031d094d76dab1a2a88b5cafbcc4f63a3352660a96628d767a2a35de688a0f460f75bc75634558752eee30d3d34cd1465111eee62d5561930d2cd3d314d722315a78244a3949e6cd575ea30c912d5531fccf5a56f455415dc64aeeabaa6334af5b894adcbf324f352a224a59f01080962cd30caf244c92a4f394bd430cb78e99a7a96268bde8b250619ec8b1ead328cab3061a20b494a58d53d154f44f68ed316a2dcb335e8f198e860c14414d38eca565405150b3a4e528aa9741928ab52cd733c2f9ae6791e0b34def3903daccaf454c35268e35ccd2856f5047f34482a2aa09a645467a2b111fd414e746a7a2cc992a96ff (by decide +kernel))))))
(b 165
(k 9 8 7 7 6 27 0x576b27e8913f4fa9b2ccd120c5a89b22cc5335a6689bc630b54596692b3c28f239c95aac9ae6696a246b58cb0c20caf7a82d5627ac35395a49d4543d6329cbf4f74d9153dd8623eb52c5253149d4e4cf0f73455d30e468fa32f524acd23f41828cd2828f8b64b95e4ea5aad526522c341555494e4f711546513054dd292748ca1aaea827ba2a9ca6e8b20a7b97268b0eb23050d0d794a2a82a3e9c99efd59adc247198284a5398fadd7d29462c355d7a848d6ed752539306aaa728a986cf1fd37ac86bc8d83416821ea91b5c7ace53d30ebe22a7f4dd55bb807ad7679365797266aef23808b53448cc148b30c80a2a405194372eaa9393360a94d668ea310e519ee64aac4e55356565678fea09928fa8e8cc4c1ee8aa6cbf488cf57d25324b14654789c4448ccf25caf3f5ae7baba9ba8ea095689a22232cf435372ad1351ca3c454735115bb88892f7735d232ad9f4f0d145986ae9eaa7acad18b7b78f64d992a098a3f8594ad5196eaeb3cc53265a12e5091147abacf1fe6a9b88ca22aaa6cc9317064e56933461851b3e327aa1aa0cb4c5a3bfc16a3d9429bb5cd32fc6ba6eb35ccf58095235c8725d4d4dcc14d4fd6485072e9cc8e8e45556283014e4cf5c90d1067aa475994894b3da2f315332547899e67ec1c94a46929fa5c9a2aa82ce1acd8083d54166d0194c34cf4969219b2583949889ff2f (by decide +kernel))
(b 197
(k 9 9 6 7 6 24 0x8a9ae575dd5f1dc1ea66c96ba22a88b5ebe7eacea28cd3d6aa5fc8343480a3a4a9154e8b52bcbe30675536aa57b7946b721a589a63f9bc1af292d4fd30c9d44480aeac39aeb3dbd6e8a8fe2c5154447f4782fe2ac351dcc4558753202224c37e9521ae7aadd82304609a37510191a95194e95e0c9449fa4eaa65c986b734c770b549646d76682d69a949eaa29fa689721a3294dd25a9add6225cd13f45bc0461a74b12a42c49d91abcd34a8404c95ba6e6bd4d675649766d8343c7c2dc87264fd6b8c146592549a625323588f54653a1a2b549545a4c143f9113d4b1474b9334415eac15b97e05ac74cdae9a2b780888ace27dfd39479a657d776b817b1191896b755d0d1692b56ef516e619a280d14187295bb34d335c5ba1c3d65288a948f0b78292e5fa02688bf3e9a66b90e9504ee6a7bdc5e932828202a4c95eeb72ccc34e4c9aface4756710e3baae7f061a022da4a4af723a7ad56e6a9cbc8fa0a9b8ee4bd251bd1d6691f549aeaa8873250547da6a795e930b19ca3a6ba0a51bfc23aa323cfe4752656a0a2a6931fd3725e2a11dab9dc873245898264b4c16a5198a4ec74af91a26b70c95a91e489426896251ab63e04663f238eadd3721d55246c9b785b9a71d2fcc12be020c388932bb962a325c28d86a93042b56eb516f01061ca5015196e88d4c304eed323dee0965f86e456265c982b7092c8d052d63a61a26f716ebf85f83105445554663b572528ca4aaa8b780d4c28c3b8e91e97678f71ef452c47bc4d0d24c8eaaa5a986899ee9ba4b538387b8ee4b90ea341e9eab (by decide +kernel))
(k 8 9 6 5 5 19 0x2e71d12d8eb466091d37ac2111a3a7b1d429119ab144f63a9ba26609058ca1b15094c76a725222a0a3294a0a4394721d05496a6b196f6f092aaeb1b4cbf8eac4a385bc76c77715d8e91da9b26b191d92894c36eef720a44e82bbb0e54e4a4145721da28a868a1a92c756f1f23a9e886c76c6c9aa6b0aaa10a37cb48eca72a47513d1882aa7958f913c38aac7515928d14951128cb128f131258ed4d9356632cf22a3463a49bcc2829aa3e4e8ba6996a68dcd637ea2a9ead254e4b01 (by decide +kernel))))))
(b 133
(b 122
(k 7 8 6 6 6 16 0xa94a51d4b491304d10d1919429aa1a8ea0b472bb3118268923ae9052e55bd192eb5a3a576222528e972a125c8348d53574c19ba6339051b0d059ca8a5f99a60ac689d3c20e529b8d191a8a29cb63f93940a3a48d82475374b6625fa22c9096ca5115f88294c4c65b7b334a161b2645936b1a2693 (by decide +kernel))
(b 128
(k 7 9 6 5 6 14 0x12630e738eb454505257e858edad3952d1f17e5aa968ecc4971065f8b32dc972fd6348c2d566aa89ba7a1b655782d56787025eaab7a7d8d93ab8af5149b55c51ac698ad73a21aa32ccb2a8aaaa72b58f94b2fca14e5634753d79853b0f6b1315bd3c416cb693cd26cd (by decide +kernel))
(b 167
(k 8 8 7 6 5 22 0x56c14bf324a725c52c972fd2328e1aa6ad62e5f2af0a382a4c9894286b2f63041b0e3204b9c48ba6c660a58e1a46626465675709ccc622b297e79a52252f34e53d82a3220ac354e6e918ad3cd310f398a4d370499865099f194dd5a9ca26599e75766a3b1528a143155a4535ad832f5860c35592f0798858e931d4a672a986793107733d16b594711574cd61962a9c74c1344f9045ca53141d86c91112232920c534c54961ce66e064dc53994b0e96292b2aac832de5c5576360c8590a26f7 (by decide +kernel))
(b 123
(k 9 10 8 7 6 28 0x11150c8d074bd0d08a90c9b334a931eb2b6ac697a8aad2269490d4f5291f71ab1b24584c732563ac911ada9b9b21ac598288a4642ac22c6b4a4688d2561264cd50a0c94dc4304c988d1c9184855688a8a8ad2542ada9a86c74549f264850c860ac50fa11196a3aab20d133261a2146f23b055858b39139a4a8a97926565472b6ac98f114e65ab0cc4c183260a88cc5135f94745505919114552d25b31cd889c8d5356cb99cac6d10f9050c762297b3a58ab4c541491a5296aac88a5e9244d1d8698b3156943513c2804d986a18ec464696d24c15b57e476b623b4956d1164913529114b50db08f9325054a68a66864ac666c8d45193059e8c91ed3d3447c98668ce561456635d096c44f932491ce6b25ea8a8eac62db2d3147d3068e20b4722698ce4bf58c88b244197f072f5a24348889cc465ab49168ac4d2f474cd58c88a2a67a3b31ae85eeb2c35755325cbd2ad4547422d863350e4dc1527a30bf61aa625ccd59d6d49a5e52561a288ea8b294be7aabdacae86733cb723d5396a461932db0a9a839313252341e5e44d2d4c5074be92186c9948a112d5bf2ac32ae72b5d2c55d118eab2b09827c961b898a11d4dca6d6476ba19288ca5a2576620cf61c450d574c1344f94c5462523448bbdb0d2631ea64764633caea0a8a9f241e62c348f36223295150e474b92d611267ac2915b6b2ae982689f228e6291b0c86b1698b367337 (by decide +kernel))
(b 144
(k 9 8 6 6 6 23 0x10516b4e63357524bf3449ec44489264da327c8b37f815b113e6aa8cc4c93b38af2cd1f156acacf8325a8ca1b8b45422a9b2cd19a588ca87165541d59296c3519c1830a330d4ae558644cff455a221a7ca2ac3b5867a3ea59f260a45854655716c56c55554e60a2851930645b268398b8756d6ba2820f65274de4ca2a8f915a59154649126d56c3155bea5ab525ad198882a74b1344c5083aad0d416aac2d9d311673456355d255b0df6b29298c563a08fb0cb659c148b46473444a4a6219282b0d3186a26888ff5ad2cc1ac689a2a8ca963daad4e44d1d14b86a3b6b3e545262a4a3268a2286a5a56a3ab55fb1c82843516b733d0659898d953d0831925a9d51933cc12161a7c90dcab0e5a21a83264c30ad2c4de41933052cc26d62b2a7a409325cad45b96651a0ac78f861922589724ca2ca71ec9b47c8349859b1d1916537906c3454b523eb123aab946a5820ecb315a91d53ab6596aa8ca3e1266f20828d2cc320d33055085560a4a9293cd051fc9386b0caaad4106c37f8c386a3eb5a0a328f65ad4e8ad2d5b578992d4c31317ca1a22cc71ed322b9068aa4c9e90d3e47ca8d863dcb48a9f296861a9c651ec9daaa7aadabd7ecd21a44d92a29827fa729e88ec353db394759e5e5c98a4351329c9693d2d90d3b95ea319caaac72f2e4c5ca9a212d5561a68b1d3d335053e56a586323448aa22beb16c2a323fd1368b1e932323e4550552d669890551926c5a4620a8c91dc1ac6a320a5f98ead936f32cc28cb3324f32dd9b1f0a74659a9316aada92af446d697 (by decide +kernel))
(k 9 9 7 6 6 23 0x262a294a57a0e5cad7113e567314d1292ff434969663fcc32fcea4145894e9b204ab5ad2244c5acd14b5727f98675186b5a0a5faba869a27fa26914588898668a32a6c8d0d3fc7fcb55f4718b7ca0a30e7a8c98a868d1564cf585054f4c54892e4149697ac35251125a25cb782a1aa495667a32b516ab2b3ebaa5ed198ce4434f94a58625ac3988872ad6755d465e97e5792e4c68af32627c8799a3313e65a131609a289cb5071055acb5799a27fd2494abc98a9294af69610d3fe5a89be529cd92e25298c142d5e6569a2a98f6871473ce5a9aa8cb151556262a2d7498b457e12d7cc34c5be8a144c86d1d8d5c55729cb1415292f5458c868d25194b646246b0a5e3fe322327cd8565c3b0d6b20a62a928ccc4b14a448e26d19c8af1564a51345902478ab4d86d2d4a4aa5264c97ea6b4523565398e8c197ea9cc45653998a0f4b0bbd763a9cc8d8588b1c8c97220c972c4b72cc828f959672a5a3aa72fc8cae57a41c83913192e47f474b117a40a648ea9c61861a0d6a5397248c35422329e9f241cf355f0ec32c4b95ad1d21b29579874f45f906c32c42d76f8c9625ca644a4ad474f982a9d26cd0a6b455d2d5232a5398ea8a4e4c3889f25151d66911524ff3e52360a1b37 (by decide +kernel)))))))
(b 131
(k 9 10 5 6 6 23 0x8ac8535a0a9e486f6c31fca724c29d571dda67ba9e5faaaa995e054c852d4bda664aab4153eb69b082a7586638d1968adb0d8a28f5b5ecff2b50e3d5117b87ec55268b08ac74ad3d511326f6b3111c5ab6908f731505548fd444f72435b458a0d6d2511e8e8dd150f788a32609f22232d486b641a2ebe63aa6ab11dad810159a84fe499a6a395e61dac2e6b613b2954a7a4b9014342be02869ea54c94f92652930d8766a6c47545949a280986669ee4289850983012a4b94343f0d32fcb5a099a971a6adabcc315e474bd2beb69304384b50a9e9ea62ab8c661c150d34c931a64998e85b5a2c9098e668d3214a14b97a579ecad9172d44e2a10d54b4cc34f44d9866392e4595e30c4295e80d050f151412d71d30e4218a46a7b05434bd2fcaf4b62a6888aa3a2bad2a2ca4d13e501a7d6d1355bcc1655346f3f5361eb2145532b9dac4dd3c26e2a7e9824492e6399280d052d1214552e57b15a6454fd4854918a7c9fa8295e96a2aa998f1353d5603a9fd8e599313d95634caf2ad13524f52267b564d158a82adc842bcff1ecc72fd9f12cab2155944e4260e625065b1579901324a3a4b135ccc753d6b54dee2623a9ea12d6b45d1d5522a62bfcc910e639fecb9a64bbce5f4b0c13dc9329cb14d9561fa60a14b13d5114b4c531cf7106a38ee63aac51d565f9ee9345855a227c987214b55eb7 (by decide +kernel))
(b 151
(b 181
(k 4 6 4 4 0 8 0x136f73f52146492a337312d49 (by decide +kernel))
(k 9 9 6 6 6 26 0x1ae5998698c56830d4f4d14742ce8ebb9ae63c9412d66a3ab30434ae63d8cd366bce8e7a8ee4bb56679a2538869d5255b859bf44f5fa86c54c52dcd361c8c30cf335cb5334a715dfa18659ab2869e67c95a5b97e9360c4e5a31d0fd434f94b48531d26d70b9d3526439195997e919a6a78ac4c79824e2757514d129d118aa92a3bfc4553d61bdc314699ae5b9675d3444b1a6c37e89ca8ec32cca7082b1cd3438e2599aeafd055d23ab73fcf955e2a10a66bf4284854668e8ec557f5b14760a32499454753125cb7246499e6c3c3a4a3e4ae11d49b071368925888b2a62a49eac735cf32e4771153f6728e8ee919e7871520fd3e58e5bc4cd7444bf22e2a4bb459e34d31082a473934d9d4958d1f4f9436271535d4e60c86a32233675858246a4acd30d4523249b5c565e7310ae3fac249ae4d12266bac669a9d11a085ea3291d04cf29c9334511079b4d7e5492ea98f36796649bf52558941494fd098c568292bcc9333ca734602434f93f4c34c4f5584cf404d1149a3a3261ac2678b3808fd68c8e420d389a4653c55477fa5234c69ac4c931c436e65cc69a65752dd7a4e6ae564913e57e49a3b1557d2d069a0a5398e609a35d2a5faaf95acf10d21b2d2d4f98a8b98e9fe19b1580894c34bf30e42405a2454cf89bceb617a88c5505524f54b4454fd3d4ffa093a6199e96a4ab3c585491150b4e6691145716c323cf93f5017ba6c2850d56d65445318a98a46445632cf2c4c5524a49ea67a4b01918d1504c30c730c7f2b4b92fe1a98c544c4f5cbae668ca47a9ae61acc6bc8d251864b62a9185b21d66299a64548ac04fd524b0ca4cfb9a2de62234958d6d3f5150c9439864495a91a4a18ec33e44b48d490c38691ea4dcd36d3405ef4b (by decide +kernel)))
(b 121
(k 9 11 6 7 6 26 0xd14944b5058aa7a0ff1551c4d2964c86a2a254d3554fd304f522a22eee971dd3640556a28404f9acc55ae123214574b49b21d168f97f158988aa8f674e56d4b5656ad7f58555b1886bd65223e4bbf5a2059b34d731eb28ec5458c856d59cfd05898ecdac9568e8639af1556a8a69ad4cf34431cf926d165797e6899f13c3834d4190c7d2331c48d168097e559a648ec696c564a0574599e52c54c5325864569e22b6708960a422995b1353c454cf91aae49a6cc551d637fdec15657b5d571fcff324b69a8de5f92d63a8e055abac1334c751cc4af3e62a3f486c54d13e4f59083bbf51519c8735c25afd34e8e6bace8e9054a4d75cebac31a6339af41141ab9af9b115a09ae67a5c80a0a415fa569a6b505060a7740567698ce43869c552e4b4f95a9aecd0932c5a61ead330cd73e51366c8411d67a5cab5bd5d30e0a64b463f5b05192efd6b99e9286f6191e06095ea366a1a909f261c54c9a09310a32d5316b8de59bf53955dac0cf21e0a9aa836b5182d5ae4c99e5b1ae369335b19e59a72948b6869564c432ada48932d73d51d33ed6a37e8c358da60405a67ec74c3596d6a0c84c54b5fe63a47371ae0f928cb94362b4133e927a9fa68aaa9ea4a4847fc55251152dd26ce11a82a02c72acfd33c8b1de9e65c7f53c4351cab6985061a9ecb42754917e5e947255ce2aad98667be42b2b52fe1a7c93a48c7b2fd9f21324285213e4c74f48b7eb448a8a3c34f590a0a0c9a39eb2192a9eae9213248b5a86397efd68ac48a8fea4b029e9ae3265a434ad2e443682b14b4d19081fdf258c564aab18e504ff5862ac0a4245a7a9aa8f3189a6f4b (by decide +kernel))
(b 181
(k 4 10 5 7 4 7 0x1dc8f54cfd3153111e989fb83 (by decide +kernel))
(b 127
(k 9 9 7 7 6 23 0x47475486b6d328d2d02d99c5096a8e95a4689b29f0e8b34ef6585750fd21e8e63b4d7355eb7150aed1ccf53da60873db4d7b29c672d4b74d98e56c599a615ab3ad95e4dc5516171adc8592b120c14e43aa6a38a91e5b8a3b4c8f65cd719cc7484b7ade6c6995eaecf44851569b141fd1928e2a455194059e21828d431533d4e5252d47626688fd18e5999e61a5a8e860a8dae0b47b5692f15404d31a6033b04fe44a8cb129d0505ec05215196ecf8a9fb8b4d98a9ec8c8a93628eb3a6da61a7212d43f4d36198aaed1c5050a608d2ae9f2568526325aa9c9b1fd422e6a0c8531a392d4d57aa7c544566234d0535cf6b1186a39ae629f269afb3d5189b2d4c502db3dfa69a8cd747834e2a62a7b214b55e454cf31d5b2bcc51154dcc52d5b83d4d3518b7578ff214b4d75759a2426896a7c95e8ca6b153d4b14b5161a2a4a9d6f4640a161b1c972d4cd53b5d6334d830a76198a6992e6bcf40c7aa9aea389b164e5194592146515344d74d919a496ecf4064633c455114872ac356d5d53e6f4b (by decide +kernel))
(b 165
(b 155
(k 2 6 4 6 0 2 0x186cf (by decide +kernel))
(b 123
(k 8 8 6 6 5 16 0xf535e7a66a9b232232d4d5294c45256369889b4d2955a0b41344444a9cf54d4d64644e5a94a6248c4f6466991f4b6ba30da2a4be42272347d87392273125a6793d4b5594e56391b068fc44186f591ca72b930f520a889eb1f25349619232469b305153e53147c0c9b3c44f95cd1f57e82ab1ee26b719f4f08b82a2213982bd56e62815a9b47896f5455a65585a58339156699775253d2b4d7478ab5b97e5abe53107dc0c462658ccd12cab35e3f25 (by decide +kernel))
(b 143
(k 8 9 7 6 6 17 0x3e50514657956d725c33cb71825ca3268abaa33d586fd0ab54ccf5c5057c9629884153d7c9a34754d3160891a22609a26494e9b2ac88931263755255b828a3a635d4e4d118cc335d6a18e6bb1483186b526549508d72e4a12dcd110e9155a8dfa16ec719c4b1ecf54564313141a3a321d4638ee5ca029b088c4e8eab055b0cb5a3a8497226a4afac1ac6a77ea2a0fd89d1ccf25c7a9133d59e8098e41a9d46272a4bf50d48461a2292a4228e91b0d5d4b4973dbd7260c37ea4a9e9ea4959382a534798880a468f08a9fb313d44b6388f4725ca7a9b4c406827e87c98315325413d5865783d58754cde41a9c7728e4ba3da63e52d304a7524cf5753148626455054864acd (by decide +kernel))
(k 9 9 6 7 6 23 0x4e50d504f94443e6ca968fec199e66a0aa6819f8730ca13e69296d8539ac880a9d2d156d725cb7414d10cf2dd9b67b1a231502230d518fa5b983594e4f94653d59cf50a7869f28c99e41672cd5358614680886d952d46501cba227cd849ca2268bd70e30cabd190d52683210404df195746315c4b33dea147b0b1555454314cf29ca37acf50506793b477aac69ea2b19618404c37ac653d5547aab35d5992d55bf43f4b76395e969ae26c232bc8b8a8d79e8fdaa98a6789b25857a8cc9698a733c56892b34fd51992698fc232bd6680901444b3324b52aa51b0cd755d3c4e4f567911524f9061cc53988ae67a9394354d555315cd8b4716e198926b8752dc88a2cd762864a32b8a73115388b1e5197ca933d0a3b3e629c9ae6494296cd42227ae1d4f5555d17b419195d988a53d5314d542b17e853cf434deacf57c67aac3f6ca4367aaaa9ea4b141fb656787e94e7adcd8164e8e3f4d3bb8fd31d7766d4fb88fd3d4af5c6bf110a3a38c734d256554f67be451e4657d473aa6abe9f268942434bf3d58e6bdbe4207550622fd3e55d096b5d3d464d3325357ea435fad8fd35c608fd6b95a8ca8f055cc19eaf98a5ed1c439293a42a6a17ab63f91990be40fd3e647654b54d43672af848e0a7cb0cab56ccf3050d20b2d2f5ae4958556e8f9312d82961524b6922a094aa49ae5697b255c5357c89abe5058c8a99af2d98a3c51d8e96ab6a989ca8f05434d71fadc51cab2e55f525737ca5a829054b6a63e5055babe2a1fa86a823da0b473e41f3614343e6734953e46b9a4b1556c4560b311faa6a4b35115829eb2d1ea7ea72aaa9eae9ae8c94f575f292cf59b13 (by decide +kernel)))))
(b 137
(b 173
(k 8 10 6 5 6 21 0x474f93243e51f51adc18a8782a82d705fa8cde444c94d4324c72fcb66b96f415599ef723a8287cb1d3618ea33e51929c8f5596f1507bce4b62197e66a2a5fc66bf51598a3e2833147c3034198a72aec560a4143f4cda0abaa2c757347d153e5a65055d4f6aa1468a993313d4f94d633470f9324874653d0ed151d4429528aaada607bace53c44f9aeb4d9f831057ea1a7a9eeb9aaa34cc53e4bf0b2ac331829f3150f5605675163af7a094155505aea2cb28fd3dda2a488e9928cbf65a66898a32a90f98a9ee88d86835f0fd5cd5559cc131d57665454d58b60515558a9454f9c19392a4ad6987cc54b12dd9a3f6e2afc846991d444cd304f9466a6649174f (by decide +kernel))
(b 69
(k 8 10 6 5 5 18 0x4e41a339638f65f95d4291d2247521c3b9125c9221eb4cbf2a562fd24686abe8c88e7c90e968af1bc871ee0a232c757d2628ea36b87b53829268cc4af82a1b472b4d74746f5bc542b5a68a8b918521eba9296a52c44a95dd467c856b0cbf29c913d888d7dae2bb114c56e64bdc4e6e63e531614af8aa5a568a6993237b8ee15e3258a3c0ff058a9928898a6ba3292aaa29c3796ec1c542cf1da0a4a689f250bdc699eeb790a579822dc6f4158341b157f1929ea655591853c8d11186f7495051257ba2a82c748e94e88dc45fae243aee41dbc5bade9311d505ee49a0a6090530d2d2d56e88b5c3f58653d56bf7b (by decide +kernel))
(k 9 10 6 6 5 25 0x45463c8c688c14362a3467a439f220b1534e623f4c18fb3c2ef054659e5f8ae9e8ffab23a5551d46646a7a8219e5fa8cc720ac355c609f2b74362aa7115a991547cb65fa4c3f4f951891c54c953cf54758e33ece8fdbc456465f8c348da783111474b7504770d167adf2351aae8fc8467a2a538a75bc5399ecd305475f0fd57d6e53abc888cf34d5f55d4d274c7142f5222908f550a1a85455258e99a7cbdc4159e9aa422aafd09cd04c390a3e8e9a28cb03114168e3f454a9311495353e4cf464871fa8faf8f921d054b50d8a890bf4506424e90e7cbdd194156e18e3b9d48f3dca74543a96e8ea8243afa7ca6a7b9053e62a92a8ea6c9882d1c484c38e8668895e495aec757cf900b19c9dcf6fda3b4c48c6b9d5fa378929291d2fd05868ee0869bd8e43c54770d915131ba8ea52bf50d247111bd218f84163e5f93aaf9628abf4b5498fd454fe7ca8c378a3a4739455a614130dfa4e92682ce42d44782a3a86c55467c8639a63b87721d114863e499f2a35483f68f3921a7cc54a3aa55fa715e1fb47ababe7ce0c919233b9621a261bf4c10b57ea2a7582a4a7cdbc3f4a3ab8f60a368a46fd43541444f92b47b4863f7f0a355cd31a2b1465fa92820b47579ec3460a86a8c7f4b62b93082a1b15518ae539aecf07e9f22c922d344966589156b9262471f0eb15538571dd9e1474547769946fd3f95a8f1314d4ee44521b4a727c911485153e424b11304ee3f94eaeb0a9097e8a9fa7b9182a64a86a62a9c44fd455359681dcea4895a7b29c6092d4399e3f8de7c97e4b4bf41a8f26038d26227cc8d314b41f26b96d4d91a5b25478869527b64bdc4e5a2a093a4150d3e51d35c8e92c82a1c9d8a9257badf16ab (by decide +kernel))))
(b 205
(k 8 9 7 6 5 18 0xa751bf43f6b25fa3a82c548f07f8a941264fd2d525486023f5ea16d62494b782acc47a524b9123b82b9ed6253b4c23da71f085182c734469dfd461a6a725c689ea2ba6e4ba3c45516b77e8c353e42cf29a8fa2aac8f6909f27e80ae8f28dea8f8de7ca2b2569bdc3d53ab1a3a3f9f253a0a2b28ea2315202fd1328f9ea96a9a434f9534de90b4c3fb0c61ca6823d51d92911414a6a4ac34ddee1ea8ca1a648d32de03591a71d35d21c38d731c831fd05484f721a6ba3b871dd9e44482a247bb3d1518f1d688c30ded3494404f9caa528287fc3a4b1510d62a2a8c9a682bf42ddfa69a9c0c747622fd414a3bd5371478761a0253b3caca9a929429bbdc7b99e40b02b1a725798e60a328ea428ab45177b (by decide +kernel))
(b 189
(k 9 9 7 6 6 20 0x88c051547d055f56d4b5457ea931d29539146d70c52c4972e4917ea2a101579168c8e2fd4b63a6be8c9ca2a8e8f79b9158c835cc79cc14ac9ae8ec348aca459cd79e8fe90a527bb02f912186a92a69eef509da3959b3a1a5d51d514476cf497b98e3027abdd7a3dd593d549434c713daac75a6564ac9aec5a3b49604c78a8d1cf50d556fb11105a495ec09ea51cad4e51d35d9e449f288c640f6f75bd8188aaaa9a1aa68f77a99a8ca5337cab0c8aa4228e9099a69a731547df2a6a5234dea0d33794ecd31cd72dcab15958e3b832654d2fe020b9dbe031d4a51523ab2ac237a5a7ab4c334f580962628de55850a5a7aa6edeb330c51d218c96e6290db2a5230deaa77e847cb75ea6c0c3b9d25538ea8aab4b48aa22a299296d8480d345251f4b56155932a69ead7156fd7bd0415fa3be5297b854bddea9c98e808525477badaa6c54f56b86bbe63257a1a0d3b1917013dd2d32545668cd8ec94619ae30cb135d8e0c39ea3f472cc86a3e8ea9c8ee0dfa292a2b0cd74764230c977a86f494b73d4fd10d405ea5aabea2a0a92a2c5ea8e7a83fc551657b0d9a14ea347c2f95e6184c5b5fa809f2669eb4706f2ad4e3dace4bdfd2569826d6f05334c3434672c44f48cce51d61a02fd1a24d98721136618c3b3a9a4752f2d35d9f87 (by decide +kernel))
(k 9 9 6 7 5 23 0x23aa38fc1466c347f2fc7a8c986916a7a32aabf4404b18ea9e7a8ee454cd2bd453d5872249d4954f3e8573d511415292fd371dd8628a5a947150fcde2026f2bd4ed30b72b4fd8a8aca3b495ccaf264fd49602186fd4b5252d4d3888fd494d358a0ab31a6304d72ccc7514d11e4975196e10151b4cb344457244b7bf869a9c97232688ae9b92e8f2dc837eb3c61a82599ae9cafe1fac31bc21ac344693935fcf90c346a9f198aa021ea7b4150129cb5589a2318c32cd9f2107d7a9ae4151151488c75462ef111dca359cf62228ed75453e5474a8f55151d254b628e3dc449953505474cfbf92547c9c8eb593d51d5b91d7e91f1ec753e4fd2028ea227eafe9b99e264cd3d91e4747b414c1334f5a3d75a32029ca8e8e8afc7547a2a2a7cc95a6f723a2731f08f28d535dcb74163ea0c748fd142c2d161e3f7f0689631f8eb3c16b61345464452a588a0ac489274c92fd058cd1c679864ed550d7e84763e9cc1451c35554452596869973111a64796a5b97e2dcc751bf525808444b7304b54956134e0315a78c7147b3adebeabf11404976052d34c40692969fba75fc4558e60a52a2a9e3f9f22bd628096a6999e4ba8e4208321a80c851f5ce8ea36b877515152fc15b11416929b534fd20ca311f7e82763a56856a76726496a8f91f115369252949b0d740adae96a58c75375862282c94525734dc7b4d946bba4b011293e4b9c056d20b6116eba1dc9b92b5deeab (by decide +kernel))))))))))))))))
(b 123
(b 149
(b 137
(k 8 8 6 6 6 24 0x7cc1c8f33cf521d1729d5728eab896aee7ad5c532592323c632d4ad2fcb145a2a9f050be51d454f54f98e53dac509ea22b4756e4645d0751d5d4c51525269be4142bf34cc57c9628ac969634c8ba0ea38665cd2d7a28e63aba8ad2d5e0b97ca4349494af2f4ad5a9214c65a1f27ac5c91485155ac4ca2ed331c31e9690a2a96c94b533d52ab060b3d39454a931c52df29c8ce296f94e4fd478fa40a3a3d64258a2ad31f28ea2aabad4bfbc81f549a3a2e54be4f54743f62f392af21508a5be557989171fb214548f4c65a9b02bcb53f5574b5b9a6494f53f4495f27a99255a6294d151da381f27aaac9b91dde0e51ed6908ab3e5521f23e6525496a62a6296d2d9fa981faab5bd2e734119e5f87e5790e3d96e4598e7a9414e4c11298b99ef955aa685d3cd728ea9a5a67a1693129a399e609a29ca5b03 (by decide +kernel))
(b 152
(b 161
(k 6 8 5 5 5 18 0x2d5394848f3d4d719a0b5a9ac31747a52909a24e5525a5facb10151e2a4553920cd74a692639fafb0b94854d829f32d5044bd2d65d2c809fb2308bddd6353e0a969ae7a9fa90d5d07 (by decide +kernel))
(b 124
(k 7 7 5 5 4 17 0x14969c8c415a691c5d0b0296aed32dc83274978ba4683a1668cb469a164b44169666b4c631d51791896d4e3e4992345ccf42d0740556b50cb4b4d348d3dc9c842172d4164247a52a5a8216acb8f869a948f42d238baa445d6e629a339 (by decide +kernel))
(k 9 8 6 6 6 25 0x23eb72849542c4063e67a94d100cd82c8d6f1fb187aa9294c1616a78b2ab3054051f8aa969b1053f4f55b8fdaea92838fb41e2a4148fb1cbf33cd75758f51e96ab0cda2aba809fa7da2c296b582a2aa3a2ea69012031731c12cb158cb5538c123d174d98a54a7cab8f8264ab8fbf4cf45d425286099239a5f2327c872a4cd2968fa0b4133d474a4c753d5d7ab4c0cd69d4e0a85a0eb48a9aca8fc1447c54965729aa0252b4d0b8aa829305acbe025246d5c90554882d144154134cc92965eb5574fd8f834e02cd5857b2d49126c83294a964d835762e1638a9728bc15a241529839ea0b52a5a2a79af1545d4d33616cb0449a67eb2cfb26a9ed8ca55760285897aeb053ed1f4f5720d3a7d4d9d60d0b45cfba3c742e4833d54b24e0a6b82dd595aa9f153f6c6474b553d5d33d1769d5c20a41c5ec6a992622f63859ea23ea9c5d563d69e45d053ec8fd2c456935322e82b04a903362f05456928f92f7eac48fa2ec5324f52bb5b22e7ad3da619b174548ba2b0142d65344f567891c14fd6b92f42cf563aae22e4798a5b9523698eb1c14f53f4d13251f42d973910b7aaba2950724da248c28e8bb4c9355c9a5a4854e4488ca3127c1359a5aa0512b2a7a838cd52e822449b3f52a6898a1fa8391e891d5654f4c555c5a9f6d354c157205cc5d536990650aca49b06a39a2549fa5bc169e2d45a8924f9524897f5360cd120e2b2d0d39795696a4683855e5ea3b4d4f082c54a949b2cd77e92f41ca95751547d57cb91552897a8f05688a395241a9e8ab461721 (by decide +kernel))))
(b 144
(b 160
(k 6 7 5 6 4 15 0x25a46a7a949faf50a3a9ef58198a7ec74c92066292f51d0782ae4284fd3163a6094a97a46a93e43d60a83d0c91b5c4165f1f12f82a467c9fb39 (by decide +kernel))
(k 9 8 8 7 6 25 0x28eaf274cf35cb92a4f525d5b051e2b455650725cf55799e28f0360952d1079859ea3d68e35da232ed64f868b5d1f285014e4f52e526991ae10b2dc54833d49741d5e6795260d0c5790b31ccf405367eab63444d972a29a3614a457c0575295653f4f5063c0d372faea872325e4b93e20b474bdea4154d5145c9522898e6494265d1c4dd5c7aa944ba9a6299eab94a48ca53f53d7aac699aea3ed30809eb478ea5e28ecb7c818ad332d524c98268ae47d35c2e47d699ae26c9734cb93d4c1c3ac413a976598e6999ead2bc1a36339adca6a8e9cab2bb9032ded6949a6318d767aac7a98a3ee6c40d614a52e41857b2e8a1eacb5bd0e0b4f12355827cf9324e72f69a866b81860ab94981ce5ed335d522471d3d58e8f95ea7060b4ccb1f4a399e60a5ed782c9451ccf8e9f232c3ec05611accf2a425e3a56ae48081e54315a29827cb165cabe0a2ba52d1d07172a4a0f453e4fd91a9a649056ba7a1a7458f88b0a7b2d72933f45318cb720d23a1ad43460a62a068082c74fa4a8e4f96e67c1523246a7082a9ea151602b54f63a51d051f52329cc1344919493eaae2c8d6af0fa318ce4f99e35ad54d4f5721795aa8e60a46b9a1afc19ec15087cad4d12ba7c95656b174f3d5723d467b2d2309b2b526919569ead63a2027ab4d3e4152948c455a69192eb5c75035f8cf4a45499658e471d6392f4047aa2a5655d8ea4b474f5453e54a10365d1c9f24d575ad5e0d3678f6438d35c97e7ed3d6b3e4af48d253458a40c49b2d634e46720b2f3f5576bcdc1e51fa4a6e2bca968a4a48d1d7a9fa7c88e93b054953d47cf95aa8605aae4c74dca9679927cc169f2d (by decide +kernel)))
(b 156
(k 9 8 7 6 6 22 0xd348d1f1235accb8fa2a47d3225f1f55d4e55c047a972d10d3539f6a0891bd5a2a9091c7d1524682a9c47da72966a16689aeb1068d350b949966687dc8e0a7eb2441501698f6cfaae85869bed6b2dc7ab4541123698daa7202ab8f53c86e319a2834dad234d234565255a06639aec122a949faa2a3e55a82809a6f9103514fd31e4642d2d47eaeaf0325a2ae9572985a2a7d882a032320ccd1f72f1ed575acf924d9e7e8cd35c55d8d6d3d58e3d5035759669a83371f640d0b126404c535d4322d9660a07053ec679f2639fad31055c98e6ba6a949a6ab4b62b4f065c04c9a5a82b499e82a9291869c0582a1855ca72845d504ab80a52a4b4d534b43f52e55b250b50e9e2c49799e8fa6ca927c3f69280a3ec593ea7202ad0c167c6d1ce02648c147cada284db4cb7a7a5afb3e434d1f28602b6a5acb42c7ccf59a082c8d57453348aae6cb4b55f1705ad35aba9ec14b482a5a67a2a55b5c7cd14b1858b1d6541919238b9f669819f05405825895a318f663a6c91a9c9f2bc7dadc9322f1532d9b25 (by decide +kernel))
(b 160
(k 7 7 8 8 7 18 0xc17a9f325a2a0a54c1c26e16b47839a64bc04a7ca451d9b2548e8a549eb1d14d614c956e8aac9ae9ea6a8ea463d50181a864bed67cc7c699f25a892b34f54169e4145e51f315965ea4ad360d6322cf51fa609015aa4aab3ee8b17196819174152547cc77a99aa1959a99520a1bcc1cc558465d0d726b9f634cd13ecb7a790719669bf63b2d (by decide +kernel))
(b 150
(k 5 7 6 6 5 13 0x3d543314fb35c8b24d0720b25157a3c54a3aa68b9974f1968590b32dae45e9e285a666be51d (by decide +kernel))
(b 107
(k 7 8 7 6 4 20 0xb503ee52b19f255d4e97c14fd32e2a8f9ea9307c9a3050fb345726395e9340c81ad62a7a9928b032ed2f909394ac4c1234cf8a9ea8f96a9b0aed1e52a69f2b1a3e97a6a7aa972309348e2a1f2a7c54fd47e525a9eaab057c14ab3ee2a7e99681929ae88b5a894afa49334f960cf41572332e2a66a0a253036096a7dc947d85799b1525d4f4f49d3260aa99eb1d (by decide +kernel))
(b 167
(k 8 8 6 6 5 26 0x2e4d107dbc9a2a6d1597050526f345184912f60260992ce98aaba524bd2931d8b1498b99e668a4ae5f297b3a94901b2d148bd5ed29a83e57256a02c598b1555e6e14580b364a7ab4c1018aa84f582a4b8308ea5e62a9b052de2a7e99222f494d52f55c8ea2ec532cf54959d6985362af985d8c4758b314894dd2580a167c841529699018eb3a4055e5ab2c7b14db1add2555e2aab20a476029a99303081cbe02948d602fcb1bcd24c692b4e2e3d96e25eaca5255aaf152dd72579eb4b1161654a4fd54d2eacaae5fb0ecb8aa4a818404f531b06cea0a45d2957559495352be2a3db2e974305bd859e19aa3b3d2f2d606cbad67eb1e5e8b58f65b96b31d2216e8931c5945c692c59aa5d2467c0d438a92f2f4fd61d7563d5d9a98225f1d52959266ca28b490b5d256569b06a1ae652105a4a025ea071545da2fb (by decide +kernel))
(b 87
(k 7 8 7 7 6 19 0x4540f230963172750b8aa52203178fd14f54943e6a6929ea45d53455435bac74b1232fe2e52e4a9a88ba4b234165222e838088099345304fd7aaac2ac7c9fa669ea58adcc7919a28099622e7ab2ccd42c6899abf41a6c68a4c345012d494a032531cbf91a8651ed685c0c2babcab76141d253f5354f646b5a2e2dd254f49747e531d2027c99694ab6aba967e9238a9018e8c6b5ac6a988aa8b0b4993f37 (by decide +kernel))
(b 124
(k 6 7 4 6 4 15 0x97ac264ad291a0ac5b4d0b2f41a7178a97a83aaea708d80ac2b53448a8bca4653b17154d68a1596999715b182d60315a18ad42ca7265434991724d4941d1548e528fb3525 (by decide +kernel))
(b 92
(k 8 8 6 6 4 22 0x2c2b4a0ac2a0e97a0662d14a3ad6aba0e55e6e9195753881d1d2f58c732fd174dc7da2c7d99645a5c9f25e918c24f9968ba84a7668aed1c69996649024292e8190347ccb56ae24dd156b1d3d465cf44bcab14b57404917e91724cab2b4a541d1f1d4b148d152d28099e91a0e5ea92a1a29ea14b7ea2d15091a2a847a9fb4953957247171968fa063f4cb58d7424e3a8fa2e2e99283a4685891d1522a108ba2b7947d2369a9d9b2922e919f624cbf32d1f45e024f94ed10fd455613ed031b4d194aa469a067da922bb15055b4e3e91a7aa4a2a83ca48fb450ba29eac1 (by decide +kernel))
(b 104
(k 3 5 3 2 3 6 0x14e4ea4745304fd (by decide +kernel))
(k 9 9 6 6 6 24 0xe667b2cfb22e0a6cd2d48f264f5bba4a7da7c6b0fb679963993e5fa0c19b172646f3d46b698f565a5e34ccb67a5c19b1748d0722e91a2a839cc668dda6a71124b8a996d6317d9a2d525659eab728e659eaa58e67b07da5e7ac76ee0d34bcf58eddcbe32cb739833c4b34c73245f71da3a6a34e6e932468b16e67996638fb28f03104972c537a29171cd9f40d1f4f51d7aaac336a6818e60cda2a071d52d1569813ecd699f6a3c7455e3a8a98e732dd1631c991a4c12c5152f4b7091bd4cd6996e735de4a3d8fd20a0b72fe8ab4bec44992b51a6a78eb34f520b254d497a0737498a9d1482a3af54dd578b28e6994ea6834d97458ba6e9791741d055964a3ecd39e92632c938f8b53ee06648d340d1f7aa1c4de3a589824bcd624c1a7474bc83a48c781c756352df64548399e3d96f1d4bc63c0f164141cc8b82c5535081d1df69b9a71d47840c7d96a8f5ce8eb1a5e3ed8b66ab6bcc54fd3d47aa5f4b41e463ec2d4fb416b3255749792f31ccb2dc8a9e4970b77da256a67a4b1d296a2bd420b5992833562cf4163a7a95a8b508b52447ea2a48b1cbf33ccb4f4fb069c8d82f54c85e8a3b346f33a96d348cf5142cb1967d9a68303cb4ccb2462a7aa662e08ad863b4945cc74bd5b5ad571498ab2d4b8fa6c8ba3e3ec9ba8f238199240d1f28e8f82ae06c720d735090a499161e52e40d1f54cc95ad15378e9037aaae16acd65a9414e8b97b1d4950547da69190124a8fa0e7ec154d48cbf5890119a7a882a035350c8753a074555c66c1d92162fd4054a23a859935721e6e081d1d5380d15f647d170ad6997e52a066496e5656253b3696117a5a06f55751d1237aa92aeac53d585521495155d8ec162a043a9d25a29328fb4cb742d8329 (by decide +kernel))))))))))))))
(b 161
(b 129
(k 8 8 6 6 5 20 0x5b5352d2fcc917f6b62d4b3d4272cf304c935c9f28c67d1df6a58b6909171129e5f946498b72fd164b921a299a649824954d4e54748515434cd968cf53d254e557a5c2c3d54d9699a608d74e64a27e2ab1a8a90cdd0111145c1c32cf528d6f1f2428fa2a66a4a809218588299ef5405594dd1632c9727c9328e82404c93d48096e8ba584052ecb3d5071bcc943525334c724d0ba79f628c54c6342d9649d3cc941cc12de232f (by decide +kernel))
(b 150
(b 167
(k 6 6 5 5 4 15 0x1113e4b4ac35d505252ba7cc842ba8b88b248890d4b0d788cd4cd3d435d7f4d4c554e22fb29651c4d07 (by decide +kernel))
(b 162
(k 6 6 6 5 4 20 0x149ca91148466bca6230ae29b99a40b24f93d44155ab9088dfd5759d1f4a5213f571619964b9f29ba5e83b4455c853e56d65a46484c39a3113355a4fa0e32626b5088db53d5855aa49fafb15b25 (by decide +kernel))
(k 9 9 7 6 6 28 0x15e6492f0b5052319685d6c5aa830547cfd052ae291d861690818665a5e83a959267a9a4ec2ca4a432328c9f3f5a221690c8eba0d19192e86c2e7230e822730b92a3ef5222344889eaad5097e14ac310c7541d0d64864c456a6ba2a0c957bd5112fc852229f43515272b7a42889115fa2a86b06afa2c0f52dcaf9cb44d745646868bf2b55d2d622a3adc4c3f596859214e490ab497244d120a9f3251f7a84457ea333cd717f0b326260c388a1667a2b1332d6ab905283da0b5b41deac36496a92a2acd1056b8f52bcb74951f9c97e56863c8c89a52b8a6ea5535928a9725a88118c8717ecf18f9b2d62265d2c6192328e7a8f90b5c882b0cd15e9fa6391515a5cc2d23a491548e9621654a4651a8505928cba0be408368a84bfa3aba7aa26b084ca0ac33d5923d6a611361b259a6b85fa1a8a9ea992dd8333d4a292b0b0c48a8cc925ccd5c8f567e9a2fca554cc753468b24d75a8379126ba2c898fd88a2a9d334899ae48d0b2dad4c74dd57186639f23453d5b9ea6b94a217475f90b9089cc8d0b17e9135d7251cd75a92e51e6ea3ad864c44f9294d73d4fd414bf2e2b555d37a5868a84972fc1a2889af15a3ad4c94847ad3597312e64195a3154a20d6a5b489a8c8754833c28c6d20caa34dbe2711245154148296e409965f8c3a3cc442c67c4e22ad09f42daeb50d788a1c4a5aeb895a43a95a222d3151d6d5cc8716f6196ea39138590ea311144c653f5aea9a1ab8ad41662282ab5722e311525a164d69575353f553054d077188a927ecc5254366e26b112d54b494fd9799afb (by decide +kernel))))
(b 125
(b 151
(k 7 6 6 5 4 18 0x305872944486a9e4d66253c04d7091659a26094e5c94256549888246221ca9505534cd18723186c11114158645926a722291bf5921925ac44b93355a0a13990a82b0c296c35391e4ba0ac122e52303015190192a1745 (by decide +kernel))
(b 155
(k 7 8 6 5 6 20 0x4d435d87a3832e8f8531edecdac658d056187e987470a4b3d7244987054faa686cc55d404b1c9415d2588ac6ad48c098c55528b05ca4e2a4164643ad6a36b898ab2aea8d864150b66a1a57ec69292533c63db56356ce430d159499a4fada35e4ab1d2c2be85a4b315862282888ce64745 (by decide +kernel))
(b 146
(k 7 7 5 5 5 13 0x44498b1b1713d80c8d2935c18ed788a0266a2ead183132e665a2e98926a4a27390c1b1a2e899ae65a034b22244e7ab99135699a42daea92b2116cf21cbd85a1a2fe2e66a2644501a5ad45688994a3fab4a34c49f09f61a26c112961c06229ca4745 (by decide +kernel))
(k 9 9 6 6 6 27 0xa3844512b6d8d615d55d42c758b9fa80cc4ac99b35068da4b52fd1731cfd4046398b2c223599190d575018ba0c98c4c2d34785a4c51e162235944e46222bb94ab0a8f631d48323ccb4062eb9a8c111acc8d17aeadeb192689cf498a2644ede3f5594c5136bca498a52b9aba88853c2dae80a2e65a2c9a9135be526599ab1a2ead028edb5f6ba164e99a89888b0dfa2151345d599ea0a4153d274852e4434cf88c4d0b3f4cb45e52214fd16e9d20a689fb490774f6d23f9a27eb2d6120a8ad9491a168b96f5b9626bac235d96a39883f6232352451d5388a4731335010d78ad7ccb638889a2639fb475bd5fb1917335639ace43f6528089aa622dcc7418c7459295489eb3d5a5aabb1356622b2ae61af294049f5e9974b0d7246221176994a1a56894a7b115d4cd8ba2611364ca4cd2f505455634c4d7a590b44d3526b9f35cc757cc59c8262878a94ac3304cf22cb78088ab0c974348b2e4c11464393952ccb22c575ca9b1757ee74f05199e3696b11619166599a9c8a32d5393041137f5de2e85a9e2b8c95f96a51b0c64a9468ac25f99244ae43359d58c68972a35362f05272fd9888541429cd12e58622ebab0cc751ce5774d4bd91898a2ec331431c978899ab728ccf32c4466268ad44550b48e22a54184499234646aca16529731156889ce57742d053f4606de5bd5f9cacab9ac2bbc8d5958cbd9e905106baabe51cf4c73f42b50551ae4b697a28cc19ea9667973135245fae2828c14167aa6cc65202e51b0c971048b2dd5f3142625ba52876192e5c8989b4c520d46cb0b59aa53493360345 (by decide +kernel)))))
(b 155
(k 8 8 6 6 5 22 0x30d0594a4b0b47c61c8d6b25c12350b0c8b495f35d2d48585bd93caa0ac3b030ba3b36ababb3127d011417aa625190d455053d51f65aaf210bd88a0a8a81254395ea151bd4f94351148c525ea126bd122aea47595b44a5ea8550894a1ab0a47592160a14d06c3456162b288a3e68a42a13d5960f9ac9ea5cc2d1f40515668334c32e5424ba0b0b98891b0ccb47d9339192889ea6687ae15499c93957889414d7438a65f939596e235d69334f5445714e4cf65a0f4b3f4149346729ab0e463e511928cb90861c8d6b57e2a4465e5bd3e7ea0e80d148aa42af9214944162aa5abb312b42e62282d150d1f2cd3d4a2a42445413350d8a921ad94a98b0c49986a0b265e9c9fb63 (by decide +kernel))
(b 145
(k 9 9 6 6 5 22 0x4042eecd304ad114fd7a9f2ac888bf466982f55652f42d6f25305c695f4a5774bd3515e4e97a3799ef580d2c444f53350b4bd3522282dfd93452d2a48a7a2aca639fb3117fadb16b7d1c42e7a80a4a668cd7a8a706b6294f5b5d48b4e89d334c12dd5f45cf942cc2a4542066da652f53e517205923d66245c3256ef91113e57b5b42e8a2dc833248d638a71cd014446f2f47f234455328b1524e94e459ea5cd2dfa22cad12c5320d9e515773f5591faaeaceacd6d0b4c60b392f28babaa0a627a89f222af3d4a72d9052273951cf9404f54c516414c9272a74c617210ae1170144d6fd3a0e6553911a9aa263a97e9ec56be3f47a9533d4c60a4053151cf5a68a7344bf414a15e868a74cd31cbd2bcc14447c894a7298e154982a2263b24409828299a8aade50c0489adea2a22aeace4058d7aab6967b10b41756c98c1a58c72844b80882a3ed11e5134f9ead72022935f47c80bd5599c8f590a622eeb3a3e67ab2cace6222228ace682316a0c5531a3a2e57d4767ca5445ae3e4314af88a6245a428a9f26399e244ad22d43392d4c5d1cd7899314442f5f282d1c618de67a0aad4bca51319096ab4ae444c5f6798656bd4314cf1dd864b90692d1616a3 (by decide +kernel))
(b 143
(k 7 7 7 5 5 17 0x139274c73f48533557514889f25c860c450d5798f4b0b6b528c90aae9299a88a0a06bc153556c86c694ada7e8c39c9a2253053f5394968a335451013e4c923d0f8735c979f2829af254a47cce69620b15515391874b296fd434cd9e8b9524cd4a5714d5254f55b4e62ecb (by decide +kernel))
(k 9 9 6 7 6 23 0x90be4f545d570c9524a92d6428a8aea6b2145539add0416ab8d154d98a1a7a9fa51521534952253143652186519067a88f4e864b455222b0166cc60a3250528d01224972d4cd575152b668b021397ebaabb31a08b95147d5f4fd3e466a9241cc42a58657b26722bd5d1457ea150d3d4971bc98d05393366acb1964799a6495935c456b2a4c853194886ac221ac7735f565525174c6720c1a7ca56345e7a7a879ae9394c494a3c4e652b0ac664ab53da2864ca53134490c54d745cc3a8c8f45898ca466a6268aa435e52af13d4c6529d1474f57ec39294ba8c0de5bc552141cc994d5c98ad4f557441d154c4f994d1427b4f514f51f2d732507949a27914594a3d270b2525299e3d95e33460c44d1222a29eb293e4335f288cc422e52a92d4446527cb1cfd649ae8a87cc5d319c87aa2260a72c933d153e4d7b585ea8a7a8f5aba92b3ade444a522cad3d5923257e63ca4b52927aa7331858344912fd85535693f68a7ab24cf0bfa2ab50d45539334514c36150d524ad2254d255392e593294159683d2c2b2a69826ba630b18e0a4c559222ad35d293351332e9641541456020d19aea5be5865899a6095e5191e988a37ac2e722165898268ab2a6ad531334f527d3944e8b2525257642a4890d8e8a4a5ea252989aec912964826baa928a9aec73441fa5851932834044d602889a29897363574d71866bc85752622b6d2aea2e80969a9a522e5a54c4b129e56a62b50f556aa4cca0298a76422c4c3274a1102a4a424549710d21bfac6ad2f55da2c145c9867ca0a7a84c552c3444d73e501414652e642c909d8090a5b8a523c4315c974c423cc661d8d6a22282b0c44586b53d5921eac95488aa2287639af4b659fb2f (by decide +kernel))))))))
(b 151
(b 133
(b 73
(k 7 8 5 5 5 21 0x419ae7da8a7a90b114144a60a7dac42bae44e66e96b345ead4514f594b25491117d9929696a53a06970a4cb545b998ec9c1c3ee8e64cc4a78b55c90aa2a0e92992f92064b8f95865a98c8430d0540cf9a38c364d773e4f5b5a8c8aa8a9e9aeba8c749424662389938723cde19a485865b8d67a87c8f35d0622b4f2d52f63 (by decide +kernel))
(b 81
(k 8 8 6 5 5 17 0x1633d672568912b56b314996185bd8e8f05444ada8e15b9cbd5112b545468a3b0cf550a2b23050ab586479a2b51172660a5396a6595a96a5c273114154f5ad25223454a47561becc5aaea4882dad154c72630e4658a0612d515491b5232d622c3a3cdca395a7a92e94a945aa42f91225b9ea608cb2b4f222e94ce5f616f0548d2e3eccbb48f53ec979694f1dcf54a49b22a4c8ee28b31454a27a9f2609d542444c30c388a0a7c9a2ad29d6ab9 (by decide +kernel))
(b 125
(k 6 8 5 6 4 13 0x1114c498ab2c1222b5094d662282cb4cd111aca9a4e99a98a2e82ce49ba4b232225dccd33d39a5a0c17a88d2cb55ecb761d3c64a7a5ca921319499e5696aa3b0d232f58388a4b45 (by decide +kernel))
(k 9 8 6 6 7 26 0x52d2137b5c4353d60a2a98ce460942a49724c8c762cd60da1c14f39b593268afe3c9fc98a421a2b72b4a91ea6f2e4bd61894a42c14560615ac340cc12e463a44d733d429b0a933672689ae63a2c18254af48b88a42131485ae9ca9c4e4a760a92569313d552589315c97a9b1319cb1a66a2e0a3d430e228297268ac6516d251505ae8d12b8d1378d12e4ea4164230cf54ca6c4c99a53a2d1550c8c20a1427aca523a590d3d5299ca6a3d67a48e8aa71316690a488d65c96e20a7a9cd524ea2c52c4586c914758d0753d3d434d732521618c329d7266899296c398ad448d033d51729d3697094a8a4eafa269cc9cd5d632c7af48e0a8883d65288b251533d23a585b0f8304e6b743850b04a94a451c99508a15bc8d368189cc143d652b1a8e83aae9eb24252c182a6d03668a4c154b0c35a4a982a969b335035a86b99a9495253a6d2e8310e48e625c8836799af906b9729b2de42949a27a81529b90a0cc39884c62b47a28f558d154c4c79c99245d254786ba63214a5174bb2c246a928507295ea4955b41d3d8884a5ea86a2ec332c8f275116492e4456a52511909f2142c33d4cb088d6586b525d175c843586c93e59a325253e4cd3d68b2d196ae9ea9682a4d143542c3888b49eaa78fec35e8c381a9225a9b22c3d5592e5695096a4555d98b0d236b82c4a2429ea5e9737340c21a913d54282a622e441a1d8222291a2aa14147f4c53a2859ac306750830d31889ea4ca85054d9167c962c718610d032a48f344f95098ecb9c923246d74b8ad93aa2a5a889725aa8ec325cf923d9337 (by decide +kernel)))))
(b 125
(b 167
(k 8 9 6 6 7 24 0x56b3f06a997b11054ddc9b40ccf10a4dad49d2d267cdd354f6221524b96ac9aa65eb5da28b9475dd974f437224a54d454e228ba3b2934d5b2d25a649a288888a1acf28c68d350534cc9b985b91667c46b73903ab0e724194a5b9fa649aec11facd04b94b11524d14155266a068b818329326d30d444d13f54d56e7341222444d1adcc428d8267a9aadaa628d7d33e0a8195ba099b01061d6d466793a6999233d6234c376345192eb956828e22c36096e2b7114a4cb5f4c16b99b6b0b53058630c61c45299c9393f59230d6e4e55a5e996ae87ea72c39a9018187ece5012f4cb4d59a222cf968c36bd2c5294282a3a45d4629423acf2956d81c04d152d795a825c5130d231d4e541669a66491d3469a16f5360ca3596624042dd869baa7112f4c934d8345 (by decide +kernel))
(b 162
(k 8 8 8 5 5 20 0x1012232334c80936648d6a532c94d4c33602414a564d2c1018ea72a1344b967a3e1731191880a963990ea125cd12e6a617244b3da666a5230ccd64d249191148c67a474734d2d6199a30cd33f59213661c463a446d73709b92f1d45d53488c30cd61a95924e547689a73d28e5a5594dd475ae3a45ca30c339ddc44a52cf16966d360325202c2a9aaeac2a39fa5c911699a260d7b2d4cf3f488d1d25918cd1c420282b25873d1dcd11114f60268a464468eb5a98438e661d7d6934480db62f310112735396a5cac24d9a34b5ad862dc17d866799a83a994626eb49299897311a386998737534446eab58ae8f911a5adca5917416eaa6a9c446e6919a6a35048fca67214e5ab0cfd414405115acfd5396a770cd4c53953cf592c1 (by decide +kernel))
(k 9 9 7 6 6 26 0x2beb59874954e3b11304cd22291a3a0b78ec4416e64c74c529cd1604fd566232334d01af95b48c80a2286b0cd322353d391d4465217d4de3ab5d253d21a9eca4d14059e47559a68c98b9032a49332d4d34c67ca4a3828cf32cd35849b2b6222a94049d34ca77e8d1446d23f5013468ec32a6659a64dac435d6268972c90ada8f26c3a8ea9ade62262a9a53110c333e228f86bc450dc6ad33d1d54d2850540cb4c5d8205a4fd82d259267c756d5951f16998c5c82a1ac166ce4524c960ab6688a930682a6a6a3067230d0d6692e11fc2936338c13354a5c89b27d6a65b0c112c334d6188a4b4709b88a9a65ce66226265b0d7325ccd215ae1a6cbac331634ad4955d6790d4452513f7721c24ac380b34b925ccf81a2f4b09b88a3e4463a4b892936509a29b8ac906a92d67a9aa3b114a5ae2b635e8ec1a6b1147d174754aa692940d0533d1d5346bc8d1747c82a1b49a984959e44a731147cd7a586b96e9c9731141529a099b2d (by decide +kernel))))
(b 107
(k 7 8 6 5 5 19 0x203152fa3482a02b529b410ea809215062a9f3248aa22a71473911f53896a49314e42d60260992689329f82a5a7ad2c4052552ec6569a24449cc14b51e90a3aa924c89d3d4b5279520cf15215492a44f1bd4122b353d54220b4b98880c563a3d65a5355d3d4a7506429b (by decide +kernel))
(b 145
(b 165
(k 8 11 6 6 7 19 0x25c47d228a8ea11f98c15154f93967a6c3e4f5415229c888cc53e8addcad32463c0cb1a220eeb9988c1344895097a455611b482e5cfd32440511a9a8e8a8a63e992cb906b52068aac2a91fa8292a9d358fd1fa68c144d23e92c548089a689ea7ea744047d50a4a5ec444e60a52a2a272f53456152602929ad4e415154958d07566a2a538ef012c7691528ab3c3d49d80ab480a628f8fe415154043e5aae480d1ca4a4a80836c951f524a4d157a4c55d65d9e2030534d494e4a17ac4536222cf40d5f264c91054460264ad4f520288ab468a2b391119ca8e92a2aa9088d267280ae516c3136888a4a3ec6c151523f0349547619f2b7 (by decide +kernel))
(k 9 9 6 6 6 25 0x829fa68a8482a3acf1fc88cb52150490ad5150ea82a3a64888aa4a12d47596afa506422c2b9315974f4d18aa7c0dec64b9ea39867284751bd867c992d31054463a9ca8218a9f3998e9ba8e2599e4844860a9894288a0d5d111a3992af95f82a14cd40488a42afa5a68c544450133d4298b1c4167220ad3bc882a0349654d14dd3dcfb46414fd4c6f64e521428b53f52d4f5054c622293054f4fd4c6baa090166880a85118ad6d868b40c8f87ade51f4c6b6afa060f55ec44c1334f94c4bcc14889ea6099a98a735b4f830673052d51d07a81c0488b4c68a228090544549adc7c2d602889015e8ea568c1688892654a7d22241501c59ea7e9111d5013ba84a4a021d501af95b62d01454fd41532a6c849099a56e7288abb311821018e9ea98d6e0a69a75865ec991455266e445594d480d2507c5ab696850cdd01524ad274a928d4d9097d0f87e96ca513c9d334a9224a308e62c34959e0ee416ca7e9013f4fa1013bd6e3e669213f545294d141d115ee62c363a6c1ceb66391e35aa6455695ed7d58cfd5353d1d4a0c1c20ad1334a5194a93055bc598e69846e2d7288906292ade2e429b61a9c2629b06f2f51547ec6458c9cfd6d5369b179b2ee33cd62d98c20290a0a3cad490bd4a52e4cd222689726099b8b4d88aa3aaca5a9b3f4a6d6c4048b33a223089e37b1ca48f54b4b519b49ad87cadcf428cc529ca1359cc40515add048196b4714d9ca5aaed4d86b7 (by decide +kernel)))
(b 129
(k 9 9 7 6 5 22 0x23acf1dc6f2dc8fa1a508f53a9068731ccd05ca8cb720e0a8699a7acb50110e7a8fe52b2429546669925b9067aa0a404cda6d048e8ea809425b864ae5012750e5282b8e65bae6829720a2e56e454f54399a80a3c13883b0d1f434f520e7aa744ed8c51a952531d0e6691f3717266b4c414cf0d69f12c7f01ac6324c54c143896a4ad5866994d4150164880b0d4541486bd4c133c975dd25948c52dc5ad2492a93594362233d0725cf547c5a9829f5c8cb068ce6228689a8096a3199656992c33d4cd20e9f4b24c1dd42b299633a0a9c83f98eb51ac164a83056a40deccb12d4d414b65ec751fc9537886ae491264a93046f698528dea69a28090616b155348334d05639691bd1e474a5344835364230cef7b4983a99a2fd1d1f13a5883356288c348f3a906cb62c6083641a4249b070118241a850e20287318d358c8890e4785ac04d163a4d8bcd87516a5494a3057f444a550a9a3e99a143113d4c169a3e47ded3e20d735948a98266c1437cb448a0e4e98c82a0296e0d6e0b5609dc671fca9345051ea869625694a66a4a11ac3294f531c4b80a1c16a3c8fe33c05869f1010f8ee43aee203155a50d526b256a8a52c446190ea4a3eb924a5a99aa4add07a58c127432c752dc9631a1d2e9b139698c6414a54b4a116a27542679ea3260a66b2cd30649a26d31486bb99e406922d64a7ad2d6b618d32d4cf4752e4796b14b6790e4ba0b1108ad2d6b61c04b5a7428586cd3253e33cd3498a1033c5a6ecb23c9f5ad46404c915cb11925c96249912471015aa6d3d28c82a82399927d0c94eb143d6962964b1ccc93e98a8329696a8eb5a3d6e8b (by decide +kernel))
(k 8 8 5 6 6 19 0x434186fd88bd54553488b04f93355947d071f2838c312c8523d6b4d9967a91145d4f3e50723ccb335928ad8c88a527c830c8b43c35155482450f0d54cc9265722e5960c33999a4dd3e2e3d51756d2d3e69226c8f32e3e21c893349b11f60a2ac754c8f53843536a499253ae51f588113114557260992c32c54f98ce443672609ea32d928ba3e889114e5174559f9b17248a6a9c94e5a9624451f9489c94ac345996ad0f561867b0e4a3d66218737ad892b0d5a4c6c2ba89b2d561574ae5152556d314b62a33cad1be0e41c833255365d1c286227c90a58851d396196a58c44f998a925684e662538a6af95b11334c945d169f (by decide +kernel)))))))
(b 139
(b 133
(k 8 7 8 6 6 24 0x1394c423a6491d326e65e9e5319ca7ab5c15353d44c47db0d361f63d4c33ed5205adc9d1fcbf186b19f668ad45ce5aa5418c358d6b438f5514b93e51e30cbf458c33d563578b1a63053d4b1a3d562f72d17e9a9f3635ad4658ca33e5214c4c34b7464c4bf32caf334f52629ca427c8df2dc9a27471354565268a0a5aa8a12f293e592a3a4ab19054a5354b6734b0d196a6220b312622b5ea8a865a461b2d305633e6c2b58192f5949f32dab8659cd132632d17305274f925aaf1427db36720f53e65a5aa2a82aae9753 (by decide +kernel))
(b 69
(k 9 9 6 6 5 24 0x26c730c3334a733c61e4cfdbda02a49f667012937ae52ebb94a9297e31b2da691d2c11198a92c314cab91d6c24a5a99ac33ec4e50161a42399573191add732bc51da71d2b6a08b94056e15e54b3eb712cc355bd462d7767a9a7c941203352ae9e86d5c4454e0568f5927c96a549371105f33a845a936854f94743a1aa79112747f34d310c52255b509230cc5b888f9274fd3150a7a8f957ccd34cf552c285526696a568a53e8ea98e2cee15269c445726cf53f819726f94399d865f95657852c44f91f296cc48115e913f5392e4889fa96a96fb019c4521649228e96a2694a7a84d47521548615c8c559d0d62ca513d5eab26d6f1321a7c88099f45455112ad0d5cae626ca753c5f1f2532fcaf156b789a0b6b0335725aab7237d8af0895c92a5694a0c2af2d4ad55936628871314b3ec4389a0d1d096a4b4b55d5c735b9968f0c2c8d1d53cfb2dd5613591aee82b0cfb172d3b78a7aad6f34d232be2a1235bbee7211d7d95f011f6899a65395e438809b4a510d5601ae414e43ae6de810af80a2641a84a296e52ab67a95eb110191be50a2429c9a713222fb21c22677619062f8de6994e4393e85246a79f6a13d5522acd3ab8a3b0d9e479963e6d6a3 (by decide +kernel))
(b 167
(k 9 8 6 7 5 25 0x2b4a97d9a65fad60c9294d6272b9405f6d3444833d52eab94e57830e9689bed6e5ac1134ec44bd7dadc18689bed6ea10e77f32d3628a9ca2a8eb4cfb1457ddfc30ca97d9f27ab2c7f55c7dadd562de10db4b1a5b91157c85cf8b7b7a26a6dce725ae8afb5188097b7344caf5254b060b2697571564e51554d457d88639a02b73d6832958c2d6d31a6b599e4ed2d7b476272523a9ca9615333e22505535ca27395dccd2951d7d9a61a655996a5648d13d4c9a684e575535471529491474cd33c39d4cd3a39417ccb4a3a264da3a7cd6c34e960b533b0ccf295135acbf335f634c3994d361154e5868e8de5e92e14ac339bed463ec914541114494ac344c994a4b17da8d565785144550f4b4e5866992e66bed96011d245874951d8e2a66bed3952e822950dab8bf947132bccd51d1d968a3504cd575eb3525a5f992698a099e56abeb59a6a355c8416380e5d492a529344a56753d51c2acb72d4aea94b925c9b4490151d16228ea1aa691d34d61968d12e2af962aec44d30cb344e6699865bd4e7331 (by decide +kernel))
(b 152
(k 9 9 7 6 6 28 0x1a311415875b5ecd30ae99e68d6cd354e22a6a4a66a9363061d4d232a64ea855f1d42d44f6192e559724dadc8f24680a8d3d33e2228cb726e9a669a692bec34e23130830be4892ec497e69aee47c44cd1bdf7712c6adac226cfb2156f4e8fb56cd359c9b5850557e7b471112e50d34df608526e22a6bee8e48d92137471927da8b611934d28f255585bb0cd328d75494cd26d5f8f89b2adf25363b2d0ada5a52a274d91c841865cd4d5f33e2254d63a4ac254da223cb71dc48df6c334c5b94d615590d163a3c8d134d85bd163f391538f82997e1064f97c4f25c5b5bb26a4d4c28f7f2dd12a4d6cab06d526b69e90669a8c8f26e22868b09a2479575328d1f9ca4b150a3c45129499266a5acda0290bd41cc5b448c347cd151aba15d4e92e5496abea7a8fc450d1bd2d4756112269b2466972619a2449a739a9b2ca09f29ca5a90a3a86aa757 (by decide +kernel))
(b 156
(k 9 9 6 6 6 21 0xa4a3efb123bab1e58d4b2232341582b72f4a32a6cb296919465b99e27b1160a0aa3ad690ae45251f04dd7e9262b0aa9a4aab51d634f4a35babc65aee7cd5c5a5453e54d3f6d69187e09b2ad1e33c44f96798624443086a95b826da76b1f75d0fd7dd24a5af43f53533d3692a42a150467c347dad6c906099ed3b59413ed2351aac5e90651a3c91ad6a4a4a5e89690891a8d56b7a38609f22ad296491f4b182698d37caee889fb414b4a3ab8889425ebf529494f91fa479061f8ce61d2ca5d5c55e972d0ab30e8a9ea9a969fa55d46b74e80f994a4692a9aab30e96b728d6b4b55e55d2d3f56b2bc4452d2227e8cf235baee3e59eb5d2c91a8c2d98243a9c4c7d9a67e992b1a428aa0b1d0f91bd231f6c318c6194ccf4d81f71f91a8eaba5a89a6c692f56b1cd6e292b9a6c6196ea9becf94384a69691b268eb4d2e0c1a4a3efb3e4bd27d2d55d1e34c1f6b7a5a8247ad6abc7d532f47d9fa919f31347421ac1699869491a4b9627ca1419c8f7d8d6a15382b56ec3578a5b4d5347596cd (by decide +kernel))
(b 154
(k 7 7 6 6 5 18 0xa38a9925abed6f64d21064bf6b67da2a80c8d6b34c33e227a8b59475f5068a86844e23457dd1ca3a232d1f691a3c11fa2b26c3adb2c7d9134797e14944a1cf56595e23cb592823d77889ea5797e68c4ed74b0b5d2d7f0fc8f5752d45652ad9f665b3557 (by decide +kernel))
(b 177
(k 5 7 4 2 0 16 0x187013d4d1315795b48328cd358545123b4a924c9527c9a6bf8fb4794568c955747521 (by decide +kernel))
(k 9 9 6 6 5 30 0x64549292a6d2c5b646bbacea583eaad1e7e913b59a665aae404f544e9ac92927aa0233d2348a9a2034b48d9a4051aad5a4f90c35dc9b02dc6723d6b56d775c4c15cc5b2fdfb113ed694a59313a58a5b0452df61f6a5e1592b49eb29414f92ff230b3b4cfba5dac7d91f5ba291102d4f3234a4915c4a588a03453e55a40480b4c8fa6d5b32cfb66cf47e814a67aa4bf2e4afa5a8ab4c4e227a830caf516b69192a14b3d54c4d6905bc8d8634d57295254d11116ebfc8cd644b44cb64834c5e59c5b3246d48cb5a5c456952452c9b2ce7dcf623455342a626f55699a246b8b25f32d0fd2a4c58996a6995a11e5bc468a6690d050c3511b4b04f50a5a75ea7c9726087d99f113d4af59d013e67b452975732c9e888aaf3da299650b4c6989e9ea912c4a123d014353665b3652a48fb156699f6fd55ccd3d54996d1c7aa02bb9224f869a967c9464455732d0134ca3619eb470a3c8d4b88a02ab9a2a6ab4404a5be51abead2196c339cf68a227113e54b96896c44f94056a4f4f511189cb55204eca62296997475c457622968a296b114369713404f528ea95282de46ab9465aa0a96a9347404cb5785ada7014350532cfb4b59b2504b52915266adcb52ae4496b5b359a615e4896ab7559f647b255d89a020d388911634b5304f989996c940505a290192889a0345055c450d3e44526cfb56e262adeb4b0899eaa4a025ac8d567d952668e68f24b5732c7c9113e62682a02a4996d3a3d0434d2392844647475ad535c51f9e8c39489497230ad3114055a2b6b728d5f150525154f6a74594a5a58a1a0f564d050d89a4b1d0c9a0a5256a929e8152b4c44f9b5b4d410aba0d6d8ba395b146ab0a2dee8e28c969eaab628abb3cf5015258b9199721 (by decide +kernel)))))))))
(b 145
(b 165
(b 91
(k 8 7 5 6 5 17 0x30cc547cf51945c9527cad3470f582b24cd0c9a2a3eb099a89a927acb458cf55a52d524fd82a26a389f32622444f510585d1d1f41d134dcc46488944d7a45b067cd041eb6150559535773f503618516227cb0d154b4fd40d05a3a6285ca4445a34c489da536649fa32882d255359d032cf1144c4f62281a168a9f282a8b29619031847a99489da4415f27a9a2af08d4f586a9334b122661c564a22682b0d0342d635156f0c38299f3110560c94a6d4ef21f2c340d11a0ce44468e1f494a62c14545152256a2b6318e44d0b41531b4a07392267a982a9928525824d9165e9736947d8309160c94ad575855391303ec4536c2a067ad1c26d8257a068ad8c456c697192a924a8a9137caa67ece682136a3cc4af2a56aab (by decide +kernel))
(b 97
(k 8 9 5 6 5 21 0x22a5a8dac11f27f2fd3e3041eb0542d1358c73b4d9d4e10a48d7dae6b2ceafa0a7ab1612992a6289d1e2251e028aa6cafa0a8a9393e9474c6027a9310cf88a1663a0b6765cfe8b22a80a22539017e8fe4059a19236c4cea25ac52855a07ada48db38fa9e98aa4c4d31c287e8b2568fe4897abdb1b1344502263116158e3d567444446ce7f1acc13393109a338de29cc71be627ed9e0a17e3bc4515053c4f1e508eeafa2b39263014d863d9d5f29cbf1bc2ae238f234afa8e63abd871df5e0c7304912b4a15752db3c15136b861531b498e9ac947744cc93f43f60a45a223f4559823091a9e906489167ec15111fd9f2e44cf51fd674443f4c7468c73f592101afcc50650a9c7aabe3e7b (by decide +kernel))
(k 9 10 8 6 5 26 0x10544d494d44dc2c7ccb5151054b54744d154d92e6726236a922d98e96905a6a2a1ead344dfa649061015e9ead3bba3c23d0726294a724072785558b6338661fb010ce80aee83e4cd74d87b455355153920c8f858c947c6999c8f44ebaa711160a022ef5d205850cd2252980da67a9aa9296808f5ea4556d73347aa928fa168195e639ae1ea55c15134d54942f268ab06724443d5495b55d44cd76099b694b662182f535c83da4c706b44c7f456d263b4c9a97a8298e8a9394c50541d034d6024c6229b508cd0c7a3c44f535c914555235d8d41d4940d354044d536cd31a6b9eaa94544560298a3e81a1694b1a89ce5625a4912f4c72bc57c8f55a3e628ced758cbf41c54a0e5fcc5f2101456ce4b60e81a5247aac969f219b314f6028ab4d0b44ef6184736351f58d4942cc729cc5294ad2c51540ccd20caf5dc526c63099a81c1e8b2503db5ece8998ec6b16afa3ebd8c64f99e35c56b3c6f2c4af06f6bc0d1f2e51ea29fad1064c4ccd26c80ae47c992ab69858993131729b4457711369956bf42caf19ac7c98514f55f99a8098f258389288f4a4a52a49f4e536d32ad9e42da241cd12bcbf1ee068b08f44d932be222ae027e8d766911524d73365a1fb6332585047d8e235d344889a32552427d11698c641a2664956f918eb1b36bf09b8fa228399e4451f55c0447a02d7988f9404d79aad43e458513671931f4a54d04d55bd6264b8fd3d51145460a227c9fb3923ea6a2b014d9118185c96aab09b66c56c634d136395e0bd564f98aaadae0fd60a5a5495f4731c7ac0480956a695eb50bdbbe3503226ada07450405faf55150369d8c81a7e0f41 (by decide +kernel))))
(b 155
(b 144
(k 8 8 6 5 5 19 0x2229cc7531564b2bd481d75616183dce43da628aac6adaba81ac2c3558f57e911405155855b5750369d1c58cd11a281c1d6161a52ae882a0279134d145430deb1156717490c382a0618e8e972609a6c38381e5f22851d5c94a28582c320ad12730351d148889e9fa91194d325d033460e455031959b1af3d22b49156ad9624dc44fd0b126e22809fa98b4d46b50a3558c5839626b8ab9e9f28a8fdbc9a2012a50c74d73c94a7e9065faac9b514d151c46f6cda5341 (by decide +kernel))
(b 131
(k 5 7 5 4 4 11 0x1112f282dbdab3d445b4503067a6d05bdd8cfd0c3216de4bc7488a3b41 (by decide +kernel))
(b 162
(k 8 8 7 7 5 18 0xc32bc26d4657ae4c1d65252d2b08fb0d18a92eafa4aaca8f0b6363430c619f6d15854dc296292a0aae983390ab2b29c942bd5f45e8eb633f6220c3adc463f4122282a9ab1858d724ba725ac470a9aabb312227aa6208f88a0a98e2e72858f7490fb30d423ecc35cb025aab2186a323cb5a48cf928b59ec7430e0a34d1e81b24444495866291e5c9a2bd335313f5834168e18f51b0aaea0ac314c6723ccd4c6723150544422268b0cfd8aa0ab0deec6f9 (by decide +kernel))
(b 177
(k 8 8 9 5 5 20 0xa3ab2fb8897a92abaadb3c678a4a822ba06fb26536ad888a15255585593e41c555263b5c03347d0331d3701325f6cd22aaf09b5593e5299a50672aca4a81b4c05590691c2acaae89e3d15df7313d4a0a8e2ce63a831147d493f5f6a98b3d851f284fb19e61afab3aa65295f112929c93dad94a9a91192841aae824d9496795ed78aa8c9ca064150128d866399a37888c7662929fa2734967e4c19f397d82f622829f6a9b0c5e4f9625354953961c54fd51867ce51528f279b (by decide +kernel))
(k 9 8 7 6 6 25 0xacc05053254120ab5186526225aa0a92a9a23f615356757d474f430e829aaf247cc52fcad2f69a7e867a649d2f4ad2beb12e5734dd74b09fa4d92369026586a39faa3adabca12821861ad06b6b6b26af8cf0aba9b0c548c647ad4af17e4d88926d7b41b4c463b150b9c2cfb4d9568e8244bd4daa70342cabc98b9304a93e4d15b4f520b03504525f67cc54315f71d316ada6d462034d42d4720b1115b82d4c88a0660a168298a68942f522294956d75042af1f150459e5571d0446d23d22dea48912569065bd6727c7f4d959475f6cd91d564a623aa353617936184760afb1114168e8ea6d4122c6b8c335d46ab0c582d6c82a3a475592938b497275f0ab30c6f23e0a8fc058e7e85ca6cfb474bd31c2f485284a92c60a142c3889113d5167ea2a8ea8d9e0fe6b0f580a229b5e4f93f5254543d58647abaacd6dab69ce44599e8aad223f018e95e0af80c555942cf53f4f908aa0a85e2d367dce726cd1ea80861ace9b9c95f4762a2f68ab0d165a88aa2c9b2f8c6101456069b0b621992ab1fc10335d64f59ca3ab491d334af8a916c32fcf6057858de7d8c6ada6c7c85b2a6727a992ab206559f297479fa3f4cd2f5291567d99a8ece59e26d7b56c30cb913661d76031512da620a8ebec25e3a7c850ae672ab22a81a0a20a5c942c49a20ea2339ac80eeab284b517c6735cf311535052955d8e82acd18890acbb0281a0a94ce57b7a8ab56d694751557b0c0a5ad937018aafcfd055a52c3888c32ae2ad31012a4a18ea52688829a28aa3b8b9cb3c3d62268a527c97e81c2d47a71eaaea9a7c9fa80a3e1464599afb42c913e58e6154926e0a9291d1118ea9b935b4f9494cd3458626d5b445a731 (by decide +kernel))))))
(b 144
(k 9 7 7 6 6 24 0x58556ada167cc4c89abb292f32d01ecd354a0239c1d1342c854e4f961aca82cc41537b8e9a22275d2451530a269ec20a61a035d454f268a6241511345316044d456be9b08298680ac689d1d6518cd1aed6c416ba8a9a30b0c38edf672414f59484c55b7aabec30d17ab0645d855d96d241570ba3ab651c89d6d0322281aac55c05ea44442d574766c5599f5b6ba622f6858f534cadbcd1d8756e0e58434d15406f685d1d5b8ecf4575eb3502aebaf5ad911a4afa8ea168a9f282911111afa0ea3b44f996ac69aa5222b5d5ed0342d075e67a25a52b0d5d44e63450c5c05868292d4a6ba098dedfab9ac6a4b0e0e4f6261a35d85903455490c3a4a0e4c602a2a6c619a213161c165a57a063f67a8a94994a8a4c5054b5ae89deebe0b3c7693053f5134d515add34a4afe6ba0ea684067288d2507534d74d4af4d883a0349107a49fb3d454a6d16f641d1d42d1544457673490ab32535596bb3d1494e6f2aea7a131a4a7a9d559314f552c1add4dada9c20e549a24bab705a4ac27e834e8e6ba3a488cb3126288d1489ab44ed242e68ef9968d10a38e8ab42dae3ea0eb93241574757daea92b77715b8ec054d514fd4c67a5166ab50b19ea26c7b3d692a298a52aacd13f6f61527cc1ca34541ec8b59cc927da7832927a92e6badeab03a8d63094e5ac44fd2a4f932556b707ea3aab7a9a339ada9b41 (by decide +kernel))
(b 69
(b 129
(k 6 9 4 5 5 15 0x15e83d150130c4769266a9a83a029aa6c272b728d36398f6bba9a8299268a529abec858b93d4ab524c35b99e69a0f47 (by decide +kernel))
(b 131
(k 7 7 5 6 5 16 0x222b91723ca9212a3faa4cd6364a05f348fe66cc56a55a8294d1c1f2c3aca2694ab4f50fd2755b27cad4468e9aa8263b4424b7b889fa444b1334b5414fda3ab6a08216f74768892d7d0542ccd7cd1501 (by decide +kernel))
(b 133
(k 6 8 5 6 4 15 0xf54c4cf4154d3457f4544f62268993671154c52d7cacaaca3a5899216e9b3ecb13260aa68f9334b55c830e72c95593956d9324a9696aaf30e2347 (by decide +kernel))
(b 85
(k 8 9 7 6 5 20 0x324f94049ea6280c4461d647acd426aaec4da6639468ea848884b6227731d4d4e49f619f647aef410c7398966789c9fd865f9394567b67089952c331c535eca73ecbf3d888c753951d7c2393d4c42293b7bad8274ee4193e6397e5295311899110ee23a275b08c6f274c705fc7622618b634a5a7ea443b97e639f41dcc788a02a53d8a298f112991147aee64c8f828fd2750133c912835b089ab7855ed0569d152d2fdeb4720209e8e8febf18a50a4ab7952773d8773155f3e4509223a8a65b1154d0eeb12e4f55191eaf1018e9728995e4450149545324b5a38506bab3c451357cb529c2e5133ea622f1019caee4568254a5a5ad1eb62f23896a6394a96c45f61254f68b11406f6b7 (by decide +kernel))
(k 9 7 6 6 7 25 0x63c14f5147699ea8f0a644d0128511478bf91e7cc4d05405155dd47bd911214a14d84d8be67589470e640511274cf7f5fa7caf0a6445014d80b98aa5a369527e8cc53194914dd1d9f5149731cb5478a4c77261fa54a5b1140423d3715080ae5373d2d52569b3c4551d42abe44d152262862a7cace9925a7aa02511d49ca827ca2a4fa14cf272a4c46b63e4fd4750122a8089fadacf6f1f39f4453640488a0a8aa037b4e48a9ff26c32b61fac9668c51a2899f2a2a447d3345fa8461a02f5568fb404a13d54a18e91294cd3d56211156c74cd478adb4d2e1115f9624788fbdb4d3e0ee8ab0c5323c973ed520c95fb35135385fa44a5264a12277b64d114155e7b11d8890a669a25c89ca8b112e4cdaf82e68a96c44a3a6e2656d5f3e4bdc44a29726887a526b692c1488c04689525ca03151927cb15862b43e57e469929d31ca93995b23aa3a02444951acb5adb0d5eb7030cd32dae4d182a26122bf31c244a5afa7cb9272b722a9b1625ab3c8298aa4a3ac30ad404c251e2a8e9052d5629d889054a480984c71014762a6f0913f44058689c557e539ec5896acf50856b0c7b274fb29c80a222bf6f51ef647501378a52c49d3ecc73d984ee3e511050a6545114755362a8ea22c311d88a0a80dec9b5783aae4831065295e29ac4a3b4441af2f90b6a6a0a9ca3a9f15f010c33e94a4d8ea8ea0258a750a415133f44155f44e22949627ca838f0d182d34fb54820ac333e7256a025bdbdeaa3 (by decide +kernel))))))
(b 163
(b 160
(k 8 8 6 5 7 24 0x22289bec226f98aa644f4284f2c33162268a5a66a267ea8abd098a8a8e94ac0bee2268a264cc94f50bd3d4c3889fa9893217a669327ea271551531adb4c5e9325c8fe344285466395e99334d76187923c9b59da7010b55e89917b3d4b5f6a29eb034a496c1c8e8d72fcc30af5191ea13145ed733d06998657d8d6f3a83a5094b01305298aa628983f663115752940d15a29457a87dc4efe13635d319ec465a25aa11f5812c4c1514518f647bed794052944cf592813657c45813f62a96c75311374525a8ac94a2ac27344d6e4b60eab0d3404f52bcfb58cc72deb694a4a1627dac6b3d6d2555a0739 (by decide +kernel))
(b 90
(k 7 8 5 6 5 19 0x28dae5bc443ed9b5bc1f69b35f02bd574a5b09fa1368957c692e50533d0b17a6096e27aac58dae6996e61aa62226ca327da31544c689f642d1468b2435cb957c35c8f38af23095e68c949d24b452162266ada8e9fb2d09b548fb5c8b733da2648a94969266882a45835b561534d3494cda2a033102a5365fcc4af2e549575152b4d13365af9 (by decide +kernel))
(b 124
(k 7 9 4 7 5 17 0x334d7345051071a23c9fa8a9aebd42d864c99b2d06baf55920e16ada0ab199a56c672dd7758d5961abe649a739061a6e0eba9faada224949934672c1cc427abd6184564a9ea62c344d36122b1c94b93161682d1441e8a98a2729 (by decide +kernel))
(b 146
(k 7 9 5 6 5 15 0x4ea16b1c442ac914a622d7344cd44c4556d334c33458e98a3a89a16c69eb390814c6b217ac32dcc52e6c754b1a13651a230b185156899a9ccb43467a225311f498a2a61a84d122ab1948ab575393452d7aa3b45 (by decide +kernel))
(k 9 8 7 6 6 22 0xbf8f7692de226358744e2aa698744d2213a67a84b959c508ce5cc4cb76063ac3115535ae668adb5cb713658aa6b097369304cd23b8da48b92a626fb11523c7b18647c74cda4ab22f49b89b1c509727d8ea468c35749b5e60282bf419d4d2dd8663b262191d1867d96269a9b6931e92c904ea3626b1906579428aa167aa9a3f5923d606d10fb8288f244f54162266a3a4553902f5223fc555d306d2fb266023ec4cc542c92a5c8f5751f64d23a445395a62a304952a4ad314b91e888bed5d5f9e435e22579328ead2a523c3ed5667c4d46444f5315795ed057e882c542362282a8cf53f4bf688669fc82da4fd10c1ecfb7eb45933d08897ad77d8445af15a4851bee2666af6a69ea7eca4444f5415521ae67c454a1464897311568d75e87ab0d6e4457e445566990b2ad5b578ab6499a18e51a2a9cb46928e9432d07ab44c547581284fd61c1c3eeb66999a2db8b3157961d61476baa9a2a9489d3047f1252d2e4444ea5b9a682ce47dca47d8ab479a6c93367a3460f450fd508f531552051a149b14d67618eb115591142c28e22ab5b826e3a68c456266982156a4c45a66480a155e159557e3a4693ab2c458e525113f60a30c30e2282aa488a94ab0a3689862d93a839361fac3416cea9956b71114149b42ace8eaa63453abf1a3493d461b24cd2f60cf4dc450535ca5689923457ec734e5a444ab2850734d0b15f88a0a415a24daf36f22282d4c1f6fd215125c9929e9a7851131cdf616e63844a57025fbeea729069a246f42d86f520a7ab368a143491fa82c44c33d60331 (by decide +kernel))))))
(b 160
(k 8 9 6 5 6 21 0x8fdbd6335c23f1d4f49756455c4529344fd44e2a157119683896ec34f982649ae2acd13f68a9cbed0705e957491928a97aacd14f5888153a4c755668a3e69c4513089aad8388a3e8acb4f5b38576c7312bd1d314fd5a43263b2d634bd4f40fb3897e6196250ac6bcc76227e93268c56de3f515a685e96f6f061dbcd75756328546478bd2bcb55baac2dcbd23ca58e9aefb11db0b1c1571d2f48f694fd58cd1b7a6c16a3ea7b1db7aced317acd16f59eba59ec6bcd3602156a369c7ca3a7d81ecf2ab64c7c8a99b0110165ca71fa8a8de64886538bd56619f6b70f989a02c71f28a9158093634e7b28e3ed71ea80828deb01326ded31ea80d34575ea8aa9a9ad8e72042a64b55dcc71573560d4d10d493e5932d58e0f5b (by decide +kernel))
(b 154
(k 7 8 8 5 5 19 0x9b56cbe7cc04a12bea691ed744c559325353d54e0258ab4cd1af292c6ae9fa50c748a844da2fd3243d69b5d334f968eb657c8f2025255d50b467cd6d561ae67acaa9c04c9335f6156f58e95385a4b39080d75495d63e8eade6491e18f152d4a37db3685c0caf83f4f99cc4d49ad9f698a1656a068ed150711341da21ea7ca16c3575925a8a9b0e0630e3a8a9f72d (by decide +kernel))
(b 156
(b 146
(k 4 7 3 3 4 8 0x28b155651d414fb4f501 (by decide +kernel))
(b 133
(k 5 9 4 4 4 10 0xf53e52d18f11051936cf2bdea7caeeac94d54c689947b5a4c7566635b (by decide +kernel))
(b 104
(k 7 9 5 5 5 15 0x44c445876f09ec45ae7ea8a222a35ca635f0f67c9ae888cf35d426391144c9931d017d95e444fb454a12a489a2a5087b5e99eafa8cc91423aabe3799217aafdbcf53da9c8aadc7e89d8098263ac628c9f7d9934d051a66269e97a25a0288abd875b1017aa2a8885c96f117d9f21b49957ca7226851d4d731cf91ea7ea22afab2a12a47325eb69b (by decide +kernel))
(b 205
(k 6 9 5 5 5 15 0x1865bcf5131ed032024753129c2f267a8d865ba144c5015e586699ecc73eea6ac858a028a9f74d59559b38fb58d8d6563e3f6ef5b (by decide +kernel))
(k 9 8 6 6 7 24 0x31cc155a527d86b5e4ad3ec06e50abccd35eb67d9ec5c95a67bf87ebecad9ecf55bb0c8f0b72b51323ea66ba0c2adf615e4f8ef5b4a45087f2a4c12bd56409ec67618fb2ad9e15b6baad8e478339ec9f5b9cc1eb5b89a0a23aafd4c576227ca028e8bcb2a638f598d4edeac8989eb05234ab476be4763f5b61823b11a4d7d6f565f6a32be415794751f5fc2f5310ee7b57d46649565b95e2bb319edbeb64311d7d8405057d9eb49566bf0316fadabe2a6678fe6b44d59105456be4c498acf3db78ff5b61b4c2de7a4c6de4f428cc7b9d24ad47caed66be1059ea3e63a3b5d564fb596b7632be4c511147775642f6caacc7cb720a98b028fa3b5fad8ab0c55bb0d1315f88a8c16f5f54c971bccf44ae4ad335f745082d853d44c6f2f247aba3f92e609aeabad882a52b1a3a89b0c8f18cab7d830e235b7e8ab2be949792982860a5e8de8f91b5b305134a546c3a288f11d3d5153043fadb4cfd4f857d46fb2acbd3348891f336de445f63251d4459357d564a5133d46f60901304c940b0cf60f95099288b0d5e111afa528991ead9fafb2b68eaacd3638526be4454947d63adb0cf544cbd0e65ca26ab5ba9c29c7ac78ae23e98b0e8a111415aec59728e90598d25291824c5494f623457d888a0289ade4f945bcb4659eca339495e6be4156f5bb0cafa9d59ada6c4d8235464d96e57b0cd741515566b635df609942b5d8e56c2f512ad946d754d3a30cb731cb9669054547f0d741602c7046c050561e7ccd5a5454a5136080ca9b7db1cf533e639f75b6142def2549727dc151d44d2d98863b1b0544d1d3f592293055b5593f545334a29fb3144c28c9ba490289c55634d (by decide +kernel))))))
(k 9 8 7 6 7 25 0x4142b6c0b5eb27aa2ad1334f944d1d1867caee6b830ccd3f603153451335cc94a52d7d8b530d1d2dca7096a268fd270ebc91324622baa6c35cb72b4a49aea9932ae8f6baad27ec04d144e2a64a52fbaf88e9aefb5743ed5db7d84fd2baaf0b1c45aed116757cc53ee22a4cb6b62a6649eb1185851ad30147cfda695b83cf46896a4085196ab92b6c9a6a0e0d33358668b249128dea899f254d5d57d79156c93ee22194d37ecc430cfb889f220f5b5e488bed3e8582e622a4bed793d4d130ef92d2186ab7c96e8299a83a7e622df5d111afabb611eb4d18e618ab34cc382d8c4458655a932d2222ba82dbeb63f5f666cf42be55b04c72bc97889ea69a9b2925303098c45f661c2d921865a9a655b6296c44275151869b25a6d1fc9112989bec96ad622444d183dfc23e9b324c542cfb58623632c5755355a1862ad924097a3acf4b15763b4522266a2a7d9a2514a29f567585294056f534a2ad261a9a83aac2c7151eeb2a6a26a2bee7a8ea623e545315ab414cd3d54d1a29895688b5e5b25 (by decide +kernel))))))))))
(b 143
(k 9 9 7 6 7 24 0x31e534d4d56332cc13f5154453712982a3a5aa026487e698f61564dca6267ea2232c27ccb1ed0557c6f31e3a446736b63e6ec315f404b92235d5be3a609a2668cd061ca5826596a9ed7469c548ad8c60a2ad181894c0d15898fb40c1fb4d305f60c131c8725c8f2e57b80bed0555a92899eb290c33351d7da073da287eca4505eb4d4565b53222828c329d9f5ecb1196ab31cc2c04cd223455352d186698cab908955ca41571132d3d4299ac9a9896bf4fb485154e59b5ec9b899af311393f5925396a58abaaba8a8a84e53155d5669b0ca2d7e22027d5d61cdef2bab12a4a6b1d344cd5651358caf851b0f3eb192e6686195711534fd406629bd1414660c455f61ce41a2c32ae0a9ccb5f75b20a53501a096a9e94a028d5729a09fb6b62d1589844df711081a22bdbed135068a869ea5499a16dfb29a9888bec431cd63ad8889fac34e51d535012822be55c44fd8e8b19722d9a311a2a9b5328313988c94a4ab2a6fb4850d40e5ab7080a82fb202d36193e10192a7a7eb0c808809ec533eccb434fd649a629dae22629996c912d452d665d9d2535d574d416522b2c334e22222a133461d4c57e23132026498668b2d3935c679887b25d1e086a06c930497a6a4a659f67ea0b29524a54551115f7da0a64a9a6595f416c692956a09eacdb069ccc56e064c149f9893666ad6898899a6c91eaad948222c1456276b9cac665b0cd7192888325393f6be94cc56b3352d25df6b7c98fd534d74b539add2c29690cf53514d1d4afa5ab6b9aef3964830ed74163c8914cb531d532b43d8a563d5331cb7326823fab65ad2c8f559392d53649af61396189ca42c3ad96a6396ea9aad46f9 (by decide +kernel))
(b 155
(b 144
(k 6 8 5 5 4 17 0x24e2aaca6ccb4a5690a7ae622809eaab4d429eb1b0cd788882a8aab34541435293d56765860ca4d741515cd9590c35155649c454a30cd74153e28b113d8244d383a2aa29362f8ce51b0c9f45a6b47 (by decide +kernel))
(b 152
(k 8 8 8 6 5 22 0xcf54c1fd561156896ac72ad0732d2616996a6aa6e4d4524a83a923454953d1d56d934162aaeac2a69153268b7b2234b619494b54d3254b517070b016d9e93a98cf54c93475a6558d752c2d50e8e956c360cc922cd343596111449a2cb2647b594a9d255d0d12e475a9a9266a9a658f72d1613459f2acd7a9987395174e22b1124ca506b61a7c8aaac34526a5c2c8bc994b16cd318c9392bec139619eb11304f91a25fac28eae4a3a949b11d8ad3d4d49545302b4e0e1669a027ea8c34c8331d49594d126c30d56478aba98a95c9a26698e64a1a4b9a6cb0c3196ab3462b9314f584c126cd34962a4468a68a8df6499f3630a1b4a16929255854d334fda5a0eabca458cd3a7936b08d330c2acc34754763044b4d3e55d4c9333e2a444cb92a535f (by decide +kernel))
(b 79
(k 7 7 7 7 5 27 0x8ac4525334f54041ae5095a5c99e4dc563a0c29cb0cd72d49733c2262a67c943dcb45281871d244a534ec29c96241c549ea24c2455fa4b99e3d92da5aa4b919e295a68f8899235d4560bec5ed5361c1c88b44f9 (by decide +kernel))
(b 125
(k 9 8 7 7 6 22 0x446b2a3a82c309eb0d834f0c335eb35304e5693f5414370ab8a6b6b34e9e2dc548b40c56abaa69fb7b0b5a1715404c9575396190b446b281d2c35d1140d718a9113f515a59426894f56a02a519e30ccf698b6111618c663a16949fa3ddad364b9560f667b4d534791651d5f2ac9715f6295b69061d74815a4992e4b4d6e8e1fc04091a4ae4adb5ca54633cc3184970975599e338a35ad5347c46c618aab33cd324c31ccf55926c30a162936ad18a67cf455ae26999e28d0b47ae45599e97325299cc7488911ac82a62b114e6c630e068ec94a98a535ca35b4fd4e59762a1a56696434cf0fd6bcf4831536ba5c9b60c4b99f4f1536ba3aa552d5233c1eccb28c5b31c9ca7622c3688c0a2b614e59726ccf52c67d3c6791d3f55251ca409b2958667c44da4cb457233cd7928d1a68d13f50d4e69266cb42accf8aa164b8b09852552d030c281d654961a721fa618c3a492b1d5c91506199f15b49724b926428c333e931d59503808c324cd34154d6498251da345 (by decide +kernel))
(k 9 9 6 6 6 24 0x1156595daca0e669eac324d7b0519162499a3fa862a10661d5d6f60d4d1174f40dae7a8565536b98e9328cf51471140c21a7aa855db5b0c35eda5eaa67aabaacb454d9c94f10d50a06286222e98e68ce5825f860c35113d4a53454f41d930b2227a8b4b0d0d1ec531825c95a9aa23593d43db34829ea9ca1a29e4d4d15761be41436b2958666972868f629c555385d2cfd272a694b1534721b39272d12c2a5b16223448aa22c314c7b32d9354c97264b50b556c9754e2282d65ae4e4455ae8386ba72c5c54971970722d4ba78d741cb964c446ba7305536060a5d658703698286b2a7ca59a41ccf2fc64a0ec34354f7acb41ea1f2869ead74469619d4b2bc534350751ccb8a850be5290912d5434f2fedac302850d2fe9f153d586931298a9eaa3334608136d75099ccb2bc811425595ec16187cd654614255b0ca37a8ac9aec33d5a3398584d959206725f946c12954d818acaf682b0ebf25207630853258627a5ab06a5d1d0b81ab66987ca225694a05fc552da3956f92b4f561b070b40d5f504cd3464a7ea0b4502b5274f5762a0a937c54cf272f533572529395ac3f4b445556b9014aaf28d56a12f4816192eb9d3c6188f5096296ad451c7eb58b29e8c39cab296aa453cd755d4c2d58123e2a455694e55696855b271541c8b2ba4c30eb64bbd467c962215b45ce4b1514429529c92e83c459233cb93255b30c935361b1d (by decide +kernel))))))
(b 137
(b 152
(k 8 9 6 6 5 20 0x27a7ea1569596228aa1afb3e447569a09527da2aafa435b0acc4488d6d157da4a7cce49ca439b0a4e1df6ad9467cacaab887530a39ca8a31ea6a6ab645c2c3053d4487a5c9527ca2a18e9499e9b49420d9e69bec94b0cab1f28893ea0a9a92a1a558ab63a2b57a38fb42cb56b868986b8a4aaea16455f736116452e4fb35e5a55c30d976097f11292f9534619563e4d14d529b89f685d1488cb59213d30d4510e3aa6d25a3947bbaa68589b6787f110a16497e88a4a4db2e3ad5c51d9b65e227caad15031e23756149d5152553582ae99a8a9f3291114fa5a8aa1683d256e07db46e2b3aa7113e42ad85618f9689477d932c9534559f285d26734b (by decide +kernel))
(b 165
(k 9 9 6 6 5 22 0xc31dd3d7cd0433df3353340abaf68ed32b5772dcaf42df33919e7a99a86a2a299f244535264f91bccf22229becaf9c9250f546d9ca10cf88ab53d4540f63390f11455031d586fb2bca28ab3050d1e511bc98e7dafe8e0c13d4d122ccd3d87f4715d2ae8eb895ab39eaa6a1ad342eae4f461be5153d42f542869ea58a2253ce46794a8aab419f119cabefb42f2609120df288b3d0d29c2859efb2bd1e2bb2522d930c1a6a22b0a4a5eae640d119ca929eaf70d19a274ab22c6d1f2493d515a3afd6e2064a8914d54f525421222dcf49d52622c1514f51824ea8a66d35921618a96141b04752c52533431d8161be4f50a9986c11d4b116eb91734d0a15b972a7becd3869a27ace45794e47a9250939295eac9a0ca433d57b89928396a2735b41dea8694a2af113d467a1686aaf3941c0bf88a94b761b2452d06ee55d6733ea6444d132549af907324b719f5f54d3e2ce47ca69a92a2b2d04555660af52d294cd2bd699493e2a53531cc97c9a25aa06d713967992156c9afaa6fd (by decide +kernel))
(b 167
(k 8 9 6 6 7 22 0x3e4285457aa1b293150328ab4aae0b4d355288c85259e9153e4c1325459497e3e59b4104f5532151556324ae1eb21c9921818cf88d7c3d6be7ea225b98e58aa667890c34c5284b134511569f21a6514fd444f945a06c364dec9682dcd333d530d5bd3590962a28c925a9eade67c757151d695155d88a2a18ac934df35b23a3d4f93daae8190e484fd4759f04761aab5ba4b57182f510d3540c55c46821414b516c933c4b55711305153e6b739141949415ec3d5a6929fa5a9f288ab6648cf15ef6a961c8590929485254545ce538d252156f526ed27cb26d361e729a87ace6de4e4f54d6ba4e54d4544e6235b4d4d126cada5286b4d935ee5b9b0b18a99e6985153596a929ec463a4d52d25a8ea6b11569296485bc454d40d5333d29454d14b672122699930d5157b60bec4e6224e5112f549476530b (by decide +kernel))
(k 9 9 7 9 5 22 0x3d47cce5492a50353599454b54f455ab6678152c3adb3e724867a8a99b1d028539b0a9b6b7a9f32929a5744899e418b75596256973031825497252916a132467af65240c5cd599ca8acf4f4aeab2528cf9e972a4ac32915d60c95772735b888448ee4dac3397e851cf53522d7768bec62d572fe1a929ea0ab61bd525304fb6990d6696f5a62a1116299a4596a0a986c85926b9a27d929ae9fb6b4567a28b1118b909f761335933153d59d25525154366a2f2b6a92a159d1512949622fb4d824ac318b3d24335524c96996f6b7c828e2a88ca490a2a2df6b7c894bd511b4b4c43511b5b167c9a2c9cd8889eac0c86b75f2ba8a9fa5b9f223b696055dad9a60c990abb11435153e66a3ee4a2229aa8b21495ea12590a6a7cc3422b1d55b1455b4c90b245594a92a1c92a4cd7c385767b21454f9497360c131c933ee22ab21d712f525454f99c89ca06ab3ed951d4bd41d154f6a64e55d3d521112b09363e8b95285b5a58255d49648a2b4cb7324c74e4cd7a8bcaf549285f2575455fdacb489135d825299240cb93258f527569297afb94d04ada9a68a2b0b (by decide +kernel)))))
(k 9 9 7 6 6 23 0x35cb7a7ab29291e455818e9ea6488aab67cc852545ce492ab65a8893441e64a68a2255a84993150d222689f2486e63e6b6d7ac9118e8f923a436b77340d92061aad7741cbf88d654d3e51d52827a83c44f9345875947461afc5aa43875c89cb45ea668b5344f5526a72d0912f4928d74767a6897315030d1d54aae5a5ca6aa523a7b888d760939a799a24592fb1059ca42928f956d4d54cfb5bd05474cd40cf596d147da0a50962445728e9924b50558d6a9082d60b9b7c8fb474712d4c94870e2c6875a56164c752c705106c3be46e4543e5864ca0b2d3d53d534c9485a20b755d8c93041d567cb0ef643cb54d3d54a05bc75f60a34f5963996efb8a9eb634789c98efb3447dc4431c752dcc14b5f6ab1f77b25a5f992b541ea613d3362afb0f961cb4b7ada66a9a92ad482b24f52fe8b310a53e62286ab27aa0e0bd61c4561434d7414f520a7a956589a339273353364a0b541c94fb24aa694a4ca2a7d95686b0d5398a074b (by decide +kernel))))))))))
(b 129
(b 133
(b 167
(b 155
(k 8 8 6 5 5 17 0x1012452b222b4a1b1528a80aaaacb352f2ba13d2c62345574a2aba91a8d5e515054ead488a9268a328aa8ec38586331522a58c45595a4f5575976f26ab0a5ec3abac2a2a6bd2cf30b328e32648774051125c9d5756b571531b4f268a9692ab2958af2cc88a0aac99292aa6959e488d554d345015ace428d16489a2928912950d8a8619ae5168e2bad2acb2d4b578564b165abd8752cf322b5735d3a22cb3454d725d6a1e50d274a566aa41014dd5dae97a46519565797e18655a565f9a279c06ba8aa0a59895c562230c68a22cb8dac5a97195655324497ab32b49672c1 (by decide +kernel))
(k 9 8 7 6 8 23 0x4d642b4a7a4853a24a95a229b33d226193d3d55226c8ca433d4d56b233cc06bcf4f651c8432cc390a3b01444f50d790c55598c832d6b3cee61bb2e3b95739829212d4196ab3a9171128e461bd453d5010cb55dec836ad6b95d1c35c889a280b2ca391d9c5aaaa3d9ae8a99a67d5c2bd962232159a7233cd72cc835cc15e929e55524cb56bce53d82d0c8084464682d1ca30dc90a72889dccf548809869ca227733d6a60cbcbf1214568e242689ae8330c4e9365ad399a88e889167998719b98aa9e68a9832f2aaa18a2c9521455353f92f45adf775f9190932fcb33c8d1404bf3fd16b502662ab326cd12fc3782b04619ea668d64192635d368aa746199ea311582a566baa4de3047b45460a8e3792705554a52a492acd56871665f9054650e32cae48451c8d395ad43609434bc9ea5e7f8de55a9b234e497996b6a469ec148aa7290c64a35a86bc155548d2f3fcb928c80a56529ae55b04af25e4e5ea95a0aa94c82fc2eb519c6096a97a1a5984ae42cf2ce727ac1488a03230c195c646d2acaf077254c535d9e7b45a5c8884f57311404d7909ea8289791816acf8092264a5c61a1c6197e4b93ab0ab5633ccbb9868aa0a9b1e6b310d18667c44673d6aab19e6a91e749979594d482c943999215759c3467c45155c9fe7acbe7225e334b (by decide +kernel)))
(b 69
(b 127
(k 8 7 5 6 6 25 0x1af433d42fe230d25d5708ea968aad4c948d525f9ea3691e4985b8ee2bad536222b51b5221665fc44cd4e859ad4cd3d4cf3250616264ad52e19cbf2e4775188d33c97a4949454d12fc92a5a51bd582751a26097e668feae92e232908fe498ea36ad5255761b4d0c12ce5a92a428ea564df063069aaf13a3695e489923f819e4719518a34495728d9a1eccf2bc2d6326b9068f11e97a5d4328e1a9905aa6e6d5b95e5193659860acccf378ad58d2b5f92e87 (by decide +kernel))
(b 102
(k 8 8 6 5 5 22 0x3facd932f4ac3256f232324652380ad450a331514761895c056a46dd537091c067a82a56a1a6a7a81fcf65ba47013041fca4c30818096256972a39babc678b72cccf82a8a2d26badcb3514aca8b5d4565221ab5a56b78c8d72f816ed759d5c6516d2b17c3f1ae9b246021016baccfe14a6792a4d992b73b8679aeb72cd15338aaa02b733d46304b52c45f2946b1fcb35784dadc679dc4050d3d56e3bac75d2d4af5fa0c5a5233d6029aa3238a0a4084a94a64c04f54650526d822cccf588a3294c92c4ad4890146494a026b8ae408ea9b0ca9320241962a3245128a8a35c9b4416864168e9ea465fa6a96a2b1d0bf285824993a549064d95a5c96a0c150c64b91c481448af6488cc84c152a4613a51a1d572bd3733d1d8a96299 (by decide +kernel))
(b 81
(k 7 7 5 6 5 18 0x2bcb33ccf5304ab1bc8f08c8350c068ac4da832e4f52947b5797e609663d4a52e55261adc202a3c8d833cca9515366723a8088352cda7a8be202b5156b717d4a30d123d9dc5b9862be2a2ccd160d5916c9b51cc3b7956b599e87 (by decide +kernel))
(b 78
(k 7 8 6 5 5 18 0xd73246bc14f54551134430d254656b344bfacc840b38292ab717c6b618ee4d9ae4baa4829012c49aaa9a230ccf88a46a18b797ad435de68ea46a1a5e0ce7aa0ac333cd7549fc2660a7a8fe3d4f68a867404ad88a1c16f59949a27a97e88962324d71aed15aa4426cc360942a28fe488d15a8a98aa2258a3c1ae5bb04b33d51d80abaa28ab33c7725cb7888b75890e4b62aa5 (by decide +kernel))
(b 75
(k 6 8 5 5 5 13 0x2ae494b52b16cf548d2f19e9b9194844491e6d19e836ba3a9196e4065eb516a9099e55867ad63a2e56235cf58087ab3d4a43a5e9911d5aafc6b8d75a97eaf (by decide +kernel))
(b 72
(k 8 8 7 6 6 20 0x3d5294350117c15e4cc050d6183a9ea41cdc875b9365597e58b04589562856acf19e5785ac8e8aa18be6bad6338c51ac811d4b147c445ba8e96a4235afe5f86b9e45d254c92fd0d1ac9b2c5826d15e3cc67509364a4c55685aa6cc5284cf2ad2b2b51e4c8af5892b4a4c1485a31524682a1a809624155e2f8da6497e33c74619ae222c32e9565b9214453715c992bcab43896b0cd72b50d4a890c145f4363a589921498ea4697b3c5f689eaa90c12ac8723515514c935d6e57a46499ec5b8c35599e508ce5f9620f25f9431134461a1a6ba3b01136b12b56a2b50d35cb92d4b13d55289132678de5796e16b013251520caf6b926558b5a28c1405ea33d573263aa5 (by decide +kernel))
(k 9 8 7 7 7 22 0xaca0a7aadc7317d212ac1ea349bdae9928412a82acca116dae55cdc5999c618ce399ae50a3c0d305324a12e51290a6c3a95687202bf0bf11c872dac48c9569198a30cd664962a509552d8a499621d4932c50121c8e9ecf30eaa590e3592658ac659a73050fc5bae56b908c32dd05454b14f4b9a292d24cbf2c515162ae97280d166eaf2ae9ba1a6095704aa26ae58adc8f2cdea10dabb044e5ea9533d3d485ae35e2a086b0d424687f591d4c92ae220d79596759604f51ed0e3d48920cb14d8c91924195721528d757855a7b593d557234ad0f59ea5a569aed12bd7255d05464f5256a3956c34346b9ea2d99e994963a16e39222cf16c88a3282a24a548c82a6f1523a9695a3d95e41a2a439eb25a2aa48a87e3d923a58d643915404b12e66e26e8ea5a82b247b0d188af2a29127aa94cf1114858667c8cb11866bae5525f9fc4450120282d5dae57848602a1a22d72e45bc7422b21799fcb122a182992dc75234a16bada5cc145b8fe3fa38b733c35d6e0b8d650a865c85bb5da7a3c14bf4065614ab70fcc352c2256e1fd1cee0529f5554363b479188cc15390b9285113c8d679889494750eab72bc7f50d116bd64b12fe6e0bb594750d444cf2234b0cf6898261932548cf508c1578ff0513d80a22828c315ccf6ba3a419ac5bac51e33d15444b797856973210ad5999e5b9362accf47513112da95a6eabc0482a02b3ac480a845ba3a57afe8a484a14152b4444457258943451e65b98267b5c0eab9284932be2a32aea3693286ab4d119e97a6e9595ea2967011569796e57a950eb5 (by decide +kernel))))))))
(b 76
(b 138
(k 6 8 4 4 4 20 0x3056b5dd5d2d647b1c908c33ce32870c38ccdc66ca49cac697063d1e56b3aa6ac92e94a72a196a5c99a60a7a8c98697a6f05 (by decide +kernel))
(b 102
(k 6 8 6 7 5 15 0x869ae4da52c11265198e8699e7b2326095a6d10590d748ca42609466399eb10a360ae4c9146b521a7a8c38ca9697a6f231822d2a12e4b52c49328c96e0632890c9464cf4f4ff475230c64260912a5 (by decide +kernel))
(b 90
(k 7 7 5 5 6 16 0x9b23c91982752465292355d1e57c94cf07f4da1c1ad1e3325c1d59660a0c4dc7733c6d51ebaaab1a26f83244c78683b9223f82880a5681244c14150e48458bcd6b23d570f290a866093a48d199ea6b0113a44c152b6bd640eb4755e425c99248ca533d4d4653a96c74273014b5218685ec15ae465692e52d8e91956a844bd259094251982448d74950e588b14992130522ff (by decide +kernel))
(b 84
(k 7 6 5 5 5 16 0x122b498259cb43cc836892260966ab21cb11625e98664c648d232971924699e6092992ad64ba3230d2658857c84b148c341f90e244b17ac1463956828ce32cc735c6728cff918d760896bd4f63d5214152e34522679d430d0d91882ce4af30d234b56652a4a679054652f1d (by decide +kernel))
(k 9 8 6 6 5 28 0x618ea35d925f8d74d91930d051ed267f8d131519969e418e82b5d2d3d4bd599561565b868b32f4d218eb32ac639ae5e9e4fa31d3613759909571952d3241edaef5434ab33cbd36826e0ad733cc72ad622ac9b3254a0da8f33d725f8c73152133cbf2c5fe20a46a1a5c94a399ea50b5cbf3fccf30d0ec102bb5eb255a3a247052acc9435194f48e9ae58a854b58ca51054f6b2c14b493a386092686a02c79b8c9305fe0ab3ab048d2fc7721d697aabc34571434cf294a11234bd367990e65926589fe1236b9ecff5797f213c9fc7f8893148330c8733cb106d35a94332ad82284a53045f4f521579232bd0d2fd674e4c33d52d8e9212fcc7224cf3052f0c78e9ea791827aac4ea12368a42af1eac11ae890ea5c9827aac407b9cabd631bd2d8e9ea60912a182a14aba6e9cb329ea0a65a1a305ea4284e68e8fa8696b1cf58e97248490a5a3d8df1d224b93d4ee1eaa12fcb920dfe3d4205ea49a85212346f3fc9ba0d0ea31214b4ad58ccb6b9fe528485665e9e52923ca558cab608ff2c4c135d5e3fcd70296f551ce53d8ca5694a42c11218fabed6970a3919824692e3faae1fc8728cc72f4bf18e7acac60d5c4ae471d808c335cc74860a1232ccc1829a2d73d47558923304bf18305649fe9d09e97ef530cc15798e1256bc8cff3d539869620c191c04f51eccf55855abcc34bcb93447ab060a2bccf3042e4c16b99e7b0c14e4cfae9726d2c4ff434ea3fd211726797f59518ff3d47fabd594a490dad2e1396397e61a1a80acf23494cf8e9290af306430d4054a91 (by decide +kernel))))))
(b 90
(b 78
(k 8 7 5 5 6 20 0xc12c4e23e934564b1514bd8c9029e9e4496328f28e61c44a50c1296aeaab0aa295e919195ec048890680ab44db4495a328fa0250d664669a9192d416a644519405352f48cace8e2b4d19cc742ad1528ad667a0a608c1455054794a48d2d4163a475a2912021e7014654d4b56f45511ac891c05ae529a22029cc64d74b5058ea2448d5d306561d622829014751220b2b56b2448d53118a5515224657a9792395a3b6d19e59982448cf8c992ff (by decide +kernel))
(b 96
(k 7 6 6 5 5 22 0xd6796b9bc692e4ff2fd129b082bccffc08ae5ba5c224bd4da456b1424b83cb5cf34145ec046d2451235a1c449e6829fed10829d4871ad420379cdae61a24af2e4914d9664ba3ca533c1bc870da5b3cc976b97e57ac455c6f1053790e8915d363a96621d2e47d596791e830877991e5799eab0d64192ea3 (by decide +kernel))
(b 156
(k 8 7 5 5 5 20 0xcf1d55a4dc45051458c9154855d4b4d788a4a4652186a843fe2282a8a5acc319eb1a46ff3a89250833e2250bfcab4bd0596ae56d21a5551588d6410d3ad1d4323d5251d575ca3f1d1723fe323fcc3889054651f25e3a414da57a4c2851d2a6e2454bd33d2b5157535d5947419eff4761abaa8e228912fa29ae8e8b9ac854cf512868b72a52590a444360ab4a4a4486ba0aa2c55111551d33d1f8c88ed248e91d82aeb19a6826e2a4b8aab733c67c452531caba58b4c6467c44ff49646b112f41566588b14952f919232cc8144b240f3154d92651956d127a91a5e18ec32bcd751c6b95eb349557a58b39b93d52ca1495574dd7b01 (by decide +kernel))
(b 100
(k 7 6 5 5 4 19 0x3cc05054443f20b232bc90b2cad25e828af5994a7d1013a94a55a3a8520c3e962b7057a6c793aa341d61a3897268a0a911b4528b155a460de9b3aa0a445223b8ab5b95a891e626d2d598ee5ba4c588ea5b8b791aae2ce5e445fe97 (by decide +kernel))
(b 92
(k 7 7 5 6 5 17 0x3fd668ad1d1d47c485a352e3266a865fcd5050af8ccdc11e68d5d474f60a5fa229b8aba8f49a1aab2b1569ba8a67c8c679e68282db4b80a7a91d15373fd15434cd52505344f32f24695a7a8a9a26792b1d537479454754627b114368651d49414cd454d197a332d (by decide +kernel))
(k 9 8 7 7 6 22 0x454ea3faae52a5a79a6c8289b91a025299e4b53daca331d3fc4b505494ea24679524b31d4af50c57cdc3c9668719f2b2f45125e0226c67c74bf68895a5e52e92cf144af06bb2c9b23cf2a5a5e519fe7510e67a5a2bcff35ca53c9fe2214a2ce027925cff4b4d10c33fcf22a94b1149a8415f2ba4a4a26a9592b4d55e63d1c135bb9e50e5fa9495b3d258ca5e4044563280abcff9b851abcd723290a6a9797ea2a029b3fcaba584572a872acbd404cf4bc8ccad1d889011019ba3e6babd2e1646925c414751fc834d97e63946790eeaf4bcff2ae46b112d5087fde432ec6ba99a96cf465455432324aeb266c1642688ab28cc321497186599564ba1c618f22aa6c67a958709b2acea5e8aa52a0c7fcae222b515294f320cab2dc973452611e7fad2a299a68a0a79588d148491a3e86a42794b5430b468855d1e227fcae3aa915e48d2f0cf3fa0caee1d574dc5154aaf3c8a122a5e88ad654bc395e289e622202cf149b195e86aae8a90b4b067d8e22808b25595f239092e5665a4b5232463a835c94c34765b112c5526893d48cd726caf12d1e59e579624ba1a91c84cd82a446b9e6499466597eba8a12c51d1255894261a6f058c8abb3c9b25a4b55d439a2d70cf7f9ae43a6a21d3621ca55895683035d3679516469ba5a59887514ff509d54b10d54af2aea92389aead087b4a4635d7a8e97e5885ea1aa132c9b35d3d3c91d4f4fa568a3c8e929188823ab13cdc53d515916052d6694b54d4704db0c83a5995434ac1d646b49e643a8a56a45570574791a499465b99a2cd693cd36474cd52cf34890d4451d48d3552852d2d0e6b9579b9e60289 (by decide +kernel)))))))
(b 81
(k 9 9 6 6 7 23 0x4dc2be6e37a3a5f97a62a756933d21080d2d5355d393cd3a90c652d13748d5e8ec451519a8ea8e4845133e024b4cf48caf40622c30f555a0a90942276025fa464e55a42a2a1eac524c614f4c34651112396a023da9a9d082a031da3c84bf2151557b4448d0d454f3465428289d9ca42558a3abcf568ac41a28c9e65a3450a808c34047b26c8d3cc872fcff4553a1192fd231f53b01435052c59a892528ea229c8f286a024459e4ba469088e9eb2d829fe080a22ab2f52d1e94aa2a1a90c8c68c54bf22b053fd5e48d9a4552158a44455a2b92ae50a329e95e43a42a1891c052d41452e3f3906d62e0291a0a62e733761892cdd754bd574654324a44cd44de32f3063d2d578fa5e918c308135c950d465239b882c948120cd12ad233c8d14392f390639ad8925d2f9ca1a829e6917a815ea4ce54286a46c37f835b0cbf25ccd3fd72c110ea39365247541542629965690248830523625297ace4b1294cd3fcad245555164a03db07294965a4e5825293991922f546515688ff30497a470518660a8a7fc94d190896a7a286a4cb5ea8cb450d4963a12292c747524a3458a9b82a60a92a11a283234975ae22a9 (by decide +kernel))
(b 96
(k 9 8 8 6 6 24 0xab0c7559aed108d638a15246b479aec320217f2535d1f7aa2a8289535d3d2027a9e5052ac82a3d8658a6c0aea12ad12309066792e8297e5b96222a869e65b524ab14b59d294ad8692c64618ac9eac30de933727292c14972fd8e8711a35e0a0eac34a8754397e4d962af020c83593d479464c92fc7b4a962558d12acc317e874453a254558c2f5464d7478f5235051e635d012ad1a2ac872dcf2c32c5366d1364184399e26d2a4162a40b0eb286c84828a3a3e075a59ae72ab3cca1415ea8a888adcc924a9e92a4f60a2ae0211a36a6a4ac054915f119b993594358658a441ea9eaaf015752145511688339e655a6c359568f0f53ccab35cdcb72bd8611ec33d4bf1e4c94550d48a943689b434a11ac36a1ccf25e9aa2a9eca586cd17e6b88f2accf09e4b4915a6b27a8da876192e66ae42bd866886735c7588a42869231d51a5f9226492eff16e33a4231c6d285213d87355855bd5a2619fe0a16ba0254accc3079aa5866b16c44a1a8099e4e9a27994a73068bd692ba906368c21baacff4382849d6386e3394ac316c6b1ec832ad1e4b848a333d4146d484352345a4ce5f91e398b72a50d2fc64a328a952c316cab1ba246b97e439ac21d12ff192598d78691e438e29094a5597e7fac4974d9bc4788f2c54a2352a668ab488ab35d154453a10e479225bbd5213ccaf112529564895e8d20c55ac536223197f8f31561056b29515434ff3458e8755d232927b18e10e57434f34493a9b2bc0af95c049d619a3211664d956831363d906559eab59a2915092e2acb72bc7501874b80d7652909567aa329ca1a7f99a244cdb8c95921eac93452b3cd7e7d (by decide +kernel))
(b 75
(k 0 1 0 0 0 0 0x0 (by decide +kernel))
(b 72
(k 8 8 7 6 5 18 0x1425fb062ac8cbd1ec679e64997e809ead12e44860282a5a2fd72a28d18aabc18ac35ad4249973110d130d425f85fc058e1f62a6799a82a74798809a323414f32fc8a9a50d8e9ea22282ce5452e52117268c555eab22a17e80cdd1f4155e66ac44d956344c34455e668fe6296212b11314d14e92934596c90ab4762282a7294926378ab15e8898a6796e55c8d155ad8633c91c75a225236b0c7f5e4d1314b1649eaa9086b0e226880ab88ca586688de7acb5526681e59a559a32380880d8ccd2fd052e5113e86190e5f8de3e99ea1344f513d52e52cd4153a34592891373cd864199e1e6af3f8e616268abcf33d9113451e20239b2c792a47b438bf17e6f2a4830f396a02d10cec349850d2596b448751430d5f011a32155831caf5f92191c055d2c4cf252f54553aa5 (by decide +kernel))
(b 84
(k 9 8 6 6 5 24 0x2245d4543b98e67e1c8151c8aa8a9ca8e59c8c22a868e72d47c77415865b99e3d8fe4785b9ec339a31533c87c387b0ea68a1431d363ba248123c7f91a8496820b1d96a2ad14368688888c7490aaec3a387ac153944519222c31868ec96561a3474f52d4ac3d5a2619d646ab186a39a230cd119f870c321cd1c3a92a182dac5658668a8e0aeacb0cf52e4cd3154230d5620b2f59d4725a68c65e616ec37f9af4b04a4c596b44cd2c5eaa284b5a24099a58bd5452751286888b0ccd414b935d660da3fbd4223255e50557d14d7918d1528c38a85731549434af1fdff370f65e92a4651e558b1334bd43926415114e85b1fcab448892aca50a15b91e3f8ae3b93a56b2cc568a0c3cc83968b49b646ab8c323c48cb6d11fcb9508d119acf1423591e2c88256aeb231a2830f56899a6d224b332a308db458281ff213a9e66b97ac38685092121e1a6bb0e2a30d02187593fcb9344a518761a4b292ac3fd5b455ae228d15e5694b7aa228e9568c8af1cc932ad2d618d12c461111949a28d274618c395a6eab918c34a4ff35c1e6c350d2990a3258c344abd54ac90a521cd796a2a13a4993748e4a65a84d18c8791576190f054564219aa3c86d66491533cb723d2b3d47b1864ae0a7a8f691a84455869596e1b8c3439363d99eab1ea66a427f8d76190e8d324b635cf50a3b449b829fe8c9ae186c74aa5e30d9b2d19a0c79cb45257a94a869e431dea5724a52b249d1128c99e33cd11b9264ea1ce610662d346d294c92cc6899a909864d90e2cf21a299305338909af2d19cf5274a98964ea7a9b14a8aa429321d2313a49996509361b90eab3f896c351932563225232948f454325364699e5b90ec3409054e521324a543515345626f (by decide +kernel))
(b 78
(k 8 9 6 6 4 17 0x94d754514b91ce4bd55d21063cae465eaaec312330afe8e99eb5880d14abce54952d4d4b52192c64919ae7aa5a67b4421caf8ca460deaba8b294659a2cccf9c97e2be423d5a2b10c72fe4218f297aaba66a951502caae3a809fe5688ec54aca3a55b0ccf509622accf348cf43863a84d14a5211a250b07234048ca52a52cd5f110e6658c388a5aae855a531141461cbc1fe4a80a4268b2e46c9061c4487405425f9a25dccf5290164855a565eb0cbf404d7918b3404bf324de4655d345232fcc93e830b0cd72fe9a23aa18a880accbf414c9294bd2dc415363990ec34559a89 (by decide +kernel))
(k 9 10 8 7 6 22 0x4452a97a9657b1c88b25494143d4c535caf639269ea32d1434612e450879448c758d5720d264099e588b6968da16691923a29feaf55d631b42c4f28933cfa15e3ac040b380942794da24cf119809375994a930af508da8724a9ea3a91a05865cb343d8b341a3a66ac6166cd1ecd11b4af4a87955880b446695eb34d857986b3345262c4c52027d33cab1b5190cd2bcc52fe028899e49b0cb93454a3fccf2acb9061996969e44b52ac72368e7fa5ed191c84068d1e42af33542068abd4275438c718ea1434b9478cd4d8af335254453718e6d49861b346d2e51223a90996b19fe9eabc5798e55a332558c541127945586565a2808d1325ea18e909e490a2aa1a7a86a0b4719249bfc8a92a9ecdd012e4405a286a0aa2a3ea6ac55f3908e9e46d0f32d186933254582868aacad2ccc9295ea1ec87809053ccc94b5210f36321c44a0c80a5a64a4239a4c4396e59a2b2907748ccf2946d205153ca423990ec3669bc19ed11a267a46408ea444d19097ac32c4f217e0969b184772fc8d24d3764b0cb12e59a1fea12c5210dcc32e490b44559e68e8da6b986689eaa5578d10c961a1a5e962534d157a02799c880962828dac92e4a1534bf48c448c961972cd344fa2c4ad2e4cd30cc71a2929ae63a3ca524c8d222948af68972a18a835ecf433fc45523080a6d9a8aa434b3fd4363cbc4be0a5fa5280a1c346434710166a2b37079649a20f2c93455e5ca0339d19471925f9a2c733c578c961972cd456d60d7475a264c14f54042fe0264a5a324bf21d0561b34de7f1ea408ea628ab48490a0a59a2a8cabccd294cf5097235c64a02a520a4aa7244992930f222a832fd266198a648cb5092d4a9194a4c952abda285 (by decide +kernel))))))))))))
(b 131
(b 163
(k 9 10 6 6 5 23 0x18694a5aa28d1485634b4d6af29e7e99a315ea8b34c7f24262992669a69943430cce3f96655a1acf1113f98686962b523a7a929645213d68b411222ac9fa7af268c04629a28c962252f5265355799a53cc54a5fa69a1a3356a1fb453d6820ab2a4d13152990a5b118aaa73720288a82111406c69b5aaa668cbc7aa9a6099a5a87aca53d506eab7a324d5293d4cd344b5a29fa8a8b54551158cfd4045bb24cfa1823d8643926d3978c934d976b0b293e8cc86264bd161ea2c55ec9ade8ca2a7ec844765a9496643a6b435599618161c854354cfd58d2f334b54566e07acbec68eb2d134d8c32bcb51fccd34d410d19499e8e9a65a99b2d91e6c1ac8357962bb8fe5148093ec34d85cc85190c390a32808af454b14e9834f14590af323335299b911246c34349ba4658acc589a7492dcc94b469ca45a9e659b2cd1978c3344a2a53374554f1113d54d9b9e68a8d34554f978b5264f5325593fa5a48d3794a6ccbd1ad77b088b0da6056b4ccd458f6c30a561a4c192b74ea6c2b48726c9323a7ac8d8668a6e6706296180b1a88c7577564f5455371a6936185563a7aa6f7b44d7568abe422b311524c1324474f54dcf390b2aa4a2ad13365a169b0c44c92c2af555135a8d34dc34e03952036b5544de02af13d2d24280b44b5a289ea3a50aea56ac5551fa80a53454b6832b061b4d4124e52b2a3a5a93e8a9fa26d915cd5544c894443f6524e9828896aab20c2d63aa2a4c88cd480bcc498d68f19a44626ac8d37a93ec934656a18caac2c35ad4567a335722a6896eb398abc89b98a80a2a9ea6a96c4579579fa25f2124295a034134dea668aad14f5b58a0aacb726a95b3cc5346274b (by decide +kernel))
(b 161
(k 8 8 6 6 5 21 0x90bcd2f2de89889b1ca9456ea11540682f33f4b554d454dd5e405154e9296099e406961212fdeaa2a2667ca51518e5aa2b1196aac968a5b3c7999a7f44d66115445228eb3d7e2522adbd2f44c45501a5a827aa2668a52559fc4f4392e4f85adbd5e086afed6a5dbd014dd6e16a5ba278b3d4fd314cf2fcaf0fd444d1405632fe82a2dad268b03252155dacf34b6de1a2ab679267b19a969ea5f880c85454b5654451549cac2d5822dcab0af58a2a899eaa79823fc8557a082cd7279a9b21a5844d6aa7a5f114a65b3d (by decide +kernel))
(b 73
(k 8 8 5 6 5 26 0x136abe2d6b0af1cc97266022ad36449a21a75f0619e6d34dc63cbe02949295fde4fa31cbd2dcbf25d411eab122a5aae4526be9d252a9344afaad421eb219e92947469c54ab478a4c05922bf21aaa5a15f94ac697b4cbf26ed120299243253252d62896b4cbf292aaa8296c76222228099c4f12cb90ed2d2acbf6784053daf89ec056a4493f1d5153723af3456af2b0b54b4f52a4672bcfd95a9e8aa3313080b1c6727cf333c972be567b056b0cf32ac8a901504f5314e644ae4b114a25e738eaab119584f529909ea489fa5b9632b2cc4ad725b98687465522e495c754f080cae3afd4351925e0e67d2865711256b15a8d3033e227eb0d526884bc756a439632b3592b578b53f515466268b (by decide +kernel))
(b 63
(k 9 9 7 5 6 23 0x7ea23234bc4dd233c8cab4a2a66c9426c8f80880a1b234bc8fa4ad44be3a7aab2668acb35454451d2bd359292353c979e56a0f32f8aa842ae02588de868f2a48406471d4dccf33419b234be0256a4a165428ad256a405254454f08d80879c0511434bf315155899a793ea442469793a37d64b5668cd3f4b54569e8ea228925e2be9e23b495a92f246791234bccf669566295f4f25ea791d2ad713cad6024762212366a9f592d5494751144a2c6298e5fa3a69891a5e2474f8ec855745602992468ea5a579e69292314f486471d889eaa91234d99624acda5aae88b2444501a2aaf29091bf54580a2a4065f4102fd16318df014349f2a4c966dac659165490e7ea6e88a2a57b441014f64259d3ca7a834b4dc4d52155b256329f2d132c54a64622d4f9788096664a52689532f4381334f91a5ecb33ca9166b519e8b3253e116b1afc972cd1d27cc9b5ae4558cfa5a5313 (by decide +kernel))
(b 158
(k 8 8 6 5 5 17 0x65a56a5a5b23067adf2191923c0ada0cd80a452192ad616391a572140682f51a6293012e56a58834d417ac84cd95a32a9a2b1d016323afd25575564311080cdd9a8c9fa30d4196a2b59222bc937246af99e66a32b10a5c8e22a94864a4456a18b113f4b5a9955b5d14889622c5eaa08cf80aa627caaa02f5202b91017aa5c79c34c5444afa58919e7839bad74f14b53cb190a826094155c2d59e62a825bd2c8b30c67d3d5388a2a7ec4c96830e22cb4ad4f4068a405fa096d3d4954d0155596cda2695c450d3f56a1112e569a2b4ed60c365c56832f (by decide +kernel))
(k 9 9 7 7 5 20 0x514f554c96a8a3d64a18b5533ccd3f6a679ca5011eaa5d9cb54756300c78ede646a5c85114a6928aa5a474f5555110a180a23631a7574552d51480a4688d2c1a779345554b5258ea8ab514b5ae0292a2296cd59e23b011acfd4452919e8096b572bf154b49aa234b25345cbcac62d499097264b46449629282de62d5642f54352554eb27e848d87aac854b2aa12b61ca6aea5a6b5958cfd446025aa2a2bf115e5ab4d523a2cdc54c5755dea8e92380a2b4113543642a4a320cb33eb31d30c5599656a9b6f2faa4adaaad2d415a5258097b4554b9bd3c1ea6697e871dc6327d9625ca7a3b153d52931c24acd31e0288a52674b43d60294a7536454449625fa5a949526992b63a6cc512e4f90e7aa52cb14190dac80a2b6952cd61665f96e86952cb31cd313e5b97e65cac699972924288895a94b12cda65a859aaaf54359a242cd0a12cd9a9aafd114741bad42fe42929664ca8a19aa7c8525c6a36024451d4ad255350d4062a28b6b534cb4b6528b678197015ae92a0c851552c516aa22b21406969196a86a3a0dd4b3d59652d6b95aa6cf22a505154748f25c9f314c9b5a6e91aa696a966bcbcbc9492997aaea9a9e8c9fa3452f8aade3469713 (by decide +kernel)))))))
(b 149
(b 163
(b 171
(k 8 8 6 5 5 20 0x4154b30d3d334a69a6449a26baee67a0aaa852c84d119e69c1469c0430da711ccac22a62a8cc7423b294f51158519699a20c15ca7a88ca4136c16bb44a98285896f4d414a95851964d64909ae0bd6694a4ec057147521619a2f5080b0cc14d69a304d1274991a245a229b828fd47632105c3a32cec75896456d2da8d2eb956488cc74d75ad95c9e9c13ab731c9f829ea16f05325215949f62882ca65e88890aba6098ec5345194554a20b153355d5348288cc162a52a4288dad2634d21284ab34499324d758c4c41632113694144860ad169d55585194563a34d1f5854b465a71a290d3515ac820a8b34d9ed3a2b1d22280a3e6894a2b992a5a328ad65721831948460956699aeb189ad490a02475054490546480a32c367846602c33454a23268922cf17767c05555a8c589a2b45 (by decide +kernel))
(b 162
(k 8 8 6 6 5 22 0x1053f44851dbbb4c8cad2ae9fa8eb0c5360a4eb468c9fa19f2127523464fd2258eaeb4462a4249a6e3f50520a948574f263c14f54a5a2b12b48ca0a9097cf391abc232d14a55e6693a69868c65faac98b1523215f1931d614a5a2ae98aaa858c6521315936b09198f055ad7713d374b4afbcb32c4992a6a2a1a64e99ca934491ad2698cb3cc69bf4f5bcac5158cd3c8e9fa173613448a9a294bf52d8cbec5793a698da5499222aaf33cc728467add624489d3248c9e6c732caf0cd8c952b190a7ab5162aca5a90a5f41232a0a7aa50285865c916fb20cb132e3a949e6a0a6e2c44dab4cb27da6454cf314a125267adc4ea8269ac48ca2a61a3e5063a9797564ab58e19a90a6a79c654f11668a6aa5c55375055e066c75f652d3ac74dc68aea7eacab5a9e9babc8fd054a2331d3cccd11f7994a5096eaf3ed6b01 (by decide +kernel))
(b 127
(k 7 8 5 6 3 16 0x1192326093e578fd52a74534f541642aea825ca4c3f4f52851db4a3260ac42bc50a964288982c50c327521a69195dcd731cc147d6262a274b11108cb44c3af9072116d5d1e6b54985496a61d7c8345ae6a590547996cf (by decide +kernel))
(b 137
(k 7 8 7 5 5 17 0xaec14fd50434e4220b29aeac4063dd4af5054245d760ad12ba63b5c142cf304b90cfa49aea0b46ba90aaab50fd58b241af058ac640b550b453d22cd755541829fa444fd1834147d2c1a65bda642a58c7ae91e9a854c14c794b1434e42f5283a7 (by decide +kernel))
(b 167
(k 8 9 6 5 6 22 0xab2f43cd42932252f11d509a297ad4cd34c19cf3a4a9a20b19345f66baa47d99a46512c109da4a32b4abc68890d25354b4fb88ab4414cda4a6a96a42b912182a5b4319a18f2334d612bc7b2ac8ead4cb5ae4279a829aa328881ed8ebdd756b4bcd37d95d504fba1c040a58eaad8e5c9ae1214b4f679c8c90a9445a02acb3269a5b155783398e6b95e8eac2bdc8425aab1d6429797a82c4552484639726ba9b054d51160b14808829431d3364269a5e79a6a20b21404fb15d59335353ccb909ed78a9ea09f9099c4f35cd131c1dd9679abc35cf5a69e6acc6541918fd16a978ce449fa5cd74bd07b24d5e4f90e339165c9fa9ac562226eaf31cd74448cb4d4a35caf314c73d48b444ab60ac4152568f67a962658df213ec830f8761a721bd880b4cfb0f6ab3052322266cb519232f51a696ded8ecf (by decide +kernel))
(b 165
(k 7 8 5 5 4 19 0x4599f4d82c64f50c1ba99e4a59aa09757a8242b4b22c33d6534d585153ecb55060359242cca524869aba846515619af295b55e116b1a087ab1c5360237658414f58ca434d5d5235bddc121a6aeeaed6652b2ad27ea0aa0b3291ac2b6a6a8acbc4de5a94aab11 (by decide +kernel))
(b 87
(k 8 8 7 5 5 19 0xd122c93504fd0cd284954a49f3596e16935e0a88a031549848d42a19ae8296aaac853a0cb90a7a2dcc74f556419ed8a574ab4649322a101b09fb5d91a3299504b50ae4fa2cb758891c84d3574b15554d464559a68ca2b2952c7413b1132543296ba44586304c368af6242d1a68c122c30e4669c451950d0147430d1d34d69aea334d9491db0d64889faa694a4aa828ca426194dac99b2d2467ea0af52da4465a5a55d8acdc415192e4f54dd61446b287 (by decide +kernel))
(k 9 9 7 7 6 20 0x116b516a68bf4c3444c71266296a678c74444db05635d274574fd624f3404c759463ca64247eda8cbd48089b30e4213e674a5778a890b0d9e4552127d19324b15dd4a03cbf4d758d744da521aeb1a0a2a67c852f0ab24e42698d74e99e9916e5693a699f6670ab24cb748e42c363882a4680d744156267a6416f4dae8a25e972399a667bec1374d22e02a0932828b140642c915d4851f2dc69af4aea7490a9602c34659a2c29183db153d31d1544469b3d863449f33cd758532a0c85521af8734cc7534828cf88a3e6499aa08cf8085b9969b35d635d19e808a15baaaa19ae65827adcc734ccb50cd758c8433cb188a0248d4335d052855590a329d5ac7435d1dbd972b491d304d35945ecf369a6e8c9564698266ad2f519f11618a6ad2cf2c5015a8b1a09890c17a99a6797a58dd4b529490866ca45ed8666c8d8e79b22b4a0a9bb327ad354313790cbc5c95641abe69868c8d852e467405998eaeeb4a0b11ae8406d260922fb334aead2628639a6fb3158f27622c3464829f69922208fa4d756963a7a8cac2b58ad64525a24f48e9ae41b3e227e9236486b9530544a3266826cc768972d72a4c14f4cd1192e59ef509131eda30c8f32d9e8cc44fdd3a6e0f535da2c71ea8ea0a638cea910548622aeae448552c908b6bb058a3d6832d (by decide +kernel)))))))))
(b 171
(b 203
(k 9 8 6 7 5 25 0x4a57d405354448e91d465494d51117d9f696bc9aa3a94c541dd871324c47511b495664a328fab2aaa729ad8c5e652b2afab6a229a87aab3395251db4882b05114762a456278b2228acdc8a99e7aa269ca7ab1915485734e53dac8cf88833d6d82c5569445014e51d8c9294f5110acce53d475864bac76944da645501a79294568a2c4cd9a9936b23aa7a221a29092ecf19ed32c461a3b11294fd548cf60ab2898142cf90983054dd9a1a6c353c5725dea808cf34d6a186cf61cf53353734d9609b8e9724598660c15593d5134dd6e64cbca4a724853951652a7a3a069b0d270597a229aa7a022ccb2aed65bde5895cec68f831ccd67daeeaa2c145740433cde2a64e9c5160a80a229ca6aac915a78d3454b7978cf1e69b2df4e22a67c15694d511b1a260b5927054459e972ddaf93009705aca3a34e22c3222d767a6a34c4f4c94d63aaca7369498cb34ccf97a6f9b067c16729ea228989eb3d864063a222c19a93d475357985bca5019788ca8a9ec153515cfd4452f4de2b8f (by decide +kernel))
(b 136
(k 6 12 4 5 4 14 0x4be0aafa3b1534c35e5255a953d44c8eaaaa184f56a5b92661c15ae35cc78a87127696414ad2f501464c331d1d55445b5c832ae9ecf (by decide +kernel))
(b 154
(k 6 7 5 5 4 16 0x4051924c80ad47a9faaaa2a66a5e8ed74454795dd433d6027ea3aaad3c273018c98e5aaaa979fa8ead220319b292966a7a8adac25280b3e3325 (by decide +kernel))
(b 181
(k 7 7 6 8 5 20 0x19ec30c3549a31534c16ea990b355d19a455ae68ac4c923a4763e5f91a8abf56923a9099e47632beae6b4a2b012c6334669ed5d8a9a605ba4d6382c54bf314d37ead260ae494bd41eacf82ab2b69633911f7e9ea3d67292a028acbc0c7276929cc162b13101415158caaa0cd94c1480a52929a254c651567d14698f54152f4540c14bc560ab920a8cb34d767aab4f242485294751f61a266ba033d (by decide +kernel))
(b 199
(k 7 7 6 7 6 16 0x68add2982a3279c54d316e69d343da6cab44c1a2b78a92e62a7ad709b9ae6692268c151d8a9a63daeec325219e0255a9430d3d82a029491d45449ce469a0b3d4a5e623a80a323dddcf34f5294b89c9a29ea524999b056b85a9827a99b054042d51d4a4a93360a80ddd6ecf (by decide +kernel))
(k 9 8 7 7 6 22 0x90bd5294750145463956476323ccd72dd2f64b44448f66b8c94048f5f44b415156388c93e7326cc91ed7f5dd6ec3121465fa1928cd25129c91d8086b8ee60a6d62b51493cd398fa269486997e9b9e6cd4e6026b9014153d15262a7aaaa0b7b4dd933d8688bf5d587051722dccdb1a26aca52bacbcf32ac3465e2b97279ad45b9ae63a9a97a8a9ec75778a93d35cd153c6bc554d4ba4c90a2a5f9054072a92a9e535258c8d13d4c7264c1455692428aaa539464d72329ca9a7aa3d6537890a5292c1461a3a5c95647a4a2e65e58b4c7a9a28ea0258b1c619724b89625d4f496e25e9024f91ea9101afa5e7aa3e908f6418a1414f52c4ee63b34484c74e48f3360ab527a8ea5f6904fbcd865c99a4569292abf191394844f516b532ccd4660ad7ac8476be79c8430ebe259e6a78de4199c34642c712f3ce43390c3afc644bd729735c3398e9ca4aa2a7a4b95f4e63297c052608b6b92666972334b91eccb5498e35d822e4a92d557054056ecf186809ea9e9195151d334d3bbb268a9012acd35aaaa11d4a642d311f97a5252632b1c059e2c689ad3492c54553d434dd3d1456197e798398cec320d4f18cf36682fe3a735a92e4599e5cc055549a947994d0c182adc9d13caca3a82b1d861575f3cd6a294d311fa6a2b052acf314347d6e529a647d434553d798964f50547d155d4d361c75264a5154e43d60a80a3b2547da323e8aa9a80a3268a738b4f494a3a16a8b31e028a9394560a4081ee0abba335949b0c8a9827aa72b2aaa415014764a4b678c32dd4b27c19b592dccb82b3c25292b360a9ea4c58a2a5ba4a7ac65376b88aa7a80c744760a69b3c65c7c485018ead65f9b (by decide +kernel)))))))
(b 155
(k 8 7 7 5 5 22 0x223154a50130d594b488d2d453d54d3fc35e464565e4b9fea29e696ad4908a7c562264a828c9ea45652a913d4a562809eaa6a5acd22a949e6a59fe4048a91eb48c51be1c9488f33447218f66299caf6195651497c553d554c52bcab4a57e12180bcd931872f1f6c54b563639ac8084859a4b93a689529c9a72f8a9153cc4b58d8e579156b86bc562222ab93d4d73cd8a3d806780972793465e69aee9aa226b98f1561831c97809eb2f50461c454a455054951944652445637fa4c405eaa2a7ab1829527018ca2224e9e828c35152f186a2a526b8a835c8c91a2b254bc8ca4d9a1865595f152c4c74a58248dff97 (by decide +kernel))
(b 167
(k 9 9 6 7 5 23 0x1425c9a231d6291e5c31cb990a32559e69312363ad64151d34497a4a6a97863c152f344979cbf44654b25c9b2fd4163945506ee6694157a465154152d631235154b57a5f772b8c725d2f5047b23290a2aa549879a463bb1c875ad2f24cc134f2e23a23ad38a8673cd1552b1c972bc5752352d8f831236392e97e5c15e7d798ff170105c9eb05406f222f16485a67f880a8450952080a84cec30ecff3cebe932b449a5c7b07d82a029aaad8ecf0509ad8e5fa4649850b1e3a25d7231d9652d5d4e4c10c32ad8e1f8fb8b8083d997790932ad427fb1d9e22b23465412e4875947d44cff58c4463a02a09fe0b5b6ac2b4ae5452d3653d501202c767d0c44490a5ac726467a5a9a8ca6b55044515404609ed724eb3cd34b98602860b15b5afec325ca550ccd080aad4b2b49721d233de0d8e24c9748f0e11152d9e9709b6196b64c3462aa9334a52b49748cf6c7203870ff2e1ec8b26d2f334932e4d30fd62fb1053ed0122a80d0d9e9197e578b93d4f633d961a72f32d23c39fe1454be0282a5b1d3d48aa02918753e93265c8480c947ace4c144497c4c49bfd8ec515222ccb2a4f54b99a26cf352c9f2bc8b2d4971e6cfb3c618c331caf82a967eabe79e0c30ccfaead296b2eaf9fa79c753506f79a2261a4c415860939cc14b127cafaf92e6599b6b02e516658f69767d0e2ad7 (by decide +kernel))
(b 161
(k 8 8 7 6 6 19 0x9731c11f5b952d1a4ab294a0263c54fd25264a3e9699e12e63b3cb76088fa528eb45255491665bd43251f16f4122e0245501324c12fd3d202959089e4754594996cd0c77d87db1cb766982a08f3096a8293639971d7e92133c33d5679c7d2f32deaa50cf5b9fa6584759e49a0224cfd43ddd6a7a845956cf60894a829cad2608cf2d4cb908975598b053f552b90cd1ee4296a2a04a62b1d4bade0a18f1d14d454cdb586e20a68ddd0ea5adcc12eef38fabcae992a0a5b1116e6491102856a8b1ec91829329495297334933d59e639214a5393451533cafade3ed723e16ab484156b2dbba7a63b3e220d14f59f113f5259c992ff (by decide +kernel))
(b 151
(k 9 9 6 6 6 22 0x31cc31832150482a42934d51d0f5a6982aca2244697290cd4851d515424b9ea31d5a5c8a2c74cd30cc15ac043f5a6689827a8c726cc147e021a68744cf394ac44a63a899ea459a2929f661b1490a3a2429320c8b304f580a22080c74f590a4d13444f3948202c9284d64c89668a4c9d52c9b48d1161a943d5a73d29a92863d2c9380a5231e72898c72feb288a7b1505ac74f54b99a4558e48d1512e63c063ecb09e4f97e809212d5012a511304fb4b869bd4a533448ec6c31ea5892e3456a52a026b19a8a9ea80a4d1363b3c22da233d824e96a7d9fe25264b34c13149e27290d7d294447aa3aa2c04c510e94a94536bf152bec12c6cf6387aa5d150c5a6aab633ef0eb70f52784cb4ccb48d1d4b8c132497272a927a9cad54161d6e506268a8cf1ac6999691a828096a7da5c3360a4e8c14a4a94944f7aab261add87446979709ec765207d93e926992e25305a2ddc44e0aac99a7a9628fb1d354053d678cf47c3f6527aa3f49504b123ec54d50111f5bcf5822dc88a747aa6ac72531d3347a9fea099a8ec85015154a12982d162b6b (by decide +kernel))
(b 127
(k 8 7 7 5 4 18 0xc31ae8b22282952d111190e5c82a22b49065aa6a5e6eaa6ce417ea5a2d6e3cc7b2a5453d4a49eb5d5cda358d6b4b90563987770c735e9666a42529728ea6aa48cf2974535d2d82a8204ab1cc53d8763b912b727ccf23d8619e97798f55349d4d539063b2cb7469625cd2d371f3066794d33cb519f3968a3aa08b588815f055b9ae8e96aa0a42d14b63f3d11f33e929c83460a7ad255215257d25392d57250a6a0d15496abab4647b3e220d14860b4da096222321022e22b723d9e8e96229b498fc14bf50430c8fa6c66c693 (by decide +kernel))
(b 143
(k 8 9 5 6 5 22 0xcd10533591a6af75d0c71a305aed6404aca58e7ad36b33923b3d065d6e63c8e3211d5664667861e46790af5b98e33b0ed182d84fd57e929e8cf57e425dcc72c6736307aadd868a94ab19fa659293f4cb414919fa5799eb7cbb0e30ec766d2c2dd8611958c3d2e57ba4d64fd5b575afa7a7a8829f67ed7e5287033d6a61c15965b8ce2bf494b5215dd552434d1239cbd4fd4d85bd7d265853d8eb5c2ddea1ea80c756d4e52102c4f54d986b782b04a5afd044e4f56396a7ea2a66a5a8ea820b191b1d7735c87336c69ecd45054d82a027a89d2d4ab35d41184f58ea6a4062a15d5060b59908325ea6bd367222a449f661956334d7b09924bd2408aadcc382b4519296929ec7539b1dac908c1a09fa6896a4da2a13268b5cb524280b2ccf4b986f3 (by decide +kernel))
(k 9 9 7 6 7 22 0x1365e99a54ad630c9f5aa2257b5c870c382a6a94a22a0b1c919868aa7a7d96a2528aadccb52c8b58d1119ad721c65cd52dbb8cd2d49d2bc4059a5a95e88adc871ea97cb95d52cd73d40cd91c06baa59ea62abd6958c3d51d80ac28898b354b58e18e57d34a5446821054e9367a98a4fa8288a4257b5cab21c2baa58265279a0a629153d51d9aa5aa0a22c735e0c19b018e81215bc75928ca73293cd3d3da6a9690e82854822d524ed24af4f5fa50a0296adc8cbccac99a8e91d235594e52da4b1c82c44a4a7aab8a890ca53d057c05e6214a15baaa4849d58cc54552d4d6ee27ab73cf2e09eaf3d9295351563c74d74b879c85354652d08cc84bfa4a7a809a3154448752a4c2dca5445263584556a9360d3622b494e54132d292dc24d6b32e929aa83116b9155044d98e509f635c059a505394f5fa454d743812701a4a82c755866cf535504a504c9f71da4a7a6b9a3154e4fd5c8505fb834f4914149327a7ead6928d66698f211fa9d2944867aa9305eab118645a220566322051e90a3b054ba2d6a6692627b11465964e53d2c52154822ccb1edae69ac6d1a5d010dd7fbb9632baa5e2c19b053069288a037769d39126a59ea65b5d6e3d501243291eab6ac691ce52d1e666a5a5298b151ea96ac71d12d7aa2a8e99b354458ecf096d25414f5ae5f9a6126306ee62a82b727b3e578415aec304a56f058a9ea88aaa93c3a964546b24c4b69269aeacf52f2f13 (by decide +kernel))))))))))
(b 161
(b 155
(k 7 9 5 6 5 16 0x5a44be2ac9aee80aa694a727f9054051555e820b13260acb2ad293ccd768c7ca6982163214e52d53529344f50ad59a9b0d24266a1a949571531597472528092923f4d09ac06428fb0453602688485a2f594a95e68a88a9eb214a4d13168f6f20a53521cd8bf4168ab196693096db5632c5014945b68f156ba5e66a1afb (by decide +kernel))
(b 125
(k 7 8 6 6 5 18 0x2e5532909cc44a967aee64a0a8ae1cd13342ac2ae8e5b9933994b0422ab74984e56f294d68e8b04e52329609623f8a3a3ac9b3d7788a740d78ab467264bf418f295256e439ae33cb7446a72d096b3e224599260a7b4f11d0b9244a12c59f113256a948679972951d4f4f4474fd94acb452c4c954867c4d82a099a808bbb3e972f (by decide +kernel))
(k 9 9 6 7 5 24 0xfd11d3cda29296a9ea1aab454cd3049084b572a9534ff35da223a90b44cd35cb35a8b355d322ad2d608d78a9459ec140d7909ec196d7bfacc912e48982a1a7f8ab7a89531cb52252d2c6722ad8266b24a2aae43aaa90b2666c042dcd74055731d398e99a90a1a7f8d71eb7522b2d0cb6b90e6392eaf202cd3fd6612d5763a7ab450132521a695d4b4f54854a18eab4a4cd60d0407b3456bafb5d574f4ff8295619f05434ab4e56b3f6528087a9ae829735f3349f3fd934b129495a29c932454cf49966a2894c554d3e8de25222ac6b02baca4fd4d51147c305115196601dae8ec7088b3d1f62d8f2d4148892547d4555d11829114151f1bd8b9682be0ad15aadca09214a67a9a9254d494c152d9cb164f8b156929aaa1d5611f8298e9ab3c569ae2189e2d8d65ad7c12d68ca4b32654f088ce4d768a9f6567ddc88bfe9615f94a2a5b99eab5f975264b53152d2bc15eab94a8e7ea0b4d0bf1ed565b95ec13fc2ad454b55e09b1658886a59fea5649051291ae0ac13fc18f1d969fed111d55a0aa905baacc767b26a3c44222c72bc7b55886c94e8933fcc5166253155752d486beaba227fadc6b1826293a6695e5196a415ae7f93e22b4113934653052d56f4745c4c04559a6f3fa1c8288aa424e98b0521f0eb727e8e485114559e4b85abfc8fd2496aca82882ae5598a9621155ad1d8e18ab9475520c78a98b47b4c44f511d8a96eaca8a588975498e869ea8fc8447d1582b02a6aaa5fa5a7a94acd0f568a4a5f98e39a832919b0124248ad22e4ff2c56ac96587a9fe64c7cf333c32cb5415152e50e3d51f31d9f87202445212ce8a9496e66a4a7adde961475dcbf2d50e8ea02b333c4b99a5a97e67d9c5710e89889c162a80add272f (by decide +kernel))))
(b 137
(b 69
(k 9 8 6 5 6 24 0x30cfd10561b4496a0aa92fc252652b6d6c5b4cfb1ae35cd37ea1a5a8c33fd1934cfda58d34d97e305f65586896aa69f6346968cd1d6e890c982966698a59fe4cd1c6b90b167da4aa78d33f8304cd06d66a7a9ca1b4b829ea336ba689f7479485cb4cc15583eaac243294746696a20b29a5d5c67a3adca33b8254668696b475797e222d33fe6a2d4fb62cc90fb1f74728c9631ca4a39dcbf9789b4bc7dcf41fcf6978ceb32fca32bc5495e5aadd0eb128e19cfb4451e2acee4f87f5f882a52969f7156b89cb054d1a64f95b152c4bf43860a428ea32669ea325627ea2a5ad1d6e9d23a111a3b4cbf414d728e829ae7e833ca6229ad2cb32bd862eed362d6728cb32fe5e324d1435156ac3f3ed5610d94a3a2bd4b24494a5e1b2cc9d82a42649874762c435bb1412997adcbf35c3e2bade5595f2ccbf21cc52bc0a382c5557af8ded704c9ee8e9795cab01528d8ac16529796a252892cd565faded61f62d8de5194a3ba9a3f97f292d71693 (by decide +kernel))
(b 151
(k 8 9 7 6 6 20 0x21cb72c54d22a58a3e56b45111624fa945a9a688a9f411a6c12fc616826886696254d049149486932c134c5994a5fb0e52c9222609294154d64a7423f495b90ea0815a8eade8a670dd0d5065269982648a916a4f4343716a609468fadcd353e724a539222ad3453a61d6213941946c16282cd9f879e8478971124c9f2dc8333425311325526696ab31a269d341a6cf88a9467c34a0a1a4f86196ecf9c8aec10b74193e49952c52c427d8219f397e9625158334e2216b11bba768e2d4a347c6993a8fd540992b4a1ba8e2936794a4451e33d3e669115188715d6686d1cfefb (by decide +kernel))
(b 167
(k 7 9 6 7 6 16 0x33c19e88c8458a2b35a3867c44af30cab5dd054385762919b79ec33d159a96209333a9a59c7419e9d8ec5672fb25a9290543dec1ff398a8ef4b0d34451d3d5414550d314f62231d7da0b3d090b06ff24d1133aee558ef57 (by decide +kernel))
(b 171
(k 8 9 6 6 5 15 0x20b1f19a829ae2e98269a22868f54145d434c72dd5616f0530d4d4450da58d14568a1a654a2aab30c935d42dcd7a3c142dd0d1f68e6490d58af6aa986c1a0ca43d4b169a3282a1a3692621b2947d11111a3b4c9d2d5193f56651d1f2ac9d8a9470b1559fe5a9a71f344a5bd482b14bba327fa3e7aa6c21a997fded83391194151d5a70e23e8ac15824144a52582aaac1a0941466ea4a57e1fa829ec948b130505a696692d2d7b69a233d (by decide +kernel))
(b 77
(k 8 8 5 5 5 21 0x3fe97394144896ac92a460ae4fb3f482a5a4e582d11927ea94060addf6379326998729a3ade929fa8fa3a4e5a3154448fa528894d455752bc3ee2b47446a6931f607d15ed13ecb5a3a4ab72acff34e9649b061a28fd2c6f3eea65fac40cd31cce69d1df6bd946c9834ccd2be534731d1e7f0ff9ca0a9aaf69485b9574b598829fa3eb24f5344b54f4a3a3e7e9a27a96241529c2b269120d820cec99a241b051d534f5182829867a9671f4491152c8f19cb764d3d2cd4d5294b4748cc162a9d (by decide +kernel))
(b 163
(k 9 10 6 8 6 26 0xcf314af0c4c95bd193d92923311475553f68a8fdac3fcd60f530513291d53d334af594ff3f4f68f81831144ca51f479465bd2c1ecc59094b94a3f5d2427e8679faa10ccc159c3d91e57a6b4b69a3339069cf6429aa3b150f70d0a31474b16d152ccc3325820b63390d41542c12a4559268f22ad31fc52d156096652926a3275125854bc882759e429723a992b492311a28d30b4aa49d88d174e1565994258992c1a687ea84cd9a95d5163e46433cc530b1ca30a9476237553494867c4542b3b4c69a2a911268cb245899294a6a88a7418ed73261a828c3274ab455225cb051f9cbec5a4b952c2cd266b90f051a6f5948a9294c1272fd2c565909214e5054542e4a1b5bf458c76322724899a449ecc14643f47c48467949ff4b64a64484c98e89a956a59828f296a312150a76223ed1f484af34c932ad620a32763b392ad6e232869125ca8dfeb50b5b36a591315828455f6579fea5bf6724154b2acb73ed1d4a5753d67a1f667b1f1d52cf54e84668b292d52141622253115282f5130510594a428acf5393fd82d12d690919416729aa1a0ba9cabd875cd49434c39487eb45f64a52169828a519e6d663a7269ca42528cdad9a9095669bd463946b4a2a5ac341267bb5abd6616e518834e4998aca4b54f42dcb3184999496a9cc15693d4fd46535055c3499949fe8c9ea7ea6ab1608f5304b53fcd34647f3ec90a3afd528c14d53d3462341 (by decide +kernel))
(k 8 7 7 6 5 21 0x7b23cc92dc47bed7b10594dad153f4d7016f5f54d4d6b9572d689928c8514674398ec935c7a9ae86a82a312d649226ba0a67ad2bbadc5bc5459d9e8f95647c7aa2abbb1c43434cd2bd6eb79463d52d5154aad096add9e3fa9a648c93eccf8fce6524542d48c96acf4147f519a739315fe0c3829fe1a2cf3fd214a482a52c3060b3d03255187fc156e7db5e7a139bbcb4d35a55f4944e59e33c4659e872cd466496e2debf295053d8886b9192fcb57fa4aa39a9190cf2e96e284de0b767c150d264ab5892d3d54b294d430e5a5aa7a9a8b6ff0c79cd047f0619565bca6ceafc451f4b (by decide +kernel))))))))
(b 151
(b 181
(k 9 9 7 6 6 22 0x11f1667aa3e7923e9d335152228aa4ad357c4464a9c9fa4962a8f88ac85117f869c85ea32d152d49f34d9a34cb523e7f9a7570c1a4a2b772dd7223ecf4545cad5a23fd7758c8fce535514d3a3d2c0f5829a74767a2a92915494f55690daf8b932cb32d54720eaa22aa934d8a2e4b151d1d3fd1588905444b94349f2d5391669a98a88d1c92c54415253151588a258211167c152530d1d455a28b0556ba8ea2d2530cc13fe222926991e7f9066198a21c9730d97114951d82a3f3d0c322c9320d6d3f4cb2e59e31d4b5143d5639961d11495663d461acd9a8a9824344b95a8b32c7aa65154951d24da7290b36391e5691665aeea3a9e089acc95494859a13e5995a5b60c9957d4f5cc043d511494a5a9252dea8b32eaa436c61116788730e929aa2ca531c33cc128c5ca6aa299cf5ab98f4b8085ca0b11524d33fccb9e90132c486024ca4a8e996cd31cc1948971dcb720259b34a334d26bf2025496a8f901c39012a6d2bb98e629a621cc718f695dd4a30ab34b843aa4d31a6a525cd1274b4b1c25cb93d4cd1dcbf4598e6591432d4b53948cd202bbb0c9720cb72754f3fcd31013fcf52770682a528b60905554599a61eab33396e60ca42d56660a9e182854d6aaa3c0726c9053e1a94b02a2d1d3958e42b4a4a9ea2218663d3cd13f545334b10c39ca4a9eb4d058a864bd63e167113357708bc197b154a51f3d6024f5154951f555fe45443acc41566b724b292fc973d57734d274119e11da2d1d0d47cb716ab3618fd404a2c450d47f162531d101aaa8e92d14554c3a2d2c7ec7eee4051f5759a608182c32ce8e6713ca3295012fd35584b152d7725c80c74d33369efb (by decide +kernel))
(b 125
(k 9 7 7 7 8 23 0x13991c74c35bd9c8724d37129326ce9b9868eb4c4de0219f1d5353d4dda269901648cf4b53734d4d4989ca6d62b504458a58add01919374f4618ae43dccb16991d0d332587390c9535833fd152d16e6790ed10b74dac56b47136589928887edd50d5752d34d112c56b530a3b3c51622c0a7a92a1a9bca54147c876996a5888fa23754954154e02445a2a51013f4fe339a20d17eaaa399364cd1cc934c974f5294147eac5018ea7433e22444d1b6a725292208767c45a619d7aa0a4a19e4b58aa4c451fac88887b472dd3963c6519ebd34c27acf25e2258992910ee4ba6c969a2a519f0d8e93929487139a4aab115a541088a927ed148b67ad286a3a52ca428f1167a527508767a6e8f9fcb08811d49f44b1572a920233e2227b0402dd17992763b01a2a5acd0fd4450da3afaa4a4a2234747c7f9b96e494ce4059a4b8fd414cf334b925c9ba8e5b880ddc7f5cc468b4b0cf4f63a64861aa45718cbf24c97294c10549a3692e5493049d5dd61a392e4767a9ab3e2216b1d30c9d5b60251d9aa085cb3d014d49b19e68a9a64c74d39c8972e4d330565404cd588304c3bbad23fc06974f (by decide +kernel))
(b 205
(k 9 8 7 6 5 24 0x8ec0459eb210590a7367a488a9a74112d371dcc72deae2d53a4951d80a7a31ea63fd4d5650148d1d3255365864c056d242f548cd352480a5a485fe4e98269ad417258bd4ff4d99690a0a8aa0341a5c7d5d26e659a62c51d34d153fd3222e729ea2223b0122535535054448b4f4404cd44a425554b2cd3b8757432e42a498e3c9a61969ec8e3a7fac56a0f558c85012427fa02994441eab190a23052f683470cb8fa964351f0b15994669a02a6a4af54550f2923e338ea5198e79858c7d01a59251e4a34b59619747458cb4453a47c2d68e8fb2cfd4b67a6288eb2e52080a6e3f234148b16eff4962a404f53049d3cc632a4b92c680b2cb65fb4415d735b94725d3e319237983d4fe5bdcd5325e6e31529404cd3b88a9667a9fd1f438b757c7f1018a98259abe873cd7723e47d235dcc55b9e6f5a5e5c80a0a5c982aea524c880a5325575ea1b84ec8d2d4149694a599329293aa928cf56585f15d2d28cf51a358d2590a228ad2d16cf0669bc7f4dd3d599a62527e96e8ec85398a87aaae92a1ad3529a21a2529a7294558e8885b98e31c9dacada7ab3463c7569808b52dc8ac44d131dfe16b014a49d414d33d5113fd7e93202a5a5a62a2a92858bd5153fc68a73754b49d0c921ccd40512909827f8fe4eb1c80a427f91d649a2cb3ce3e24b014451547c82a46a99eacb6788ac051f1bd114a5278b (by decide +kernel))
(b 148
(k 9 7 6 6 5 22 0xd11bcb71e4c308acb5a2a9324d3202aea0a889ea8ac9461b3c1fa7ab250d454916699621c7732d52111435668a96d8e295154dda647521444a9415156892d34c86952639a280a3ec5996a50a334cf5bdacd154c8335113d5935f245154dc4ead28ab2d8b21a8aa22a94164a9b066b0cfe5b9a21673757c8955c77294b751c8ab449733d967ea2c908c92fcd319d4a5b91282966b48508cea52ccb7584cf1216799233ca323cb7528d33258a5f8c9404bd33cbf59d670e3d72a47e4a30cc5276ba8a84561aa29fa829eacd58882b0d251eaa95a5156892515dbbd24c52dd474548096e36a7259ad28ad66224554533c50acd0147c67a3e88a2aa2a5b5d25ad15cd2c52dfa62cbb9a6b3244a58f996928a3ace421a7775352605c9a2892c5ea65a031fa2ad28ad047ea7a92867a453d4062204db2602c322ccf4b5256697e68a2ac1 (by decide +kernel))
(b 158
(k 7 7 5 6 4 18 0x3443462b4f1a2f51a288b0c888c148d727ac044064682c74186bf2d4b98aa3acd22a19f114550d5ca4a48d6915557435494163a345019c88ec45fe4553247523405625048a99e6198a418b55549d8e91b11549ea08360d757fa3b15315236983491315555456692d5063ecb (by decide +kernel))
(b 160
(k 8 8 6 6 5 21 0x5ec7aa970d0f5468ee5c896ab99a5ba4a16b0d244c71fd25635ab0dca54db24cb4141a6a6a7260c3525514f579ac47a94a9355423e3fbce1a92ac626d262c2a93058615a4889b498ad5896e60c35455c8b398e21ccb55d4bb1a3e60c359b1507fa2b0d4451222af348d6226c8b6691522acb65e9e58c3c94a5cac6427e886d2d354146090d6494ab17aaaa20a549328896aab9a63d4cd0f591a2cd365a6ab1a486f4b4fd31cb74351530d27470f552d2332e3e7e8fd4962a20af5454fd20cf36097ed117548c2d62a88a477b4d9631fd2351e9659cb755d9615ab58f94724cfd1362dd1665979565850c4451b49f61c933cc554947c1068947d43756691522a88c34a7ab5755b48aa8b1f0cb18c45a1cb7234bd8ab3572335eb01 (by decide +kernel))
(b 69
(k 8 9 9 6 5 18 0x455493d4c518a4b9a666915829057aaa425d9e5b8679874724b1525d52698b94388752854cddff110898a87ab3cc54344558a7999eb919ea29eaa921aff908b0adb154950d8891130d4fa4d2c29eb930e2260b1616aae9466197e69c84972de1a92a6c4354933da622b0d5a952928d328e8aad448d96a5aa62251d8214b0d2e4ad53cfd45493494cf669052fca17aac448d960f5526aab1c85114e4b51867ab2d47678a39229cb2cc3304fd2fd8b24d255fd1d8a8a91472a642f562b447aa1a436967996e11d65c8cfd3d56249b242d4fed58d607f5acdcac9a262d1d2316a51a464b99221b4f2b532628fe1acae59ae42fcb330d82f5a584bc8cf30f3a28333ce9e56a1ab918c5a68e44b0c4550d5ca1cb765852d92c320cb732c0cba395de63b8c61fd0eafad41fd86599ea5c8ca5ba2a8d2fc9316a8aa8e91b3d9b01 (by decide +kernel))
(b 163
(k 8 8 5 6 5 18 0x1fa60a234911d86accc721acd1a6f523ed11822f515334934dd455a93ab710d3466ec32924e5215149d9b9e70118a3160a6993a7a8679fcb7335721365a8ef053d4b75884159e52aaa96a6eb5314c734d1588869c150d1ccb33d42b9863b8a94f90e7a9fd922d2264c32dcf333e429c9eb23808cf28c3fe6e80c54c32dda2554c530d01456aecb162444444c586d654533d862c4cf5c890b0cc52c4c97a858992919822c572aa8a30ec83678c33d58b21444ea16ab1274a5554cf668aca84fd334c95e5114d5453147e99a1fb2143511bca6ab58089920ccb444c515a548c75a9827568886a0a589b483334573156f4b (by decide +kernel))
(b 73
(k 6 8 6 5 4 15 0x14b014b53944488a02a2ab31521a8ab34242b92dd532c33931e6ebf9e610ed38690d66a3a1dc8731cd12dd538f890e1cd12757953c28b63af97aa49327a94aa6cde037b (by decide +kernel))
(b 104
(k 8 9 6 6 7 18 0x15558d395d4cb4b46196eb195a5297265c7d1d23a0ad6497ec7294476463fad2b530536485454e51f495371d4c92b43aad6970119623ab5305391fd2523e5a9722d51d47c05364c85ac04f5528a4aa646a4aa5ac2aca6d0532d4213682b62d1a4a7ec7d115490148cbf244a520cf34148299680c7546892465099e5f99647dea4051133e3a0c3aba3a489970133cb55283d58e9b32dfe9d20a202a326ccb2a5ea7f972b120258d1d488b95693296a4a2b51d548b931cc320d1d4b673150c3519e6639fec5 (by decide +kernel))
(b 76
(k 8 8 6 6 6 17 0x47ca12e535524cf4754f3d48a9fe8f8cf454b68691f18a3a86559d8cf35c9633cc62b3c653d55264d2c9b0ff19e9148cc7a5af6a694b3f537799154355a8eac48689a4ea2a5898a6788fa2ac31eacb26cb121b4f90a3a30cc52755d32d923fc7f82ce40f3235a853cc35f96a52a8c832cd230b54dc892cc7f3d5236196ccb31e9606ec11fc670febf2cc2fcc36096a2d4ef57474cb31c17e61b04ce3f98e874d847eaf591971d2e4f56488f9929199663d2d3b01 (by decide +kernel))
(k 9 8 6 7 5 19 0x1394748aa1aa493a629fe2925990ec38f91f5a91f33d392d5113fcb609d7a8c390a0a8aababda4b1f3358344536c123e678b0a3ec319e5b1fea299aa796a67b2c9b0ad3f49b6199a9d474f590860ccf26ec69cc551d88aa488862d3d5d49490c7d497f8a914a609fb1f33d9a47deab10cb33e2a22b3723e870cf225525f9465b07f30488a42678aa6c3bb2cb761843c351111fa59a6cf21a8fa256a58ae426ccb5896662972a290d3f49d314cb2c672c922231c669e6462d2599ac5719a242cd61a928898ebf1872325c21cc7286b25686090672368a7966c1a48c19ae6e3f8525435953ca31fd122b22599e795959ab51862c67930421d9e66e1c971964b94679d3d6a59865d3e46b9a582474950a3a36b5665c7c672fc7f11f60d8666a3a31c516be5c8c7439628ec7c7f3ccf21ad82b517a16ac34752315ccbc1b2f4f12313ecd4763e3f87fb494b2971523f4511dc18ff69448d3254d827cc72cd866b3d41d4cd3c91d435111d6f23348f9e4f51fd1d928c13352319b1d0ce3fc869e19a63c94e64292e30c6396e599e6793047f0f31d5aa6c5292e8eb2d9232c919965b98ebdb0c21cad8f8fe47e3ab522a5096245642a696648d1534c9432cc3a797e475235ae0c297394958666852e3e5ed654f53491b35378ab0688a3a8914b61a3a6586196e4b8a55ed4b06a6ccbabb253b01 (by decide +kernel)))))))))))))
(b 181
(k 8 8 6 6 6 23 0x574cd414d14854b3ecc10598f2579066889d65bfe8e14d476beb990660a1a55d1ece4851d2db5923a599eb4764aea3f499434d1196b5324464d1448fe90992b393b4da5a0252d6d4755555c895dc9d306527dce447596499e651a524e82a546ab9a26191aff3cd295b51d8c8a5bfcf30ff32daeb147447596d15a8b721aa6c66422c694c14f3609567d82d632aabfd29474fb668414f358d868e99b574e6b27acf42d4af5754b8a99a92a023034d7a8acacd4d4564218ea6bd55925d5f52cff4567223aa92d4a518e649e68923b0186835d2cb54946bc14832ac4e5eaf34a482a7a949e655ac4fb60d04558d794a3a0b1a6d5d55465216499a11580c75f60af8ac04f53348abcd213068335 (by decide +kernel))
(b 167
(b 155
(k 9 8 6 7 5 22 0xa120a7a9af213ccd11f4a5535354e4b31e682aaea6a4a6b9eb3d0c224a72bc95228d66ab94755d3990a5a68829682a9644571b4b92c49d05cd4305a38c6c794a91c84d17ea6b15082acac498655c8cff2ce8e9eae69caae9aa4ac5232908fa6b9ea62a9a9c9669aa5ac924682a426ba7a3067ed8d694852d061c1487b1ad296a2c54dc4d14962a454b91869eaa4fd2468a8c352ad28b31d8a167473fd2d31d77466722ca7e93a9f55414721294872d5729aa3296ad26b93a4553d61d1d77b7c445bdae9caa649aae564acaad3955d2180e2c535795a68a575453d4d1908529a27aa1a7f9fb21629471fc304ce4398ec3186ab1213368ec197e133051f5534453e4455661a4acb24c445398299a51d8269e4e2a22b194945e62a2accb30e4292a33115a54d9e84669a305155b4b146622c4a8347496de5152545602abdec7ea3240539414ff55d3d8895679ab34b1472f2b4a971588a92a6a6a11165d8d693f4cd28c80d7432e2262d144467ac19fa66a7646fb (by decide +kernel))
(k 9 11 7 6 5 23 0xa931d2122a1ae3c97e63a9715052d2daec116ab98099a7aa5a1166b8d7a6a97019084c82d59e5e942cb26f0e8694b63c05fa1fb831fcd70ab3fb1cb564880a3b1533edf350534cf8aa43016b9fa4546bc86ce54ade96a0a080bf515b3a5a976882323b9ad464f8fe5790592b5c97486973d5140af26d2e1635d484b94b5ae61cb154cf54531d96c5c44b48c37e932435564443f5971d0de4fd8c33602889a290946c705ac04d1a594a908fe8890d61d633072ed70cd80a3a909476f8a90d4443f45c9467ec0696b491d35d633f622529a232cb32aedf150ab88a1a9ec8463d156341062b3e422e51d30c256448d2a5553162222b21475053d4b15e4c5a69e62c5158c9115991110ca565ca6e65536b85c9ea699564cc84f3454c94465ab085597b1146445632b4aea79a7a7aa424cac4b1ad26b947014b6834719e629225485597a6ba0a6097267a2a4dd1e22668575aea332d1d58c3d99c132c333e8e4bbf451ade3fd3488d167a0d71fa3cc56ba45c066a20231ede6b9728ca5a6891616f8e9ae61c4519548c735d82a68d725ec71551682fb (by decide +kernel)))
(b 69
(b 155
(k 9 8 8 7 6 25 0x82b0e416f32321cb35343ce430d20b394d4ff232485199181fc6566a694d436733d1eb2907aac3474a64251d355a9296897e59a4b4b2ac7f8ff3068e55a53110f579a7255abf8b0a296f5c5492954d55e32cb306823f557ae859d97472b5a292a521fe94b2cb32fd8b2b622186aed2cd14952365cb362cbf2dc970cb82a4a7e906b8abe445a651b17450c18295f5365ad71965a98686abe32d3292a6acd4a51209b2b596ff20a91a6a4ca82abae42b5feb79ae48e8e5f96334d871112557a5ad125a92a46439052d487534fd62e8a6b8ff48d4d50aa4505fa61aae92b35293f9254d52355c5441642888792fcf594a4a9e972444f5484cb69844592798f2509a63d60aa6b0d52485297e92160888a954d3f505304f348da229490a72a6a4a9ed2c976b8869e6a6a724e5eac3152d7304fdc5852d566591b1120ad7305298ab1486a32a6923273197a879d2dae8aa223d54758c86a234b4558a14d495e688d2d0d48c26d82952fca3455125882f2a6b5d0d4a4f55752534c9779a2a88d2cd6316699af593d54d28d153f834de6afa6b1945521a286b60c16721495e6a6d2d155159b011926b9ea68ada69a327e86596721324fd62a8a0f591e2c8758cd70c92cde74b514699ea91a531980880c854531557534fd528bf588b12955753449646a5a9b01668bbb2d4b305fe1fec1514b1574a91477fabe91a8afd2ad354a5018a891e55252029cd6428d2d4962aafbfe229d19a0cd5b997232232db1911a595694bec93 (by decide +kernel))
(k 9 9 6 7 7 25 0xa9618c33ccfe478663d99207d3d23cad3789eb0c9b414c94f8799729b698b5514d33d5191366199c0d358d74b94d8b56185ab0cf5234a14761a1ecbe136b130c79255327f2ba9f16ad12b890a7a04a32c326cd30cf9e81ad868ecf522b6a0a589a6b527461a8cee1865ad155955430ccd9e919ac9829cb0fa359c30e7a8cbd49c99b2d2b23b946b6c36962cc835591d3345c8ae5a9563ba3cc126d7f1eca34a5f60cdb19663c88a5719a8ea7c2ae2286a527f514799fa1e6cd1e5115d51d1dc9f5a9f655835a6cc32ada63352a2cd469cc041b94a7a85a99a54b22518eea2a22949eacb3ed36b1a086499a7f23c77054d6567659474b34cab2384a4cd163494e596559fc3fadea59567d9deee404c52c431566219ecd10c9284f64d9a24a963670cc649ac1f466af9863f98a3aa7cc1a22afa9a9698a2d51e9c8f53ccb1456cf4b14b0c362a350520c3aad596772ad5f47115a584da8261d2dea1b9f62441129b7dabaa0a5290c0428a489fa90b073d0c9a59972941536b120a58992245f69d33d9a0b1a0b34fb30ccf518d119acf3d57730c61a74a3d0448becb15488cac4cf3248a8b1504cf4f4ab1ce8e64c749d30c66a3a6791d7d956a0a4a9cc056a32cab0f5515256497260a022ad019cb1432e8e2d59acd9727a94753682c5865a97453d652466728eac55eb702459e64b2c9cd2d415bbfc8099e09ec063b8333d9632e325fa88d7d6743501a59f697 (by decide +kernel)))
(b 163
(b 125
(k 9 8 8 7 7 23 0x96860d76c25ab5cfd58d1d17928d7545496a2ab50c596aa5ae8e8c3183635d56957529b09117ecf41a260b148ea8d3d26c9d23b5d41622b0d54acb3aba82cab5b1adad7ae85a9a2488cf635d4c1576c23049d94a5b4905eb13692d4fd8ab342c71d549fa66888d8e928685ebf5a31568e97b151827ea1a689565c97ab1aea5a94d047ea5251a0a4ea7b190cf48cc196a2a9e99ab0c7c2c3012520f26089e30ccbb0acb638aa1ad791a3eac8454a36ba7b1196cdc30e528299aa0d2c464202cd2d4d13cda529275370c7306535d91a3e1014653761ca6964deee18266a028e8b5688e63fa3e69c56c647523414cd4de5b4d146a599b350b68a6dcd7b4555f4b6cf1d21d3d7ea829a8acb0d1908c9631db1a0a96b1d754f4d7067b5d1d9e8b14653d7ea0aa909ea0b1d1eaea20a79638ae96a034920213d6157d2904f5bd8c5bd65aec118e7ea0abaa7a20247b1c4f2647f2a5ae9d080d8dae51a3a4e901ba93dc78a35c8fd4746b2b8d7638b727c6b26ca35654d13abaac648c7562b59188a8acc155f5b64630652519faa6a96d747e6e4561b390fd2034d48c4767280d8d051197e97282a1d771a280ac682a469b2cd15584cd5063e9a844505336c7234b66e050a03294d63ea0bf51112388cdd4a0a1214d12e57794c05055056148c5360335336ea0549732d62c45414044eca6aa222c515c16ea91d49188a328fc74cd4067b45 (by decide +kernel))
(b 205
(k 9 9 7 7 6 21 0x32ccd584c14854b1968ec54465739ca7abfe15932dca68cf47aeebfb26b996e3f539475772954d4056b790cb30c93224a57fa3a55ab2609ea11dccbf65a534f532672809575ed5352cc135e52d123a2ea8f3fd15334cba593d0c19ec14ab4e48cc75015a97b454750fc675dc5f21c55a5a61b2c8aa03a368b27870ff474b732d019c89cbfd1d405818a9395ccc1454ff41561bba5a2e72952d0461aa64856355cd49e90d7a9398e94aaa93d7e99a434cd3f4cf9487b15d4852d242f535e52222a93f4f5484cd2de7acb34c18e7a8a35de9665ca602968518ce8ea247f8a94d3d4c94752d2328ebf428653112528ca5b154ea6c1e5ea8a9fa31d7a32d9ea694b1971f28e5247d1964ce5862dc52dae8f8ef875e4416b2b6a9666d7432dae4d8aeb91af1d29a888cb4463b21222a69928fa932d0ae9094611958a2a909467eb2d1f8ece56a0b74d9974d1bcc3564fd4b5111194f69a80a973927a9699626ccb8f85ebd0c3416b3290ce578fd5898a4ebd4cf6885197b014a4f515986a7a68a527ad2c405eb392025e9ea4f91e3b8ae2c652fd0cb28e7a86a32a5c443f5114051251ade8323246a5888a0acb52c19705b0b3535b1882c8c94d2d5d4b6b2282d768c58d5d8ad86ee10e48eb259af668b2f2630b1155886ca52148e7216e7e861c84fd505972352cab31ca54d5ea31d6d28d7b464fd5749cc8c465a30527282ad53529715a68a911c8316d5d28d2d274cd2d42bcb54dac658d3e51aba9689f88e54bd35c9330c19caf4db044ca82afa22a50c52a4b5334a365acdff37 (by decide +kernel))
(b 160
(k 9 9 8 6 5 23 0x9e8ab27c7b186cb91c44fd52d1f08fb2e6e8ea5ad133457972abc349c8305a2954f4cd7aa0a21b3941696ab996246416b2d75144dd82b19a69aa5a88bfd813f49ec744f63a47d4b48ca96b98663946a2b4452cc1b0a7aaba6acd8aa244e54582a221fe82ce6f67985162a69b0626b2cc12acf3908c154cbdbcd35475056063eb48b752d39515193048ca8ab5090a228e956793056a3e8df0d918bac846f31c7d55c8f7a88ca1b153cd355a4ab3d418e4cc6521669398e9ea28d6f237e85498e519565ca3f3752d1d07eabd960ab7ea3a368a2af2e51f2f68a379e66b9ea26d6f235d5a2b10f552ccb599a23d5454e420a91c7eea9b932b334d628a8bbdee3a60ca41aecb3c9751638a9155d4f2cb4a455668b6856a3c9bb19eb6144575a591d31d5632c5a99b4b2dcf3075335961e515889157e96e335e7a30bad64f3735794b3f5194a83eb347e9ea66abc57a64911e64ca3a558ab1dc6b578aa4f96eb558835e968a9e4578f25aacd7951832d1f3d5e4a155459da4669eb6719a7a98797698f59c832dae2a633c74d130ec205eb362b59a59eb2329691a2b398fa6a0cd2ae47635166f010658f7212b56255a022a71591894ac501243111fc44a3abaa527a8f558c8dfaab8cb5d4d3304ab3d54b8fa948aa22bb95622ab790946948405e69ca1b15294b72bc5b98e43b0a579ea52aae3e93 (by decide +kernel))
(b 155
(k 9 8 8 6 7 20 0x4850119657d8c40646909966293a79a96f5335351972924c23cf332d3569aad15121629124356129af507ac860262a1af3a5923bd92310d94a434b32c2b2519ecbd2456d94a32af1214a6028fb067232d298a87abcccb3351f455619a8c718a4398249a035988b0c6b996242b1324b930c9d21a58996a6a5b4b7982c6f265ab296b5e229a891b2d4b21c9f08391add6d56490aba96b360a55ad44853d0ad55b150146622aea5abc88c972aea7a8ac15354456b450835784e98ec5414b1a291135cc730d29415934d82bd63453d43d55e33a74b531d9612147d5691aba80926af30cc513aa5b5d298a88cce5055752945480a527a85e68a49c64f582abca5a328acb69a0ab26ccba29af114054d222b52231552923414ab28d292023160a8a93694a234b60b444e4b33cd6390926a994b32cc93d49d31511618c304f8c9e63fa228920cb1043588fe8fd4c8a8369e986aaa74935a828457c1511659871511588a956330461a2493315a2ff (by decide +kernel))
(b 145
(b 90
(k 8 8 6 6 5 18 0x14b15d585871deb2b2c0433d964fa971113657b446591547ebab4946ab1af1d1ae80b26558ee20267b2cd35363b2104459ecb3454b6bada8ea3e66cb48e99e6b879a5a0a105454fe9698f632bc82c7427a792bd6440561416c669a32acc859620267dd43d2bc9f1dd465650147de739222a5a726199a658306793a97a65cf6020f241b5d9e2029b519398f8cf32d2d47d015593957adc8c93d055cf62a8ca97598095a8e9929684f602d7474c94b6421fa3fa3b395093d4b5a20ef3d31d554654b4b6229d08f2a49d5567abca3f4515d61d151bdaea28d751511a59a635ccd3459655a3a1f54522561614c95753d304575194f63aa5a8b112968a9430147c8cbf672b1 (by decide +kernel))
(b 76
(k 8 9 6 5 5 21 0xd390bd5055652d5351d047deb593c996a9ac28ece49ebf49cb24cd1214e5532f4a36593d66957292024a8f24063a0af5599250a9a4d8ee6b98e7b4b4cf9099a484c74a48f8c86399b594762a11f012a4af274c733ccd0d66697b4b7e84f52180a6cce4049ea5b0d025194e43d26ca52031d51b0c7a8b14d99e1ea6195619a3e96659465c832602c335cb14152d57a2a232c37e90526d01272cb8e9293d542d1 (by decide +kernel))
(k 9 8 6 5 6 23 0x1dd1511c5f1bc7f31cb31015789e3fa923ba328f13d1bc90de552668b92851d324ce2424a8eaa93b9aecb2ce3a9428c87727ccd7ea22129464b92852d35bf51147d2c3d92d066d2d3d1dc953d966909ea6bca596bdadc2a4b7466227aac3450bdd2d215cd1512b0dacada2ad5934d012242a596a59af875e4f59ea5a4668b4d050aab4b484b75b4d732c52d9a2fa425b9973d80952a2a5a3347f1a7018a8f53251931d454b48095264a2aa2a328ebf480a96a2a3265c453a9b101304cb6669617cd79e89d1975f2bc65b3d1d8c91931d4b35c6726d1f23ecb27b5db38af1ea7e98b4b4057b5b9013d43cc86933920265a52bd88aca53d43480d3480a7b39486b24450d4063a15e9ed2d214e6324468a4051151413d7f94a72b39ae6585e8fa96a2abea11fd36a325ab19151468c8ab909227e9873d4b55e485295352d7a9054a4af35c9b1eb1f4641eacb33ca335e7ab154828a8eb2d56af28b29284485fb2d454a5b5cf527a8c9ea6b91135cf518aa53a1eb3d47d1911f9ea529b20a5365250a5a88d2d824f52d3d4f31055767a63a5a7a9e68fa6c90aba969e663a52cba4807a79ac93ab3bf4d74752d3242dd56f514b59d2a51af2a945465ab251a2aa12026b9866295c326cea5a02b115e54a3a48832ece5babcaec78ea469af3d13a8885899f6732e3a6ba03191eaf31ea4db32c8aa61eb1d65d247a8f540536a6a2a8c8f55b55945511a5b0672d1 (by decide +kernel))))
(k 8 10 7 5 5 16 0x31c94a5ac1112a545479a3a7fac6a28f33f6723cd2d3353d514b790aa680ad41424f1fdae52b4423ab530529ae9a233c9b3b89cc7529638689931d3046f294b95b90e57aac679051e682a8a55c651d404c95a9a2474af61cd3bb9051e6bc96e61c64588fa4ca0ac91fa82b3c82a5a25b05465566399252b4501b18aeca5154b6a6cb12d7fa525353d14d969a721584c930f390b7c292133dfa869225c91960ca58625aa691565c142be32ff1ff3925282b25a210ccf1964d8fec33455320c9c8865c99260a5b0d0ff7ea8a5c95e90c15595a8225a64e96664996c32e4d70cba6abc11eb9d3586c128c4d946659ea64b36034b242bca7a67aa735 (by decide +kernel)))))))
(b 125
(k 8 9 6 7 5 21 0x6ba5c7f12e55b3d6f1066badc6b956638e6669874914d54e2a58ccf2021868f2dc57b1aead728c16388b5cfd5d49d5a99b5d9e8cf4f5255dd351ae8a1aecbab2b9d8c186cf28daeb7aea7e99b5d5558230e33a2ad71ae8e8915b4c33f5459eaea808952a4b16093d584c749501455752ceb2415672c572cf9cd7c04eb1cb761973394f4c15ddfa8099a4066a0d1a4cb54523294868c65492529120d3d27e8aaea2a66bf4c949433c912952b0114580cd44963a949228295260d06a6465410a6d7ccf34d0518363d658729a5c7c0c12d647018fa22629a6c1894ddd0547e961232334d2d3f92648d291fc94a475d4e54b4b49354dae2bea498e496b23d9463fa9b014159a2d52d2e4a31e49d34cfd3366a22a8f972a0a6a63d8cd34b4cd4068b37 (by decide +kernel))
(b 160
(b 148
(k 7 7 6 7 5 18 0x48d374e56734482b2d25464fd0c92e59a529a252d392467ea6e9ce2c915b602b491f49879c7e5a9099652ccb4dc91bf5855a4579fb2158bd42c4f324c34cb7664cb6695657b0a48c05058fd15151566190d2a6a6829e71d (by decide +kernel))
(k 9 9 7 8 6 24 0xb6acf4d9cbfd5d4b47990e48dfe244c14a9523054648d729aa6cab474608cdab8cda29572dc7b124ab5152a335723052e334fe125174b71f672c1518ff5146d1247f28d0a1825eb4cb728ccd2e5221e4a53358e8ebd50512d60a3a12d60b5cab4752582b4468b2c079ad646c4d755786a32a2a4a8285692e79604631e6ab294cb52d4d908304abc5bd66a3d5a21a71d1fe8edecaf52cb99cac43450d4669a166ff2def6c184169b53559e69314b8687d334a5d8d0523ecbac658e8a15aff35d4aa1105b19ae58e469c9e692aa5591fe669230cdbda729b2954265a64ab26e9aa46b98c91f48c3363e919e7190cd9094a6ba841ff19524d791d8c35e475951421a4dbfe3ead0ff4ca9679a46b91537fa47252ad620a9659465c9e6abc35053fa3a056ac57d234ff414fdb1a733752e224651f1526991ea996e6399a4163ebaded2d4d4ab474f349849c143fcc3bd95e55997213046bc8d2d4746ba5b1f26f2568c54156f34557b9b8ab3d6464555d474576471f23f75a98b7817ad731e2b595754d3d63e3bc8e960ab8ac7d2322a91a6e6bd4d253d54b9a8a9b4caf3cd3752e8a04aa9af531cb58fa2b232dc934449192a15e91a971f6b926889fa7ad6535079344b78f926b126f4507ad2e3f759cc045cd4b5361a454b14de328887ec8c91c4426f1143596bd932abaa6799fc658446bacb5ee46b1416c62c6da1e691c5426ed791c4555336b24451f3cd2655a3a09bbce4692aae8fac5ea0478aa429b9e447e2a88abcf50d78abf48aa0b6906bc8d192acc3414a58aa3a8faa5754b47aa2a7ea22c168822255c56c73755e033d (by decide +kernel)))
(b 76
(b 128
(k 8 8 7 6 6 22 0x14b574909eb1f06b4955d1fde6a6aa64d523534619625f857b0d464bbd50d2d55737030546599a692c8d3704bb4ca319646ab32dea48c59986ab4d4cb14b91ad4b1156aeaae589665aa4b21ac90e2972357cf34d4b121c7a9a66296256c852214b28cfd919e69aa931f1fc254b128e46bbd355e86927390b0c841832979d2d579b8cb3049199e608c34695b214650d9c89cc8d1f12eab32ea64dc35e6a9bc8d6ab918e588c144858b050e246468ee39986c11d4ae26e9ca96156c3949e6c1359261eb3755cc735cfe34cd1428b131cd7488b116244bd43b9ae6b1fd4635c28cc71fcbd6b9a7235a89b9aec334525529231371471f23646d724cc75792318668aa646646f5435729b4540d791c7d55aeaae8c923a4a431d05ab2d4b6b9a67e8d1574242251fc9167b063d95ebdb5eceb7891bd54b4a5594566f3d (by decide +kernel))
(k 9 8 5 5 6 23 0x6b67a3e9cc8c4863f050d62daba5abfc09f919e69717cbf4953730dea4895eab2460bec35663266a6c2d4fd35d0560ac212e6bc8d9e3f891a7a9a997216287f99f1f49ae44164291891d2d0d10e8932d05314fd24d8620a49a6b192e4cb33d6a92a8490a72558ab7e827ccf19d866bc858a1571f4993d234cf0cb8fc64c14953aa909eda5a52854d416421fe9199b210cd9ea6a9cc648ca1a66a2467a856a47c90bd490c3490b14ab92ac466a9655996828c3294b92149135c973d58a29a96c15262729ad3523244c12b4cd4eb241e6898f98a47d423f926388cd8691926dfa488a1434cb26e4232d0d34cc921c935ec9b495525890d26c91494cb528fd3cc93578cb19ecd24d391969ba1ac35c807f649ee6e63c149133d56294f335d3524ccf11e599564d92657a844e9264499e7119e799929cc95eb292423f49ed5d534b529272669fa65a0ac98fc74416467e88fa42679fb235dcf3a587aa46aea4ab4ca66e246c333d754841871f91bf6721fa90ce5537f833cf390a4aacc8d4d09bbd6467fbf491c144b63f299e93726c932ad0532d254b5298c8aa95f212a665a7b1f8eb4465972a694a48831962609e691c7c9325f0e3fcf348d9a26f39334ad58cf320a47d267e8c73fa6ccb21d8626e9abfeba4864a4149731d71495a29491f558c74e5214d52955e3b15 (by decide +kernel)))
(b 158
(b 104
(k 9 8 7 7 7 21 0x795aa3294c14f51864d97226ec39eacb2fc2c35590a730123a9cac48eb14d724282a4a51a8a88a725fd2c8357867d2c90c756f5153715665ac4659628cc7cff272fd5ac8c26e589ae92a72af033eced7a5a6eaca8ab519f2d91da41aea297296a3e7e9ff235a56a7aa244d93a9688fa475324635e3f4b5792612332d5f455d54612388ce4ad4055648d578ec5413a42947113d646ba82bf1d35e232355cff5aa3ea5115919fa8f849ad5497fa3a40556ac9ea9482bdfefd3d4ab247594a51d9c82bdfefd476434d15f20a415af4b66c4315e62a931f1565f99e6195c5bdbe460ae8952c23f7b91bd5599b847daf19454f541491c869a1575994b0448c9b4a69632cd726c933fc7aad2258fe49aea88a34889453d5965baae724a4f527493315061af112ad6a48e0a1237e9eab4a6f2d20caf20ac529482c552248d254a49bc44d75688ac144b9ae8fade82a8a5bc8e3aa9 (by decide +kernel))
(k 9 8 6 6 6 22 0x5594a3393649a2a43b4c5166e6baaf0122aa2a42222445014e6468fa0aaf58c948e94b32dae15ed72b4bfb392e35e6e1ae5297e8eadf5f34c6bcdd12a2880c6420288d7d4b4ddaea29ff2355d1f0d761c69454331d56f4dd49444a3516468fc8435e471d5c87fa9aaca6a4bc651109ba58a5b5e0269956088d7d3765a96d73febb231fe91ab2a296eb3a3a9cc7c9a94b7fb2a8fa9aa29568ec8562b50fe52cf39b832c5733ebe6b8fe9b9a7234882035d5b9af233cc515e51d47d4d2028ec54cf24679a428ec94f558891c0480d757924ccf5cb348fa02a9911b78f32736da59633d5353cc16a8f93e59936d72dd6f3369655c8cb1ab25252357cab5653b37035d9f01434cd2dd6f91a521eb4b82a2289619230a5c8d058ca92acb5cf54851f01466b6ba3f4b5ee47392227aa9491807d5ba6d6a30b5cbf2ad628a98aaf29735202cd2b32992b04484fd919a6ab891c84c1183292de72233234a4cb6b95a2be0a485222ae3a22a7faa7376ad8324ccf88867adcd712388a533747cf53347ab052124715928416971f1966bac52d07930cd333d4b2c646abc4429659b3cb1919a6aba3e92c856aa9 (by decide +kernel)))
(b 154
(k 8 8 6 5 6 20 0x157213351928c6b1ed5532c32d9aaa947534b40afc7d46ab23c47f16a58fe9b3258e65c8c8a923456026587aa1b2948ccb649615c88082ba9701aeaf28911580a7480c856160cdc24701304cf5fa7215f6bc8d6f21d571232ae028a997375180d765ab32355cc9afa8b01304ff4dd19589574dd9a26eb90ab9b996918668ec0519909014354d1018caab23a5ad42b265c7e0215665ca51daba920c9abc7e72908b133480c34c7314799833755e97250526e2c335e2a80a8b11 (by decide +kernel))
(b 156
(k 9 9 6 6 6 22 0x3fcf348c0b961c466eb3aaed1a3e4dda286e5d2523aac9e62328f92f5f222ac9196b9ea69d2c8ca0ab2ab27a9a6ab4944a8fa5c9a228e3e5aa2a888f54151555b0646cf16a8298648d1f475724d8474cb5ac7d255083ccaba6a471f4151518c8fa46b50ff8fa2b25608679869bc8e22454fe494c74641e6b5a6c34a5bf4cb47592079c8d5732d46a5c7d1544457091d35571237ea5b593054b8fa5452e3f255d5a28920a2971f4148d4dcb50c67e8c525508186af91c7c48d5752cff2863e8a8aefd0a5d363e7f6891f1867aaa47fa46559ead14764223e8a9153fbf4c748858e471f45582345591f4892d51d48d922931588a749ba3e4759223b1f1fd531acf307ac7d11919e74b68a4ac523a7f9fa5651d444ab8aaca47d1d465374564a15f2326d531ff371fd4b15eb931511495a2b10573f4b754d0dbda5a929562331d3fe3e93069ae50d8f8446b2b3535159b89bd64de2856e2464dc8491445924dd1f6094b57d21a291f4990d3d5454564a13a62896aa4af24e9aab99f1f444c1455a28eca432d9e8f891a22ab9b8cb446ae4dc59ccf6b84a946c7619192bd77688d72acaf32cc73f52e14633c3cdb58d2f64a90b5d6b23446961ea3d4b1b2a22bec8e9219f194dc93456a630d1132d21454b554cf3a28c71363b9ae7ea8a7a863c8cb733d7732cf3448b9a96c2d64f53cd2158d831f24c156c335cf65eaaeb69234a48d7a96d8ab469b01 (by decide +kernel))
(b 155
(k 9 8 7 7 5 23 0x19b01454ff4652d09f3fd15aeac68ca229688ae5d1f65d4c19b2979a227a96f4b4847f929456a6465054a59635cb7a5ac7571058fa2280a46415212534b32d9a7fd5494aac197638a91180a974520a908c5c7d0d32cb7a9a8cd24928d3305e6ae98a5ba0a8fd2c496ef7b94844ca51951521094d2d49aca8a6498aa6c14f5202a54e8ac9ea3064b29a9925524cb5156366c2ae0290a8b6f919212ba90aae52a32b4996869eb2951523cb9011566597254a8b234b482972b3252799eab6a8aabac669972a53f92d51521495611fcc57f8969af594055754cff5162251435e0b2320a91a034d55c80d7c80d4c88aad298a8abca5054451511e52a1a80a537b49b0c4860a91852e232d222869faab905446bf6320a96a4b6d5762a49511223593f54b484f38084dc06aa4455611565a9658abb6155c5a64a5ca93114068a162a9bf413b1f27c937f963152ad235169ab528ab1a2a415230fd4d956569e6b122b01079c0505527167aa967fd363e057c85eb234443060279b14832c40a2c8d62b72fd5e61952799829b3fcae1199194a8ac7d963cd1196835e0b153ccf544456515919e7014483fdae57c65213d488a467a95590c04809ae51aa7154e8446c715405ab156af07f9aeaf8aa0279b567b2028aa94fe45431e2a8095f7b11588aacf34981134d485eb2d495574155d404444486023ce0ab4b0eb2c145652d1 (by decide +kernel))
(k 8 8 7 6 5 26 0x3255592986b731d053f46b06394a64d2ccb619a2578c32c57b1847d5c4d112268b242560319555ea3460a7982869a6792282d4d833cd5f48dfb1f232a4a4aae9053fd214942f3197fab2aa9a22c3593260b4d4550d0c132632325a2aea4a82bd696798052d92679eb5facaa65690dbca2ad1aeeb6aaaaea9b613f65288b0caa95ab3a9aa29e618a9291305a4a2257e427eb448a84d244b933d1292a22b2a42b53fe472d (by decide +kernel)))))))))))))))))))
(b 144
(b 149
(b 105
(b 143
(k 8 8 7 6 5 21 0x1eaaca9b0533d294c51504f95e5589f2b4ab1fd5cc53b8a697b0c20acd564912e501ab866c16ba8a83ce0aa392236ae43060a98a2aacd74e628e82901abbcd9f5654b0c1aa9317e99f2f619454c4c93054d15d98992fd565014d92f534f5528972c4c30671ccf525eae79c04a53f6522955eb1a9c98854982649d49951d31124b12bc5f829564bcfd94b1c0aace547ae93e61afa9e952a77ac442b53e379965c95e20a9f2ac6f33e8e618cf2ad8e3b87e95f053cd552956353a22b5066a52a7314ada9655a5e0b41 (by decide +kernel))
(b 152
(k 8 7 5 6 6 23 0x1331d594f90dc3259a4e9166392e7c9829191d52cf950a9c7e932aea72b520a7e93491afaae8f33e5471698e9f2a152c79b2eaeb9066b060aa398e7ea3af523ab2a0ea5a8eab16aa49520cd53e5c4c9f36b654ab2a60e4063a2b6b2d5d7b5f4993e5072854b20e8ecb5495557252b3ca785c956aa9fa679f34f82a0e25a659eb05a5ad628ab098f4756d521867c9974d9c8c9aeb14284f962c4c274cd2a60b190acac6a5d241431d3f54ba4acabea653980832d9b05142ae96a1365aa4e0b494654b5c98254c543189a3cd2332d6bb2b3a7e85f336ae0fd5542182a3a5c98252a46839e6cd2a68e89832d9abe9376b65ca544d5d3f62a04ba4ccb5c94a8b44d8a678474f36690e632ae91bf52f50ac40c391bd4b55351d32c931237aa9a969965aa3aa983a2aaea273d (by decide +kernel))
(b 136
(k 8 8 6 6 5 21 0x898c27c897b0eee6352da3ab6cf033e3ac3a4a9692c542b2abd1d863296a44df2829eaadaa497051c9ead8c24bbd59f5d08ea862a20e82a3ac33d55264915474f5315724ba4c186f567a2b392267e9ea8e92d476b74102ad638ad263a7a86960867d2d1d414c35c883d2e264894b309927c8a3a97073d48d13a678ba3691aaa924f954818ab92a5ea83d252e19e7ebd51345672a0a9c2a55652d86bbabeb0a4a2a430cd63e95764f32a3bd51d538a730c7ace4a947497574b5678a98acf429cb555a5e9ba825499e48d7b5dd8756ca9296fd4e62682ac428e9dc3a96ab9262489e8ba3695acebd4c353a2aae94b25dfb29 (by decide +kernel))
(b 137
(k 7 7 5 6 5 15 0x1f26730eaf41c41cf97aa9a8aa3acf1077a9f21792e646f567a5a8aa3b3d14d7cd5c83d049caaeaea3a29d5241d0e6384969a7e94ab29eaf931d235081d48335b0cab21c619572531d5e96b14464b9a38de43a729eac4629426699e0cf6199ca10fd2318a5697307474c7048d4ea961b35eb29 (by decide +kernel))
(b 98
(k 8 8 6 5 4 20 0x67a5c8b10760a02a7ad66789e20a8e9d4a12972921cf931d4e5ad2356bd47aa3a53942af0f5475564999eb5a9406167c06bac30ab24d232bd495060a50905514f95054d30e960a783c8d0132d3755d775ac8724ccf19d2eb90476aa96a8a9eb0d6b194cb7a99e20e2828b168ba57c746d06da4b0cf91237a9869d15e48ab52d82aa43e5ea29d415c9865244a552f53e414e4bd763a468fa25dfab920ec35de0b2f17280956b29223a88d3d4ad679f215a67bd53a57a527e88b60ce42027ca92a16199612ea11163c9f254a4ccf5c87cdad234143f41d4b32d5f15067c15454558665a5f25 (by decide +kernel))
(b 148
(k 8 7 6 5 5 22 0x31cc120a839824ae4c475452e5ea7caa4405493f4a5595275d2ba7ece45c92acd186588e2439565cabe4ab0e4b94a91abc5246fabb26c69fa97d2c3f69257c553d066d5d4b1566b67805f5749b3c495495e4c99265829c996695e2fae4c73249525e9199e475052e2b44a9c4cb2a5626085ad726b164cb30d237c8539266798e23996f5049b0ccb31ccf29d525892ead5060f5528e41d7532d57a49e6918cd0afdec5d645692659e4b8cf25d4f1d3052380a5e7c9ea9ca8a0c754bd6aaa5a82a1 (by decide +kernel))
(k 9 9 6 7 6 22 0x7920e82d254524cf928a8ca3b6b04c9737d82a8e415254659a7eaba8e86b3f43d10748d4957b34935751dc59f429a793f68ea48475864f90f495159a49abaa10f5ae9233e74e26b32b0984192c38e9f27aab2b2a4a919fa43a9649abb3712382a9e7ca6e49ce48e923a78f353aee10e6b29979304f95dd6556d3751519ab8b92fc4e9f4a14c94983a5c235236196b1e4d6525234e88ea46635392327c872acf37ea8a7c94a1025151da3a8443a0a919ac404f9509524ca4a2855a46a743e58679a9683a3a54a9d5e2859605aa84970129eb58a13cd1dc3ac654b3447565509527cb0ca50ce8395ace952af499233cd593e41e661d263a7ca4c79a469ba9e35ad6af4bcad23a3ccfa83812e9330caba4c74335e68ec054550882d1d4f41c79d2d5e7ce2c14387a3a6e83ebc97b2d731509566a5a7a9563c8a9ae8a9254795c83cc04b541ca98ea2a528a6be54f4b52f296f525ea49728a9e4aea9f230a3d5ccd1349741d15516031d29542cf014f4966a3a8b30d7224c475488e8b2b9254ad488a992893638934e8a730d821f2cd142a92d51d2b60f550cf24ccb4560aa087e99683a86460fb0179863ac866aba4ac043368f552a4fd1f5150b529cfd1345aa6c991f602a18e854d1c79a3a359560f8c2b1c54970771ac9925e028c94ea2c8c8ea9ea2d555e528a119ea4d3c828cfabae6a4a9c7d2941e655a467dc5c54142633f602a4c1c41d153e9424bab2aa99e9950572b10a5952c12e5ea66a3a3d59e56a2a0306f3237aa9c933254d504ad476aa58a033d (by decide +kernel))))))))
(b 137
(k 6 8 5 5 4 16 0xc32acf32c4bf4755d0c32deaa35abe4e8b66b9fa589ea96b3435cfd7ca73150b129d9b4b0ff67a524a622918f37e82768e83982a18a98a155a3a7298a3a8898afd3d52d42eaec7 (by decide +kernel))
(b 90
(k 9 8 6 6 6 22 0xcf2fd2d56d3d3f4cb58c9b03fd62a135cad1d5165f81e685a3a439ac9950c04856194b0f34590e3c9224cc05434550b6588ea2c808d721d43a5aae41a3acb1ac8a90e30a0e5bb0d3a23a7fa841e48741ca950b0c23aabb0cc1509a3012dd9e4747fd2d4e1223c93b0108524701b1c2c5b922cb29d3608b61a8639c5497294cf64cf316c80873659925397ecd0a557d373fcc34e55d50e025399f63498d11a2cf3f65a11a85b0ccb2c4cf29c98882a5ec667a4e3ec7172a4af67c9a230c21f2abf8ee5ca85432fc19a7ea3aa1619ae0226c30e2afd344f94e821cc30111d8abf497264c9658cd62c7f88ec0505798b7858eea15546b35ca39ae609fab1d0c6597e6ba86318d668985629e8c335cff14d7b52cfd32c65ac4669867ebce3e22a7ca6c414f3b58c6aaab485ae4d149945475554f4fd52d1f3e4ff5ec4998e829e6bd9af0b53abc3f596609860c332d4268b1c974e819ec335ccb509a2c796a7a1869d29ccf32d5a5c8c74f4c92e55f5ee3b110579867d19f25194a55541f52582abe8f99e8891b7d46444586ad22a4b9829299f4d19f2d2030763af67e8809a240646aa94a85b1d7b3e662454b105d689863255a4050b446c6c74f63aab (by decide +kernel))
(b 99
(b 136
(k 6 6 5 6 5 13 0xcb55d230ab2b51f67a161929d1cc9ca2a33e6e49ab8a1495593d51f0a982b3cad3fc94a0a8fade96c30b2a8ec36799662cb448d4785a2b1d (by decide +kernel))
(b 103
(k 7 7 6 6 5 19 0x8b64c5b15f61d8d4b0ad2a5497984dd8c435ac8b61879d2e5230d5649d94186c15d54e629165b850b0d5a589573916522d01619e6a39fe62c947991c7fad645d3c3d516c98b6668c12ef053fc4153a60bccaba5c6543186799294554351d933fcf3a4a172304d6898a7fb2e798d15699a414ff47dea4ca332d2ae80858d5a49c148541cb1a9294aa450c55869198b37 (by decide +kernel))
(b 138
(k 7 7 6 5 4 16 0x26248a525689366bcd4f3442a5392b6d2caa8aa691a60b0c415863ccc33348da29ae989fa4bd9b2ae9f19187371868c8e6b0982629a30b0d7aea325297e2fad79350c918a248e9e79ab24b98a29499574d1097a0ac3a7da60213ac37e9052fcab51ccb50e623ce0e186a1315834b (by decide +kernel))
(k 9 8 7 6 5 27 0x19ac35fc930cbaa8f2689826bcbc5160e689aeb18d76084cb352f571ea8ca4a7ea5ea78d666810535c1d866592691b34c1214970c1829faa6a4a4bce47ea654f272f55088299a83abc3060ab70f360ce4ad4dd2f079a859aa51e668a1697ab9252655d0a1528f66893656a4682b0c28ef5294af1d46162d4d515e691aac5a5424c9fa6894acba596b1870742cfd57662a1c044ca72668ba8ca4a41519658f335cfd4c415d3179d2d4fa394558cc917616a183347780b2c53d493fc5e2ba0f4b50646b102ae4685a6e618ab42d7f49674d112361d37a4a6498b254380868d24c3068bccc329b454bd312169982c04fd51d372034320b4fabc74829052ad5f4dd9641885b2d0791a7260905404cb50c6ba58d713920e0a7ed8d432feae2c4a97ab1441e0a5297e41451525529fb0135c35e162be027ed5de603ad8d9a14aa14169641673012358610babc16b6085c14e6ad9fa58a9e5fd5d4148e3a1a28c94b01474492a55b58d4124dea628296a180b0cd724451de6f520ab1b3a7ac755626230d056092242cc34c8c368c048d4da9c28b7757cc14bcd74e4a2a5c6bd1d4f8298aa190718261d14d753d47aa8a12acb13454f4bd392dd477a91d32cfd5ce6e334ad1428095e56a74a2ac460aae7e92e66a9cc53d69729105619ae7f996a182751a80a5ac35fcfd35d82464ab42d4ac9861c059a296b587eabac197956c342cff9888294e68d8d7350cff3f52e274c11e4a550d39504ab4a5eb1f (by decide +kernel)))))
(k 9 9 8 6 5 25 0x9960b3cfd3442659a6299ecb18267aac6596266d051f0679fa7a9fec179a9c60a5a65afc32cc38892643a9e82a024063a47d194054a50d4e8397e4440ab61c1d528892e79a029bc754fab8649429192383b0679a0a499234082ca863ac30b5a7a5fa7291b0c93bba9e12a50880a84951dcb741b0eaf0b10753d5f05980a7a164858ed5d2361a96a70919646380952cb07d246839329ba853d659264b8d6b1053d1ca561996c78aeaf96230d269b8c35b87a9cc95358a7a5ca40ad85d5cb9494c160d4b186a75ae0a30dfa42e9e7aa8296a4655d9611d619267327ccb16e8f4316352c6b3f505284cb618b64ba8252d5753c7d9a19b01344fd2c493182a2a9c4c942ad050b0cb1494a718699669567998319182798a7adec68594f231237eb1448dfaacc44336c6a594b6594eb903cd43011423ea8660d5d2566a227e923b1a16bf0cb334c391a22aba52a58c3a39273728e9ba464155f16cf342ca1a176366c762a18219b053f6ba8c992a0a4af32dc42cb7669fb63082a9e929367eb3479aba4c216a5ac65bc159a29dfaa3a47432adaeaf (by decide +kernel))))))
(b 161
(b 137
(k 8 8 6 6 5 20 0x4361662a52539834741d5b2ac42e1a7ea3ea7a0e7cb2442e22599e67cab7230b57ea1a8599a9197e0f33d57d1f59e22216c94e55b614d13f51535c8590e5b8f9434c15856a8a9a27ea831f2fc88c1c7ebcd4f63894b02c28fe3ba2262a3e8585bb367a5fa9f0d41d5e21cb72525fb1c9498aaf2525f99a54ab51f7ad2c3cd6656dfa839ea434fd5fa3a336168894130d4f28a52eb25baba8e95da3ce442cb7569a27ac9494afd316387aa3a63afc7cad47ac5d1142d475719e57a3e0ad86d9d073d423b61859ead13155b5045065262a65251eb5d3f4a5d3d1f638a7ca54148ccf29663bd51d6682a50d85a3ec722c85b356b2d (by decide +kernel))
(b 131
(k 8 7 6 6 6 21 0x2af0b58d3d4b4f5598f61194ecd1dcb748cb18d130c8b3e5634365ab4a5eac91d5cc42eaf592c69699b49514399ec678f996a828b455e6474cd435019183cd235a9ce9628a86d2d573e47ccb4d12036b989017aa9ec721a020ac94b6ae8aa0c952fe16c34d5372dd9a91861c74cd53c8598711246a7aaeb1ad2a5a6f0129cf51866b638669830b3ccab52d452e56a23b0b02d5e701a2a9e96a227a98f4b0868f663b24c14b511456167a93f5758d66af0809cca72c6b6cdac667a2ab585fc75451f2989a286cb616a7a4c63ae6fd (by decide +kernel))
(k 9 9 6 6 5 25 0x8bdac28caf454c1abad6b3ca59a68a9298c2d113d428ccb2bd9b1f2168b9821ed5757c9414a59a1ac335d472dc82966931163f579f230d5d4e525434f95656323aaca64d10e61875986977889f34b4c58e4950d51c15f0d6392e31d054c9f26ba4acd4c42bd9b17105b1a8a598f71f798af65b242730b66a221012ce6aac9f2a2c2d8e0a4ab58f4519a6b9590ad9ab1cc13454985a3f013f54f047d9b59536170d1015e5852b511859968f9fab0be69642cc13ce0a0ad61a9b0b334f345c9c98e68b048fb5c15a26aaba59a30b6399660b2467c164a98ad48299a0f558d5efd79815ecd86a2263a634b51d1741616bf0b156d4b7e85253d3d55efd798314d157b2cf58fadf41192b4af2948d77ca628684cb1d4d4d5292bd054759a51d35514f58fcb41574757e2286a024050d4451da7a8a42d1d3f501988c308cb731ca7ab253d455cc444c61a88a0a519058bacf490cd33e9e989e72d14f86894b360a5254f80ace85abc20b4f65a623c98285a5a4b5f2c0a2ed729e619014162e868cf2acb332c399868891696a1aa37ebd697230ad66a227e99e68a8a8b8c7799114050d5cccd4c4cb91cdc66a3a7a90d445375ac79b255f20d1d40522cc94e19b0b5fa821170d3f5295051528d3718f452fccb41442e1a2a5693248a8cb588ea9694f0d3f6c60a9aaac264ab68a4b5f2cd0b36697e6586596e59a46cd3f546b91e659996494b53255a6099eb094e11685b1cc13451532d8619645b35727ea47012226598e7ea5b4f0d182a2a85a03311962035b33d2e868f37e986a089e6298e8fbd485996a7a46a48cd4554d3e5235258e51a5a415ea8b8c77eb5e972f (by decide +kernel))))
(b 133
(b 75
(k 8 8 6 6 5 22 0x17262a0e98a232f0bf33d068385b918da538cf2de3e08342a5b5721d154151f48d662aab54c47379b34ff2ac2deba67b0e55a22598b529c508f252ae63b9fe6ba232325a6b90d404a7466ae98ace5e156c3ad4b33147b8f8c9414ad446d61fc9d2a59620aa6ad4a712d3aa0a8cd5c5096653c7d264c55d1316bd244056a5716a9132de658c7b32ca78eb1c2534f3fc6b9971f66abc7996632c6b963658672322c65accff5ac1f339b192d464c94c63e59a4c8ca92a5966f34758e5792f14e799dccf2b51d80a6417e9953c951dcb318296aba58c9b5dd5d3fc7d2ccb73063f576687fe14cd4b4cf5ad196392f47c8f96a88a2a09b393cd29405834b55cb90cd3fd82b353a3aa307ca0a96acd6353c59a84cf264194a75996eaf1325fa8ccb4751566a6317 (by decide +kernel))
(b 136
(k 7 7 6 4 5 19 0x147579734b3fcd75f5734bc97a6a2e7252acc53456111d8341d3544e5a1296496b1316a64a3e9794ec3083cb535524c547d0d51e26b1aac2a65a2ae8b6489e53857c94c54368e8fa5eb318a7ca8e962268f99f7d2aaa4b2547314d19c868c1d474e52f35d2991896d1e3a48c55883c4e5ab0a46b3d2d49475294bd7ec7 (by decide +kernel))
(b 81
(k 9 8 6 7 6 22 0x14b2bd4f33d8b4352914b37cbc9925e65a3e4ca0d254c492a3e2631fa48de334c320493194791bcb34c98a4c63ac728a23ea2ac69b14d312e49966a2ac10835893219e61a0b871824e9f24c9874b8f9051058e8a8c70cf66a0cd12e5134d5313e49ca265ca62418c766a6441508c3a268fb1cb71b54949837b1c836593d2cd59182c7264f318e4999652d869ebe54f28aa79e7052965ba6b175788318ead29eaf0834595e7586c640b294e92af686d1d5ecd59cb745d49a5a0a12266a84af1dc899bcb8bfc7b63897a1a3da2aad88ec7498b7aaab3a2aa7d8d96bf20a4d9965b97e8c9f230c4a94282d2c9132d3221ac13e55e33d5a5cb168e8a124a98a1a7fb042fe4a98be5190a93e58b92aba5f98aad344a5c4d1d63cb48290d2654950832caf80a2a34ac4a919e829e680a62409670d041d8d5280ab4bf0b35797e9aa6220a26a115e2aa0a49ae4556ae8994a9e859ae4a157cb44196667a9e53e2c96c745299e7c8ce9966ad4b79fe5b89930e5a3698a3ba92136c344ccd314ff62cb3ac694d243061a8993a7ccb58e3e505525154f54f4d5294b4ff57868b1d960c3d2cb79ca5aa6b354932c775ac8c618bf579a220a30e6296a6ac5a274725a52d494a52db39f32320256a7248a1a89c7d8eab (by decide +kernel))
(b 87
(k 9 8 8 7 5 25 0x10145d395c51d265254d427af98fd8cbf0f947557a3a7286b1c534996196645a8aac86b94af9435254e6c624cc33ccd756d154e4b3638516af3d63cbf1ad654956f31c66c050d2c582558932ccc309edacb5a6a1a5372acd8f96562e2607cd8e7a86aaab7a4b4744ef62fe2f190c16385758e66d1caaae66bd358317e51d572648d0c979937732759b3d0a179a2e5556a8ace4c57c82af4789b35196057741cff53c1e661d1d823daf2a7ce61a0c55bbe50d2947b8f8aba9b4747d19404f92b405ac5e028c95a8ad159a8fcf4193477ccd43da0e86d3c4f57741e8e8ba02a4a1aaca9ebf598b7315352023d9579aa0ec755d2c7c87cc96b23054da2a3aa791da4830cb3a5b362f0528a8ba725150d5853947cb7a5a9a83a6a7c91f63a2a82ca4559667fa8a8c98a49952304b32ad863e50d264d732c7b2cd458fa26688993e45493d7ca954d6050513d7ca0a3ce8e59ab6a5c7c9ea0b17086a0e8e469174aa0a45d36144b95a905434b545c7b4c9d45fa0a9d1328690d79a9a92a0a16af92ce3e5ca4d1366a3b2d186828f6539a2296a6d6e6a96883b0e1a94883a9a61a533d1867ca0b2d5fd354e46591a9c942828f6a5a659a252b741c5bd345ba0e80aac1a3475bce57f608b730ccb4f45260b4d5fca6d3d3510732ec6a5a6463aad6a28ea5b0ef723 (by decide +kernel))
(k 9 9 6 7 6 24 0x24c4e982995d4c526aaad5ccb09a3ca32a29868982b4cd35c417c983199adcc196992dcc35263246426b34b3474ff30d9b3448ccd513ab9bc80a3a8cac60c182d8e6252aaa4666a89aac7c8ad3347b33cb326af98c8ab3360a4661a94c7c6b942609a279aca6590532cc9c399e4155d4d4c9594ff30c80a0b4d4e482d146598b31304de0932cee7193048b66c799826b8535252968f731ad5b4e4c130cde6798b631ff4529aa4d66af2f0f98f9e689882c7d194d5153343e99a25e7cb0ccd294cf2ae3f6344c22eb23d8ee4890a66ac607922eb26bcbd4b0d0b514c8d32586ff1862a8ce598f689957314c83cd164ea26ab9fe98a860e628869af731e7073fc60ac686a72559fe8cc7d13456934b1494c60a4bc753fd3141ccf8689898b053e47cc1c41d3b191878b928cd0468ee67c36eeb4a9a609f359314ff4c51dae89298747475561ae66aba8e98705294305f286a326698aa10e62ccc14c4ea8ea324eb24838f646966b499e8ca3a7caad320f386aca7c9347ca3a6b982133254c507b29d4cf0ff335f251549475071f3653aab5191429d5a861a84c941c994c48396705059c94c341d3167cde2da3f0d21a82a0e4d93ab5052d1e1a839f2ab4986bd8cc924c24daf4741d2f475a20fed0a626098b4b89cb4659e660848a6aa2aea0c2cb4b5f262a0e933065e8e91358c8cac68acd42659a42a0a8e9a2c5cb6de264c54c489d2466a272d58cffa5afc26ac32aec69494d59d6f34421b6398ab28a96a66a269962cc5b284be1a5692fae956ca97db3a2b4b4a69225f4b2929895a6bc151d3e421b2fa5d74476f2c387cd2e5eb53453516386d1ca4d365a13662da4611dc7f10ca6a723468f6f2cd9723 (by decide +kernel))))))
(b 137
(b 167
(k 8 8 6 8 6 20 0x4b523325390ab3fd7f6b2467fe6cd325a7c9111297aa5ad39e92d4a4f9b29356692d19a969f3294f4d356834ccd2b5eb29a28f51eb350a2ab53d7aca511586e23d5112d41a6cf4f5ea996846d2bc27af53f5a6c5455499c92964d2c6989cb0d1121d150c1444ff48d4e58a83951fe9eaef71030d4f293fda657a2b5f1fe9498e91b1429ed6b0a5a57a4688aae96a3888d6d2d3fca75bc347eaba4593e8b8cf3da1ab38cf324b1434767fa2a1eb293fd4116e8b9824b5faa4a2a7fa8c34deaaf1fead95f0d2b711a5dec08b17579eaa095a8ea1a8896e155528def9564b7444069aa6aa8eb0d177a9f29ca74c94365217ec30ce3f62e86b4cb7296c7628c14450d4654616a8caf655daca3499fe11757cf529444c71ff193d47aa8cab588bf2bd193f53d5fca34762b57 (by decide +kernel))
(b 134
(k 9 8 7 6 6 23 0x182629734b146afa7aab9113fed63d8ff57d0ed308b58894d5d1d698d331c698c7454852a4fda09aeb124ccf51822d6254d04c32955e48cb747ca524d39488b1314a726d1127c2e6527aa7a7ea224fd2c5898a5393f2334ca09162f96e9160aac2e6ae0c70eca4ff4452353696549fa9c91155c59a46c718e6693669abd4e34d8a15f4130d26c9122918429fa54d05391eab3454ad26d5e31cd33c8247294e58e7e992b12a4c530c931e63d8cb154581e68b58b1d1f454c334c7724ccf6682e537411a63cc7d4dae7293149cbd4c9608d3334a72cccf282b7abf230ee7ab043b8de9b51a84041902c14454ea32c4d31fc53ade960799ff4b8ab04c93f4d3ab807555d2d1548d9ba3ca58ebf1fa2bc9ebf4d7a585f926157a394eab24d5b48e8329638a724ccf22cc7668669628a986919ea31cb9306832950a3e2e656b1cfd3d51d9c81ee82af0c794a7abda4cc564a6428291bccff264b9284bf34d825489eb4d9e0c745bcc52d8266a8cd333cab53891a9cb73cd3622b5749857c54c72aca59567d0af34ccf5192655a9cbf0af5ba3a798965f90e889263b9529b0bf8a94a67a8562b5166b498a69a9a34e2a34d11162a524cc554854a235752d6960851e96f3314d39c99f2512350947454f34d992c2858d1ccf5f8c962a7a49cc43fe3e30d5d496972d (by decide +kernel))
(b 99
(k 8 9 7 7 5 20 0x1392945acc4933042325d59982f528e2964e9633923ad150a929888c9a339476ae4981ae4a8cd2c91a328b2ac3fac29c9354655a5ba848524df283c542cb192d4d33e4b3041bd6329687abe55a28d4eb596cab455315269691b3c6997e7f8ff2acb7a58fd41ccf5cd315264696b1433cd3a5891d54f533455646a08baad7ca0f2927296ac2929a2314629524d6de5baae92aacf90ab3266a91a72b0d2e8e14b55da6f594c4434ca6338ff518ff438c949831682ab3f4ff10d6e1474b67ade05350696f95bd8310d3534cff5a8f596c7c19ca3a58ff3e54e968a51f259a22c33050794869ce51d24a61956f94a5078a83e6529296a8aa0f4b5b855e3e5b41cb72ad2609920e96a360ca58a76b2dc4cc1d9e0fd3e54694a0f4b2ac94ade469b (by decide +kernel))
(b 90
(k 7 8 7 6 5 15 0x34d232bd573cc92a465cbe40b32fccafd3345cad648b4e96cf0a59ad9e0f80652d5e284852bcf9445461ae3e1a6a5bf4f94d82bec17ea8dfea708fa9dfa54a2a7c8cf519e657aac3f55e9311f52515a5aae57a7214d8cc54d15088cc54cf2b5f23e43463e67bf6229d091a97194d53109cb4e3268aae98a3e4c92679a85fab1 (by decide +kernel))
(b 81
(k 9 8 6 6 4 28 0x2fc6289ac54c5504c1525315099efd664b0a4a799393ce468c8bf4e4b1314a1465faf5142a48f58caa43d46b284b166abd1f24a798bf3151f2e48b345353cdfa57cb419f4b57cd64590e9e93e8e9fe3e4678fea4b0eaf98a5f9eabbd2ca70f53e4c53fe73231f24ea44ad28f1d45c41ac4a3a2f295086294ef92e43e696ff2c421d3d1ae8f1545d5e1f32900c3b1ecb13fcee9688b93e538967aa534b8fb4c509269c886334d31bcf679866afcd317e6998a7b1aeb642862afc775f4ad19a315a627abd19216968f94b11f3fcf34b696cd2c5197ad5c7cb3260a923f63211a58bd4a14a6aa3f68e8f87ca2acd57867bf65a568284cf58d2c4f56c772751513a67be4f528e67a3ea70b133e96876988fb04a52c6ae9b1823e98aa496696972509629c91a8f8a393e9c8c53d49ec12b467a3e8b9160ad62d2d1f9aa8296a844e50e48ae4774a452e2ea0abec28c294ab692ac433d17a5b0e45a9c6798a568cf5097213f1733d6294c8c3691a33e3a91a5a94962a969c44438ee588c51faa3d2d1957c52d8a8747d571dc5098ab12b5a6798f98a86793afd55d6e505aeab (by decide +kernel))
(k 9 8 6 7 6 23 0xf918a8aa2cb11865f91635d6c9b0f32c51d7eaad111392daf6ada5a26d9a8ac7c91a325fae62324191a9d55496a328fbd59a58a234b02ccf69db584fa84c12e6960c37ad2c9f48cfd9ca6214759cf6a487f4b4c52341cb587ca72a12a69725b2854a6c172f5a390e0ada5c462f552cd319e8a3d2eb60ad1d536b920c9f2cc4e93ef92a47ca853220e7f13c3f48ca3c5c223473b8ad839527ce1d564b5072cb6b4c4285f3252227ec5c2ccaba3cf43249f2e66a918f9245252ac1ecaba3c1e7aadabc0ce4393f6b48e8e57a5a296f93f52350d742f667acaadabb459e94b3d65a4f52d92a62a928e1eac345d67888f545d4203db0dea92d1d173f55e56ce58a02459eaf8eaf545c679225c8cf54c46966b09ebf5193d696c3a2c3d4fd15583b3e96b3a627c95ec3a6c18311a5a72b2ab667a0e7caad4e2729aaab474c4af33c5567a9a94756d413167231467bfd2527a9ac1cc220ea5b155311588f53e54b0cd176d6cd8c319a598eb6ba5813ac333e976b48da77ca0f471237aab6a0ab4a3d7430d6b2c387a3a8214e62abc772aa7aa85f3393251d948a390f394d531125a3a7230f47b9be421c9b2cb4b0fcaba394eadb3e83abe2a0fd3daad5b03d58688a4a949ee8e8bd2d1529e3e0fd96c7d5b2c4446961eac54451712ccd29cad0c253dae8ebf866a9b47ad8610b9888b63b92a6695efd4656215f33ab6a0a9a4ca2e45b156141c7ca9cb154853a3f113e5568ecf452cf97e95266ab28ba3b3114a13a668bb477c8cd26e0e64a3b291fa5393a1fef56091d3fe9a989f23e6521827cbd4c31ea7ecf44f5f27eabcad62ce6aed3 (by decide +kernel)))))))
(b 145
(b 99
(b 136
(k 6 6 6 6 4 11 0x10702c556cbb1a2ab7a0f1d086a9e962ad4b4e59e8ea2a9bac6c321a7ca8a838c39491d2b49d4da94d7 (by decide +kernel))
(b 150
(k 5 6 5 6 4 13 0x14b6994a3048b344754d8d148a5266b3c869ae41596c520ac93fcf9 (by decide +kernel))
(b 103
(k 7 8 5 5 5 20 0x1390c380a0e79834bfd59244cd9c9a694a6b4b1865baac569664e99a549a25596e9b012f50a2d9a619529ca32629a256a2b054a696868c121a60a02c329c146a180a64a5c64d1454532dd362636352d6141d295153755d24fd (by decide +kernel))
(k 9 8 6 7 5 22 0x32c9b30c7529d930cd45996689faa6850c14fd2b4a55358659d2c30d4f5754d33507656921ecb32ad96534265fe3d922cb334c3574f33f53a4acc42e64e9a7895258764d2f50cdc5596669abc5bee657aba8e8ab3cd4d0ab2b4b525d96579e6aea74a73bcd42bccb3e99a40a9a609423fc7b30cb3a6f894e855a84ea53a32689fb391a63d916578cd9c90a1fa86a634b5cd4e1ec5787aa3d2c5095e9b14e854e9613f5394c4c10c28e90a9d558ab65a8ca0a8a9b8a31fc7fa9e61a2c7513980a1aaf0cd9cd269630caf2cd2f2dc8d4d81fd5e7b2dca335d561d50d26ca14dee6133012a4915259625e993e5816556951d390ff30cd32acf93f4f35095951d4f578cb6bc65491ae80a728ea5e7ea93371424c9f26684cda4a326952ad09980a32a5a92a29aed14ec54a58cd4c5395744b344851749165a6e5994e6987fd2c575324e9ae3d94acb0b6973b822d0511926505459bec63344c4f719b7b2c7e8af82d2c79a3a988d73bc3482af2528c2a0acc4c5fa2bc7d2ce0a3aa1ab7a390d504af4dd0521a7ea64a9344a4ab28e87f51f0e6ba8268da62a28ea7a6f054354120286d2ca745447672a7a1aa0a6aaf1011f4adb4a4457c1cfd55825d2c29443808cb296cd3f4a5a394e6f3fc45adc7b14134e9645996af0afa3a7222d311dc971be028694da09faab51ac452ca5ab652eb28ad947f5154915960545addcd86275155154129f5b61ca2d2d9a1965094f51696cd2acd3588a7524a119632d5ea493acd5154a21b596bca44d47c9335b454a96594e2d8af10d505562dd8cff29daea28cb98837a03636763a35cff58c4354b3114ea92c67fa635d2977915d82ce541a4882b5d1d4c5393f5a2c5 (by decide +kernel)))))
(b 90
(k 9 8 7 6 6 22 0x40420d9e3f932a1214754f50d1968bbf4c109ec5e2b114b4772dc4f8bf8094613626e0e319fe3b8a335c04a9324a52cd9608c99e721a9470133c1327f80b2c83a629cd250d5093d13d5755b1cd162e69656886cf32e22414a1434869ac5b45d3d2b65ad30fd414cb30cd743546bf9e67c845b34fd26c4cabf3d3cc56d9a60ce435997351841367332ccd9ea6e45c7751a0a3fc77565371846b30e72d31179c9aeac8ff51d35564f36993d60a9e83d2e02af19a359960d65fa84234f4fd0458fe6f8099ecb26ca48b1b353180acc774b51119aafa58c297146799fe19e8b245a626ccf22ca118d15334a521a828a3428ee4dd2e92273012045c9a264cf469c65071af4708b52de765064bcda666d243cd16a557ae60cf699fab94749f2dcd726e22a707383a725489e33d4b30e222ce7f65a2a79841da7013ccd1514c335cc15787ed2d2e1a7013f4a77c8af5b8215730125cd12dccf2b4d75184160e27946d325e5aab080a323b95266a1a51eba9b65886a728ca968ba8af33fd070ce79a7c58de6d71aec12dd5e2dcd719a698cb34d5e4f90a26d323bc0419a9b579964c90a650d757869b2cde7f93e6796f0d518af6894b4553107ece5961365923a79698ee22ecd3fd314747751933010cb6695e9899f050a76990a839325196e3b99f0d508435078eb4e2252cbf3f52e05f59d3653a22d325c8b344c133cd755ac41a2732cd5e3fcab17d1729432c9b2fca32c60232e0aaf0bf2c5398095a7733ca70a4a3a7e8e6591e6026799256a45a64b98241d191fe34a3298bf4c125c7733d4215ed33f5f2968a1344c13e6229d (by decide +kernel))
(b 85
(k 9 9 6 6 6 25 0x54c1c4f1fc29cc36084f30d4254abef514e618c32a60f4507ac1cfe1b9f46198783a5488a7a5899ecfa441fc4f30d4e9b25a50851d07829fc4f465ea8aa64cb28ea59e665c5ca48a5c1cfe298c227986142a7ae996196aad1e2f3103fae62e7a9868aa0e67cdcc389ea4a2e868c38a8f594860922a79e963411968b8404ad3fbd4b925a98d844f30e9613c372e4912c5528ad3c19e69324c5839e64e83c9cc6113cc9889528a8c5454f33d996a522a30a0a969474de224dcf333d314f672839153ccf519f0d56d531d0c33450165afe03998b4783b0eb1a96278fec345c83993412c4a3ac6a58fe61101a594b5750d45ec243505a6d3da61e6d33f62a4dc8aa9e839860e70141ca94555b324a527532d38e9aeaf0cf7a9960b9808fe57cf927d3257a834f3f55d4448b14f41d162e6825295e575335b062c05414a42e60e798da2798299107609228098b3d2cdea88a9c2f916ad88b4f5814454ec98af3ac7488c5cb3a2ea7b3da60cba7a8286a2245a2e53b4cfd33e2a6ba5c6083155932c9d9ba329ebf54b5794eb71014a5312747b2c4ee678c31396189f3733c829f29899717080b0cee8ba649ba2e58d048ba6f4f13e58aa5a60d3809f29c996799fb178a882a02445019bb4d675bd158e94f4057762c4dec67aabea7d6d1733c29eb912ccf698e68ad2d2e11d9ba329e93afd0737ed2ca95b9aea3 (by decide +kernel))
(b 84
(k 9 8 7 6 6 25 0xc307ea8d6657d2c9b04d987072444b16dea1b93e8ca2e888f54595ed33444f51dbda9ead83e1e7654dd2f4f52d4b8969d4611e60a10d61a3a83a2e59deca716787888a4a32aa9823c9a27ec15112dc989867fb2d07a5b3c17253bf54b5799e569a6414ad8894a688fd525112bcad4dc3cb4c0b334e5ea4d2caf53a6e6796f0d3454219667a84a544433d425994a65b4caf3452f150a16192abd906bf966828a125cc9a598252d4161cf920e67d54ff294cb0a5ada7a57d348e95a7ca651726297c14508813b99e5792a796987cb4cfd4144194b57a72489ae65104ad5ccd18ab14a49ea799ae2cd2e5796e65a5a6782e60a86a9e8b45c992cca590d4155b3356725d4b3e5362d91667a2e8a90d50a22a70f5516f6c52ce9ba9e82a727ca2a8b846b0e22a308b3b95e7b32da7290d37aae6b290a22a92569a28e99e658af22c6f1eccf0ad83a0a8b9f2b2b4d8a07aa8b7961cf383a728b99265b4cd73f652464fd4f4cd3e4f330573214d18a8fd186d30d36294e9f33c1ed153058a68a9461a6e229d1a6629ea668f33d61a2be9e2bc8695e88b4d4e34c69a5ccf1fb4d3cd318b8d335e524346545d05197198a8f51ea971eb194441370d314ff3ba22d351865b34fd33c8c98ad34c87fb4cb72cc85444c1514d715ecd19a6b96642a0e79a8b19a084155e98b2da2b1 (by decide +kernel))
(b 87
(k 9 8 7 7 5 22 0x32d4d416c63da966ba2eb91f269a22ad26e6bc3433596599fe266b64d9e6186cd3f66e19acb1864cd857726cf345e7206b65cf69e28cf332e6a192c357445cdcf345ca13091d4dc32dff1713f4f1ec476ba9ca0eb1b0da6334ff1ec9934d592527a9a651cfe6bb2c1478bd9e72acb163365234e6aa31a66596660a6b07344b0d3e970129aa094d45d37216b62cef6968cb56e7245c4f22e889ea258f661a0a2549e39d2c2992aada5c28d868bce45c9426194715699820eb5b68b14509067f82845145ec662a5260b0c19b01445153044d3458659d2c8305367b63618d3a5ab2bda5307358aebf9167987e8c9699aef34d905434cd53d1141cf6a70c3359963da9e1ff8351cc326e4dd3da6272d37e8cb07cc5cc3a5a72d3628c9186659e6d3948285466b5fc5726c64bcc7b5387a94e8eb4c9b48862b4ccd2b5011868b9364066a27265d8cfd9ba5288a8465a462a296c332d5d45c5f96665bfc61997150b332e031d1f2cd09ed8cd6fd4c8cb68a742144f26e828b27aa0e7d09631b3596bd822f7b79a6ccb18c79a2e9f08bb2d3f4f41c4b1363094a4ea0e489eda617230a1aa141d3d0a7a0acb8b94e798f6a0a22d3a592912c8ba525c94e4898ad35184baf62ca83a6d197ea0ad320a66a1a7aa2b4b03dd3da7294c8a7a8286d2ca76b9374f519504cd28529185175b85fd2c8bb34fd22d82455013fd3d3d5a2b1 (by decide +kernel))
(b 105
(b 136
(k 7 7 4 5 4 16 0x5299dea8ed1c3b93a60922142f5434c13254594a0a83b0ca4a1a9e8add8c9bae897a7a94a8f4b61d0761a9c23aa75153767aee3ea5c2b94e29d363d905a592e9ba7c2c53ecb1728a937411073194641d869499717 (by decide +kernel))
(b 150
(k 6 7 4 4 4 15 0x14b0745d0520e59aaa5692e8b9fa8e9fe86ae42449f2b5553f89e2cd92436ba13f4b57464ca4cf45d2ec50c38392eaea2e94a92314fd649fe9d09950582619468b9fe6595a5ccf4f9 (by decide +kernel))
(b 80
(k 8 8 5 7 5 18 0x14780c7433e0e6293752cf9659077a90727ccb3d4fa52d5d32ccd2c4809f27fc55334f066c1d392b49f80a2a9798a19e4f99d2f315eac322a8cd04132c38ca0e679e629701067d2c963998707475eaa728aa7c5c618c1a68f28a8137318b9fe61d358d9ca974926e8a9375eca752eca7a99629aad3ce821eccf0f75d32cc3adc3404de9e6761a6301334f94c98a14f8ea7301595ea65a2e26e9899c7725ca753d1752e92454a5d94f55055b32e1aa320e8a828f077aded7e799073cc7f16d4e52d1508ccf4b907599471ea83ded4b4d90d3e546a2a2e26d9729 (by decide +kernel))
(k 9 8 7 6 5 20 0xf54dc732cc2e5967aa6e4a830b2cf54dd32a326e7aab4a5aba8bcd4136735c94f1dd0730c519664daba9913deacf15b32d3d13e6ea38cb8b897cdeca828a52b4a328e83b2d49a5b144dc61518e60fa7f569864146595a649874b628f567a7439a9680861c1d0d3cd417aa2e65ca44c547465365fa3a08299e8ecd575174d466cbc6698b374347ed053d13c66ca596b109b22ce6ad89e5898a4367aa2a52a0860d3d4119abeabb0530c5cc3519099275e64f0e68caf661a3b5b0c11079a9acb33389e1cd3d404b92b5e64fa2c5b0fd30ccd8089ead9f252ccd5755b3e67a41d199aa5e29707a090113cad3e6529b7aa9c7f8a751e0a06380d758d06780973193fd37505ea22f4756d414a4c513c7f658a3c153d8ece413e7d2e5452cc712fca521a9b5883fbfd1d335054c827e2e9bac53b151368ba324898a22d5a4f9175195b4f572bd837a6c7312d4f18d4e4365229cb3314a5202409014e50512f67d3d5d538f6b90692e54e9114ea7be452e9eaecf420a9cae54e3c8f7297a81ecd62ba2ec520a7f0f72926c9d658ad22d191cc7d324c12e441d614bd2933e9629e67d6d654f54baebd4b32028a898c05154a69e8bb2c27a4e99a7e8e6ae99e8cd2d7b7aa2ea74c8948d539083bd697970b97ae0cf945c5c94a45932649f27ea328ba9d152c68297 (by decide +kernel)))))
(k 8 9 6 5 5 18 0x5b22de6839226290667bd54f26cc9444b73fc3ce3286a92a79368896f151e6658a52b4a7cc5394bcd78085867a8aacd623cccb9491532d3a22abf2e47535cb14c90753a5a67b3420ab3589722e4b1575413cd174f49ea9ea0922aa93150632fd7aa2a2e5491868b932c79e630d1780b34405297aa62fd0bf8a99e19a7e9ad863f98aff5084e59b014a53d4bcc53f5f2414f90f37a9fe829f2fd96896b0cb13fcee4050517f1735d2f25d2d06199d6fa391759cb3c38455867a99c4f1dcff17ea12cd3a628aac5e5a4bbf59614e8b196fd12e62b047712f4d0a797a627aa525ba8e65a852d8689e99eb4a827ca728aa5252a8efd52622a3 (by decide +kernel))))))))
(b 121
(b 165
(k 9 9 7 8 5 26 0x20aa93e5175241fa66ad4a534465a64868eaad2ce5e55865bfd451fe98ab241deb376985999669c5c4bd8ed11ae7f91ab516a68ae52e4c55d595594648ba0c97a2e107177e98e1b6b6466c64c9a6f551866a2a7aabf170fd3f863b2e4b9fc6b3f6f25162eadcbc3065f31a485acbc166cd8b96a309a27e8cd3fd729722e689325596a334912e4ea3fa8d0b0120a284ad2cc9f215578392ea49014156541cd324a6898656a327ebd46392e7ea2a851865699aadaba92a0b4997996cf0b39ca0e55af6399fa8b859cbd9616a619663bcbc55ab298b4c7fa8d4232cd32acb522e5aa847b4b90541cc70ec5b3f418f47829a6619fb2f32d9e1a7013f48c97e6996a83b2aae87992a2ea18a8619964c9a280cbc52942599ae689fa972026899e66a0a55a8d0a9d14d67aba8685f99eb1ab2c134e2a31cfd28d0a31c3f5428098315324b534d3a14ac71fac596a809aecf0a16b9fe5c9a71511980a0a409a6285453fe2a97324609926790eb34587a9fea29a7018b8f6a71ea659ae86a0a63ab24647958cd13f4a921c28ed156d5d63bfcb934c3fccb829a7450d665b5c67b343fc5b56d4235996a4901a2ad4576c2adc55179785256a65cbc536028ac5c8b94eaca8a6b996b93467214251d4540515639a6a4cbd39928d341c8c9ae92a2f15526821466b9fe6099a8392580a92adaba8acbe62b10d37e8659f234ee3012c68a0f258afdea6b957203499ba1b3d2ba689fa2a4a53456530d193f482b5c82a0eb332e5f2d0b15194e0cb699eb0129e8a8a852c350145c596034507aa9da63ca5b594565f2917e17258cf59a8c88a8da66d1c976983934e5234d564e5ae0bf2d6024ed14d73252d2acd332df2202bf7a94eaf (by decide +kernel))
(b 155
(k 8 8 6 6 5 24 0x3d50115d5052dad8d719d412d52d8f93a9b22cff1ec33c56c1cb911d80a6a8b93e7ca1a9b24ccbb5a3e434cb47d4119e8fa8357ad9013e51727ccb4e83d60e8ea2e49daccb47e7a0c3ab96265dad4145e523d822f0160a8e9499f6b2524c8bf30d6c505fe7b10d58a3e7a93acb0c21e89eb2a1a65cc4f9ae8659fe67dac65d6c3eb0eb1d052e11780a7a4b99e949276b0fd2d59e9ea5261a024748ed7541b1d6c504b97fa527b32cf99c9072d67fa4a47d270d3e494ac517549012028bd8d414f55741ca93e50d2d72910183c7556d315532d4151eb61014a6ae69a2cab033eca8bb595669953450a1194ad344c134c972aed7495047b32e0ec7 (by decide +kernel))
(k 9 11 7 6 5 24 0x13918469acea4ae6b78c19cb34fd2d6a0c54579fea702be02cdaba2b29139534c16997eadac68c9fab122ad701dc8729d552fed6d321603310336aabf4b507ab90653a32f50cf35d5b4d87aa0b574353d0cecb1ac96aaa1397ea1aa72d6aea48ab9dc9ca1aa72d5154d99625b05435394d4a532d31456ba434f5456835b69ade27d5b294b33e4829f28701b9836b1dd5fabab656da653a6d5e2b7632d6ad986438c39826bab75734d36afcd8acb2ca3418cf18257dacd73f4b1b2c4151558d0d53996669fe4a4d757d2d1facb5795d05fae936d33f51751ad6688cb21a829268aa6a9699757a0d6d2e15e69a8b474152d0d7a3aba539a28b90e7aab2a095d11569c148729e8a7fade232af34d414b4ff4bd6c28cf566a2a7fdad8bb987ad1cb5534c332d1514130cee8ad6ca522e7a8ee7c982af0d33bad6a35bc87086d6ce69c882d6cfec389ea70868be3aa2a5768a80d6d1769a5cb305c96b6357b5d561fe7ad05311860ee4eb0c974d541435a66b94e28282b062b57344f71f1313fd320a906c591628252a6d312821870560a5a4ea2f5b668a2d951f2cac2ac27aaf2a2ce498986a2a5a7ad1c4662b41098c54cf474ff41cf9509ea29a5a8b1411fe2a233154c51f829f27ab2c6696aaa9fe989573fe922d6725252e9a8465fa96d1c3d51d5f4a13e54e5ad5d353fcd665a2a3d5314e45254d539864c8bacf4d4cb19ea4d1cf921b29456ba12eaba6c43b2d070fdacac6cd3e4c329c60bd529a0d6da72f232aea0a5a9868ea5a83a822fd052446f35cc9274b520ad134cff22b4130eae2031d454b3465413d531344564994653980abaa0d8d96c7 (by decide +kernel))))
(b 152
(k 7 8 5 5 4 20 0x6198a80a4b4707c98af583ab686cbc13661a7c6133c9113aa92e60a404fd4149f7f98a51d7d5599620228a6ccb294cf29cb327c26e8e61aad6aaec7c979058f92f1fe678c71f5a8192cd8fc164aac80c992a6cb98fc169aaea1a55ac44bd59415014963e20b47cec543d65e80a2a25ecb3d5197fcd4b3a9b3d (by decide +kernel))
(b 143
(k 9 10 6 6 6 22 0x1ff0545d4564c20aae932ad4d87635a4a50b3c82a5e8890d7f8ada294209b97bfeba4368262d6ccb21ab320a979394f50d7f962a2d347ea0a1829b27ccb1ec974150d505fea2c6486a221fcc7334975048ca7aa4a22629339567dfe5268a232ff82c542b4b12d56560672869172cd29157668a315c9f61866ca54e5aa6ccb0a34555a7ba2833d46c3534cbaca4a82c0480a1a8888ba5ea357c6733d111468350a7a1fec1294c931c8325ca92c52a829664bca3404cf20477284a54344358e3ba028b8aec34d9252d597631058b905495414353da6ab6aca526194a888a6952ff4341eca17fa1aa3265594162aaf0ab9dd868ba5e4b96a28261bfd8a658fd23499414cf3162a28251996978faff18c4b5656258d662d4c34568a29a28ccf25c6732dfe3dce41e92f29187594160209926e2a5892e5abfd59579195053d4342459ec9a2a52ac6518ce9ea1a9b53ae488a0a5357d325614953722e57a9aa0c168a52a1aab0ab28c6f304a518252a0c44536572bd8607597a0ac1186202a34f536338e6cf2ad4e4464a28f5b4e455a9e82f5 (by decide +kernel))
(b 148
(k 6 8 6 5 3 14 0x64a5afd0fd80cd4ab4f51516b7cabc6299a7ca02cb0cb6299e0c33354237d5caf12ecb149669869a95e4ba8e02a6a5e8ad1511 (by decide +kernel))
(b 172
(k 6 7 5 5 4 16 0x3d4974704d8d6f53f6ca3984968e56972ada9ef53f47ecf57cc953429e8b6787aa9ecf9796286a23372bd05 (by decide +kernel))
(b 151
(k 6 8 5 5 5 15 0x1472228aae55528ef51ac599422654f31d5b29deaa48f58887aa851156ca72cd36264f935a2a56b3c7c8a14e8cb6291532555183509073068e4c98a35dad62a4955968cb7abfc6699717 (by decide +kernel))
(b 155
(k 9 9 6 6 6 24 0x1f26590724497254a3162cb27c80a6c80b155f17080dc70667a5a18157c04fd62c7b33d2d19650e568e27254992b4b3ead88aca15b154048aa02b2a223195a22afd3a9554ea5aa1142cf5a85188aa02af28ccf2a4bf35c5d6562bfc1118398259dac4ba39655260214288a7a2c97eb5574b9937171258ba7e2a6286b56c7725ccd4959f6322ea389ea8a96c5e0e3d9451f33d41c22b11a2e5d732224c96a3b8a166b3c7bb5ddc3f62e2bd5780ab6b299e15f0133eba122569565a1feaed1d39524cb222ad8a87ca0317097455018bbfd8ab914757aac80888a5a80a93455187e4551133ca38af2fc9f8a99ea30a3678fb934b44447751906444f64fb1428d9eadce428d9f577fb0d0d155838cf61996559fa92841b3d0788ab686abaf50cb4067a7cae267a5b4f055be59e404318f68aa03932f39d203190b580aaab4a22aed5dfe444f955d5d0cc7b233453d52553d5e23280bfd3e33cad27cb145d9a6496b3fd933d4fd0a1809ea914655544433cb188a02ad22ec91012c5fe88957575c880851b3e2266bfd861f264877074b55d55d1122ec34958b35 (by decide +kernel))
(k 8 10 6 6 5 20 0xa7c1d152cd4d05d53cd655be458a0256afa8a9f2306cbc04a927519a28f94069e55b2c5c9251e4917c9922e465a2a4f95ac510764ac45cb3c5c94562916a97fc442e60288865ae5699e96b0cb80a7afd33e9ea28a2a9e9eaab072ccc130ccf8ca4a66cd45f5478094fb983368e59a9eb99568a92f01578456034565865c04fd5cf2e055e7b457cabcfd2854d628bcc059e3fd975ce23390b5a0f7d3fe0267a2a19eff2bca73f480e5cab5cd4f2227fd7ccb9ca4b49136659472b62aab92e608a3b2d662bd4e6299e88c14a789eb16ae24a9cac6f9414a73f546514ff3f55d65a32414fd3fd62a4d0459e0e518b1be45a97eaeac656bfd99a3a9e12256bfcb94954f5256362a0b2d (by decide +kernel))))))))))))))
(b 150
(b 133
(k 9 8 6 9 6 21 0x48e92a9a9a9cc15190f94168e95d64a38d195a6ea1a2c2730d34626aca329ba0e35d532dcd14168f4b047b0eb31113989883a84b58893986a3214325345057ccbcbf1f250a5289b345353997852be42cdf2ad48d195f911a5a26ff15348d4726cd7a4a22ac99b1d28e7998614b4d9a34750cbf35d2b88a9251e1a51e3266cc417ec755d63489420a17cbfd594144789b639fe8b97f31314a5608c14c53931e32949a289863c34f920d1722ebf1f2b326c89b14b5798478824495236a5252be4d1314cd45d5a1f275334d15c824d4748e9298b1e3a173474e4ff30d5714b54d5d98aaea18d15f91d22516b08fb3aab292892aa5393455ac788a8c7d92b3ed3750ccd6b93254d2b9894354cbf7f8a1b04b346460ad55d4a47dc453115398aad7123298bce962633928691bed5d1fe63dc4f351a3a3362e9723a7c9ae526a68c90e898a4b44f94dd1d446ae44d5346511a594b44dfe44c1a279525112946b6bd1c8741c4654238a26751aec51ae68ae53724abc922ae98641cfe62bfd82414b94959a0753156152583634762eaf (by decide +kernel))
(b 148
(b 161
(k 5 8 7 5 5 17 0x52d5735d82bf97e569a31351d0714f86bccf94dd1d4bc18f233ed1f35e969ba3aaba0efd (by decide +kernel))
(k 9 9 6 7 6 25 0xa294b170cd61a9e7ca2f0d11f61bd5071ea48a6a8b94a2863283c4c246271d09341cf948c1461a2e7a8869e6b0a0aaeb0d1721b4f62a3a8c9264eb2453e1a29ea9c5d07a3a7244a3e62a0a23e89648c533cf99a9473cccd41eb2c10a3992c153591a784eb253951d868b9494e5f32320a8694a7d90d6290d4985c495428c2248da8395e6399b1312e6389741d572e4f5629270d5151d6490d60889b252341cf38b9f3411f64bd57416263d9565548326b391230d25f0561833d86468ea3dbecb95e55a648978a931d865cbed4a1434b9ba0e51c86c5d399196d44d0d0f652ab539064aa5991b5869dca8a5a7297aaf1354d3532547ae841d3a3fb0d534dd5d579454dd271122e8f9e631dae285ea3eeb20a561b4c976483ce32888a15262e11f799069535d9e86b0d8228a910d3a3847d8a679a6fbacd2d373d57214b8bd8435d192f4d3326960f3a5c5ec2a3b05054444e5a753a7a0e04583a228fa1a8bb0d4f13932572564f5435863169e79d2cfb31e4629ecf14b7daae82a3e8bb5cb9324ac9ea67886d2e9e3d60e911ea7da9ea14c87dac29ba2eabae2a125ea3a6eb941cc98e9176554f1453d54f69917234dc9924d5e246d32a54535d071aec124d05474f9a0bf43354210da0a474f5c519605f2899174bd2333452e9e0c7799343326cb733e26226f3979a6079b1e9e97aae69c4e729b8519ae7f3349125ccf55e2f0d41d594158219c86ce491b5d3745d07628fb22e91ce46d272a6a2ea3a5e7cd2c459326195b5741d7248d4d4e4a54bc4152f6ba72abb04cb45d07688182f34e4d3a7a8eac9af0d2270529ecb2268baacc334414f899724897e8b3458233996619a6c5275192270724d3757826ec7a7bed078882dd8e979a7134de3b15 (by decide +kernel)))
(b 87
(k 8 8 6 7 6 21 0x2b71314f9e93d5ed172cca32fe8263c8cf310558d4148cc741cc13cd532b25c192b38991391a6e9592e79ce489a56a390e0d643ae73d8ba4a3f50d414914dd2b25e7221ca34145162e95a2691a4a5152b44d232ad5754cf49c9134ae835b27a95ae622d31f2499133e5a25c8d124c972e56a2265a9a33941686958f31a29d2853231493415a660c7c2b59a6b9a650856b35254098648a6e24b235c4f353cd73353d4e82a5fe8eb4cd753d5b88926a18713fcc72fd43414c5444ab30d8218f2368a0e21a629fd2548c638fed11d49d24d0734e2623a6bc44591e4993ccf9334c195888b4c7cb050755cc524d2b20b133457315050926f37e869a84d18a98286a2283a2719 (by decide +kernel))
(b 158
(b 104
(k 6 7 4 5 5 21 0x3ecf96197298a263ed2e45d115b4f553cfb51d8330c8bd9c8b4dccb19e8f973233e488a47431f2f3504919f68fa327998a6ba5dfb4b (by decide +kernel))
(b 140
(k 6 7 6 4 5 10 0x1fed34c433e2e7d91f45de6c1066b3d63454b9699af2f297130838b944e2f4b4bd57187376999711 (by decide +kernel))
(k 9 8 6 6 5 23 0x3cd0d54cfb1f2cd45cff11347e0aa3a928b986889f2a192322691987053ed114dd17524f9a597a1f2a797289ac298d2cff66a8c0cd2e4ff1541c95274f511748cf98a98a7a94b8fce5821e645d2a5f93229ef562c8c79c7c2450d91ae4f99892f4548ba3ec12b4c57d83ecc647be5233151f4564a314b92b51517a5c98a5a862c5d5337155172c52ce2eb1d15251225496a3fa5e2aa97b14b52fcad61bed31022e0ec34955d45d5528e9f1d4ad4e59e7ca2b230315f6ff4c51754851bfdf256972a5888fb45c955543ed527ca955d22254a468396a4462a3898ac32b488861c1cf945c5ac56624158a19e44926adcc672aaabab915262a2aa2c94a3a2acd2fa799531f0c1829f2f595855e2e92b1445d2f9ca3eab92f444a54c61a7da46c10ada9ec59cae51541c45e9697aae5cab4ad972315792744f14b83a2f314e55782cac6089a428ee8395a8f952993d48ba474989b4c2e51f44c9d3e4439af433cc444f991a86629e697a588bbe55b3cc305595cb145cc7c7ca5da634c69b0c5f11f436c62fb04a923ef94c888a0e7aa1b5551cd7564f344c172d354d5991a2e89b169e0a3cc5a6b4b04d77d83ec97629ff4b067c5d8a91986067a2c6769b0d4f98ae428e3ef99ca92fd03fbe6468ba3e7f8ab9e6acbe4415172da229197a7cb05462146694a7f164b91ff1141d3144c930c348946b19fe4ad7260886c8d134ac45d1345a64f53ce62c520a5cc7da614b2344c5f0a9a59a7117ed042cd8a22eff495114153917292d3ca0bd47aa232b24683a56ad86b56e825dd579c95713107265051249d516463792b55cf38b8ce1525b216273121a979feae98a6582aef665a970da0a564e92692a622cf573ce0b1f699f2c9 (by decide +kernel))))
(b 136
(k 9 8 8 7 6 22 0x68aaa61c4d2f4dd1751c7fa5c2cf3153d43434759196a8c90e978831d6ca7f9f2c755caaabe119a3dee5eb18c311e97bed1d9ba1a25e6125d0d25e89ae44bdf682a1a83aa55a1f689a5ea14344192254ab44be26b957d1d9c94b51eba3ed13928187475cde49724aa5a736757463ecea15150d91aae414a3abe4babaaaacb314d51d0b5afc4c89ce656464ad41cb965d2558d05107989867ec8cfb4ae2ed31fe5c5472acb34e4c9117adc4d4131c89cc4adb44ffa5aae52e563ecbf61833dff4b05cd55139798eb78a9554ad1ad1d2e5975be6e44d8244e7233ec6fb41c52e5e55aa6a3d042aca361a0b230ffa3a27251133f4c3a0a7263a6e7db2651eae92cac5fa0a98a567dc5da6c509ccc696a19ae8e9255ecf935d2f416467fa0e51d5f4dd392fc415f6479566597e83d2d1d9594728ca5a8eff0a5bee633947483d652f08f59e628b8679263a93e9ca82ff5d55951a0a8ea5e61aa523256a5a4697a6e38be42634b9bac2adab28e898ad49745d354dc5b4e51d9593797a46b96993126216d98a9f4b59c579bbed2f48c7da46a791268c9491b1417ec77dd0d070204bd3460a5f9529b989722e54a62a4b2b2ded760aaf15 (by decide +kernel))
(b 140
(k 8 8 6 6 6 22 0x44c3fe2697d2d574c4cb4dca5a1aa9860a1a9cac2b2becf51eb4b55d534765e4bd65898f992852ccd5fe8ef9958aabfccd3ed4f4c49f5252b65c60bf62ed30a528cc38e97232cc395926ab9f2979e6255491868125d1729425c811dd3a52a8433ae42e5823fd128e93a991fe61a4cc94aca59fea992667c34cd10d4d4ee97a3a9b8aea9a56f569c7c28d2f34d82b8a6e68823eb3474de563ed2b4b97228d9a41c2845b28c9755c9b264d747ec260b0249a62f332ccf54cfb86a2715 (by decide +kernel))
(b 138
(k 9 9 6 7 5 23 0x1e63fc5e1a95d2c3ec7d9fe1a46824d125491e48c3547416041ff4b5bd05335f66b90d1ae558a1224ab2656f4ea8d052fe460d750bee6e49537b88d753d9157d25275e629e7fd04a150c79a972597b1c4da9e97925a397e51d4f5253e17ea58d2ff53ca56192f52c9194ac33cccd092a95feac99a7f24e82d30d27faaea58f248d1756a5652c45d9a61a464b94a4e4f350b4e1a3ce4a8107dbfcd750833d47254bcd327cf34d8ff4bcc341479a792595867a850d5f85197e7f6683ed476d1344da9e959ff254bc6b96ea79564bd132dcab50c4f9f68992ea1a6e97a3f4b11744d534bcd250a3e1ae89a2ef3abb02559fd46678799224d8f32856a679566bc4cfb4dd8e4bd1f25d371fe899a479b35a644cfb45cd362c346bc167206b9e71345ca5a0a6e3499e112ffa9d2416682a9aa48ba64226ffa99e73926e8392ec51e6c718f470699f641a0eb55ed57226a34dc7d89d63a6e1489251863becb28ba84c51a741b8863a84d3314aba3d525ec1662c11134bcc334e1a25f233ecd3535571832b7c8cb14b899968fa2ea32562571744e728fb4cbd1a68bc36624e4adc0834e568ea2e5ecc6c2b91793e4bd1177da5cc5a5a0e524c32dd4732ca489941e56a0a4d23126d7049a8dae82aae9297e97a3e65be58ed1 (by decide +kernel))
(k 9 10 6 7 6 23 0x12b989aea1c14f543498d6cff41cf315b1e731554ff20e2665a6e869f2105a39e6629fe7ccc6460c598c7c4c5a313958c533cc32a461c4cf58ea0e3e592c70c58b9e62cf134354f3ed37989f23e4508ff98a47131f34325e98bed0d8f8344d733c998f98a86cc4f345e8e1f268d1d5535c47e6241c4c47d6d8993b1d63a8c30cff8fd940d189a8d0da582754255da313434f96388b98ed17d845cf32dac78992ed122eb96784bd1f48d8e4bb450d3258a026e96a9c8d2f5348b55da25cc4cf9b2ce491a9ea392e599eaabade7fa0e0f363abe45a4648c4c51c5c899f691cbd2b41c89a46c351da264d0455e2644d2a3b90e79a56a9a8e92ade7fa2e24662c4cad98e1e66f4b85492e95629270d8f84495279a0e50a1a559fe51d25594ff62c8c224a94789abd9fa4c89f3ccfb2452a09744a7d6662c7c18a8982aaa91a1b1302263e54a7c9118cc544e0b170c382a8224689274953163e8ba272b055a744d224225569b32cb382823d5259c150d2158ac907ea2e8fd8d7116cfb8290ebca6e89882c8d1345c82a26c54dd578eaaa86992498c924c2d96a558618eb3cc50c582a26fd95ae662134fd14b2b6649fea595662b061b1f0b09ea5acc60b2320b2b263650917a9fa4e8c72750d2acb54d52360a627daee1237aa1a8f9f67fb056567867a6263d6d1f4d5236289d48d2f33d313ee2f1311f594c560ad3252268b8c56492679c767214b256fb54c92a8c95d5e2e7ed1d2f56df2d3 (by decide +kernel)))))))))
(b 138
(b 87
(b 149
(b 137
(k 7 8 6 6 6 18 0x129a3a92a7a730541c1fa82c64b523cb727e8e34431d1661c645b2d54e08caac7ba3abe4f96f0558861a9cab51d8a2c4a752cc55f8a3be6b614f054dd5c3e68e638c32af0e83b4c51cc57c9025496e58a7228ed16399a568f32fcd72ae32930c32dd8263c8330cb7828af0b (by decide +kernel))
(k 9 8 6 5 5 20 0xf9344c3514689968b4e54f204b12dd1127255996409625ca226bd8c5156e61a7b2305a90647a9eb127525658b529cfd618c329c61a4ccb4f5f241652cd20aa58d114e913f4a5a8e85c8c80ad58658814e3ad5c9118c9f45c15236b8f352d36c104ea853d2346d416025c880b0d82629fa6b865bf4cd19a60b135b91cdc3cd0b234a12bec32ac35a2d3720294abe2e92739116b74460a29c6b51d590439a46b51ed29a9330123482c4696c71455a57d404c153d592051182ab6284c53e51105aa8602c3a590529c930165430161b3543306c63e616bf0ea4988130dfa1ad6e6585ad14d74e822d8f45524fd16d392e54f25d4e5e41070b4049d4dd8649972a9d15252174f35d9a2174516b2e60af320b5356525588514c14a55982a4a7c99a4058747091de6035b1452dd866b96268a731f0c7829056190e4da9e9623e49c148598648d0b50a6eafb35350b54dd7552d864d9626bb0461a9691a6a23f45334d760abf59b18a2a9650bcc147339e6aec315750b34829f2cb42d7f1905fa36024e8a56199a4d8369f3013353204ebe68a6698f4b19a62ac64cd6c3391e336ca6b0f9b19e63ce96a750851d652f517a2996f954858d4f80a845093541603455885162ea12660e1434541d5994a2203ca055948cab5097a5899763445293163a2d51722e6b22eb1aa691a9214243bcc3cd2380d2f16a7016a81a3c154f524712fe8a2bef354ef2b1a4c28a40942877c8f27ea0ac51fa3f507508da628a1b1a96b14457208f80b34247194e56a8ba22acac480ac69c92e8ba64a9065c5c9929c9380a32b93ce3ed3 (by decide +kernel)))
(b 148
(k 8 9 7 6 5 24 0x85879d3d823c99b1321a899864194730d4f149609135153932d428c99af9a5a172302ed5d4fb5a96918a59e631d5b1348e8a9cc1466a5c29f4782aa69ca1a2724d9a282d2d871fe46859393cd05464b160aac28f4b24c9b29de656abe66a0a51ca786925434a3a6ab3d2d7f9198685afc41692ad97e4da728695615682dae9e0ab86a0b4729cc3294b946452a0ab116266a1ab7a58799828c90ab7a9a56972a394518ec525cb77cd2e474124629eabd2d5b32d0b5a4c379a7256866ae4d151cc52b60b43059b5cc324ca32b69e91aa6a1cdc639372fe171118a9cbf4414cb30eae889fa9bc1c3ccd73e4b155cbf0bf86b34cb2468599b4544696b6c5ca78f92c5052e4a724af32b68e1723890e8295683d1e26196f31f34541cad8b92388892a850d414ad3f5119c9399bb4c5acd330d0b8999679a8641dfb1d (by decide +kernel))
(b 146
(k 9 8 7 7 6 21 0x29ef914686a02618c585936c133480852e274157d377c856c4d592c5328883e511a5a7b0b2966396232a9a9ea1b235048d30c71405822047941d3766ad40f98ba3e89ce5411c69615af914b31d9b010cd809f28b13931cc1809f2a3918f9335019b8cd5889bace65a9ac768891b1cff2c6224060e0fac1335012c4f34da8489a86a3a0e79a0248cd13e4a91f54f1f29b9c8b14c8d14347ca1ac526d072c49f40582ab044de680d2df27fa0e9ba16a187ca0e869fe55d1d7f5c4d1405826194b66afc42e6e5389b9ae63c2d826585669632ede539fe9bc8e0283c6444d01869865a95a8891346ad666a325384fbe50146429ef94362e83a334b9b83fc8d1f45c93445134356228263a6e9193ef94347cbcd523e50128452e03072d4c344c89c649ba7a34b2d5652c9f2accb3cca3a6ea5a9e49c04cd4c9233cca729e4d8a3414f49195a48cff515623fd32a79270146672d3 (by decide +kernel))
(b 142
(k 7 10 6 5 4 20 0x2c50525c9d28d1168a02fd2029c98e888acb4c8b4e4d11621970169d8eb620ad328cbf063cd58559cbf80a2216e9abf4972fec6a4d6d56404d12029ca2263b2c2fc97b182fdfb6331eb65baad360a0d6d1f019ec8d075acb7a3e117ada8c8b9aa0eb5a8682a7af3091ad7394d5fb13272baa26aca6b0b0d23c95732d7248d42163a497253c8d36cd (by decide +kernel))
(b 137
(k 7 8 6 5 4 17 0x246489ae8fbe41a30b26c572acf3316468fad6a7ce50d50c282f32acc157d3d1ae68af4b52dc19a7cd84c19c9a30507fb0c3463d3e46051ad5f3395c4d70a759cff15cb71d4b16098e6b0b760972ab1864149f6c4b159d9f3fd4630d22a29ec275f2689565b96253a6e3f4b1412f549534539f33991906b895a8fb4c3e54154e0a7f9e6668b5524cd3f67357 (by decide +kernel))
(b 133
(k 7 7 7 5 6 19 0x14f099a69e6a7be54516265956458b55993a4c9a2638c73452619a4e98f4b4358631cd151cdcb1a8635d4f61d815cd3927acd19c3367b4b31d6f50e8e7f8629af3d50cff31d6f4d50d489114f55a9bc8d17 (by decide +kernel))
(b 131
(k 5 6 5 3 4 18 0x10151d4d63569699168c922b1ab266a1a8298e68d2d43 (by decide +kernel))
(b 161
(k 6 8 6 4 5 15 0x14f65a3e60ac65fa2263ade82d0413965ac5fea297e66c8c1ec8ba9ecb2cdaf29cc39185094eb51015167288ab2a787d2353d9aa8286c8d8208fa8cb5334a153e0288c8d8e5fd2c31ccd8fa4737 (by decide +kernel))
(b 171
(k 4 9 5 6 3 6 0x4d997010f95a855b063282c7cc7 (by decide +kernel))
(b 139
(k 8 7 7 7 5 22 0x29f230b0a9a8f967013e546b59350b1264a17fa9e7965ca2dac3193e54ad2369014d4bf21e8b113e59605b58cd780a8a82a1b235cd4f5ad356689ca7a88c8cbf608c1b2cc3147015356b53ccd434f99bd2c162b5b4de63cd1e5b94652e222d652e224c9f2d365a6c4044047f29d4d66c8d37a5a2c34cb74dd352fcf3a58f3b196f7c8f3b582e4f252b4c3ccb7a8ed380a2335a79aeab0c4a82a6c04a39aec191a6e26a26b4b59cbf6090166aeaa6c8ec75b0b99eac6a0866be55b32c9ea92b1c44b1d3ca2a9e7fa7cad2c70d91d4c7e96a6b996d1 (by decide +kernel))
(k 9 8 8 6 5 24 0x28e53c450d14131dfe55a1a4b94f3956415665ab74729c97b1bcc7ea9a1e74b1acfd3349b34d4e32ccd2c54d464613054b1e69e304cd34d4f3f57a0d65bd8c80b2d4b0b6359fe66a9c5894f61cff29c6b2de02b59e85bad4a5b02172162b53cc05813059a8f85ad257f674574347ba7bcc7c98254a3253bf5450a73d9967e936ff29e7eb16658d331ca529cfd80a8b4da085acf42e4cb5aa834529d0135e2252cfd26cd3196296afe2d7359d1f798f34f8d65b8a5a0a9eb04fd34d45bcad480a32b196e0f27ec051f798fda6d06720b1d04977ca0a53b34405fea3ab247b1c7f99ac13f4282cda394e334ff58a6ca087eb1c97524cb7fab3394c8a09fe9cac49d1fe9c94682a9ec725da217a5de8e9ad8c7b111479a24887ca3d113468e234a3344a12fd7718f11273053d8b6405113cd2c4ca82cb1194f53a62982b761815d9b4719a6094a3ca0a9ed2c9b0a52e48f344792fd67a59ec13965d6c5aabaa09a251d2d8e9ebfc9f16a63a22bba0a62b0c29d9a9705a9c4b9345627ca225198a60adc30ca52c49f14d454659629a62b2d6eaf9fe59a6a53bf5164453d32cbf0aea83637ed154f1e66989a589368297ec7041bf4f92468a80adc7c9873516f6728a4896a7ea5cd755c8c16ba3a6b0132d0d1863d93254c7dfe4f43fd454e60a5594f6692ecb19632d3e4daccbf1197e87b8095a4f85ea8b412ae7288b4c272cfab656d150d406dec71010ce55a236369d4d434b731eb682996c30cb66b5e4737 (by decide +kernel))))))))))))
(b 75
(b 133
(k 8 8 6 5 5 20 0xfb2d531434871ecc50a1525235d4c56b9723ace4ab1327da2ef307db5d7a5294e5f956913fc16f194f5825c9623066a919fe40929988b32b4b129d632328393298c1542cd1ae35cff4d94a3ccbd3da562f5563346b99aab97a6295a6590e8ec153ac71825c8bf0b3669fe7c9724897ec123d425687fce4f316a9bb36ae3fcf3638f28e90aa318e7da1a3ca4c49a4652858e625cce4bf5c52948cd74ad83111aea1a2e7fa46948b9434bf50a6226cb9888d74c59a1b8da10e36912d7286ff4acbf1830515a9b48c3cd3283b3488c7497a869b8ea8ea227fa4d8e8b (by decide +kernel))
(b 149
(k 8 8 5 6 5 20 0x29e989231cd4354c7b6699ecb06697377a19523388354cf904dd4df2a1b34fd5b97e39bec285825a8fb668a132c65bf4fb3e54a55bcc5ca02608b5dec99274fb2033741d8717298c5d7a3e421e5e9193efd3cd4241d962c5013e4a72a4ad098cbcab405fa56ae43cc79a63877ea949787d3ed9a55c143f57307498fd29ca91b4ad32c828f230902609525894222f45178fd38a32b914580a6233c8f3cdf653a6ca58f88b956499526d33c9f88905223872947d2648894b7b0a4c059a82a5e8890132c6b44499c385fc051152505aebf433c538fad2b991e839964993e559e7450a14c5877e963298eb4c3cd6b29c65880a84ad29d299ca2d9a2a531344414d1336f71d55d36232b13328cc04a923b11528f30ab69a6c7560922c708b609526599a7c9f614e7d96af332e864dac6918fd8f8f3558c126cd13ec6b24d8ed7 (by decide +kernel))
(b 131
(k 5 7 5 4 4 13 0x53e2f3522e9bae6658f65594ead4c452ca0a32cb14e49a2c9b97ad6f34a55714180a525fa0b43 (by decide +kernel))
(b 142
(k 7 7 5 5 5 16 0x5ad8e02f311f50cb630e9ac05112fe4697996ab923798a4ade5f99a55c8ccb55cf345b1c7988b8cd34a849aa62992468ba6279ab6b930e63d35454f4b0a9a3fd1727c931edf6aecde0297853c045c4bf7f99efb8883fccf7dc44f354b4c828d35c9a329 (by decide +kernel))
(b 121
(k 8 7 6 7 6 27 0x1391ff5f59c9aa7a669a634e824d9f6bd0d70ff9cad50d564cd1fe25ab341a5859d2d7334d16ae9f24d9f6a1058e03413ed9acb04facc4b33d82828f6558159b7c0682335192c55d264a526ece53d6d054f5a71f15b1ad611a49112c8558ca52e50d61d453e4cda59962ae305632dd2d1f5ec24d012e61a8fa7a6bb2d45a09194f5013e58734d45538a0a0b630f947d9a7f94ed34d8509ff4b34c9332c216ae6599a49c35454f51647d0daecbc34d053f5466386b21a5999a82d5cd3a5826b418cd2d1634c8b4d882a0341658406b6d32cd6b35d878fcc47f8d73342f602ff59ccb0cd4c4b9658d60f2cb2cc6b3fd7a53941b2cbcfba5aae8fd0c1013e59b63a581ff49c58c5a6c8b29cad2c4abafc8ca54bda63fd4519af95f84d60291d2d9698c5c978fe6792f4e8cd504fb45d4245d2f4c50a56d2729 (by decide +kernel))
(k 9 8 6 6 6 24 0xb5a654f132b9cbcc704798eff27e8253c7ca99fe51a6a28ca535d3563a8209f4d6971154ccb505a666a524c47b0cd4c5a64445ccc59e7ca6a8f21ccb2a6b7296a324c26e5c98d9b1ec937fa6b3916e67996142ff699f29f07fadc7329d82549053fd4132d9a0ffb1a0ccb5a93163a445890e82a7a5a8d3414c76683fd9ad35c8f932cc7488ff2e53634d4a1a73751ab63efb07ea8a7c9bc58e02a74a54f1f280ad417b0143682b69393e4fda2a9eb931c3c9465386e63a52d713f11a585e8cda69fa1e4fd3e94f410bda09fa53cf47ecdd111292f4c5a099eacce42f4a1a094e88ab47fa025fd4f12d593da6486a949f69880aea7ea0a17286d05053c8aa94b345c95286a8a948336029caf4752b505444fa52b4cc72025aa7466a025a98e9934596284fd32ca50d31eccf20d421423db359668ce4699fe53972ad080b35966896a2d90a9f5cd1145832d9a8b244bf304a326ea2a537b7dc8c3fd4591a5260a626b8cd53cd719a6ba2268a8a9c866d65452d63ecb58cfb0d167cc4ffa5d0c14ad335e963f4d30c7c05a6a1adeb99234f35e467daac3ec872fd8265880aa6b9a829ebec404f99ca8686a7a7ea9e40597234bd354a59ab882da72a3335357f87ece4f953d0132d56272a6c8cff2dd6b4dd2f4d5295c55a47c23e6f4d9f6670a5af6ff9b966669fa26f4b53d3d33553a290e23e9a84b335374b3ed731f74f20d539c93e3fd4f2f4cd568a2c0556a309ac055348d72a7a6ecb2236b1fea5136197396694e5297288be453e732911f446724f9972f1538094f9ccc5a717080b362e5198f57 (by decide +kernel)))))))
(b 136
(b 133
(k 7 7 5 6 5 16 0x5257ab8a529b98a43939678915596a0812f56e9b3148f29c7f2cd065fd2ca1926618e62c4fb12f61a3a7f9f69d5d49354cbfbd8d7476ae30c61966875d4b12fc61d0d23a58244894ea848d1a260aac8eafc989d4a71ff2555c40ab54624458b3d7124d2930cb8a8ea32acd7142234ca2994b4d97e958a10ffa5a6ef92c4c556a1d16c7 (by decide +kernel))
(b 171
(k 4 7 4 3 4 8 0x14256a75372dc82905268ca539125ea4b2f (by decide +kernel))
(b 107
(k 4 7 4 5 4 7 0x246112c332cab95adf7b (by decide +kernel))
(b 142
(k 7 8 7 7 4 16 0x19f234ac8f24c58a7cbf4bca927aff0b11ad36c59867f9234bec65f95d6f1f667a8ab59523385aa02478fe67bee7a97a565fcdc5ca729e9f62c6d6478b95192b34a5e54a9c33c8f5a9565fc1c919a630c68ace54aea4dedf2351891dbd7e33cb3275625045253951b0ea997efb2467ddeca948a0e7f858a6e619fe5fbee86c7 (by decide +kernel))
(b 69
(k 9 7 6 6 6 25 0x7dd8c91b0d313fc619667d9fec114991a6a7da525fa023ee622c7370bf8b8bf4f8ea9cd2dfe11780cdd2f4e5732b297a5282c8d8612f7f94f4b418fb26e18665224fda5a465a9239eae69f5287da47174a5254bca509ed2cb9585494962e3aabe8297e47af6b5ab697bfc91d6491a9d5a262b915aff1fe8f1ecab262871d5594960e1075098a3695230d5b33d1751ca95c8a732cab30c5c912b51b4a914e4f9f64eac54a57d472dcc656d3069cbdfeb8a529c98633cb71ec932ac4bd07509124795ac3958978d29d15c7f224f991b1c9199e5390e9ba627f8a159c8ba5e338e2ff22e25bec15cad61c8ca3cac6199f5928ec199e1f67f4f8ea3ed2b808c3ad89ba2f4b7f87fc5ede8714b5be62ada46a713d7f9724c6025693195c1da634c6991267a463fade83b0cff638fb098c5ccf2355b565236996e27a9eb930cad3fd669b (by decide +kernel))
(b 149
(k 8 9 5 6 5 17 0x7da1c9d41ef74747d2f097a85fa5494b4bd075a87ea857e2a4178fabd33cbf32c4e9fab128ec106d44ab25393e5f91eb54d81b48953a8efd18655b050745ca920a549363697e102c3a1d052fe02b55c929524b947cab17ca3a2e5897efb41c51d532adfa8ba0f5f52cc4699a27d867b4cfb2dd83a5867956d350cb4a4d4a4154b0bda5a46c3d3c4bd0750afb592dc284d1bda4c34d4255994296fb34d6b4bcd143a0e52a2452cfbacc94a5a9c50931565433ecab2dd2534e962f66c60cdd86c7 (by decide +kernel))
(b 82
(k 7 8 6 6 5 22 0x262fb234f9214bf31571404833fc1f701344b7235865f95641b044f5317fa3e839523da525accb23ca314e33cc533a1d29565f6197171319baa61fa3e31abe67ac46596aa9304a1564bf0f29a97e9e982ac9527c9174bd362c4f92a59621cf9928fb47cf74b48d3e5cb4c2629bbed237eb1a7c9fec708ba7a97bfc9aa4a5098e2e4a3a297e94ab29ebed2369ab47da02629824c5016395a91 (by decide +kernel))
(b 72
(k 6 6 5 5 4 14 0x112a7adc61a3c6b1729f29cbf2025ca53230c3b1d0d2f3fc2dc9f23ca7618a727c4f9fea7adcbf7db043049c98ab9ac29d2b53509b224c560b0e4396256cddf6605294dc5d53e46c7 (by decide +kernel))
(k 9 9 8 8 7 26 0x13d4054f18abaa52b915fb1a7a51d975dd69184a798a9e9a931ac93794bec186fbb1d0cb1bfc29e02a293e30cab2fd72524478c33fd3e628b730d4f1f50d254a494afc837db0422ea3a266294843af68fa4b4702e50e4fd86c6328faadadf375185ea62a989f24ca344ae645e829cbfca7588314cb4f9471747c1c68a51aa4c356e7a22ea3cc52908ba1c7ba3a8c45d47989f25ad5347dff3d2a63d9feb14d97e0ea67a9d67ac85098a4f886ff1733d5ac3fd5f30e724f517172b2ad55d08f98a734130e8e1373927d4117280cc4ab53c7c0fb98da5fe1659aae5494f4bd1fe9d18569809655c44dcc5739c85ccc5563ec518c63dad6ff4f84dbec5246d314b98093ea31498f9e450d847fafc8fcf587373e44da7a15c9ca7aae8c23ea8260a3ca93f451a245896a31946399523d9829f7f94e7513e80828e8ea0c5d1f5acc152531618eb251f7290b930ca71d5053f68f59050d1d397fa2e1ff6d4c5723a9f29285e9fe5ca828733d3583cbe964e55d505494dcf90574bca74153e5f8a75dd293e505acb0e46d30a32c49ccbd41315258f97e3a90e098b0d534e9674b13a61c156f34c275fe4c49cb0cb3a5a8c51e629cac5352969c9464e56d53c80912a32730561ace58cddf63ecc33068650e0e08f80a8c4e69692cbe46c712f41646ac8ae9ba0e7f8a32fc694144966eb113d8fce4c756c404f234936525414f4cf19e4f91e54936a34163e978572fd2f5898eb58a294663becf74b0a31471f564c7a597e91a520bf44a52ac9526399e3fbed2392a5e2fa0ac311e3eb02548fb08f506971f2fd294bece2f851a0b1f0b5505178fa6a6797f4b17dfe61ae48fa4654956978aa3698658a9c7f8ea92c1da6ad (by decide +kernel))))))))))
(b 73
(b 125
(k 7 8 5 6 5 15 0x1fa92a72671fd055758704d99e8ebbade6184fc3946a70f94790e94a0a798f94054f1b59e4c5291f3455749e11f5cbcd29594f90feeecf86193e4789ca7027a39862f9f22caf3a7a7a5f93f0f2b01fcea5eb35674f433e1e02b793d7c8b19499e2c49ead78743949595292c65737 (by decide +kernel))
(k 9 11 6 7 5 24 0x8c9eeeb1332cff4bc14665b4552345022a50a9c86f488a3284b35bd325891a2734d52529565315055306b12e9a38a262d913ad9667f9375741ccb5bd1f8c881202b530c80a445ecde71314a920258a6456c85899e651996218c3c492b3cccf28c7b2accb226431e682e2553bd8fdb78f383a3f1918680cdd3aa1b1c790715368e43a9e658ff4758e1d8f65586597a53c64f92046b1313e68e538d67fa0e6707c2ad5b53a4b1fb1ad60c34f60240a622d96209b7e9f2828e74d1c45b32c52aba8ea4a9fc399c8ea0a798259864d99e024154f2f24c51f33e1d634d6329484798b4758ca14bdf226305284b158d52a71727c99e7987ecc4a13e48f4d898ae4a92d4c5284f9259566598657d053e525131514c34a5734d9f26299692e1cce870a6ae49496267b4899475015dca12a4b14bec70720282a3a5891952952928992248297e80c64b12970ec707c9426713d9a839fa3351d41e5e3e67a1f32f2acc3cf98f3795aded301a29b89b1ccb50e0a3cac669a6e7f025efd619e66b8b72c60a30e6e4697e55cacff061ad458a84cd0a5509129b9ac8d162ab2fe577b6381f0be2387ea0ac999e874049f11c4f2fc32ccf87a397719a19cf344a3a52a02369cc1faa533d050fd7266a1d4e40433a7ccf2fe6e2c4c341501187874e58f2b1fda6b784bec72b10595a865f9fe97b1d198382d1bcf32c50d0d7474bfbd956a3b12a4ab60aba3c157b2fcff56cc3b78a7162689f48d2fcc542a861624893250c16564156f35882a335783a1ac789a2c25e9b9a26196b1931451d37524998c8d68b5d43699a46a3a988c33e55d292baaba7d1c4c54e8619ae62a3a66a84731a29116639a648c9a2b116250ade51a1d17054358e3cac70b (by decide +kernel)))
(b 105
(b 148
(k 8 9 6 6 5 19 0xa7c4d173f5313350532d2f41c33646618ca38882d04c12c5720723d91ec321ccb2ac5d50a6e97a0e142c34bccb929d41faa132e9e66a4a6389aa825055da4952a132c1634ba4a4b458ba62838a730c3e4fda7a62334b965d2e5ef304dd9b4f31d13509965497224683a274731ca75c4c382ab46085170f132e54b05cd2ccd79ad697991a2bf54283a0a1c4438c33368a83a26a10c12e46eab31d7a1faa2ae51358ab2296afa0f499893153cc51fac72ad5b65cac2277360429d9e5597a918badcd2361acaf932c4d69e86ae55950a0a3348b97a65c35654154522725589134dd252270da0ce42f5421f69b8290a574bd3cd494c4cb149a3ab29894e65c15731d (by decide +kernel))
(b 149
(k 9 8 6 6 6 22 0x16ac13ec6093ec52243e8b958c651d40489a4a628225f655da579184ad314f9264b928e7ca3a8f808565053f466903452c4ce89d1d9f58c2a59a4097258cde32565453f4cd2c51333d82bd1e61871747466dad47a49495cca4bcd7d449494753251d4541eb214ba4ab28eb0e6a53eca1fa619493cd17475366791959514474f3594b55accf732f57214745ccecfbcda7145174fda5a3d635ad750fd5f8b69797ab908fa3b0e187875385399d2f2d4752f57261d4b3ec4c51cb929d17338fd978fd47a95f24bc4f2e63e4ab2f43f4d4f32ba5e5653218747ad67e95979a5ec33349f41a934758c80889be52f535354073a7d9e65ca9c7c847d168ed5935ad99f378ca8482a3a5f96244b3ab9a8a4292f10579a46c387eb9a5ec34de32c70f93058621d2f11780a5ebb89eb2982cd0f997c4d425e84054ebb89ea4a84bd5c8f933e6e1fb3744eb64bd3753d8f3926e838ce8e98e3151d4645654f3e59a6289f8e97e6731e8ecb0bf5ad1d564b10cf40b360216d35565725aeb629d073054a22d754d4a154cbda382248f2e587169c3d1e0abd28535b2821a2e04cb36d3050b5d4e0b4945d75c3a974765cc40ce9f2ae0219ec9a6d7730c3ed3661a2f4b23a61d768e30c7eaf25cb34b107ed249961ab236a3a6296a54846bf466a25723f563310fd829491b4a966962414b1334a95ca6a79c640c14ccbe6282a0258a3a9b12f4f66266a928ba3aa5538fd1177ea9cf356d599c88ca0ac35ec572ad1d2c58f1f (by decide +kernel))
(b 152
(k 8 7 6 6 6 21 0x79c7d4120c1e7593fcc58fc154f435070a0d6ca9566c61fb47a591689cbc19b61a39525898e58c47e8e79d2c659789f898fa0ce6182868ef3414cd1b54ea998f1f41d137e865bce1b1910e2a4a38294e7e8142fbb1d1d494f5415763eb5ae45c98286a9ea9a967d9963cd2f163799feb95e63e44ccbb2ce42fd2fa3a0e2274729d534e60aa7c743ede6a5a0aad814579d8e8e63bed4b4155b4dc04146a1b5a4abda3e658cb27c7f29cbf2851f496a60b5509965edae9e13da39feaeafb014346353d8247501434cb2fd72528526c6b39965a69ebea8231c05e697c5c51d394054930dfe2d7013f54f067c062e7ea6acd2734b32d617dacb37 (by decide +kernel))
(b 156
(k 9 8 6 6 6 28 0xa597201e4fda7b0cff5097ab5d2d7580c5c60a02186a0b3545101a4c5cc544d7a27d133e480b0ccf2267ca9257232808f946579a4a9c7cc5c52602f3508c5d25ff23296b3956bc9f65d561103591477327c186a38b88f4645719ccf2ccd74b041b34c352535504ffa3aee4f99e296fd3349f3cc85538a347a6c3fe967b186ab808ff868a094148ccf0129d0dada271f0fb8093e4ca820ae4cb3646b587fd2cfb5ac4b17d7754e2ea7b2c589f6a0848d46b5bfe021ff012a4c182a1a146a179861d2541315f22323dacaa4bfd59a9a9ec703fe925e996b58bd5ad73b3aeb013362e87048cae79a24459e69b14b48d37491e69d5099624665be491a2e7faf47f9f29980a1a5cc7fa8b23566a6334ff1134711748cff66e1cab51489a8ef917a869fe8fb04434cb2f5f2a922e5eab68228e53a2e0dc797fc054544d623fc282bd51d497cc4d53a7a33254748f94e28253a6d5b7e94b5ad5329c4dc4d820f386a7abd7c941606ca106b5a96bc983193e4c58290d1fd5b14d2650365458f94751f45d972f2467c851c5d2361a3211667a937b3eca9a7a86a928b9855f50d265493f517585427cd2c165a5b22a1809325497aad7f91f48cad1828b5948f89f56e467cb347f8c2b2a82a9a2ea590e8cad6c3b194b2969ebe4919f2cd65860bfcf91ff415ad1730cc59792f3ee9e292594fd8fbfc4b4bc80c8d4f202fb5ca3b37 (by decide +kernel))
(b 142
(k 6 8 6 5 5 13 0x1328f3f48f9e45be465262e539175c8c258cf2ada8f3516129e473d1724c867644c74d91655a7a2e45198656b342f4cf23e933d7dcdd07 (by decide +kernel))
(b 155
(k 8 8 6 6 6 18 0xff48c465fe30d1758e46a49f6465492153553ccd4bd06f947c2fccfbdab647a7a1476361cc326d6923df60bd5cae2b4d3549586960bfa6ad622f4d585865c9fab491f92d2d3da283fd0e46a3e4197ea314d1ff6b33946419faa11fe7b04497aa12cdfe8f246f9089465fe4087b919f25fa759a45cb2a9323292fba7814933a6e32ff4960f011233ed96b98b648d8632c7d66827aff7da47254d52f3368e17a50bfee248ca5bfc66a46479faa114b2c5fe66a471f14643887b0ad6858081d48b3386e3d996a7bfc7e87c95ec65ea3e67a1a808fd304a147d0d406df238ca7c9185b3ed2516ba48ab47cfb448a5a4aff8c85ae9651bfd1ea1136bd0b14f4fe5e97e5aa6456e46b09f74f296919622d9566699e5e97eb909b7f9730780996ad (by decide +kernel))
(k 9 8 7 6 6 24 0x29e3fd87cb9fb01305450c380b02a296252a26c728a30f132c279c65f28f87180a9e19b19b785ed2ccb5bcc540567470a49e67f5149f15e96bdb020cba4b342eacd65d3cb0d6d45a39ff63079264b92f4bf11f2859aaed1cc723e02ad186668a7c069a569e6a2a26232c3335faa705199f195255d504993f4f930d87514b191a262846947ccd3f68e2028fc8c89a3e86c642851391ae74f24689ad67ed04b13354e4383ec89604fea32fc589668728a9f17e3fa2cb50fda497ac0a8a8fb0ca7a3eb094e5091fa0ae451949a594b65a6d6b8bcd408f27e83636056d1cd4f5351966986a2a267e806b6366b2cae3048530cff1562f4cb61cabb39fa59c057b6062e51cf34054e032cf34b7f9871756d5348ca758e6a3f4f333c081a2bf68ea9a9e3f3d05ca924dabeb59fb4b8bc1c1834589a2e618a7c5c99566021693354b26e2f0165a3e0f266c5cc73ed0744ca3d1417acd809f2514992c4cd604a52a62e83b2c335fe7ca8ac0a963354731d5918ec351581918a3be62613ef95292344d473cd4ea1079b35123fd331fa0c94638619ac9b2c4b933ca7136a5bf5428f8ff3354d0ffa0ab28fa7afda381b43368e53c14ce0fa6d3e0a131e1a9b569731aed63cd2327c7f98666bf51658cb52f28fc1596898ff1fe66843536cd1ae829eaf48b050bcd0e9198e8bb2d454945ec4df32f (by decide +kernel))))))))
(b 99
(b 143
(k 9 7 6 7 6 21 0x7cbed2f44c7db442973154df6899a29b1f6cb247350ff35d7b2664615a5092254becc5344d77cce4245f64d94e272fb7f99a6b8fb8ca628d05658618af9a0a934b5bd35919f69b835d017fa4b4b5255d505354be622628356501a2865296b79ae9b26491a2426e470d34522246689f4bd15b63cb54bc873e9ae9b97a4069a629a2f92970d9cb04828224b5a49330141561345f6061c0696a299723979314748748d2f32cf99b880c8e6a52ca697d5d4917c9fa9aa3a474d73354d2f4cf91a841824dbe62640646589a2b505096aff35e0298a6a8ea5ecb2467ccde7214d9cbfcf94d452ca5515fe66987238c87cce43d5c47135d13119a58f99c94a619ae4d1436d1af251d4911fe6bb151a9d1869883e67298c4e96bd81aea32de473932d0514ba3cc451d4580c7444e47354eaac1665ba756a4755692a1b570a13fd49919573fd6a0a151c8c28cfd33e474b55e72468a59a2b51fa868a32ada2a3c8d734dd834316e6b95609d82b0e461fb23bd84ea8a7e9a2bead705aba6a5e56b345355754506b33e969d97841a466ba759619cd72ad353ee732b (by decide +kernel))
(b 134
(k 9 9 6 6 7 22 0x7d0619fca389ca4bd1135f97aa7a333103e9fe263998648d4689131a5a328714e0bf313e50a4d946d7094aaf615ccf91954fa3afa297295b9365f94b5ec1f682d730e46832461133fd3179a84bda5aaf3526b01263071867ca8683a162d50eab97f3704126501a5889a850135d6624680a8546252f3419014da6e14b50bcc835fcbc588e25e52985aae4a65e8390b35cfb2e74950d0755e6e29ca7ca53116b495f6919aec28ca5a86a89142bf26e26910913ccff5ed81216827da92a6a6a1f6b9a33474d5298594b2157f33d0b0a179c6531978d73ee6f390c126936358665691342c912267f922f92b50151a5eab9135a8c34052f43a0e183319b9015b57e48d395253755d9a124872fd751125fc056248cb9a164399e7d94b91adef35c537246859369b96aad1e67da6f398c87fc8c30d069cae6a155d0742c5888953d42aba8226cff23cc331507131f27512f44b5d0a3cc405fe94c8cd74dc91a6f1941d968b (by decide +kernel))
(b 69
(b 101
(k 7 8 5 5 5 18 0x2830126cb3ab294a6b6f1670cd3560ca380a0a14b01414b13f4d12fca3a5bfd1d0b49e783534571857b2fc919e6b9ad262be48d2ba68c143fca235936469fe96abcbc5ba5f3741ca58163056694af350d23a3a0e46ab72b (by decide +kernel))
(k 9 8 6 6 5 24 0xb984794b199a8b2aea4a7c8c3598f9a1d2c3793668912a08b330c6f1fcad2fd1a18cbf2d431b0c20d734d4fb52632f330f25335021154a3ecc38e8cd30c574c8c12b58a1e64ca931934562524a5af65b5e498a4aff4bc8ca0ac343868c14bf4c479c6525474fb28d571316240a9260922528a5379564d8a4d3ccf26c20b39a4c65294d59a28ea319a51a9e528ae4cc049cc14fd6182ba053525e7994b41c04c13e4d1202828af9a33956ef7497fa3b2314b3fd1992a46949254a52f31599358a5c95234a4a2c389b3fcad4c8b156cc14652f19a4698a608e64d9868ea660b0b1ae989326294f918a348df6a19fa42e3a0c38ec1499316af3714a44a323494e23ac39793219a275864ca532f315373edfa688619ae4da3a6894eb5234998283358652a0a629324dc04d13ed5a3cd5619af330c9b35c829e6678d6628e77b4397e0be2950e4152394a32f32ad6214f5e632f326c4be3291b0c182a7264b5575e64d98705899475ac62932a4d5e172b16f79a3a46602689fa14980a525890268a9a46933052fe569b97d564c12449b85c1c346da26a4655c142613ed7b60c05b689a6b0a18c9a2a7264cfc388ca8252a5298a72a1cc85902f9a2a1304b21c892368d14089d4ca724d1a4b14760a14268db44654148de72f26ca4aae95c14bf25687123a497eaba8c6baad738088c899224bfb6b02ccbf4c11746d2af1d328346322c54267a924395644cfb5fe1d9911934562464d150c145884919542aba0e2c6564d8a15188ca850e68c04799f641936558d2c13e8d1475293058a344a335cc50b52ae2697a0a509f4678ea871474bd19899ae9b142a540448e26bab023590e80aae97bfdf285 (by decide +kernel)))
(b 66
(k 8 8 6 5 5 17 0x1f468a027cd2491a5668b2d1d2f432da248d2b809f21fd3683095b0da258a0265a175726297a3a44868bec6182afc8d0abc4d2f252bebed057ca625e85ed2ca497f231f73755d072ac5ecae02c108998a68a84f355d052f5f21f6b12fc892dcf94bc2cc9b55cb73e9827c94f051ae4497e5884dbed0ea180a742932355d0742d2b30d3144d7d3e91a12f3eaf56d2c429ca526e4655a0e9ba56a2c045891ea2a248d608414b77d524344f9a2a9252a9e20a5bbe9f58517953e46aba8a83a576d2f53b190c30b2308faa125e828c2d70c2a70c23e962832663244ccb48ccf2c4fb6898a264c3524d17c8d116253a851980851531104a750c651afd03ea8632285f2ba8d732cf31851d42c592fe0a20c892698a688f31ff23808d73452333d2f42d573e66ea3 (by decide +kernel))
(b 101
(k 7 8 6 6 5 19 0xff91a62fb53d4b1a291cac35e9e7fade8ed05070bf3354951e0282852d057996ea18d30197a0e053a38862ba92b9c04a950cd148cd7959297da16244a535e6e1a28e99b234c52b0d17fbed0b4de72142b5344414f395cc537112b7b5c6b41ccd272fb42c95c96329d (by decide +kernel))
(b 94
(k 9 7 6 5 7 23 0x14323414134c54e9829b891cad35604912c507304f334d24619594743ed9a5fa7656609ae8385fc766e8912b26d074dcfb8ea6452e46ff296828a6a6a9b13750a3b2b3cd0561cbc4065ea4be4183132dd0b48df29596266a3a5498b2903f69f2341e024a5828e98b411f230cff80a826282b27fb0eb6aba6f019785648f61c06568ea5339035d43915c47f9ae4de1d224cb32b08d74e54d41ccd2474f2fcff3ee02548133472de2643a6e7f9ae97a6d612ac30cd791a5643c0583250f97d97e8395294a1658ab452e5e899852453920af33ed251f58211f4b3386090f010f32ae0262ac4fd0be5620a6bb066e30617311f685883898979352554a8a9c87eb0c35494fb35c7d42e56132831ec81225e644d05154713ec8d2a4b1558419564391ec891a9c9f47c974812c54616271226aba0e9ba5661bf5391f66208d23cde2e8c679aae1a91240a844091219b2b35e4631a269b1f6478fb1867dd2d6f55dae52de69c8fb30cf318698bf43595a0c7d9e658932619ed2504d9e635cbd863da6abfa0e9b9f6169acb0e57012a69c9e680ad25f8809ae4da7a4a439f6ab079de51a40a4a3fcfb33602a34e95b19 (by decide +kernel))
(k 9 8 7 7 5 23 0x2762697be4d10a1c4cd73054504ed958151d7328eb9a8e27297ca62fb0a7d1d398990b9799a7f834626fd234cd42c9d98a3b050a52dd81524a3a7305898d1979fe27244ab2b2a531342e620f92d62697d2e6a8e81474789bed2f92a6c7da4a51d2585a6a8eaac44ca526d4357c913ed0b9882749194bcd0b4152f26c97bfdf268a3abf18228e6ba5e3f87ad1035bf6627cae694a729a83fa364a1bb0626b7d0444d3aa09fe85ac41acf9a589895b4b4be264d947295493fd454c42e956a725e8960897bf44c5e64dab2859055f5141f7054a54d4be26835253a2972f5064a42ca71ac89a0c89a5e9b2acfb9a8812a50b3053114b97bf5493ed254d673190ff6657b1145955c8f29437a59f30117397956809fb0726235d3141d3a5299a8e8c31636520aa5af6b2eac26305496cab3b04cd7dcdc66952a49f2b68596bf3951d490feaddbd357d8cf224d12fd251fe23c912247f20cabbddcd49404519fa3fe029793935c7f859f5821865996f292ac6196e598c67f8ea85b0655a8cbf0ab204c589bcd2f071205818cb22549626098a474c32dd5705055c4d873fe729ba6a9498a8ebf455af61573950cfba49fb014e85d672bcaba7d932a0a4aa32fd2f13a60a5213a60d869668c144e4753ed4f4dd354a53aba8fefd4744499a2fd824e8863f99e55c0537230c12d59ec384391a4097e26d6f194e98a1cc912748d1f4304b2548c1798e24cae6259f62da0d4e41cc557549345565153155c98b05299c8335069d5886bb045358630d822d956a7292b99a244d452acd153d7d48d312de329d156c52c453aae94936adce5fa1194c51e415493354eb99561550eb5b0c2dd8639a467ea6a9799e9b244292c33ccab4ec74534916188760a8a8ea96032b (by decide +kernel))))))))
(b 171
(k 8 11 6 5 5 20 0xb747c4a5354e542c32ad17232ff244a514255922b9079cbd254d4ff47d42d71a420cc58f92f1fea117aa7ade26a9a1655972464d14e529619328bc145a9135b99e488f36b93135cd30d1054a44d4c50d2ce27432324657b434d747d05654f997a2f011fe4da1a558cf29c7b2ade6bf1fe82a9f3718245a86658a122d4332e9623ed730cbd2fc7f97a349867c8b730e3e978ff30d171332c4ec5e0a1867f97ea18ca6e10d41c64232a719d064c9868e972a15d4cb8590b46485a2d5f4c53747d6acd (by decide +kernel))
(b 66
(k 7 9 5 5 4 21 0x10135c97a9c9f0a723d425e97e4f8ea4c962be96e345f36f186659ae1ff237c9628ca0235c9f16e6899e5f91e80a82a3a6a9b90e6ba876f3c8f9294b14053a98947978a735cc50b9a79febd21d31525e63ed173cd1763 (by decide +kernel))
(b 143
(k 8 10 6 6 5 20 0x1592267f96e679aef916b1f34d56445ca7b1986adaeb2335e02cd066ace025e5173e4d132cab918466bbf50d1236594e6b96e898a6b14cd0f989c3582a2d05051f28287dbe50d2d47dc94ab2de26b3a2ea288c95667c8d71524fb2ccb1b2d3920ad77e9413048c9f6fd2e50d2d59b3d18a809f62f54d09f2f58659c0582293016687ec8d5656a3248d1732c7b2ad19ba8f91f2b38ea9c9aefd3367a9d0b77f99a92afa7eada659a23347b3fc829f27f9967e9fc4fa3a9b3716e6b945599fe65cbc2c582a499a4c97214733adeb730df6809969b8829f680b05fe97cc41febaae78f13d6f345632ad5f6ba6f43 (by decide +kernel))
(k 9 9 6 6 7 26 0x3cc5c855d3cff60ada66c5d652ea9a89cc6582668fd80860a9d1333532272a7ac36d435415754526acda4c8c3ed231f3652ad828c8f94068279c94669fe9c866c5ca7434fd405593fd4f047b36c6a2a9f4127a8bad586304fd504bf89860b0d562722e6828cb351353d66434ff5b8a094e86c8d132dc139b2c8e02cd928c1344b929e7f879b0d8259c5ccd4666abd0a2bf66a0bd80a2ea7a32319fe6735c9d2949922f4d4144653d59ec64ea2ea79fefd91b2c5e9961495bbe4fd0bd8b96665c0465b5e4648c8b9233ed7ab9b064a2f6c74322628e8699b133f6e62b2c145d4f5e9963f517494cd4e83359e5996e6bacb133f60a434cd414fd1fad7a18f95750da48d72fcb945cf956886c4d7b5dd495955920a5fb3491bf5e7291a2829367f97e272cf3ccb320a872dc629a29d5ecc445d314154d59435d312f583297dcdc8ca726b99a80916598405397e91e68b1e56a9c5cacd7a7c8d7564ff335251fc1529a99e322ce023f4cd4ca53652ca45cb65995abd799972f094a0c8f344f9514ff26e8b9672dd234dcff86d258213253b0cb74a4489f268d24a2d94ff2522e6ca4ea32cd5e95b0b (by decide +kernel)))))))))))
(b 148
(b 156
(k 9 8 6 7 5 26 0x3e426602c755ca92c463b3445e9663a1aa7a8431d6248b25050c71ea2e869aeabc4448d174acfb35c919f66ba2ea3a592b48d05639268b08f914c724d4e136a5c05f64cad6a08638516f347565115c69664a1a799f653c7cf961a0a4389ec44f92c50595826ecf4b48d694ad5327b5727b5f048cae9b5cabe4056651a825091f5397acd1f295a6aaf992c320e2e17a2f4cfb99867c94e1e653dad3517d2bab82f4cb58562a0d2d6717a7852e1aa72555d31cbd2654f50466a8288ac4b329efb3e4c34165ed30f550480a224d9327aa827991a5e7d8669eb1f4bd8e6b917aba0a31e8644488a2ea69f2a7b4ca955cd74165799034cc761c8d4d26c8525c8953e029b9ae829f24f4d78b88badb014c891bd4d75499258a7423ed34b89ec5d594049928ef529c80b1e4645e6e7ca8248e0a48d4f54d3759a1a2b75748e86af22e0c997c5da6639eb1d (by decide +kernel))
(b 142
(k 8 9 6 7 5 19 0x192cd57466a94970a5398bb2f12eab15da3a5eb122ea699280d3c55cdc2ad053d5a61928099a41a4c7529cab34cbda7586c71963da9e9b96e3350561ae2af1499888c9cd4f97a6e2eab20a597a0a6b986415192a54ebacad8f5658e57bcd4115e83a6e82d0c959e64acf3a4aa6abade62a82202668b259ac4c530cfb11f2ccf24ad1f58ae5491418094a64a0a9108c98aa595a84a4cbda623ea7a5ed35c5412a4b154d465050531c5faae504d380a9262a0b2b57882b4d41839053ee8745 (by decide +kernel))
(b 87
(k 7 11 7 7 5 21 0x17315d175a55b20a8bd1d35504465e6202cd4448cac5377a882a6f194469e335055fcad070c98ba3e14acb2191747d592686659a22ada0e9bd0c2464558a9e439e6b3966629422858610195b0283c6523539220a3dee3283cad6f3cd8e30ca7186293e47d3045891f4acb13eaf27c952f341eaeaf92323280ad6adade83aead357d4760d6755e8230d5731d4152431e325ca860a0a769a9f4788a8745 (by decide +kernel))
(b 81
(k 8 9 6 7 5 22 0x15d889967acc5191e430da663c7c874dcfb45c26ed38b91143517584bd919960a561c5cc74c5374ed3c30c8b98a9e5fa2f2f04663e88aea50996b4b0d4191ad69ba5e47d194347322d3d32df69a8828f246abb754dd4d4650d0aeb0e468b1f6cbaca2f4722e538f6d714f3d461ab6539666b957175252f47ccf4de0282d0c052d25834f8ba0a98ab229e98a3267bd6460737ac8e8245d231727aa1a63986a133ccd3e66aa388b1222897269b1e42aba8b99b4916d053e5472865ef30619565b98e98d1df6b79e61a6fbafaa63ecb730c8cb34a5314b93ce4630c1b5495c58240572fb3d466962a0bcc8311f30ccda5891a6d3d53cfb4668e419e652b4e2e0c37dc05050d38fa7aa798e79d1c0c380a0a5e9a65bd2df6a15055397afe45e8745 (by decide +kernel))
(b 84
(k 7 8 6 5 4 14 0x11754e566bb2cfb1f69133c29ccf97a6e8ba1a82962f3192799323cd4e4899f230d77d84e8b64ca8266a6f4b5150597a0e22211944582a14e94e3ab0c50986a2bcccb41e5619a65d1cf30c933d8659996798cd53a8212b88b0cf33369f4b31646c7 (by decide +kernel))
(b 78
(k 8 9 5 10 5 19 0x40428ec36999e5b92f4b0f5adbcd43126798b77a8c111f445824cb1c793e5872b1f67aaae4ccdc4accf47c9369a02599e634c79265ea14fa5c651f132d361cbd071e67c92b619627a88b32c1e4994154f594f963b0cf53ce9723060a0e79d156d2652369c5c8388fa46a1404a74bd0763b24285867aa9e838cf8b8f9414c92acc258a44619ea3c880983191e4f54c8a7b1cd3588614890164a9479a3e12b4dccb2ad1fa5c654363a2ed7 (by decide +kernel))
(b 162
(k 9 9 6 7 6 22 0xa12ac80d9414739956c3478cea732ca394e65880cc58e0d35cd4d2efb06198a95574b1336b6f305fb35e6a999632cb34d497444a7bed6d119a5b24a79f68fbcc79d242cd69a58b34599e2f9f33d1e67ca7ac89929114f28480b2c64c7d492f4f3a5b343ccf92f696c308b28569a59e66099a3cd8614e7341a95a717296a980a5286a6a5c45f6669eaa79e6d3a3b1613169beed6bfcbc464b747d825591724cc311735a2cf91827c912439f6c9ad66592e97a8460a3e979695062e30cf925d42075a49064698a2cb253524c0ea720222e7964a6a47d41829179eaac52d4e4aa7a668de65ad244a8214e49956a12e4c930632a513145a2e8f84345c875388b95c834c51f5098a45cc552ac5a62c4c125cf32acc2a92a53ec508667d886499364b99aa70284e70161a0a07360b0c9b3354e58c7d8f2b41c334fb8ba2263a0f430b93d5a647e623c98a638798f6d331ccb3d562576827c87dded5d45c6998e619f662cacf34d5820c360c645c9f2d33d46998a5398e0ded331d632b5e8c734cb930cc53d50718ecd18617ec52c4a731da747508c927a8ca2e65a62d31d4f588aff23 (by decide +kernel))
(k 9 11 6 6 7 24 0x5e55d0a753ce6aea3e828be3798630ca74dcbd6b08ce4d5f232cd5ad4e61911aead2465112adea3cd055269e5a62f2b41d590e66ba9eaea0a618509632f2acf511966a0ac332d4f3ce568392ba1b1c48d1f4d986415195ad41202aea8261ad6a721c8a1568890ed333429c9969996a0c04b74b839aef2b23234d4e9b3344657ac31a66299a65c15356392359834d1e65c7cb72c47f22c9733df647dae55d237984ad8311a1869914c7294cd50ccb26c61d1cf386888bee6e30d1f3353733d0535cf34369211f8ca229ab4d0d334b3137235241614f51f0132646b2a6a2d34757c52d5e5686a927991f1e58ec3064b4e1a8097aa3a574150d6b4ddea44430c1e59ecda3a929b996262c734df66bc7c1154e639e608fb0e334d4450554d5d16e79996aeb1e8f234d4186c7919f688d0eb20f553962ac99e86b4cb72cd4326228ea70a122ce6b299311435a66bb0c0ada9d92f53e559698b63c99a3d559589f66b852a858218e509a644a9445982508a13052aa7035a9ccf63acc10ef5639a6b18cbcc95a8ea09e70597810ef3c396eb332e2e25ed314a5e92f45d5d50859ae53135cc31ed8a1493d54179cbd4e4bd31098966f397e1cc15896f0d149404bd5a65f19014ac32e692d38bcf414a669e659b4e2f35415110292c15090ab4a9da65a4f925e3229e225bcac97a2e5997a4370e9ea0b430799accd4062e95b2c64a32232d37aa5682a2e4da223cd66304d35e8f53396e324f34051965c8e9f4b (by decide +kernel)))))))))
(b 149
(b 156
(k 8 9 6 7 6 24 0x274c39267da5e4c622c70f530c41a931951517978891d4ab444f530e9625ea5c6532444c94e9194ab4c22e538cd4bab679c65116998eb113af901352bd162e88a46d312347da665bd4c31ee9634cc708b96ad331e3e815ac934bcb730c7b6692f0d32accb4bcfb69cb756e474d5dd6b5254555cf344663011a6a7a8263aa67c9f67996e6b83d622d331d0197986c50d332d62b0829e3ec5a872324e02b28f67cabd0512f5a6aea598e91c4c7f99a6b8539f2a99f69bc4455d4e8fc5cb533488ae2b0c4c66a268891f9892ab169834e3f17444f544cc535c44df27a9ae91ac67fa9c4155389a3e7b5782bed398c46033d (by decide +kernel))
(b 158
(k 7 8 7 7 5 22 0x114f5305491e4fb3fcd719a7c963b09e69ba2ed311120b931d4c93e5692276154c41662b4992b120b0745d636983150aaa963135cd6357888abdae2bd315493166a02d3a6f57069952f952d4e8f91f1968fb4cd124cf598a0345 (by decide +kernel))
(b 171
(k 9 9 9 7 6 24 0x11f51c137a4e7d8b47d4366a8b010f3a69a66084bb4d4e515867c91232c30d8250b4c6131d1d668a1186699124baa66396e45e8a49a6ecd51e03190c33063e80866c743063f0541c82c654f2ac80b0d5d699f33110151da6a79ae7aa3b110b7828c32749961cd10c169c5cf50c3a6a2e1a263d368b013e632839310c3a3ab655a3e30dea8bb4e22a7d2c0445366749ad4c345c82a2ea6a32232b9c98893056a6482e69b31444c2a5a9c9d131444c153a2e971f28bb15a62624993a3aafa66b0c5714b596320cd52d351d61a6288c04c5202b763a8b2f1a64c6965488557aba31ca9222afadacb130d32dcc719b010cd184853ccaf475a65b9966396a2d517548d322ea732ca92d54a68d1c79cde32a198a04659a42b4e0b473143ccc1a3c4c28ed382a264bd4c1130553d1369ae5071698ec04b7988899537934591060d1cc5699475f95229ed35ccc44658f012de5e11f4049369cc4a92de22b11315f869c46969b95e222d38f91d4bc98da54f14b80b2d62669f335 (by decide +kernel))
(k 9 9 6 7 5 23 0x89d0531057e4ccd1eb838ca3a628334faaa94260c65313155d69d1c29c2c62ec9926ada8e65b349754e32ae9234155d3fc93344cb34c98cbcc52c47f99aa74d58e0c758986498f6608f353a8e4bc655f1f3e419b4d6998eb2a8e2b6d319a23ecd2fd8e1893a488c24ba947b22461c1e3a9a88ea2ed33ee6e5ec8ea2eb1abb4d22e63a9432d9a63da479dd507a0a5e98c042268897e5b99661cc434e2341326fa7cac26ba6e83a2ea294155498d4d2f4dd611e4fb574c945d4d5141a71198aba7d9fe65a9aa2b1c3ccab8ca6a888f544e62a9aea9199a3cd4a7d889c65112226689689cc53569ac68e56d7748c975252f4dc63953a09969b94ea4c650745c31cfb50537345a1595498ca5e83d14b525e7d8d3a2b347a8b962cc72955351d2f30e2279933310a715d8556d234d58e8b91932d177a97245e8a668c398d3e020ea26c974f98e8bb4c0c153c65315f49b15d1e8b8274a76094b1932498aaaa2cbd7d1d58e3db0cc8ac20d347d160a1a661c65012e662cd069c166254c7588d25430c5344f563a2e31a4639adc6996ea1aac538c2668eaa196eff35c5a9ae6882760a58ad4c540662ae8d3889117f986cb13165be63f4b (by decide +kernel)))))
(b 156
(b 158
(k 9 9 6 6 5 25 0x4663e8b9111ea26d9f2f47e2608997b25f6a78fb9baa6d32622233153488a742e5a6b1996cf3e63e44434c9d88992a69ff1f3cd4f4b0fb32cf91f697a5b448fd0c678679964ea0c9945ab6799f2137873fd2e15d5f0f544572cf2268c9ea88911ad986a72745c93222aac2e4ae7993acb254f969c8c69879b4c973ed4351e3e22679a3e7cb4e5e47cf932c89c5c9922e658b9264a95192e3c9117a9a34b91b144e84db2d132ccb729d5b919e67da6e2e4ff2d63e3fd323fd2e57cc50a3c4e2eafac64d96b112544d9fe52d926596b1f113a596b1923e65a0c47d46bfad6ad9e6a724c993ed4f16a7992a51ed6a7aba47df686927316988fa263fd32afa9ea68a6d2e2e82aa6d3ab83ccfb8fb4cb8c653166856c872d62621489acc9764a3222685a7833e27113cd1f989feb18cda986796aadc4646d397ac4799f2489a288a8644444596b156cf9222c529cb31925c832e2eb92d4a756d625592a7c889c5c9729d8ad391858b2cb33142d562649f2c6ab24cab6d33d66eaf0186d3344a3274957ac44fb45e46a79aea18afb4e62a4aae86a5f01 (by decide +kernel))
(b 128
(k 9 9 6 7 6 23 0x56c8945e3ed331c9705ca8e19b4d8b9668889758b4e3e97bec34cf34bccfb1919a7ab205cd35a71f4bcc7a2a227a8d3558d33cd8647cf647d2f3cc34e3e979e63cd9aa0d14f512f8fd648fc348bb5c8fb0d674b1a617286d2cb5334c36649b25ccf3ed6b56d1197a2c698f328d9a6798e619aecb0296cf699e6659af4f5dcb38ba3e7aa820fb52d72d3345413d4c74bcb1a28b3b4eb3350a3abe79b4d2f8fcc45556ac891662a3229cab57d86bca82464ab2c48b4c84cbd4cd30d79053a64cd7ac652a2843ca8c338c35b8f6953443cac52f263110bd5b8bd5894e61c658e3d4b9344be942988c7b3b0c56662b509b6192e0cf51bd54e5ac4419d86d1c6461ac28cada799164a8da4bb342cf195952f345534d5617aab341a5a2f230fb8fa3259a2e45e9a34c8b398a6bcd11344890fb3ce3eab2dcb132d17428f334cb52dd5332cb145d2e34d113d66a30c6193642b4cc725c6991234d56afc45194d4fb45e469d23e16ea31b4b325ca71eccb0c3ada6e798b9888c33457b31c47cc755c452a5a92f590a750b348cac51791ad6af0b58ba6e7d831d874b918a5c7c7ac8cb14ea6343 (by decide +kernel))
(b 98
(k 7 8 5 6 5 19 0xd329a679a2a0d1c69cc4535f6ab9e6868cfa59f2a1c7d370af33c29a8989aee799964895e61a3a67b4c978fa0b17061ad75b5dcf933caf50ccb889e765069d6cb333e262224bd6ccf7d94fa5ac634e3e3462f2f20a44d1265a829bac28b8f32cccb22e539eb1307aadc7c8ba267aa2244d12a0b4c39a5d43a598e2acc945c7aac2d3113559a6b0996c741489d0d5f23 (by decide +kernel))
(b 88
(k 9 10 6 6 5 21 0x59947192468ec45571a663aaf2f58d433ec1fed322e325cac69aa8634df666d951732c19a5e9971991a22a7a869b90e7f826e266692a65c8c873fd373cc44d178cac24491957c9991ae5a634cc7334a2869af51156d6789c8cfba5aae3466a232d33cc8ec14ff2dd131196999f5797d1c09b2aca38bab679ae4b51367d8fb4f9723bc644d9f6ada5c26d7ab8a64112c95c8cd8c89b4ba9c5c9fe9569843bec7b226ab32cabac7436387fb454d2cc892549758d190c4e1cfb8cb342c67fc8d467da26b909b3fcb53ee321734d6485cc5ee20cfb8ae4cd538ffaf8ff5c4b94c92ad3a5c7c23a89d05172dccb23289b4482a268cae43da9d4391aae9a9fe11917d138b9325392a3d855b44b51dd1329d8f2309969a5d4328e8ba9a26ccb66ab3638fabc22eacb4caf534998f9f647ccf3ee6a14b3fd1369c7c433ec8b0f363d1e5f0d05999e82c8d3750d2f3cec6869fe8983eccb48d6333517475bd1f6392e15d91a971155c33c81474ab254bd91abe799ff1f14d449713ccb947495538a27d91154cf7470ff89a0a91b0a1f679c7d138ca6452e22ab83f9f69b52e3eb58bdc8d572474b3cd533ee8f2f53da6169639374747c638fe8f92eb52cc68a654f2224d92e8e996fb11f8cab67992a4ca9ed32453b31 (by decide +kernel))
(k 9 10 7 6 5 21 0x2463d93649a6e65abc3fd5e344cd44c9929cc391b1c4c63288a8a7aab2324ab3d531799478989b4c4a14451327cb32ad4e6188c9462dd6cab32c5f1ed5949b4c1865ba2e79c8cc921d5744d5e15b5192a8c96a97b0f23638f34b888a2ec5b226495648cb361d7b2d573898ab4a8f6a1265a60b1c8da264d9d969d0f32cc7b27d1261844d1d26192a12653a137119b92e3351144c7b1863e90e468f69d29d3534d8efb063c4d59aa99632e6e91d0c4e946ada9a2c75b20c3d0fe6694e0f70ebdb1c9718e2e6be4c9ea61acc1869d63aae462cd112e4915847f8cb3f8ee63946b507fc5d4264a74226b326c914462e4fa9c45f164c8eaa4abe7aaac4cb0c7b6990d0f951a463e70e9d58e863456322e88e1c3d0b38ba8e3d986d31a64e96e9731df74b131a5a3a63b32a984c98f4b12a66b0e44b4c8ca0a69ab71d4d68eb2825ece44e8eb902d6228cd1df6c755c34e3241abe59aaabead64b96a7f9974b3e63e3ec7da3e5ab4c799f6991117db1cf99b8c723f4b22cb9a1931444d157c970c761d1fbd85cb4de69b22c1174747cf322251c99448c2b2ded72fb02257311465a679ac69aaa74b97869932979af4b55cf932d43334222b969a0a669527c996a1d1e2e4446889d1e6229b1f4cd3fcbd0ab2d47a11ab6d592e799167a96325c4892f112f5525cd2c2354e4456a599568eb4c52c9b3ecf525da25c84663f31698bd3c9169909751b2e46cf (by decide +kernel))))))
(b 154
(k 9 10 8 6 5 24 0x11f4bd535641a70179a6288cdc8fc8cf91e689a46c95a5412029baa6669012e49125569564d1504c94c5752fd23336c6fb07ac450154d0a6681f6b98fc051d444cdb185a62313b79131a6b13359244df3470d15a62e7f99e7ca62435175ac25e028fabcc7344f979a0e88d5c8b9167f92e2499a6b9e663ab2839450b9524cf2248532d0714f5ca934569a86528d3514c3534892cc5f966f517acf1eacb5187321497224c94e8a52e4975a8f530ccf305af1731e020b967c44f3111404d732d553fd46669eb1705ccc5f72fa38fbb285cb4c3ec4e99e8b3fd464455732cff6982268b59da64b9f65ac4569588ff3d4791249735cfb192809fe8ba08f566c5e7a41c608c36599253ca7b2cbd14f69956598b339a5cc7838cb17e2fa9951bd62f0144c6598eb2a1a1a6915eab229c80b2d639ed046995616655986f532c9d8b98e44a1a184911e50da0a864644df34b (by decide +kernel))
(b 151
(b 171
(k 8 9 6 5 5 23 0xa4c45194354d29ac945d1335cf30b946511698c3a588ca3a3058e489f268a96f34451735d9e4591d4351152d1725c8b62829cb5a6aaaae9fe6299226e9645a26d31e689da5620c969c4d17a0d6c1e6bd9ae45a274d8c911a0ab2a2d9411d69cc519adacaa0917630d35ae3f5311635a82a49f220a9b2c626a998a2328896ab5cc54d1e74963c89d7489d043ce3288911aeac51d16d98d4da7471416b8a4d2c85504972951d638fe66a2e86a3e4dc040b32bd76aaa39fe4da922c4c329eb6bda3e085539628f9171945de64baa73d (by decide +kernel))
(k 9 9 5 7 6 23 0x5ec5ceba4f87abbb26b5aa651ef64b8b998becf322f631119e94e8fa269bc8c3ed928999e62ab2b4a92b1d94a3c7488a27410f3a3891d1cbdc7d36c740433e3227511648fe338ea45a625193e18e5b9871f3148b56d6623244536cba6e86a2f1f0ff25d1729ac3a2e37a6d598fb2419ea73fc8725d1788a4429d1730ccf8fa7cf96988882766261d2579335594663e8b931ad9193159355435f66b817a7a94b495358156c14a68d26cb373e5318cb3d177988fd54c956c88a323fc5aa2e4b9175388ba7d429b8fb4c4659ef334404ea6e631f5954faa9e662bed624651150d17106d714d0d2fca314f564bd29aac97ab1cde3298bcc08fa5d8245cc51933c7f7da2e639ea04ba6d7b31919233ec7321d19539aeb318252a9a8c9317999e466462629b4648b21a88e1c88b454f3cc6b5258ec31a27a87d9e6972b2919cd7a23e88cc519538d742898c46921f679cc5229d08b9174c47551abea9c45f7458084b98e839e72345cfb35c5ea22619ea4c56379898c45197dc06824648fa1a8891731335452dc444b722d06509923a88ccc53aa2b1c98ae62331f446b2fb35cf523237a2262a8aa6a6e2b84d99d3e4394e1059897353445455ad62aeb4c2b8ea359311ad62a287645aba62bfc2c53129e3307246f90c33442c542a316cd33fcfb29d7b434f98cabaa2bccba98a7fa0a889011f70d35cff519a6a29f2aed068f4b (by decide +kernel)))
(b 161
(k 7 10 6 5 4 18 0x53e227c9fe3e546b2888cf43d55d808868994e609e7875d6834b13d02298f1141d824ec045fa22489169ec4cfba5aaea39078ecc5632bc19697a5aae1133fcf2b1aeb4b7c9e71f0a2c4596444fb404f38ea6291a8f37 (by decide +kernel))
(b 155
(k 8 9 7 6 5 29 0x101a6a7aa4ab31922e14da388fa7b4767ac658ab6b2c64c57f9eaaeab20b15a4f38cbfe6245e9ed331c146aa8fe3392e4e8a927cb92948988a03318fbec8c86785e9012e536559166d62ccb20cf95dc8fbcd498bc64f54c55d6998e159a58f398c7df6a0834e8eafab288c6505404fb9e91f202fb4443cd05504c534df6c78ed143cd1d08cbcd6a4bc7da663d5c4054d27a67992ff2ad594c4f98cc1caea2e9ea3e7c8cd3ec5299aa098b7b3e55d63c8c8ba825e98a8f9a2156d1505172f55245d2e66aba2a5f2af (by decide +kernel))
(b 158
(k 9 10 9 7 6 24 0x1052d4a3beca9a1a62e5ca39f644b2ed318a678ce53966555473e5a64b8a3a3c2bf79465532a4c5a39f2a3898afa8e9f23232828b755966339fe3c8b50b782a1a5a9e44159e5a96f9716eab8985ba8f317d92e6485ac6464c4c7358d4d304c329ab084da9c5725c4ba0c912e66367125a6247194c4fb45d9b1f0ff18aa787cbfcf2cbd55632dc69d1e467d84ec8d86464f966b2c1317c96f058fb5c589a60ab3168ea353cc925c51e62a79fe34d8a6192ecb91ae26bd041ff1751c9791bcc34c539465899e3ca2e4195f20ca34b93b234c4324c32e55f58e46a915d91a63478881a70d2c4cd20592898629070d799a2a3c8e82f5034ca37ac445197317464596ce98a1b4f26647010c9899fe6b9f34928e07cdae2639abc554c912b194369679b4c7c9e68c9a69316b899a68ca97491e67c9a2cb58e3e80a9f5704148a8fa0c8d2ae227a8f22225c8f25fa33472aab330cc511f67b0aab28e62b2ccd3e6467988b917bb99a7c9fe8291979b0f234b92344d5f56483106c33fc41572b49fe7acc4f3018683a3acb4b3ccab8fa27191fef924ccb119aa96631596798b9614c5204a328ebbc64f38fc5c11245a3dac91d3da602555da3d2cf332e3ea7b4eae15719414cd22ea7ab26198ad30d1919667986999a3f98a4bc8d9653c7d6b57845d855199a6483363298d1d532948c98ac969c7c9348df6069b3e224b9fe64a32c2d2caf55d7f3ce9280d1429d7b2e48692a9744ca923298a027c98a5589b4b952cb119579827ad164707 (by decide +kernel))
(b 152
(b 142
(k 4 8 4 3 3 12 0x20a9b8fb4cd15055346453bcccb53d07 (by decide +kernel))
(b 131
(k 5 10 5 4 4 11 0x3e42d541316971324d1955d4910a638bd5f92e3999a4a8cba7c050d (by decide +kernel))
(b 128
(k 7 8 5 5 5 14 0x1f62d49f2ad36659eb4b17d565a6f310258a1ab48a72be3e917113351f5c8751a76712431d7dbca84972e50d2fd3247d8312cb4df5535dd0d4496919651a3eb90a38fa65895a852c468218e61abe86c44f32669f23 (by decide +kernel))
(b 88
(k 8 9 6 6 4 17 0x3cc8c9e6aea7cd107fa7e9699027d3655b4ccb44c97a5ad489a46c70b3d2e468faae86aba47da248d32acad6a094ba7d6c4e916509560cf4d93e5cb2ca72de467985a885304614593a91c4ca558cf56387f9114fc4c47d138ca22a514b88a1c0f582b4a6c8fae5a623e47d138c92650972d3434b731d4f66d1c6992e828a58c2d325d0588848da7553350d4154f5ca4443aa66393a51d5325c7f31e222dd113ce2645a82a7a1afb (by decide +kernel))
(k 9 9 6 6 5 24 0x3051134c1f289069de4752acc3b3ae27da0c15556965494b334f32967d96ad35e926a4d1c416c61ea65d2de6224a934c1532c28cab4a96a5c902549a628cb93ccd12dd7a445ea65d2e8f2343557054bed5b1f6429ea5299a65decff30d13a38538c1344f9152bc99a5c9f250ade265edf63f98747033d1d9e3bae29f1a2538c1679327f9f2658b56184c8fb13334f932cf53fcc341b1c971f67ca466899755022b04b9524c782956d7a58a3afeaaad6ae7984fb0511564912e40a760a563288a265cd5c5094b3cd325c93441582509720b982b3479a9cb325cc77d96a7f8c12e626aea25a71f17a889a61a25f942aad2c5051269972549a2a9d5caa95349172bda38d131c5cb4d5d8fa9e4b99614679a9cc71613448315cbf31e227ad1c6198eaec7c31cd37c9525c8aecb0f547edec389e63adc972a645af6698ea639473ccbd89d1646c51a61064fc64f3295f6a48fb5484dbecff3cd42147113cd221064f92e439ae48d2d6a68882d2d327c851da75756cd1464fb33c6b9e648ad24c98aab8c32acb326cd123c2d4a730c75ba9a27d94aa334c918f88934469be4c52cd9d0d344da47cad2a13ec3e4553ed571bc69294f344a6420e8f1930d2c7c98a5f9f60a344afda23e4f3415328ca147da0aa91a28b89a9e0fa449471f314f31d4d12fcf91827cb4c7998a4f922c28f92847c96e6299f63655552a5861dd1f1e6c725d552a5a225cd32acf91a267af4bf3d53219747061a0cd1a393e699222b9331f25d6aa7d2e469d (by decide +kernel))))))
(k 6 9 5 4 4 16 0x2b2309e652c64f544c88ade44e8eb29f2c51a64659abaa0e7a863d1c889930d41d8a4b82caaec45895192266a9af5233591eb7541e027f88b861c4519519e683c069f4b (by decide +kernel)))))))))))))))))))

private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro r h108 h119 hgap h106 h120 h153 h157 h135 hred hblue
  by_contra hn
  let c : Nat → Bool := fun x => if h : x < 217 then r ⟨x, h⟩ else true
  have hc (x : Nat) (hx : x < 217) : c x = r (Fin.ofNat 217 x) := by
    dsimp [c]
    rw [dif_pos hx]
    congr 1
    apply Fin.ext
    simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt hx]
  apply hclosed c
  · rintro ⟨b, a, d, hd, hend, hmono⟩
    cases b
    · dsimp at hend hmono
      have hlt : a + 14 * d < 217 := by
        by_contra bad
        have hl := hmono ⟨14, by decide⟩ (by decide)
        simp only [c, show ¬ a + 14 * d < 217 by omega, dif_neg] at hl
        contradiction
      apply hblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have ht : a + t.val * d < 217 := by nlinarith [t.isLt]
      have h := hmono t (by omega)
      rw [hc _ ht] at h
      exact h
    · dsimp at hend hmono
      by_cases hlt : a + 2 * d < 217
      · apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have ht : a + t.val * d < 217 := by nlinarith [t.isLt]
        have h := hmono ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega)
        rw [hc _ ht] at h
        exact h
      · have he : a + 2 * d = 217 := by omega
        apply hn
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        fin_cases t
        · have h := hmono ⟨0, by decide⟩ (by decide)
          simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at h
          rw [hc a (by omega)] at h
          change r (Fin.ofNat 217 (217 - 2 * d)) = true
          rw [show 217 - 2 * d = a by omega]
          exact h
        · have h := hmono ⟨1, by decide⟩ (by decide)
          simp only [Fin.val_one, Nat.one_mul] at h
          rw [hc (a + d) (by omega)] at h
          change r (Fin.ofNat 217 (217 - 1 * d)) = true
          rw [show 217 - 1 * d = a + d by omega]
          exact h
  · intro x hx hbit
    have table : ∀ x : Fin 218, rootR.testBit x.val = true →
        x.val = 106 ∨ x.val = 119 ∨ x.val = 217 := by decide +kernel
    have hxvals : x = 106 ∨ x = 119 ∨ x = 217 :=
      table ⟨x, hx⟩ (by simpa [AtBit, Bit] using hbit)
    rcases hxvals with h | h | h
    · subst x
      simpa [c] using h106
    · subst x
      simpa [c] using h119
    · subst x
      simp [c]
  · intro x hx hbit
    have table : ∀ x : Fin 218, rootB.testBit x.val = true →
        x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨
        x.val = 120 ∨ x.val = 153 ∨ x.val = 157 ∨ x.val = 135 := by decide +kernel
    have hxvals : x = 108 ∨ (108 < x ∧ x < 119) ∨
        x = 120 ∨ x = 153 ∨ x = 157 ∨ x = 135 :=
      table ⟨x, hx⟩ (by simpa [AtBit, Bit] using hbit)
    rcases hxvals with h | h | h | h | h | h
    · subst x
      simpa [c] using h108
    · have hx217 : x < 217 := by omega
      simpa [c, hx217] using hgap ⟨x, hx217⟩ h.1 h.2
    · subst x
      simpa [c] using h120
    · subst x
      simpa [c] using h153
    · subst x
      simpa [c] using h157
    · subst x
      simpa [c] using h135

private theorem solution_aux : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := closed_to_case closed_root

end OMA.Green218Certificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 :=
  OMA.Green218Certificate.solution_aux
