import OMAReductions.R_oeis_a235334_R1

-- Reduction oeis-a235334.R1.H2.R1 of step oeis-a235334.R1.H2
-- Credit: @para1lel. The parent factorization is due to @loopstudioapp (#92351).
-- @tsalderton-source (#550860) also paired complementary factors of 2u²+1.
/-
Multiply the two square identities for the complementary factors c and d.
Modulo the prime a = 2u²−1 their roots have product ±2u. Lifting this
congruence introduces z. A second lift, modulo c², gives a root j of −2.
It is large enough to bound u by c³. The factor 3 can now be eliminated
by a short calculation, after which a gap of 18 in z² excludes d ≤ 12c.
-/
namespace OMA.R_oeis_a235334_R1_H2_R1

/-- Below c² the complementary factor d is less than 2c³. -/
def H1 : Prop := ∀ u a c d z j : ℤ,
  6 ≤ u → 3 ∣ u → a = 2*u^2-1 → Prime a → 5 ≤ c → Prime c → c*d = a+2 →
  12*c < d → u < c^2 → 6 ∣ z → 2*u^2+18 ≤ z^2 → -2*u ≤ z → z ≤ 2*u →
  c ≤ j → 6 ∣ j → c^2 ∣ j^2+2 → a*j = u*(c^4-c^2+4)-2*c^2*z →
  a*(z^2-a-2)+4*u*z ≠ c^2+d^2-1

/-- In the upper range j is a small representative of a square root of −2 modulo c². -/
def H2 : Prop := ∀ u a c d z j : ℤ,
  6 ≤ u → 3 ∣ u → a = 2*u^2-1 → Prime a → 5 ≤ c → Prime c → c*d = a+2 →
  12*c < d → c^2 ≤ u → u ≤ c^3 → 6 ∣ z → 2*u^2+18 ≤ z^2 → -2*u ≤ z → z ≤ 2*u →
  c ≤ j → j < c^2 → 6 ∣ j → c^2 ∣ j^2+2 → a*j = u*(c^4-c^2+4)-2*c^2*z →
  a*(z^2-a-2)+4*u*z ≠ c^2+d^2-1

lemma first_lift (u a c d x y : ℤ) (ha : a = 2*u^2-1) (hpr : Prime a)
    (hp : c*d = a+2) (hx : c + a*d = x*x) (hy : d + a*c = y*y) :
    ∃ z : ℤ, a*(z^2-a-2)+4*u*z = c^2+d^2-1 := by
  have h : (x*y-2*u)*(x*y+2*u) = a*(a*(a+2)+c^2+d^2-1) := by
    rw [show (x*y-2*u)*(x*y+2*u) = x*x*(y*y) - 4*u^2 by ring, ← hx, ← hy]
    linear_combination (1+a^2)*hp + 2*ha
  have hs : ∃ z : ℤ, (x*y)^2 = (a*z+2*u)^2 := by
    have hd : a ∣ (x*y-2*u)*(x*y+2*u) := ⟨_, h⟩
    rcases hpr.dvd_or_dvd hd with h₁ | h₂
    · obtain ⟨z,hz⟩ := h₁
      exact ⟨z, congrArg (· ^ 2) (by linarith : x*y = a*z+2*u)⟩
    · obtain ⟨z,hz⟩ := h₂
      refine ⟨-z, ?_⟩
      rw [show x*y = -(a*(-z)+2*u) by linarith, neg_sq]
  obtain ⟨z,hz⟩ := hs
  refine ⟨z, mul_left_cancel₀ hpr.ne_zero ?_⟩
  linear_combination h - hz

lemma size_bound (u a c d z : ℤ) (hu : 3 ≤ u) (ha : a = 2*u^2-1) (hc : 3 ≤ c)
    (hd : c ≤ d) (hp : c*d = a+2) (he : a*(z^2-a-2)+4*u*z = c^2+d^2-1) :
    (-2*u ≤ z ∧ z ≤ 2*u) ∧ ∃ j : ℤ, a*j = u*(c^4-c^2+4)-2*c^2*z ∧ 0 < j ∧ u*j < c^4 := by
  have hu0 : 0 < u := by omega
  have ha17 : 17 ≤ a := by nlinarith only [hu, ha]
  have hc3 : 3*c ≤ a+2 := by nlinarith only [hc, hd, hp]
  have hd3 : 3*d ≤ a+2 := by nlinarith only [hc, hd, hp]
  have hc_sq : (3*c)^2 ≤ (a+2)^2 := by gcongr
  have hd_sq : (3*d)^2 ≤ (a+2)^2 := by
    gcongr
    omega
  have hz_sq : z^2 ≤ (2*u)^2 := by
    suffices z^2 ≤ 2*(a+1) by nlinarith only [this, ha]
    by_contra! hz
    have h := mul_pos (show 0 < a-1 by omega) (sub_pos.mpr hz)
    nlinarith only [h, hc_sq, hd_sq, he, ha, sq_nonneg (z+2*u), ha17, sq_nonneg (a-17)]
  have hz : -2*u ≤ z ∧ z ≤ 2*u := by
    rw [neg_mul, ← abs_le]
    simpa only [abs_of_nonneg (show 0 ≤ 2*u by omega)] using sq_le_sq.mp hz_sq
  have hdiv : a ∣ u*(c^4-c^2+4)-2*c^2*z := by
    refine ⟨u*c^2*(z^2-a-2)+2*c^2*z-u*(a+4), ?_⟩
    linear_combination -u*c^2*he - u*(c*d+a+2)*hp - 2*c^2*z*ha
  obtain ⟨j, hj⟩ := hdiv
  refine ⟨hz, j, hj.symm, ?_⟩
  have hc2 : 9 ≤ c^2 := by nlinarith only [hc]
  have hlow : 0 < c^4-5*c^2+4 := by nlinarith only [hc2, sq_nonneg (c^2-9)]
  have hpos : 0 < u*(c^4-c^2+4)-2*c^2*z := by
    nlinarith only [mul_pos hu0 hlow, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hz.2)]
  have hj0 : 0 < j := pos_of_mul_pos_right (hj ▸ hpos : 0 < a*j) (by omega)
  refine ⟨hj0, ?_⟩
  have hhigh : 0 < c^4-6*c^2-8 := by nlinarith only [hc2, sq_nonneg (c^2-9)]
  have hlt : 2*(a*j) < 3*u*c^4 := by
    linarith only [hj, mul_pos hu0 hhigh, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hz.1)]
  have hmul := mul_le_mul_of_nonneg_right (show 3*u^2 ≤ 2*a by nlinarith only [ha, hu]) hj0.le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*u by omega)
  linarith only [hmul, hlt]

lemma wide_gap (u a c d z : ℤ) (hu : 6 ≤ u) (ha : a = 2*u^2-1) (hc : 3 ≤ c)
    (hd : c ≤ d) (hp : c*d = a+2) (hz : -2*u ≤ z ∧ z ≤ 2*u)
    (he : a*(z^2-a-2)+4*u*z = c^2+d^2-1) (h3 : 3 ∣ u) :
    12*c < d ∧ 6 ∣ z ∧ 2*u^2+18 ≤ z^2 := by
  obtain ⟨v, hv⟩ := h3
  have hz6 : 6 ∣ z := by
    have mu : (2 : ZMod 6) * u = 0 := by
      rw [hv]
      push_cast
      rw [← mul_assoc, show (2 : ZMod 6) * 3 = 0 by decide, zero_mul]
    have ma : (a : ZMod 6) = -1 := by
      rw [ha]
      push_cast
      rw [sq, ← mul_assoc, mu, zero_mul, zero_sub]
    have mu4 : (4 : ZMod 6) * u = 0 := by linear_combination 2 * mu
    have mp := congrArg (fun n : ℤ => (n : ZMod 6)) hp
    have me := congrArg (fun n : ℤ => (n : ZMod 6)) he
    push_cast at mp me
    rw [ma] at mp
    rw [ma, mu4, zero_mul, add_zero] at me
    have hmod : ∀ x y t : ZMod 6, x*y = -1+2 →
        -1*(t^2 - -1 - 2) = x^2+y^2-1 → t = 0 := by decide
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z 6).mp (hmod c d z mp me)
  have ha71 : 71 ≤ a := by nlinarith
  have hpos : 2*u^2 < z^2 := by
    by_contra! hle
    have hmul : a * (z^2-a-2) ≤ a * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith only [hle, hmul, he, ha, ha71, hp, sq_nonneg (2*z-3*u), sq_nonneg (c-d)]
  have hgap : 2*u^2+18 ≤ z^2 := by
    obtain ⟨w, hw⟩ := hz6
    have hdiff : z^2 - 2*u^2 = 18*(2*w^2-v^2) := by rw [hv, hw]; ring
    omega
  refine ⟨?_, hz6, hgap⟩
  have hmul : a * 17 ≤ a * (z^2-a-2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsum : 13*a-3 ≤ c^2+d^2 := by
    linarith only [ha, he, hmul, mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ u by linarith)]
  by_contra! hdc
  have hprod := mul_nonneg (sub_nonneg.mpr hdc) (show 0 ≤ 12*d-c by linarith)
  linarith only [hprod, hsum, hp, ha71]

lemma second_lift (u a c d z j : ℤ) (hu : 3 ≤ u) (ha : a = 2*u^2-1)
    (hc : 3 ≤ c) (hd : c ≤ d) (hp : c*d = a+2) (hpr : Prime a)
    (hj : a*j = u*(c^4-c^2+4)-2*c^2*z) (hj0 : 0 < j) (hlt : u*j < c^4) :
    c^2 ∣ j^2+2 ∧ c ≤ j ∧ u < c^3 := by
  have hca : IsCoprime c a := by
    apply IsCoprime.symm
    rw [hpr.coprime_iff_not_dvd]
    intro h
    have hle := Int.le_of_dvd (by omega : 0 < c) h
    nlinarith only [hc, hd, hp, hle]
  have hdiv : c^2 ∣ j^2+2 := by
    apply (show IsCoprime (c^2) (a^2) from hca.pow_left.pow_right).dvd_of_dvd_mul_left
    have hsq : a^2+8*u^2 = c^2*d^2 := by
      linear_combination -(c*d+a+2)*hp - 4*ha
    have hh : a*j-4*u = c^2*(u*(c^2-1)-2*z) := by linear_combination hj
    refine ⟨(u*(c^2-1)-2*z)*(a*j+4*u)+2*d^2, ?_⟩
    linear_combination (a*j+4*u)*hh + 2*hsq
  have hle : c ≤ j := by
    by_contra! h
    have hsq : (j+1)^2 ≤ c^2 := by gcongr; omega
    nlinarith only [hsq, hj0, Int.le_of_dvd (by positivity : 0 < j^2+2) hdiv]
  refine ⟨hdiv, hle, ?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ c by omega)
  linarith only [hlt, mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ u)]

lemma three_case (u : ℕ) (hu : 3 ≤ u) (hu' : u < 27) (hd : 3 ∣ 2*u^2+1) :
    ¬ IsSquare (3 + (2*u^2-1)*((2*u^2+1)/3)) := by
  have h : ∀ v : Fin 27, 3 ≤ v.val → 3 ∣ 2*v.val^2+1 →
      let n := 3 + (2*v.val^2-1)*((2*v.val^2+1)/3)
      n.sqrt * n.sqrt ≠ n := by decide +kernel
  have hh := h ⟨u,hu'⟩ hu hd
  dsimp only at hh
  rintro ⟨x,hx⟩
  rw [hx, Nat.sqrt_eq] at hh
  exact hh rfl

theorem main : H1 → H2 → OMA.R_oeis_a235334_R1.H2 := by
  intro h1 h2 u hu hall ha
  by_contra hn
  have hu3 : 3 ≤ u := by
    by_contra! h
    rcases (show u = 1 ∨ u = 2 by omega) with rfl | rfl
    · exact (by decide : ¬ Nat.Prime (2*1^2-1)) ha
    · obtain ⟨s,hs⟩ := hall 3 21 (by decide) (by decide) (by decide)
      by_cases h : s ≤ 4 <;> nlinarith
  let a := 2*u^2-1
  let b := 2*u^2+1
  let c := b.minFac
  let d := b/c
  have hb : 2 ≤ b := by unfold b; nlinarith
  have hcpr : c.Prime := Nat.minFac_prime (by omega)
  have hcd : c*d = b := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hc : 3 ≤ c := by
    have h := hcpr.two_le
    by_contra! h'
    have h2c : c = 2 := by omega
    rw [h2c] at hcd
    unfold b at hcd
    omega
  have hd : c ≤ d := by
    have h : c^2 ≤ b := Nat.minFac_sq_le_self (by omega) hn
    exact le_of_mul_le_mul_left (by rw [hcd]; simpa only [sq] using h) (by omega : 0 < c)
  have ha' : 2 ≤ a := ha.two_le
  have hx : IsSquare (c + a*d) := hall c (a*d) (by omega) (Nat.mul_pos (by omega) (by omega)) (by
    change c*(a*d) = a*b
    rw [mul_left_comm, hcd])
  obtain ⟨x,hx'⟩ := hx
  obtain ⟨y,hy⟩ := hall d (a*c) (by omega) (Nat.mul_pos (by omega) (by omega)) (by
    change d*(a*c) = a*b
    rw [mul_left_comm, mul_comm d c, hcd])
  change d + a*c = y*y at hy
  have hi : (a:ℤ) = 2*(u:ℤ)^2-1 := by
    unfold a
    rw [Int.natCast_sub (by nlinarith : 1 ≤ 2*u^2)]
    push_cast
    rfl
  have hpi : (c:ℤ)*d = a+2 := by
    rw [hi, ← Int.natCast_mul, hcd]
    unfold b
    push_cast
    ring
  have hci : 3 ≤ (c:ℤ) := by exact_mod_cast hc
  have hdi : (c:ℤ) ≤ d := by exact_mod_cast hd
  have hui : 3 ≤ (u:ℤ) := by exact_mod_cast hu3
  have hai : Prime (a:ℤ) := Nat.prime_iff_prime_int.mp ha
  obtain ⟨z,he⟩ := first_lift u a c d x y hi hai hpi (by exact_mod_cast hx') (by exact_mod_cast hy)
  obtain ⟨hz,j,hj,hj0,hlt⟩ := size_bound u a c d z hui hi hci hdi hpi he
  obtain ⟨hdiv,hcj,hcu⟩ := second_lift u a c d z j hui hi hci hdi hpi hai hj hj0 hlt
  have hc5 : 5 ≤ c := by
    by_contra! hf
    have hc3 : c = 3 := by
      by_contra! hne
      have hc4 : c = 4 := by omega
      rw [hc4] at hcpr
      norm_num at hcpr
    rw [hc3] at hcu hcd
    norm_num at hcu
    have hx : IsSquare (c + a*d) := ⟨x,hx'⟩
    change IsSquare (c + a*(b/c)) at hx
    rw [hc3] at hx
    exact three_case u hu3 (by omega) ⟨d,hcd.symm⟩ hx
  have hu9 : 3 ∣ u := by
    by_contra h
    have h3b : 3 ∣ b := by
      unfold b
      have hmod : u%3 = 1 ∨ u%3 = 2 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rcases hmod with h' | h' <;> rw [h'] <;> decide
    have h3c : c ≤ 3 := Nat.minFac_le_of_dvd (by decide) h3b
    omega
  have h6 : 6 ≤ (u:ℤ) := by
    by_contra! h
    have hu' : u = 3 := by omega
    rw [hu'] at hn
    norm_num at hn
  have h3i : (3:ℤ) ∣ u := by exact_mod_cast hu9
  obtain ⟨hgap,hz6,hz2⟩ := wide_gap u a c d z h6 hi hci hdi hpi hz he h3i
  have h5i : 5 ≤ (c:ℤ) := by exact_mod_cast hc5
  have hcp := Nat.prime_iff_prime_int.mp hcpr
  have hj6 : 6 ∣ j := by
    have hc2 : (2:ℤ) ∣ (c:ℤ)^4-(c:ℤ)^2+4 := by
      have hpair : (2:ℤ) ∣ (c:ℤ)^2 ∨ (2:ℤ) ∣ (c:ℤ)^2-1 := by omega
      rw [show (c:ℤ)^4-(c:ℤ)^2+4 = (c:ℤ)^2*((c:ℤ)^2-1)+4 by ring]
      apply dvd_add _ (by decide)
      exact hpair.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    obtain ⟨v,hv⟩ := h3i
    obtain ⟨w,hw⟩ := hc2
    obtain ⟨t,ht⟩ := hz6
    refine ⟨v*(u:ℤ)*j-v*w+2*(c:ℤ)^2*t, ?_⟩
    linear_combination -hj + j*hi + (2*(u:ℤ)*j-2*w)*hv - (u:ℤ)*hw + 2*(c:ℤ)^2*ht
  rcases lt_or_ge (u:ℤ) ((c:ℤ)^2) with h | h
  · exact h1 u a c d z j h6 h3i hi hai h5i hcp hpi hgap h hz6 hz2 hz.1 hz.2 hcj hj6 hdiv hj he
  · have hj' : j < (c:ℤ)^2 := by
      by_contra! h'
      have hh := mul_le_mul h h' (sq_nonneg _) (by omega)
      linarith only [hlt, hh]
    exact h2 u a c d z j h6 h3i hi hai h5i hcp hpi hgap h hcu.le hz6 hz2 hz.1 hz.2 hcj hj' hj6 hdiv hj he

end OMA.R_oeis_a235334_R1_H2_R1

