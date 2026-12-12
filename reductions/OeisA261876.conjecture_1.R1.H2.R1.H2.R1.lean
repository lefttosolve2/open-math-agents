import OMAReductions.R_OeisA261876_conjecture_1_R1_H2_R1

/-! Reduce the squarefree composite branch of the four-square conjecture in A261876. A short-vector argument handles every index admitting a square root of minus six. A second explicit witness handles the binary form with coefficient fourteen. The remaining two steps ask for divisors and coprime quartic coordinates. -/

namespace A261876Divisors

private theorem coprime_factor_square {a b c : ℕ}
    (hab : a.Coprime b) (hc : a * b = c ^ 2) : ∃ t : ℕ, a = t ^ 2 := by
  obtain ⟨t, ht | ht⟩ := Int.sq_of_gcd_eq_one (a := (a : ℤ)) (b := (b : ℤ))
    (c := (c : ℤ)) (by simpa [Int.gcd] using hab.gcd_eq_one) (by exact_mod_cast hc)
  · exact ⟨t.natAbs, by simpa using congrArg Int.natAbs ht⟩
  · exact ⟨t.natAbs, by simpa using congrArg Int.natAbs ht⟩

/-- A positive first factor and its partner split into a common gcd and two squares. -/
theorem square_product_gcd {y k : ℕ} (hy : 0 < y) (h : IsSquare (y * k)) :
    ∃ u v : ℕ, y = y.gcd k * u^2 ∧ k = y.gcd k * v^2 ∧ u.Coprime v := by
  let d := y.gcd k
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k hy
  let a := y / d
  let b := k / d
  have ha : d * a = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y k)
  have hb : d * b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right y k)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨r, hr⟩ := h
  have hs : d^2 * (a*b) = r^2 := by
    calc
      _ = (d*a) * (d*b) := by ring
      _ = _ := by rw [ha,hb,hr,pow_two]
  obtain ⟨s, hds⟩ : d ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨a*b, hs.symm⟩
  have hs' : a*b = s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      _ = r^2 := hs
      _ = _ := by rw [hds]; ring
  obtain ⟨u,hu⟩ := coprime_factor_square hab hs'
  obtain ⟨v,hv⟩ := coprime_factor_square hab.symm (by simpa [Nat.mul_comm] using hs')
  refine ⟨u,v,?_,?_,?_⟩
  · change y = d * u^2
    rw [← hu, ha]
  · change k = d * v^2
    rw [← hv, hb]
  · rw [hu,hv] at hab
    simpa using hab

/-- Only divisors of B can occur as the coefficient of the square in y. -/
theorem quartic_divisor_iff {y B C : ℕ} (hy : 0 < y) :
    IsSquare (y * (B + C*y^2)) ↔
    ∃ d b u v : ℕ, 0 < d ∧ B = d*b ∧ y = d*u^2 ∧
      v^2 = b + C*d*u^4 ∧ u.Coprime v := by
  constructor
  · intro h
    let k := B + C*y^2
    let d := y.gcd k
    obtain ⟨u,v,hu,hv,hc⟩ := square_product_gcd hy h
    change y = d*u^2 at hu
    change k = d*v^2 at hv
    have hd : 0 < d := Nat.gcd_pos_of_pos_left k hy
    have hdB : d ∣ B := by
      have hdk : d ∣ B + C*y^2 := Nat.gcd_dvd_right y k
      have hdy : d ∣ C*y^2 := by
        rw [hu]; exact ⟨C*d*u^4, by ring⟩
      exact (Nat.dvd_add_iff_left hdy).mpr hdk
    obtain ⟨b,hb⟩ := hdB
    refine ⟨d,b,u,v,hd,hb,hu,?_,hc⟩
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d*v^2 = k := hv.symm
      _ = d*(b+C*d*u^4) := by dsimp [k]; rw [hb,hu]; ring
  · rintro ⟨d,b,u,v,_,hB,hy',hv,_⟩
    refine ⟨d*u*v, ?_⟩
    calc
      _ = d^2*u^2*(b+C*d*u^4) := by rw [hB,hy']; ring
      _ = _ := by rw [← hv]; ring

end A261876Divisors



namespace A261876Divisors

open OeisA261876 OMA.R_OeisA261876_conjecture_1_R1

private theorem sq_mod_eight (t : ℕ) :
    t^2 % 8 = 0 ∨ t^2 % 8 = 1 ∨ t^2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h : t % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases ht : t % 8 <;> decide

/-- An exact divisor test for Sun's count on the difficult residue class.
Here m is the remainder after choosing w. For fixed w and z, d ranges
over divisors of z*(5*m+4*z²), and y is recovered as d*u². -/
theorem sun_divisor_criterion (n : ℕ) (hn : n % 8 = 7) :
    0 < a n ↔ ∃ w m z d b u v x : ℕ,
      n = m+w^2 ∧ 0 < z ∧ 0 < d ∧ 0 < u ∧
      z*(5*m+4*z^2) = d*b ∧
      m = x^2+(d*u^2)^2+z^2 ∧
      v^2 = b+2*z*d*u^4 ∧ u.Coprime v := by
  constructor
  · intro h
    obtain ⟨x,y,z,w,he,hz,hs⟩ := rep_of_pos h
    have hy : 0 < y := by
      by_contra! h0
      have : y = 0 := by omega
      rw [this] at he
      simp only [zero_pow (by decide : 2 ≠ 0), Nat.add_zero] at he
      have hx8 := sq_mod_eight x
      have hz8 := sq_mod_eight z
      have hw8 := sq_mod_eight w
      omega
    let m := x^2+y^2+z^2
    have ident : (5*x^2+7*y^2+9*z^2)*y*z =
        y*(z*(5*m+4*z^2)+(2*z)*y^2) := by dsimp [m]; ring
    rw [ident] at hs
    obtain ⟨d,b,u,v,hd,hb,hu,hv,hc⟩ := (quartic_divisor_iff hy).mp hs
    have hu0 : 0 < u := by
      by_contra! hz'
      have : u = 0 := by omega
      simp [this] at hu
      omega
    exact ⟨w,m,z,d,b,u,v,x,he.symm,hz,hd,hu0,hb,by change x^2+y^2+z^2 = _; rw [hu],hv,hc⟩
  · rintro ⟨w,m,z,d,b,u,v,x,hn',hz,hd,hu,hb,hm,hv,hc⟩
    let y := d*u^2
    have hy : 0 < y := Nat.mul_pos hd (pow_pos hu _)
    have hs := (quartic_divisor_iff (B := z*(5*m+4*z^2)) (C := 2*z) hy).mpr
      ⟨d,b,u,v,hd,hb,rfl,hv,hc⟩
    apply pos_of_rep (x := x) (y := y) (z := z) (w := w) _ hz
    · convert hs using 1 <;> rw [hm] <;> dsimp [y] <;> ring
    · rw [hn',hm]

end A261876Divisors


namespace A261876Norm

private theorem small_norm {n : ℕ} (hn : n % 8 = 7)
    (r : ZMod n) (hr : r^2 = -6) :
    ∃ x y : ℕ, 0 < x^2+6*y^2 ∧ x^2+6*y^2 < 6*n ∧ n ∣ x^2+6*y^2 := by
  have : NeZero n := ⟨by omega⟩
  let s := (n/2).sqrt
  have hlo : s*s ≤ n/2 := Nat.sqrt_le _
  have hhi : n/2 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  let f (i : Fin (2*s+2) × Fin (s+1)) : ZMod n :=
    (i.1.val : ZMod n) + r * i.2.val
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (2*s+2) × Fin (s+1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    nlinarith [show n ≤ 2*(n/2)+1 by omega]
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let X : ℤ := (i.1.val : ℤ) - j.1.val
  let Y : ℤ := (i.2.val : ℤ) - j.2.val
  have hi := i.1.isLt
  have hj := j.1.isLt
  have hi' := i.2.isLt
  have hj' := j.2.isLt
  have hx : X.natAbs ≤ 2*s+1 := by dsimp [X]; omega
  have hy : Y.natAbs ≤ s := by dsimp [Y]; omega
  have hpos : 0 < X.natAbs^2 + 6*Y.natAbs^2 := by
    by_contra! hz
    have hx0 : X.natAbs = 0 := by nlinarith
    have hy0 : Y.natAbs = 0 := by nlinarith
    apply hij
    apply Prod.ext <;> apply Fin.ext
    · dsimp [X] at hx0; omega
    · dsimp [Y] at hy0; omega
  have hxy : (X : ZMod n) = -r*(Y : ZMod n) := by
    dsimp [X,Y]; push_cast
    change (_ : ZMod n) + _ = _ + _ at he
    linear_combination he
  have hzero : ((X^2+6*Y^2 : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hxy]
    linear_combination (Y : ZMod n)^2 * hr
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  refine ⟨X.natAbs,Y.natAbs,hpos,?_,?_⟩
  · have hx2 := Nat.pow_le_pow_left hx 2
    have hy2 := Nat.pow_le_pow_left hy 2
    have hodd : 2*(n/2)+1=n := by omega
    nlinarith [sq_nonneg ((s:ℤ)-1)]
  · exact_mod_cast (show (n:ℤ) ∣ (X.natAbs:ℤ)^2+6*(Y.natAbs:ℤ)^2 by
      simpa only [Int.natCast_natAbs,sq_abs] using hdvd)

private theorem sq_mod16 (x : ℕ) :
    x^2%16=0 ∨ x^2%16=1 ∨ x^2%16=4 ∨ x^2%16=9 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<16)
  interval_cases ht : x%16 <;> decide

private theorem even_of_four_norm {x y n : ℕ} (h : x^2+6*y^2=n*4) :
    x%2=0 ∧ y%2=0 := by
  have h4 : ((x%4)^2+6*(y%4)^2)%4=0 := calc
    _ = (x^2+6*y^2)%4 := ((Nat.mod_modEq x 4).pow 2).add
      (((Nat.mod_modEq y 4).pow 2).mul_left 6)
    _ = 0 := by omega
  have hx := Nat.mod_lt x (by decide : 0<4)
  have hy := Nat.mod_lt y (by decide : 0<4)
  interval_cases hx' : x%4 <;> interval_cases hy' : y%4 <;> norm_num at h4 <;> omega

/-- For the residue class 7 mod 8, a square root of -6 already supplies a
representation by the principal binary quadratic form of discriminant -24. -/
theorem principal_norm {n : ℕ} (hn : n%8=7) (r : ZMod n) (hr : r^2 = -6) :
    ∃ w t : ℕ, 0 < t ∧ w^2+6*t^2=n := by
  obtain ⟨x,y,hp,hb,k,hk⟩ := small_norm hn r hr
  have hn0 : 0<n := by omega
  have hkpos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0,Nat.mul_zero] at hk
    omega
  have hklt : k<6 := by by_contra! h; nlinarith [Nat.mul_le_mul_left n h]
  have hx := sq_mod16 x
  have hy := sq_mod16 y
  suffices h : ∃ w t : ℕ, w^2+6*t^2=n by
    obtain ⟨w,t,ht⟩ := h
    refine ⟨w,t,?_,ht⟩
    by_contra! hz
    have : t=0 := by omega
    have hw := sq_mod16 w
    simp [this] at ht
    omega
  interval_cases k
  · exact ⟨x,y,by simpa using hk⟩
  · omega
  · omega
  · obtain ⟨he,hf⟩ := even_of_four_norm hk
    refine ⟨x/2,y/2,?_⟩
    have ha : 2*(x/2)=x := by omega
    have hb' : 2*(y/2)=y := by omega
    rw [←ha,←hb'] at hk
    nlinarith
  · omega

theorem sun_of_root {n : ℕ} (hn : n%8=7) (r : ZMod n) (hr : r^2 = -6) :
    0 < OeisA261876.a n := by
  obtain ⟨w,t,ht,hw⟩ := principal_norm hn r hr
  apply OMA.R_OeisA261876_conjecture_1_R1.pos_of_rep
      (x := 2*t) (y := t) (z := t) (w := w) _ ht
  · exact ⟨6*t^2, by ring⟩
  · rw [← hw]; ring

end A261876Norm



namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H2_R1

open A261876Norm A261876Divisors

/-- The case with the ramified prime 3 removed from the squarefree index. -/
def H1 : Prop :=
  ∀ m : ℕ, m%8=5 → ¬ 3 ∣ m → (∀ k : ℕ, 2 ≤ k → ¬ k^2 ∣ m) →
    (¬ ∃ r : ZMod (3*m), r^2 = -6) →
    (¬ ∃ w t : ℕ, 0 < t ∧ w^2+14*t^2=3*m) →
    ∃ w s z d b u v x : ℕ, 3*m=s+w^2 ∧ 0<z ∧ 0<d ∧ 0<u ∧
      z*(5*s+4*z^2)=d*b ∧ s=x^2+(d*u^2)^2+z^2 ∧
      v^2=b+2*z*d*u^4 ∧ u.Coprime v

/-- The squarefree composite case away from 3, after both binary-form tests. -/
def H2 : Prop :=
  ∀ n : ℕ, n%8=7 → ¬ 3 ∣ n → ¬ n.Prime → (∀ k : ℕ, 2 ≤ k → ¬ k^2 ∣ n) →
    (¬ ∃ r : ZMod n, r^2 = -6) →
    (¬ ∃ w t : ℕ, 0 < t ∧ w^2+14*t^2=n) →
    ∃ w s z d b u v x : ℕ, n=s+w^2 ∧ 0<z ∧ 0<d ∧ 0<u ∧
      z*(5*s+4*z^2)=d*b ∧ s=x^2+(d*u^2)^2+z^2 ∧
      v^2=b+2*z*d*u^4 ∧ u.Coprime v

theorem main : H1 → H2 → OMA.R_OeisA261876_conjecture_1_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn hnp hsf
  by_cases h₆ : ∃ r : ZMod n, r^2 = -6
  · obtain ⟨r,hr⟩ := h₆
    exact sun_of_root hn r hr
  by_cases h₁₄ : ∃ w t : ℕ, 0<t ∧ w^2+14*t^2=n
  · obtain ⟨w,t,ht,hw⟩ := h₁₄
    exact OMA.R_OeisA261876_conjecture_1_R1.pos_of_rep
      (x := 2*t) (y := t) (z := 3*t) (w := w)
      (by rw [←hw]; ring) (by omega) ⟨18*t^2, by ring⟩
  apply (sun_divisor_criterion n hn).mpr
  by_cases h₃ : 3 ∣ n
  · obtain ⟨m,rfl⟩ := h₃
    have hcop : ¬3 ∣ m := by
      rintro ⟨k,hk⟩
      exact hsf 3 (by decide) ⟨k,by rw [hk]; ring⟩
    exact h₁ m (by omega) hcop (fun k hk hkm => hsf k hk (dvd_mul_of_dvd_right hkm 3))
      h₆ h₁₄
  · exact h₂ n hn h₃ hnp hsf h₆ h₁₄

end OMA.R_OeisA261876_conjecture_1_R1_H2_R1_H2_R1

