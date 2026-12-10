import OMAReductions.R_mo_437635_R1

/-!
# Exceptional primes remaining after seven fixed coefficients

For 13 and 37, quadratic reciprocity and a short norm descent remove the full
principal genus. For 11, 19, 43, 67 and 163, a split prime is represented by the
maximal order. An even second coordinate gives the diagonal form. An odd second
coordinate rules out that coefficient for every diagonal representation.

The hypotheses concern only primes that survive these tests and have no
prime-plus-square representation with nonzero square. The theorem `converse`
checks that the two hypotheses together are equivalent to the parent step.
-/

namespace OMA.R_mo_437635_R1_H2_R1

open OMA.R_mo_437635_R1

private theorem square_coordinate_bound (q : ℕ) (u v : Fin (q.sqrt + 1)) :
    ((u.val : ℤ) - v.val) ^ 2 ≤ q := by
  have hu := u.isLt
  have hv := v.isLt
  have lo : 0 ≤ (q.sqrt : ℤ) + (u.val - (v.val : ℤ)) := by omega
  have hi : 0 ≤ (q.sqrt : ℤ) - (u.val - (v.val : ℤ)) := by omega
  have hs : (q.sqrt : ℤ) ^ 2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  nlinarith [mul_nonneg lo hi]

private theorem small_congruence : OMA.R_mo_437635_R1.H1 := by
  intro q a hq
  let : NeZero q := ⟨hq.ne'⟩
  let f (w : Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) : ZMod q :=
    (w.1.val : ZMod q) - a * w.2.val
  have hc : Fintype.card (ZMod q) <
      Fintype.card (Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt q
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨(u.1.val : ℤ) - v.1.val, (u.2.val : ℤ) - v.2.val, ?_,
    square_coordinate_bound q _ _, square_coordinate_bound q _ _, ?_⟩
  · by_contra! h
    apply huv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    dsimp [f] at he
    linear_combination he

/-- Reciprocity gives a root of -d modulo q. A root of q modulo d then
restricts the multiplier k in the small norm supplied by Thue's lemma. -/
private theorem small_norm (q d : ℕ) (hq : q.Prime) (hd : d.Prime) (hdq : d < q) (hd2 : d ≠ 2)
    (h4 : q % 4 = 1) (hs : IsSquare (q : ZMod d)) :
    ∃ (x y : ℤ) (k : ℕ), 0 < k ∧ k ≤ d ∧ x^2 + (d : ℤ)*y^2 = q*k ∧
      ∃ r : ZMod d, (k : ZMod d) = r^2 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact d.Prime := ⟨hd⟩
  have hn : (q : ZMod d) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff q d).mp hz
    rcases (Nat.dvd_prime hq).mp h with h | h <;> have := hd.two_le <;> omega
  have hl : legendreSym q (-(d : ℤ)) = 1 := by
    rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one (by omega),
      ZMod.χ₄_nat_one_mod_four h4, one_mul, ← legendreSym.quadratic_reciprocity_one_mod_four h4 hd2]
    exact (legendreSym.eq_one_iff' d hn).2 hs
  obtain ⟨x,y,k,e,hk,hkd⟩ := key small_congruence q d hq hd.pos
    (sq_neg_of_leg q d hd.pos hdq hl)
  lift k to ℕ using hk.le
  refine ⟨x,y,k,by exact_mod_cast hk,by exact_mod_cast hkd,e,?_⟩
  have he := zcast_eq (n := d) e
  push_cast at he
  simp only [ZMod.natCast_self, zero_mul, add_zero] at he
  obtain ⟨s,hs'⟩ := hs.exists_sq
  have sn : s ≠ 0 := by intro h; rw [hs',h] at hn; simp at hn
  refine ⟨(x : ZMod d) / s, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 sn), ← hs', mul_comm]
  exact he.symm

/-- Cancel t² from a represented integer when reduction modulo t²
forces each coordinate to be a multiple of t. -/
private theorem divide_square (d q t : ℕ) (ht : 0 < t) (x y : ℤ)
    (e : x^2 + (d : ℤ)*y^2 = q*(t:ℤ)^2)
    (test : ∀ a b : ZMod (t^2), a^2 + (d : ZMod (t^2))*b^2 = 0 →
      (t : ZMod (t^2))*a = 0 ∧ (t : ZMod (t^2))*b = 0) :
    ∃ u v : ℤ, u^2 + (d:ℤ)*v^2 = q := by
  have he := zcast_eq (n := t^2) e
  push_cast at he
  have hz : (t : ZMod (t^2))^2 = 0 := by
    exact (Nat.cast_pow t 2).symm.trans (ZMod.natCast_self (t^2))
  rw [hz, mul_zero] at he
  obtain ⟨hu,hv⟩ := test _ _ he
  have coord (z : ℤ) (h : (t : ZMod (t^2))*z = 0) : (t : ℤ) ∣ z := by
    have hh : (((t:ℤ)*z : ℤ) : ZMod (t^2)) = 0 := by push_cast; exact h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    obtain ⟨w,hw⟩ := hh
    push_cast at hw
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℤ) ≠ 0)
    linear_combination hw
  obtain ⟨u,rfl⟩ := coord x hu
  obtain ⟨v,rfl⟩ := coord y hv
  refine ⟨u,v,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast ht.ne') : (t:ℤ)^2 ≠ 0)
  linear_combination e

private theorem exchange (d q : ℕ) (hd : d.Prime) (x y : ℤ)
    (e : x^2 + (d : ℤ)*y^2 = q*d) :
    ∃ u v : ℤ, u^2 + (d:ℤ)*v^2 = q := by
  let : Fact d.Prime := ⟨hd⟩
  have he := zcast_eq (n := d) e
  push_cast at he
  simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero, sq_eq_zero_iff] at he
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x d).mp he
  refine ⟨y,u,?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast hd.ne_zero : (d:ℤ) ≠ 0)
  linear_combination e

/-- If q = b*t+r and b*k vanishes modulo m, a representation of q*k must
represent r*k modulo m as well. -/
private theorem exclude_multiplier (m b r d q k : ℕ) (x y : ℤ) (hr : q % b = r)
    (e : x^2 + (d:ℤ)*y^2 = q*k) (hz : (b:ZMod m)*k = 0)
    (test : ∀ u v : ZMod m, u^2 + (d:ZMod m)*v^2 ≠ (r:ZMod m)*k) : False := by
  have hq : q = r+b*(q/b) := by simpa [← hr] using (Nat.mod_add_div q b).symm
  have he := zcast_eq (n := m) e
  push_cast at he
  apply test (x:ZMod m) (y:ZMod m)
  calc
    _ = (q:ZMod m)*k := he
    _ = (r:ZMod m)*k := by
      nth_rw 1 [hq]
      push_cast
      linear_combination (q/b : ℕ) * hz


/-- For a prime q above 13 with q = 1 modulo 4, a square residue modulo 13
gives an integral representation by the principal form of discriminant -52. -/
theorem form13 (q : ℕ) (hq : q.Prime) (hlt : 13 < q) (h4 : q % 4 = 1)
    (hs : IsSquare (q : ZMod 13)) : ∃ x y : ℤ, x^2 + 13*y^2 = q := by
  obtain ⟨x,y,k,hk,hkd,e,r,hr⟩ := small_norm q 13 hq (by decide) hlt (by decide) h4 hs
  have possible : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 13 := by
    have table : ∀ (i : Fin 14) (z : ZMod 13), 0 < i.val →
        (i.val : ZMod 13) = z^2 → i.val = 1 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 13 := by decide
    exact table ⟨k, by omega⟩ r hk hr
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨x,y,by simpa using e⟩
  · exact False.elim (exclude_multiplier 4 4 1 13 q 3 x y h4 e (by decide) (by decide))
  · exact divide_square 13 q 2 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact divide_square 13 q 3 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact False.elim (exclude_multiplier 8 4 1 13 q 10 x y h4 e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 16 4 1 13 q 12 x y h4 e (by decide) (by decide))
  · exact exchange 13 q (by decide) x y e

/-- For a prime q above 37 with q = 1 modulo 4, a square residue modulo 37
gives an integral representation by the principal form of discriminant -148. -/
theorem form37 (q : ℕ) (hq : q.Prime) (hlt : 37 < q) (h4 : q % 4 = 1)
    (hs : IsSquare (q : ZMod 37)) : ∃ x y : ℤ, x^2 + 37*y^2 = q := by
  obtain ⟨x,y,k,hk,hkd,e,r,hr⟩ := small_norm q 37 hq (by decide) hlt (by decide) h4 hs
  have possible : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 16 ∨ k = 21 ∨ k = 25 ∨
      k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 30 ∨ k = 33 ∨ k = 34 ∨ k = 36 ∨ k = 37 := by
    have table : ∀ (i : Fin 38) (z : ZMod 37), 0 < i.val →
        (i.val : ZMod 37) = z^2 → i.val = 1 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7 ∨ i.val = 9 ∨ i.val = 10 ∨
            i.val = 11 ∨ i.val = 12 ∨ i.val = 16 ∨ i.val = 21 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨
            i.val = 28 ∨ i.val = 30 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 36 ∨ i.val = 37 := by decide
    exact table ⟨k, by omega⟩ r hk hr

  have h3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have hn : ¬ 3 ∣ q := by
      intro h
      rcases (Nat.dvd_prime hq).1 h with h | h <;> omega
    omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨x,y,by simpa using e⟩
  · exact False.elim (exclude_multiplier 4 4 1 37 q 3 x y h4 e (by decide) (by decide))
  · exact divide_square 37 q 2 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact False.elim (exclude_multiplier 4 4 1 37 q 7 x y h4 e (by decide) (by decide))
  · exact divide_square 37 q 3 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact False.elim (exclude_multiplier 8 4 1 37 q 10 x y h4 e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 4 4 1 37 q 11 x y h4 e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 16 4 1 37 q 12 x y h4 e (by decide) (by decide))
  · exact divide_square 37 q 4 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · rcases h3 with h | h <;> exact False.elim (exclude_multiplier 9 3 _ 37 q 21 x y h e (by decide) (by decide))
  · exact divide_square 37 q 5 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact False.elim (exclude_multiplier 8 4 1 37 q 26 x y h4 e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 4 4 1 37 q 27 x y h4 e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 16 4 1 37 q 28 x y h4 e (by decide) (by decide))
  · rcases h3 with h | h <;> exact False.elim (exclude_multiplier 9 3 _ 37 q 30 x y h e (by decide) (by decide))
  · rcases h3 with h | h <;> exact False.elim (exclude_multiplier 9 3 _ 37 q 33 x y h e (by decide) (by decide))
  · exact False.elim (exclude_multiplier 8 4 1 37 q 34 x y h4 e (by decide) (by decide))
  · exact divide_square 37 q 6 (by decide) x y (by norm_num at e ⊢; exact e) (by decide)
  · exact exchange 37 q (by decide) x y e

/-- Change variables in a positive binary form until the middle coefficient is
centered and the smaller diagonal coefficient comes first. -/
private theorem reduce_form (n d : ℤ) (hd : 0 < d) (A : ℕ) (hA : 0 < A)
    (B C u v : ℤ) (hD : 4*(A:ℤ)*C = B^2 + d)
    (he : (A:ℤ)*u^2 + B*u*v + C*v^2 = n) :
    ∃ a b c x y : ℤ, 0 < a ∧ a ≤ c ∧ -a ≤ b ∧ b ≤ a ∧
      4*a*c = b^2+d ∧ a*x^2+b*x*y+c*y^2 = n := by
  induction A using Nat.strong_induction_on generalizing B C u v with
  | h A ih =>
    let t := B.bdiv (2*A)
    let b := B.bmod (2*A)
    let c := C - B*t + A*t^2
    have hb : b = B - 2*(A:ℤ)*t := by
      simpa [b,t] using Int.bmod_eq_self_sub_mul_bdiv B (2*A)
    have hpos : 0 < 2*A := by omega
    have hl := Int.le_bmod (x := B) hpos
    have hu := Int.bmod_le (x := B) hpos
    change _ ≤ b at hl
    change b ≤ _ at hu
    have hD' : 4*(A:ℤ)*c = b^2+d := by rw [hb]; dsimp [c]; linear_combination hD
    have he' : (A:ℤ)*(u+t*v)^2 + b*(u+t*v)*v + c*v^2 = n := by
      rw [hb]; dsimp [c]; linear_combination he
    have hc : 0 < c := by
      by_contra! hz
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(A:ℤ)) hz
      nlinarith [sq_nonneg b]
    by_cases done : (A:ℤ) ≤ c
    · exact ⟨A,b,c,u+t*v,v,by omega,done,by omega,by omega,hD',he'⟩
    · apply ih c.toNat (by omega) (by omega) b A v (u+t*v)
      · rw [Int.toNat_of_nonneg hc.le]
        linarith only [hD']
      · rw [Int.toNat_of_nonneg hc.le]
        linarith only [he']

/-- These five fundamental discriminants admit only a principal reduced form. -/
private theorem first_coefficient (d : ℕ)
    (hd : d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163)
    (a b c : ℤ) (ha : 0 < a) (hac : a ≤ c) (hl : -a ≤ b) (hu : b ≤ a)
    (e : 4*a*c = b^2+d) : a = 1 := by
  have hsmall : 3*a^2 ≤ (d:ℤ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a+b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hac)]
  have hmax : a ≤ 7 := by
    have : d ≤ 163 := by omega
    by_contra! h
    nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 8) (show 8 ≤ a by omega)]
  have tab : ∀ (i j : Fin 8), 0 < i.val → j.val ≤ i.val → 3*i.val^2 ≤ d →
      (j.val^2+d) % (4*i.val) = 0 → i.val = 1 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have hbs : ((b.natAbs : ℕ) : ℤ)^2 = b^2 := Int.natAbs_sq b
  have hbnd : (b.natAbs : ℤ) ≤ a := by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hl,hu⟩
  have hdvd : (4*a.toNat) ∣ b.natAbs^2+d := by
    have hc : 0 ≤ c := by omega
    refine ⟨c.toNat,?_⟩
    exact_mod_cast (show (b.natAbs:ℤ)^2 + d = 4*(a.toNat:ℤ)*(c.toNat:ℤ) by
      rw [hbs, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hc]; exact e.symm)
  have hari : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hsmall' : 3*a.toNat^2 ≤ d := by exact_mod_cast (show 3*(a.toNat:ℤ)^2 ≤ d by rwa [hari])
  have := tab ⟨a.toNat,by omega⟩ ⟨b.natAbs,by omega⟩ (show 0 < a.toNat by omega) (show b.natAbs ≤ a.toNat by omega) hsmall'
    (Nat.mod_eq_zero_of_dvd hdvd)
  change a.toNat = 1 at this
  omega

/-- A split prime q has a representation by the maximal order of discriminant
-d. The parity of its second coordinate will determine whether p=d works. -/
theorem maximal_norm (q d : ℕ) (hq : q.Prime)
    (hd : d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163)
    (hlt : d < q) (hs : IsSquare (q : ZMod d)) :
    ∃ a b : ℤ, a^2 + a*b + (((d+1)/4 : ℕ):ℤ)*b^2 = q := by
  have hdp : d.Prime := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> norm_num
  let : Fact d.Prime := ⟨hdp⟩
  let : Fact q.Prime := ⟨hq⟩
  let c₀ := (d+1)/4
  have hc : 4*(c₀:ℤ) = d+1 := by dsimp [c₀]; omega
  have hne : (q:ZMod d) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).1 ((ZMod.natCast_eq_zero_iff q d).1 h) with h|h <;>
      have := hdp.two_le <;> omega
  have hl : legendreSym q (-(d:ℤ)) = 1 := by
    rw [OMA.R_mo_437635_R1.leg_neg d q (by omega) (by omega)]
    exact (legendreSym.eq_one_iff' d hne).2 hs
  obtain ⟨s,hsq⟩ := (OMA.R_mo_437635_R1.sq_neg_of_leg q d hdp.pos hlt hl).exists_sq
  let r : ZMod q := (s-1)/2
  have two : (2 : ZMod q) ≠ 0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff 2 q).1 z
    rcases (Nat.dvd_prime Nat.prime_two).1 h with h|h <;> omega
  have hr : r^2 + r + (c₀:ZMod q) = 0 := by
    have hcz := OMA.R_mo_437635_R1.zcast_eq (n := q) hc
    push_cast at hcz hsq
    dsimp [r]
    field_simp
    linear_combination hcz - hsq
  have hh : (q:ℤ) ∣ (r.val:ℤ)^2 + r.val + (c₀:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hr
  obtain ⟨C,hC⟩ := hh
  have hD : 4*(q:ℤ)*C = (2*(r.val:ℤ)+1)^2 + d := by
    linear_combination hc - 4*hC
  obtain ⟨a,b,c,u,v,ha,hac,hlo,hhi,hdet,he⟩ := reduce_form q d
    (by exact_mod_cast hdp.pos) q hq.pos (2*r.val+1) C 1 0 hD (by ring)
  have ha1 := first_coefficient d hd a b c ha hac hlo hhi hdet
  subst a
  have bcases : b = -1 ∨ b = 1 := by
    have hb : b ≠ 0 := by intro e; subst b; norm_num at hdet; omega
    omega
  rcases bcases with rfl|rfl
  · refine ⟨-u,v,?_⟩
    norm_num at hdet
    have hc' : c = (((d+1)/4 : ℕ):ℤ) := by change c = (c₀:ℤ); omega
    rw [← hc']; linear_combination he
  · refine ⟨u,v,?_⟩
    norm_num at hdet
    have hc' : c = (((d+1)/4 : ℕ):ℤ) := by change c = (c₀:ℤ); omega
    rw [← hc']; linear_combination he

/-- For d > 4, any integral norm of size 4q has even second coordinate if q
itself is a diagonal norm. The determinant is a multiple of q and its absolute
value is less than q, so the two norm vectors are proportional. -/
private theorem even_of_double_norm (q d : ℕ) (hq : q.Prime) (hd : 4 < d)
    (x y u v : ℤ) (h1 : x^2+(d:ℤ)*y^2=q) (h2 : u^2+(d:ℤ)*v^2=4*q) :
    Even v := by
  let : Fact q.Prime := ⟨hq⟩
  have finish (w : ℤ) (ew : w^2 + (d:ℤ)*v^2 = 4*q) (div : (q:ℤ) ∣ x*v-w*y) :
      Even v := by
    have norm : (x*w+d*y*v)^2 + d*(x*v-w*y)^2 = 4*(q:ℤ)^2 := calc
      _ = (x^2+d*y^2)*(w^2+d*v^2) := by ring
      _ = _ := by rw [h1,ew]; ring
    obtain ⟨k,hk⟩ := div
    rw [hk,mul_pow] at norm
    have k0 : k = 0 := by
      by_contra hn
      have hpos : 0 < k^2 := sq_pos_of_ne_zero hn
      have hbig : (q:ℤ)^2 ≤ (q:ℤ)^2*k^2 := by
        simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k^2 by omega) (sq_nonneg (q:ℤ))
      have low : 5*(q:ℤ)^2 ≤ d*((q:ℤ)^2*k^2) := calc
        _ ≤ d*(q:ℤ)^2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by positivity)
      have qp : (0:ℤ) < q := by exact_mod_cast hq.pos
      nlinarith only [norm,low,sq_nonneg (x*w+d*y*v),sq_pos_of_pos qp]
    have cross : x*v=w*y := by rw [k0,mul_zero] at hk; linarith
    have ev : v^2 = (2*y)^2 := by
      apply mul_left_cancel₀ (by exact_mod_cast hq.ne_zero : (q:ℤ) ≠ 0)
      calc
        _ = (x*v)^2+d*y^2*v^2 := by rw [← h1]; ring
        _ = (w^2+d*v^2)*y^2 := by rw [cross]; ring
        _ = _ := by rw [ew]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ev with hv|hv
    · exact ⟨y,by omega⟩
    · exact ⟨-y,by omega⟩
  have e1 := OMA.R_mo_437635_R1.zcast_eq (n := q) h1
  have e2 := OMA.R_mo_437635_R1.zcast_eq (n := q) h2
  push_cast at e1 e2
  simp only [ZMod.natCast_self,mul_zero] at e1 e2
  have prod : ((x:ZMod q)*v-u*y) * ((x:ZMod q)*v+u*y) = 0 := by
    linear_combination (v:ZMod q)^2*e1 - (y:ZMod q)^2*e2
  rcases mul_eq_zero.mp prod with hm|hp
  · apply finish u h2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hm
  · apply finish (-u) (by simpa using h2)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hp

/-- For any one maximal-order representation, the parity of b is a complete
test for whether the smaller prime d gives the requested diagonal form. -/
theorem diagonal_iff_even (q d : ℕ) (hq : q.Prime) (hd : 4 < d) (h4 : d % 4 = 3)
    (a b : ℤ) (e : a^2+a*b+(((d+1)/4 : ℕ):ℤ)*b^2=q) :
    (∃ x y : ℤ, x^2+(d:ℤ)*y^2=q) ↔ Even b := by
  let c := (d+1)/4
  have hc : 4*(c:ℤ) = d+1 := by dsimp [c]; omega
  change a^2+a*b+(c:ℤ)*b^2=q at e
  constructor
  · rintro ⟨x,y,h⟩
    apply even_of_double_norm q d hq hd x y (2*a+b) b h
    linear_combination 4*e - b^2*hc
  · rintro ⟨t,rfl⟩
    exact ⟨a+t,t,by linear_combination e - t^2*hc⟩

private theorem large_y (q x y p : ℕ) (hy : 1 < y) (hp : p.Prime)
    (e : q = x^2 + p*y^2) :
    ∃ s : ℕ, s.Prime ∧ s < q ∧ ∃ a b : ℤ, a^2 + (s:ℤ)*b^2 = q := by
  have hsq : 1 < y^2 := by nlinarith
  have hlt : p < p*y^2 := by simpa using Nat.mul_lt_mul_of_pos_left hsq hp.pos
  exact ⟨p,hp,by omega, x, y, by exact_mod_cast e.symm⟩


private theorem natural_witness (q : ℕ) (hq : q.Prime)
    (w : ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x^2+(p:ℤ)*y^2=q)
    (ex : ¬ ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ q = n^2+p) :
    ∃ u v p : ℕ, 1 < v ∧ p.Prime ∧ q = u^2+p*v^2 := by
  obtain ⟨p,hp,hlt,x,y,e⟩ := w
  have en : q = x.natAbs^2+p*y.natAbs^2 := by
    exact_mod_cast (show (q:ℤ) = (x.natAbs:ℤ)^2+p*(y.natAbs:ℤ)^2 by
      rw [Int.natAbs_sq,Int.natAbs_sq]; exact e.symm)
  have hx : 0 < x.natAbs := by
    by_contra! h
    have z : x.natAbs = 0 := by omega
    have pd : p ∣ q := ⟨y.natAbs^2,by simpa [z] using en⟩
    rcases (Nat.dvd_prime hq).1 pd with h|h <;> have := hp.two_le <;> omega
  refine ⟨x.natAbs,y.natAbs,p,?_,hp,en⟩
  by_contra! low
  interval_cases t : y.natAbs
  · have z : y = 0 := Int.natAbs_eq_zero.1 t
    subst y
    exact OMA.R_mo_437635_R1.sq_ne_prime hq x (by simpa using e)
  · exact ex ⟨_,_,hx,hp,by simpa [t] using en⟩

private theorem seven_parity (q u v p : ℕ) (hp : p.Prime) (h7 : q % 8 = 7)
    (e : q = u^2+p*v^2) : Even u ∧ Odd v := by
  have he : (u:ZMod 8)^2+p*(v:ZMod 8)^2 = 7 := by
    calc
      _ = (q:ZMod 8) := by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod 8)) e.symm
      _ = 7 := by rw [← ZMod.natCast_mod q 8, h7]; rfl
  have hp2 : p ≠ 2 := by
    intro h; subst p
    exact (by decide : ∀ a b : ZMod 8, a^2+2*b^2 ≠ 7) _ _ he
  have pp := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 hp2
  have table : ∀ a b c : ZMod 8, c.val % 2 = 1 → a^2 + c*b^2 = 7 →
      a.val % 2 = 0 ∧ b.val % 2 = 1 := by decide
  have pair := table (u:ZMod 8) (v:ZMod 8) (p:ZMod 8)
    (by rw [ZMod.val_natCast]; omega) he
  rw [ZMod.val_natCast,ZMod.val_natCast] at pair
  exact ⟨Nat.even_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩

/-- The seven-mod-eight branch among exceptions to prime plus a nonzero square.
Here x must be even and y odd, so a remaining witness has |y| at least three. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 < q → q % 3 = 2 →
    (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) → q % 8 = 7 →
    (∀ d : ℕ, (d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) → d < q →
      IsSquare (q : ZMod d) → ∃ a b : ℤ, Odd b ∧ a^2+a*b+(((d+1)/4 : ℕ):ℤ)*b^2=q) →
    (¬ ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ q = n^2 + p) →
    ∃ u v p : ℕ, 0 < v ∧ p.Prime ∧ q = (2*u)^2 + p*(2*v+1)^2

/-- The five-mod-eight exceptions after testing the two principal genera. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 37 < q → q % 3 = 2 →
    (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) → q % 8 = 5 →
    (q % 5 = 2 ∨ q % 5 = 3) → ¬ IsSquare (q : ZMod 13) → ¬ IsSquare (q : ZMod 37) →
    (∀ d : ℕ, (d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) → d < q →
      IsSquare (q : ZMod d) → ∃ a b : ℤ, Odd b ∧ a^2+a*b+(((d+1)/4 : ℕ):ℤ)*b^2=q) →
    (¬ ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ q = n^2 + p) →
    ∃ x y p : ℕ, 1 < y ∧ p.Prime ∧ q = x^2 + p*y^2

/-- The two exceptional-case hypotheses also follow from the original H2. -/
theorem converse (h : OMA.R_mo_437635_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro q hq h5 h3 h7 h8 _ ex
    obtain ⟨u,v,p,hv,hp,e⟩ := natural_witness q hq (h q hq h5 h3 h7 (.inl h8)) ex
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := seven_parity q u v p hp h8 e
    refine ⟨s,t,p,by omega,hp,?_⟩
    rwa [show 2*s = u by omega, show 2*t+1 = v by omega]
  · intro q hq h37 h3 h7 h8 hf _ _ _ ex
    exact natural_witness q hq (h q hq (by omega) h3 h7 (.inr ⟨h8,hf⟩)) ex

theorem main : H1 → H2 → OMA.R_mo_437635_R1.H2 := by
  intro hseven hfive q hq h5 h3 h7 h8
  by_cases one : ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ q = n^2 + p
  · obtain ⟨n,p,hn,hp,e⟩ := one
    have : 0 < n^2 := by positivity
    exact ⟨p,hp,by omega,n,1,by simpa using (show (n:ℤ)^2 + p = q by exact_mod_cast e.symm)⟩
  by_cases easy : ∃ d : ℕ, (d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) ∧
      d < q ∧ ∃ x y : ℤ, x^2 + (d:ℤ)*y^2=q
  · obtain ⟨d,hd,hlt,hxy⟩ := easy
    refine ⟨d,?_,hlt,hxy⟩
    rcases hd with rfl|rfl|rfl|rfl|rfl <;> norm_num
  have odd_reps : ∀ d : ℕ, (d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) → d < q →
      IsSquare (q : ZMod d) → ∃ a b : ℤ, Odd b ∧ a^2+a*b+(((d+1)/4 : ℕ):ℤ)*b^2=q := by
    intro d hd hlt hs
    obtain ⟨a,b,e⟩ := maximal_norm q d hq hd hlt hs
    refine ⟨a,b,?_,e⟩
    apply Int.not_even_iff_odd.mp
    intro h
    exact easy ⟨d,hd,hlt,(diagonal_iff_even q d hq (by omega) (by omega) a b e).2 h⟩
  rcases h8 with e7 | ⟨e5,ef⟩
  · obtain ⟨u,v,p,hv,hp,e⟩ := hseven q hq h5 h3 h7 e7 odd_reps one
    exact large_y q (2*u) (2*v+1) p (by omega) hp e
  · have h37 : 37 < q := by
      by_contra! h
      interval_cases q <;> norm_num at *
    have h4 : q % 4 = 1 := by omega
    by_cases s13 : IsSquare (q : ZMod 13)
    · obtain ⟨x,y,e⟩ := form13 q hq (by omega) h4 s13
      exact ⟨13,by decide,by omega,x,y,by simpa using e⟩
    by_cases s37 : IsSquare (q : ZMod 37)
    · obtain ⟨x,y,e⟩ := form37 q hq h37 h4 s37
      exact ⟨37,by decide,h37,x,y,by simpa using e⟩
    obtain ⟨x,y,p,hy,hp,e⟩ := hfive q hq h37 h3 h7 e5 ef s13 s37 odd_reps one
    exact large_y q x y p hy hp e

end OMA.R_mo_437635_R1_H2_R1
