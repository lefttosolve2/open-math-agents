import OMAReductions.R_oeis_a300708_R1

-- Reduction oeis-a300708.R1.H2.R2 of step oeis-a300708.R1.H2
-- Credit: @vovakirdan

/-!
# Gaussian norm tests for the two primitive ranges of A300708

The final two squares are replaced by parity conditions on the
valuations of primes congruent to three modulo four. For inputs 8m
the first two coordinates must be multiples of four. Dividing by
eight leaves a weighted quartic test for m. Even m is handled by
descent by sixteen, as in the earlier R1 reduction by BigBastid.

Both tests also exclude the direct family k times a fourth power
plus a sum of two squares. More precisely, given a finite set of
potential obstructing primes we exhibit a shift avoiding every one
of them, provided the fourth power of the indicated product fits.
Any obstruction must then use a new prime. Both conditions together
are necessary and sufficient for the full conjecture at all indices.
-/

namespace OMA.R_oeis_a300708_R1_H2_R2
open Nat Finset

lemma norm_cancel {m : ℕ} (h : ∃ z w : ℕ, 8*m=z^2+w^2) :
    ∀ q ∈ m.primeFactors, q%4=3 → Even (padicValNat q m) := by
  intro q hq h3
  obtain ⟨hp,hd,hm⟩ := Nat.mem_primeFactors.mp hq
  have hh := Nat.eq_sq_add_sq_iff.mp h q (Nat.mem_primeFactors.mpr
    ⟨hp,dvd_mul_of_dvd_right hd _,by positivity⟩) h3
  have h8 : ¬ q ∣ 8 := by
    intro he
    have hh2 := hp.dvd_of_dvd_pow (show q ∣ 2^3 from he)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh2
    omega
  rw [← Nat.factorization_def _ hp,Nat.factorization_mul (by decide) hm,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h8,zero_add,
      Nat.factorization_def _ hp] at hh
  exact hh

lemma sub_square (x y : ℕ) :
    IsSquare (x-y : ℤ) ↔ ∃ d : ℕ, x=y+d^2 := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d.natAbs,?_⟩
    have he : (x : ℤ) = y+(d.natAbs : ℤ)^2 := by
      rw [Int.natCast_natAbs,sq_abs]
      nlinarith
    exact_mod_cast he
  · rintro ⟨d,hd⟩
    refine ⟨d,?_⟩
    rw [hd]; push_cast; ring

lemma square_shape (n : ℕ) :
    (∃ x y z w : ℕ, z ≤ w ∧ n=x^2+y^2+z^2+w^2 ∧
      (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ)) ↔
    ∃ a b d r : ℕ, (a^2=b+d^2 ∨ b=a^2+d^2) ∧ n=a^4+b^2+r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r) := by
  constructor
  · rintro ⟨x,y,z,w,_,hn,hx,hxy⟩
    obtain ⟨d,hd⟩ := (sub_square x y).mp hxy
    have hr := Nat.eq_sq_add_sq_iff.mp (show ∃ u v : ℕ, z^2+w^2=u^2+v^2 from ⟨z,w,rfl⟩)
    rcases hx with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact ⟨a,y,d,_,Or.inl (by rw [sq]; exact hd),by rw [hn]; ring,hr⟩
    · exact ⟨a,x,d,_,Or.inr (by rw [sq]; exact hd),by rw [hn]; ring,hr⟩
  · rintro ⟨a,b,d,r,hd,hn,hr⟩
    obtain ⟨u,v,he⟩ := Nat.eq_sq_add_sq_iff.mpr hr
    obtain ⟨z,w,hzw,he'⟩ : ∃ z w : ℕ, z ≤ w ∧ r=z^2+w^2 := by
      rcases le_total u v with h|h
      · exact ⟨u,v,h,he⟩
      · exact ⟨v,u,h,he.trans (add_comm _ _)⟩
    rcases hd with hd|hd
    · exact ⟨a^2,b,z,w,hzw,by rw [hn,he']; ring,Or.inl ⟨a,sq _⟩,
        (sub_square _ _).mpr ⟨d,hd⟩⟩
    · exact ⟨b,a^2,z,w,hzw,by rw [hn,he']; ring,Or.inr ⟨a,sq _⟩,
        (sub_square _ _).mpr ⟨d,hd⟩⟩

lemma even_four (x y z w : ℕ) (h : 8 ∣ x^2+y^2+z^2+w^2) : Even x ∧ Even y := by
  have res (j : ℕ) : j^2%8=0 ∧ j%2=0 ∨ j^2%8=1 ∧ j%2=1 ∨ j^2%8=4 ∧ j%2=0 := by
    have hlt : j%8 ≤ 7 := by omega
    rw [sq, Nat.mul_mod]
    interval_cases hj : j%8 <;> omega
  rw [Nat.even_iff,Nat.even_iff]
  have hx := res x
  have hy := res y
  have hz := res z
  have hw := res w
  omega

lemma weighted_shape (m : ℕ) :
    (∃ x y z w : ℕ, z ≤ w ∧ 8*m=x^2+y^2+z^2+w^2 ∧
      (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ)) ↔
    ∃ a b d r : ℕ, (a^2=b+d^2 ∨ b=a^2+d^2) ∧ m=2*(a^4+b^2)+r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r) := by
  rw [square_shape]
  constructor
  · rintro ⟨a,b,d,r,hshape,he,hr⟩
    obtain ⟨z,w,hzw⟩ := Nat.eq_sq_add_sq_iff.mpr hr
    have hd : 8 ∣ (a^2)^2+b^2+z^2+w^2 := by
      refine ⟨m,?_⟩
      rw [he,hzw]; ring
    obtain ⟨ha,hb⟩ := even_four _ _ _ _ hd
    have hda : Even (d^2) := by
      rw [Nat.even_iff] at ha hb ⊢
      omega
    obtain ⟨u,hu⟩ := (Nat.even_pow' (by decide : 2 ≠ 0)).mp ha
    obtain ⟨v,hv⟩ := (Nat.even_pow' (by decide : 2 ≠ 0)).mp hda
    rw [hu,hv,show (u+u)^2=4*u^2 by ring, show (v+v)^2=4*v^2 by ring] at hshape
    have h4 : 4 ∣ b := by omega
    obtain ⟨b',rfl⟩ := h4
    rw [hu,show (u+u)^4=16*u^4 by ring,show (4*b')^2=16*b'^2 by ring] at he
    have h8 : 8 ∣ r := by omega
    obtain ⟨r',rfl⟩ := h8
    refine ⟨u,b',v,r',by omega,?_,norm_cancel ⟨z,w,hzw⟩⟩
    omega
  · rintro ⟨u,v,d,r,hshape,hm,hr⟩
    refine ⟨2*u,4*v,2*d,8*r,?_,?_,?_⟩
    · rcases hshape with h|h
      · left; nlinarith
      · right; nlinarith
    · rw [hm]; ring
    · obtain ⟨z,w,he⟩ := Nat.eq_sq_add_sq_iff.mpr hr
      exact Nat.eq_sq_add_sq_iff.mp (Nat.sq_add_sq_mul (by decide : 8 = 2^2+2^2) he)

lemma escape (m k : ℕ) (hk : k=1 ∨ k=2) (S : Finset ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q%4=3)
    (hm : k*(∏ p ∈ S.filter (fun t => ¬ t ∣ m), p)^4 ≤ m) :
    ∃ a r : ℕ, m = k*a^4 + r ∧ ∀ q ∈ S, ¬ q ∣ r := by
  let A := S.filter (fun t => ¬ t ∣ m)
  let a := ∏ p ∈ A, p
  let r := m-k*a^4
  have he : m = k*a^4 + r := (Nat.add_sub_of_le hm).symm
  refine ⟨a,r,he,?_⟩
  intro q hq hqr
  obtain ⟨qp,h3⟩ := hp q hq
  have hqk : ¬ q ∣ k := by
    intro hd
    have := Nat.le_of_dvd (show 0<k by omega) hd
    omega
  by_cases hd : q ∣ m
  · have hh : q ∣ k*a^4 := (Nat.dvd_add_iff_left hqr).mpr (he ▸ hd)
    have hda := qp.dvd_of_dvd_pow ((qp.dvd_mul.mp hh).resolve_left hqk)
    obtain ⟨p,hpa,hqp⟩ := (qp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hda
    obtain ⟨hps,hno⟩ := mem_filter.mp hpa
    exact hno (((Nat.prime_dvd_prime_iff_eq qp (hp p hps).1).mp hqp) ▸ hd)
  · have hdq : q ∣ a := dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨hq,hd⟩)
    exact hd (he.symm ▸ Nat.dvd_add (dvd_mul_of_dvd_right (dvd_pow hdq (by decide : 4 ≠ 0)) k) hqr)

lemma obstruction (m k : ℕ) (hk : k=1 ∨ k=2)
    (h : ¬ ∃ a z w : ℕ, m=k*a^4+z^2+w^2) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q%4=3) →
      k*(∏ p ∈ S.filter (fun t => ¬ t ∣ m), p)^4 ≤ m →
      ∃ a r q : ℕ, m=k*a^4+r ∧ q ∈ r.primeFactors ∧ q%4=3 ∧
        Odd (padicValNat q r) ∧ q ∉ S := by
  intro S hs hi
  obtain ⟨a,r,he,havoid⟩ := escape m k hk S hs hi
  have hn : ¬ ∃ z w : ℕ, r=z^2+w^2 := by
    rintro ⟨z,w,rfl⟩
    exact h ⟨a,z,w,by omega⟩
  rw [Nat.eq_sq_add_sq_iff] at hn
  push Not at hn
  obtain ⟨q,hq,h3,ho⟩ := hn
  refine ⟨a,r,q,he,hq,h3,?_,fun hmem => havoid q hmem (Nat.dvd_of_mem_primeFactors hq)⟩
  exact Nat.not_even_iff_odd.mp ho

lemma direct (m k : ℕ) (h : ∃ u v w : ℕ, m=k*u^4+v^2+w^2) :
    ∃ a b d r : ℕ, (a^2=b+d^2 ∨ b=a^2+d^2) ∧ m=k*(a^4+b^2)+r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r) := by
  obtain ⟨u,v,w,hm⟩ := h
  exact ⟨u,0,u,v^2+w^2,Or.inl (by simp),by simp [hm,add_assoc],
    Nat.eq_sq_add_sq_iff.mp ⟨v,w,rfl⟩⟩

/-- The unweighted norm test away from multiples of eight. -/
def H1 : Prop :=
  ∀ m : ℕ, ¬ 8 ∣ m →
    (∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q%4=3) →
      (∏ p ∈ S.filter (fun t => ¬ t ∣ m), p)^4 ≤ m →
      ∃ a r q : ℕ, m=a^4+r ∧ q ∈ r.primeFactors ∧ q%4=3 ∧
        Odd (padicValNat q r) ∧ q ∉ S) →
    ∃ a b d r : ℕ, (a^2=b+d^2 ∨ b=a^2+d^2) ∧ m=a^4+b^2+r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

/-- The weighted norm test on the odd quotient after division by eight. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    (∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q%4=3) →
      2*(∏ p ∈ S.filter (fun t => ¬ t ∣ m), p)^4 ≤ m →
      ∃ a r q : ℕ, m=2*a^4+r ∧ q ∈ r.primeFactors ∧ q%4=3 ∧
        Odd (padicValNat q r) ∧ q ∉ S) →
    ∃ a b d r : ℕ, (a^2=b+d^2 ∨ b=a^2+d^2) ∧ m=2*(a^4+b^2)+r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

theorem necessary (h : type_of% @OMA.S_oeis_a300708.main) : H1 ∧ H2 :=
  ⟨fun m _ _ => (square_shape m).mp (h m),fun m _ _ => (weighted_shape m).mp (h (8*m))⟩

theorem sufficient (h₁ : H1) (h₂ : H2) : type_of% @OMA.S_oeis_a300708.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n
      exact ⟨0,0,0,0,le_rfl,by norm_num,Or.inl ⟨0,rfl⟩,0,by norm_num⟩
    by_cases h8 : 8 ∣ n
    · obtain ⟨m,rfl⟩ := h8
      rcases Nat.even_or_odd m with hm|hm
      · obtain ⟨t,ht⟩ := hm
        have hlt : t < 8*m := by omega
        obtain ⟨u,v,d,r,hd,he,hr⟩ := (square_shape t).mp (ih t hlt)
        refine (square_shape _).mpr ⟨2*u,4*v,2*d,16*r,?_,?_,?_⟩
        · rcases hd with h|h
          · left; nlinarith
          · right; nlinarith
        · rw [ht,he]; ring
        · obtain ⟨z,w,h⟩ := Nat.eq_sq_add_sq_iff.mpr hr
          exact Nat.eq_sq_add_sq_iff.mp (Nat.sq_add_sq_mul (by decide : 16=4^2+0^2) h)
      · apply (weighted_shape m).mpr
        by_cases h : ∃ u v w : ℕ, m=2*u^4+v^2+w^2
        · exact direct m 2 h
        exact h₂ m hm (obstruction m 2 (Or.inr rfl) h)
    · apply (square_shape n).mpr
      by_cases h : ∃ u v w : ℕ, n=1*u^4+v^2+w^2
      · simpa only [one_mul] using direct n 1 h
      apply h₁ n h8
      simpa only [one_mul] using obstruction n 1 (Or.inl rfl) h

theorem main : H1 → H2 → OMA.R_oeis_a300708_R1.H2 :=
  fun h₁ h₂ n _ => sufficient h₁ h₂ n

end OMA.R_oeis_a300708_R1_H2_R2
