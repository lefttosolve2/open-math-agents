import OMAStatements.S_oeis_a275409
namespace OMA.R_oeis_a275409_R2


/-- Projection onto the ternary lattice orthogonal to the linear constraint. -/
theorem project (w x y z : ℤ) :
    (16*(2*w-x)^2+15*(-2*w-x+y)^2+11*(-2*y+z)^2+10*(2*w-x)*(-2*w-x+y)+4*(2*w-x)*(-2*y+z)+12*(-2*w-x+y)*(-2*y+z)) =
      43*(2*w^2+x^2+y^2+z^2) - 2*((w+x+2*y+4*z))^2 := by
  ring

private theorem lift_divisible (n l a b c : ℤ)
    (hf : (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) = 43*n - 2*l^2) (hd : (43:ℤ) ∣ l + (11*a-10*b-4*c)) :
    ∃ w x y z : ℤ, (2*w^2+x^2+y^2+z^2) = n ∧ (w+x+2*y+4*z) = l := by
  obtain ⟨w, hw⟩ := hd
  let x := 2*w-a
  let y := b+2*w+x
  let z := c+2*y
  have hl : (w+x+2*y+4*z) = l := by
    dsimp only [x,y,z]
    linarith
  have h := project w x y z
  have ha : 2*w-x = a := by dsimp [x]; ring
  have hb : -2*w-x+y = b := by dsimp [y]; ring
  have hc : -2*y+z = c := by dsimp [z]; ring
  rw [ha,hb,hc,hl,hf] at h
  exact ⟨w,x,y,z,by linarith,hl⟩

/-- At the prime determinant 43, one of a vector and its negative has an integral lift. -/
theorem signed_iff (n l : ℤ) :
    (∃ w x y z : ℤ, (2*w^2+x^2+y^2+z^2) = n ∧ (w+x+2*y+4*z) = l) ↔
    ∃ a b c : ℤ, (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) = 43*n-2*l^2 := by
  constructor
  · rintro ⟨w,x,y,z,rfl,rfl⟩
    exact ⟨_,_,_,project w x y z⟩
  rintro ⟨a,b,c,hf⟩
  let r := (11*a-10*b-4*c)
  let q := ((-a)^2+(b-a)^2+(c+2*(b-a))^2)
  have hp : (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) = 43*q - 2*r^2 := by
    dsimp only [q,r]; ring
  have hd : (43:ℤ) ∣ (l+r)*(l-r) := by
    refine ⟨22*(n-q)-(l^2-r^2), ?_⟩
    nlinarith only [hf,hp]
  have prime : Prime (43:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases prime.dvd_mul.mp hd with h | h
  · exact lift_divisible n l a b c hf h
  · apply lift_divisible n l (-a) (-b) (-c)
    · have e : (16*(-a)^2+15*(-b)^2+11*(-c)^2+10*(-a)*(-b)+4*(-a)*(-c)+12*(-b)*(-c)) = (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) := by ring
      exact e.trans hf
    · have e : l + (11*(-a)-10*(-b)-4*(-c)) = l-r := by dsimp only [r]; ring
      exact e.symm ▸ h

private theorem cs (a b c d p q r s : ℤ) :
    (a*p+b*q+c*r+d*s)^2 ≤ (a^2+b^2+c^2+d^2)*(p^2+q^2+r^2+s^2) := by
  nlinarith only [sq_nonneg (a*q-b*p), sq_nonneg (a*r-c*p), sq_nonneg (a*s-d*p),
    sq_nonneg (b*r-c*q),sq_nonneg (b*s-d*q),sq_nonneg (c*s-d*r)]

private theorem positive_coord (l m n k : ℤ) (hl : 0 ≤ l) (hk : 0 < k)
    (h : (l-k*m)^2 ≤ 21*n) (hlarge : 21*n < l^2) : 0 < m := by
  by_contra! hm
  have : l ≤ l-k*m := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hm]
  nlinarith [sq_le_sq' (by linarith : -(l-k*m) ≤ l) this]

theorem positive_of_near_max (w x y z : ℤ) (hl : 0 ≤ (w+x+2*y+4*z))
    (hlarge : 21*(2*w^2+x^2+y^2+z^2) < ((w+x+2*y+4*z))^2) :
    0<w ∧ 0<x ∧ 0<y ∧ 0<z := by
  have hw := cs 0 1 2 4 0 x y z
  have hx := cs 1 0 2 4 w w y z
  have hy := cs 1 0 1 4 w w x z
  have hz := cs 1 0 1 2 w w x y
  refine ⟨positive_coord _ _ _ 1 hl (by decide) ?_ hlarge,
    positive_coord _ _ _ 1 hl (by decide) ?_ hlarge,
    positive_coord _ _ _ 2 hl (by decide) ?_ hlarge,
    positive_coord _ _ _ 4 hl (by decide) ?_ hlarge⟩ <;>
    nlinarith only [hw,hx,hy,hz,sq_nonneg w,sq_nonneg x,sq_nonneg y,sq_nonneg z]


open OMA.S_oeis_a275409

private theorem finite_reps (n : ℕ) : (({q : ℕ × ℕ × ℕ × ℕ | IsSquare ((q.1+q.2.1+2*q.2.2.1+4*q.2.2.2)) ∧ 2*q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n})).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : (ℕ × ℕ × ℕ × ℕ))).subset
  rintro ⟨w,x,y,z⟩ ⟨_,h⟩
  change 2*w^2+x^2+y^2+z^2=n at h
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  constructor <;> repeat' apply And.intro
  all_goals nlinarith only [h,Nat.le_self_pow (by decide : 2 ≠ 0) w,
    Nat.le_self_pow (by decide : 2 ≠ 0) x,Nat.le_self_pow (by decide : 2 ≠ 0) y,
    Nat.le_self_pow (by decide : 2 ≠ 0) z]

theorem shift_witness {n t : ℕ} (h : (21*(n:ℤ)<(t:ℤ)^4 ∧ ∃ a b c : ℤ, (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) = 43*n-2*(t:ℤ)^4)) :
    ∃ q ∈ ({q : ℕ × ℕ × ℕ × ℕ | IsSquare ((q.1+q.2.1+2*q.2.2.1+4*q.2.2.2)) ∧ 2*q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n}), (q.1+q.2.1+2*q.2.2.1+4*q.2.2.2) = t^2 := by
  obtain ⟨hlarge,u,v,s,he⟩ := h
  have hform : ∃ u v s : ℤ, (16*u^2+15*v^2+11*s^2+10*u*v+4*u*s+12*v*s) = 43*(n:ℤ)-2*((t:ℤ)^2)^2 := by
    exact ⟨u,v,s,by convert he using 1 <;> ring⟩
  obtain ⟨w,x,y,z,hq,hl⟩ := (signed_iff _ _).mpr hform
  have hpos := positive_of_near_max w x y z (hl ▸ sq_nonneg (t:ℤ))
    (by rw [hl,hq]; nlinarith only [hlarge])
  obtain ⟨hw,hx,hy,hz⟩ := hpos
  lift w to ℕ using hw.le
  lift x to ℕ using hx.le
  lift y to ℕ using hy.le
  lift z to ℕ using hz.le
  have hl' : w+x+2*y+4*z=t^2 := by exact_mod_cast hl
  refine ⟨(w,x,y,z),⟨⟨t,by simpa [pow_two] using hl'⟩,?_⟩,hl'⟩
  exact_mod_cast hq

/-- Positivity remains to be checked only where the ternary window is empty. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 10 → n ≠ 3 → (∀ t : ℕ, ¬ (21*(n:ℤ) < (t:ℤ)^4 ∧ ∃ a b c : ℤ,
      16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c = 43*n-2*(t:ℤ)^4)) → 0 < a n

/-- Only inputs with at most one represented shift can have a unique quadruple. -/
def H2 : Prop := ∀ n : ℕ, (∀ t u : ℕ, (21*(n:ℤ) < (t:ℤ)^4 ∧ ∃ a b c : ℤ,
      16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c = 43*n-2*(t:ℤ)^4) → (21*(n:ℤ) < (u:ℤ)^4 ∧ ∃ a b c : ℤ,
      16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c = 43*n-2*(u:ℤ)^4) → t = u) → a n = 1 →
  n ∈ ({0, 2, 7, 8, 9, 12, 14, 15, 22, 23, 24, 25, 36, 39, 44, 45, 60, 87, 98, 106, 110, 111, 183} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275409.main := by
  intro hzero hone n
  have fin := finite_reps n
  constructor
  · intro hn10 hn3
    by_cases h : ∃ t : ℕ, (21*(n:ℤ)<(t:ℤ)^4 ∧ ∃ a b c : ℤ, (16*a^2+15*b^2+11*c^2+10*a*b+4*a*c+12*b*c) = 43*n-2*(t:ℤ)^4)
    · obtain ⟨t,ht⟩ := h
      obtain ⟨q,hq,_⟩ := shift_witness ht
      change 0 < (({q : ℕ × ℕ × ℕ × ℕ | IsSquare ((q.1+q.2.1+2*q.2.2.1+4*q.2.2.2)) ∧ 2*q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n})).ncard
      exact (Set.ncard_pos fin).mpr ⟨q,hq⟩
    · exact hzero n hn10 hn3 (fun t ht => h ⟨t,ht⟩)
  · intro ha
    apply hone n _ ha
    intro t u ht hu
    by_contra hne
    obtain ⟨q,hq,hqt⟩ := shift_witness ht
    obtain ⟨r,hr,hru⟩ := shift_witness hu
    have hd : q ≠ r := by
      rintro rfl
      exact hne (by nlinarith only [hqt,hru])
    have sub : ({q,r} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆ ({q : ℕ × ℕ × ℕ × ℕ | IsSquare ((q.1+q.2.1+2*q.2.2.1+4*q.2.2.2)) ∧ 2*q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n}) := Set.insert_subset hq (Set.singleton_subset_iff.mpr hr)
    have hcount := Set.ncard_le_ncard sub fin
    rw [Set.ncard_pair hd] at hcount
    change (({q : ℕ × ℕ × ℕ × ℕ | IsSquare ((q.1+q.2.1+2*q.2.2.1+4*q.2.2.2)) ∧ 2*q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n})).ncard = 1 at ha
    omega

end OMA.R_oeis_a275409_R2
