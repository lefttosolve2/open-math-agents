import OMAStatements.S_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures

-- Credit: @braklouis
namespace OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R2
open OMA.S_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures

/-- Both directions of the parametrization of positive rational unit-circle coordinates. -/
def H1 : Prop :=
  (∀ m n : ℕ, 0 < n → n < m → ∃ t : ℕ, 0 < t ∧
    (2*m*n)^2 + t^2 = (m^2+n^2)^2) ∧
  (∀ x y g : ℕ, 0 < x → 0 < y → x^2+y^2=g^2 → ∃ m n : ℕ,
    0 < n ∧ n < m ∧ x*(m^2+n^2) = g*(2*m*n))

/-- The squared unit-circle coordinates at three rational slopes must add exactly. -/
def H2 : Prop :=
  ∃ m n r s u v : ℕ, 0 < n ∧ n < m ∧ 0 < s ∧ s < r ∧ 0 < v ∧ v < u ∧
    (2*m*n * (r^2+s^2) * (u^2+v^2))^2 +
    (2*r*s * (m^2+n^2) * (u^2+v^2))^2 =
    (2*u*v * (m^2+n^2) * (r^2+s^2))^2

theorem circle_coordinates : H1 := by
  constructor
  · intro m n hn hnm
    have h := Nat.pow_lt_pow_left hnm (by decide : 2 ≠ 0)
    refine ⟨m^2-n^2, by omega, ?_⟩
    have ht := Nat.sub_add_cancel h.le
    zify at ht ⊢
    nlinarith only [congrArg (fun z : ℤ => z^2) ht, congrArg (fun z : ℤ => z*(n:ℤ)^2) ht]
  · intro x y g hx hy h
    have hxg : x < g := by
      by_contra! hh
      nlinarith [Nat.pow_le_pow_left hh 2, sq_pos_of_pos hy]
    refine ⟨g+y,x,hx,by omega,?_⟩
    nlinarith only [congrArg (fun z : ℕ => x*z) h]

/-- Three right triangles with a common hypotenuse reconstruct a box whenever
one selected leg from each of them forms a right triangle. -/
theorem reconstruct {a b d e f c g : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h₁ : a^2+f^2=g^2) (h₂ : b^2+e^2=g^2) (h₃ : d^2+c^2=g^2)
    (h : a^2+b^2=d^2) : IsPerfectCuboid a b c := by
  exact ⟨ha,hb,hc,⟨d,by nlinarith only [h]⟩,⟨e,by nlinarith only [h,h₂,h₃]⟩,
    ⟨f,by nlinarith only [h,h₁,h₃]⟩,⟨g,by nlinarith only [h,h₃]⟩⟩

/-- At an odd prime-power space diagonal, two distinct adjacent edges cannot
both be units at the prime. The two factors below multiply to g²c², while
each lies strictly between zero and g². -/
theorem prime_power_pair {p k a b c e f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hne : a ≠ b)
    (he : a^2+c^2=e^2) (hf : b^2+c^2=f^2)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = (p ^ k) ^ 2) : p ∣ a ∨ p ∣ b := by
  by_contra! h
  have hae : a < e := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2, sq_pos_of_pos hc]
  have hbf : b < f := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2, sq_pos_of_pos hc]
  have hlt : a*b < e*f := (Nat.mul_lt_mul_of_pos_right hae hb).trans_le (Nat.mul_le_mul_left e hbf.le)
  let L := e*f-a*b
  let U := e*f+a*b
  have hl : L + a*b = e*f := Nat.sub_add_cancel hlt.le
  have hid : L*U = (p^k)^2*c^2 := by
    dsimp [U]
    nlinarith only [congrArg (fun z : ℕ => z*(e*f+a*b)) hl,
      congrArg (fun z : ℕ => z*f^2) he, congrArg (fun z : ℕ => a^2*z) hf,
      congrArg (fun z : ℕ => c^2*z) hf, congrArg (fun z : ℕ => z*c^2) hg]
  have hupper : U < (p^k)^2 := by
    dsimp [U]
    zify at he hf hg hne ⊢
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), sq_nonneg ((e:ℤ)-f),he,hf,hg]
  have hdp : p^(k*2) ∣ L*U := ⟨c^2, by rw [hid,pow_mul]⟩
  have hsmall (w : ℕ) (hw : 0 < w) (hwt : w < (p^k)^2) : ¬p^(k*2) ∣ w := by
    rw [pow_mul]
    exact fun hh => (Nat.le_of_dvd hw hh).not_gt hwt
  have hL : ¬p ∣ L := by
    intro hd
    have hdu : ¬p ∣ U := by
      intro hd'
      have hLU : L+2*(a*b) = U := by dsimp [U]; omega
      have hh : p ∣ (L+2*(a*b))-L := Nat.dvd_sub (hLU.symm ▸ hd') hd
      simp only [Nat.add_sub_cancel_left] at hh
      rcases hp.dvd_mul.mp hh with hh | hh
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
      · exact (hp.dvd_mul.mp hh).elim h.1 h.2
    exact hsmall L (Nat.sub_pos_of_lt hlt) (by dsimp [L,U] at *; omega)
      (hp.prime.pow_dvd_of_dvd_mul_right _ hdu hdp)
  exact hsmall U (by dsimp [U]; positivity) hupper (hp.prime.pow_dvd_of_dvd_mul_left _ hL hdp)

theorem unequal_face_legs {a b : ℕ} (ha : 0 < a) (hs : IsSquare (a^2+b^2)) : a ≠ b := by
  rintro rfl
  obtain ⟨d, hd⟩ := hs.exists_sq
  rw [← two_mul] at hd
  have hv := congrArg (fun n : ℕ => n.factorization 2) hd
  simp only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero 2 ha.ne'),
    Nat.factorization_pow, two_nsmul, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  omega

/-- All three edges share p if the body diagonal is a positive power of an odd prime p. -/
theorem prime_power_body {p k a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (box : IsPerfectCuboid a b c) (hg : a ^ 2 + b ^ 2 + c ^ 2 = (p ^ k) ^ 2) : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,-⟩ := box
  obtain ⟨d,hd⟩ := hab.exists_sq
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have ab := prime_power_pair hp hp2 ha hb hc (unequal_face_legs ha hab) he hf hg
  have ac := prime_power_pair hp hp2 ha hc hb (unequal_face_legs ha hac) hd
    (show c^2+b^2=f^2 by omega) (show a^2+c^2+b^2=(p^k)^2 by omega)
  have bc := prime_power_pair hp hp2 hb hc ha (unequal_face_legs hb hbc)
    (show b^2+a^2=d^2 by omega) (show c^2+a^2=e^2 by omega) (show b^2+c^2+a^2=(p^k)^2 by omega)
  have finish {x y z : ℕ} (hx : p ∣ x) (hy : p ∣ y) (hsum : x^2+y^2+z^2=(p^k)^2) : p ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    apply (Nat.dvd_add_right (dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2))).mp
    rw [hsum]
    exact pow_dvd_pow_of_dvd (dvd_pow_self p hk.ne') 2
  rcases ab with h | h
  · rcases bc with j | j
    · exact ⟨h,j,finish h j hg⟩
    · exact ⟨h,finish h j (by omega),j⟩
  · rcases ac with j | j
    · exact ⟨j,h,finish j h hg⟩
    · exact ⟨finish h j (by omega),h,j⟩

/-- Modulo four, a sum of three squares divisible by four has all three inputs even. -/
theorem even_edges {a b c g : ℕ} (hg : 2 ∣ g) (h : a^2+b^2+c^2=g^2) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have table : ∀ x y z : Fin 4, (x.val^2+y.val^2+z.val^2)%4=0 →
      x.val%2=0 ∧ y.val%2=0 ∧ z.val%2=0 := by decide
  obtain ⟨d,rfl⟩ := hg
  have eqn := congrArg (fun t => t%4) h
  have hf : ((2*d)^2)%4=0 := by rw [mul_pow]; simp
  rw [hf] at eqn
  have aux (t : ℕ) : (t%4)^2 ≡ t^2 [MOD 4] := (Nat.mod_modEq t 4).pow 2
  have hh := ((aux a).add (aux b)).add (aux c)
  have hz := table ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩ (Eq.trans hh eqn)
  dsimp at hz
  exact ⟨by omega,by omega,by omega⟩

theorem divide_body {p x y z g : ℕ} (hp : 0 < p) (box : IsPerfectCuboid (p*x) (p*y) (p*z))
    (hg : (p*x)^2+(p*y)^2+(p*z)^2=(p*g)^2) : IsPerfectCuboid x y z ∧ x^2+y^2+z^2=g^2 := by
  obtain ⟨hx,hy,hz,hab,hac,hbc,-⟩ := box
  have divide {i j : ℕ} (hs : IsSquare ((p*i)^2+(p*j)^2)) : IsSquare (i^2+j^2) := by
    obtain ⟨d,hd⟩ := hs.exists_sq
    rw [mul_pow,mul_pow,← Nat.mul_add] at hd
    obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show p^2 ∣ d^2 from ⟨_,hd.symm⟩)
    rw [mul_pow] at hd
    exact ⟨w, by simpa [pow_two] using Nat.eq_of_mul_eq_mul_left (pow_pos hp 2) hd⟩
  simp only [mul_pow,← Nat.mul_add] at hg
  have small := Nat.eq_of_mul_eq_mul_left (pow_pos hp 2) hg
  exact ⟨⟨Nat.pos_of_mul_pos_left hx,Nat.pos_of_mul_pos_left hy,Nat.pos_of_mul_pos_left hz,
    divide hab,divide hac,divide hbc,⟨g, by simpa only [pow_two] using small⟩⟩,small⟩

/-- Descent removes any common prime factor from the edges and the body diagonal. -/
theorem no_prime_power_body {p : ℕ} (hp : p.Prime) (k a b c : ℕ) (box : IsPerfectCuboid a b c)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = (p ^ k) ^ 2) : False := by
  induction k generalizing a b c with
  | zero =>
    obtain ⟨ha,hb,hc,-⟩ := box
    simp at hg
    nlinarith [sq_pos_of_pos ha,sq_pos_of_pos hb,sq_pos_of_pos hc]
  | succ k ih =>
    have common : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
      by_cases h : p = 2
      · subst p
        exact even_edges (dvd_pow_self 2 (Nat.succ_ne_zero k)) hg
      · exact prime_power_body hp h (Nat.succ_pos _) box hg
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := common
    rw [pow_succ' p k] at hg
    obtain ⟨smaller,hs⟩ := divide_body hp.pos box hg
    exact ih x y z smaller hs

/-- Every body diagonal, including that of a scaled box, has two distinct
prime factors congruent to one modulo four. Primes congruent to three are
removed by the sum-of-two-squares obstruction in each of the three faces. -/
theorem two_split_primes (g a b c : ℕ) (box : IsPerfectCuboid a b c)
    (hg : a^2 + b^2 + c^2 = g^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p ∣ g ∧ q ∣ g := by
  induction g using Nat.strong_induction_on generalizing a b c with
  | h g ih =>
    have hg₂ : 2 ≤ g := by
      by_contra! hh
      obtain ⟨ha,hb,hc,-⟩ := box
      have hle := Nat.pow_le_pow_left (show g ≤ 1 by omega) 2
      nlinarith [sq_pos_of_pos ha,sq_pos_of_pos hb,sq_pos_of_pos hc]
    by_cases clean : ∀ r : ℕ, r.Prime → r ∣ g → r%4=1
    · have hnp : ¬IsPrimePow g := by
        intro hpow
        obtain ⟨p,k,hp,-,rfl⟩ := (isPrimePow_nat_iff g).mp hpow
        exact no_prime_power_body hp k a b c box hg
      obtain ⟨p,hp,q,hq,hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hg₂).mp hnp
      have pp := Nat.prime_of_mem_primeFactors hp
      have pq := Nat.prime_of_mem_primeFactors hq
      have dp := Nat.dvd_of_mem_primeFactors hp
      have dq := Nat.dvd_of_mem_primeFactors hq
      exact ⟨p,q,pp,pq,hne,clean p pp dp,clean q pq dq,dp,dq⟩
    · push Not at clean
      obtain ⟨r,hr,hrg,hbad⟩ := clean
      have common : r ∣ a ∧ r ∣ b ∧ r ∣ c := by
        rcases hr.eq_two_or_odd' with rfl | hodd
        · exact even_edges hrg hg
        · obtain ⟨j,hj⟩ := hodd
          have h3 : r%4=3 := by omega
          have : Fact r.Prime := ⟨hr⟩
          have leg {x y : ℕ} (eqn : x^2+y^2=g^2) : r ∣ y := by
            by_contra hy
            have nz : (y : ZMod r) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff y r).mp h)
            have hz : ((x^2+y^2 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr
              (eqn.symm ▸ (hrg.trans (dvd_pow_self g (by decide : 2 ≠ 0))))
            push_cast at hz
            exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nz (eq_neg_of_add_eq_zero_left hz) h3
          obtain ⟨_,_,_,⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩,_⟩ := box
          exact ⟨leg (x:=f) (by nlinarith),leg (x:=e) (by nlinarith),leg (x:=d) (by nlinarith)⟩
      obtain ⟨t,rfl⟩ := hrg
      obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := common
      obtain ⟨small,ht⟩ := divide_body hr.pos box hg
      have ht₀ := Nat.pos_of_mul_pos_left (show 0 < r*t by omega)
      have hlt : t < r*t := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt ht₀
      obtain ⟨p,q,hp,hq,hne,hp4,hq4,dp,dq⟩ := ih t hlt x y z small ht
      exact ⟨p,q,hp,hq,hne,hp4,hq4,dp.trans (dvd_mul_left t r),dq.trans (dvd_mul_left t r)⟩

theorem three_primitive_directions {a b c g : ℕ} (box : IsPerfectCuboid a b c)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2) (units : (a*b*c).Coprime g) (S : Finset ℕ)
    (cover : ∀ x y : ℕ, 0<x → 0<y → x.Coprime y → x^2+y^2=g^2 → min x y ∈ S) : 3 ≤ S.card := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨d,hd⟩ := hab.exists_sq
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have ltface {x y z : ℕ} (hy : 0<y) (h : x^2+y^2=z^2) : x<z := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2,sq_pos_of_pos hy]
  have rep {x y : ℕ} (hx : 0<x) (hy : 0<y) (hunit : x.Coprime g) (h : x^2+y^2=g^2) : min x y ∈ S := by
    apply cover x y hx hy _ h
    have h₂ : (x.gcd y)^2 ∣ g^2 := h ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 2)
    exact Nat.dvd_one.mp (hunit ▸ Nat.dvd_gcd (Nat.gcd_dvd_left x y)
      ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h₂))
  have distinct {x y u v : ℕ} (hne : x ≠ y) (hu : y<u) (hv : x<v)
      (h : x^2+u^2=y^2+v^2) : min x u ≠ min y v := by
    have huv : u ≠ v := by
      rintro rfl
      exact hne ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega))
    simp only [min_def]
    split <;> split <;> omega
  have ab := distinct (unequal_face_legs ha hab) (ltface hc hf) (ltface hc he) (by omega)
  have ac := distinct (unequal_face_legs ha hac) (ltface hb (show c^2+b^2=f^2 by omega))
    (ltface hb hd) (by omega)
  have bc := distinct (unequal_face_legs hb hbc) (ltface ha (show c^2+a^2=e^2 by omega))
    (ltface ha (show b^2+a^2=d^2 by omega)) (by omega)
  have aS := rep ha (hb.trans (ltface hc hf)) units.coprime_mul_right.coprime_mul_right (by omega)
  have bS := rep hb (ha.trans (ltface hc he)) units.coprime_mul_right.coprime_mul_left (by omega)
  have cS := rep hc (ha.trans (ltface hb hd)) units.coprime_mul_left (by omega)
  have sub : ({min a f,min b e,min c d} : Finset ℕ) ⊆ S := by simpa [Finset.insert_subset_iff] using And.intro aS (And.intro bS cS)
  simpa [Finset.card_insert_of_notMem,ab,ac,bc] using Finset.card_le_card sub

/-- In the two-prime branch the even exceptional edge, after a full prime
power is cancelled, would force P²D=4ABC for the primitive right
triangles of hypotenuses P and Q. This factor configuration is impossible. -/
theorem no_even_full_factor {p k P Q A B C D : ℕ} (hp : p.Prime) (hp₃ : 2 < p)
    (hk : 0 < k) (hP : P=p^k) (hq : ¬p ∣ Q)
    (hC : 0<C) (hD : 0<D)
    (hab : A^2+B^2=P^2) (hcd : C^2+D^2=Q^2)
    (hcop : P.Coprime (4*A*B)) (hcop' : C.Coprime D) : P^2*D ≠ 4*A*B*C := by
  intro heq
  have dC : P^2 ∣ C := (hcop.pow_left 2).dvd_of_dvd_mul_left ⟨D,heq.symm⟩
  have dP : C ∣ P^2 := hcop'.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_left C (4*A*B))
  have eqC : C=P^2 := Nat.dvd_antisymm dP dC
  have h₀ : 0<P := hP ▸ pow_pos hp.pos k
  have eqD : D=4*A*B := Nat.eq_of_mul_eq_mul_left (pow_pos h₀ 2) (by rw [heq,eqC,mul_comm (4*A*B)])
  have hDb : D ≤ 2*P^2 := by
    zify at hab eqD ⊢
    nlinarith only [sq_nonneg ((A:ℤ)-B),hab,eqD]
  have hDQ : D < Q := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2,sq_pos_of_pos hC]
  have hQ : Q < C+D := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2,Nat.mul_pos hC hD]
  have hP₃ : 3 ≤ P := by
    have hle := Nat.le_of_dvd h₀ (hP ▸ dvd_pow_self p hk.ne')
    omega
  have big : 5*P^2 < P^2*P^2 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos h₀ 2)
  have bound : Q+D < p^(k*4) := by
    rw [pow_mul,← hP,show P^4=P^2*P^2 by ring]
    omega
  have product : (Q-D)*(Q+D) = p^(k*4) := by
    rw [pow_mul,← hP]
    have ht := Nat.sub_add_cancel hDQ.le
    nlinarith only [congrArg (fun n : ℕ => n*(Q+D)) ht,hcd,congrArg (fun n : ℕ => n^2) eqC]
  have div : p^(k*4) ∣ (Q-D)*(Q+D) := product.symm ▸ dvd_refl _
  have hlow : ¬p ∣ Q-D := by
    intro h₁
    have h₂ : ¬p ∣ Q+D := by
      intro h₂
      have hh := dvd_add h₁ h₂
      have htw : Q-D+(Q+D)=2*Q := by omega
      rw [htw] at hh
      rcases hp.dvd_mul.mp hh with hh | hh
      · have := Nat.le_of_dvd (by decide : 0<2) hh
        omega
      · exact hq hh
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hDQ) (hp.prime.pow_dvd_of_dvd_mul_right _ h₂ div)
    omega
  exact bound.not_ge (Nat.le_of_dvd (by omega) (hp.prime.pow_dvd_of_dvd_mul_left _ hlow div))

theorem no_odd_full_factor {X D W : ℕ} (hx : 0<X) (hd : 0<D) (hw : ¬2 ∣ W) :
    2*X^2 ≠ W*D^2 := by
  intro eqn
  have hw₀ : W ≠ 0 := by rintro rfl; simp at hw
  have h := congrArg (fun n : ℕ => n.factorization 2) eqn
  simp only [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (pow_ne_zero 2 hx.ne'),
    Nat.factorization_mul hw₀ (pow_ne_zero 2 hd.ne'),Nat.factorization_pow,two_nsmul,
    Finsupp.add_apply,Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd hw] at h
  omega

/-- Each prime power must go wholly to one factor. If the hypotenuse has only
these two primes, the two primes must choose opposite factors. -/
theorem opposite_factors {p q i j a b c e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpu : ¬p ∣ 2*(a*b)) (hqu : ¬q ∣ 2*(a*b)) (hb : 0<b) (hc : 0<c) (hab : a ≠ b)
    (he : a^2 + c^2 = e^2) (hf : b^2 + c^2 = f^2)
    (hg : a^2 + b^2 + c^2 = (p^i*q^j)^2) : p ∣ e*f+a*b ↔ ¬q ∣ e*f+a*b := by
  have ltface {x y : ℕ} (hh : x^2+c^2=y^2) : x<y := by
    by_contra! ht
    nlinarith [Nat.pow_le_pow_left ht 2,sq_pos_of_pos hc]
  have hlt := (Nat.mul_lt_mul_of_pos_right (ltface he) hb).trans_le (Nat.mul_le_mul_left e (ltface hf).le)
  let L := e*f-a*b
  let U := e*f+a*b
  have hL : L+a*b=e*f := Nat.sub_add_cancel hlt.le
  have hU : L+2*(a*b)=U := by dsimp [U]; omega
  have hs : U < (p^i*q^j)^2 := by
    dsimp [U]
    zify at he hf hg hab ⊢
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hab),sq_nonneg ((e:ℤ)-f),he,hf,hg]
  have iden : L*U = (p^i*q^j)^2*c^2 := by
    dsimp [U]
    nlinarith only [congrArg (fun z : ℕ => z*(e*f+a*b)) hL,
      congrArg (fun z : ℕ => z*f^2) he,congrArg (fun z : ℕ => a^2*z) hf,
      congrArg (fun z : ℕ => c^2*z) hf,congrArg (fun z : ℕ => z*c^2) hg]
  have div : p^(i*2)*q^(j*2) ∣ L*U := ⟨c^2,by rw [iden,mul_pow,pow_mul,pow_mul]⟩
  have choose {r n : ℕ} (hr : r.Prime) (hu : ¬r ∣ 2*(a*b)) (hd : r^n ∣ L*U) :
      (r ∣ U → r^n ∣ U) ∧ (¬r ∣ U → r^n ∣ L) := by
    refine ⟨fun h => hr.prime.pow_dvd_of_dvd_mul_left _ (fun h' => hu ?_) hd,
      fun h => hr.prime.pow_dvd_of_dvd_mul_right _ h hd⟩
    have H := Nat.dvd_sub h h'
    rwa [← hU,Nat.add_sub_cancel_left] at H
  have pp := choose hp hpu ((dvd_mul_right _ _).trans div)
  have qq := choose hq hqu ((dvd_mul_left _ _).trans div)
  have full {w : ℕ} (hw : 0<w) (hsmall : w≤U) (h₁ : p^(i*2) ∣ w) (h₂ : q^(j*2) ∣ w) : False := by
    have h := Nat.le_of_dvd hw ((((Nat.coprime_primes hp hq).mpr hne).pow _ _).mul_dvd_of_dvd_of_dvd h₁ h₂)
    rw [pow_mul,pow_mul,← mul_pow] at h
    omega
  change p ∣ U ↔ ¬q ∣ U
  constructor
  · exact fun h j => full (by dsimp [U]; omega) le_rfl (pp.1 h) (qq.1 j)
  · intro j
    by_contra h
    exact full (Nat.sub_pos_of_lt hlt) (by omega) (pp.2 h) (qq.2 j)

/-- Over each residue field, the ratios of complementary face diagonal to
edge are the two roots of minus one. Equality of these ratios labels the
three pairs with an even number of unequal pairs. -/
theorem local_signs {r g a b c f e d : ℕ} (hr : r.Prime) (hrg : r ∣ g)
    (ha : ¬r ∣ a) (hb : ¬r ∣ b) (hc : ¬r ∣ c)
    (h₁ : a^2+f^2=g^2) (h₂ : b^2+e^2=g^2) (h₃ : c^2+d^2=g^2) :
    (r ∣ f*e+a*b) ↔ ((r ∣ f*d+a*c) ↔ (r ∣ e*d+b*c)) := by
  have : Fact r.Prime := ⟨hr⟩
  have nz {x : ℕ} (h : ¬r ∣ x) : (x : ZMod r) ≠ 0 := fun hh => h ((ZMod.natCast_eq_zero_iff x r).mp hh)
  have root {x y : ℕ} (hx : ¬r ∣ x) (eqn : x^2+y^2=g^2) : ((y : ZMod r)/x)^2 = -1 := by
    have hh : ((x^2+y^2 : ℕ) : ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ r).mpr
      (eqn.symm ▸ hrg.trans (dvd_pow_self g (by decide : 2 ≠ 0)))
    push_cast at hh
    rw [div_pow,div_eq_iff (pow_ne_zero 2 (nz hx))]
    linear_combination hh
  have link {x y u v : ℕ} (hx : ¬r ∣ x) (hy : ¬r ∣ y) (rv : ((v : ZMod r)/y)^2 = -1) :
      (r ∣ u*v+x*y) ↔ (u : ZMod r)/x=(v : ZMod r)/y := by
    have nv : (v : ZMod r)/y ≠ 0 := by intro h; simp [h] at rv
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have prod : (u : ZMod r)*v+(x : ZMod r)*y=0 ↔ ((u : ZMod r)/x)*((v : ZMod r)/y) = -1 := by
      rw [div_mul_div_comm,div_eq_iff (mul_ne_zero (nz hx) (nz hy))]
      constructor <;> intro h <;> linear_combination h
    rw [prod,← rv,pow_two]
    exact ⟨mul_right_cancel₀ nv,fun h => congrArg (fun t : ZMod r => t*((v : ZMod r)/y)) h⟩
  have rf := root ha h₁
  have re := root hb h₂
  have rd := root hc h₃
  rw [link ha hb re,link ha hc rd,link hb hc rd]
  generalize (f : ZMod r)/a = x at rf ⊢
  generalize (e : ZMod r)/b = y at re ⊢
  generalize (d : ZMod r)/c = z at rd ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (re.trans rf.symm) with h|h <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (rd.trans rf.symm) with j|j <;> simp [h,j,eq_comm]

theorem two_prime_body_forces_common_factor {p q i j a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hi : 0 < i) (hj : 0 < j)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2 = (p^i*q^j)^2) :
    p ∣ a*b*c ∨ q ∣ a*b*c := by
  by_contra! h
  have dp : p ∣ p^i*q^j := dvd_mul_of_dvd_left (dvd_pow_self p hi.ne') _
  have dq : q ∣ p^i*q^j := dvd_mul_of_dvd_right (dvd_pow_self q hj.ne') _
  have odd {r : ℕ} (hr : r ∣ p^i*q^j) (hu : ¬ r ∣ a*b*c) : r ≠ 2 := by
    rintro rfl
    exact hu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_edges hr hg).1 _) _)
  have units {r : ℕ} (hr : r.Prime) (hu : ¬ r ∣ a*b*c) : ¬r∣a ∧ ¬r∣b ∧ ¬r∣c := by
    simpa only [hr.dvd_mul,not_or,and_assoc] using hu
  obtain ⟨pa,pb,pc⟩ := units hp h.1
  obtain ⟨qa,qb,qc⟩ := units hq h.2
  have clean {r x y : ℕ} (hr : r.Prime) (h₂ : r ≠ 2) (hx : ¬r∣x) (hy : ¬r∣y) : ¬r ∣ 2*(x*y) := by
    simpa only [hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,not_or] using And.intro h₂ (And.intro hx hy)
  have op := odd dp h.1
  have oq := odd dq h.2
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨d,hd⟩ := hab.exists_sq
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have s₁ := show a^2+f^2=(p^i*q^j)^2 by omega
  have s₂ := show b^2+e^2=(p^i*q^j)^2 by omega
  have s₃ := show c^2+d^2=(p^i*q^j)^2 by omega
  have locp := local_signs hp dp pa pb pc s₁ s₂ s₃
  have locq := local_signs hq dq qa qb qc s₁ s₂ s₃
  have ab := opposite_factors hp hq hne (clean hp op pa pb) (clean hq oq qa qb) hb hc
    (unequal_face_legs ha hab) he hf hg
  have ac := opposite_factors hp hq hne (clean hp op pa pc) (clean hq oq qa qc) hc hb
    (unequal_face_legs ha hac) hd (show c^2+b^2=f^2 by omega) (show a^2+c^2+b^2=(p^i*q^j)^2 by omega)
  have bc := opposite_factors hp hq hne (clean hp op pb pc) (clean hq oq qb qc) hc ha
    (unequal_face_legs hb hbc) (show b^2+a^2=d^2 by omega) (show c^2+a^2=e^2 by omega)
    (show b^2+c^2+a^2=(p^i*q^j)^2 by omega)
  rw [mul_comm e f] at ab
  rw [mul_comm d f] at ac
  rw [mul_comm d e] at bc
  tauto

/-- If p^i divides the diagonal and p^t divides the remaining edge, the
whole p^(2i+2t) goes to a single factor smaller than the squared diagonal. -/
theorem shared_prime_triangle_factor {p i t g a b c e f D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : ¬p ∣ a) (hpb : ¬p ∣ b) (hd : p^i ∣ g) (hc' : p^t ∣ c)
    (hb : 0<b) (hc : 0<c) (hne : a ≠ b) (he : a^2+c^2=e^2) (hf : b^2+c^2=f^2)
    (hg : a^2 + b^2 + c^2 = g^2) (hD₁ : D ∣ a*b) (hD₂ : D ∣ e*f) :
    ∃ X Y : ℕ, 0<X ∧ X<g^2 ∧ D ∣ X ∧ p^((i+t)*2) ∣ X ∧ X^2+Y^2=(g^2)^2 ∧ (2 ∣ X ↔ 2 ∣ c) ∧ (X=e*f+a*b ∨ X=e*f-a*b) ∧ c^2<X ∧ X ∣ g^2*c^2 ∧
      ∃ V W : ℕ, 0<V ∧ ¬p ∣ V ∧ X*V=g^2*c^2 ∧ V^2+W^2=(g^2)^2 ∧ (2 ∣ V ↔ 2 ∣ c) := by
  have ltface {x y : ℕ} (eqn : x^2+c^2=y^2) : x<y := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2,sq_pos_of_pos hc]
  have hlt := (Nat.mul_lt_mul_of_pos_right (ltface he) hb).trans_le (Nat.mul_le_mul_left e (ltface hf).le)
  let L := e*f-a*b
  let U := e*f+a*b
  have hL : L+a*b=e*f := Nat.sub_add_cancel hlt.le
  have hU : L+2*(a*b)=U := by dsimp [U]; omega
  have hs : U<g^2 := by
    dsimp [U]
    zify at he hf hg hne ⊢
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),sq_nonneg ((e:ℤ)-f),he,hf,hg]
  have iden : L*U = g^2*c^2 := by
    dsimp [U]
    nlinarith only [congrArg (fun z : ℕ => z*(e*f+a*b)) hL,
      congrArg (fun z : ℕ => z*f^2) he,congrArg (fun z : ℕ => a^2*z) hf,
      congrArg (fun z : ℕ => c^2*z) hf,congrArg (fun z : ℕ => z*c^2) hg]
  have lower {V W : ℕ} (prod : V*W=g^2*c^2) (small : W<g^2) : c^2<V := by
    by_contra! h
    have H := Nat.mul_lt_mul_of_le_of_lt h small (sq_pos_of_pos hc)
    rw [prod,mul_comm (g^2)] at H
    exact H.false
  have parity : 2 ∣ L ↔ 2 ∣ c := by
    constructor
    · intro h
      have d := dvd_mul_of_dvd_left h U
      rw [iden] at d
      rcases Nat.prime_two.dvd_mul.mp d with d|d
      · exact (even_edges (Nat.prime_two.dvd_of_dvd_pow d) hg).2.2
      · exact Nat.prime_two.dvd_of_dvd_pow d
    · intro h
      have d : 2 ∣ L*U := iden ▸ dvd_mul_of_dvd_right (h.trans (dvd_pow_self c (by decide : 2 ≠ 0))) _
      rcases Nat.prime_two.dvd_mul.mp d with h|h <;> omega
  have div : p^((i+t)*2) ∣ L*U := by
    rw [iden,← mul_pow,pow_mul,pow_add]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul hd hc') 2
  have normprod : (a^2+f^2)*(b^2+e^2)=(g^2)^2 := by
    rw [show a^2+f^2=g^2 by omega,show b^2+e^2=g^2 by omega]
    ring
  have triU : U^2+((a : ℤ)*e-(b : ℤ)*f).natAbs^2=(g^2)^2 := by
    dsimp [U]
    zify at normprod ⊢
    rw [sq_abs]
    linear_combination normprod
  have triL : L^2+(a*e+b*f)^2=(g^2)^2 := by
    zify at hL normprod ⊢
    linear_combination normprod + (L+(e:ℤ)*f-a*b)*hL
  by_cases h : p ∣ U
  · have hn : ¬p ∣ L := by
      intro h'
      have H := Nat.dvd_sub h h'
      rw [← hU,Nat.add_sub_cancel_left] at H
      simpa only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,hp2,hpa,hpb,or_self] using H
    refine ⟨U,((a : ℤ)*e-(b : ℤ)*f).natAbs,by dsimp [U]; omega,hs,dvd_add hD₂ hD₁,
      hp.prime.pow_dvd_of_dvd_mul_left _ hn div,triU,(show 2 ∣ U ↔ 2 ∣ c by omega),Or.inl rfl,
      lower ((mul_comm U L).trans iden) (by omega),iden ▸ dvd_mul_left U L,
      L,_,Nat.sub_pos_of_lt hlt,hn,(mul_comm U L).trans iden,triL,parity⟩
  · refine ⟨L,a*e+b*f,Nat.sub_pos_of_lt hlt,by omega,Nat.dvd_sub hD₂ hD₁,
      hp.prime.pow_dvd_of_dvd_mul_right _ h div,triL,parity,Or.inr rfl,lower iden hs,iden ▸ dvd_mul_right L U,
      U,_,by dsimp [U]; omega,h,iden,triU,by omega⟩

theorem shared_prime_triangle {p i t g a b c e f D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : ¬p ∣ a) (hpb : ¬p ∣ b) (hd : p^i ∣ g) (hc' : p^t ∣ c)
    (hb : 0<b) (hc : 0<c) (hne : a ≠ b) (he : a^2+c^2=e^2) (hf : b^2+c^2=f^2)
    (hg : a^2 + b^2 + c^2 = g^2) (hD₁ : D ∣ a*b) (hD₂ : D ∣ e*f) :
    ∃ X Y : ℕ, 0<X ∧ X<g^2 ∧ D ∣ X ∧ p^((i+t)*2) ∣ X ∧ X^2+Y^2=(g^2)^2 := by
  obtain ⟨X,Y,hx,hu,hD,hpX,tri,_⟩ := shared_prime_triangle_factor hp hp2 hpa hpb hd hc' hb hc hne he hf hg hD₁ hD₂
  exact ⟨X,Y,hx,hu,hD,hpX,tri⟩

private theorem primitive_edge_units {p i t m a b c : ℕ} (hp : p.Prime) (hi : 0 < i) (ht : 0 < t)
    (prim : a.gcd (b.gcd c)=1) (hc' : p^t ∣ c) (hg : a^2+b^2+c^2=(p^i*m)^2) :
    p ≠ 2 ∧ ¬p ∣ a ∧ ¬p ∣ b := by
  have dp : p ∣ p^i*m := dvd_mul_of_dvd_left (dvd_pow_self p hi.ne') _
  have dc : p ∣ c := (dvd_pow_self p ht.ne').trans hc'
  have forbid {r : ℕ} (hr : r.Prime) (ha : r ∣ a) (hb : r ∣ b) (hc : r ∣ c) : False := by
    have H := Nat.dvd_gcd ha (Nat.dvd_gcd hb hc)
    rw [prim] at H
    exact hr.not_dvd_one H
  have odd : p ≠ 2 := by
    rintro rfl
    obtain ⟨ha,hb,hc⟩ := even_edges dp hg
    exact forbid Nat.prime_two ha hb hc
  have third {x y z : ℕ} (hx : p ∣ x) (hy : p ∣ y) (eqn : x ^ 2 + y ^ 2 + z ^ 2 = (p^i*m)^2) : p ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    apply (Nat.dvd_add_right (dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2))).mp
    rw [eqn]
    exact pow_dvd_pow_of_dvd dp 2
  have pa : ¬p ∣ a := fun h => forbid hp h (third h dc (by omega)) dc
  have pb : ¬p ∣ b := fun h => forbid hp (third h dc (by omega)) h dc
  exact ⟨odd,pa,pb⟩

/-- At any primitive box the non-p part of the body diagonal exceeds every
power of p dividing an edge, whenever p divides the diagonal. -/
theorem primitive_edge_triangle {p i t m a b c : ℕ} (hp : p.Prime) (hi : 0 < i) (ht : 0 < t)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (hc' : p^t ∣ c)
    (hg : a^2+b^2+c^2=(p^i*m)^2) : p ≠ 2 ∧ ¬p ∣ a.gcd c * b.gcd c ∧
      ∃ X Y : ℕ, 0<X ∧ X<(p^i*m)^2 ∧ a.gcd c * b.gcd c ∣ X ∧ p^((i+t)*2) ∣ X ∧ X^2+Y^2=((p^i*m)^2)^2 := by
  obtain ⟨odd,pa,pb⟩ := primitive_edge_units hp hi ht prim hc' hg
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have diag {x y : ℕ} (eqn : x^2+c^2=y^2) : x.gcd c ∣ y := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← eqn]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x c) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x c) 2)
  have cop : ¬p ∣ a.gcd c * b.gcd c := fun h => (hp.dvd_mul.mp h).elim
    (fun j => pa (j.trans (Nat.gcd_dvd_left _ _))) (fun j => pb (j.trans (Nat.gcd_dvd_left _ _)))
  refine ⟨odd,cop,?_⟩
  exact shared_prime_triangle hp odd pa pb (dvd_mul_right (p^i) m) hc' hb hc
    (unequal_face_legs ha hab) he hf hg (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (mul_dvd_mul (diag he) (diag hf))

theorem primitive_edge_gcd_bound {p i t m a b c : ℕ} (hp : p.Prime) (hi : 0 < i) (ht : 0 < t)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (hc' : p^t ∣ c)
    (hg : a^2+b^2+c^2=(p^i*m)^2) : a.gcd c * b.gcd c * (p^t)^2 < m^2 := by
  obtain ⟨_,cop,X,_,hX,hupper,hD,hpX,_⟩ := primitive_edge_triangle hp hi ht box prim hc' hg
  have hco := ((hp.coprime_iff_not_dvd.mpr cop).pow_left ((i+t)*2)).symm
  have H := (Nat.le_of_dvd hX (hco.mul_dvd_of_dvd_of_dvd hD hpX)).trans_lt hupper
  apply Nat.lt_of_mul_lt_mul_left (a := (p^i)^2)
  calc
    _ = a.gcd c * b.gcd c * p^((i+t)*2) := by rw [pow_mul,pow_add]; ring
    _ < (p^i*m)^2 := H
    _ = _ := by ring

theorem face_four {x y : ℕ} (hs : IsSquare (x^2+y^2)) : 4 ∣ x ∨ 4 ∣ y := by
  obtain ⟨z,hz⟩ := hs.exists_sq
  have table : ∀ u : Fin 16, u.val^2%16=0 ∧ u.val%4=0 ∨ u.val^2%16=1 ∨
      u.val^2%16=4 ∨ u.val^2%16=9 := by decide
  have residues (u : ℕ) : (u^2%16=0 ∧ 4 ∣ u) ∨ u^2%16=1 ∨ u^2%16=4 ∨ u^2%16=9 := by
    have h := table ⟨u%16,by omega⟩
    dsimp at h
    have eqn : (u%16)^2 ≡ u^2 [MOD 16] := (Nat.mod_modEq u 16).pow 2
    change (u%16)^2%16=u^2%16 at eqn
    rw [eqn] at h
    omega
  have eqn := congrArg (fun n : ℕ => n%16) hz
  change (x^2+y^2)%16=z^2%16 at eqn
  rw [Nat.add_mod] at eqn
  have hx := residues x
  have hy := residues y
  have hz' := residues z
  omega

/-- For an even edge, the other factor of the body diagonal must exceed
_twice_ every prime power shared with this edge. -/
theorem primitive_even_edge_bound {p i t m a b c : ℕ} (hp : p.Prime) (hi : 0 < i) (ht : 0 < t)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (hc' : p^t ∣ c) (evenC : 2 ∣ c)
    (hg : a^2+b^2+c^2=(p^i*m)^2) : 2*p^t < m := by
  have H := primitive_edge_gcd_bound hp hi ht box prim hc' hg
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  have c4 : 4 ∣ c := by
    by_contra h
    have da := (face_four hac).resolve_right h
    have db := (face_four hbc).resolve_right h
    have nope := Nat.dvd_gcd ((by decide : 2 ∣ 4).trans da) (Nat.dvd_gcd ((by decide : 2 ∣ 4).trans db) evenC)
    rw [prim] at nope
    omega
  have small {x y : ℕ} (h : 4 ∣ x) (hx : 0<x) (hy : 0<y) : 4 ≤ x.gcd c * y.gcd c := by
    have H₁ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h c4)
    exact H₁.trans (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ hy))
  have lower : 4 ≤ a.gcd c * b.gcd c := by
    rcases face_four hab with da|db
    · exact small da ha hb
    · rw [mul_comm]
      exact small db hb ha
  by_contra! h
  have h₁ := Nat.pow_le_pow_left h 2
  have h₂ := Nat.mul_le_mul_right ((p^t)^2) lower
  nlinarith only [h₁,h₂,H]

/-- A full prime power in one leg forces its square into one of the two
conjugate factors formed from the hypotenuse and the other leg. -/
theorem leg_prime_square_bound {p k H X Y : ℕ} (hp : p.Prime) (odd : p ≠ 2) (cop : ¬p ∣ H)
    (hx : 0<X) (hd : p^k ∣ X) (tri : X^2+Y^2=H^2) :
    p^(2*k)<2*H ∧ (2 ∣ X → p^(2*k)<H) := by
  have ltY : Y<H := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2,sq_pos_of_pos hx]
  have sub := Nat.sub_add_cancel ltY.le
  have iden : (H-Y)*(H+Y)=X^2 := by
    nlinarith only [congrArg (fun z : ℕ => z*(H+Y)) sub,tri]
  have div : p^(2*k) ∣ (H-Y)*(H+Y) := by
    rw [iden,Nat.mul_comm 2 k,pow_mul]
    exact pow_dvd_pow_of_dvd hd 2
  have same (evenX : 2 ∣ X) : 2 ∣ H-Y ∧ 2 ∣ H+Y := by
    have prod : 2 ∣ (H-Y)*(H+Y) := iden.symm ▸ evenX.trans (dvd_pow_self X (by decide : (2:ℕ) ≠ 0))
    rcases Nat.prime_two.dvd_mul.mp prod with h|h <;> constructor <;> omega
  have copow := ((hp.coprime_iff_not_dvd.mpr (fun j => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp j))).pow_left (2*k)).symm
  have finish {F : ℕ} (fpos : 0<F) (fsmall : F<2*H) (df : p^(2*k) ∣ F) (ef : 2 ∣ X → 2 ∣ F) :
      p^(2*k)<2*H ∧ (2 ∣ X → p^(2*k)<H) := by
    refine ⟨(Nat.le_of_dvd fpos df).trans_lt fsmall,fun h => ?_⟩
    have hh := Nat.le_of_dvd fpos (copow.mul_dvd_of_dvd_of_dvd (ef h) df)
    omega
  by_cases h : p ∣ H+Y
  · have hn : ¬p ∣ H-Y := by
      intro hh
      have both := dvd_add hh h
      rw [show H-Y+(H+Y)=2*H by omega] at both
      exact (hp.dvd_mul.mp both).elim (fun j => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp j)) cop
    exact finish (by omega) (by omega) (hp.prime.pow_dvd_of_dvd_mul_left _ hn div) (fun h => (same h).2)
  · exact finish (Nat.sub_pos_of_lt ltY) (by omega) (hp.prime.pow_dvd_of_dvd_mul_right _ h div) (fun h => (same h).1)

/-- Cancelling the body diagonal's p-part from the composed right triangle
leaves a leg divisible by p^(2t) and a hypotenuse exactly m². -/
theorem normalize_composed_triangle {p i t m X Y : ℕ} (hp : p.Prime) (hx : 0<X)
    (hd : p^((i+t)*2) ∣ X) (tri : X^2+Y^2=((p^i*m)^2)^2) :
    ∃ x y : ℕ, 0<x ∧ X=(p^i)^2*x ∧ p^(2*t) ∣ x ∧ x^2+y^2=(m^2)^2 := by
  have fac : p^((i+t)*2) = (p^i)^2*p^(2*t) := by rw [add_mul,pow_add,Nat.mul_comm 2 t,pow_mul p i 2]
  rw [fac] at hd
  obtain ⟨w,hw⟩ := hd
  let x := p^(2*t)*w
  have ex : X=(p^i)^2*x := by rw [hw]; dsimp [x]; ring
  have unit : 0<(p^i)^2 := pow_pos (pow_pos hp.pos i) 2
  have dy : (p^i)^2 ∣ Y := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    apply (Nat.dvd_add_right (pow_dvd_pow_of_dvd (show (p^i)^2 ∣ X from ⟨x,ex⟩) 2)).mp
    rw [tri,mul_pow,mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨y,ey⟩ := dy
  have xpos : 0<x := by
    by_contra! h
    have hzero : x=0 := by omega
    rw [ex,hzero,mul_zero] at hx
    omega
  refine ⟨x,y,xpos,ex,dvd_mul_right _ _,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos unit 2)
  rw [ex,ey] at tri
  convert tri using 1 <;> ring

/-- This quartic bound applies to every positive shared valuation when p^i
is the full p-part of the diagonal. -/
theorem primitive_edge_quartic_bound {p i t m a b c : ℕ} (hp : p.Prime) (hi : 0 < i) (ht : 0 < t)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (hc' : p^t ∣ c)
    (hg : a^2+b^2+c^2=(p^i*m)^2) (cop : ¬p ∣ m) : p^(4*t) < 2*m^2 ∧ (2 ∣ c → p^(2*t) < m) := by
  obtain ⟨odd,_,X,Y,hX,_,hD,hpX,tri⟩ := primitive_edge_triangle hp hi ht box prim hc' hg
  obtain ⟨x,y,hx,ex,hd,norm⟩ := normalize_composed_triangle hp hX hpX tri
  have H := leg_prime_square_bound hp odd (fun h => cop (hp.dvd_of_dvd_pow h)) hx hd norm
  refine ⟨by simpa [show 2*(2*t)=4*t by ring] using H.1,fun ec => ?_⟩
  have evenD : 2 ∣ a.gcd c * b.gcd c := by
    rcases face_four box.2.2.2.1 with da|db
    · exact dvd_mul_of_dvd_left (Nat.dvd_gcd ((by decide : 2 ∣ 4).trans da) ec) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_gcd ((by decide : 2 ∣ 4).trans db) ec) _
  have dX := evenD.trans hD
  rw [ex] at dX
  have evenx := (Nat.prime_two.dvd_mul.mp dX).resolve_left (fun h => odd
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h))).symm)
  have bound := H.2 evenx
  rw [Nat.mul_comm 2 (2*t),pow_mul] at bound
  by_contra! hh
  exact bound.not_ge (Nat.pow_le_pow_left hh 2)

private theorem cancel_triangle_scale {d x y h H : ℕ} (dpos : 0<d) (dx : d ∣ x)
    (eh : H=d*h) (tri : x^2+y^2=H^2) : ∃ u v : ℕ, x=d*u ∧ u^2+v^2=h^2 := by
  obtain ⟨u,ex⟩ := dx
  have dy : d ∣ y := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    apply (Nat.dvd_add_right (pow_dvd_pow_of_dvd (show d ∣ x from ⟨u,ex⟩) 2)).mp
    rw [tri,eh,mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨v,ey⟩ := dy
  refine ⟨u,v,ex,Nat.eq_of_mul_eq_mul_left (pow_pos dpos 2) ?_⟩
  rw [ex,ey,eh] at tri
  convert tri using 1 <;> ring

/-- A power of the other diagonal prime on a distinct edge cancels from the
composed triangle. The quartic bound gains that entire prime power. -/
theorem distinct_edge_quartic_bound {p q i j t s a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (ht : 0 < t) (hs : s≤j) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (da : q^s ∣ a)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) :
    p^(4*t)<2*q^(2*j-s) ∧ (2 ∣ c → p^(4*t)<q^(2*j-s)) := by
  obtain ⟨odd,pa,pb⟩ := primitive_edge_units hp hi ht prim dc hg
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have dg : q^s ∣ p^i*q^j := dvd_mul_of_dvd_right (pow_dvd_pow q hs) _
  have df : q^s ∣ f := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    apply (Nat.dvd_add_right (pow_dvd_pow_of_dvd da 2)).mp
    rw [show a^2+f^2=(p^i*q^j)^2 by omega]
    exact pow_dvd_pow_of_dvd dg 2
  obtain ⟨X,Y,hX,_,dX,pX,tri,parity,_⟩ := shared_prime_triangle_factor hp odd pa pb
    (dvd_mul_right (p^i) (q^j)) dc hb hc (unequal_face_legs ha hab) he hf hg
    (dvd_mul_of_dvd_left da b) (dvd_mul_of_dvd_right df e)
  obtain ⟨x,y,hx,ex,dx,norm⟩ := normalize_composed_triangle hp hX pX tri
  have cop := (Nat.coprime_primes hp hq).mpr ne
  rw [ex] at dX
  have dqx := ((cop.symm.pow s i).pow_right 2).dvd_of_dvd_mul_left dX
  have eh : (q^j)^2=q^s*q^(2*j-s) := by rw [← pow_mul,← pow_add]; congr 1; omega
  obtain ⟨u,v,eu,small⟩ := cancel_triangle_scale (pow_pos hq.pos s) dqx eh norm
  rw [eu] at dx hx
  have du := (cop.pow (2*t) s).dvd_of_dvd_mul_left dx
  have H := leg_prime_square_bound hp odd (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow h))) (Nat.pos_of_mul_pos_left hx) du small
  rw [show 2*(2*t)=4*t by ring] at H
  refine ⟨H.1,fun ec => H.2 ?_⟩
  have evenX := parity.mpr ec
  rw [ex,eu] at evenX
  have oddg : ¬2 ∣ p^i*q^j := by
    intro d
    obtain ⟨d₁,d₂,d₃⟩ := even_edges d hg
    have hh := Nat.dvd_gcd d₁ (Nat.dvd_gcd d₂ d₃)
    rw [prim] at hh
    omega
  rcases Nat.prime_two.dvd_mul.mp evenX with h|h
  · exact False.elim (oddg (dvd_mul_of_dvd_left (Nat.prime_two.dvd_of_dvd_pow h) _))
  · exact (Nat.prime_two.dvd_mul.mp h).resolve_left (fun h' => oddg (h'.trans dg))

private theorem paired_composed_triangles {p q i j t a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : ∃ x y : ℕ, 0<x ∧ p^(2*t) ∣ x ∧ x.gcd y=1 ∧
      (2 ∣ x ↔ 2 ∣ c) ∧ x^2+y^2=((q^j)^2)^2 ∧ c^2<(p^i)^2*x ∧ x ∣ c^2 ∧ ∃ z w : ℕ, 0<z ∧ ¬p ∣ z ∧
      x*z=c^2 ∧ z^2+w^2=((p^i)^2)^2 ∧ (2 ∣ z ↔ 2 ∣ c) := by
  obtain ⟨odd,pa,pb⟩ := primitive_edge_units hp hi ht prim dc hg
  have oq : q ≠ 2 := by
    rintro rfl
    exact qa (even_edges (dvd_mul_of_dvd_right (dvd_pow_self 2 hj.ne') (p^i)) hg).1
  have clean {r : ℕ} (hr : r.Prime) (ro : r ≠ 2) (ra : ¬r ∣ a) (rb : ¬r ∣ b) : ¬r ∣ 2*(a*b) := by
    simpa only [hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,not_or] using And.intro ro (And.intro ra rb)
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  have unitsP := clean hp odd pa pb
  have unitsQ := clean hq oq qa qb
  have opp := opposite_factors hp hq ne unitsP unitsQ hb hc (unequal_face_legs ha hab) he hf hg
  obtain ⟨X,Y,hX,_,_,pX,tri,parity,choice,lower,div,V,W,hV,pV,prod,other,parV⟩ := shared_prime_triangle_factor hp odd pa pb
    (dvd_mul_right (p^i) (q^j)) dc hb hc (unequal_face_legs ha hab) he hf hg (one_dvd _) (one_dvd _)
  have hit := (dvd_pow_self p (show (i+t)*2 ≠ 0 by omega)).trans pX
  have miss : ¬q ∣ X := by
    rcases choice with eq|eq
    · rw [eq] at hit ⊢
      exact opp.mp hit
    · rw [eq] at hX hit ⊢
      have gap : e*f+a*b-(e*f-a*b)=2*(a*b) := by omega
      intro dq
      have nu : ¬q ∣ e*f+a*b := fun h => unitsQ (gap ▸ Nat.dvd_sub h dq)
      exact unitsP (gap ▸ Nat.dvd_sub (opp.mpr nu) hit)
  obtain ⟨x,y,hx,ex,dx,norm⟩ := normalize_composed_triangle hp hX pX tri
  have qx : ¬q ∣ x := fun h => miss (ex ▸ dvd_mul_of_dvd_right h _)
  have co := (((hq.coprime_iff_not_dvd.mpr qx).symm).pow_right j).pow_right 2
  let d := x.gcd y
  have dh : d ∣ (q^j)^2 := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (norm ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 2))
  have primxy : d=1 := Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left x y) dh)
  have twop : ¬2 ∣ (p^i)^2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h))).symm
  rw [ex,Nat.prime_two.dvd_mul,or_iff_right twop] at parity
  rw [ex,mul_pow,mul_assoc] at div
  have dxC := co.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (pow_pos (pow_pos hp.pos i) 2)).mp div)
  have dV : (q^j)^2 ∣ V := by
    rw [← pow_mul]
    apply hq.prime.pow_dvd_of_dvd_mul_left _ miss
    rw [prod,mul_pow,pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have eqH : (p^i*q^j)^2=(q^j)^2*(p^i)^2 := by ring
  obtain ⟨z,w,ez,nw⟩ := cancel_triangle_scale (pow_pos (pow_pos hq.pos _) 2) dV eqH other
  rw [ez] at hV pV
  have fact : x*z=c^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)) 2)
    rw [ex,ez] at prod
    convert prod using 1 <;> ring
  have twoq : ¬2 ∣ (q^j)^2 := fun h => oq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
    (Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h))).symm
  rw [ez,Nat.prime_two.dvd_mul,or_iff_right twoq] at parV
  exact ⟨x,y,hx,dx,primxy,parity,norm,ex ▸ lower,dxC,z,w,Nat.pos_of_mul_pos_left hV,
    fun h => pV (dvd_mul_of_dvd_right h _),fact,nw,parV⟩

private theorem clean_composed_triangle {p q i j t a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : ∃ x y : ℕ, 0<x ∧ p^(2*t) ∣ x ∧ x.gcd y=1 ∧
      (2 ∣ x ↔ 2 ∣ c) ∧ x^2+y^2=((q^j)^2)^2 ∧ c^2<(p^i)^2*x ∧ x ∣ c^2 := by
  obtain ⟨x,y,hx,hpX,co,parity,tri,lower,div,_⟩ := paired_composed_triangles hp hq ne hi hj ht box prim dc qa qb hg
  exact ⟨x,y,hx,hpX,co,parity,tri,lower,div⟩

/-- Primitive leg pairs on a circle of odd prime-power radius agree up to
interchange. The squared radius divides one of the two signed dot products. -/
theorem prime_power_leg_pair_unique {p k x y u v : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (px : ¬p ∣ x) (pu : ¬p ∣ u) (hx : 0<x) (hy : 0<y) (hu : 0<u) (hv : 0<v)
    (hxy : x^2+y^2=(p^k)^2) (huv : u^2+v^2=(p^k)^2) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have unit : ¬(p:ℤ) ∣ 2*((x:ℤ)*u) := by
    exact_mod_cast (show ¬p ∣ 2*(x*u) by
      simpa only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,not_or] using And.intro odd (And.intro px pu))
  zify at hxy huv hx hy hu hv ⊢
  let L := (x:ℤ)*u-(y:ℤ)*v
  let U := (x:ℤ)*u+(y:ℤ)*v
  let H := ((p:ℤ)^k)^2
  have iden : L*U=H*((x:ℤ)^2-(v:ℤ)^2) := by
    dsimp [L,U,H]
    linear_combination (x:ℤ)^2*huv - (v:ℤ)^2*hxy
  have div : (p:ℤ)^(k*2) ∣ L*U := by rw [pow_mul]; exact ⟨_,iden⟩
  have sU : U≤H := by dsimp [U,H]; nlinarith only [sq_nonneg ((x:ℤ)-u),sq_nonneg ((y:ℤ)-v),hxy,huv]
  have posU : 0<U := by dsimp [U]; positivity
  by_cases d : (p:ℤ) ∣ U
  · have noL : ¬(p:ℤ) ∣ L := by
      intro j
      have gap : L+U=2*((x:ℤ)*u) := by dsimp [L,U]; ring
      exact unit (gap ▸ dvd_add j d)
    have divU := prime.pow_dvd_of_dvd_mul_left _ noL div
    rw [pow_mul] at divU
    have eq := le_antisymm sU (Int.le_of_dvd posU divU)
    dsimp [U,H] at eq
    left
    constructor <;> by_contra hn
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg ((y:ℤ)-v),hxy,huv,eq]
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg ((x:ℤ)-u),hxy,huv,eq]
  · have divL := prime.pow_dvd_of_dvd_mul_right _ d div
    rw [pow_mul] at divL
    have small : -H<L ∧ L<H := by
      dsimp [U,L] at *
      constructor <;> nlinarith only [sU,mul_pos hx hu,mul_pos hy hv]
    have zero : L=0 := by
      by_cases hn : 0≤L
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hn small.2 divL
      · have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0≤ -L by omega) (show -L<H by omega) (dvd_neg.mpr divL)
        omega
    rw [zero,zero_mul] at iden
    have hH : H ≠ 0 := by dsimp [H]; exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    have equal := (mul_eq_zero.mp iden.symm).resolve_left hH
    right
    have xv : (x:ℤ)^2=(v:ℤ)^2 := by linarith only [equal]
    have yu : (y:ℤ)^2=(u:ℤ)^2 := by linarith only [xv,hxy,huv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp xv with eq|eq <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp yu with eq'|eq' <;> omega

private theorem square_hypotenuse_odd_leg {p h x y : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (cop : ¬p ∣ h) (dx : p ∣ x) (ox : ¬2 ∣ x) (prim : x.gcd y=1) (hh : 0<h)
    (eqn : x^2+y^2=(h^2)^2) : p%8=1 ∨ p%8=7 := by
  have inst : Fact p.Prime := ⟨hp⟩
  have tri : PythagoreanTriple (x:ℤ) y ((h:ℤ)^2) := by
    unfold PythagoreanTriple
    simpa only [← sq] using (show (x:ℤ)^2+(y:ℤ)^2=((h:ℤ)^2)^2 by exact_mod_cast eqn)
  obtain ⟨m,n,hx,_,hm,_⟩ := tri.coprime_classification' (by simpa [Int.gcd] using prim)
    (by omega) (by positivity)
  have eqI : (h:ℤ)^2=(x:ℤ)+2*n^2 := by rw [hm,hx]; ring
  have eqF := congrArg (fun z : ℤ => (z : ZMod p)) eqI
  push_cast at eqF
  rw [(ZMod.natCast_eq_zero_iff x p).mpr dx,zero_add] at eqF
  have nz : (h:ZMod p) ≠ 0 := fun z => cop ((ZMod.natCast_eq_zero_iff h p).mp z)
  have nn : (n:ZMod p) ≠ 0 := by
    intro z
    exact pow_ne_zero 2 nz (by simpa [z] using eqF)
  apply (ZMod.exists_sq_eq_two_iff odd).mp
  refine (isSquare_iff_exists_sq _).mpr ⟨(h:ZMod p)/(n:ZMod p),?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 nn)]
  exact eqF.symm

private theorem diagonal_prime_mod_four {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^i*q^j)^2) : p%4=1 := by
  obtain ⟨r,s,hr,hs,rs,hr4,hs4,dr,ds⟩ := two_split_primes _ _ _ _ box hg
  have pick {r : ℕ} (hr : r.Prime) (hrg : r ∣ p^i*q^j) : r=p ∨ r=q := by
    rcases hr.dvd_mul.mp hrg with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  rcases pick hr dr with rfl|rfl
  · exact hr4
  rcases pick hs ds with rfl|rfl
  · exact hs4
  exact (rs rfl).elim

/-- If the other diagonal prime misses both remaining edges, an odd
exceptional edge can share only primes congruent to one modulo eight. -/
theorem odd_edge_prime_mod_eight {p q i j t a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (oc : ¬2 ∣ c)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : p%8=1 := by
  obtain ⟨x,y,_,dx,co,parity,tri,_⟩ := clean_composed_triangle hp hq ne hi hj ht box prim dc qa qb hg
  have p4 := diagonal_prime_mod_four hp hq box hg
  have miss : ¬p ∣ q^j := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  have H := square_hypotenuse_odd_leg hp (by omega) miss ((dvd_pow_self p (show 2*t ≠ 0 by omega)).trans dx)
    (fun h => oc (parity.mp h)) co (pow_pos hq.pos _) tri
  omega

private theorem square_hypotenuse_leg_shapes {q j u v C D : ℕ} (hq : q.Prime) (oq : q ≠ 2)
    (hj : 0 < j) (qC : ¬q ∣ C) (hC : 0<C) (hD : 0<D) (hCD : C^2+D^2=(q^j)^2)
    (odd : ¬2 ∣ u) (pos : 0<v) (co : u.gcd v=1) (eqn : u^2+v^2=((q^j)^2)^2) :
    (u+D^2=C^2 ∨ u+C^2=D^2) ∧ v=2*C*D := by
  have tri : PythagoreanTriple (u:ℤ) v (((q:ℤ)^j)^2) := by
    unfold PythagoreanTriple
    simpa only [← sq] using (show (u:ℤ)^2+(v:ℤ)^2=(((q:ℤ)^j)^2)^2 by exact_mod_cast eqn)
  obtain ⟨m,n,hu,hv,hh,cm,_⟩ := tri.coprime_classification' (by simpa [Int.gcd] using co) (by omega)
    (pow_pos (pow_pos (show 0 < (q:ℤ) by exact_mod_cast hq.pos) j) 2)
  have ev : v=2*(m.natAbs*n.natAbs) := by simpa [Int.natAbs_mul,mul_assoc] using congrArg Int.natAbs hv
  have eu : u+n.natAbs^2=m.natAbs^2 := by
    zify
    simp only [Int.natCast_natAbs,sq_abs]
    linarith only [hu]
  have mn : m.natAbs^2+n.natAbs^2=(q^j)^2 := by
    zify
    simpa only [Int.natCast_natAbs,sq_abs] using hh.symm
  have qm : ¬q ∣ m.natAbs := by
    intro d
    have dd : q ∣ m.natAbs^2+n.natAbs^2 := mn ▸ (dvd_pow_self q hj.ne').trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have dn := hq.dvd_of_dvd_pow ((Nat.dvd_add_right (d.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp dd)
    exact hq.not_dvd_one (cm ▸ Nat.dvd_gcd d dn : q ∣ 1)
  rw [ev] at pos
  have pmn := Nat.pos_of_mul_pos_left pos
  rcases prime_power_leg_pair_unique hq oq qm qC (Nat.pos_of_mul_pos_right pmn)
      (Nat.pos_of_mul_pos_left pmn) hC hD mn hCD with ⟨hm,hn⟩|⟨hm,hn⟩
  · exact ⟨Or.inl (by simpa [hm,hn] using eu),by simpa [hm,hn,mul_assoc] using ev⟩
  · exact ⟨Or.inr (by simpa [hm,hn] using eu),by simpa [hm,hn,mul_comm,mul_left_comm,mul_assoc] using ev⟩

/-- A single edge cannot contain the full p-part of a primitive two-prime
diagonal if q misses all three edges. -/
theorem no_isolated_full_prime_power {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^i ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (qc : ¬q ∣ c)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : False := by
  have p4 := diagonal_prime_mod_four hp hq box hg
  have q4 := diagonal_prime_mod_four hq hp box (by rwa [mul_comm (q^j)] : a^2+b^2+c^2=(q^j*p^i)^2)
  have p5 : 5≤p := by have := hp.two_le; omega
  have oq : q ≠ 2 := by omega
  have cop : ¬p ∣ q^j := fun d => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))
  obtain ⟨x,y,hx,dx,co,parity,tri,lower,div⟩ := clean_composed_triangle hp hq ne hi hj hi box prim dc qa qb hg
  obtain ⟨d,hd⟩ := box.2.2.2.1.exists_sq
  obtain ⟨C,D,ec,cd⟩ := cancel_triangle_scale (pow_pos hp.pos i) dc (rfl : (p ^ i) * (q ^ j) = (p ^ i) * (q ^ j))
    (by omega : c^2+d^2=(p^i*q^j)^2)
  have cp : 0<C := Nat.pos_of_mul_pos_left (ec ▸ box.2.2.1 : 0<p^i*C)
  have qC : ¬q ∣ C := fun h => qc (ec ▸ dvd_mul_of_dvd_right h _)
  have dp : 0<D := by
    by_contra! h
    have z : D=0 := by omega
    have cq := (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (show C^2=(q^j)^2 by simpa [z] using cd)
    exact qC (cq ▸ dvd_pow_self q hj.ne')
  have coCD : C.Coprime D := by
    have dcq : C.gcd D ∣ q^j := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
      (cd ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left C D) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right C D) 2))
    exact Nat.dvd_one.mp (((hq.coprime_iff_not_dvd.mpr qC).symm.pow_right j).gcd_eq_one ▸
      Nat.dvd_gcd (Nat.gcd_dvd_left C D) dcq)
  rw [ec,mul_pow] at lower div
  have small := Nat.lt_of_mul_lt_mul_left lower
  have px : (p^i)^2 ∣ x := by rwa [← pow_mul,mul_comm i 2]
  have py : 0<y := by
    by_contra! h
    have z : y=0 := by omega
    have one : x=1 := by simpa [z] using co
    exact hp.not_dvd_one (one ▸ (dvd_pow_self p (show 2*i ≠ 0 by omega)).trans dx)
  by_cases exc : 2 ∣ x
  · have oy : ¬2 ∣ y := fun h => Nat.prime_two.not_dvd_one (co ▸ Nat.dvd_gcd exc h : 2 ∣ 1)
    have ex := (square_hypotenuse_leg_shapes hq oq hj qC cp dp cd oy hx ((Nat.gcd_comm y x).trans co)
      (show y^2+x^2=((q^j)^2)^2 by omega)).2
    have dP := (coCD.symm.pow_right 2).dvd_of_dvd_mul_right ((show D ∣ x from ex ▸ dvd_mul_left D (2*C)).trans div)
    rw [← pow_mul] at dP
    obtain ⟨k,_,eD⟩ := (Nat.dvd_prime_pow hp).mp dP
    have cq : C<q^j := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (by nlinarith only [cd,sq_pos_of_pos dp])
    have hk : 0<k := by
      by_contra! h
      have k0 : k=0 := by omega
      have D1 : D=1 := by simpa [k0] using eD
      have adj := Nat.pow_le_pow_left (show C+1≤q^j by omega) 2
      nlinarith only [cd,D1,adj,cp,congrArg (fun n : ℕ => n^2) D1]
    have dl : 5≤D := p5.trans (Nat.le_of_dvd dp (eD ▸ dvd_pow_self p hk.ne'))
    have leg := (leg_prime_square_bound hp (by omega) cop dp (show p^k ∣ D by rw [eD]) (show D^2+C^2=(q^j)^2 by omega)).1
    rw [mul_comm 2 k,pow_mul,← eD] at leg
    have cs : C<2*D := Nat.lt_of_mul_lt_mul_left (a := C) (by nlinarith only [small,ex])
    have below : 2*q^j<5*D := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      (by nlinarith only [cd,Nat.pow_le_pow_left cs.le 2,sq_pos_of_pos dp])
    nlinarith only [leg,below,Nat.mul_le_mul_right D dl]
  · have shape := (square_hypotenuse_leg_shapes hq oq hj qC cp dp cd exc py co tri).1
    rcases shape with shape|shape
    · omega
    have cd' : C.Coprime x := (Nat.coprime_add_iff_left (dvd_pow_self C (by decide : 2 ≠ 0))).mp
      (shape ▸ coCD.pow_right 2 : C.Coprime (x+C^2))
    have same := Nat.dvd_antisymm ((cd'.symm.pow_right 2).dvd_of_dvd_mul_right div) px
    rw [same] at shape
    have face : IsSquare ((p^i)^2+C^2) := ⟨D,by simpa only [pow_two] using shape⟩
    rcases face_four face with h|h
    · have two := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 4).trans h)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp two
      omega
    · exact exc (parity.mpr (ec ▸ dvd_mul_of_dvd_right ((by decide : 2 ∣ 4).trans h) _))

/-- Two body primes sharing the odd edge of a primitive box must both be one modulo eight. -/
theorem shared_odd_edge_primes {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (pc : p ∣ c) (qc : q ∣ c) (oc : ¬2 ∣ c)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : p%8=1 ∧ q%8=1 := by
  have hs := hg
  rw [mul_comm (p^i)] at hs
  have dp : p^1 ∣ c := by simpa using pc
  have dq : q^1 ∣ c := by simpa using qc
  obtain ⟨_,pa,pb⟩ := primitive_edge_units hp hi (by decide : 0<1) prim dp hg
  obtain ⟨_,qa,qb⟩ := primitive_edge_units hq hj (by decide : 0<1) prim dq hs
  exact ⟨odd_edge_prime_mod_eight hp hq ne hi hj (by decide) box prim dp qa qb oc hg,
    odd_edge_prime_mod_eight hq hp ne.symm hj hi (by decide) box prim dq pa pb oc hs⟩

private theorem square_hypotenuse_even_leg {p k h x y : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (cop : ¬p ∣ h) (dx : p^k ∣ x) (evenx : 2 ∣ x) (prim : x.gcd y=1) (hx : 0<x) (hh : 0<h)
    (eqn : x^2+y^2=(h^2)^2) : p^(2*k)<2*h := by
  have oy : ¬2 ∣ y := by
    intro ey
    have d := Nat.dvd_gcd evenx ey
    rw [prim] at d
    omega
  have tri : PythagoreanTriple (y:ℤ) x ((h:ℤ)^2) := by
    unfold PythagoreanTriple
    simpa only [← sq,add_comm ((y:ℤ)^2)] using (show (x:ℤ)^2+(y:ℤ)^2=((h:ℤ)^2)^2 by exact_mod_cast eqn)
  obtain ⟨m,n,_,prod,hs,co,_⟩ := tri.coprime_classification'
    (by simpa [Int.gcd,Nat.gcd_comm] using prim) (by omega) (by positivity)
  have ex : x=2*(m.natAbs*n.natAbs) := by
    simpa [Int.natAbs_mul,mul_assoc] using congrArg Int.natAbs prod
  have norm : m.natAbs^2+n.natAbs^2=h^2 := by
    zify
    simpa only [Int.natCast_natAbs,sq_abs] using hs.symm
  have oddp : ¬p ∣ 2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  rw [ex] at dx hx
  have div := hp.prime.pow_dvd_of_dvd_mul_left k oddp dx
  have pos := Nat.pos_of_mul_pos_left hx
  by_cases dn : p ∣ n.natAbs
  · have dm : ¬p ∣ m.natAbs := by
      intro d
      exact hp.not_dvd_one (co ▸ Nat.dvd_gcd d dn : p ∣ 1)
    exact (leg_prime_square_bound hp odd cop (Nat.pos_of_mul_pos_left pos)
      (hp.prime.pow_dvd_of_dvd_mul_left k dm div) (by simpa only [add_comm] using norm)).1
  · exact (leg_prime_square_bound hp odd cop (Nat.pos_of_mul_pos_right pos)
      (hp.prime.pow_dvd_of_dvd_mul_right k dn div) norm).1

/-- For an even exceptional edge, the primitive composition has even leg
2mn. The parameters m and n form a second triangle with hypotenuse q^j. -/
theorem clean_even_edge_quartic_bound {p q i j t a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (ec : 2 ∣ c)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : p^(4*t)<2*q^j := by
  obtain ⟨x,y,hx,dx,co,parity,tri,_⟩ := clean_composed_triangle hp hq ne hi hj ht box prim dc qa qb hg
  have miss : ¬p ∣ q^j := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  have H := square_hypotenuse_even_leg hp (primitive_edge_units hp hi ht prim dc hg).1 miss dx
    (parity.mpr ec) co hx (pow_pos hq.pos _) tri
  simpa only [show 2*(2*t)=4*t by ring] using H

/-- A diagonal prime congruent to five modulo eight gains a full factor of
q in the quartic bound, regardless of which edges the other prime divides. -/
theorem five_mod_eight_quartic_bound {p q i j t a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (hj : 0 < j) (ht : 0 < t) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c) (p5 : p%8=5)
    (hg : a^2+b^2+c^2=(p^i*q^j)^2) : p^(4*t)<2*q^(2*j-1) := by
  by_cases qa : q ∣ a
  · exact (distinct_edge_quartic_bound hp hq ne hi ht hj box prim dc (by simpa using qa : q^1 ∣ a) hg).1
  by_cases qb : q ∣ b
  · obtain ⟨ha,hb,hc,hab,hac,hbc,space⟩ := box
    have swap : IsPerfectCuboid b a c := ⟨hb,ha,hc,by simpa [add_comm] using hab,hbc,hac,
      by simpa only [add_comm (a^2) (b^2)] using space⟩
    exact (distinct_edge_quartic_bound hp hq ne hi ht hj swap ((Nat.gcd_left_comm b a c).trans prim) dc
      (by simpa using qb : q^1 ∣ b) (by rwa [add_comm (b^2) (a^2)])).1
  have ec : 2 ∣ c := by
    by_contra oc
    have H := odd_edge_prime_mod_eight hp hq ne hi hj ht box prim dc qa qb oc hg
    omega
  exact (clean_even_edge_quartic_bound hp hq ne hi hj ht box prim dc qa qb ec hg).trans_le
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq.pos (by omega)))

/-- Rotation preserves all four square conditions. -/
theorem rotate_box {a b c : ℕ} (box : IsPerfectCuboid a b c) : IsPerfectCuboid b c a := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,h⟩ := box
  exact ⟨hb,hc,ha,hbc,by simpa [add_comm] using hab,by simpa [add_comm] using hac,
    by simpa [add_assoc,add_left_comm,add_comm] using h⟩

private theorem orient_divisible_edge {p a b c g : ℕ} (hp : p.Prime) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (hit : p ∣ a*b*c) (hg : a^2+b^2+c^2=g^2) :
    ∃ x y z : ℕ, IsPerfectCuboid x y z ∧ x.gcd (y.gcd z)=1 ∧ p ∣ z ∧ x*y*z=a*b*c ∧ x^2+y^2+z^2=g^2 := by
  have rot (u v w : ℕ) : v.gcd (w.gcd u)=u.gcd (v.gcd w) := by rw [← Nat.gcd_assoc,Nat.gcd_comm (v.gcd w)]
  rcases hp.dvd_mul.mp hit with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact ⟨b,c,a,rotate_box box,(rot a b c).trans prim,h,by ring,by omega⟩
    · exact ⟨c,a,b,rotate_box (rotate_box box),(rot b c a).trans ((rot a b c).trans prim),h,by ring,by omega⟩
  · exact ⟨a,b,c,box,prim,h,rfl,hg⟩

theorem primitive_quartic_product {p i m a b c : ℕ} (hp : p.Prime) (hi : 0 < i)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (hit : p ∣ a*b*c)
    (hg : a^2+b^2+c^2=(p^i*m)^2) (cop : ¬p ∣ m) : p^4 < 2*m^2 := by
  obtain ⟨x,y,z,b',pr,dz,_,eqn⟩ := orient_divisible_edge hp box prim hit hg
  simpa using (primitive_edge_quartic_bound hp hi (by decide : 0<1) b' pr (by simpa using dz) eqn cop).1

/-- Every integer box scales down to a primitive box whose body diagonal divides the original. -/
theorem primitive_subbox {a b c g : ℕ} (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=g^2) :
    ∃ x y z h : ℕ, IsPerfectCuboid x y z ∧ x.gcd (y.gcd z)=1 ∧ x^2+y^2+z^2=h^2 ∧ h ∣ g := by
  let d := a.gcd (b.gcd c)
  have eqd : a.gcd (b.gcd c)=d := rfl
  have dpos : 0<d := Nat.gcd_pos_of_pos_left _ box.1
  have da : d ∣ a := Nat.gcd_dvd_left _ _
  have db : d ∣ b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have dc : d ∣ c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have dg : d ∣ g := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (hg ▸ dvd_add (dvd_add (pow_dvd_pow_of_dvd da 2) (pow_dvd_pow_of_dvd db 2)) (pow_dvd_pow_of_dvd dc 2))
  obtain ⟨x,hx⟩ := da
  obtain ⟨y,hy⟩ := db
  obtain ⟨z,hz⟩ := dc
  obtain ⟨h,hh⟩ := dg
  rw [hx,hy,hz,Nat.gcd_mul_left,Nat.gcd_mul_left] at eqd
  rw [hx,hy,hz] at box hg
  rw [hh] at hg
  obtain ⟨b',h'⟩ := divide_body dpos box hg
  exact ⟨x,y,z,h,b',Nat.eq_of_mul_eq_mul_left dpos (eqd.trans (Nat.mul_one d).symm),h',⟨d,hh.trans (Nat.mul_comm _ _)⟩⟩

private theorem primitive_two_prime_subbox {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^i*q^j)^2) :
    ∃ x y z k l : ℕ, IsPerfectCuboid x y z ∧ x.gcd (y.gcd z)=1 ∧ 0 < k ∧ k ≤ i ∧ 0 < l ∧ l ≤ j ∧
      x^2+y^2+z^2=(p^k*q^l)^2 := by
  obtain ⟨x,y,z,g,b',prim,eqn,dg⟩ := primitive_subbox box hg
  obtain ⟨u,v,du,dv,huv⟩ := Nat.dvd_mul.mp dg
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp du
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow hq).mp dv
  rw [← huv] at eqn
  have pk : 0<k := by
    by_contra! h
    have k₀ : k=0 := by omega
    rw [k₀,pow_zero,one_mul] at eqn
    exact no_prime_power_body hq l x y z b' eqn
  have ql : 0<l := by
    by_contra! h
    have l₀ : l=0 := by omega
    rw [l₀,pow_zero,mul_one] at eqn
    exact no_prime_power_body hp k x y z b' eqn
  exact ⟨x,y,z,k,l,b',prim,pk,hk,ql,hl,eqn⟩

private theorem quartic_bound_at_hit {r s k l L x y z : ℕ} (hr : r.Prime) (hs : s.Prime)
    (rs : r ≠ s) (hk : 0<k) (hl : 0<l) (hL : l≤L) (b' : IsPerfectCuboid x y z) (prim : x.gcd (y.gcd z)=1)
    (hit : r ∣ x*y*z) (diag : x^2+y^2+z^2=(r^k*s^l)^2) :
    r^4 < 2*(s^L)^2 ∧ (r%8=5 → r^4 < 2*s^(2*L-1)) := by
  have co : ¬r ∣ s^l := fun d => rs ((Nat.prime_dvd_prime_iff_eq hr hs).mp (hr.dvd_of_dvd_pow d))
  have H := primitive_quartic_product hr hk b' prim hit diag co
  refine ⟨H.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right hs.pos hL) 2)),fun five => ?_⟩
  obtain ⟨u,v,w,small,pr,dw,_,eqw⟩ := orient_divisible_edge hr b' prim hit diag
  have H' := five_mod_eight_quartic_bound hr hs rs hk hl (by decide : 0<1) small pr (by simpa using dw) five eqw
  exact (show r^4 < 2*s^(2*l-1) by simpa using H').trans_le
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hs.pos (by omega)))

/-- After descent, a prime meeting an edge satisfies both the general bound
and the stronger bound specific to its residue class. -/
theorem two_prime_mod_eight_alternative {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^i*q^j)^2) :
    (p^4 < 2*(q^j)^2 ∧ (p%8=5 → p^4 < 2*q^(2*j-1))) ∨
    (q^4 < 2*(p^i)^2 ∧ (q%8=5 → q^4 < 2*p^(2*i-1))) := by
  obtain ⟨x,y,z,k,l,b',prim,pk,hk,ql,hl,eqn⟩ := primitive_two_prime_subbox hp hq box hg
  rcases two_prime_body_forces_common_factor hp hq ne pk ql b' eqn with h|h
  · exact Or.inl (quartic_bound_at_hit hp hq ne pk ql hl b' prim h eqn)
  · rw [mul_comm (p^k)] at eqn
    exact Or.inr (quartic_bound_at_hit hq hp ne.symm ql pk hk b' prim h eqn)

/-- The prime with arbitrary exponent in p^i q must divide an edge. -/
theorem prime_power_times_prime_hits {p q i a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hi : 0 < i) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1)
    (hg : a^2+b^2+c^2=(p^i*q)^2) : p ∣ a*b*c := by
  by_contra miss
  have dq := (two_prime_body_forces_common_factor (j := 1) hp hq ne hi (by decide) box (by simpa using hg)).resolve_left miss
  obtain ⟨x,y,z,b',pr,dz,prod,eqn⟩ := orient_divisible_edge hq box prim dq hg
  rw [← prod] at miss
  simp only [hp.dvd_mul,not_or] at miss
  exact no_isolated_full_prime_power (i := 1) hq hp ne.symm (by decide) hi b' pr (by simpa using dz)
    miss.1.1 miss.1.2 miss.2 (by simpa [mul_comm] using eqn)

/-- For a diagonal p^i q the lower bound on q is independent of i,
including after scaling to a nonprimitive box. -/
theorem prime_power_times_prime_bounds {p q i a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^i*q)^2) :
    p^4<2*q^2 ∧ (p%8=5 → p^4<2*q) := by
  obtain ⟨x,y,z,k,l,b',pr,hk,_,hl,l1,eqn⟩ := primitive_two_prime_subbox (j := 1) hp hq box (by simpa using hg)
  have eq1 : l=1 := by omega
  subst l
  have hit := prime_power_times_prime_hits hp hq ne hk b' pr (by simpa using eqn)
  simpa using quartic_bound_at_hit hp hq ne hk (by decide : 0<1) (le_refl 1) b' pr hit eqn

/-- The semiprime body-diagonal exclusion of Korec follows by applying the
prime-power-times-prime restriction in both directions. -/
theorem no_semiprime_body_diagonal {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p*q)^2 := by
  intro eqn
  by_cases ne : p=q
  · subst q
    exact no_prime_power_body hp 2 a b c box (by simpa only [pow_two] using eqn)
  have H := (prime_power_times_prime_bounds (i := 1) hp hq ne box (by simpa using eqn)).1
  have K := (prime_power_times_prime_bounds (i := 1) hq hp (Ne.symm ne) box (by simpa [mul_comm] using eqn)).1
  have big {r s : ℕ} (hr : r.Prime) (hs : s≤r) : 2*s^2≤r^4 := by
    have lower := Nat.pow_le_pow_left hr.two_le 2
    nlinarith only [Nat.pow_le_pow_left hs 2,Nat.mul_le_mul_right (r^2) lower,sq_nonneg r]
  rcases le_total p q with h|h
  · exact K.not_ge (big hq h)
  · exact H.not_ge (big hp h)

theorem two_prime_quartic_alternative {p q i j a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^i*q^j)^2) :
    p^4 < 2*(q^j)^2 ∨ q^4 < 2*(p^i)^2 :=
  (two_prime_mod_eight_alternative hp hq ne box hg).imp And.left And.left

/-- For two primes congruent to five modulo eight, a diagonal p²q with
p below q requires q to exceed half of p⁴, even for a scaled box. -/
theorem no_five_mod_eight_square_times_prime {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hp5 : p%8=5) (hq5 : q%8=5) (upper : 2*q≤p^4) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^2*q)^2 := by
  intro eqn
  rcases two_prime_mod_eight_alternative (i := 2) (j := 1) hp hq pq.ne box (by simpa using eqn) with h|h
  · have H := h.2 hp5
    norm_num at H
    omega
  · have H := h.2 hq5
    norm_num at H
    have hle := Nat.pow_le_pow_left pq.le 4
    have lo := Nat.mul_le_mul_right (p^3) hp.two_le
    nlinarith only [H,hle,lo]

/-- For p congruent to five modulo eight, the exclusion interval for p²q
extends up to half of p⁴ for every prime q at least twice p. -/
theorem no_five_mod_eight_square_in_interval {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p%8=5) (lower : 2*p≤q) (upper : 2*q≤p^4) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^2*q)^2 := by
  intro eqn
  have ne : p ≠ q := by have := hp.pos; omega
  rcases two_prime_mod_eight_alternative (i := 2) (j := 1) hp hq ne box (by simpa using eqn) with h|h
  · have H := h.2 hp5
    norm_num at H
    omega
  · have hl := Nat.pow_le_pow_left lower 4
    nlinarith only [hl,h.1,sq_nonneg (p^2)]

/-- In a diagonal p^i q with i at most seven the two primes cannot divide
separate edges of a primitive box. -/
theorem no_distinct_hits_small_exponent {p q i a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (small : i≤7) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (pc : p ∣ c) (qa : q ∣ a)
    (hg : a^2+b^2+c^2=(p^i*q)^2) : False := by
  have H := (distinct_edge_quartic_bound (i := i) (j := 1) (t := 1) (s := 1) hp hq ne hi
    (by decide) (by decide) box prim (by simpa) (by simpa) (by simpa using hg)).1
  obtain ⟨ha,hb,hc,hab,hac,hbc,space⟩ := box
  have rev : IsPerfectCuboid c b a := ⟨hc,hb,ha,by simpa [add_comm] using hbc,
    by simpa [add_comm] using hac,by simpa [add_comm] using hab,by simpa [add_comm,add_left_comm,add_assoc] using space⟩
  have pr : c.gcd (b.gcd a)=1 := by simpa [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using prim
  have H' := (distinct_edge_quartic_bound (i := 1) (j := i) (t := 1) (s := 1) hq hp ne.symm (by decide)
    (by decide) hi rev pr (by simpa) (by simpa) (by simpa [add_comm,add_left_comm,add_assoc,mul_comm] using hg)).1
  norm_num at H H'
  have p4 := diagonal_prime_mod_four hp hq (rotate_box rev) (i := i) (j := 1)
    (by simpa [add_comm,add_left_comm,add_assoc] using hg)
  have lo : 5≤p := by have := hp.two_le; omega
  have bq := H'.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos (show 2*i-1≤13 by omega)))
  have fourth := Nat.pow_le_pow_left H.le 4
  have cube : 32 ≤ p^3 := (show 32 ≤ 5^3 by decide).trans (Nat.pow_le_pow_left lo 3)
  have large := Nat.mul_le_mul_right (p^13) cube
  nlinarith only [bq,fourth,large]

/-- For diagonal p²q², primes congruent to five modulo eight cannot both
lie in the range p ≤ q and 2q³ ≤ p⁴. The conclusion allows scaling. -/
theorem no_five_mod_eight_squared_diagonal {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hp5 : p%8=5) (hq5 : q%8=5) (close : 2*q^3≤p^4) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^2*q^2)^2 := by
  intro eqn
  rcases two_prime_mod_eight_alternative hp hq pq.ne box eqn with h|h
  · have H := h.2 hp5
    norm_num at H
    omega
  · have H := h.2 hq5
    norm_num at H
    exact H.not_ge ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left pq.le 3)).trans
      (close.trans (Nat.pow_le_pow_left pq.le 4)))

-- Fermat descent from proofs/Erdos672.erdos_672.variants.oblath.R1.H3.lean, by @aqron7.
namespace FermatDescent

lemma x_ne_zero {x y z : ℤ} (h : (y ≠ 0 ∧ z ≠ 0 ∧ y ^ 4 + z ^ 2 = x ^ 4)) : x ≠ 0 := by
  rintro rfl
  have : 0 < y ^ 4 := by positivity [h.1]
  nlinarith [h.2.2, sq_nonneg z]

lemma neg_solution {x y z : ℤ} (h : (y ≠ 0 ∧ z ≠ 0 ∧ y ^ 4 + z ^ 2 = x ^ 4)) : (y ≠ 0 ∧ z ≠ 0 ∧ y ^ 4 + z ^ 2 = (-x) ^ 4) :=
  ⟨h.1, h.2.1, by rw [h.2.2]; ring⟩

/-- `r ^ 2 - s ^ 2` is coprime to `r * s` when `r` and `s` are coprime. -/
lemma isCoprime_sq_sub {r s : ℤ} (h : IsCoprime r s) : IsCoprime (r ^ 2 - s ^ 2) (r * s) := by
  apply IsCoprime.mul_right
  · have : IsCoprime (s ^ 2) r := (isCoprime_comm.mp h).pow_left
    have h2 : IsCoprime (-(s ^ 2)) r := this.neg_left
    have : r ^ 2 - s ^ 2 = -(s ^ 2) + r * r := by ring
    rw [this]
    exact h2.add_mul_left_left r
  · have : IsCoprime (r ^ 2) s := h.pow_left
    have : r ^ 2 - s ^ 2 = r ^ 2 + (-s) * s := by ring
    rw [this]
    exact (h.pow_left).add_mul_right_left (-s)

/-- If `a * b = c ^ 2` with `a, b` coprime and `a > 0` then `a` is a square. -/
lemma sq_of_coprime_pos {a b c : ℤ} (hab : Int.gcd a b = 1) (h : a * b = c ^ 2) (ha : 0 < a) :
    ∃ i, a = i ^ 2 := by
  obtain ⟨i, hi⟩ := Int.sq_of_gcd_eq_one hab h
  rcases hi with hi | hi
  · exact ⟨i, hi⟩
  · exfalso; nlinarith [sq_nonneg i]

/-- The descent step, shared by both parity cases: `o` odd, `o ^ 2 + e ^ 2 = x ^ 2`,
coprime, `x > 0`, `o > 0`, `e ≠ 0`, and `w ^ 2 = o * e * 2` for some `w`. Produces a solution
with smaller first coordinate. -/
lemma step_even {o e x w : ℤ} (hco : Int.gcd o e = 1) (ho : o % 2 = 1) (hx : 0 < x)
    (hpy : o ^ 2 + e ^ 2 = x ^ 2) (hopos : 0 < o) (he : e ≠ 0) (hw : w ^ 2 = 2 * o * e) :
    ∃ a b c : ℤ, (b ≠ 0 ∧ c ≠ 0 ∧ b ^ 4 + c ^ 2 = a ^ 4) ∧ a.natAbs < x.natAbs := by
  have ht : PythagoreanTriple o e x := by
    delta PythagoreanTriple; linear_combination hpy
  obtain ⟨r, s, h1, h2, h3, h4, -, h6⟩ := ht.coprime_classification' hco ho hx
  -- w is even
  have hw2 : Even w := by
    have : Even (w ^ 2) := ⟨o * e, by rw [hw]; ring⟩
    exact (Int.even_pow' two_ne_zero).mp this
  obtain ⟨w', hw'⟩ := hw2
  have hw'' : w = 2 * w' := by rw [hw']; ring
  rw [hw''] at hw
  have hs : w' ^ 2 = o * (r * s) := by
    have : (2 * w') ^ 2 = 2 * o * (2 * r * s) := by rw [hw, h2]
    nlinarith [this]
  have hcp : Int.gcd o (r * s) = 1 := by
    rw [h1]
    exact Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_sq_sub (Int.isCoprime_iff_gcd_eq_one.mpr h4))
  have hrs0 : r * s ≠ 0 := by
    intro h0; apply he; rw [h2]; linear_combination 2 * h0
  have hrspos : 0 < r * s := by
    have : 0 ≤ o * (r * s) := by rw [← hs]; positivity
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hopos).mp this) (Ne.symm hrs0)
  obtain ⟨i, hi⟩ := sq_of_coprime_pos hcp hs.symm hopos
  have hcp' : Int.gcd (r * s) o = 1 := by rw [Int.gcd_comm]; exact hcp
  have hs' : r * s * o = w' ^ 2 := by rw [hs]; ring
  obtain ⟨d, hd⟩ := sq_of_coprime_pos hcp' hs' hrspos
  -- r and s have the same sign; r = ±j^2, s = ±k^2 with r ^ 2 = j ^ 4, s ^ 2 = k ^ 4
  obtain ⟨j, hj⟩ := Int.sq_of_gcd_eq_one h4 hd
  have h4' : Int.gcd s r = 1 := by rw [Int.gcd_comm]; exact h4
  obtain ⟨k, hk⟩ := Int.sq_of_gcd_eq_one h4' (by rw [mul_comm]; exact hd)
  have hr0 : r ≠ 0 := left_ne_zero_of_mul hrs0
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hrs0
  have hj2 : r ^ 2 = j ^ 4 := by rcases hj with hj | hj <;> rw [hj] <;> ring
  have hk2 : s ^ 2 = k ^ 4 := by rcases hk with hk | hk <;> rw [hk] <;> ring
  have hk0 : k ≠ 0 := by rintro rfl; apply hs0; simpa using hk2
  have hi0 : i ≠ 0 := by rintro rfl; rw [hi] at hopos; norm_num at hopos
  refine ⟨j, k, i, ⟨hk0, hi0, ?_⟩, ?_⟩
  · rw [← hk2, ← hj2]; linarith [hi, h1]
  · have hjx : |j| < x := by
      have h1' : |j| ≤ j ^ 2 := by
        have := Int.natAbs_le_self_sq j; rwa [Int.natCast_natAbs] at this
      have h2' : j ^ 2 ≤ j ^ 4 := by
        have := Int.le_self_sq (j ^ 2); nlinarith [this]
      have : 0 < s ^ 2 := by positivity
      nlinarith
    have := Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg j) hjx
    rwa [Int.natAbs_abs] at this

theorem no_F_aux (n : ℕ) : ∀ x y z : ℤ, x.natAbs = n → (y ≠ 0 ∧ z ≠ 0 ∧ y ^ 4 + z ^ 2 = x ^ 4) → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h
  have ih' : ∀ a b c : ℤ, (b ≠ 0 ∧ c ≠ 0 ∧ b ^ 4 + c ^ 2 = a ^ 4) → a.natAbs < x.natAbs → False :=
    fun a b c hf hlt => ih _ (hn ▸ hlt) a b c rfl hf
  clear ih hn
  wlog hx : 0 < x generalizing x
  · have hx0 := x_ne_zero h
    exact this (-x) (neg_solution h) (fun a b c hf hlt => ih' a b c hf (by simpa using hlt)) (by omega)
  have hx0 := x_ne_zero h
  -- x and y are coprime, else divide out a common prime
  have hcop : Int.gcd x y = 1 := by
    by_contra hg
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
    have hpz : (p : ℤ) ^ 2 ∣ z := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero]
      exact ⟨x1 ^ 4 - y1 ^ 4, by linear_combination h.2.2⟩
    obtain ⟨z1, rfl⟩ := hpz
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hf : (y1 ≠ 0 ∧ z1 ≠ 0 ∧ y1 ^ 4 + z1 ^ 2 = x1 ^ 4) := by
      refine ⟨fun h0 => h.1 (by simp [h0]), fun h0 => h.2.1 (by simp [h0]), ?_⟩
      have hp4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero _ hp0
      apply mul_left_cancel₀ hp4
      linear_combination h.2.2
    apply ih' x1 y1 z1 hf
    have hx1 : x1.natAbs ≠ 0 := by
      intro h0; apply hx0; simp [Int.natAbs_eq_zero.mp h0]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_left (Nat.pos_of_ne_zero hx1) hp.one_lt
  -- y and z are coprime
  have hyz : Int.gcd y z = 1 := by
    by_contra hg
    obtain ⟨p, hp, hpy, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    have hpy' := Int.natCast_dvd.mpr hpy
    have hpz' := Int.natCast_dvd.mpr hpz
    have h4 : (p : ℤ) ∣ x ^ 4 := by
      rw [← h.2.2]; exact dvd_add (dvd_pow hpy' (by norm_num)) (dvd_pow hpz' (by norm_num))
    have hpx : (p : ℤ) ∣ x := Int.Prime.dvd_pow' hp h4
    have hd : (p : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hpx hpy'
    rw [hcop] at hd
    have : p ∣ 1 := by exact_mod_cast hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hyz2 : IsCoprime (y ^ 2) z := (Int.isCoprime_iff_gcd_eq_one.mpr hyz).pow_left
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · -- y even: z odd, and (z, y^2, x^2) is a primitive triple
    have hz : z % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one z with hz | hz
      · exfalso
        have h2 : (2 : ℤ) ∣ (Int.gcd y z : ℤ) :=
          Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hy) (Int.dvd_of_emod_eq_zero hz)
        rw [hyz] at h2; norm_num at h2
      · exact hz
    have ht : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
      delta PythagoreanTriple; linear_combination h.2.2
    have hg : Int.gcd z (y ^ 2) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hyz2.symm
    obtain ⟨m, k, e1, e2, e3, e4, e5, e6⟩ := ht.coprime_classification' hg hz (by positivity)
    have hmk : 0 < m * k := by
      have : 0 < y ^ 2 := by positivity [h.1]
      nlinarith
    have hm : 0 < m := lt_of_le_of_ne e6 (by rintro rfl; simp at hmk)
    have hk : 0 < k := pos_of_mul_pos_right hmk hm.le
    rcases e5 with ⟨hm2, hk2⟩ | ⟨hm2, hk2⟩
    · obtain ⟨a, b, c, hf, hlt⟩ := step_even (o := k) (e := m) (x := x) (w := y)
        (by rw [Int.gcd_comm]; exact e4) hk2 hx (by linear_combination -e3) hk hm.ne'
        (by rw [e2]; ring)
      exact ih' a b c hf hlt
    · obtain ⟨a, b, c, hf, hlt⟩ := step_even (o := m) (e := k) (x := x) (w := y)
        e4 hm2 hx (by linear_combination -e3) hm hk.ne' (by rw [e2])
      exact ih' a b c hf hlt
  · -- y odd: (y^2, z, x^2) is a primitive triple
    have ht : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
      delta PythagoreanTriple; linear_combination h.2.2
    have hg : Int.gcd (y ^ 2) z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hyz2
    have hy2 : y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hy]; decide
    obtain ⟨m, k, e1, e2, e3, e4, e5, e6⟩ := ht.coprime_classification' hg hy2 (by positivity)
    have hk0 : k ≠ 0 := by rintro rfl; apply h.2.1; simp [e2]
    have hxy : x * y ≠ 0 := mul_ne_zero hx0 h.1
    have hf : (k ≠ 0 ∧ (x * y) ≠ 0 ∧ k ^ 4 + (x * y) ^ 2 = m ^ 4) := by
      refine ⟨hk0, hxy, ?_⟩
      have : (x * y) ^ 2 = (m ^ 2 + k ^ 2) * (m ^ 2 - k ^ 2) := by rw [mul_pow, e3, e1]
      linear_combination this
    apply ih' m k (x * y) hf
    have hk2 : 0 < k ^ 2 := by positivity
    have hmx : m < x := by nlinarith
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt e6 hmx

/-- Fermat: `y ^ 4 + z ^ 2 = x ^ 4` has no solution with `y z ≠ 0`. -/
theorem not_F {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : y ^ 4 + z ^ 2 ≠ x ^ 4 :=
  fun h => no_F_aux _ x y z rfl ⟨hy, hz, h⟩

end FermatDescent

/-- A prime occurring to odd valuation in a factor of a positive square
product divides the other factor and its square root. -/
private theorem shared_odd_valuation {x z c r : ℕ} (hx : 0<x) (hz : 0<z) (hr : r.Prime)
    (fact : x*z=c^2) (odd : Odd (z.factorization r)) : r ∣ x ∧ r ∣ c := by
  have v := congrArg (fun n : ℕ => n.factorization r) fact
  simp only [Nat.factorization_mul hx.ne' hz.ne',Nat.factorization_pow,two_nsmul,Finsupp.add_apply] at v
  have hit : r ∣ x := by
    by_contra miss
    rw [Nat.factorization_eq_zero_of_not_dvd miss] at v
    obtain ⟨k,hk⟩ := odd
    omega
  exact ⟨hit,hr.dvd_of_dvd_pow (fact ▸ dvd_mul_of_dvd_left hit _)⟩

private theorem odd_leg_difference_witness {U V H : ℕ} (hV : 0<V) (lt : V<U)
    (tri : U^2+V^2=H^2) (odd : Odd (U^2-V^2)) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ U^2-V^2 ∧ Odd ((U^2-V^2).factorization r) := by
  let n := U^2-V^2
  have lt2 := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
  have hn : n ≠ 0 := (Nat.sub_pos_of_lt lt2).ne'
  have nonsq : ¬IsSquare n := by
    rintro ⟨W,hW⟩
    have hsum : W^2+V^2=U^2 := by rw [sq W,← hW]; exact Nat.sub_add_cancel lt2.le
    have prod : V^4+(H*W)^2=U^4 := by
      calc
        _ = (U^2)^2 := by rw [mul_pow,← tri,← hsum]; ring
        _ = _ := by ring
    have w0 : W ≠ 0 := by rintro rfl; exact hn hW
    have h0 : H ≠ 0 := by rintro rfl; simp at tri; omega
    exact FermatDescent.not_F (x := (U:ℤ)) (y := (V:ℤ)) (z := ((H*W:ℕ):ℤ))
      (by exact_mod_cast hV.ne') (by exact_mod_cast (mul_ne_zero h0 w0)) (by exact_mod_cast prod)
  by_contra none
  apply nonsq
  rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.isSquare_prod
  intro r hr
  have d := Nat.dvd_of_mem_primeFactors hr
  have even : Even (n.factorization r) := Nat.not_odd_iff_even.mp fun o =>
    none ⟨r,Nat.prime_of_mem_primeFactors hr,odd.of_dvd_nat d,d,o⟩
  exact even.isSquare_pow r

/-- The coordinates of a primitive positive circle point determine coprime
Euclidean parameters. The larger parameter is recorded first. -/
private theorem primitive_circle_parameters {x y H : ℕ} (hx : 0<x) (hy : 0<y)
    (co : x.gcd y=1) (tri : x^2+y^2=H^2) :
    ∃ U V : ℕ, 0<V ∧ V<U ∧ U.gcd V=1 ∧ U^2+V^2=H ∧ Odd (U^2-V^2) ∧
      ((x=U^2-V^2 ∧ y=2*U*V) ∨ (y=U^2-V^2 ∧ x=2*U*V)) := by
  have hH : 0<H := by
    by_contra! h
    have h0 : H=0 := by omega
    rw [h0] at tri
    nlinarith only [sq_pos_of_pos hx,sq_nonneg y,tri]
  have classify {a b : ℕ} (ha : 0<a) (hb : 0<b) (odd : ¬2 ∣ a) (co : a.gcd b=1) (tri : a^2+b^2=H^2) :
      ∃ U V : ℕ, 0<V ∧ V<U ∧ U.gcd V=1 ∧ U^2+V^2=H ∧ Odd (U^2-V^2) ∧ a=U^2-V^2 ∧ b=2*U*V := by
    have pt : PythagoreanTriple (a:ℤ) b H := by
      unfold PythagoreanTriple
      simpa only [← sq] using (show (a:ℤ)^2+(b:ℤ)^2=(H:ℤ)^2 by exact_mod_cast tri)
    obtain ⟨m,n,hm,hn,hh,cm,_⟩ := pt.coprime_classification' (by simpa [Int.gcd] using co) (by omega) (by exact_mod_cast hH)
    have ev : b=2*m.natAbs*n.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hn
    have sum : a+n.natAbs^2=m.natAbs^2 := by zify; simp only [sq_abs]; linarith only [hm]
    have lt := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (show n.natAbs^2 < m.natAbs^2 by omega)
    have diff : a=m.natAbs^2-n.natAbs^2 := by omega
    refine ⟨_,_,Nat.pos_of_mul_pos_left (ev ▸ hb),lt,cm,?_,diff ▸ (Nat.odd_iff.mpr (by omega)),diff,ev⟩
    zify
    simpa only [sq_abs] using hh.symm
  by_cases ox : 2 ∣ x
  · have oy : ¬2 ∣ y := fun d => Nat.prime_two.not_dvd_one (co ▸ Nat.dvd_gcd ox d : 2 ∣ 1)
    obtain ⟨u,v,vp,lt,co',eqn,o,ay,bx⟩ := classify hy hx oy ((Nat.gcd_comm y x).trans co) (by omega)
    exact ⟨u,v,vp,lt,co',eqn,o,Or.inr ⟨ay,bx⟩⟩
  · obtain ⟨u,v,vp,lt,co',eqn,o,ax,by'⟩ := classify hx hy ox co tri
    exact ⟨u,v,vp,lt,co',eqn,o,Or.inl ⟨ax,by'⟩⟩

private theorem difference_prime_units {r U V : ℕ} (hr : r.Prime) (lt : V<U) (co : U.gcd V=1)
    (d : r ∣ U^2-V^2) : ¬r ∣ U ∧ ¬r ∣ V := by
  have le := Nat.pow_le_pow_left lt.le 2
  have unit (u : r ∣ U) (v : r ∣ V) := hr.not_dvd_one (co ▸ Nat.dvd_gcd u v : r ∣ 1)
  constructor
  · intro u
    exact unit u (hr.dvd_of_dvd_pow ((Nat.dvd_sub_iff_right le (dvd_pow u (by decide : 2 ≠ 0))).mp d))
  · intro v
    exact unit (hr.dvd_of_dvd_pow ((Nat.dvd_sub_iff_left le (dvd_pow v (by decide : 2 ≠ 0))).mp d)) v

/-- On a fourth-power circle, two applications of Euclid's parametrization
produce a prime of odd valuation on the specified leg. Both parameters on
the circle of radius h are units at that prime. For an odd specified leg
their squares are also distinct modulo that prime. -/
theorem fourth_power_circle_witness {h z w : ℕ} (hz : 0<z) (hw : 0<w) (co : z.gcd w=1)
    (tri : z^2+w^2=(h^4)^2) : ∃ U V r : ℕ, 0<V ∧ V<U ∧ U.gcd V=1 ∧ U^2+V^2=h^2 ∧
      r.Prime ∧ Odd r ∧ Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬r ∣ U^2-V^2) := by
  obtain ⟨M,N,hN,ltM,coM,mn,oMN,first⟩ := primitive_circle_parameters hz hw co tri
  have low : M^2+N^2=(h^2)^2 := by rw [mn]; ring
  obtain ⟨U,V,hV,ltU,coU,uv,oUV,second⟩ := primitive_circle_parameters (hN.trans ltM) hN coM low
  by_cases even : 2 ∣ z
  · have ez : z=2*M*N := by
      rcases first with ⟨e,_⟩|⟨_,e⟩
      · rw [e] at even
        have odd := Nat.odd_iff.mp oMN
        omega
      · exact e
    obtain ⟨r,pr,ro,d,val⟩ := odd_leg_difference_witness hV ltU uv oUV
    have units := difference_prime_units pr ltU coU d
    refine ⟨U,V,r,hV,ltU,coU,uv,pr,ro,?_,units.1,units.2,fun no => (no even).elim⟩
    have r2 : ¬r ∣ 2 := by
      intro dr
      have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dr
      have odd := Nat.odd_iff.mp ro
      omega
    have transfer {S T : ℕ} (ps : 0<S) (pt : 0<T) (cp : S.gcd T=1) (hs : S=U^2-V^2) (eq : z=2*S*T) : Odd (z.factorization r) := by
      have miss : ¬r ∣ T := fun dt => pr.not_dvd_one (cp ▸ Nat.dvd_gcd (hs ▸ d : r ∣ S) dt : r ∣ 1)
      rw [eq,Nat.factorization_mul (by positivity) pt.ne',Nat.factorization_mul (by decide) ps.ne',
        Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd r2,Nat.factorization_eq_zero_of_not_dvd miss,
        zero_add,add_zero,hs]
      exact val
    rcases second with ⟨hm,_⟩|⟨hn,_⟩
    · exact transfer (hN.trans ltM) hN coM hm ez
    · exact transfer hN (hN.trans ltM) ((Nat.gcd_comm N M).trans coM) hn (by rw [ez]; ring)
  · have ez : z=M^2-N^2 := first.elim And.left (fun h' => (even (h'.2 ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 M) N)).elim)
    obtain ⟨r,pr,ro,d,val⟩ := odd_leg_difference_witness hN ltM low oMN
    obtain ⟨rm,rn⟩ := difference_prime_units pr ltM coM d
    have both : ¬r ∣ U^2-V^2 ∧ ¬r ∣ 2*U*V := by
      rcases second with ⟨m,n⟩|⟨n,m⟩
      · exact ⟨m ▸ rm,n ▸ rn⟩
      · exact ⟨n ▸ rn,m ▸ rm⟩
    exact ⟨U,V,r,hV,ltU,coU,uv,pr,ro,ez ▸ val,
      fun du => both.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right du 2) V),
      fun dv => both.2 (dvd_mul_of_dvd_right dv _),fun _ => both.1⟩

/-- Removing a primitive direction of prime-power hypotenuse from an
integral point leaves signed coordinates on the complementary circle. -/
theorem remove_prime_power_from_circle {p k A B q : ℕ} {U V : ℤ} (hp : p.Prime) (odd : p ≠ 2)
    (pu : ¬(p:ℤ) ∣ U) (pa : ¬p ∣ A) (uv : U^2+V^2=((p:ℤ)^k)^2)
    (eqn : A^2+B^2=(p^k*q)^2) : ∃ u v : ℤ, (A:ℤ)=U*u+V*v ∧ u^2+v^2=(q:ℤ)^2 := by
  let h := (p:ℤ)^k
  have hn : h ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have ab : (A:ℤ)^2+(B:ℤ)^2=(h*q)^2 := by dsimp [h]; exact_mod_cast eqn
  change U^2+V^2=h^2 at uv
  have iden : (U*A+V*B)*(U*A-V*B)=h^2*((A:ℤ)^2-V^2*q^2) := by
    linear_combination (A:ℤ)^2*uv - V^2*ab
  have div : (p:ℤ)^(k*2) ∣ (U*A+V*B)*(U*A-V*B) := ⟨_,by simpa only [pow_mul] using iden⟩
  have pr := Nat.prime_iff_prime_int.mp hp
  have no : ¬(p:ℤ) ∣ 2*(U*A) := fun d => (pr.dvd_mul.mp d).elim
    (fun e => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast e)))
    (fun e => (pr.dvd_mul.mp e).elim pu (fun f => pa (by exact_mod_cast f)))
  have pick : ∃ b : ℤ, b^2=(B:ℤ)^2 ∧ h^2 ∣ U*A+V*b := by
    by_cases plus : (p:ℤ) ∣ U*A+V*B
    · have minus : ¬(p:ℤ) ∣ U*A-V*B := fun d => no ((show U*A+V*B+(U*A-V*B)=2*(U*A) by ring) ▸ dvd_add plus d)
      exact ⟨B,rfl,by simpa only [pow_mul] using pr.pow_dvd_of_dvd_mul_right _ minus div⟩
    · refine ⟨-(B:ℤ),neg_sq _,?_⟩
      simpa only [mul_neg,← sub_eq_add_neg,pow_mul] using pr.pow_dvd_of_dvd_mul_left _ plus div
  obtain ⟨b,hb,u,hu⟩ := pick
  have total : (U*A+V*b)^2+(V*A-U*b)^2=(h^2)^2*q^2 := by
    calc
      _ = (U^2+V^2)*((A:ℤ)^2+b^2) := by ring
      _ = _ := by rw [hb,ab,uv]; ring
  have dv : (h^2)^2 ∣ (V*A-U*b)^2 := by
    have d := dvd_sub (show (h^2)^2 ∣ (U*A+V*b)^2+(V*A-U*b)^2 by rw [total]; exact dvd_mul_right _ _)
      (pow_dvd_pow_of_dvd (show h^2 ∣ U*A+V*b from ⟨u,hu⟩) 2)
    simpa using d
  obtain ⟨v,hv⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp dv
  refine ⟨u,v,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination U*hu + V*hv - (A:ℤ)*uv
  · rw [hu,hv,mul_pow,mul_pow,← mul_add] at total
    exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hn)) total

private theorem obstruct_circle_composition {q r A U V x y : ℕ} {u v : ℤ} (hq : q.Prime)
    (oq : q ≠ 2) (pr : r.Prime) (ro : Odd r) (rq : r ≠ q) (qA : ¬q ∣ A) (rA : r ∣ A) (rx : r ∣ x)
    (rU : ¬r ∣ U) (rV : ¬r ∣ V) (lt : V<U) (diff : ¬2 ∣ x → ¬r ∣ U^2-V^2)
    (hx : 0<x) (hy : 0<y) (co : x.gcd y=1) (tri : x^2+y^2=(q^2)^2)
    (ea : (A:ℤ)=(U:ℤ)*u+(V:ℤ)*v) (uv : u^2+v^2=(q:ℤ)^2) : False := by
  letI : Fact r.Prime := ⟨pr⟩
  have norm : u.natAbs^2+v.natAbs^2=q^2 := by zify; simpa only [sq_abs] using uv
  have dq : q ∣ u.natAbs^2+v.natAbs^2 := norm ▸ dvd_pow_self q two_ne_zero
  have qu : ¬q ∣ u.natAbs := by
    intro du
    have dv := hq.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow du two_ne_zero)).mp dq)
    have su : (q:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp du
    have sv : (q:ℤ) ∣ v := Int.natAbs_dvd_natAbs.mp dv
    exact qA (by exact_mod_cast (ea ▸ dvd_add (dvd_mul_of_dvd_right su _) (dvd_mul_of_dvd_right sv _) : (q:ℤ) ∣ A))
  have qv : ¬q ∣ v.natAbs := fun dv => qu (hq.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow dv two_ne_zero)).mp dq))
  have posU : 0<u.natAbs := Nat.pos_of_ne_zero (fun e => qu (e ▸ dvd_zero _))
  have posV : 0<v.natAbs := Nat.pos_of_ne_zero (fun e => qv (e ▸ dvd_zero _))
  have qr : (q:ZMod r) ≠ 0 := fun h => rq ((Nat.prime_dvd_prime_iff_eq pr hq).mp ((ZMod.natCast_eq_zero_iff q r).mp h))
  have ru : (U:ZMod r) ≠ 0 := fun h => rU ((ZMod.natCast_eq_zero_iff U r).mp h)
  have rv : (V:ZMod r) ≠ 0 := fun h => rV ((ZMod.natCast_eq_zero_iff V r).mp h)
  have lin := congrArg (fun n : ℤ => (n : ZMod r)) ea
  have circ := congrArg (fun n : ℤ => (n : ZMod r)) uv
  push_cast at lin circ
  rw [(ZMod.natCast_eq_zero_iff A r).mpr rA] at lin
  have nz (a : (u:ZMod r)=0) (b : (v:ZMod r)=0) := (pow_ne_zero 2 qr) (by simpa [a,b] using circ.symm)
  have un : (u:ZMod r) ≠ 0 := by
    intro a
    exact nz a ((mul_eq_zero.mp (by simpa [a] using lin.symm : (V:ZMod r)*v=0)).resolve_left rv)
  have vn : (v:ZMod r) ≠ 0 := by
    intro b
    exact nz ((mul_eq_zero.mp (by simpa [b] using lin.symm : (U:ZMod r)*u=0)).resolve_left ru) b
  have hit {s : ℤ} (d : r ∣ s.natAbs) : (s:ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd s r).mpr (Int.natAbs_dvd_natAbs.mp d)
  by_cases even : 2 ∣ x
  · have oy : ¬2 ∣ y := fun d => Nat.prime_two.not_dvd_one (co ▸ Nat.dvd_gcd even d : 2 ∣ 1)
    have ev := (square_hypotenuse_leg_shapes (j := 1) hq oq (by decide) qu posU posV (by simpa using norm) oy hx
      ((Nat.gcd_comm y x).trans co) (by simpa [add_comm] using tri)).2
    rw [ev] at rx
    rcases pr.dvd_mul.mp rx with h|h
    · rcases pr.dvd_mul.mp h with two|d
      · have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp two
        have o := Nat.odd_iff.mp ro
        omega
      · exact un (hit d)
    · exact vn (hit h)
  · have sh := (square_hypotenuse_leg_shapes (j := 1) hq oq (by decide) qu posU posV (by simpa using norm) even hy co
      (by simpa using tri)).1
    have same {a b : ℤ} (h : x+b.natAbs^2=a.natAbs^2) : (a:ZMod r)^2=(b:ZMod r)^2 := by
      have e : (x:ℤ)+b^2=a^2 := by zify at h; simpa only [sq_abs] using h
      have f := congrArg (fun n : ℤ => (n : ZMod r)) e
      push_cast at f
      simpa [(ZMod.natCast_eq_zero_iff x r).mpr rx] using f.symm
    have s : (u:ZMod r)^2=(v:ZMod r)^2 := sh.elim same (fun h => (same h).symm)
    have sqr := congrArg (fun n : ZMod r => n^2) (eq_neg_of_add_eq_zero_left lin.symm)
    simp only [neg_sq,mul_pow] at sqr
    rw [s] at sqr
    have eq := mul_right_cancel₀ (pow_ne_zero 2 vn) sqr
    apply diff even
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.pow_le_pow_left lt.le 2),Nat.cast_pow,Nat.cast_pow,eq,sub_self]

private theorem prime_circle_primitive {p k x y : ℕ} (hp : p.Prime) (hk : 0<k) (px : ¬p ∣ x)
    (tri : x^2+y^2=(p^k)^2) : x.gcd y=1 ∧ 0<y := by
  have dh : x.gcd y ∣ p^k := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    (tri ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 2))
  have cp := ((hp.coprime_iff_not_dvd.mpr px).symm.pow_right k).gcd_eq_one
  refine ⟨Nat.dvd_one.mp (cp ▸ Nat.dvd_gcd (Nat.gcd_dvd_left x y) dh : x.gcd y ∣ 1),?_⟩
  by_contra! le
  have e : y=0 := by omega
  have eq := (Nat.pow_left_inj two_ne_zero).mp (show x^2=(p^k)^2 by simpa [e] using tri)
  exact px (eq ▸ dvd_pow_self p hk.ne')

private theorem prime_circle_unit {p k x y : ℕ} (hp : p.Prime) (hk : 0<k) (co : x.gcd y=1)
    (tri : x^2+y^2=(p^k)^2) : ¬p ∣ x := by
  intro hit
  have dh : p ∣ x^2+y^2 := tri ▸ (dvd_pow_self p hk.ne').trans (dvd_pow_self _ two_ne_zero)
  have dy := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hit two_ne_zero)).mp dh)
  exact hp.not_dvd_one (co ▸ Nat.dvd_gcd hit dy : p ∣ 1)

private theorem exclude_edge_from_witness {p q i t m a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ht : 0<t) (hm : 0 < m) (parts : i=t+m) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c)
    (exactc : ¬p^(t+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^i*q)^2)
    (witness : ∀ z w : ℕ, 0<z → 0<w → z.gcd w=1 → z^2+w^2=((p^i)^2)^2 →
      ∃ U V r : ℕ, 0<V ∧ V<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
        Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬r ∣ U^2-V^2)) : False := by
  have g : a^2+b^2+c^2=(p^i*q^1)^2 := by simpa using hg
  have q4 := diagonal_prime_mod_four hq hp box (by simpa [mul_comm] using g : a^2+b^2+c^2=(q^1*p^i)^2)
  have p4 := diagonal_prime_mod_four hp hq box g
  have op : p ≠ 2 := by omega
  have oq : q ≠ 2 := by omega
  have it : 0 < i := by omega
  obtain ⟨x,y,hx,dx,co,par,tri,_,_,z,w,hz,pz,fact,nw,parz⟩ :=
    paired_composed_triangles hp hq ne it (by decide) ht box prim dc qa qb g
  rw [pow_one] at tri
  have px := (dvd_pow_self p (show 2*t ≠ 0 by omega)).trans dx
  have hy : 0<y := by
    by_contra! le
    have y0 : y=0 := by omega
    have x1 : x=1 := by simpa [y0] using co
    exact hp.not_dvd_one (x1 ▸ px)
  have qx := prime_circle_unit hq (by decide) co tri
  have zw := prime_circle_primitive (k := i*2) hp (by omega) pz (by simpa only [pow_mul] using nw)
  obtain ⟨U,V,r,hV,lt,coU,uv,pr,ro,oval,rU,rV,diff⟩ := witness z w hz zw.2 zw.1 nw
  obtain ⟨rx,rc⟩ := shared_odd_valuation hx hz pr fact oval
  have rq : r ≠ q := fun e => qx (e ▸ rx)
  have rp : r ≠ p := by
    rintro rfl
    rw [Nat.factorization_eq_zero_of_not_dvd pz] at oval
    exact Nat.not_odd_zero oval
  obtain ⟨d,hd⟩ := box.2.2.2.1.exists_sq
  obtain ⟨A,B,ea,ab⟩ := cancel_triangle_scale (pow_pos hp.pos t) dc
    (show p^i*q=p^t*(p^m*q) by rw [parts,pow_add,mul_assoc]) (by omega : c^2+d^2=(p^i*q)^2)
  have pA : ¬p ∣ A := fun h => exactc (by rw [ea,pow_succ]; exact mul_dvd_mul_left _ h)
  have rA := (pr.dvd_mul.mp (ea ▸ rc : r ∣ p^t*A)).resolve_left
    (fun h => rp ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow h)))
  have pu := prime_circle_unit hp hm coU uv
  by_cases qA : q ∣ A
  · obtain ⟨S,T,es,st⟩ := cancel_triangle_scale hq.pos qA (mul_comm (p^m) q) ab
    have ps : ¬p ∣ S := fun h => pA (es ▸ dvd_mul_of_dvd_right h _)
    have rs := (pr.dvd_mul.mp (es ▸ rA : r ∣ q*S)).resolve_left (fun h => rq ((Nat.prime_dvd_prime_iff_eq pr hq).mp h))
    have positive := Nat.pos_of_mul_pos_left (es ▸ Nat.pos_of_mul_pos_left (ea ▸ box.2.2.1) : 0<q*S)
    have legs := prime_power_leg_pair_unique hp op ps pu positive (prime_circle_primitive hp hm ps st).2 (hV.trans lt) hV st uv
    exact legs.elim (fun h => rU (h.1 ▸ rs)) (fun h => rV (h.1 ▸ rs))
  · obtain ⟨u,v,lin,norm⟩ := remove_prime_power_from_circle (U := (U:ℤ)) (V := (V:ℤ)) hp op (by exact_mod_cast pu)
      pA (by exact_mod_cast uv) ab
    exact obstruct_circle_composition hq oq pr ro rq qA rA rx rU rV lt
      (fun no => diff (fun e => no (par.mpr (parz.mp e)))) hx hy co tri lin norm

/-- If q misses the other edges of a primitive box of diagonal p^(2t) q,
the exceptional edge cannot have p-adic valuation exactly t. -/
theorem no_half_valuation_edge {p q t a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ht : 0<t) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c)
    (exactc : ¬p^(t+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^(2*t)*q)^2) : False := by
  apply exclude_edge_from_witness hp hq ne ht ht (by omega) box prim dc exactc qa qb hg
  intro z w hz hw co tri
  have eq : (p^(2*t))^2=(p^t)^4 := by rw [mul_comm 2 t,pow_mul]; ring
  exact fourth_power_circle_witness hz hw co (by rwa [eq] at tri)

/-- If the valuations are three quarters of the exponent, halving the
circle once more preserves the required nonvanishing residues. -/
theorem no_three_quarter_valuation_edge {p q m a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hm : 0 < m) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^(3*m) ∣ c)
    (exactc : ¬p^(3*m+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^(4*m)*q)^2) : False := by
  apply exclude_edge_from_witness hp hq ne (by omega : 0<3*m) hm (by omega) box prim dc exactc qa qb hg
  intro z w hz hw co tri
  have eq : (p^(4*m))^2=((p^m)^2)^4 := by rw [mul_comm 4 m,pow_mul]; ring
  obtain ⟨K,L,r,hl,lt,ck,kl,pr,ro,oval,rK,rL,_⟩ := fourth_power_circle_witness hz hw co (by rwa [eq] at tri)
  obtain ⟨U,V,hV,lt',cu,uv,_,shape⟩ := primitive_circle_parameters (hl.trans lt) hl ck kl
  have both : ¬r ∣ U^2-V^2 ∧ ¬r ∣ 2*U*V := by
    rcases shape with ⟨k,l⟩|⟨l,k⟩
    · exact ⟨k ▸ rK,l ▸ rL⟩
    · exact ⟨l ▸ rL,k ▸ rK⟩
  exact ⟨U,V,r,hV,lt',cu,uv,pr,ro,oval,
    fun du => both.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right du 2) V),
    fun dv => both.2 (dvd_mul_of_dvd_right dv _),fun _ => both.1⟩

private theorem gaussian_power_norm (a : GaussianInt) (n : ℕ) :
    (a^n).re^2+(a^n).im^2=(a.re^2+a.im^2)^n := by
  have h := (Zsqrtd.normMonoidHom (d := -1)).map_pow a n
  change (a^n).norm=a.norm^n at h
  simpa only [Zsqrtd.norm_def,neg_one_mul,neg_mul,one_mul,sub_neg_eq_add,← sq] using h

/-- Powers of a primitive Gaussian direction over an odd diagonal prime
remain primitive at that prime, including their real and imaginary legs. -/
private theorem gaussian_prime_power_units {p : ℕ} (hp : p.Prime) (op : p ≠ 2) (a : GaussianInt)
    (unit : ¬(p:ℤ) ∣ a.re) (zero : (p:ℤ) ∣ a.re^2+a.im^2) {k : ℕ} (hk : 0<k) :
    ¬(p:ℤ) ∣ (a^k).re ∧ ¬(p:ℤ) ∣ (a^k).im := by
  letI : Fact p.Prime := ⟨hp⟩
  have ar : (a.re:ZMod p) ≠ 0 := fun e => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have norm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zero
  push_cast at norm
  have ai : (a.im:ZMod p) ≠ 0 := fun e => (pow_ne_zero 2 ar) (by simpa [e] using norm)
  have two : (2:ZMod p) ≠ 0 := fun e => op ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)))
  have form (n : ℕ) : ∃ s : ZMod p, s ≠ 0 ∧ ((a^(n+1)).re:ZMod p)=s*a.re ∧ ((a^(n+1)).im:ZMod p)=s*a.im := by
    induction n with
    | zero => exact ⟨1,one_ne_zero,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hr,hi⟩ := ih
      refine ⟨2*s*a.re,mul_ne_zero (mul_ne_zero two hs) ar,?_,?_⟩
      · rw [pow_succ a (n+1),Zsqrtd.re_mul]
        push_cast
        rw [hr,hi]
        linear_combination -s*norm
      · rw [pow_succ a (n+1),Zsqrtd.im_mul]
        push_cast
        rw [hr,hi]
        ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨s,hs,er,ei⟩ := form n
  exact ⟨fun d => mul_ne_zero hs ar (er ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d),
    fun d => mul_ne_zero hs ai (ei ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d)⟩

private theorem gaussian_im_double (a : GaussianInt) : (a^2).im=2*a.re*a.im := by
  rw [sq,Zsqrtd.im_mul]; ring

private theorem gaussian_re_double (a : GaussianInt) : (a^2).re=a.re^2-a.im^2 := by
  rw [sq,Zsqrtd.re_mul]; ring

/-- If the sixteenth power is real modulo r and the fourth power is not,
the cube has two nonzero coordinates with distinct squares modulo r. -/
private theorem gaussian_cube_residues {r : ℕ} (hr : r.Prime) (a : GaussianInt)
    (unit : ¬(r:ℤ) ∣ a.re^2+a.im^2) (four : ¬(r:ℤ) ∣ (a^4).im) (high : (r:ℤ) ∣ (a^16).im) :
    ¬(r:ℤ) ∣ (a^3).re ∧ ¬(r:ℤ) ∣ (a^3).im ∧ ¬(r:ℤ) ∣ (a^3).re^2-(a^3).im^2 := by
  have pr := Nat.prime_iff_prime_int.mp hr
  have miss : ¬(r:ℤ) ∣ (a^12).im := by
    intro d
    rw [show 16=12+4 by decide,pow_add,Zsqrtd.im_mul] at high
    have re := (pr.dvd_mul.mp ((Int.dvd_add_left (dvd_mul_of_dvd_left d _)).mp high)).resolve_right four
    have e := dvd_add (dvd_pow re two_ne_zero) (dvd_pow d two_ne_zero)
    rw [gaussian_power_norm] at e
    exact unit (pr.dvd_of_dvd_pow e)
  have eq : (a^12).im=4*(a^3).re*(a^3).im*((a^3).re^2-(a^3).im^2) := by
    rw [show 12=(3*2)*2 by decide,pow_mul,pow_mul,gaussian_im_double,gaussian_re_double,gaussian_im_double]; ring
  rw [eq] at miss
  exact ⟨fun d => miss (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _),
    fun d => miss (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _),fun d => miss (dvd_mul_of_dvd_right d _)⟩

/-- For primitive exponent at most seven, the exceptional edge receives
only part of the p-power and q misses both other edges. -/
theorem partial_edge_small_exponent {p q k a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hk : 0<k) (small : k≤7) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1)
    (pc : p ∣ c) (hg : a^2+b^2+c^2=(p^k*q)^2) : ¬q ∣ a ∧ ¬q ∣ b ∧ ¬p^k ∣ c := by
  have qa := fun h => no_distinct_hits_small_exponent hp hq ne hk small box prim pc h hg
  have swap : IsPerfectCuboid b a c := ⟨box.2.1,box.1,box.2.2.1,by simpa [add_comm] using box.2.2.2.1,
    box.2.2.2.2.2.1,box.2.2.2.2.1,by simpa [add_comm,add_left_comm,add_assoc] using box.2.2.2.2.2.2⟩
  have pr : b.gcd (a.gcd c)=1 := by simpa [Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using prim
  have qb := fun h => no_distinct_hits_small_exponent hp hq ne hk small swap pr pc h (by simpa [add_comm] using hg)
  refine ⟨qa,qb,fun full => ?_⟩
  by_cases qc : q ∣ c
  · have cp := ((Nat.coprime_primes hp hq).mpr ne).pow_left k
    have big := Nat.le_of_dvd box.2.2.1 (cp.mul_dvd_of_dvd_of_dvd full qc)
    nlinarith only [Nat.pow_le_pow_left big 2,sq_pos_of_pos box.1,sq_nonneg b,hg]
  · exact no_isolated_full_prime_power hp hq ne hk (by decide : 0<1) box prim full qa qb qc (by simpa using hg)

/-- No integer perfect cuboid, including a scaled one, has a body diagonal
with prime factorization p²q. -/
theorem no_prime_square_times_prime {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p^2*q)^2 := by
  intro hg
  by_cases e : p=q
  · subst q
    exact no_prime_power_body hp 3 _ _ _ box (by simpa only [pow_succ p 2] using hg)
  have ne : p ≠ q := e
  obtain ⟨x,y,z,k,l,small,pr,hk,k2,hl,l1,eqn⟩ := primitive_two_prime_subbox (i := 2) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at eqn
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · exact no_semiprime_body_diagonal hp hq small (by simpa using eqn)
  have hit := prime_power_times_prime_hits hp hq ne (by decide) small pr eqn
  obtain ⟨u,v,w,sm,prim,dw,_,diag⟩ := orient_divisible_edge hp small pr hit eqn
  obtain ⟨qu,qv,notFull⟩ := partial_edge_small_exponent hp hq ne (by decide) (by decide) sm prim dw diag
  exact no_half_valuation_edge (t := 1) hp hq ne (by decide) sm prim (by simpa using dw) notFull qu qv diag

private theorem remove_five_from_circle {A B q : ℕ} (unit : ¬5 ∣ A) (eqn : A^2+B^2=(5*q)^2) :
    ∃ u v : ℤ, (A:ℤ)=3*u+4*v ∧ u^2+v^2=(q:ℤ)^2 := by
  exact remove_prime_power_from_circle (k := 1) (by decide : Nat.Prime 5) (by decide) (by decide) unit
    (by decide) (by simpa using eqn)

/-- If seven divides a primitive leg on the circle of radius 5q, the
resulting primitive pair on the q circle has neither coordinate divisible by seven. -/
private theorem five_circle_seven_units {A B q : ℕ} (hq : q.Prime) (q7 : q ≠ 7) (unit : ¬5 ∣ A)
    (miss : ¬q ∣ A) (seven : 7 ∣ A) (eqn : A^2+B^2=(5*q)^2) :
    ∃ C D : ℕ, 0<C ∧ 0<D ∧ ¬q ∣ C ∧ ¬7 ∣ C ∧ ¬7 ∣ D ∧ C^2+D^2=q^2 := by
  obtain ⟨u,v,ha,hn⟩ := remove_five_from_circle unit eqn
  have n : u.natAbs^2+v.natAbs^2=q^2 := by zify; simpa only [Int.natCast_natAbs,sq_abs] using hn
  have qu : ¬q ∣ u.natAbs := by
    intro h
    have hq2 := dvd_pow_self q (by decide : 2 ≠ 0)
    have dv := hq.dvd_of_dvd_pow ((Nat.dvd_add_right (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp (n ▸ hq2))
    have du : (q:ℤ) ∣ u := Int.natAbs_dvd_natAbs.mp h
    have dv' : (q:ℤ) ∣ v := Int.natAbs_dvd_natAbs.mp dv
    exact miss (by exact_mod_cast (ha ▸ dvd_add (dvd_mul_of_dvd_right du 3) (dvd_mul_of_dvd_right dv' 4) : (q:ℤ) ∣ A))
  have p7 : Nat.Prime 7 := by decide
  have qnz : (q:ZMod 7) ≠ 0 := fun h => q7 ((Nat.prime_dvd_prime_iff_eq p7 hq).mp
    ((ZMod.natCast_eq_zero_iff q 7).mp h)).symm
  have ez := congrArg (fun z : ℤ => (z : ZMod 7)) ha
  have nz := congrArg (fun z : ℤ => (z : ZMod 7)) hn
  push_cast at ez nz
  rw [(ZMod.natCast_eq_zero_iff A 7).mpr seven] at ez
  have neither : (u:ZMod 7) ≠ 0 ∧ (v:ZMod 7) ≠ 0 := by
    have table : ∀ a b h : ZMod 7, 0=3*a+4*b → a^2+b^2=h^2 → h ≠ 0 → a ≠ 0 ∧ b ≠ 0 := by decide
    exact table _ _ _ ez nz qnz
  have clean {z : ℤ} (h : (z:ZMod 7) ≠ 0) : ¬7 ∣ z.natAbs := fun d => h
    ((ZMod.intCast_zmod_eq_zero_iff_dvd z 7).mpr (Int.natAbs_dvd_natAbs.mp d))
  have cu := clean neither.1
  have cv := clean neither.2
  exact ⟨u.natAbs,v.natAbs,Nat.pos_of_ne_zero (fun e => cu (e ▸ dvd_zero _)),Nat.pos_of_ne_zero (fun e => cv (e ▸ dvd_zero _)),
    qu,cu,cv,n⟩

private theorem no_primitive_twenty_five_times_prime {q a b c : ℕ} (hq : q.Prime) (ne : 5 ≠ q)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : 5 ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b)
    (qc : ¬q ∣ c) (hg : a^2+b^2+c^2=(5^2*q)^2) : False := by
  have h5 : Nat.Prime 5 := by decide
  have bounds := prime_power_times_prime_bounds h5 hq ne box hg
  have big := bounds.2 (by decide)
  norm_num at big
  have q7 : q ≠ 7 := by omega
  have oq : q ≠ 2 := by omega
  have hG : a^2+b^2+c^2=(5^2*q^1)^2 := by simpa using hg
  have dp : 5^1 ∣ c := by simpa using dc
  have ec : 2 ∣ c := by
    by_contra oc
    have h := odd_edge_prime_mod_eight h5 hq ne (by decide) (by decide) (by decide) box prim dp qa qb oc hG
    norm_num at h
  obtain ⟨x,y,hx,_,co,par,tri,_,_,z,w,hz,pz,fact,nw,parz⟩ :=
    paired_composed_triangles h5 hq ne (by decide) (by decide) (by decide) box prim dp qa qb hG
  have hw : 0<w := by
    by_contra! h
    have w0 : w=0 := by omega
    have zeq := (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (show z^2=625^2 by simpa [w0] using nw)
    exact pz (zeq ▸ (by decide : 5 ∣ 625))
  have legs := prime_power_leg_pair_unique (p := 5) (k := 4) (u := 336) (v := 527) h5 (by decide) pz
    (by decide) hz hw (by decide) (by decide) (by norm_num at nw ⊢; exact nw) (by decide)
  have ez := parz.mpr ec
  have zval : z=336 := by rcases legs with h|h <;> omega
  rw [zval] at fact
  have p7 : Nat.Prime 7 := by decide
  have seven := p7.dvd_of_dvd_pow (show 7 ∣ c^2 from fact ▸ dvd_mul_of_dvd_right (by decide : 7 ∣ 336) _)
  have d49 : 49 ∣ c^2 := pow_dvd_pow_of_dvd seven 2
  have sx : 7 ∣ x := by omega
  obtain ⟨d,hd⟩ := box.2.2.2.1.exists_sq
  obtain ⟨A,B,ea,ab⟩ := cancel_triangle_scale (by decide : 0<5) dc (show 5^2*q=5*(5*q) by ring)
    (by omega : c^2+d^2=(5^2*q)^2)
  have unit : ¬5 ∣ A := fun h => no_isolated_full_prime_power h5 hq ne (by decide) (by decide) box prim
    (ea ▸ mul_dvd_mul (dvd_refl 5) h : 5^2 ∣ c) qa qb qc hG
  have qA : ¬q ∣ A := fun h => qc (ea ▸ dvd_mul_of_dvd_right h _)
  rw [ea] at seven
  have sA := (p7.dvd_mul.mp seven).resolve_left (by decide : ¬7 ∣ 5)
  obtain ⟨C,D,hC,hD,qC,sc,sd,cd⟩ := five_circle_seven_units hq q7 unit qA sA ab
  have ex := par.mpr ec
  have oy : ¬2 ∣ y := fun h => Nat.prime_two.not_dvd_one (co ▸ Nat.dvd_gcd ex h : 2 ∣ 1)
  have ev := (square_hypotenuse_leg_shapes (j := 1) hq oq (by decide) qC hC hD (by simpa using cd) oy hx
    ((Nat.gcd_comm y x).trans co) (by rwa [add_comm])).2
  rw [ev] at sx
  rcases p7.dvd_mul.mp sx with d|d
  · exact ((p7.dvd_mul.mp d).resolve_left (by decide : ¬7 ∣ 2)) |> sc
  · exact sd d

/-- No perfect cuboid has body diagonal 25q for any prime q. -/
theorem no_twenty_five_times_prime {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (25*q)^2 := by
  intro hg
  have h5 : Nat.Prime 5 := by decide
  by_cases eq : 5=q
  · subst q
    exact no_prime_power_body h5 3 _ _ _ box hg
  have ne : 5 ≠ q := eq
  obtain ⟨x,y,z,k,l,b',pr,hk,k2,hl,l1,eqn⟩ := primitive_two_prime_subbox (i := 2) (j := 1) h5 hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at eqn
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · exact no_semiprime_body_diagonal h5 hq b' (by simpa using eqn)
  have qbig := (prime_power_times_prime_bounds h5 hq ne b' eqn).2 (by decide)
  norm_num at qbig
  have miss : ¬q ∣ x*y*z := by
    intro hit
    have cop : ¬q ∣ 5^2 := fun d => ne ((Nat.prime_dvd_prime_iff_eq hq h5).mp (hq.dvd_of_dvd_pow d)).symm
    have upper := primitive_quartic_product hq (by decide : 0<1) b' pr hit (by simpa [mul_comm] using eqn) cop
    have lo := Nat.pow_le_pow_left (show 313≤q by omega) 4
    norm_num at upper lo
    omega
  have hit := prime_power_times_prime_hits h5 hq ne (by decide) b' pr eqn
  obtain ⟨u,v,w,sm,prim,dw,prod,diag⟩ := orient_divisible_edge h5 b' pr hit eqn
  rw [← prod] at miss
  simp only [hq.dvd_mul,not_or] at miss
  exact no_primitive_twenty_five_times_prime hq ne sm prim dw miss.1.1 miss.1.2 miss.2 diag

/-- A body diagonal of shape p²q cannot occur in this interval, even for a scaled box. -/
theorem no_square_times_prime_in_interval {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lower : 2*p ≤ q) (upper : 2*q ≤ p^2) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^2*q)^2 := by
  intro eqn
  have ne : p ≠ q := by have := hp.pos; omega
  have h := two_prime_quartic_alternative (i := 2) (j := 1) hp hq ne box (by simpa using eqn)
  rw [pow_one] at h
  rcases h with h|h
  · have hu := Nat.pow_le_pow_left upper 2
    nlinarith only [hu,h,sq_nonneg q]
  · have hl := Nat.pow_le_pow_left lower 4
    nlinarith only [hl,h,sq_nonneg (p^2)]

/-- Each actual box yields a solution of the single equation on slopes. -/
theorem slopes_from_cuboid {a b c : ℕ} (box : IsPerfectCuboid a b c) : H2 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hspace⟩ := box
  obtain ⟨d,hd⟩ := hab.exists_sq
  obtain ⟨e,he⟩ := hac.exists_sq
  obtain ⟨f,hf⟩ := hbc.exists_sq
  obtain ⟨g,hg⟩ := hspace.exists_sq
  have positive {x y z : ℕ} (hx : 0 < x) (hh : x^2+y=z^2) : 0 < z := by
    by_contra! hz
    have : z=0 := by omega
    subst z
    nlinarith [sq_pos_of_pos hx]
  have hd₀ := positive ha hd
  have hg₀ := positive ha (show a^2+(b^2+c^2)=g^2 by omega)
  obtain ⟨m,n,hn,hm,h₁⟩ := circle_coordinates.2 a f g ha (positive hb hf) (by omega)
  obtain ⟨r,s,hs,hr,h₂⟩ := circle_coordinates.2 b e g hb (positive ha he) (by omega)
  obtain ⟨u,v,hv,hu,h₃⟩ := circle_coordinates.2 d c g hd₀ hc (by omega)
  refine ⟨m,n,r,s,u,v,hn,hm,hs,hr,hv,hu,?_⟩
  have scale {x D X : ℕ} (eqn : x*D=g*X) (i j : ℕ) : g*(X*i*j)=x*(D*i*j) := by
    rw [← mul_assoc,← mul_assoc,← eqn]
    ring
  have hA := scale h₁ (r^2+s^2) (u^2+v^2)
  have hB := scale h₂ (m^2+n^2) (u^2+v^2)
  have hD := scale h₃ (m^2+n^2) (r^2+s^2)
  rw [mul_comm (r^2+s^2) (m^2+n^2)] at hB
  rw [show (u^2+v^2)*(m^2+n^2)*(r^2+s^2) = (m^2+n^2)*(r^2+s^2)*(u^2+v^2) by ac_rfl] at hD
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hg₀ 2)
  rw [Nat.mul_add,← mul_pow,← mul_pow,← mul_pow,hA,hB,hD]
  simp only [mul_pow,← Nat.add_mul,hd]

theorem main : H1 → H2 → type_of% @OMA.S_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures.main := by
  rintro ⟨param,-⟩ ⟨m,n,r,s,u,v,hn,hm,hs,hr,hv,hu,h⟩
  obtain ⟨f,hf,ef⟩ := param m n hn hm
  obtain ⟨e,he,ee⟩ := param r s hs hr
  obtain ⟨c,hc,ec⟩ := param u v hv hu
  have scale {x y z : ℕ} (eqn : x^2+y^2=z^2) (i j : ℕ) :
      (x*i*j)^2+(y*i*j)^2=(z*i*j)^2 := by simpa only [mul_pow, ← Nat.add_mul] using congrArg (fun q : ℕ => q*i^2*j^2) eqn
  have h₁ := scale ef (r^2+s^2) (u^2+v^2)
  have h₂ := scale ee (m^2+n^2) (u^2+v^2)
  have h₃ := scale ec (m^2+n^2) (r^2+s^2)
  rw [show (r^2+s^2)*(m^2+n^2) = (m^2+n^2)*(r^2+s^2) by ac_rfl] at h₂
  rw [show (u^2+v^2)*(m^2+n^2)*(r^2+s^2) = (m^2+n^2)*(r^2+s^2)*(u^2+v^2) by ac_rfl] at h₃
  have hm₀ := hn.trans hm
  have hr₀ := hs.trans hr
  exact ⟨_,_,_,reconstruct (by positivity) (by positivity) (by positivity) h₁ h₂ h₃ h⟩

end OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R2
