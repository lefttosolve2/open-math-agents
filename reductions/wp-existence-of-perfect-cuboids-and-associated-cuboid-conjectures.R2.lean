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

/-- A parity hypothesis on the exceptional edge buys one more exponent in the
separation argument.  With `2 ∣ c` the quartic bound loses a whole factor of the
other prime, so `p^4 < q` together with `q^4 < 2 * p^(2i-1)` gives
`p^16 < 2 * p^15`, which no prime satisfies. -/
theorem no_distinct_hits_eight_of_even_edge {p q i a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hi : 0 < i) (small : i ≤ 8) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (pc : p ∣ c) (qa : q ∣ a) (even : 2 ∣ c)
    (hg : a^2+b^2+c^2 = (p^i*q)^2) : False := by
  have H := (distinct_edge_quartic_bound (i := i) (j := 1) (t := 1) (s := 1) hp hq ne hi
    (by decide) (by decide) box prim (by simpa using pc) (by simpa using qa) (by simpa using hg)).2 even
  have sharp : p^4 < q := by simpa using H
  obtain ⟨ha,hb,hc,hab,hac,hbc,space⟩ := box
  have rev : IsPerfectCuboid c b a := ⟨hc,hb,ha,by simpa [add_comm] using hbc,
    by simpa [add_comm] using hac,by simpa [add_comm] using hab,
    by simpa [add_comm,add_left_comm,add_assoc] using space⟩
  have pr : c.gcd (b.gcd a)=1 := by simpa [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using prim
  have K := (distinct_edge_quartic_bound (i := 1) (j := i) (t := 1) (s := 1) hq hp ne.symm
    (by decide) (by decide) (by omega) rev pr (by simpa using qa) (by simpa using pc)
    (by simpa [mul_comm,add_comm,add_left_comm,add_assoc] using hg)).1
  have h16 : p^16 = (p^4)^4 := by rw [← pow_mul]
  have hlt : p^16 < q^4 := by
    rw [h16]
    exact Nat.pow_lt_pow_left sharp (by decide)
  have exp : 2*i-1 ≤ 15 := by omega
  have small' : p^(2*i-1) ≤ p^15 := Nat.pow_le_pow_right hp.pos exp
  have upper : p^16 < 2*p^15 := hlt.trans (K.trans_le (Nat.mul_le_mul_left 2 small'))
  have le : 2*p^15 ≤ p^16 := by
    calc 2*p^15 ≤ p*p^15 := Nat.mul_le_mul_right _ hp.two_le
      _ = p^16 := by ring
  exact absurd upper (not_lt.mpr le)

/-- At exponent eight the separation still closes for every prime `p ≥ 32`:
without any parity help the two quartic bounds only give `p^16 < 32 * p^15`. -/
theorem no_distinct_hits_eight_of_large_prime {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (large : 32 ≤ p) (box : IsPerfectCuboid a b c)
    (prim : a.gcd (b.gcd c)=1) (pc : p ∣ c) (qa : q ∣ a)
    (hg : a^2+b^2+c^2 = (p^8*q)^2) : False := by
  have H := (distinct_edge_quartic_bound (i := 8) (j := 1) (t := 1) (s := 1) hp hq ne
    (by decide) (by decide) (by decide) box prim (by simpa using pc) (by simpa using qa)
    (by simpa using hg)).1
  obtain ⟨ha,hb,hc,hab,hac,hbc,space⟩ := box
  have rev : IsPerfectCuboid c b a := ⟨hc,hb,ha,by simpa [add_comm] using hbc,
    by simpa [add_comm] using hac,by simpa [add_comm] using hab,
    by simpa [add_comm,add_left_comm,add_assoc] using space⟩
  have pr : c.gcd (b.gcd a)=1 := by simpa [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using prim
  have K := (distinct_edge_quartic_bound (i := 1) (j := 8) (t := 1) (s := 1) hq hp ne.symm
    (by decide) (by decide) (by decide) rev pr (by simpa using qa) (by simpa using pc)
    (by simpa [mul_comm,add_comm,add_left_comm,add_assoc] using hg)).1
  have H' : p^4 < 2*q := by simpa using H
  have K' : q^4 < 2*p^15 := by simpa using K
  have h16 : p^16 = (p^4)^4 := by rw [← pow_mul]
  have h1 : (2*q)^4 = 16*q^4 := by ring
  have h2 : p^16 < 16*q^4 := by
    calc p^16 = (p^4)^4 := h16
      _ < (2*q)^4 := Nat.pow_lt_pow_left H' (by decide)
      _ = 16*q^4 := h1
  have h3 : 16*q^4 < 32*p^15 := by
    calc 16*q^4 < 16*(2*p^15) := Nat.mul_lt_mul_of_pos_left K' (by norm_num)
      _ = 32*p^15 := by ring
  have bound : p^16 < 32*p^15 := h2.trans h3
  have le : 32*p^15 ≤ p^16 := by
    calc 32*p^15 ≤ p*p^15 := Nat.mul_le_mul_right _ large
      _ = p^16 := by ring
  exact absurd bound (not_lt.mpr le)

/-- The single case the quartic bounds cannot close for `p = 5` and exponent
eight: an odd exceptional edge.  Then the sharp parity branch applies on the `q`
side instead, and both primes are trapped in a short interval — closing that
interval is exactly what would need an inequality of degree five. -/
theorem five_eighth_odd_edge_window {q a b c : ℕ} (hq : q.Prime) (h5q : 5 ≠ q)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (pc : 5 ∣ c) (qa : q ∣ a)
    (oc : ¬2 ∣ c) (hg : a^2+b^2+c^2 = (5^8*q)^2) : 313 ≤ q ∧ q ≤ 417 := by
  have hp : (5:ℕ).Prime := by decide
  have two_a : 2 ∣ a := by
    obtain ⟨-, -, -, -, hac, -, -⟩ := box
    rcases face_four hac with h|h
    · exact (by decide : 2 ∣ 4).trans h
    · exact absurd ((by decide : 2 ∣ 4).trans h) oc
  have lower : 313 ≤ q := by
    have H := (distinct_edge_quartic_bound (i := 8) (j := 1) (t := 1) (s := 1) hp hq h5q
      (by decide) (by decide) (by decide) box prim (by simpa using pc) (by simpa using qa)
      (by simpa using hg)).1
    have h : (625:ℕ) < 2*q := by have := H; norm_num at this; exact this
    omega
  have upper : q ≤ 417 := by
    obtain ⟨ha,hb,hc,hab,hac,hbc,space⟩ := box
    have rev : IsPerfectCuboid c b a := ⟨hc,hb,ha,by simpa [add_comm] using hbc,
      by simpa [add_comm] using hac,by simpa [add_comm] using hab,
      by simpa [add_comm,add_left_comm,add_assoc] using space⟩
    have pr : c.gcd (b.gcd a)=1 := by simpa [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using prim
    have K := (distinct_edge_quartic_bound (i := 1) (j := 8) (t := 1) (s := 1) hq hp (Ne.symm h5q)
      (by decide) (by decide) (by decide) rev pr (by simpa using qa) (by simpa using pc)
      (by simpa [mul_comm,add_comm,add_left_comm,add_assoc] using hg)).2 two_a
    have k : q^4 < 5^15 := by have := K; norm_num at this; exact this
    by_contra! h
    have leq : (418:ℕ)^4 ≤ q^4 := Nat.pow_le_pow_left (by omega) 4
    have big : (418:ℕ)^4 > 5^15 := by norm_num
    omega
  exact ⟨lower, upper⟩


/-- The residual exponent-eight case is not free: if `q ∣ a` and the body diagonal
is `(5^8*q)^2`, then the quotients `a/q` and `h/q` (where `h` is the face diagonal
of the even edges) are the legs of a right triangle with hypotenuse `5^8`.  So the
surviving shape of `a` and `h` is one of the eight representations of `5^16` as a
sum of two squares — the window `313 ≤ q ≤ 417` above is genuinely narrow. -/
theorem five_eighth_circle {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c)
    (qa : q ∣ a) (hg : a^2+b^2+c^2 = (5^8*q)^2) :
    ∃ a₁ h₁ h : ℕ, a = q*a₁ ∧ h = q*h₁ ∧ h^2 = b^2+c^2 ∧ a₁^2+h₁^2 = 5^16 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,_⟩ := box
  obtain ⟨h,hh⟩ := hbc.exists_sq
  obtain ⟨a₁,rfl⟩ := qa
  have space' : (q*a₁)^2 + b^2 + c^2 = (5^8*q)^2 := hg
  have key : (q*a₁)^2 + h^2 = q^2 * 5^16 := by
    calc (q*a₁)^2 + h^2 = (q*a₁)^2 + (b^2+c^2) := by rw [hh]
      _ = (q*a₁)^2 + b^2 + c^2 := by ring
      _ = (5^8*q)^2 := space'
      _ = q^2 * 5^16 := by ring
  have q2a : q^2 ∣ (q*a₁)^2 := ⟨a₁^2, by ring⟩
  have q2d : q^2 ∣ q^2 * 5^16 := ⟨5^16, rfl⟩
  have hsub : h^2 = q^2 * 5^16 - (q*a₁)^2 := Nat.eq_sub_of_add_eq (by rw [add_comm]; exact key)
  have q2h : q^2 ∣ h^2 := hsub ▸ Nat.dvd_sub q2d q2a
  have qd2 : q ∣ q^2 := ⟨q, by ring⟩
  have qh : q ∣ h := hq.dvd_of_dvd_pow (dvd_trans qd2 q2h)
  obtain ⟨h₁,rfl⟩ := qh
  refine ⟨a₁,h₁,q*h₁,rfl,rfl,?_,?_⟩
  · rw [hh]
  · refine Nat.mul_left_cancel (pow_pos hq.pos 2) ?_
    calc q^2 * (a₁^2+h₁^2) = (q*a₁)^2 + (q*h₁)^2 := by ring
      _ = q^2 * 5^16 := key


/-- In the surviving exponent-eight shape every prime on the odd edge is `≡ 1` modulo `4`. -/
theorem five_eighth_window_congruence {q a b c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c) = 1) (qa : q ∣ a) (hnc : ¬ 2 ∣ c)
    (hg : a^2 + b^2 + c^2 = (5^8*q)^2) : q % 4 = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a₁, h₁, h, hae, hhe, hh, -⟩ := five_eighth_circle hq box qa hg
  have hqbc : q ∣ b^2 + c^2 := ⟨q*h₁^2, by rw [← hh, hhe]; ring⟩
  have hzero : ((b : ZMod q))^2 + ((c : ZMod q))^2 = 0 := by
    have h0 : ((b^2 + c^2 : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hqbc
    push_cast at h0
    exact h0
  have hqc : ¬ q ∣ c := by
    rintro ⟨k, hk⟩
    have hc0 : (c : ZMod q) = 0 := by simpa [ZMod.natCast_eq_zero_iff] using ⟨k, hk⟩
    have hb2 : ((b : ZMod q))^2 = 0 := by
      rw [hc0, ← add_zero ((b : ZMod q))] at hzero
      simpa using hzero
    have hb0 : (b : ZMod q) = 0 := by
      have h2 : (b : ZMod q) * (b : ZMod q) = 0 := by rwa [pow_two] at hb2
      exact mul_self_eq_zero.mp h2
    have hqb : q ∣ b := by
      rwa [ZMod.natCast_eq_zero_iff] at hb0
    have hg1 : q ∣ a.gcd (b.gcd c) := Nat.dvd_gcd (hae ▸ ⟨a₁, rfl⟩) (Nat.dvd_gcd hqb ⟨k, hk⟩)
    rw [prim] at hg1
    have hq1 : q = 1 := Nat.dvd_one.mp hg1
    have h2 := hq.two_le
    omega
  have hcq : (c : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hqc
  have hsq : ((b : ZMod q))^2 = -((c : ZMod q))^2 := by
    linear_combination hzero
  have h4 : q % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hcq hsq
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  omega

/-- Combined form of the two exponent-eight lemmas: a primitive box whose body
diagonal is the square of `p^8 * q`, with `p` on the odd edge and `q` on an even
edge, is impossible as soon as the exceptional edge is even or `p ≥ 32`.  The
only surviving shape is `p ∈ {3,5,7,11,13,17,19,23,29,31}` with an odd
exceptional edge, and for `p = 5` the window lemma above pins `q` to `[313,417]`. -/
theorem no_distinct_hits_eight {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (pc : p ∣ c) (qa : q ∣ a)
    (hw : 2 ∣ c ∨ 32 ≤ p) (hg : a^2+b^2+c^2 = (p^8*q)^2) : False := by
  rcases hw with h|h
  · exact no_distinct_hits_eight_of_even_edge hp hq ne (by decide) (by decide) box prim pc qa h hg
  · exact no_distinct_hits_eight_of_large_prime hp hq ne h box prim pc qa hg

/-- In a perfect cuboid the two even edges are divisible by four: the odd edge is
coprime to `2`, so `face_four` on the two faces through it splits in favour of the other
leg.  This is the classical parity statement, and it shrinks the surviving exponent-eight
shape to `4 ∣ a₁` once `a = q * a₁`. -/
theorem four_dvd_edges_of_odd_edge {a b c : ℕ} (box : IsPerfectCuboid a b c)
    (hc : ¬ 2 ∣ c) : 4 ∣ a ∧ 4 ∣ b := by
  obtain ⟨-, -, -, -, hac, hbc, -⟩ := box
  have h4 : ¬ 4 ∣ c := fun h => hc (dvd_trans (by norm_num : (2:ℕ) ∣ 4) h)
  exact ⟨(face_four hac).resolve_right h4, (face_four hbc).resolve_right h4⟩


/-! ### Representations of `5 ^ 16` as a sum of two squares

The Gaussian descent: every `a ^ 2 + b ^ 2 = 5 ^ n` has a canonical representative which is
obtained from a representation of `5 ^ (n - 1)` by multiplying `a + i * b` by `2 + i` or by
`2 - i`.  Canonicalising (`min`/`max` of absolute values) keeps the set of representatives
tiny, so the classification of the representations of `5 ^ 16` is a Kernel computation. -/

/-- Canonical form of an integral pair: absolute values in increasing order. -/
private def gcan (a b : ℤ) : ℕ × ℕ := (min a.natAbs b.natAbs, max a.natAbs b.natAbs)

/-- All sign and order variants of a canonical pair. -/
private def gexpand (p : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  {((p.1 : ℤ), (p.2 : ℤ)), (-(p.1 : ℤ), (p.2 : ℤ)), ((p.1 : ℤ), -(p.2 : ℤ)),
   (-(p.1 : ℤ), -(p.2 : ℤ)), ((p.2 : ℤ), (p.1 : ℤ)), (-(p.2 : ℤ), (p.1 : ℤ)),
   ((p.2 : ℤ), -(p.1 : ℤ)), (-(p.2 : ℤ), -(p.1 : ℤ))}

/-- Multiplication by `2 + i`, canonicalised. -/
private def gliftP (q : ℤ × ℤ) : ℕ × ℕ := gcan (2*q.1 - q.2) (q.1 + 2*q.2)

/-- Multiplication by `2 - i`, canonicalised. -/
private def gliftM (q : ℤ × ℤ) : ℕ × ℕ := gcan (2*q.1 + q.2) (-(q.1) + 2*q.2)

/-- Canonical representations of `5 ^ n` as a sum of two squares. -/
private def grepsC : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 1)}
  | n + 1 => (grepsC n).biUnion fun p => (gexpand p).biUnion fun q => {gliftP q, gliftM q}

private theorem gliftP_norm (u v : ℤ) : (2*u - v)^2 + (u + 2*v)^2 = 5*(u^2+v^2) := by ring

private theorem gliftM_norm (u v : ℤ) : (2*u + v)^2 + (-(u) + 2*v)^2 = 5*(u^2+v^2) := by ring

private theorem gprime_five : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)

private theorem gfive_dvd_or (a b : ℤ) (h : (5 : ℤ) ∣ a^2 + b^2) :
    (5 : ℤ) ∣ a - 2*b ∨ (5 : ℤ) ∣ a + 2*b := by
  have key : (5 : ℤ) ∣ (a - 2*b) * (a + 2*b) := by
    have : (a - 2*b) * (a + 2*b) = a^2 + b^2 - 5*b^2 := by ring
    rw [this]
    exact dvd_sub h ⟨b^2, by ring⟩
  rcases gprime_five.dvd_mul.mp key with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

private theorem gmem_expand (u v : ℤ) : (u, v) ∈ gexpand (gcan u v) := by
  unfold gexpand gcan
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Every integral representation of `5 ^ n` is, canonically, in `grepsC n`. -/
private theorem gmem_grepsC : ∀ (n : ℕ) (a b : ℤ), a^2 + b^2 = (5:ℤ)^n → gcan a b ∈ grepsC n
  | 0, a, b, h => by
    have hs : a.natAbs^2 + b.natAbs^2 = 1 := by
      have h1 : ((a.natAbs : ℤ))^2 + ((b.natAbs : ℤ))^2 = 1 := by
        rw [Int.natAbs_sq, Int.natAbs_sq, h]; norm_num
      exact_mod_cast h1
    have hx : a.natAbs ≤ 1 := by nlinarith [hs]
    have hy : b.natAbs ≤ 1 := by nlinarith [hs]
    have hcan : gcan a b = (0, 1) := by
      unfold gcan
      interval_cases a.natAbs <;> interval_cases b.natAbs <;> simp_all
    rw [hcan]
    decide
  | n + 1, a, b, h => by
    have hdvd : (5:ℤ) ∣ a^2 + b^2 := by
      refine ⟨(5:ℤ)^n, ?_⟩
      rw [h, pow_succ]; ring
    rcases gfive_dvd_or a b hdvd with hb | hb
    · obtain ⟨k, hk⟩ := hb
      have ha : a = 2*b + 5*k := by linarith
      have h1 : 2*(b + 2*k) - (-k) = a := by rw [ha]; ring
      have h2 : (b + 2*k) + 2*(-k) = b := by ring
      have hnorm : (b + 2*k)^2 + (-k)^2 = (5:ℤ)^n := by
        have hp := gliftP_norm (b + 2*k) (-k)
        rw [h1, h2] at hp
        have he : (5:ℤ) * ((b + 2*k)^2 + (-k)^2) = (5:ℤ) * (5:ℤ)^n := by
          rw [← hp, h, pow_succ, mul_comm]
        exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) he
      have hih := gmem_grepsC n (b + 2*k) (-k) hnorm
      have hcan : gcan a b = gliftP ((b + 2*k), (-k)) := by
        unfold gliftP
        rw [h1, h2]
      rw [hcan]
      exact Finset.mem_biUnion.mpr
        ⟨gcan (b + 2*k) (-k), hih,
         Finset.mem_biUnion.mpr ⟨((b + 2*k), (-k)), gmem_expand _ _, by simp⟩⟩
    · obtain ⟨k, hk⟩ := hb
      have ha : a = 5*k - 2*b := by linarith
      have h1 : 2*(2*k - b) + k = a := by rw [ha]; ring
      have h2 : -(2*k - b) + 2*k = b := by ring
      have hnorm : (2*k - b)^2 + k^2 = (5:ℤ)^n := by
        have hp := gliftM_norm (2*k - b) k
        rw [h1, h2] at hp
        have he : (5:ℤ) * ((2*k - b)^2 + k^2) = (5:ℤ) * (5:ℤ)^n := by
          rw [← hp, h, pow_succ, mul_comm]
        exact mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) he
      have hih := gmem_grepsC n (2*k - b) k hnorm
      have hcan : gcan a b = gliftM ((2*k - b), k) := by
        unfold gliftM
        rw [h1, h2]
      rw [hcan]
      exact Finset.mem_biUnion.mpr
        ⟨gcan (2*k - b) k, hih,
         Finset.mem_biUnion.mpr ⟨((2*k - b), k), gmem_expand _ _, by simp⟩⟩

/-- The nine canonical representations of `5 ^ 16` as a sum of two squares. -/
private theorem grepsC_sixteen : grepsC 16 =
    ({(0, 390625), (29625, 389500), (80620, 382215), (109375, 375000), (137500, 365625),
       (164833, 354144), (210000, 329375), (234375, 312500),
       (257400, 293825)} : Finset (ℕ × ℕ)) := by decide

/-- From `min`/`max` data the ordered pair is one of the two orientations. -/
private theorem gminmax_pair (a b u v : ℕ) (e1 : min a b = u) (e2 : max a b = v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  rcases le_total a b with h | h
  · left
    rw [Nat.min_eq_left h] at e1
    rw [Nat.max_eq_right h] at e2
    exact ⟨e1, e2⟩
  · right
    rw [Nat.min_eq_right h] at e1
    rw [Nat.max_eq_left h] at e2
    exact ⟨e2, e1⟩

/-- Ordered classification of the representations of `5 ^ 16`. -/
theorem five_pow_sixteen_reps (a₁ h₁ : ℕ) (H : a₁^2 + h₁^2 = 5^16) :
    (a₁, h₁) ∈ ({(0, 390625), (390625, 0), (29625, 389500), (389500, 29625),
      (80620, 382215), (382215, 80620), (109375, 375000), (375000, 109375),
      (137500, 365625), (365625, 137500), (164833, 354144), (354144, 164833),
      (210000, 329375), (329375, 210000), (234375, 312500), (312500, 234375),
      (257400, 293825), (293825, 257400)} : Finset (ℕ × ℕ)) := by
  have hZ : ((a₁ : ℤ))^2 + ((h₁ : ℤ))^2 = (5:ℤ)^16 := by
    push_cast
    exact_mod_cast H
  have hmem := gmem_grepsC 16 (a₁ : ℤ) (h₁ : ℤ) hZ
  rw [grepsC_sixteen] at hmem
  simp only [gcan, Int.natAbs_natCast, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hmem ⊢
  rcases hmem with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
    ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    (obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := gminmax_pair _ _ _ _ e1 e2) <;> simp
/-- A face whose hypotenuse is divisible by five and whose odd edge is divisible by five
forces the other leg to be divisible by five. -/
theorem five_dvd_edge_of_five_hyp {q b c v : ℕ} (pc : 5 ∣ c) (hv : 5 ∣ v)
    (hh : (q*v)^2 = b^2 + c^2) : 5 ∣ b := by
  have h2 : 5 ∣ (q*v)^2 :=
    dvd_trans (by norm_num : (5:ℕ) ∣ 5^2) (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hv q) 2)
  have h3 : 5 ∣ c^2 := dvd_trans (by norm_num : (5:ℕ) ∣ 5^2) (pow_dvd_pow_of_dvd pc 2)
  have hb2 : b^2 = (q*v)^2 - c^2 := by omega
  exact (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (by rw [hb2]; exact Nat.dvd_sub h2 h3)

/-- The exponent-eight window for `p = 5` collapses to a single case: the edge `a` is
`354144 * q` and the hypotenuse of the `b`-`c` face is `164833 * q`.  Every other candidate
pair of the classification `a₁ ^ 2 + h₁ ^ 2 = 5 ^ 16` has both entries divisible by five,
which would make five divide the whole box. -/
theorem five_eighth_window_pinned {q a b c : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c) = 1) (qa : q ∣ a)
    (pc : 5 ∣ c) (oc : ¬ 2 ∣ c) (hg : a^2 + b^2 + c^2 = (5^8*q)^2) :
    ∃ h : ℕ, h^2 = b^2 + c^2 ∧ a = 354144 * q ∧ h = 164833 * q := by
  obtain ⟨a₁, h₁, h, rfl, rfl, hh, hsum⟩ := five_eighth_circle hq box qa hg
  have ha0 : 0 < q * a₁ := box.1
  have hb0 : 0 < b := box.2.1
  have h4a : 4 ∣ q * a₁ := (four_dvd_edges_of_odd_edge box oc).1
  have hcop : Nat.Coprime 4 q := by
    have h2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2)
    simpa using h2.pow_left 2
  have h4 : 4 ∣ a₁ := hcop.dvd_of_dvd_mul_left h4a
  have ha1 : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h0 | h0
    · rw [h0, Nat.mul_zero] at ha0; omega
    · exact h0
  have hbad : ∀ u v : ℕ, u = a₁ → 5 ∣ u → 5 ∣ v → (q*v)^2 = b^2 + c^2 → False := by
    intro u v hua hu hv hh'
    subst hua
    have hb5 : 5 ∣ b := five_dvd_edge_of_five_hyp pc hv hh'
    have hd : 5 ∣ (q * u).gcd (b.gcd c) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right hu q) (Nat.dvd_gcd hb5 pc)
    rw [prim] at hd
    exact absurd (Nat.dvd_one.mp hd) (by norm_num)
  have hpin : a₁ = 354144 ∧ h₁ = 164833 := by
    have hrep := five_pow_sixteen_reps a₁ h₁ hsum
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrep
    rcases hrep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact (hbad 0 390625 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 390625 0 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 29625 389500 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 389500 29625 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 80620 382215 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 382215 80620 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 109375 375000 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 375000 109375 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 137500 365625 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 365625 137500 rfl (by norm_num) (by norm_num) hh).elim
    · exact absurd h4 (by norm_num)
    · exact ⟨rfl, rfl⟩
    · exact (hbad 210000 329375 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 329375 210000 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 234375 312500 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 312500 234375 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 257400 293825 rfl (by norm_num) (by norm_num) hh).elim
    · exact (hbad 293825 257400 rfl (by norm_num) (by norm_num) hh).elim
  refine ⟨q * h₁, hh, ?_, ?_⟩
  · rw [hpin.1]; ring
  · rw [hpin.2]; ring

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

/-- With the window pinned to the edge pair `(354144*q, 164833*q)`, the hypotenuse of the
face spanned by the `q`-edge is divisible by `5`: the two faces give
`f^2 + c^2 = (354144^2 + 164833^2)*q^2 = 5^16*q^2`, and `5 ∣ c` makes both summands
multiples of `25`. -/
theorem five_dvd_face_hypotenuse {q a b c f h : ℕ} (ha : a = 354144 * q)
    (hh : h = 164833 * q) (hb : h^2 = b^2 + c^2) (hc : 5 ∣ c) (hf : f^2 = a^2 + b^2) :
    5 ∣ f := by
  have key : f^2 + c^2 = 5^16 * q^2 := by
    have h1 : a^2 + h^2 = 5^16 * q^2 := by
      rw [ha, hh]
      ring
    nlinarith [hf, hb, h1]
  have h25c : 25 ∣ c^2 := by
    obtain ⟨k, rfl⟩ := hc
    exact ⟨k^2, by ring⟩
  have h25fc : 25 ∣ f^2 + c^2 := by
    rw [key]
    exact ⟨5^14 * q^2, by ring⟩
  have h25f : 25 ∣ f^2 := by
    simpa [Nat.add_sub_cancel] using Nat.dvd_sub h25fc h25c
  exact (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by norm_num : (5:ℕ) ∣ 25) h25f)

/-- A prime `p ≡ 3 (mod 4)` dividing `m^2 + n^2` divides both `m` and `n`: otherwise `-1`
would be a square modulo `p`. -/
theorem dvd_of_dvd_sq_add_sq {p m n : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (h : p ∣ m ^ 2 + n ^ 2) : p ∣ m ∧ p ∣ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hzero : ((m : ZMod p) ^ 2 + (n : ZMod p) ^ 2) = 0 := by
    have h1 : ((m ^ 2 + n ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h1
    exact h1
  have hn : (n : ZMod p) = 0 := by
    by_contra hn0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq (x := (n : ZMod p)) (y := (m : ZMod p)) hn0
      (by linear_combination hzero) h4
  have hm : (m : ZMod p) = 0 := by
    have : (m : ZMod p) ^ 2 = 0 := by
      rw [← hzero, hn]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hm, (ZMod.natCast_eq_zero_iff _ _).mp hn⟩

/-- In the pinned window `h = 164833*q` is the hypotenuse of the face `(b,c)`, and
`164833 = 191*863` with both factors `≡ 3 (mod 4)`; hence both legs are divisible by
`164833`. -/
theorem h1_dvd_edges {q b c h : ℕ} (hb : h ^ 2 = b ^ 2 + c ^ 2) (hh : h = 164833 * q) :
    164833 ∣ b ∧ 164833 ∣ c := by
  have h191 : (191 : ℕ) ∣ h := ⟨863 * q, by rw [hh]; ring⟩
  have h863 : (863 : ℕ) ∣ h := ⟨191 * q, by rw [hh]; ring⟩
  have hb191 : (191 : ℕ) ∣ b ^ 2 + c ^ 2 := by
    rw [← hb]
    exact dvd_trans (by norm_num : (191 : ℕ) ∣ 191 ^ 2) (pow_dvd_pow_of_dvd h191 2)
  have hb863 : (863 : ℕ) ∣ b ^ 2 + c ^ 2 := by
    rw [← hb]
    exact dvd_trans (by norm_num : (863 : ℕ) ∣ 863 ^ 2) (pow_dvd_pow_of_dvd h863 2)
  obtain ⟨h1, h2⟩ := dvd_of_dvd_sq_add_sq (by norm_num) (by norm_num) hb191
  obtain ⟨h3, h4⟩ := dvd_of_dvd_sq_add_sq (by norm_num) (by norm_num) hb863
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h3,
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h4⟩

/-- There is no perfect square strictly between `s^2` and `(s+1)^2`. -/
theorem no_sq_between (s : ℕ) {N : ℕ} (h1 : s ^ 2 < N) (h2 : N < (s + 1) ^ 2)
    {f : ℕ} (hf : f ^ 2 = N) : False := by
  rcases lt_or_ge f (s + 1) with h | h
  · have hle : f ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega : f ≤ s) 2
    omega
  · have hge : (s + 1) ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by omega : s + 1 ≤ f) 2
    omega

set_option maxHeartbeats 4000000 in
/-- The final pinned case of exponent eight: `a = 354144*q`, `h = 164833*q` and
`5 ∣ c` force `b = 164833*β`, `c = 164833*5*γ₁` with `β^2 + (5γ₁)^2 = q^2`.  The
classification of that short list of Pythagorean pairs is done by splitting the
narrow windows for `q` and `γ₁` and comparing `Nat.sqrt` of `q^2 - (5γ₁)^2` — the
kernel never has to decide a three-million-element `Finset` membership, so the
elaboration stays inside a few hundred megabytes.  In the ten surviving pairs the
face hypotenuse `f` would satisfy `f^2 = 5^16*q^2 - (824165*γ₁)^2`, whose floor
square root is checked directly. -/
theorem no_pinned_case {q a b c f h : ℕ} (hq : q.Prime) (hlo : 313 ≤ q) (hhi : q ≤ 417)
    (hc0 : 0 < c) (pc5 : 5 ∣ c) (ha : a = 354144 * q) (hh : h = 164833 * q)
    (hb : h ^ 2 = b ^ 2 + c ^ 2) (hf : f ^ 2 = a ^ 2 + b ^ 2) : False := by
  subst ha
  obtain ⟨hdb, hdc⟩ := h1_dvd_edges hb hh
  obtain ⟨β, rfl⟩ := hdb
  obtain ⟨γ, rfl⟩ := hdc
  subst hh
  have hbg : β ^ 2 + γ ^ 2 = q ^ 2 := by
    have e : 164833 ^ 2 * (β ^ 2 + γ ^ 2) = 164833 ^ 2 * q ^ 2 := by
      calc 164833 ^ 2 * (β ^ 2 + γ ^ 2) = (164833 * β) ^ 2 + (164833 * γ) ^ 2 := by ring
        _ = (164833 * q) ^ 2 := hb.symm
        _ = 164833 ^ 2 * q ^ 2 := by ring
    exact Nat.mul_left_cancel (by norm_num : 0 < 164833 ^ 2) e
  have h5γ : 5 ∣ γ := by
    refine (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 5 164833)) ?_
    simpa using pc5
  obtain ⟨γ₁, rfl⟩ := h5γ
  have hγlo : 1 ≤ γ₁ := by nlinarith
  have hγhi : γ₁ ≤ 83 := by nlinarith
  set N := q ^ 2 - (5 * γ₁) ^ 2 with hNdef
  have hN : β ^ 2 = N := by rw [hNdef]; omega
  set M := 354144 ^ 2 * q ^ 2 + 164833 ^ 2 * N with hMdef
  have hM : f ^ 2 = M := by
    rw [hMdef, hf]
    rw [show (164833 * β) ^ 2 = 164833 ^ 2 * β ^ 2 by ring, hN]
    ring
  interval_cases q <;> norm_num at hq
  all_goals
    interval_cases γ₁ <;>
    first
    | exfalso
      have h1 : (Nat.sqrt N) ^ 2 < N := by rw [hNdef]; norm_num
      exact no_sq_between (Nat.sqrt N) h1 (Nat.lt_succ_sqrt' N) hN
    | exfalso
      have h1 : (Nat.sqrt M) ^ 2 < M := by rw [hMdef, hNdef]; norm_num
      exact no_sq_between (Nat.sqrt M) h1 (Nat.lt_succ_sqrt' M) hM
    | exfalso
      nlinarith [sq_nonneg β]

set_option maxHeartbeats 4000000 in
/-- At exponent eight and `p = 5` the prime `q` cannot sit on an even edge, and the
whole `5^8` cannot vanish into the exceptional edge.  The even edge case is closed by
the sharp quartic bound (one extra factor of the other prime for an even face), and the
odd edge case is closed by the pinned-window classification above. -/
theorem partial_edge_eight_five {q a b c : ℕ} (hq : q.Prime) (h5q : 5 ≠ q)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (pc : 5 ∣ c)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = (5^8*q)^2) : ¬ q ∣ a ∧ ¬ q ∣ b ∧ ¬ 5^8 ∣ c := by
  have core : ∀ x y : ℕ, IsPerfectCuboid x y c → x.gcd (y.gcd c)=1 →
      x ^ 2 + y ^ 2 + c ^ 2 = (5^8*q)^2 → ¬ q ∣ x := by
    intro x y bx pr hx qx
    by_cases even : 2 ∣ c
    · exact no_distinct_hits_eight_of_even_edge (p := 5) (i := 8) (by decide) hq h5q
        (by decide) (by decide) bx pr pc qx even hx
    · have oc : ¬ 2 ∣ c := even
      obtain ⟨hlo, hhi⟩ := five_eighth_odd_edge_window hq h5q bx pr pc qx oc hx
      obtain ⟨h, hb, ha, hh⟩ := five_eighth_window_pinned hq (by omega) bx pr qx pc oc hx
      obtain ⟨f, hf⟩ := bx.2.2.2.1
      exact no_pinned_case hq hlo hhi bx.2.2.1 pc ha hh hb (by simpa [pow_two] using hf.symm)
  have swap : IsPerfectCuboid b a c :=
    ⟨box.2.1,box.1,box.2.2.1,by simpa [add_comm] using box.2.2.2.1,
     box.2.2.2.2.2.1,box.2.2.2.2.1,
     by simpa [add_comm,add_left_comm,add_assoc] using box.2.2.2.2.2.2⟩
  have prSwap : b.gcd (a.gcd c)=1 := by
    simpa [Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using prim
  refine ⟨core a b box prim hg, core b a swap prSwap (by simpa [add_comm] using hg),
    fun full => ?_⟩
  by_cases qc : q ∣ c
  · have cp := ((Nat.coprime_primes (by decide) hq).mpr h5q).pow_left 8
    have big := Nat.le_of_dvd box.2.2.1 (cp.mul_dvd_of_dvd_of_dvd full qc)
    nlinarith only [Nat.pow_le_pow_left big 2,sq_pos_of_pos box.1,sq_nonneg b,hg]
  · exact no_isolated_full_prime_power (p := 5) (q := q) (i := 8) (j := 1)
      (by decide) hq h5q (by decide) (by decide) box prim full
      (core a b box prim hg) (core b a swap prSwap (by simpa [add_comm] using hg)) qc
      (by simpa using hg)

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

private theorem odd_nonsquare_witness {n : ℕ} (hn : n ≠ 0) (odd : Odd n) (nonsq : ¬IsSquare n) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ n ∧ Odd (n.factorization r) := by
  by_contra none
  apply nonsq
  rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.isSquare_prod
  intro r hr
  have d := Nat.dvd_of_mem_primeFactors hr
  have even : Even (n.factorization r) := Nat.not_odd_iff_even.mp fun o =>
    none ⟨r,Nat.prime_of_mem_primeFactors hr,odd.of_dvd_nat d,d,o⟩
  exact even.isSquare_pow r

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
  exact odd_nonsquare_witness hn odd nonsq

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
    (rU : ¬r ∣ U) (rV : ¬r ∣ V) (diff : ¬2 ∣ x → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2)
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
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [eq,sub_self]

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
    (witness : ∀ z w : ℕ, (p%8 ≠ 1 → 2 ∣ z) → 0<z → 0<w → z.gcd w=1 → z^2+w^2=((p^i)^2)^2 →
      ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
        Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2)) : False := by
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
  have evenLeg : p%8 ≠ 1 → 2 ∣ z := by
    intro h
    apply parz.mpr
    by_contra oc
    exact h (odd_edge_prime_mod_eight hp hq ne it (by decide) ht box prim dc qa qb oc g)
  obtain ⟨U,V,r,hV,hU,coU,uv,pr,ro,oval,rU,rV,diff⟩ := witness z w evenLeg hz zw.2 zw.1 nw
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
    have legs := prime_power_leg_pair_unique hp op ps pu positive (prime_circle_primitive hp hm ps st).2 hU hV st uv
    exact legs.elim (fun h => rU (h.1 ▸ rs)) (fun h => rV (h.1 ▸ rs))
  · obtain ⟨u,v,lin,norm⟩ := remove_prime_power_from_circle (U := (U:ℤ)) (V := (V:ℤ)) hp op (by exact_mod_cast pu)
      pA (by exact_mod_cast uv) ab
    exact obstruct_circle_composition hq oq pr ro rq qA rA rx rU rV
      (fun no => diff (fun e => no (par.mpr (parz.mp e)))) hx hy co tri lin norm

private theorem cast_difference_dvd {r U V : ℕ} (lt : V≤U) :
    r ∣ U^2-V^2 ↔ (r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2 := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_sub (Nat.pow_le_pow_left lt 2),Nat.cast_pow,Nat.cast_pow]

/-- If q misses the other edges of a primitive box of diagonal p^(2t) q,
the exceptional edge cannot have p-adic valuation exactly t. -/
theorem no_half_valuation_edge {p q t a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ht : 0<t) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^t ∣ c)
    (exactc : ¬p^(t+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^(2*t)*q)^2) : False := by
  apply exclude_edge_from_witness hp hq ne ht ht (by omega) box prim dc exactc qa qb hg
  intro z w _ hz hw co tri
  have eq : (p^(2*t))^2=(p^t)^4 := by rw [mul_comm 2 t,pow_mul]; ring
  obtain ⟨U,V,r,hV,lt,cp,uv,pr,ro,oval,rU,rV,diff⟩ := fourth_power_circle_witness hz hw co (by rwa [eq] at tri)
  exact ⟨U,V,r,hV,hV.trans lt,cp,uv,pr,ro,oval,rU,rV,fun even d => diff even ((cast_difference_dvd lt.le).mpr d)⟩

/-- If the valuations are three quarters of the exponent, halving the
circle once more preserves the required nonvanishing residues. -/
theorem no_three_quarter_valuation_edge {p q m a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hm : 0 < m) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^(3*m) ∣ c)
    (exactc : ¬p^(3*m+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^(4*m)*q)^2) : False := by
  apply exclude_edge_from_witness hp hq ne (by omega : 0<3*m) hm (by omega) box prim dc exactc qa qb hg
  intro z w _ hz hw co tri
  have eq : (p^(4*m))^2=((p^m)^2)^4 := by rw [mul_comm 4 m,pow_mul]; ring
  obtain ⟨K,L,r,hl,lt,ck,kl,pr,ro,oval,rK,rL,_⟩ := fourth_power_circle_witness hz hw co (by rwa [eq] at tri)
  obtain ⟨U,V,hV,lt',cu,uv,_,shape⟩ := primitive_circle_parameters (hl.trans lt) hl ck kl
  have both : ¬r ∣ U^2-V^2 ∧ ¬r ∣ 2*U*V := by
    rcases shape with ⟨k,l⟩|⟨l,k⟩
    · exact ⟨k ▸ rK,l ▸ rL⟩
    · exact ⟨l ▸ rL,k ▸ rK⟩
  exact ⟨U,V,r,hV,hV.trans lt',cu,uv,pr,ro,oval,
    fun du => both.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right du 2) V),
    fun dv => both.2 (dvd_mul_of_dvd_right dv _),fun _ d => both.1 ((cast_difference_dvd lt'.le).mpr d)⟩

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

private theorem gaussian_power_leg_pair {p m : ℕ} (hp : p.Prime) (op : p ≠ 2) (hm : 0 < m)
    (a : GaussianInt) (pu : ¬(p:ℤ) ∣ a.re) (eq : a.re^2+a.im^2=((p:ℤ)^m)^2) {k : ℕ} (hk : 0<k) :
    0<(a^k).re.natAbs ∧ 0<(a^k).im.natAbs ∧ ¬p ∣ (a^k).re.natAbs ∧
    (a^k).re.natAbs.gcd (a^k).im.natAbs=1 ∧ (a^k).re.natAbs^2+(a^k).im.natAbs^2=(p^(m*k))^2 := by
  have dz : (p:ℤ) ∣ a.re^2+a.im^2 := eq ▸ (dvd_pow_self _ hm.ne').trans (dvd_pow_self _ two_ne_zero)
  obtain ⟨ur,ui⟩ := gaussian_prime_power_units hp op a pu dz hk
  have pr : ¬p ∣ (a^k).re.natAbs := fun d => ur (Int.natAbs_dvd_natAbs.mp d)
  have pi : ¬p ∣ (a^k).im.natAbs := fun d => ui (Int.natAbs_dvd_natAbs.mp d)
  have norm : (a^k).re.natAbs^2+(a^k).im.natAbs^2=(p^(m*k))^2 := by
    zify
    simp only [sq_abs,gaussian_power_norm,eq,pow_mul]
    ring
  exact ⟨Nat.pos_of_ne_zero (fun e => pr (e ▸ dvd_zero _)),Nat.pos_of_ne_zero (fun e => pi (e ▸ dvd_zero _)),pr,
    (prime_circle_primitive hp (Nat.mul_pos hm hk) pr norm).1,norm⟩

/-- For valuation one quarter of the exponent, the residual direction is
the cube of a primitive Gaussian direction. -/
theorem no_quarter_valuation_edge {p q m a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hm : 0 < m) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) (dc : p^m ∣ c)
    (exactc : ¬p^(m+1) ∣ c) (qa : ¬q ∣ a) (qb : ¬q ∣ b) (hg : a^2+b^2+c^2=(p^(4*m)*q)^2) : False := by
  have p4 := diagonal_prime_mod_four (i := 4*m) (j := 1) hp hq box (by simpa using hg)
  have op : p ≠ 2 := by omega
  apply exclude_edge_from_witness hp hq ne hm (by omega : 0<3*m) (by omega) box prim dc exactc qa qb hg
  intro z w _ hz hw co tri
  have eq : (p^(4*m))^2=((p^m)^2)^4 := by rw [mul_comm 4 m,pow_mul]; ring
  obtain ⟨K,L,r,hl,lt,ck,kl,pr,ro,oval,rK,rL,_⟩ := fourth_power_circle_witness hz hw co (by rwa [eq] at tri)
  obtain ⟨U,V,hV,lt',cu,uv,_,shape⟩ := primitive_circle_parameters (hl.trans lt) hl ck kl
  let g : GaussianInt := ⟨U,V⟩
  have norm : g.re^2+g.im^2=((p:ℤ)^m)^2 := by dsimp [g]; exact_mod_cast uv
  have pu : ¬(p:ℤ) ∣ g.re := by dsimp [g]; exact_mod_cast prime_circle_unit hp hm cu uv
  obtain ⟨ur8,ui8,pr8,_,norm8⟩ := gaussian_power_leg_pair hp op hm g pu norm (by decide : 0<8)
  have tri8 : z^2+w^2=(p^(m*8))^2 := by convert tri using 2 <;> rw [← pow_mul] <;> congr 1 <;> omega
  have pz := prime_circle_unit hp (by omega : 0 < m*8) co tri8
  have rz : r ∣ z := by by_contra d; rw [Nat.factorization_eq_zero_of_not_dvd d] at oval; exact Nat.not_odd_zero oval
  have rp : r ≠ p := fun e => pz (e ▸ rz)
  have rn : ¬(r:ℤ) ∣ g.re^2+g.im^2 := by
    rw [norm]
    intro d
    have rr := Nat.prime_iff_prime_int.mp pr
    exact rp ((Nat.prime_dvd_prime_iff_eq pr hp).mp (by exact_mod_cast rr.dvd_of_dvd_pow (rr.dvd_of_dvd_pow d)))
  have high : (r:ℤ) ∣ (g^16).im := by
    rw [show 16=8*2 by decide,pow_mul,gaussian_im_double]
    rcases prime_power_leg_pair_unique hp op pz pr8 hz hw ur8 ui8 tri8 norm8 with ⟨er,_⟩|⟨ei,_⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (er ▸ rz)) 2) _
    · exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (ei ▸ rz)) _
  have both : ¬r ∣ U^2-V^2 ∧ ¬r ∣ 2*U*V := by
    rcases shape with ⟨k,l⟩|⟨l,k⟩
    · exact ⟨k ▸ rK,l ▸ rL⟩
    · exact ⟨l ▸ rL,k ▸ rK⟩
  have four : ¬(r:ℤ) ∣ (g^4).im := by
    rw [show 4=2*2 by decide,pow_mul,gaussian_im_double,gaussian_re_double,gaussian_im_double]
    intro d
    have rr := Nat.prime_iff_prime_int.mp pr
    rcases rr.dvd_mul.mp d with d|d
    · rcases rr.dvd_mul.mp d with d|d
      · have h2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast d)
        have odd := Nat.odd_iff.mp ro
        omega
      · exact both.1 ((cast_difference_dvd lt'.le).mpr d)
    · exact both.2 (by dsimp [g] at d; exact_mod_cast d)
  obtain ⟨nr,ni,nd⟩ := gaussian_cube_residues pr g rn four high
  obtain ⟨ur,ui,_,cp,n⟩ := gaussian_power_leg_pair hp op hm g pu norm (by decide : 0<3)
  exact ⟨_,_,r,ui,ur,cp,by rwa [mul_comm 3 m],pr,ro,oval,fun d => nr (Int.natAbs_dvd_natAbs.mp d),
    fun d => ni (Int.natAbs_dvd_natAbs.mp d),fun _ d => nd (by simpa only [Int.natCast_natAbs,sq_abs] using d)⟩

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

/-- A primitive perfect cuboid cannot have body diagonal p⁴q. -/
theorem no_primitive_fourth_power_times_prime {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1) : a^2+b^2+c^2 ≠ (p^4*q)^2 := by
  intro hg
  by_cases e : p=q
  · subst q
    exact no_prime_power_body hp 5 _ _ _ box (by simpa only [pow_succ p 4] using hg)
  have ne : p ≠ q := e
  have hit := prime_power_times_prime_hits hp hq ne (by decide) box prim hg
  obtain ⟨u,v,w,sm,co,dw,_,diag⟩ := orient_divisible_edge hp box prim hit hg
  obtain ⟨qu,qv,full⟩ := partial_edge_small_exponent hp hq ne (by decide) (by decide) sm co dw diag
  by_cases two : p^2 ∣ w
  · by_cases three : p^3 ∣ w
    · exact no_three_quarter_valuation_edge (m := 1) hp hq ne (by decide) sm co three full qu qv diag
    · exact no_half_valuation_edge (t := 2) hp hq ne (by decide) sm co two three qu qv diag
  · exact no_quarter_valuation_edge (m := 1) hp hq ne (by decide) sm co (by simpa using dw) two qu qv diag

/-- Any scaled counterexample at exponent four descends to a primitive
counterexample with exponent exactly three. -/
theorem fourth_power_times_prime_descent {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (box : IsPerfectCuboid a b c) (hg : a^2+b^2+c^2=(p^4*q)^2) :
    ∃ x y z : ℕ, IsPerfectCuboid x y z ∧ x.gcd (y.gcd z)=1 ∧ x^2+y^2+z^2=(p^3*q)^2 := by
  obtain ⟨x,y,z,k,l,sm,co,hk,k4,hl,l1,eq⟩ := primitive_two_prime_subbox (i := 4) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at eq
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl
  · exact (no_semiprime_body_diagonal hp hq sm (by simpa using eq)).elim
  · exact (no_prime_square_times_prime hp hq sm eq).elim
  · exact ⟨x,y,z,sm,co,eq⟩
  · exact (no_primitive_fourth_power_times_prime hp hq sm co eq).elim

namespace EulerCubes

-- Euler descent from Erdos672.erdos_672.variants.oblath.R1.H2 by @aqron7.
open NumberField IsCyclotomicExtension.Rat.Three

theorem lemma_L {s t b : ℤ} (hc : IsCoprime s (3 * t)) (hpar : Odd (s + t))
    (hb : s ^ 2 + 3 * t ^ 2 = b ^ 3) :
    ∃ u v : ℤ, s = u ^ 3 - 9 * u * v ^ 2 ∧ t = 3 * u ^ 2 * v - 3 * v ^ 3 := by
  let K3 := CyclotomicField 3 ℚ

  letI oma_ne3 : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩

  letI oma_cyc3 : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

  letI oma_pid : IsPrincipalIdealRing (𝓞 K3) := IsCyclotomicExtension.Rat.three_pid K3

  have hζ3 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ K3


  let ω : 𝓞 K3 := hζ3.toInteger

  have ω_sq : ω ^ 2 = -ω - 1 := eta_sq hζ3

  have ω_cube : ω ^ 3 = 1 := hζ3.toInteger_cube_eq_one


  have coord_zero {a b : ℤ} (h : (a : 𝓞 K3) + b * ω = 0) : a = 0 ∧ b = 0 := by
    have hn : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = 0 := by
      have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = ((a : 𝓞 K3) + b * ω) * (a + b * ω ^ 2) := by
        push_cast
        linear_combination (-(b : 𝓞 K3) ^ 2 * ω - (a : 𝓞 K3) * b + (b : 𝓞 K3) ^ 2) * ω_sq
      rw [this, h, zero_mul]
    have hz : a ^ 2 - a * b + b ^ 2 = 0 := by exact_mod_cast hn
    constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

  have coord_eq {a b c d : ℤ} (h : (a : 𝓞 K3) + b * ω = c + d * ω) : a = c ∧ b = d := by
    have := coord_zero (a := a - c) (b := b - d) (by push_cast; linear_combination h)
    omega


  have exists_coord (x : 𝓞 K3) : ∃ a b : ℤ, x = a + b * ω := by
    obtain ⟨f, rfl⟩ := hζ3.integralPowerBasis.exists_eq_aeval' x
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, b, ha⟩ := hp
      obtain ⟨c, d, hc⟩ := hq
      exact ⟨a + c, b + d, by rw [map_add, ha, hc]; push_cast; ring⟩
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      induction n with
      | zero => exact ⟨c, 0, by simp⟩
      | succ n ih =>
        obtain ⟨a, b, hab⟩ := ih
        refine ⟨-b, a - b, ?_⟩
        rw [pow_succ, ← mul_assoc, hab]
        push_cast
        linear_combination (b : 𝓞 K3) * ω_sq


  let r3 : 𝓞 K3 := 1 + 2 * ω

  have r3_sq : r3 ^ 2 = -3 := by
    linear_combination 4 * ω_sq
  set ρ : 𝓞 K3 := s + t * r3 with hρ
  set ρ' : 𝓞 K3 := s - t * r3 with hρ'
  have hprod : ρ * ρ' = (b : 𝓞 K3) ^ 3 := by
    have : ((s ^ 2 + 3 * t ^ 2 : ℤ) : 𝓞 K3) = ((b ^ 3 : ℤ) : 𝓞 K3) := by rw [hb]
    push_cast at this
    rw [← this, hρ, hρ']
    linear_combination (-(t : 𝓞 K3) ^ 2) * r3_sq
  -- coprimality of ρ and ρ'
  have hcop : IsCoprime ρ ρ' := by
    have h3 : IsCoprime s 3 := hc.of_mul_right_left
    have ht : IsCoprime s t := hc.of_mul_right_right
    have hA : IsCoprime (s ^ 2 + 3 * t ^ 2) s := by
      have : IsCoprime (3 * t ^ 2) s := (h3.mul_right ht.pow_right).symm
      have e : s ^ 2 + 3 * t ^ 2 = 3 * t ^ 2 + s * s := by ring
      rw [e]; exact this.add_mul_left_left s
    have hB : IsCoprime (s ^ 2 + 3 * t ^ 2) 2 := by
      obtain ⟨k, hk⟩ := hpar
      refine ⟨1, -(2 * k ^ 2 + 2 * k - 2 * k * t - t + 2 * t ^ 2), ?_⟩
      have : s = 2 * k + 1 - t := by omega
      rw [this]; ring
    obtain ⟨A, B, hAB⟩ := hA.mul_right hB
    refine ⟨A * ρ' + B, B, ?_⟩
    have : ((A * (s ^ 2 + 3 * t ^ 2) + B * (s * 2) : ℤ) : 𝓞 K3) = 1 := by rw [hAB]; simp
    push_cast at this
    rw [← this, hρ, hρ']
    linear_combination (-(A : 𝓞 K3) * (t : 𝓞 K3) ^ 2) * r3_sq
  obtain ⟨γ0, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  -- ρ = ± ω ^ k * γ0 ^ 3
  have hunit : ∃ k ∈ ({0, 1, 2} : Finset ℕ), ∃ γ1 : 𝓞 K3, ρ = ω ^ k * γ1 ^ 3 := by
    have hm := Units.mem hζ3 u0
    have e : ((IsPrimitiveRoot.isUnit (hζ3.toInteger_isPrimitiveRoot) (by decide)).unit :
      𝓞 K3) = ω := rfl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> subst h
    · exact ⟨0, by simp, γ0, by rw [← hu0]; simp⟩
    · exact ⟨0, by simp, -γ0, by rw [← hu0]; simp; ring⟩
    · exact ⟨1, by simp, γ0, by rw [← hu0]; simp [e]; ring⟩
    · exact ⟨1, by simp, -γ0, by rw [← hu0]; simp [e]; ring⟩
    · exact ⟨2, by simp, γ0, by rw [← hu0]; simp [e]; ring⟩
    · exact ⟨2, by simp, -γ0, by rw [← hu0]; simp [e]; ring⟩
  obtain ⟨k, hk, γ1, hγ1⟩ := hunit
  -- normalise γ1 to have even ω-coordinate
  obtain ⟨c, d, hcd⟩ := exists_coord γ1
  have hnorm : ∃ u v : ℤ, γ1 ^ 3 = (u + v * r3) ^ 3 := by
    rcases Int.even_or_odd d with ⟨v, hv⟩ | hd
    · exact ⟨c - v, v, by rw [hcd, hv]; push_cast; ring⟩
    · rcases Int.even_or_odd c with ⟨w, hw⟩ | hco
      · -- ω^2 γ1 = (d - c) + (-c) ω, and -c is even
        refine ⟨d - c + w, -w, ?_⟩
        have : γ1 ^ 3 = (ω ^ 2 * γ1) ^ 3 := by
          rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ω_cube]; ring
        rw [this, hcd, hw]
        push_cast
        have e2 : ω ^ 2 * ((c : 𝓞 K3) + d * ω) = (d - c) + (-c) * ω := by
          linear_combination (c : 𝓞 K3) * ω_sq + (d : 𝓞 K3) * ω_cube
        rw [hw] at e2; push_cast at e2
        rw [e2]; ring
      · -- ω γ1 = -d + (c - d) ω, and c - d is even
        obtain ⟨w, hw⟩ : Even (c - d) := by
          rcases hco with ⟨i, hi⟩; rcases hd with ⟨j, hj⟩; exact ⟨i - j, by omega⟩
        refine ⟨-d - w, w, ?_⟩
        have : γ1 ^ 3 = (ω * γ1) ^ 3 := by rw [mul_pow, ω_cube, one_mul]
        rw [this, hcd]
        have e1 : ω * ((c : 𝓞 K3) + d * ω) = -d + ((c - d : ℤ) : 𝓞 K3) * ω := by
          push_cast; linear_combination (d : 𝓞 K3) * ω_sq
        rw [e1, hw]; push_cast; ring
  obtain ⟨u, v, huv⟩ := hnorm
  rw [huv] at hγ1
  set P := u ^ 3 - 9 * u * v ^ 2 with hP
  set Q := 3 * u ^ 2 * v - 3 * v ^ 3 with hQ
  have hcube : ((u : 𝓞 K3) + v * r3) ^ 3 = P + Q * r3 := by
    rw [hP, hQ]; push_cast
    linear_combination (3 * (u : 𝓞 K3) * v ^ 2 + (v : 𝓞 K3) ^ 3 * r3) * r3_sq
  rw [hcube] at hγ1
  -- compare coordinates in each case
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · refine ⟨u, v, ?_⟩
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((P + Q : ℤ) : 𝓞 K3) + ((2 * Q : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1
    have := coord_eq h0
    constructor <;> omega
  · exfalso
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((-2 * Q : ℤ) : 𝓞 K3) + ((P - Q : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1 + 2 * (Q : 𝓞 K3) * ω_sq
    have := coord_eq h0
    obtain ⟨k, hk⟩ := hpar
    omega
  · exfalso
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((Q - P : ℤ) : 𝓞 K3) + ((-(P + Q) : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1 + ((P : 𝓞 K3) + Q) * ω_sq + 2 * (Q : 𝓞 K3) * ω_cube
    have := coord_eq h0
    obtain ⟨k, hk⟩ := hpar
    omega

/-- If `u ^ 3 - 9 u v ^ 2 + 3 u ^ 2 v - 3 v ^ 3` is odd then `u + v` is odd. -/
lemma odd_add_of_odd_PQ {u v : ℤ}
    (h : Odd (u ^ 3 - 9 * u * v ^ 2 + (3 * u ^ 2 * v - 3 * v ^ 3))) : Odd (u + v) := by
  rcases Int.even_or_odd (u + v) with ⟨m, hm⟩ | ho
  · exfalso
    have hu : u = 2 * m - v := by omega
    rw [← Int.not_even_iff_odd] at h
    apply h
    exact ⟨4 * m ^ 3 - 12 * m * v ^ 2 + 4 * v ^ 3, by rw [hu]; ring⟩
  · exact ho

lemma isCoprime_two_of_odd {n : ℤ} (h : Odd n) : IsCoprime n 2 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨1, -k, by ring⟩

lemma cube_left {a b c : ℤ} (h : IsCoprime a b) (habc : a * b = c ^ 3) : ∃ d, a = d ^ 3 :=
  Int.eq_pow_of_mul_eq_pow_odd_left h (by decide) habc

lemma natAbs_le_of_mul {a b : ℤ} (hb : b ≠ 0) : a.natAbs ≤ (a * b).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)

theorem euler_aux (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → x ^ 3 + y ^ 3 = 2 * z ^ 3 → x ≠ y →
    z ≠ 0 → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h hxy hz
  have ih' : ∀ a b c : ℤ, a ^ 3 + b ^ 3 = 2 * c ^ 3 → a ≠ b → c ≠ 0 →
      c.natAbs < z.natAbs → False :=
    fun a b c h1 h2 h3 h4 => ih _ (hn ▸ h4) a b c rfl h1 h2 h3
  clear ih hn
  -- Step A: x and y coprime
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpz : (p : ℤ) ∣ z := by
      have h3 : (p : ℤ) ^ 3 ∣ 2 * z ^ 3 := ⟨x1 ^ 3 + y1 ^ 3, by rw [← h]; ring⟩
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpp.dvd_or_dvd (dvd_trans (dvd_pow_self _ (by norm_num)) h3) with h2 | h2
      · -- p ∣ 2, so p = 2
        have hp2 : p = 2 := by
          have : p ∣ 2 := by exact_mod_cast h2
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        subst hp2
        obtain ⟨k, hk⟩ := h3
        push_cast at hk ⊢
        have : (2 : ℤ) ∣ z ^ 3 := ⟨2 * k, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      · exact hpp.dvd_of_dvd_pow h2
    obtain ⟨z1, rfl⟩ := hpz
    have h1 : x1 ^ 3 + y1 ^ 3 = 2 * z1 ^ 3 := by
      have hp3 : (p : ℤ) ^ 3 ≠ 0 := pow_ne_zero _ hp0
      apply mul_left_cancel₀ hp3
      linear_combination h
    apply ih' x1 y1 z1 h1 (fun e => hxy (by rw [e])) (fun e => hz (by rw [e, mul_zero]))
    have hz1 : z1.natAbs ≠ 0 := by
      intro h0; apply hz; simp [Int.natAbs_eq_zero.mp h0]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_left (Nat.pos_of_ne_zero hz1) hp.one_lt
  -- Step B: x, y odd; write x = s + t, y = s - t
  have hxy_even : Even (x + y) := by
    have h2 : Even (x ^ 3 + y ^ 3) := ⟨z ^ 3, by rw [h]; ring⟩
    rw [Int.even_add, Int.even_pow' (by norm_num), Int.even_pow' (by norm_num)] at h2
    rw [Int.even_add]; exact h2
  obtain ⟨s, hs⟩ := hxy_even
  have hxodd : Odd x := by
    rcases Int.even_or_odd x with hx | hx
    · exfalso
      have hy : Even y := by
        obtain ⟨r, hr⟩ := hx
        exact ⟨s - r, by omega⟩
      have h2 := Int.isCoprime_iff_gcd_eq_one.mp hcop
      have : (2 : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hx.two_dvd hy.two_dvd
      rw [h2] at this; norm_num at this
    · exact hx
  set t := x - s with ht
  have hx' : x = s + t := by omega
  have hy' : y = s - t := by omega
  have hpar : Odd (s + t) := by rw [← hx']; exact hxodd
  have ht0 : t ≠ 0 := by intro h0; apply hxy; omega
  have heq : s * (s ^ 2 + 3 * t ^ 2) = z ^ 3 := by
    have : (s + t) ^ 3 + (s - t) ^ 3 = 2 * z ^ 3 := by rw [← hx', ← hy']; exact h
    linarith [this]
  have hs0 : s ≠ 0 := by
    intro h0; apply hz; rw [h0, zero_mul] at heq; exact pow_eq_zero_iff (by norm_num) |>.mp heq.symm
  have hst : IsCoprime s t := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b, a - b, by rw [← hab, hx', hy']; ring⟩
  have hM3 : 3 ≤ (s ^ 2 + 3 * t ^ 2).natAbs := by
    have : 0 < t ^ 2 := by positivity
    have : 3 ≤ s ^ 2 + 3 * t ^ 2 := by nlinarith [sq_nonneg s]
    omega
  by_cases h3s : (3 : ℤ) ∣ s
  · -- Case 2: 3 ∣ s
    obtain ⟨s', rfl⟩ := h3s
    have h3t : IsCoprime t 3 := by
      rw [isCoprime_comm, Prime.coprime_iff_not_dvd Int.prime_three]
      intro h3; exact Int.prime_three.not_isUnit (hst.isUnit_of_dvd' (dvd_mul_right 3 s') h3)
    have hs't : IsCoprime s' t := hst.of_mul_left_right
    have h3z : (3 : ℤ) ∣ z := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 3)
      exact ⟨s' * (9 * s' ^ 2 + 3 * t ^ 2), by rw [← heq]; ring⟩
    obtain ⟨w, rfl⟩ := h3z
    set M := t ^ 2 + 3 * s' ^ 2 with hM
    have hw : s' * M = 3 * w ^ 3 := by
      have : 27 * (s' * M) = 27 * (3 * w ^ 3) := by rw [hM]; linear_combination 3 * heq
      linarith
    have hM3' : ¬ (3 : ℤ) ∣ M := by
      intro h3
      have : (3 : ℤ) ∣ t ^ 2 := by
        have := dvd_sub h3 (dvd_mul_right 3 (s' ^ 2)); rwa [hM, add_sub_cancel_right] at this
      have := Int.prime_three.dvd_of_dvd_pow this
      exact Int.prime_three.not_isUnit (h3t.isUnit_of_dvd' this (dvd_refl 3))
    have h3s' : (3 : ℤ) ∣ s' := by
      rcases Int.prime_three.dvd_or_dvd (⟨w ^ 3, hw⟩ : (3 : ℤ) ∣ s' * M) with h | h
      · exact h
      · exact absurd h hM3'
    obtain ⟨s'', rfl⟩ := h3s'
    have hw' : s'' * M = w ^ 3 := by linarith [hw]
    have hs''M : IsCoprime s'' M := by
      have : IsCoprime s'' t := hs't.of_mul_left_right
      have h1 : IsCoprime s'' (t ^ 2) := this.pow_right
      have e : M = t ^ 2 + s'' * (27 * s'') := by rw [hM]; ring
      rw [e]; exact h1.add_mul_left_right _
    obtain ⟨c, hc⟩ := cube_left hs''M hw'
    obtain ⟨b, hb⟩ := cube_left hs''M.symm (by rw [mul_comm]; exact hw')
    have hL1 : IsCoprime t (3 * (3 * s'')) := h3t.mul_right hs't.symm
    have hL2 : Odd (t + 3 * s'') := by
      have : t + 3 * s'' = 3 * (3 * s'') + t - 2 * (3 * s'') := by ring
      rw [this]
      obtain ⟨k, hk⟩ := hpar
      exact ⟨k - 3 * s'', by omega⟩
    obtain ⟨u, v, hu, hv⟩ := lemma_L hL1 hL2 (by have := hb; rw [hM] at this; exact this)
    have hvc : v * ((u - v) * (u + v)) = c ^ 3 := by
      rw [← hc]
      have : 3 * (v * ((u - v) * (u + v))) = 3 * s'' := by linear_combination -hv
      omega
    have huv : IsCoprime u v := by
      have h1 : IsCoprime t (3 * s'') := hs't.symm
      rw [hu, hv] at h1
      have e1 : u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) := by ring
      have e2 : 3 * u ^ 2 * v - 3 * v ^ 3 = v * (3 * u ^ 2 - 3 * v ^ 2) := by ring
      rw [e1, e2] at h1
      exact h1.of_mul_left_left.of_mul_right_left
    have hodd : Odd (u + v) := by
      have h1 := hL2
      rw [hu, hv] at h1
      exact odd_add_of_odd_PQ h1
    have hvm : IsCoprime v (u - v) := by
      have e : u - v = u + v * (-1) := by ring
      rw [e]; exact huv.symm.add_mul_left_right _
    have hvp : IsCoprime v (u + v) := by
      have e : u + v = u + v * 1 := by ring
      rw [e]; exact huv.symm.add_mul_left_right _
    have hmp : IsCoprime (u - v) (u + v) := by
      have h2 : IsCoprime (u - v) 2 := isCoprime_two_of_odd (by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - v, by omega⟩)
      have h2v : IsCoprime (u - v) (2 * v) := h2.mul_right hvm.symm
      have e : u + v = 2 * v + (u - v) * 1 := by ring
      rw [e]; exact h2v.add_mul_left_right _
    obtain ⟨γ, hγ⟩ := cube_left (hvm.mul_right hvp) hvc
    obtain ⟨α, hα⟩ := cube_left (hmp.mul_right hvm.symm) (by rw [← hvc]; ring)
    obtain ⟨β, hβ⟩ := cube_left (hmp.symm.mul_right hvp.symm) (by rw [← hvc]; ring)
    have hv0 : v ≠ 0 := by
      intro h0; apply hs0; rw [h0] at hv; linarith [hv]
    have hu0 : u ≠ 0 := by
      intro h0; apply ht0; rw [hu, h0]; ring
    have hγ0 : γ ≠ 0 := by rintro rfl; apply hv0; rw [hγ]; ring
    apply ih' β (-α) γ (by linear_combination -hβ + hα + 2 * hγ) ?_ hγ0 ?_
    · intro e
      apply hu0
      have : β ^ 3 = -(α ^ 3) := by rw [e]; ring
      linarith [hα, hβ, this]
    · -- |γ| ≤ |c| ≤ |w| < 3 |w| = |z|
      have hc0 : c ≠ 0 := by
        rintro rfl; apply hs0; rw [hc]; ring
      have hγc : γ.natAbs ^ 3 ≤ c.natAbs ^ 3 := by
        rw [← Int.natAbs_pow, ← Int.natAbs_pow, ← hγ, ← hvc]
        have hm : (u - v) * (u + v) ≠ 0 := by
          intro h0; apply hc0; have := hvc; rw [h0, mul_zero] at this
          exact pow_eq_zero_iff (by norm_num) |>.mp this.symm
        exact natAbs_le_of_mul hm
      have hγc' : γ.natAbs ≤ c.natAbs :=
        (Nat.pow_le_pow_iff_left (by norm_num)).mp hγc
      have hb0 : b ≠ 0 := by
        rintro rfl; have : M = 0 := by rw [hb]; ring
        rw [hM] at this; nlinarith [sq_pos_of_ne_zero ht0, sq_nonneg s'']
      have hwcb : w ^ 3 = (c * b) ^ 3 := by rw [mul_pow, ← hc, ← hb, hw']
      have hw : w.natAbs = c.natAbs * b.natAbs := by
        rw [← Int.natAbs_mul]
        have := congrArg Int.natAbs hwcb
        rw [Int.natAbs_pow, Int.natAbs_pow] at this
        exact Nat.pow_left_injective (by norm_num) this
      have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
      rw [Int.natAbs_mul]
      norm_num
      nlinarith [Int.natAbs_pos.mpr hc0]
  · -- Case 1: 3 ∤ s
    have h3 : IsCoprime s 3 := by
      rw [isCoprime_comm, Prime.coprime_iff_not_dvd Int.prime_three]; exact h3s
    have hL1 : IsCoprime s (3 * t) := h3.mul_right hst
    have hsM : IsCoprime s (s ^ 2 + 3 * t ^ 2) := by
      have : IsCoprime s (3 * t ^ 2) := h3.mul_right hst.pow_right
      have e : s ^ 2 + 3 * t ^ 2 = 3 * t ^ 2 + s * s := by ring
      rw [e]; exact this.add_mul_left_right _
    obtain ⟨a, ha⟩ := cube_left hsM heq
    obtain ⟨b, hb⟩ := cube_left hsM.symm (by rw [mul_comm]; exact heq)
    obtain ⟨u, v, hu, hv⟩ := lemma_L hL1 hpar hb
    have huv : IsCoprime u v := by
      have h1 := hst
      rw [hu, hv] at h1
      have e1 : u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) := by ring
      have e2 : 3 * u ^ 2 * v - 3 * v ^ 3 = v * (3 * u ^ 2 - 3 * v ^ 2) := by ring
      rw [e1, e2] at h1
      exact h1.of_mul_left_left.of_mul_right_left
    have hu3 : IsCoprime u 3 := by
      have h1 := h3
      rw [hu, show u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) by ring] at h1
      exact h1.of_mul_left_left
    have hodd : Odd (u + v) := by
      apply odd_add_of_odd_PQ; rw [← hu, ← hv]; exact hpar
    have hsfac : s = u * ((u - 3 * v) * (u + 3 * v)) := by rw [hu]; ring
    have hu3v : IsCoprime u (3 * v) := hu3.mul_right huv
    have hum : IsCoprime u (u - 3 * v) := by
      have e : u - 3 * v = -(3 * v) + u * 1 := by ring
      rw [e]; exact hu3v.neg_right.add_mul_left_right _
    have hup : IsCoprime u (u + 3 * v) := by
      have e : u + 3 * v = 3 * v + u * 1 := by ring
      rw [e]; exact hu3v.add_mul_left_right _
    have hmp : IsCoprime (u - 3 * v) (u + 3 * v) := by
      have h2 : IsCoprime (u - 3 * v) 2 := isCoprime_two_of_odd (by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - 2 * v, by omega⟩)
      have h3' : IsCoprime (u - 3 * v) 3 := by
        have e : u - 3 * v = u + 3 * (-v) := by ring
        rw [e]; exact (hu3.symm.add_mul_left_right _).symm
      have hv' : IsCoprime (u - 3 * v) v := by
        have e : u - 3 * v = u + v * (-3) := by ring
        rw [e]; exact (huv.symm.add_mul_left_right _).symm
      have h6 : IsCoprime (u - 3 * v) (6 * v) := by
        have := (h2.mul_right h3').mul_right hv'
        convert this using 2; ring
      have e : u + 3 * v = 6 * v + (u - 3 * v) * 1 := by ring
      rw [e]; exact h6.add_mul_left_right _
    rw [hsfac] at ha
    obtain ⟨α, hα⟩ := cube_left (hum.mul_right hup) ha
    obtain ⟨β, hβ⟩ := cube_left (hmp.mul_right hum.symm) (by rw [← ha]; ring)
    obtain ⟨γ, hγ⟩ := cube_left (hmp.symm.mul_right hup.symm) (by rw [← ha]; ring)
    have hu0 : u ≠ 0 := by intro h0; apply hs0; rw [hsfac, h0, zero_mul]
    have hv0 : v ≠ 0 := by intro h0; apply ht0; rw [hv, h0]; ring
    have hα0 : α ≠ 0 := by rintro rfl; apply hu0; rw [hα]; ring
    apply ih' β γ α (by linear_combination -hβ - hγ + 2 * hα) ?_ hα0 ?_
    · intro e; apply hv0
      have : β ^ 3 = γ ^ 3 := by rw [e]
      linarith [hβ, hγ, this]
    · -- |α|^3 = |u| ≤ |s| < |z|^3
      have hm : (u - 3 * v) * (u + 3 * v) ≠ 0 := by
        intro h0; apply hs0; rw [hsfac, h0, mul_zero]
      have h1 : α.natAbs ^ 3 ≤ s.natAbs := by
        rw [← Int.natAbs_pow, ← hα, hsfac]; exact natAbs_le_of_mul hm
      have h2 : z.natAbs ^ 3 = s.natAbs * (s ^ 2 + 3 * t ^ 2).natAbs := by
        rw [← Int.natAbs_pow, ← heq, Int.natAbs_mul]
      have hs1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs0
      have h3' : α.natAbs ^ 3 < z.natAbs ^ 3 := by rw [h2]; nlinarith
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h3'

/-- Euler: `x ^ 3 + y ^ 3 = 2 z ^ 3` forces `x = y` or `z = 0`. -/
theorem euler_cubes (x y z : ℤ) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) : x = y ∨ z = 0 := by
  by_contra hc
  push_neg at hc
  exact euler_aux _ x y z rfl h hc.1 hc.2

end EulerCubes

/-- Clearing the denominators in the map from Y² = X³ + 1 to three
cubes in arithmetic progression forces the positive coordinate X to be two. -/
private theorem sextic_plus_cube {u d N : ℕ} (hu : 0<u) (hd : 0<d) (hn : 0<N) (eq : N^2=d^3+u^6) : d=2*u^2 := by
  have e : (N:ℤ)^2=(d:ℤ)^3+(u:ℤ)^6 := by exact_mod_cast eq
  let L : ℤ := 9*(u:ℤ)^3*(d:ℤ)^3
  let M : ℤ := (N:ℤ)*((d:ℤ)^3-8*(u:ℤ)^6)
  let S : ℤ := 3*(u:ℤ)*d*((d:ℤ)^3+4*(u:ℤ)^6)
  have ap : (L+M)^3+(L-M)^3=2*S^3 := by
    dsimp [L,M,S]
    linear_combination 54*(u:ℤ)^3*(d:ℤ)^3*((d:ℤ)^3-8*(u:ℤ)^6)^2*e
  have sn : S ≠ 0 := by dsimp [S]; positivity
  have same := (EulerCubes.euler_cubes _ _ _ ap).resolve_right sn
  have zm : M=0 := by omega
  have nz : (N:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have pow := (mul_eq_zero.mp zm).resolve_left nz
  have de : (d:ℤ)^3=(2*(u:ℤ)^2)^3 := by linear_combination pow
  exact (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by exact_mod_cast de)

/-- Splitting the two factors of P²-W² selects a square factor, since
their product is three times a square and the factors are coprime. -/
private theorem square_factor_of_three {f d H : ℕ} (co : f.Coprime d) (eq : f*d=3*H^2) :
    IsSquare f ∨ IsSquare d := by
  have extract {a b : ℕ} (cp : a.Coprime b) (eq : a*b=3*H^2) (h : 3 ∣ b) : IsSquare a := by
    obtain ⟨v,rfl⟩ := h
    have e : a*v=H^2 := by nlinarith only [eq]
    obtain ⟨u,eu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (cp.of_dvd_right (dvd_mul_left v 3))) e
    exact ⟨u,by simpa only [sq] using eu⟩
  rcases Nat.prime_three.dvd_mul.mp (eq ▸ dvd_mul_right 3 (H^2) : 3 ∣ f*d) with h|h
  · exact Or.inr (extract co.symm (by simpa only [mul_comm d f] using eq) h)
  · exact Or.inl (extract co eq h)

private theorem positive_square_of_abs_cubic_factor {A B : ℕ} (ha : Odd A) (hb : Even B)
    (hs : IsSquare (((A:ℤ)^2-3*(B:ℤ)^2).natAbs)) : ∃ w : ℕ, 0<w ∧ (A:ℤ)^2-3*(B:ℤ)^2=(w:ℤ)^2 := by
  obtain ⟨w,eq⟩ := hs
  have s := congrArg (fun n : ℕ => (n:ℤ)) eq
  change (((A:ℤ)^2-3*(B:ℤ)^2).natAbs:ℤ)=((w*w:ℕ):ℤ) at s
  rw [Int.natCast_natAbs,Nat.cast_mul,← sq] at s
  have alt : (A:ℤ)^2-3*(B:ℤ)^2=(w:ℤ)^2 ∨ (A:ℤ)^2-3*(B:ℤ)^2= -(w:ℤ)^2 := by
    rcases le_total 0 ((A:ℤ)^2-3*(B:ℤ)^2) with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans s)
    · exact Or.inr (by rw [abs_of_nonpos h] at s; linarith only [s])
  have az : (A:ZMod 4)^2=1 := by
    obtain ⟨v,h⟩ := ha
    rw [h]; push_cast
    exact (show ∀ t : ZMod 4, (2*t+1)^2=1 by decide) _
  have bz : (B:ZMod 4)^2=0 := by
    obtain ⟨v,h⟩ := hb
    rw [h]; push_cast
    exact (show ∀ t : ZMod 4, (t+t)^2=0 by decide) _
  rcases alt with plus|minus
  · have wp : 0<w := by
      by_contra! le
      have e := congrArg (fun x : ℤ => (x:ZMod 4)) plus
      push_cast at e
      rw [az,bz,show w=0 by omega] at e
      norm_num at e
      exact (by decide : (1:ZMod 4) ≠ 0) e
    exact ⟨w,wp,plus⟩
  · have e := congrArg (fun x : ℤ => (x:ZMod 4)) minus
    push_cast at e
    rw [az,bz] at e
    exact ((show ∀ t : ZMod 4, (1:ZMod 4)-3*0 ≠ -t^2 by decide) _ e).elim

/-- The odd coordinate of a cubed primitive Gaussian direction has a
nonsquare factor. A square would give two primitive leg pairs on the same
prime-power circle with even legs B and 2B. -/
theorem cubic_real_factor_nonsquare {p k A B : ℕ} (hp : p.Prime) (op : p ≠ 2) (hk : 0<k)
    (ha : Odd A) (hb : Even B) (pos : 0<B) (co : A.gcd B=1) (tri : A^2+B^2=(p^k)^2) :
    ¬IsSquare (((A:ℤ)^2-3*(B:ℤ)^2).natAbs) := by
    intro hs
    obtain ⟨w,wp,plus⟩ := positive_square_of_abs_cubic_factor ha hb hs
    have tri' : (2*B)^2+w^2=(p^k)^2 := by
      zify at tri ⊢
      nlinarith only [tri,plus]
    have pb := prime_circle_unit hp hk (co := (Nat.gcd_comm B A).trans co) (by simpa only [add_comm] using tri)
    have p2b : ¬p ∣ 2*B := by simpa only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,not_or] using And.intro op pb
    have ap : 0<A := by obtain ⟨j,h⟩ := ha; omega
    rcases prime_power_leg_pair_unique hp op p2b pb (by omega) wp pos ap tri' (by simpa only [add_comm] using tri) with h|h
    · omega
    · obtain ⟨j,hj⟩ := ha; omega

/-- At primes congruent to two modulo three a nonzero square cannot be
minus three times a nonzero square. -/
private theorem inert_three_form {p : ℕ} (hp : p.Prime) (op : p ≠ 2) (h3 : p%3=2)
    (W H : ZMod p) (hu : H ≠ 0) : W^2+3*H^2 ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro eq
  have two : (2:ZMod p) ≠ 0 := fun e => op ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)))
  have three : (3:ZMod p) ≠ 0 := by
    intro e
    have same := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
    omega
  let t := (W-H)/(2*H)
  have quad : t^2+t+1=0 := by
    dsimp [t]
    field_simp [two,hu]
    linear_combination eq
  have cube : t^3=1 := by linear_combination (t-1)*quad
  have sz : t^2=t := calc
    t^2 = t^(3*(p/3)+2) := by rw [pow_add,pow_mul,cube,one_pow,one_mul]
    _ = t^p := congrArg (fun k : ℕ => t^k) (by omega)
    _ = t := ZMod.pow_card t
  have split : t*(t-1)=0 := by linear_combination sz
  rcases mul_eq_zero.mp split with h|h
  · simp [h] at cube
  · have h1 : t=1 := sub_eq_zero.mp h
    rw [h1] at quad
    exact three (by linear_combination quad)

/-- The even coordinate of the cube has a nonsquare factor after
removing the three in B = 3H, for every inert prime p. -/
theorem cubic_imag_factor_nonsquare_of_inert {p k A H : ℕ} (hp : p.Prime) (op : p ≠ 2) (h3 : p%3=2) (hk : 0<k)
    (ha : Odd A) (hh : Even H) (co : A.gcd (3*H)=1) (tri : A^2+(3*H)^2=(p^k)^2) :
    ¬IsSquare (((A:ℤ)^2-3*(H:ℤ)^2).natAbs) := by
  intro hs
  obtain ⟨w,_,plus⟩ := positive_square_of_abs_cubic_factor ha hh hs
  have ph := prime_circle_unit hp hk (co := (Nat.gcd_comm (3*H) A).trans co) (by simpa only [add_comm] using tri)
  have unit : ¬p ∣ 2*H := by
    intro d
    rcases hp.dvd_mul.mp d with d|d
    · exact op ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
    · exact ph (dvd_mul_of_dvd_right d 3)
  have n : (w:ℤ)^2+3*((2*H:ℕ):ℤ)^2=((p:ℤ)^k)^2 := by
    zify at tri
    push_cast
    linear_combination tri-plus
  have e := congrArg (fun x : ℤ => (x:ZMod p)) n
  push_cast at e
  rw [ZMod.natCast_self,zero_pow hk.ne'] at e
  apply inert_three_form hp op h3 (w:ZMod p) ((2*H:ℕ):ZMod p) (fun h => unit ((ZMod.natCast_eq_zero_iff _ _).mp h))
  simpa using e

/-- On the circle of radius p² the imaginary cubic factor is a nonsquare
for every odd prime other than three. -/
theorem cubic_imag_factor_nonsquare {p A H : ℕ} (hp : p.Prime) (op : p ≠ 2) (p3 : p ≠ 3)
    (ha : Odd A) (hh : Even H) (hH : 0<H) (co : A.gcd (3*H)=1) (tri : A^2+(3*H)^2=(p^2)^2) :
    ¬IsSquare (((A:ℤ)^2-3*(H:ℤ)^2).natAbs) := by
  intro hs
  obtain ⟨w,wp,plus⟩ := positive_square_of_abs_cubic_factor ha hh hs
  have norm : w^2+12*H^2=(p^2)^2 := by
    zify at tri ⊢
    linear_combination tri-plus
  have pw : ¬p ∣ w := by
    intro dw
    have D := (Nat.dvd_add_right (dvd_pow dw two_ne_zero)).mp
      (norm ▸ (dvd_pow_self p two_ne_zero).trans (dvd_pow_self _ two_ne_zero) : p ∣ w^2+12*H^2)
    rcases hp.dvd_mul.mp D with d|d
    · have ns : Nat.Coprime p 12 := by
        rw [show 12=2^2*3 by decide,Nat.coprime_mul_iff_right]
        exact ⟨((Nat.coprime_primes hp Nat.prime_two).mpr op).pow_right 2,(Nat.coprime_primes hp Nat.prime_three).mpr p3⟩
      exact (hp.coprime_iff_not_dvd.mp ns) d
    · have ph := prime_circle_unit hp (by decide : 0<2) (co := (Nat.gcd_comm (3*H) A).trans co) (by simpa only [add_comm] using tri)
      exact ph (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow d) 3)
  have lt : w<p^2 := (Nat.pow_lt_pow_iff_left two_ne_zero).mp (by nlinarith only [norm,sq_pos_of_pos hH])
  have po : (p^2)%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two op).pow
  have wo : w%2=1 := by
    by_contra e
    have we : 2 ∣ w := by omega
    have div := dvd_add (dvd_pow we two_ne_zero) (dvd_mul_of_dvd_left (by decide : 2 ∣ 12) (H^2))
    rw [norm] at div
    exact (show ¬2 ∣ p^2 by omega) (Nat.prime_two.dvd_of_dvd_pow div)
  let d := (p^2-w)/2
  let f := d+w
  have sum : f+d=p^2 := by dsimp [f,d]; omega
  have fd : f*d=3*H^2 := by
    rw [← sum] at norm
    dsimp [f] at norm ⊢
    nlinarith only [norm]
  have pos : 0<f ∧ 0<d := by
    have := Nat.mul_pos (by decide : 0<3) (sq_pos_of_pos hH)
    rw [← fd] at this
    exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at this),Nat.pos_of_ne_zero (fun e => by simp [e] at this)⟩
  have cp : f.Coprime d := by
    have l := Nat.gcd_dvd_left f d
    have r := Nat.gcd_dvd_right f d
    have dw : f.gcd d ∣ w := (Nat.dvd_add_right r).mp l
    exact Nat.dvd_one.mp (((hp.coprime_iff_not_dvd.mpr pw).pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd (sum ▸ dvd_add l r) dw : f.gcd d ∣ 1)
  have cubic : (p*A)^2=f^3+d^3 := by
    calc
      (p*A)^2 = (f+d)*((p^2)^2-9*H^2) := by
        rw [sum,mul_pow,← tri,show (3*H)^2=9*H^2 by ring,Nat.add_sub_cancel]
      _ = f^3+d^3 := by
        have h : (p^2)^2-9*H^2+9*H^2=(p^2)^2 := Nat.sub_add_cancel (by nlinarith only [tri,sq_nonneg A])
        rw [← sum] at h ⊢
        nlinarith only [congrArg (fun v : ℕ => (f+d)*v) h,congrArg (fun v : ℕ => 3*(f+d)*v) fd]
  have absurdSquare {a b : ℕ} (pa : 0<a) (pb : 0<b) (s : a+b=p^2) (n : (p*A)^2=a^3+b^3) (hsq : IsSquare a) : False := by
    obtain ⟨u,eu⟩ := hsq
    have aeq : a=u^2 := by simpa only [sq] using eu
    have up : 0<u := by by_contra! e; simp [show u=0 by omega] at aeq; omega
    have ap : 0<A := by obtain ⟨j,hj⟩ := ha; omega
    have b2 := sextic_plus_cube up pb (Nat.mul_pos hp.pos ap) (by rw [n,aeq]; ring)
    have dd : 3 ∣ p^2 := ⟨a,by rw [← s,b2,← aeq]; ring⟩
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow dd)).symm
  rcases square_factor_of_three cp fd with h|h
  · exact absurdSquare pos.1 pos.2 sum cubic h
  · exact absurdSquare pos.2 pos.1 (by omega) (by simpa only [add_comm] using cubic) h

-- Global quartic descent for the quintic leg factors.
private theorem quartic_five_split {u v h : ℕ} (co : u.Coprime v)
    (prod : u*v=5*h^2) :
    (∃ w z : ℕ, u=w^2 ∧ v=5*z^2) ∨ (∃ w z : ℕ, v=w^2 ∧ u=5*z^2) := by
  have split {x y : ℕ} (cp : x.Coprime y) (e : x*y=5*h^2) (hy : 5 ∣ y) :
      ∃ w z : ℕ, x=w^2 ∧ y=5*z^2 := by
    obtain ⟨b,rfl⟩ := hy
    have e' : x*b=h^2 := by nlinarith only [e]
    have cp' := cp.of_dvd_right (dvd_mul_left b 5)
    obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp') e'
    obtain ⟨z,hz⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp'.symm)
      (show b*x=h^2 by rw [mul_comm,e'])
    exact ⟨w,z,hw,by rw [hz]⟩
  rcases (by decide : Nat.Prime 5).dvd_mul.mp (prod ▸ dvd_mul_right 5 (h^2) : 5 ∣ u*v) with hu|hv
  · exact Or.inr (split co.symm ((mul_comm _ _).trans prod) hu)
  · exact Or.inl (split co prod hv)

private theorem quartic_five_signed_split {u v h : ℤ} (co : u.natAbs.Coprime v.natAbs)
    (prod : u*v=5*h^2) (hn : h ≠ 0) (res : (u:ZMod 4)+v=1 ∨ 0<u+v) :
    (∃ w z : ℤ, u=w^2 ∧ v=5*z^2) ∨ (∃ w z : ℤ, v=w^2 ∧ u=5*z^2) := by
  have e := congrArg Int.natAbs prod
  simp only [Int.natAbs_mul,Int.natAbs_pow] at e
  have pos : 0<u*v := by rw [prod]; positivity
  have lift {x y : ℤ} (xy : 0<x*y) (r : (x:ZMod 4)+y=1 ∨ 0<x+y) {w z : ℕ}
      (hx : x.natAbs=w^2) (hy : y.natAbs=5*z^2) : ∃ W Z : ℤ, x=W^2 ∧ y=5*Z^2 := by
    have ex : |x|=(w:ℤ)^2 := by
      have e := congrArg (fun k : ℕ => (k:ℤ)) hx
      simpa only [Int.natCast_natAbs,Nat.cast_pow] using e
    have ey : |y|=5*(z:ℤ)^2 := by
      have e := congrArg (fun k : ℕ => (k:ℤ)) hy
      simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using e
    rcases mul_pos_iff.mp xy with ⟨xp,yp⟩|⟨xn,yn⟩
    · exact ⟨w,z,by simpa [abs_of_pos xp] using ex,by simpa [abs_of_pos yp] using ey⟩
    · rw [abs_of_neg xn] at ex
      rw [abs_of_neg yn] at ey
      have ez := congrArg (fun k : ℤ => (k:ZMod 4))
        (show x+y= -(w:ℤ)^2-5*(z:ℤ)^2 by linarith only [ex,ey])
      push_cast at ez
      rcases r with r|r
      · rw [r] at ez
        exact ((show ∀ i j : ZMod 4, 1 ≠ -i^2-5*j^2 by decide) _ _ ez).elim
      · omega
  rcases quartic_five_split co e with ⟨w,z,hw,hz⟩|⟨w,z,hw,hz⟩
  · exact Or.inl (lift pos res hw hz)
  · exact Or.inr (lift (by simpa [mul_comm] using pos) (by simpa [add_comm] using res) hw hz)

private theorem quartic_local {a c n d : ℤ} (hd : d=1 ∨ d=5)
    (co : a.natAbs.Coprime c.natAbs) (eq : n^2=a^4-10*d*a^2*c^2+5*d^2*c^4) :
    Even c ∧ Odd a ∧ ¬(5:ℤ) ∣ a := by
  have miss {p : ℕ} (hp : p.Prime) (ha : (p:ℤ) ∣ a) (hc : (p:ℤ) ∣ c) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natAbs_dvd_natAbs.mpr ha,
      Int.natAbs_dvd_natAbs.mpr hc⟩) co
  have ev : Even c := by
    rcases Int.even_or_odd c with h|⟨j,hj⟩
    · exact h
    exfalso
    have e := congrArg (fun x : ℤ => (x:ZMod 16)) eq
    rw [hj] at e
    push_cast at e
    have oddpow : ∀ j : ZMod 16, (2*j+1)^4=1 ∧ 2*(2*j+1)^2=2 := by decide
    have h := oddpow (j:ZMod 16)
    rcases hd with rfl|rfl
    · have bad : (n:ZMod 16)^2=(a:ZMod 16)^4-10*a^2+5 := by
        push_cast at e
        linear_combination e + 5*h.1 - 5*(a:ZMod 16)^2*h.2
      exact (show ∀ x y : ZMod 16, y^2 ≠ x^4-10*x^2+5 by decide) _ _ bad
    · have bad : (n:ZMod 16)^2=(a:ZMod 16)^4-50*a^2+125 := by
        push_cast at e
        linear_combination e + 125*h.1 - 25*(a:ZMod 16)^2*h.2
      exact (show ∀ x y : ZMod 16, y^2 ≠ x^4-50*x^2+125 by decide) _ _ bad
  refine ⟨ev,Int.not_even_iff_odd.mp (fun h => miss Nat.prime_two (even_iff_two_dvd.mp h)
    (even_iff_two_dvd.mp ev)),?_⟩
  rintro ⟨j,hj⟩
  have five : Prime (5:ℤ) := by norm_num
  have get {x k : ℤ} (he : x^2=5*k) : (5:ℤ) ∣ x := five.dvd_of_dvd_pow ⟨k,he⟩
  apply miss (by decide : Nat.Prime 5) ⟨j,hj⟩
  apply five.dvd_of_dvd_pow (n := 4)
  rw [hj] at eq
  rcases hd with rfl|rfl
  · obtain ⟨v,hv⟩ := get (x := n) (k := 125*j^4-50*j^2*c^2+c^4) (by linear_combination eq)
    exact ⟨v^2-25*j^4+10*j^2*c^2,by rw [hv] at eq; linarith only [show 5*c^4=25*v^2-625*j^4+250*j^2*c^2 by linear_combination -eq]⟩
  · obtain ⟨v,hv⟩ := get (x := n) (k := 125*j^4-250*j^2*c^2+25*c^4) (by linear_combination eq)
    rw [hv] at eq
    have ee : v^2=5*(5*j^4-10*j^2*c^2+c^4) := by linarith only [show 25*(v^2-5*(5*j^4-10*j^2*c^2+c^4))=0 by linear_combination eq]
    obtain ⟨w,hw⟩ := get ee
    rw [hw] at ee
    exact ⟨w^2-j^4+2*j^2*c^2,by linarith only [ee]⟩

private theorem quartic_roots_coprime {a c d k u v : ℤ} (hd : d=1 ∨ d=5)
    (co : a.natAbs.Coprime c.natAbs) (unit : ¬(5:ℤ) ∣ a)
    (sum : u+v=a^2+5*k*c^2) (prod : u*v=5*(d*c^2)^2) : u.natAbs.Coprime v.natAbs := by
  by_contra bad
  obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  letI : Fact p.Prime := ⟨hp⟩
  have zero {x : ℤ} (h : p ∣ x.natAbs) : (x:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp h)
  have s := congrArg (fun x : ℤ => (x:ZMod p)) sum
  have m := congrArg (fun x : ℤ => (x:ZMod p)) prod
  push_cast at s m
  rw [zero pu,zero pv,zero_add] at s
  rw [zero pu,zero_mul] at m
  have kill : (5:ZMod p)=0 ∨ (c:ZMod p)=0 := by
    by_cases z : (5:ZMod p)=0
    · exact Or.inl z
    right
    by_contra cz
    rcases hd with rfl|rfl <;> norm_num [z,cz] at m
  rcases kill with z|z
  · rw [z] at s
    have az : (a:ZMod p)=0 := by simpa using s.symm
    have p5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using z))
    subst p
    exact unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp az)
  · rw [z] at s
    have az : (a:ZMod p)=0 := by simpa using s.symm
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp az),
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)⟩) co

private theorem quartic_square_root {a c d k S T : ℤ} (hd : d=1 ∨ d=5)
    (co : a.natAbs.Coprime c.natAbs) (unit : ¬(5:ℤ) ∣ a) (hc : c ≠ 0)
    (hs : S=a^2+5*k*c^2) (disc : T^2=S^2-20*(d*c^2)^2)
    (sign : (S:ZMod 4)=1 ∨ 0<S) :
    ∃ w : ℤ, w ≠ 0 ∧ ¬(5:ℤ) ∣ w ∧ w^4-S*w^2+5*(d*c^2)^2=0 := by
  have ed : Even ((S-T)^2) := ⟨S^2-S*T-10*(d*c^2)^2,by linear_combination disc⟩
  obtain ⟨v,hv⟩ := (Int.even_pow' two_ne_zero).mp ed
  let u := S-v
  have su : u+v=S := by dsimp [u]; ring
  have dt : T=u-v := by dsimp [u]; linarith only [hv]
  have pr : u*v=5*(d*c^2)^2 := by rw [dt,← su] at disc; linarith only [show 4*(u*v-5*(d*c^2)^2)=0 by linear_combination -disc]
  have cp := quartic_roots_coprime hd co unit (su.trans hs) pr
  have nz : d*c^2 ≠ 0 := mul_ne_zero (by rcases hd with rfl|rfl <;> decide) (pow_ne_zero _ hc)
  have rs : (u:ZMod 4)+v=1 ∨ 0<u+v := by simpa only [← Int.cast_add,su] using sign
  have lift {x y w z : ℤ} (xy : x+y=S) (m : x*y=5*(d*c^2)^2)
      (cop : x.natAbs.Coprime y.natAbs) (ex : x=w^2) (ey : y=5*z^2) :
      w ≠ 0 ∧ ¬(5:ℤ) ∣ w ∧ w^4-S*w^2+5*(d*c^2)^2=0 := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact (mul_ne_zero (by decide : (5:ℤ) ≠ 0) (pow_ne_zero 2 nz)) (by simpa [ex] using m.symm)
    · intro hit
      have hx : (5:ℤ) ∣ x := ex ▸ hit.trans (dvd_pow_self _ two_ne_zero)
      have hy : (5:ℤ) ∣ y := ⟨_,ey⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,Int.natAbs_dvd_natAbs.mpr hx,
        Int.natAbs_dvd_natAbs.mpr hy⟩) cop
    · rw [← xy,← m,ex]; ring
  rcases quartic_five_signed_split cp pr nz rs with ⟨w,z,ex,ey⟩|⟨w,z,ex,ey⟩
  · exact ⟨w,lift su pr cp ex ey⟩
  · exact ⟨w,lift ((add_comm _ _).trans su) ((mul_comm _ _).trans pr) cp.symm ex ey⟩

private theorem quartic_smaller {a n d : ℤ} {c : ℕ} (hd : d=1 ∨ d=5) (hc : 0<c)
    (co : a.natAbs.Coprime c) (eq : n^2=a^4-10*d*a^2*(c:ℤ)^2+5*d^2*(c:ℤ)^4) :
    ∃ e m : ℤ, ∃ s : ℕ, e ≠ 0 ∧ 0<s ∧ s<c ∧ m^2=e^4-10*d*e^2*(s:ℤ)^2+5*d^2*(s:ℤ)^4 := by
  have co' : a.natAbs.Coprime (c:ℤ).natAbs := co
  obtain ⟨⟨j,hj⟩,⟨i,hi⟩,unit⟩ := quartic_local hd co' eq
  have cj : (c:ℤ)=2*j := by omega
  have jp : 0<j := by omega
  have s4 : ((a^2-5*d*(c:ℤ)^2:ℤ):ZMod 4)=1 := by
    rw [hi,cj]; push_cast
    exact (show ∀ i j d : ZMod 4, (2*i+1)^2-5*d*(2*j)^2=1 by decide) _ _ _
  obtain ⟨w,wn,wu,we⟩ := quartic_square_root (k := -d) hd co' unit (by exact_mod_cast hc.ne')
    (show a^2-5*d*(c:ℤ)^2=a^2+5*(-d)*(c:ℤ)^2 by ring)
    (show n^2=(a^2-5*d*(c:ℤ)^2)^2-20*(d*(c:ℤ)^2)^2 by linear_combination eq) (Or.inl s4)
  let q := Rat.divInt w j
  let r := q.num
  let s : ℤ := q.den
  have sp : 0<s := by change 0<(q.den:ℤ); exact_mod_cast q.den_pos
  have cr : r.natAbs.Coprime s.natAbs := q.reduced
  have ru : ¬(5:ℤ) ∣ r := fun hit => wu (hit.trans (Rat.num_dvd w jp.ne'))
  have sd : s ∣ j := Rat.den_dvd w j
  have sl : s ≤ j := Int.le_of_dvd jp sd
  have link : j*r=w*s := by
    have h := q.num_div_den
    change (r:ℚ)/(s:ℚ)=(Rat.divInt w j) at h
    rw [Rat.divInt_eq_div] at h
    have e := (div_eq_div_iff (by exact_mod_cast sp.ne') (by exact_mod_cast jp.ne')).mp h
    exact_mod_cast (by simpa only [mul_comm (r:ℚ)] using e : (j:ℚ)*r=w*s)
  let S := r^2+10*d*s^2
  let D := S^2-20*(d*s^2)^2
  have eD : j^2*D=(a*r*s)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 jp.ne')
    apply sub_eq_zero.mp
    calc
      j^2*(j^2*D)-j^2*(a*r*s)^2 = (j*r)^4-(a^2-5*d*(2*j)^2)*(j*r)^2*s^2+5*(d*(2*j)^2)^2*s^4 := by dsimp [D,S]; ring
      _ = 0 := by rw [link]; rw [cj] at we; linear_combination s^4*we
  have ratSq : IsSquare (D:ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨((a*r*s:ℤ):ℚ)/j,?_⟩
    have h : (j:ℚ)^2*D=((a:ℚ)*r*s)^2 := by exact_mod_cast eD
    push_cast
    field_simp [show (j:ℚ) ≠ 0 by exact_mod_cast jp.ne']
    linear_combination h
  obtain ⟨T,hT⟩ := (Rat.isSquare_intCast_iff.mp ratSq).exists_sq
  have pos : 0<S := by dsimp [S]; rcases hd with rfl|rfl <;> positivity
  obtain ⟨e,en,_,ee⟩ := quartic_square_root (k := 2*d) hd cr ru sp.ne'
    (show S=r^2+5*(2*d)*s^2 by dsimp [S]; ring) hT.symm (Or.inr pos)
  refine ⟨e,r*e,q.den,en,q.den_pos,?_,?_⟩
  · change (q.den)<c
    change (q.den:ℤ) ≤ j at sl
    omega
  · change (r*e)^2=e^4-10*d*e^2*s^2+5*d^2*s^4
    dsimp [S] at ee
    linear_combination -ee

private theorem quartic_at_fraction {a b n d : ℤ} (hb : b ≠ 0)
    (eq : n^2=a^4-10*d*a^2*b^2+5*d^2*b^4) :
    IsSquare (((a:ℚ)/b)^4-10*d*((a:ℚ)/b)^2+5*(d:ℚ)^2) := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(n:ℚ)/((b:ℚ)^2),?_⟩
  have h : (n:ℚ)^2=(a:ℚ)^4-10*d*(a:ℚ)^2*(b:ℚ)^2+5*(d:ℚ)^2*(b:ℚ)^4 := by exact_mod_cast eq
  field_simp [show (b:ℚ) ≠ 0 by exact_mod_cast hb]
  linear_combination -h

/-- For both twists the quartic with nonzero inputs cannot be an integer square. -/
theorem quintic_quartic_not_square {A B d : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hd : d=1 ∨ d=5) :
    ¬IsSquare (A^4-10*d*A^2*B^2+5*d^2*B^4) := by
  rintro sqr
  obtain ⟨n,hn⟩ := sqr.exists_sq
  have descend (k : ℕ) : ∀ t : ℚ, t.den=k → t ≠ 0 → ¬IsSquare (t^4-10*d*t^2+5*(d:ℚ)^2) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t tk tn ht
      obtain ⟨v,hv⟩ := ht.exists_sq
      let a := t.num
      let c := t.den
      have cp : 0<c := t.den_pos
      have cz : (c:ℚ) ≠ 0 := by exact_mod_cast cp.ne'
      have link : t*(c:ℚ)=a := (eq_div_iff cz).mp t.num_div_den.symm
      let P := a^4-10*d*a^2*(c:ℤ)^2+5*d^2*(c:ℤ)^4
      have integral : IsSquare (P:ℚ) := by
        apply (isSquare_iff_exists_sq _).mpr
        refine ⟨v*(c:ℚ)^2,?_⟩
        dsimp only [P]
        push_cast
        rw [← link]
        linear_combination (c:ℚ)^4*hv
      obtain ⟨u,hu⟩ := (Rat.isSquare_intCast_iff.mp integral).exists_sq
      obtain ⟨e,m,s,en,sp,lt,he⟩ := quartic_smaller hd cp t.reduced hu.symm
      let q := Rat.divInt e (s:ℤ)
      have sd : q.den ∣ s := by exact_mod_cast Rat.den_dvd e (s:ℤ)
      have small : q.den<k := (Nat.le_of_dvd sp sd).trans_lt (lt.trans_eq tk)
      have nz : q ≠ 0 := by dsimp [q]; rw [Rat.divInt_eq_div]; exact div_ne_zero (by exact_mod_cast en) (by exact_mod_cast sp.ne')
      apply ih q.den small q rfl nz
      simpa only [q,Rat.divInt_eq_div,Int.cast_natCast] using quartic_at_fraction (by exact_mod_cast sp.ne') he
  exact descend _ _ rfl (div_ne_zero (by exact_mod_cast hA) (by exact_mod_cast hB)) (quartic_at_fraction hB hn.symm)

private theorem gaussian_prime_direction {p : ℕ} (hp : p.Prime) (p4 : p%4=1) :
    ∃ g : GaussianInt, ¬(p:ℤ) ∣ g.re ∧ g.re^2+g.im^2=(p:ℤ)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have pa : ¬p ∣ a := by
    intro d
    by_cases z : a=0
    · exact hp.prime.not_isSquare ⟨b,by simpa only [z,zero_pow two_ne_zero,zero_add,sq] using ab.symm⟩
    · have le := Nat.le_of_dvd (Nat.pos_of_ne_zero z) d
      have pp := hp.one_lt
      nlinarith only [Nat.pow_le_pow_left le 2,ab,sq_nonneg b,show p<p^2 by nlinarith]
  let v : GaussianInt := ⟨a,b⟩
  have eq : v.re^2+v.im^2=(p:ℤ) := by dsimp [v]; exact_mod_cast ab
  have pu : ¬(p:ℤ) ∣ v.re := by dsimp [v]; exact_mod_cast pa
  exact ⟨v^2,(gaussian_prime_power_units hp (by omega) v pu (eq ▸ dvd_refl _) (by decide : 0<2)).1,
    by rw [gaussian_power_norm,eq]⟩

private theorem cubic_factor_prime {A H : ℕ} (ha : Odd A) (he : Even H) (cp : A.Coprime (3*H))
    (ns : ¬IsSquare (((A:ℤ)^2-3*(H:ℤ)^2).natAbs)) : ∃ r : ℕ, r.Prime ∧ Odd r ∧
      Odd ((((A:ℤ)^2-3*(H:ℤ)^2).natAbs).factorization r) ∧ ¬r ∣ A ∧ ¬r ∣ 3*H ∧ (r:ℤ) ∣ (A:ℤ)^2-3*(H:ℤ)^2 := by
  have oz : Odd (A:ℤ) := by obtain ⟨k,eq⟩ := ha; exact ⟨k,by exact_mod_cast eq⟩
  have ez : Even (H:ℤ) := by obtain ⟨k,eq⟩ := he; exact ⟨k,by exact_mod_cast eq⟩
  have odd := ((oz.pow (n := 2)).sub_even ((ez.pow_of_ne_zero two_ne_zero).mul_left 3)).natAbs
  obtain ⟨r,pr,ro,d,val⟩ := odd_nonsquare_witness (n := ((A:ℤ)^2-3*(H:ℤ)^2).natAbs) (fun e => ns (by rw [e]; exact ⟨0,rfl⟩)) odd ns
  have di : (r:ℤ) ∣ (A:ℤ)^2-3*(H:ℤ)^2 := Int.natAbs_dvd_natAbs.mp d
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr di
  push_cast at zero
  letI : Fact r.Prime := ⟨pr⟩
  have clean (a : r ∣ A) (b : r ∣ 3*H) := pr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd a b : r ∣ 1)
  have unit : ¬r ∣ 3*H := by
    intro e
    have zz := (ZMod.natCast_eq_zero_iff _ _).mpr e
    push_cast at zz
    have s : (A:ZMod r)^2=0 := by linear_combination zero+(H:ZMod r)*zz
    exact clean ((ZMod.natCast_eq_zero_iff _ _).mp (pow_eq_zero_iff two_ne_zero |>.mp s)) e
  refine ⟨r,pr,ro,val,?_,unit,di⟩
  intro ar
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr ar] at zero
  have h : (3:ZMod r)*(H:ZMod r)^2=0 := by linear_combination -zero
  apply unit
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rcases mul_eq_zero.mp h with d|d
  · rw [d,zero_mul]
  · rw [pow_eq_zero_iff two_ne_zero |>.mp d,mul_zero]

private theorem extend_odd_valuation {a n r : ℕ} (unit : ¬r ∣ a) (n0 : n ≠ 0) (odd : Odd (n.factorization r)) :
    Odd ((a*n).factorization r) := by
  have a0 : a ≠ 0 := fun h => unit (h ▸ dvd_zero _)
  simpa only [Nat.factorization_mul a0 n0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd unit,zero_add] using odd

private theorem cubic_orientation_prime {p A B H z : ℕ} (hp : p.Prime) (op : p ≠ 2) (p3 : p ≠ 3)
    (ha : Odd A) (he : Even H) (hH : 0<H) (bh : B=3*H) (cp : A.Coprime B) (tri : A^2+B^2=(p^2)^2)
    (leg : z=A*((A:ℤ)^2-3*(B:ℤ)^2).natAbs ∨ z=3*B*((A:ℤ)^2-3*(H:ℤ)^2).natAbs) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ Odd (z.factorization r) ∧ ¬r ∣ A ∧ ¬r ∣ B ∧
      (¬2 ∣ z → ¬(r:ℤ) ∣ (A:ℤ)^2-(B:ℤ)^2) := by
  have eb : Even B := bh ▸ he.mul_left 3
  have pb : 0<B := bh ▸ Nat.mul_pos (by decide) hH
  have three : 3 ∣ B := ⟨H,bh⟩
  rcases leg with rfl|rfl
  · have ns := cubic_real_factor_nonsquare hp op (by decide : 0<2) ha eb pb cp tri
    obtain ⟨r,pr,ro,v,rA,r3B,fac⟩ := cubic_factor_prime ha eb (Nat.coprime_mul_iff_right.mpr ⟨cp.of_dvd_right three,cp⟩) ns
    have rB : ¬r ∣ B := fun d => r3B (dvd_mul_of_dvd_right d 3)
    refine ⟨r,pr,ro,extend_odd_valuation (n := ((A:ℤ)^2-3*(B:ℤ)^2).natAbs) rA (fun e => ns (by rw [e]; exact ⟨0,rfl⟩)) v,rA,rB,?_⟩
    intro _ d
    have delta : ((A:ℤ)^2-(B:ℤ)^2)-((A:ℤ)^2-3*(B:ℤ)^2)=2*(B:ℤ)^2 := by ring
    have h := delta ▸ dvd_sub d fac
    have rr := Nat.prime_iff_prime_int.mp pr
    rcases rr.dvd_mul.mp h with r2|rb
    · have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (by exact_mod_cast r2)
      exact (by decide : ¬Odd (2:ℕ)) (e ▸ ro)
    · exact rB (by exact_mod_cast rr.dvd_of_dvd_pow rb)
  · have ns := cubic_imag_factor_nonsquare hp op p3 ha he hH (bh ▸ cp) (bh ▸ tri)
    obtain ⟨r,pr,ro,v,rA,r3H,_⟩ := cubic_factor_prime ha he (bh ▸ cp) ns
    have rB : ¬r ∣ B := bh.symm ▸ r3H
    have r3B : ¬r ∣ 3*B := fun d => (pr.dvd_mul.mp d).elim (fun h => rB (h.trans three)) rB
    exact ⟨r,pr,ro,extend_odd_valuation (n := ((A:ℤ)^2-3*(H:ℤ)^2).natAbs) r3B (fun e => ns (by rw [e]; exact ⟨0,rfl⟩)) v,rA,rB,
      fun h => (h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right eb.two_dvd 3) _)).elim⟩

/-- A prime dividing a positive integer exactly once supplies an odd valuation. -/
private theorem odd_of_single_factor {z r : ℕ} (hr : r.Prime) (hz : 0<z) (d : r ∣ z) (dd : ¬r^2 ∣ z) :
    Odd (z.factorization r) := by
  have one := (hr.pow_dvd_iff_le_factorization (k := 1) hz.ne').mp (by simpa using d)
  have two : ¬2≤z.factorization r := fun h => dd ((hr.pow_dvd_iff_le_factorization hz.ne').mpr h)
  exact Nat.odd_iff.mpr (by omega)

/-- Simple prime factors of the two legs on the circle of radius p^(2k)
certify both orientations against a direction of radius p^m. -/
private theorem prime_power_circle_certificate {p k m X Y U V R S : ℕ} (hp : p.Prime) (op : p ≠ 2)
    (hk : 0<k) (circle : 0<X ∧ 0<Y ∧ ¬p ∣ X ∧ X^2+Y^2=(p^(k*2))^2)
    (base : 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2)
    (first : R.Prime ∧ R%2=1 ∧ R ∣ X ∧ ¬R^2 ∣ X ∧ ¬R ∣ U ∧ ¬R ∣ V ∧ ¬(R:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2)
    (second : S.Prime ∧ S%2=1 ∧ S ∣ Y ∧ ¬S^2 ∣ Y ∧ ¬S ∣ U ∧ ¬S ∣ V ∧ 2 ∣ Y)
    (z w : ℕ) (hz : 0<z) (hw : 0<w) (co : z.gcd w=1) (tri : z^2+w^2=((p^k)^2)^2) :
    ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
      Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2) := by
  obtain ⟨hx,hy,px,xy⟩ := circle
  obtain ⟨hv,hu,cu,uv⟩ := base
  have t : z^2+w^2=(p^(k*2))^2 := by simpa only [pow_mul] using tri
  have pz := prime_circle_unit hp (by omega : 0<k*2) co t
  rcases prime_power_leg_pair_unique hp op pz px hz hw hx hy t xy with ⟨rfl,_⟩|⟨rfl,_⟩
  · obtain ⟨pr,od,d,dd,ru,rv,dif⟩ := first
    exact ⟨_,_,R,hv,hu,cu,uv,pr,Nat.odd_iff.mpr od,odd_of_single_factor pr hz d dd,ru,rv,fun _ => dif⟩
  · obtain ⟨pr,od,d,dd,su,sv,ev⟩ := second
    exact ⟨_,_,S,hv,hu,cu,uv,pr,Nat.odd_iff.mpr od,odd_of_single_factor pr hz d dd,su,sv,fun h => (h ev).elim⟩

private theorem primitive_from_circle_certificates {p q k a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 0<k) (small : k≤7) (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1)
    (hg : a^2+b^2+c^2=(p^k*q)^2)
    (witness : ∀ m : ℕ, 0 < m → m < k → ∀ z w : ℕ, (p%8 ≠ 1 → 2 ∣ z) → 0<z → 0<w → z.gcd w=1 → z^2+w^2=((p^k)^2)^2 →
      ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
        Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2)) : False := by
  by_cases ne : p=q
  · subst q
    exact no_prime_power_body hp (k+1) _ _ _ box (by simpa only [pow_succ] using hg)
  have hit := prime_power_times_prime_hits hp hq ne hk box prim hg
  obtain ⟨u,v,w,sm,co,dw,_,diag⟩ := orient_divisible_edge hp box prim hit hg
  obtain ⟨qu,qv,full⟩ := partial_edge_small_exponent hp hq ne hk small sm co dw diag
  let t := w.factorization p
  have valuation (j : ℕ) : p^j ∣ w ↔ j≤t := hp.pow_dvd_iff_le_factorization sm.2.2.1.ne'
  have ht : 0<t := (valuation 1).mp (by simpa using dw)
  have lt : t<k := lt_of_not_ge (fun h => full ((valuation k).mpr h))
  exact exclude_edge_from_witness hp hq ne ht (by omega : 0<k-t) (by omega) sm co
    ((valuation t).mpr le_rfl) (fun h => (Nat.not_succ_le_self t) ((valuation (t+1)).mp h))
    qu qv diag (witness (k-t) (by omega) (by omega))

/-- Exponent eight, `p = 5`: the same descent as
`primitive_from_circle_certificates`, with the `k ≤ 7` input replaced by the
pinned analysis in `partial_edge_eight_five`. -/
private theorem primitive_from_circle_certificates_eight {q a b c : ℕ} (hq : q.Prime) (h5q : 5 ≠ q)
    (box : IsPerfectCuboid a b c) (prim : a.gcd (b.gcd c)=1)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = (5^8*q)^2)
    (witness : ∀ m : ℕ, 0 < m → m < 8 → ∀ z w : ℕ, (5%8 ≠ 1 → 2 ∣ z) → 0<z → 0<w →
      z.gcd w=1 → z^2+w^2=((5^8)^2)^2 →
      ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(5^m)^2 ∧ r.Prime ∧ Odd r ∧
        Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2)) : False := by
  have hp : Nat.Prime 5 := by decide
  have hit := prime_power_times_prime_hits hp hq h5q (by decide : 0<8) box prim hg
  obtain ⟨u,v,w,sm,co,dw,_,diag⟩ := orient_divisible_edge hp box prim hit hg
  obtain ⟨qu,qv,full⟩ := FermatDescent.partial_edge_eight_five hq h5q sm co dw diag
  let t := w.factorization 5
  have valuation (j : ℕ) : 5^j ∣ w ↔ j≤t := hp.pow_dvd_iff_le_factorization sm.2.2.1.ne'
  have ht : 0<t := (valuation 1).mp (by simpa using dw)
  have lt : t<8 := lt_of_not_ge (fun h => full ((valuation 8).mpr h))
  exact exclude_edge_from_witness hp hq h5q ht (by omega : 0<8-t) (by omega) sm co
    ((valuation t).mpr le_rfl) (fun h => (Nat.not_succ_le_self t) ((valuation (t+1)).mp h))
    qu qv diag (witness (8-t) (by omega) (by omega))

private theorem gaussian_re_cube (g : GaussianInt) : (g^3).re=g.re*(g.re^2-3*g.im^2) := by
  rw [pow_succ g 2,Zsqrtd.re_mul,gaussian_re_double,gaussian_im_double]; ring

private theorem gaussian_im_cube (g : GaussianInt) : (g^3).im=g.im*(3*g.re^2-g.im^2) := by
  rw [pow_succ g 2,Zsqrtd.im_mul,gaussian_re_double,gaussian_im_double]; ring

private theorem quintic_factor_nonsquare {p : ℕ} (hp : p.Prime)
    (cls : p%40=13 ∨ p%40=37) (A H : ℤ) (unit : ¬(p:ℤ) ∣ A)
    (eq : (5:ZMod p)*(H:ZMod p)=16*(A:ZMod p)^4) : ¬IsSquare H.natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp4 : p%4=1 := by omega
  have bad : ¬IsSquare (p:ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases (show p%5=2 ∨ p%5=3 by omega) with h|h <;> rw [h] <;> decide
  rintro ⟨t,ht⟩
  have habs : IsSquare (H.natAbs:ZMod p) := ⟨(t:ZMod p),by rw [ht,Nat.cast_mul]⟩
  have signed : IsSquare (H:ZMod p) := by
    rcases Int.natAbs_eq H with hs|hs
    · rw [hs,Int.cast_natCast]
      exact habs
    · have neg : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      rw [hs,Int.cast_neg,Int.cast_natCast]
      simpa only [neg_one_mul] using neg.mul habs
  have ar : (A:ZMod p) ≠ 0 := fun e => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have two : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 (by omega)
  have nz : (H:ZMod p) ≠ 0 := by
    intro e
    apply pow_ne_zero 4 (mul_ne_zero two ar)
    linear_combination -eq + 5*e
  apply bad
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 5) hp4 (by decide)).mp
  change IsSquare (5:ZMod p)
  rw [show (5:ZMod p)=16*(A:ZMod p)^4/(H:ZMod p) from (eq_div_iff nz).2 eq]
  exact (show IsSquare (16*(A:ZMod p)^4) from ⟨4*(A:ZMod p)^2,by ring⟩).div signed

private theorem natAbs_isSquare_of_isSquare_of_mod_eight {n : ℤ} (h8 : n % 8 = 1) :
    IsSquare n.natAbs → IsSquare n := by
  rintro ⟨t, ht⟩
  have ht' : (n.natAbs : ℤ) = (t : ℤ)^2 := by
    rw [ht]
    push_cast
    ring
  have h8dvd : (8:ℤ) ∣ n-1 := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h8]
    norm_num
  rcases Int.natAbs_eq n with hn|hn
  · refine ⟨(t:ℤ), ?_⟩
    rw [hn, ht']
    ring
  · exfalso
    have hdvd : (8:ℤ) ∣ (t:ℤ)^2+1 := by
      have h := h8dvd
      rw [show n-1 = -((t:ℤ)^2+1) by rw [hn, ht']; ring] at h
      exact dvd_neg.mp h
    have h4 : (4:ℤ) ∣ (t:ℤ)^2+1 := (by norm_num : (4:ℤ) ∣ 8).trans hdvd
    rcases Int.even_or_odd t with he|ho
    · obtain ⟨s, hs⟩ := he
      have hsq : (4:ℤ) ∣ (t:ℤ)^2 := by
        rw [hs]
        exact ⟨(s:ℤ)^2, by ring⟩
      obtain ⟨c, hc⟩ := Int.dvd_sub h4 hsq
      omega
    · have ht4 : (t:ℤ)^2 % 4 = 1 := Int.sq_mod_four_eq_one_of_odd ho
      have hmod : ((t:ℤ)^2+1) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp h4
      rw [Int.add_emod, ht4] at hmod
      norm_num at hmod

private theorem quintic_factor_misses_small_powers {r : ℕ} (hr : r.Prime) (ho : Odd r) (g : GaussianInt) :
    let A := (g^2).re
    let B := (g^2).im
    ((r:ℤ) ∣ 5*A^4-10*A^2*B^2+B^4 ∨ (r:ℤ) ∣ A^4-10*A^2*B^2+5*B^4) → ¬r ∣ A.natAbs → ¬r ∣ B.natAbs →
    ∀ m : ℕ, 0 < m → m < 5 → (¬r ∣ (g^m).re.natAbs) ∧ (¬r ∣ (g^m).im.natAbs) := by
  intro A B hG hA hB m hm hlt
  letI : Fact r.Prime := ⟨hr⟩
  let a : ZMod r := A
  let b : ZMod r := B
  have zero (z : ℤ) : (z:ZMod r)=0 ↔ r ∣ z.natAbs :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z r).trans (Int.natAbs_dvd_natAbs (a := (r:ℤ)) (b := z)).symm
  have miss {z : ℤ} (h : (z:ZMod r) ≠ 0) : ¬r ∣ z.natAbs := fun d => h ((zero z).mpr d)
  have ha : a ≠ 0 := fun e => hA ((zero A).mp e)
  have hb : b ≠ 0 := fun e => hB ((zero B).mp e)
  have two : (2:ZMod r) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using e)
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d
    exact (by decide : ¬Odd (2:ℕ)) (eq ▸ ho)
  have hGz : (5*a^4-10*a^2*b^2+b^4=0) ∨ (a^4-10*a^2*b^2+5*b^4=0) := by
    rcases hG with h|h
    · left
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h
      push_cast at this
      exact this
    · right
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h
      push_cast at this
      exact this
  have cube : 3*a^2-b^2 ≠ 0 := by
    intro e
    apply pow_ne_zero 4 (mul_ne_zero two ha)
    rcases hGz with h|h
    · linear_combination (7*a^2-b^2)*e-h
    · linear_combination (5*a^2+5*b^2)*e+h
  have fourth : a^2-b^2 ≠ 0 := by
    intro e
    apply pow_ne_zero 2 (mul_ne_zero two (pow_ne_zero 2 ha))
    rcases hGz with h|h
    · linear_combination (9*a^2-b^2)*e-h
    · linear_combination (5*a^2-5*b^2)*e-h
  have both (z : GaussianInt) (h : ((z^2).im:ZMod r) ≠ 0) : (¬r ∣ z.re.natAbs) ∧ (¬r ∣ z.im.natAbs) := by
    rw [gaussian_im_double] at h
    push_cast at h
    constructor <;> apply miss <;> intro e <;> exact h (by simp [e])
  interval_cases m
  · simpa only [pow_one] using both g hb
  · exact ⟨hA,hB⟩
  · apply both
    rw [show (g^3)^2=(g^2)^3 by simp only [← pow_mul],gaussian_im_cube]
    push_cast
    exact mul_ne_zero hb cube
  · rw [show g^4=(g^2)^2 by rw [← pow_mul]]
    constructor
    · apply miss
      rw [gaussian_re_double (g^2)]
      push_cast
      exact fourth
    · apply miss
      rw [gaussian_im_double (g^2)]
      push_cast
      exact mul_ne_zero (mul_ne_zero two ha) hb

private theorem quintic_factor_prime {A B D H : ℤ} (bh : B=5*D)
    (hh : H=A^4-50*A^2*D^2+125*D^4) (cp : A.natAbs.Coprime B.natAbs)
    (odd : Odd H.natAbs) (ns : ¬IsSquare H.natAbs) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ Odd ((B*(5*H)).natAbs.factorization r) ∧
      ¬r ∣ A.natAbs ∧ ¬r ∣ B.natAbs ∧ (r:ℤ) ∣ 5*A^4-10*A^2*B^2+B^4 := by
  have h0 : H.natAbs ≠ 0 := fun e => Nat.not_odd_zero (e ▸ odd)
  obtain ⟨r,pr,ro,d,v⟩ := odd_nonsquare_witness h0 odd ns
  have absDvd (x : ℤ) : r ∣ x.natAbs ↔ (r:ℤ) ∣ x := Int.natAbs_dvd_natAbs (a := (r:ℤ)) (b := x)
  have ri := Nat.prime_iff_prime_int.mp pr
  have dh := (absDvd H).mp d
  have d5h := dvd_mul_of_dvd_right dh (5:ℤ)
  have common (a : r ∣ A.natAbs) (b : r ∣ B.natAbs) : False :=
    pr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd a b : r ∣ 1)
  have rB : ¬r ∣ B.natAbs := by
    intro b
    apply common _ b
    apply (absDvd A).mpr
    apply ri.dvd_of_dvd_pow (n := 4)
    rw [show A^4=H+B*(10*A^2*D-25*D^3) by rw [hh,bh]; ring]
    exact dvd_add dh (dvd_mul_of_dvd_left ((absDvd B).mp b) _)
  have rA : ¬r ∣ A.natAbs := by
    intro a
    apply rB
    apply (absDvd B).mpr
    apply ri.dvd_of_dvd_pow (n := 4)
    rw [show B^4=5*H+A*(10*A*B^2-5*A^3) by rw [hh,bh]; ring]
    exact dvd_add d5h (dvd_mul_of_dvd_left ((absDvd A).mp a) _)
  have five : (5:ℤ).natAbs ∣ B.natAbs := Int.natAbs_dvd_natAbs.mpr (show (5:ℤ) ∣ B from ⟨D,bh⟩)
  have unit : ¬r ∣ B.natAbs*(5:ℤ).natAbs := fun e => (pr.dvd_mul.mp e).elim rB (fun f => rB (f.trans five))
  refine ⟨r,pr,ro,?_,rA,rB,?_⟩
  · simpa only [Int.natAbs_mul,mul_assoc] using extend_odd_valuation unit h0 v
  · rw [show 5*A^4-10*A^2*B^2+B^4=5*H by rw [hh,bh]; ring]
    exact d5h

private theorem quintic_real_factor_prime {p : ℕ} {A B : ℤ} (hp : p.Prime) (hp5 : p ≠ 5)
    (cp : A.natAbs.Coprime B.natAbs)
    (odd : Odd (A^4-10*A^2*B^2+5*B^4).natAbs)
    (ns : ¬IsSquare (A^4-10*A^2*B^2+5*B^4).natAbs)
    (norm : A^2+B^2=(p:ℤ)^4) (five : (5:ℤ) ∣ B) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ Odd ((A^4-10*A^2*B^2+5*B^4).natAbs.factorization r) ∧
      ¬r ∣ A.natAbs ∧ ¬r ∣ B.natAbs ∧ (r:ℤ) ∣ A^4-10*A^2*B^2+5*B^4 := by
  let F := A^4-10*A^2*B^2+5*B^4
  have h0 : F.natAbs ≠ 0 := fun e => Nat.not_odd_zero (e ▸ odd)
  obtain ⟨r,pr,ro,d,v⟩ := odd_nonsquare_witness h0 odd ns
  have absDvd (x : ℤ) : r ∣ x.natAbs ↔ (r:ℤ) ∣ x := Int.natAbs_dvd_natAbs (a := (r:ℤ)) (b := x)
  have ri := Nat.prime_iff_prime_int.mp pr
  have dF : (r:ℤ) ∣ F := (absDvd F).mp d
  have common (a : r ∣ A.natAbs) (b : r ∣ B.natAbs) : False :=
    pr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd a b : r ∣ 1)
  have fiveA : ¬(5:ℤ) ∣ A := by
    intro h5A
    have h25 : (25:ℤ) ∣ (p:ℤ)^4 := by
      rw [← norm]
      apply dvd_add
      · obtain ⟨k,hk⟩ := h5A
        exact ⟨k^2, by rw [hk]; ring⟩
      · obtain ⟨k,hk⟩ := five
        exact ⟨k^2, by rw [hk]; ring⟩
    have h5p : (5:ℤ) ∣ (p:ℤ) := by
      apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_of_dvd_pow
      exact (by norm_num : (5:ℤ) ∣ 25).trans h25
    have h5pn : (5:ℕ) ∣ p := by exact_mod_cast h5p
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h5pn).symm
  have rB : ¬r ∣ B.natAbs := by
    intro b
    apply common _ b
    apply (absDvd A).mpr
    apply ri.dvd_of_dvd_pow (n := 4)
    rw [show A^4=F+B^2*(10*A^2-5*B^2) by dsimp [F]; ring]
    have hBB : (r:ℤ) ∣ B^2 := by
      simpa [pow_two] using dvd_mul_of_dvd_left ((absDvd B).mp b) B
    exact dvd_add dF (dvd_mul_of_dvd_left hBB (10*A^2-5*B^2))
  have rA : ¬r ∣ A.natAbs := by
    intro a
    have ha : (r:ℤ) ∣ A := (absDvd A).mp a
    have h5B4 : (r:ℤ) ∣ 5*B^4 := by
      rw [show 5*B^4=F-A^4+10*A^2*B^2 by dsimp [F]; ring]
      have h10 : (r:ℤ) ∣ 10*A^2*B^2 := by
        have h := dvd_mul_of_dvd_right (dvd_pow ha (by decide : (2:ℕ) ≠ 0)) (10:ℤ)
        have h' := dvd_mul_of_dvd_left h (B^2)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h'
      exact dvd_add (dvd_sub dF (dvd_pow ha (by decide : (4:ℕ) ≠ 0))) h10
    rcases ri.dvd_mul.mp h5B4 with h5|hb4
    · have r5 : r = 5 := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp (by exact_mod_cast h5)
      rw [r5] at ha
      exact fiveA ha
    · exact rB ((absDvd B).mpr (ri.dvd_of_dvd_pow hb4))
  exact ⟨r,pr,ro,v,rA,rB,dF⟩

private theorem quintic_real_power_nonzero {r : ℕ} (hr : r.Prime) (ho : Odd r)
    (h : GaussianInt) (ha : ¬(r:ℤ) ∣ h.re) (hb : ¬(r:ℤ) ∣ h.im)
    (hf : (r:ℤ) ∣ h.re^4-10*h.re^2*h.im^2+5*h.im^4) :
    ∀ m : ℕ, 0 < m → m < 5 → ¬(r:ℤ) ∣ (h^m).re := by
  letI : Fact r.Prime := ⟨hr⟩
  let a : ZMod r := h.re
  let b : ZMod r := h.im
  have zero (z : ℤ) : (z:ZMod r)=0 ↔ (r:ℤ) ∣ z :=
    ZMod.intCast_zmod_eq_zero_iff_dvd z r
  have ha' : a ≠ 0 := fun e => ha ((zero h.re).mp e)
  have hb' : b ≠ 0 := fun e => hb ((zero h.im).mp e)
  have two : (2:ZMod r) ≠ 0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using e)
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d
    exact (by decide : ¬Odd (2:ℕ)) (eq ▸ ho)
  have H : a^4-10*a^2*b^2+5*b^4=0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hf
    push_cast at hz
    exact hz
  have cubeR : a^2-3*b^2 ≠ 0 := by
    intro e
    apply pow_ne_zero 4 (mul_ne_zero two hb')
    linear_combination (a^2-7*b^2)*e-H
  have fourth : a^2-b^2 ≠ 0 := by
    intro e
    apply pow_ne_zero 2 (mul_ne_zero two (pow_ne_zero 2 ha'))
    linear_combination (5*a^2-5*b^2)*e-H
  intro m hm hlt
  interval_cases m
  · simpa only [pow_one] using ha
  · intro e
    have e' : ((h^2).re : ZMod r)=0 := (zero _).mpr e
    rw [gaussian_re_double] at e'
    push_cast at e'
    exact fourth e'
  · intro e
    have e' : ((h^3).re : ZMod r)=0 := (zero _).mpr e
    rw [gaussian_re_cube] at e'
    push_cast at e'
    exact mul_ne_zero ha' cubeR e'
  · intro e
    have e' : ((h^4).re : ZMod r)=0 := (zero _).mpr e
    have h4re : (h^4).re = h.re^4-6*h.re^2*h.im^2+h.im^4 := by
      rw [show (4:ℕ)=2*2 by decide, pow_mul, gaussian_re_double, gaussian_re_double, gaussian_im_double]
      ring
    rw [h4re] at e'
    push_cast at e'
    have four : (4:ZMod r) ≠ 0 := by
      have hh : (4:ZMod r) = 2*2 := by norm_num
      rw [hh]
      exact mul_ne_zero two two
    have key : (4:ZMod r)*b^2*(a^2-b^2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero four (pow_ne_zero 2 hb')) fourth
    apply key
    linear_combination e' - H

private theorem quintic_circle_witness {p m z w : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (p4 : p % 4 = 1)
    (hm : 0 < m) (lt : m < 5) (hz : 0<z) (hw : 0<w) (co : z.gcd w=1)
    (tri : z^2+w^2=((p^5)^2)^2) :
    ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
      Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2) := by
  obtain ⟨g,pu,norm⟩ := gaussian_prime_direction hp p4
  have op : p ≠ 2 := by omega
  have pair {k : ℕ} (hk : 0<k) := gaussian_power_leg_pair hp op (by decide : 0<1) g pu (by simpa using norm) hk
  let A := (g^2).re
  let B := (g^2).im
  obtain ⟨_,_,unitA,cp,_⟩ := pair (by decide : 0<2)
  change ¬p ∣ A.natAbs at unitA
  change A.natAbs.Coprime B.natAbs at cp
  have p5 : (p:ZMod 5) ≠ 0 := fun e => by
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      ((ZMod.natCast_eq_zero_iff p 5).mp e)).symm
  have five : (5:ℤ) ∣ g.re*g.im := by
    have e := congrArg (fun n : ℤ => (n:ZMod 5)) norm
    have tab : ∀ u v h : ZMod 5, h ≠ 0 → u^2+v^2=h^2 → u*v=0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [Int.cast_mul]
    exact tab _ _ (p:ZMod 5) p5 (by simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast] using e)
  obtain ⟨d,hd⟩ := five
  let D := 2*d
  have bh : B=5*D := by
    change (g^2).im=5*(2*d)
    rw [gaussian_im_double,mul_assoc,hd]; ring
  have evenD : Even D := ⟨d,by dsimp [D]; ring⟩
  have twoB : (2:ℤ) ∣ B := ⟨5*d,by rw [bh]; dsimp [D]; ring⟩
  have evenB : Even B := even_iff_two_dvd.mpr twoB
  have oddA : Odd A := by
    have miss : ¬(2:ℤ) ∣ A := by
      intro h
      have da : 2 ∣ A.natAbs := (Int.natAbs_dvd_natAbs (a := (2:ℤ))).mpr h
      have db : 2 ∣ B.natAbs := (Int.natAbs_dvd_natAbs (a := (2:ℤ))).mpr twoB
      exact Nat.prime_two.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd da db : 2 ∣ 1)
    rwa [← Int.not_even_iff_odd, even_iff_two_dvd]
  let H := A^4-50*A^2*D^2+125*D^4
  let F := A^4-10*A^2*B^2+5*B^4
  have normAB : A^2+B^2=((p:ℤ)^2)^2 := by dsimp only [A,B]; rw [gaussian_power_norm,norm]
  have hA0 : A ≠ 0 := by
    intro hzero
    rw [hzero] at oddA
    obtain ⟨k,hk⟩ := oddA
    omega
  have hB0 : B ≠ 0 := by
    intro hBzero
    have hAA : A.natAbs = 1 := by simpa [hBzero] using cp.gcd_eq_one
    have hA2 : A^2 = 1 := by
      rw [← sq_abs, ← Int.natCast_natAbs, hAA]
      norm_num
    have hp4 : (p:ℤ)^4 = 1 := by
      rw [show (p:ℤ)^4 = ((p:ℤ)^2)^2 by ring, ← normAB, hA2, hBzero]
      norm_num
    have hp4n : p^4 = 1 := by exact_mod_cast hp4
    have hle : 2^4 ≤ p^4 := Nat.pow_le_pow_left hp.two_le 4
    rw [hp4n] at hle
    norm_num at hle
  have hD0 : D ≠ 0 := by
    intro h
    apply hB0
    rw [bh,h]; ring
  have oddH : Odd H.natAbs := (((oddA.pow (n := 4)).sub_even
    ((evenD.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left (50*A^2))).add_even
    ((evenD.pow_of_ne_zero (by decide : 4 ≠ 0)).mul_left 125)).natAbs
  have oddF : Odd F.natAbs := by
    dsimp [F]
    exact (((oddA.pow (n := 4)).sub_even
      ((evenB.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left (10*A^2))).add_even
      ((evenB.pow_of_ne_zero (by decide : 4 ≠ 0)).mul_left 5)).natAbs
  have factor : 5*H=5*A^4-10*A^2*B^2+B^4 := by rw [bh]; dsimp [H]; ring
  have hH8 : H % 8 = 1 := by
    have hzm : (H : ZMod 8) = 1 := by
      dsimp [H]
      obtain ⟨a, ha⟩ := oddA
      obtain ⟨e, he⟩ := evenD
      have key : ∀ a d : ZMod 8,
          ((2:ZMod 8)*a+1)^4 - 50*((2:ZMod 8)*a+1)^2*(d+d)^2
            + 125*(d+d)^4 = 1 := by decide
      rw [ha, he]
      push_cast
      exact key _ _
    exact (ZMod.intCast_eq_intCast_iff' H 1 8).mp hzm
  have hF8 : F % 8 = 1 := by
    have hzm : (F : ZMod 8) = 1 := by
      dsimp [F]
      obtain ⟨a, ha⟩ := oddA
      obtain ⟨b, hb⟩ := evenB
      have key : ∀ a b : ZMod 8,
          ((2:ZMod 8)*a+1)^4 - 10*((2:ZMod 8)*a+1)^2*(b+b)^2
            + 5*(b+b)^4 = 1 := by decide
      rw [ha, hb]
      push_cast
      exact key _ _
    exact (ZMod.intCast_eq_intCast_iff' F 1 8).mp hzm
  have nsH : ¬IsSquare H.natAbs := by
    intro hs
    have nsH0 : ¬IsSquare H := by
      rw [show H = A^4-10*(5:ℤ)*A^2*D^2+5*(5:ℤ)^2*D^4 by dsimp [H]]
      exact quintic_quartic_not_square hA0 hD0 (Or.inr rfl)
    exact nsH0 (natAbs_isSquare_of_isSquare_of_mod_eight hH8 hs)
  have nsF : ¬IsSquare F.natAbs := by
    intro hs
    have nsF0 : ¬IsSquare F := by
      rw [show F = A^4-10*(1:ℤ)*A^2*B^2+5*(1:ℤ)^2*B^4 by dsimp [F]]
      exact quintic_quartic_not_square hA0 hB0 (Or.inl rfl)
    exact nsF0 (natAbs_isSquare_of_isSquare_of_mod_eight hF8 hs)
  have im5 (x : GaussianInt) : (x^5).im=x.im*(5*x.re^4-10*x.re^2*x.im^2+x.im^4) := by
    rw [show x^5=x^2*x^3 by rw [← pow_add],Zsqrtd.im_mul,gaussian_re_double,gaussian_im_double,gaussian_re_cube,gaussian_im_cube]
    ring
  have im10 : (g^10).im=B*(5*H) := by rw [show g^10=(g^2)^5 by rw [← pow_mul],im5,factor]
  have evenIm : 2 ∣ (g^10).im.natAbs := by
    apply (Int.natAbs_dvd_natAbs (a := (2:ℤ)) (b := (g^10).im)).mpr
    rw [im10]; exact dvd_mul_of_dvd_left twoB _
  obtain ⟨hr,hi,unit10,_,n10⟩ := pair (by decide : 0<10)
  have t : z^2+w^2=(p^10)^2 := by simpa only [← pow_mul] using tri
  have pz := prime_circle_unit hp (by decide : 0<10) co t
  by_cases hz2 : 2 ∣ z
  · obtain ⟨r,pr,ro,val,rA,rB,divides⟩ := quintic_factor_prime (H := H) bh rfl cp oddH nsH
    obtain ⟨missRe,missIm⟩ := quintic_factor_misses_small_powers pr ro g (Or.inl divides) rA rB m hm lt
    have leg : z=(g^10).im.natAbs := by
      rcases prime_power_leg_pair_unique hp op pz unit10 hz hw hr hi t n10 with h|h
      · have ew : 2 ∣ w := h.2.symm ▸ evenIm
        exact (Nat.prime_two.not_dvd_one (co ▸ Nat.dvd_gcd hz2 ew : 2 ∣ 1)).elim
      · exact h.1
    obtain ⟨hu,hv,_,cu,uv⟩ := pair hm
    exact ⟨_,_,r,hv,hu,cu,by simpa only [one_mul] using uv,pr,ro,by rwa [leg,im10],missRe,missIm,fun h => (h hz2).elim⟩
  · have re5 (x : GaussianInt) : (x^5).re=x.re*(x.re^4-10*x.re^2*x.im^2+5*x.im^4) := by
      rw [show x^5=x^2*x^3 by rw [← pow_add],Zsqrtd.re_mul,gaussian_re_double,gaussian_im_double,gaussian_re_cube,gaussian_im_cube]
      ring
    have re10 : (g^10).re=A*F := by
      rw [show g^10=(g^2)^5 by rw [← pow_mul],re5]
    have leg : z=(g^10).re.natAbs := by
      rcases prime_power_leg_pair_unique hp op pz unit10 hz hw hr hi t n10 with h|h
      · exact h.1
      · have : 2 ∣ z := h.1.symm ▸ evenIm
        exact (hz2 this).elim
    have oddRe : Odd (g^10).re.natAbs := by
      rw [re10, Int.natAbs_mul]
      exact oddA.natAbs.mul oddF
    have norm4 : A^2+B^2=(p:ℤ)^4 := by rw [normAB]; ring
    have fiveB : (5:ℤ) ∣ B := ⟨D,bh⟩
    obtain ⟨r,pr,ro,valF,rA,rB,dividesF⟩ := quintic_real_factor_prime hp hp5 cp oddF nsF norm4 fiveB
    obtain ⟨missRe,missIm⟩ := quintic_factor_misses_small_powers pr ro g (Or.inr dividesF) rA rB m hm lt
    have hF0 : F.natAbs ≠ 0 := fun e => Nat.not_odd_zero (e ▸ oddF)
    have hval : Odd (z.factorization r) := by
      rw [leg, re10, Int.natAbs_mul]
      exact extend_odd_valuation rA hF0 valF
    have absDvd (x : ℤ) : r ∣ x.natAbs ↔ (r:ℤ) ∣ x := Int.natAbs_dvd_natAbs (a := (r:ℤ)) (b := x)
    have ha : ¬(r:ℤ) ∣ (g^2).re := fun e => rA ((absDvd A).mpr e)
    have hb : ¬(r:ℤ) ∣ (g^2).im := fun e => rB ((absDvd B).mpr e)
    obtain ⟨hu,hv,_,cu,uv⟩ := pair hm
    have hEq : ((((g^m).re.natAbs : ℤ)^2-((g^m).im.natAbs:ℤ)^2)) = ((g^2)^m).re := by
      have hpoweq : (g^m)^2 = (g^2)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [← hpoweq, gaussian_re_double]
      simp only [Int.natCast_natAbs, sq_abs]
    exact ⟨_,_,r,hv,hu,cu,by simpa only [one_mul] using uv,pr,ro,hval,missRe,missIm,
      fun _ d => (quintic_real_power_nonzero pr ro (g^2) ha hb dividesF m hm lt) (by rwa [hEq] at d)⟩

/-- Both residual radii in the cubic case admit a prime of odd valuation
in the chosen sixth-power leg, with the required nonvanishing residues. -/
private theorem cubic_circle_witness {p m z w : ℕ} (hp : p.Prime) (p4 : p%4=1) (hm : m=1 ∨ m=2)
    (hz : 0<z) (hw : 0<w) (co : z.gcd w=1) (tri : z^2+w^2=((p^3)^2)^2) :
    ∃ U V r : ℕ, 0<V ∧ 0<U ∧ U.gcd V=1 ∧ U^2+V^2=(p^m)^2 ∧ r.Prime ∧ Odd r ∧
      Odd (z.factorization r) ∧ ¬r ∣ U ∧ ¬r ∣ V ∧ (¬2 ∣ z → ¬(r:ℤ) ∣ (U:ℤ)^2-(V:ℤ)^2) := by
  have op : p ≠ 2 := by omega
  have p3 : p ≠ 3 := by omega
  obtain ⟨g,pu,norm⟩ := gaussian_prime_direction hp p4
  have pair {k : ℕ} (hk : 0<k) := gaussian_power_leg_pair hp op (by decide : 0<1) g pu (by simpa using norm) hk
  obtain ⟨hu,hv,_,c1,n1⟩ := pair (by decide : 0<1)
  simp only [pow_one,one_mul] at hu hv c1 n1
  let A := (g^2).re.natAbs
  let B := (g^2).im.natAbs
  obtain ⟨hA,hB,_,c2,n2⟩ := pair (by decide : 0<2)
  change 0<A at hA
  change 0<B at hB
  change A.Coprime B at c2
  change A^2+B^2=(p^2)^2 at n2
  have asq : (A:ℤ)^2=(g^2).re^2 := by simp [A]
  have bsq : (B:ℤ)^2=(g^2).im^2 := by simp [B]
  have bim : B=2*g.re.natAbs*g.im.natAbs := by simp [B,gaussian_im_double,Int.natAbs_mul]
  have db : 2 ∣ B := ⟨_,by rw [bim,mul_assoc]⟩
  have ha : Odd A := Nat.odd_iff.mpr (by
    by_contra ne
    have da : 2 ∣ A := by omega
    exact Nat.prime_two.not_dvd_one (c2.gcd_eq_one ▸ Nat.dvd_gcd da db : 2 ∣ 1))
  have three : 3 ∣ B := by
    have e := congrArg (fun n : ℕ => (n:ZMod 3)) n1
    push_cast at e
    have tab : ∀ u v h : ZMod 3, u^2+v^2=h^2 → u*v=0 := by decide
    have zero := tab _ _ _ e
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [bim,mul_assoc]; push_cast; rw [zero,mul_zero]
  obtain ⟨H,bh⟩ := three
  have he : Even H := ⟨H/2,by omega⟩
  have hH : 0<H := by omega
  have re : (g^6).re.natAbs=A*((A:ℤ)^2-3*(B:ℤ)^2).natAbs := by
    rw [show 6=2*3 by decide,pow_mul,gaussian_re_cube,Int.natAbs_mul,asq,bsq]
  have im : (g^6).im.natAbs=3*B*((A:ℤ)^2-3*(H:ℤ)^2).natAbs := by
    have eq : 3*(g^2).re^2-(g^2).im^2=3*((A:ℤ)^2-3*(H:ℤ)^2) := by rw [← asq,← bsq,bh]; push_cast; ring
    rw [show 6=2*3 by decide,pow_mul,gaussian_im_cube,Int.natAbs_mul,eq,Int.natAbs_mul]
    change B*(3*_) = _
    ring
  obtain ⟨hr6,hi6,unit6,_,n6⟩ := pair (by decide : 0<6)
  have t : z^2+w^2=(p^6)^2 := by simpa only [← pow_mul] using tri
  have pz := prime_circle_unit hp (by decide : 0<6) co t
  have legs := prime_power_leg_pair_unique hp op pz unit6 hz hw hr6 hi6 t n6
  obtain ⟨r,pr,ro,oval,rA,rB,diff⟩ := cubic_orientation_prime hp op p3 ha he hH bh c2 n2
    (legs.elim (fun h => Or.inl (h.1.trans re)) (fun h => Or.inr (h.1.trans im)))
  rcases hm with rfl|rfl
  · refine ⟨_,_,r,hv,hu,c1,by simpa using n1,pr,ro,oval,?_,?_,?_⟩
    · exact fun d => rB (bim ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d 2) _)
    · exact fun d => rB (bim ▸ dvd_mul_of_dvd_right d _)
    · intro _ d
      apply rA
      apply (Int.natAbs_dvd_natAbs (a := (r:ℤ)) (b := (g^2).re)).mpr
      rw [gaussian_re_double]
      simpa only [Int.natCast_natAbs,sq_abs] using d
  · exact ⟨A,B,r,hB,hA,c2,n2,pr,ro,oval,rA,rB,diff⟩

/-- For any two primes, neither p³q nor p⁴q can be a body diagonal,
including when the three edges have a common scale factor. -/
theorem no_prime_cubic_or_fourth_times_prime {p q k a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : k=3 ∨ k=4) (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p^k*q)^2 := by
  intro hg
  have p4 := diagonal_prime_mod_four (i := k) (j := 1) hp hq box (by simpa using hg)
  have cubic {x y z : ℕ} (sm : IsPerfectCuboid x y z) (co : x.gcd (y.gcd z)=1)
      (e : x^2+y^2+z^2=(p^3*q)^2) : False :=
    primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
      (fun _ _ _ _ _ _ => cubic_circle_witness hp p4 (by omega))
  rcases hk with rfl|rfl
  · obtain ⟨x,y,z,k,l,sm,co,hk,k3,hl,l1,e⟩ := primitive_two_prime_subbox (i := 3) (j := 1) hp hq box (by simpa using hg)
    have one : l=1 := by omega
    subst l
    rw [pow_one] at e
    rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
    · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
    · exact no_prime_square_times_prime hp hq sm e
    · exact cubic sm co e
  · obtain ⟨x,y,z,sm,co,e⟩ := fourth_power_times_prime_descent hp hq box hg
    exact cubic sm co e

/-- For primes congruent to 13 or 37 modulo 40, no perfect cuboid at any scale
has body diagonal p^5 times a prime. -/
theorem no_fifth_power_times_prime_of_mod_forty {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (cls : p%40=13 ∨ p%40=37) (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p^5*q)^2 := by
  intro hg
  obtain ⟨x,y,z,k,l,sm,co,hk,k5,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 5) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 by omega) with rfl|rfl|lower|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm e
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm e
  have hp5 : p ≠ 5 := by omega
  have p4 := diagonal_prime_mod_four (i := 5) (j := 1) hp hq box (by simpa using hg)
  apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
  intro m hm lt z w _
  exact quintic_circle_witness hp hp5 p4 hm lt

/-- For every prime p not equal to 5, no perfect cuboid at any scale has body
diagonal p^5 times a prime.  This removes the modulo-40 restriction. -/
theorem no_fifth_power_times_prime {p q a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p^5*q)^2 := by
  intro hg
  have p4 := diagonal_prime_mod_four (i := 5) (j := 1) hp hq box (by simpa using hg)
  obtain ⟨x,y,z,k,l,sm,co,hk,k5,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 5) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 by omega) with rfl|rfl|lower|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm e
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm e
  apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
  intro m hm lt z w _
  exact quintic_circle_witness hp hp5 p4 hm lt

set_option maxRecDepth 4000 in
/-- No perfect cuboid, at any scale, has body diagonal 5^5 times a prime. -/
theorem no_five_fifth_power_times_prime {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (5^5*q)^2 := by
  intro hg
  have hp : Nat.Prime 5 := by decide
  obtain ⟨x,y,z,k,l,sm,co,hk,k5,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 5) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 by omega) with rfl|rfl|lower|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm e
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm e
  apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
  intro m hm lt z w _
  -- The absolute legs of (3+4i)^10 have simple factors 479 and 19 respectively.
  -- Compare with the absolute legs of (3+4i)^m for each residual exponent.
  rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl|rfl
  · apply prime_power_circle_certificate (X := 9653287) (Y := 1476984) (R := 479) (S := 19) (U := 3) (V := 4) <;> decide
  · apply prime_power_circle_certificate (X := 9653287) (Y := 1476984) (R := 479) (S := 19) (U := 7) (V := 24) <;> decide
  · apply prime_power_circle_certificate (X := 9653287) (Y := 1476984) (R := 479) (S := 19) (U := 117) (V := 44) <;> decide
  · apply prime_power_circle_certificate (X := 9653287) (Y := 1476984) (R := 479) (S := 19) (U := 527) (V := 336) <;> decide

set_option maxRecDepth 4000 in
/-- No perfect cuboid, at any scale, has body diagonal 5^6 times a prime.  The two
certificate primes may now depend on the residual exponent: `47` works for `m = 2, 4`
and `17` for `m = 1, 3, 5`, which is what the sixth power needs (no single pair of
primes survives all five residuals). -/
theorem no_five_sixth_power_times_prime {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (5^6*q)^2 := by
  intro hg
  have hp : Nat.Prime 5 := by decide
  obtain ⟨x,y,z,k,l,sm,co,hk,k6,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 6) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 ∨ k=6 by omega) with rfl|rfl|lower|rfl|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm (by simpa using e)
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm (by simpa using e)
  · exact no_five_fifth_power_times_prime hq sm (by simpa using e)
  apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
  intro m hm lt z w _
  -- The absolute legs of (3+4i)^12 are 32125393 and 242017776; each residual exponent
  -- gets its own pair of simple prime factors, missing the corresponding leg of (3+4i)^m.
  rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 by omega) with rfl|rfl|rfl|rfl|rfl
  · apply prime_power_circle_certificate (X := 32125393) (Y := 242017776) (R := 17) (S := 7) (U := 3) (V := 4) <;> decide
  · apply prime_power_circle_certificate (X := 32125393) (Y := 242017776) (R := 47) (S := 11) (U := 7) (V := 24) <;> decide
  · apply prime_power_circle_certificate (X := 32125393) (Y := 242017776) (R := 17) (S := 7) (U := 44) (V := 117) <;> decide
  · apply prime_power_circle_certificate (X := 32125393) (Y := 242017776) (R := 47) (S := 11) (U := 336) (V := 527) <;> decide
  · apply prime_power_circle_certificate (X := 32125393) (Y := 242017776) (R := 17) (S := 7) (U := 237) (V := 3116) <;> decide

set_option maxRecDepth 4000 in
/-- No perfect cuboid, at any scale, has body diagonal 5^7 times a prime.  The legs of
`(2+i)^28` are `5583548873` and `2465133864`; `1231` and `29` are simple prime factors
that miss every residual leg `(3+4i)^m`, `m ≤ 6`. -/
theorem no_five_seventh_power_times_prime {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (5^7*q)^2 := by
  intro hg
  have hp : Nat.Prime 5 := by decide
  obtain ⟨x,y,z,k,l,sm,co,hk,k7,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 7) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 ∨ k=6 ∨ k=7 by omega) with rfl|rfl|lower|rfl|rfl|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm (by simpa using e)
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm (by simpa using e)
  · exact no_five_fifth_power_times_prime hq sm (by simpa using e)
  · exact no_five_sixth_power_times_prime hq sm (by simpa using e)
  apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co e
  intro m hm lt z w _
  rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 3) (V := 4) <;> decide
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 7) (V := 24) <;> decide
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 117) (V := 44) <;> decide
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 527) (V := 336) <;> decide
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 237) (V := 3116) <;> decide
  · apply prime_power_circle_certificate (X := 5583548873) (Y := 2465133864) (R := 1231) (S := 29) (U := 11753) (V := 10296) <;> decide

set_option maxRecDepth 4000 in
/-- No perfect cuboid, at any scale, has body diagonal `5^8` times a prime.  The circle of
radius `5^16` carries the single primitive point `98248054847^2 + 116749235904^2 = 5^32`;
the simple factor `193` of its first leg misses `U`, `V` and `U^2 - V^2` for every residual
leg `(3+4i)^m`, `m ≤ 7`, and `191` (a factor of the second leg) misses `U` and `V`. -/
theorem no_five_eighth_power_times_prime {q a b c : ℕ} (hq : q.Prime) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (5^8*q)^2 := by
  intro hg
  have hp : Nat.Prime 5 := by decide
  obtain ⟨x,y,z,k,l,sm,co,hk,k8,hl,l1,e⟩ :=
    primitive_two_prime_subbox (i := 8) (j := 1) hp hq box (by simpa using hg)
  have one : l=1 := by omega
  subst l
  rw [pow_one] at e
  rcases (show k=1 ∨ k=2 ∨ (k=3 ∨ k=4) ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega)
    with rfl|rfl|lower|rfl|rfl|rfl|rfl
  · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
  · exact no_prime_square_times_prime hp hq sm (by simpa using e)
  · exact no_prime_cubic_or_fourth_times_prime hp hq lower sm (by simpa using e)
  · exact no_five_fifth_power_times_prime hq sm (by simpa using e)
  · exact no_five_sixth_power_times_prime hq sm (by simpa using e)
  · exact no_five_seventh_power_times_prime hq sm (by simpa using e)
  by_cases ne : (5:ℕ) = q
  · subst q
    exact no_prime_power_body hp 9 x y z sm (by simpa only [pow_succ] using e)
  apply primitive_from_circle_certificates_eight hq ne sm co e
  intro m hm lt z w _
  interval_cases m
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 3) (V := 4) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 7) (V := 24) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 44) (V := 117) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 336) (V := 527) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 237) (V := 3116) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 10296) (V := 11753) <;> decide
  · apply prime_power_circle_certificate (X := 98248054847) (Y := 116749235904) (R := 193) (S := 191) (U := 16124) (V := 76443) <;> decide

set_option maxRecDepth 4000 in
/-- For the first three primes equal to one modulo four the cubic and
fourth-power families are excluded even after arbitrary scaling. -/
theorem no_small_prime_cubic_or_fourth {p q k a b c : ℕ} (sp : p=5 ∨ p=13 ∨ p=17) (hq : q.Prime)
    (hk : k=3 ∨ k=4) (box : IsPerfectCuboid a b c) : a^2+b^2+c^2 ≠ (p^k*q)^2 := by
  intro hg
  have hp : p.Prime := by rcases sp with rfl|rfl|rfl <;> decide
  have cubic {x y z : ℕ} (sm : IsPerfectCuboid x y z) (co : x.gcd (y.gcd z)=1)
      (diag : x^2+y^2+z^2=(p^3*q)^2) : False := by
    apply primitive_from_circle_certificates hp hq (by decide) (by decide) sm co diag
    intro m hm lt z w _
    have cases : m=1 ∨ m=2 := by omega
    rcases sp with rfl|rfl|rfl
    · rcases cases with rfl|rfl
      · apply prime_power_circle_certificate (X := 11753) (Y := 10296) (U := 3) (V := 4) (R := 23) (S := 11) <;> decide
      · apply prime_power_circle_certificate (X := 11753) (Y := 10296) (U := 7) (V := 24) (R := 23) (S := 11) <;> decide
    · rcases cases with rfl|rfl
      · apply prime_power_circle_certificate (X := 3455641) (Y := 3369960) (U := 5) (V := 12) (R := 71) (S := 11) <;> decide
      · apply prime_power_circle_certificate (X := 3455641) (Y := 3369960) (U := 119) (V := 120) (R := 71) (S := 11) <;> decide
    · rcases cases with rfl|rfl
      · apply prime_power_circle_certificate (X := 23647519) (Y := 4839120) (U := 15) (V := 8) (R := 191) (S := 11) <;> decide
      · apply prime_power_circle_certificate (X := 23647519) (Y := 4839120) (U := 161) (V := 240) (R := 191) (S := 11) <;> decide
  rcases hk with rfl|rfl
  · obtain ⟨x,y,z,k,l,sm,co,hk,k3,hl,l1,e⟩ := primitive_two_prime_subbox (i := 3) (j := 1) hp hq box (by simpa using hg)
    have one : l=1 := by omega
    subst l
    rw [pow_one] at e
    rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
    · exact no_semiprime_body_diagonal hp hq sm (by simpa using e)
    · exact no_prime_square_times_prime hp hq sm e
    · exact cubic sm co e
  · obtain ⟨x,y,z,sm,co,e⟩ := fourth_power_times_prime_descent hp hq box hg
    exact cubic sm co e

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

set_option maxRecDepth 4000 in
/-- Collecting the five exponent cases: a body diagonal of the shape `p^k*q` with `p`,`q`
prime and `1 ≤ k ≤ 5` cannot occur, at any scale. -/
theorem no_small_prime_power_times_prime {p q k a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^k*q)^2 := by
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · simpa using no_semiprime_body_diagonal hp hq box
  · exact no_prime_square_times_prime hp hq box
  · exact no_prime_cubic_or_fourth_times_prime hp hq (Or.inl rfl) box
  · exact no_prime_cubic_or_fourth_times_prime hp hq (Or.inr rfl) box
  · by_cases h5 : p = 5
    · subst p
      exact no_five_fifth_power_times_prime hq box
    · exact no_fifth_power_times_prime hp hq h5 box

/-- The two bounds together: for a prime `q` the diagonal `p^k*q` is excluded for every
`k ≤ 5`, and for `p = 5` even for every `k ≤ 7`. -/
theorem no_prime_power_upto_seven {p q k a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk0 : 0 < k) (hk : k ≤ 7) (h5 : p = 5 ∨ k ≤ 5) (box : IsPerfectCuboid a b c) :
    a^2+b^2+c^2 ≠ (p^k*q)^2 := by
  rcases h5 with rfl | hk5
  · rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using no_semiprime_body_diagonal hp hq box
    · exact no_prime_square_times_prime hp hq box
    · exact no_prime_cubic_or_fourth_times_prime hp hq (Or.inl rfl) box
    · exact no_prime_cubic_or_fourth_times_prime hp hq (Or.inr rfl) box
    · exact no_five_fifth_power_times_prime hq box
    · exact no_five_sixth_power_times_prime hq box
    · exact no_five_seventh_power_times_prime hq box
  · have hk5' : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    exact no_small_prime_power_times_prime hp hq hk5' box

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
