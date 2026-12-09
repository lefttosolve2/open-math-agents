import Research.CubefullPolynomialValues

/-! A double root of a polynomial difference forces squarefull inputs after a fixed
scaling. Factoring squarefull numbers into squares times cubes gives a uniform
count of order the square root of the input range. The polynomial X² attains
this order, and X³ exhibits the obstruction at a triple root. -/

open Finset Polynomial
namespace CubeCheck

/-- A positive integer is squarefull when each of its prime divisors occurs
with exponent at least two. -/
def Squarefull (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^2 ∣ n

theorem squarefull_power_product {n : ℕ} (pos : 0<n) (full : Squarefull n) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ n=a^2*b^3 := by
  let e := n.factorization
  let A (p : ℕ) := p^(e p/2 - e p%2)
  let B (p : ℕ) := if e p%2=0 then 1 else p
  let P := n.primeFactors
  have prime {p} (hp : p∈P) := (Nat.mem_primeFactors.mp hp).1
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,prod_pos (fun p hp => pow_pos (prime hp).pos _),
    prod_pos (fun p hp => by dsimp [B]; split; decide; exact (prime hp).pos),?_⟩
  rw [← prod_pow,← prod_pow,← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self pos.ne']
  apply prod_congr rfl
  intro p hp
  change p^(e p) = A p^2*B p^3
  have high := ((prime hp).pow_dvd_iff_le_factorization pos.ne').mp (full p hp)
  change 2 ≤ e p at high
  by_cases h : e p%2=0
  · have eq : e p/2*2=e p := by omega
    simp [A,B,h,← pow_mul,eq]
  · have odd : e p%2=1 := by omega
    simp [A,B,odd,← pow_mul,← pow_add]
    congr 1; omega

/-- A double root r of the shifted polynomial produces squarefull inputs
after scaling by the square of its first nonzero Taylor coefficient. -/
theorem squarefull_at_double_root {f g : ℤ[X]} {r x : ℤ}
    (factor : f-C (f.eval r)=(X-C r)^2*g)
    (nonzero : f.eval x ≠ f.eval r) (full : Cubefull (f.eval x - f.eval r).natAbs) :
    Squarefull ((g.eval r).natAbs^2*(x-r).natAbs) := by
  have out : f.eval x - f.eval r = (x-r)^2*g.eval x := by
    simpa using congrArg (fun h : ℤ[X] => h.eval x) factor
  have pos := Int.natAbs_pos.mpr (sub_ne_zero.mpr nonzero)
  rw [out,Int.natAbs_mul,Int.natAbs_pow] at pos full
  intro p hp
  obtain ⟨prime,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  by_cases atroot : p ∣ (g.eval r).natAbs
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd atroot 2) _
  have du := (prime.dvd_mul.mp dv).resolve_left (fun h => atroot (prime.dvd_of_dvd_pow h))
  have np : (x-r).natAbs ≠ 0 := by intro eq; simp [eq] at pos
  have good : ¬p ∣ (g.eval x).natAbs := by
    intro bad
    apply atroot
    rw [← Int.ofNat_dvd_left] at bad ⊢
    have diff := dvd_trans (Int.ofNat_dvd_left.mpr du) (sub_dvd_eval_sub x r g)
    have eq : g.eval x-(g.eval x-g.eval r)=g.eval r := by ring
    exact eq ▸ dvd_sub bad diff
  have big := full p (Nat.mem_primeFactors.mpr ⟨prime,
    dvd_mul_of_dvd_left (dvd_trans du (dvd_pow_self _ (by decide : 2≠0))) _,pos.ne'⟩)
  have sq := ((prime.coprime_iff_not_dvd.mpr good).pow_left 3).dvd_of_dvd_mul_right big
  have high := (prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 np)).mp sq
  rw [Nat.factorization_pow] at high
  change 3 ≤ 2*((x-r).natAbs.factorization p) at high
  exact dvd_mul_of_dvd_right ((prime.pow_dvd_iff_le_factorization np).mpr (show 2 ≤ _ by omega)) _

private noncomputable def squareRoots (T b : ℕ) := (Icc 1 (T^2)).filter fun a => a^2*b^3 ≤ T^2

private theorem squareRoot_card {T b : ℕ} (hb : 0<b) :
    ((squareRoots T b).card:ℝ) ≤ T*(b:ℝ)^(-(3/2):ℝ) := by
  let V : ℝ := T*(b:ℝ)^(-(3/2):ℝ)
  have sub : squareRoots T b ⊆ Icc 1 ⌊V⌋₊ := by
    intro a ha
    obtain ⟨box,small⟩ := mem_filter.mp ha
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp box).1, Nat.le_floor ?_⟩
    have h : (a:ℝ)^2*(b:ℝ)^3 ≤ (T:ℝ)^2 := by exact_mod_cast small
    have root := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (a:ℝ)^2*(b:ℝ)^3) h (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.mul_rpow (by positivity) (by positivity)] at root
    simp only [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)] at root
    norm_num at root
    dsimp [V]
    rw [Real.rpow_neg (Nat.cast_nonneg b),← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hb) _)).mpr root
  have count : (squareRoots T b).card ≤ ⌊V⌋₊ := (card_le_card sub).trans (by simp)
  exact (show ((squareRoots T b).card:ℝ) ≤ ⌊V⌋₊ by exact_mod_cast count).trans (Nat.floor_le (by dsimp [V]; positivity))

theorem squarefull_count (T : ℕ) (S : Finset ℕ)
    (valid : ∀ n∈S, 0<n ∧ n≤T^2 ∧ Squarefull n) :
    (S.card:ℝ) ≤ T*(∑' b:ℕ, (b:ℝ)^(-(3/2):ℝ)) := by
  classical
  let B := Icc 1 (T^2)
  let F := fun b : ℕ => (squareRoots T b).image fun a => a^2*b^3
  have sub : S ⊆ B.biUnion F := by
    intro n hn
    obtain ⟨lo,hi,all⟩ := valid n hn
    obtain ⟨a,b,ha,hb,rfl⟩ := squarefull_power_product lo all
    have ba : a≤a^2 := Nat.le_self_pow (by decide) _
    have bb : b≤b^3 := Nat.le_self_pow (by decide) _
    have xa := ba.trans ((Nat.le_mul_of_pos_right _ (pow_pos hb 3)).trans hi)
    have xb := bb.trans ((Nat.le_mul_of_pos_left _ (pow_pos ha 2)).trans hi)
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,xb⟩,mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,xa⟩,hi⟩,rfl⟩⟩
  have size : S.card ≤ ∑ b ∈ B, (squareRoots T b).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  calc
    (S.card:ℝ) ≤ ∑ b ∈ B, ((squareRoots T b).card:ℝ) := by exact_mod_cast size
    _ ≤ ∑ b ∈ B, (T:ℝ)*(b:ℝ)^(-(3/2):ℝ) :=
      sum_le_sum fun b hb => squareRoot_card (mem_Icc.mp hb).1
    _ = (T:ℝ)*∑ b ∈ B, (b:ℝ)^(-(3/2):ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).sum_le_tsum B
      (fun _ _ => by positivity)) (by positivity)

/-- At a double root, at most a constant times T positive offsets up to T²
can produce a nonzero cubefull difference. -/
theorem double_root_count {f g : ℤ[X]} {r : ℤ}
    (factor : f-C (f.eval r)=(X-C r)^2*g) (simple : g.eval r ≠ 0)
    (T : ℕ) (S : Finset ℕ) (valid : ∀ n ∈ S, 0<n ∧ n≤T^2 ∧
      f.eval (r+n) ≠ f.eval r ∧ Cubefull (f.eval (r+n)-f.eval r).natAbs) :
    (S.card:ℝ) ≤ (g.eval r).natAbs*T*(∑' b:ℕ, (b:ℝ)^(-(3/2):ℝ)) := by
  let D := (g.eval r).natAbs
  have dp : 0<D := Int.natAbs_pos.mpr simple
  let Z := S.image fun n => D^2*n
  have count : Z.card=S.card := card_image_of_injective _ (fun u v e => Nat.eq_of_mul_eq_mul_left (pow_pos dp 2) e)
  have h := squarefull_count (D*T) Z (by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨pos,hi,neq,full⟩ := valid n hn
    exact ⟨Nat.mul_pos (pow_pos dp 2) pos,by simpa only [mul_pow] using Nat.mul_le_mul_left (D^2) hi,
      by simpa [D] using squarefull_at_double_root factor neq full⟩)
  rw [count] at h
  exact_mod_cast h

/-- With zero first derivative, the quadratic Taylor coefficient is half the
second derivative. The quotient has integer coefficients. -/
theorem double_root_factor (f : ℤ[X]) (r : ℤ) (zero : f.derivative.eval r = 0) :
    ∃ g : ℤ[X], f-C (f.eval r)=(X-C r)^2*g ∧ f.derivative.derivative.eval r = 2*g.eval r := by
  obtain ⟨q,fac⟩ := X_sub_C_dvd_sub_C_eval (a:=r) (p:=f)
  have q0 : q.eval r = 0 := by
    have slope := congrArg (fun h : ℤ[X] => h.derivative.eval r) fac
    simpa [derivative_mul,zero] using slope.symm
  obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (a:=r) (p:=q)
  have eq : q=(X-C r)*g := by simpa [q0] using hg
  have factor : f-C (f.eval r)=(X-C r)^2*g := by rw [fac,eq]; ring
  refine ⟨g,factor,?_⟩
  have d := congrArg (fun h : ℤ[X] => h.derivative.derivative.eval r) factor
  simpa [pow_two,derivative_mul,two_mul] using d

/-- The number of nonzero cubefull differences at a double root is bounded
by the second derivative, the square root of the input range, and the
convergent p-series of exponent 3/2. -/
theorem cubefull_count_second_derivative {f : ℤ[X]} {r : ℤ}
    (first : f.derivative.eval r=0) (second : f.derivative.derivative.eval r≠0)
    (T : ℕ) (S : Finset ℕ) (valid : ∀ n ∈ S, 0<n ∧ n≤T^2 ∧
      f.eval (r+n) ≠ f.eval r ∧ Cubefull (f.eval (r+n)-f.eval r).natAbs) :
    2*(S.card:ℝ) ≤ (f.derivative.derivative.eval r).natAbs*T*(∑' b:ℕ, (b:ℝ)^(-(3/2):ℝ)) := by
  obtain ⟨g,hg,twice⟩ := double_root_factor f r first
  have nz : g.eval r ≠ 0 := by rintro eq; apply second; rw [twice,eq]; ring
  have v := double_root_count hg nz T S valid
  rw [twice,Int.natAbs_mul,Nat.cast_mul]
  change 2*(S.card:ℝ) ≤ 2*((g.eval r).natAbs:ℝ)*T*_
  linarith only [v]

/-- The triple root of X³ is a sharp obstruction to any sparse-input bound:
every positive argument gives a cubefull value. -/
theorem cubefull_cube (n : ℕ) : Cubefull (n^3) := by
  intro p hp
  obtain ⟨prime,divides,-⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow divides) 3

/-- In the double-root case the constant is explicit: twice the number of
exceptional inputs is at most 3 |f''(r)| T for inputs up to T squared. -/
theorem double_root_cubefull_bound {f : ℤ[X]} {r : ℤ}
    (first : f.derivative.eval r=0) (second : f.derivative.derivative.eval r≠0)
    (T : ℕ) (S : Finset ℕ) (valid : ∀ n ∈ S, 0<n ∧ n≤T^2 ∧
      f.eval (r+n) ≠ f.eval r ∧ Cubefull (f.eval (r+n)-f.eval r).natAbs) :
    2*S.card ≤ 3*(f.derivative.derivative.eval r).natAbs*T := by
  have h := cubefull_count_second_derivative first second T S valid
  have series := pseries_integral_bound (show -(3/2:ℝ)< -1 by norm_num)
  norm_num at series
  have bound := mul_le_mul_of_nonneg_left series
    (by positivity : (0:ℝ) ≤ (f.derivative.derivative.eval r).natAbs*T)
  exact_mod_cast (h.trans bound).trans_eq
    (show ((f.derivative.derivative.eval r).natAbs:ℝ)*T*3 = 3*(f.derivative.derivative.eval r).natAbs*T by ring)

/-- The square-root order for a double root is attained by f(X)=X².
Its square inputs already give T cubefull values through input T². -/
theorem quadratic_order_sharp (T : ℕ) : ∃ S : Finset ℕ, S.card=T ∧
    ∀ n∈S, 0<n ∧ n≤T^2 ∧ Cubefull (n^2) := by
  refine ⟨(Icc 1 T).image (fun j : ℕ => j^2),?_,?_⟩
  · have inj : Function.Injective (fun j : ℕ => j^2) := by
      intro a b e
      apply le_antisymm
      · by_contra! h
        exact (Nat.pow_lt_pow_left h (by decide : 2≠0)).ne e.symm
      · by_contra! h
        exact (Nat.pow_lt_pow_left h (by decide : 2≠0)).ne e
    rw [card_image_of_injective _ inj]
    simp
  intro n hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  obtain ⟨pos,hi⟩ := mem_Icc.mp hj
  refine ⟨pow_pos pos _,Nat.pow_le_pow_left hi _,?_⟩
  rw [show (j^2)^2=j^4 by ring]
  intro p hp
  obtain ⟨prime,dvd,-⟩ := Nat.mem_primeFactors.mp hp
  exact dvd_trans (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow dvd) 3) (pow_dvd_pow _ (by decide : 3≤4))

end CubeCheck
#print axioms CubeCheck.squarefull_power_product
#print axioms CubeCheck.squarefull_at_double_root

#print axioms CubeCheck.double_root_count

#print axioms CubeCheck.cubefull_count_second_derivative
#print axioms CubeCheck.cubefull_cube

#print axioms CubeCheck.double_root_cubefull_bound
#print axioms CubeCheck.quadratic_order_sharp
