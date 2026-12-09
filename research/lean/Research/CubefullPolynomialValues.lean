import Research.CubefullFactorization

/-!
# Cubefull neighbors of cubes and cubefull polynomial differences

Every cubefull neighbor of a cube with base `a ≥ 2` forces either `27(a-1)`
or `27(a+1)` to be cubefull. Counting cube–fourth-power–fifth-power products
bounds the number of such cubes up to `T^9` by `80*T`. Examining cubes modulo
27 shows that the shifted base is cubefull or nine times a cubefull integer,
improving the bound to `30*T` for every positive T.

More generally, for a fixed integer polynomial f and a simple root r of
`f(X)-f(r)`, a cubefull nonzero difference `f(x)-f(r)` forces
`|f'(r)|^3 * |x-r|` to be cubefull. At most `10*|f'(r)|*T` positive inputs
`n ≤ T^3` can therefore give such a difference at `x = r+n`. A second bound
uses `10 * 3^k * T` when the derivative has k distinct prime divisors.
-/

open Finset Polynomial

namespace CubeCheck

private def roots (X b c : ℕ) := (Icc 1 X).filter (fun a => a^3*b^4*c^5 ≤ X)

private theorem root_bound {X b c a : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : a^3*b^4*c^5 ≤ X) :
    (a : ℝ) ≤ (X:ℝ)^(1/3:ℝ) * (b:ℝ)^(-(4/3):ℝ) * (c:ℝ)^(-(5/3):ℝ) := by
  have hreal : (a:ℝ)^3*(b:ℝ)^4*(c:ℝ)^5 ≤ X := by exact_mod_cast h
  have hroot := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (a:ℝ)^3*(b:ℝ)^4*(c:ℝ)^5) hreal (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hroot
  simp only [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hroot
  norm_num at hroot
  rw [Real.rpow_neg (Nat.cast_nonneg b),Real.rpow_neg (Nat.cast_nonneg c),← div_eq_mul_inv,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hc) _)).mpr
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hb) _)).mpr
  rw [mul_right_comm]
  exact hroot

private theorem root_count {X b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    ((roots X b c).card : ℝ) ≤ (X:ℝ)^(1/3:ℝ) * (b:ℝ)^(-(4/3):ℝ) * (c:ℝ)^(-(5/3):ℝ) := by
  let R : ℝ := (X:ℝ)^(1/3:ℝ) * (b:ℝ)^(-(4/3):ℝ) * (c:ℝ)^(-(5/3):ℝ)
  have sub : roots X b c ⊆ Icc 1 ⌊R⌋₊ := by
    intro a ha
    obtain ⟨inbox, h⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp inbox).1,Nat.le_floor (root_bound hb hc h)⟩
  have le : (roots X b c).card ≤ ⌊R⌋₊ := (card_le_card sub).trans (by simp)
  refine (show ((roots X b c).card:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast le).trans (Nat.floor_le ?_)
  dsimp [R]; positivity

/-- An upper bound for any set of positive numbers up to X with a representation
as a cube times a fourth power times a fifth power. -/
theorem power_product_count (X : ℕ) (S : Finset ℕ)
    (rep : ∀ n ∈ S, n ≤ X ∧ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n=a^3*b^4*c^5) :
    (S.card:ℝ) ≤ (X:ℝ)^(1/3:ℝ) * (∑' b : ℕ, (b:ℝ)^(-(4/3):ℝ)) *
      (∑' c : ℕ, (c:ℝ)^(-(5/3):ℝ)) := by
  let B := Icc 1 X
  let F := fun b c : ℕ => (roots X b c).image (fun a => a^3*b^4*c^5)
  have sub : S ⊆ B.biUnion (fun b => B.biUnion (F b)) := by
    intro n hn
    obtain ⟨lim,a,b,c,ha,hb,hc,rfl⟩ := rep n hn
    have ha' : a ≤ a^3 := Nat.le_self_pow (by decide) a
    have hb' : b ≤ b^4 := Nat.le_self_pow (by decide) b
    have hc' : c ≤ c^5 := Nat.le_self_pow (by decide) c
    have pa : 0 < a^3 := pow_pos ha _
    have pb : 0 < b^4 := pow_pos hb _
    have pc : 0 < c^5 := pow_pos hc _
    have hpair : a^3*b^4 ≤ a^3*b^4*c^5 := Nat.le_mul_of_pos_right _ pc
    have bX := hb'.trans ((Nat.le_mul_of_pos_left _ pa).trans (hpair.trans lim))
    have aX := ha'.trans ((Nat.le_mul_of_pos_right _ pb).trans (hpair.trans lim))
    have cX := hc'.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pb)).trans lim)
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,bX⟩,mem_biUnion.mpr ⟨c,mem_Icc.mpr ⟨hc,cX⟩,
      mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,aX⟩,lim⟩,rfl⟩⟩⟩
  have hsum : S.card ≤ ∑ b ∈ B, ∑ c ∈ B, (roots X b c).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun b _ =>
      card_biUnion_le.trans (sum_le_sum fun c _ => card_image_le)))
  have extend (w : ℝ) (hw : w < -1) : ∑ b ∈ B, (b:ℝ)^w ≤ ∑' b : ℕ, (b:ℝ)^w :=
    (Real.summable_nat_rpow.mpr hw).sum_le_tsum B fun b _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    (S.card:ℝ) ≤ ∑ b ∈ B, ∑ c ∈ B, ((roots X b c).card:ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ b ∈ B, ∑ c ∈ B, (X:ℝ)^(1/3:ℝ) * (b:ℝ)^(-(4/3):ℝ) * (c:ℝ)^(-(5/3):ℝ) := by
      exact sum_le_sum fun b hb => sum_le_sum fun c hc => root_count (mem_Icc.mp hb).1 (mem_Icc.mp hc).1
    _ = (X:ℝ)^(1/3:ℝ) * (∑ b ∈ B, (b:ℝ)^(-(4/3):ℝ)) * (∑ c ∈ B, (c:ℝ)^(-(5/3):ℝ)) := by
      simp only [mul_sum, sum_mul]
      exact sum_comm
    _ ≤ _ := by gcongr <;> exact extend _ (by norm_num)



private theorem scale_of_common_support {D u v : ℕ} (pos : 0 < u*v)
    (common : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p ∣ D)
    (whole : Cubefull (u*v)) : Cubefull (D^3*u) := by
  intro p hp
  obtain ⟨prime,divides,-⟩ := Nat.mem_primeFactors.mp hp
  by_cases factor : p ∣ D
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd factor 3) _
  have du := (prime.dvd_mul.mp divides).resolve_left (fun h => factor (prime.dvd_of_dvd_pow h))
  have dv : ¬p ∣ v := fun h => factor (common p prime du h)
  have full := whole p (Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_left du _,pos.ne'⟩)
  exact dvd_mul_of_dvd_right (((prime.coprime_iff_not_dvd.mpr dv).pow_left 3).dvd_of_dvd_mul_right full) _

/-- The common prime factors of `x-r` and the polynomial difference quotient
all divide the derivative at `r`. Thus a cubefull nonzero difference forces
a cubefull number at the input after scaling by the cube of this derivative. -/
theorem cubefull_input_of_polynomial_difference (f : ℤ[X]) (r x : ℤ)
    (hne : f.eval x ≠ f.eval r) (full : Cubefull (f.eval x - f.eval r).natAbs) :
    Cubefull ((f.derivative.eval r).natAbs^3 * (x-r).natAbs) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (a:=r) (p:=f)
  have output : f.eval x - f.eval r = (x-r)*q.eval x := by
    simpa using congrArg (fun g : ℤ[X] => g.eval x) hq
  have slope : f.derivative.eval r = q.eval r := by
    simpa [derivative_mul] using congrArg (fun g : ℤ[X] => g.derivative.eval r) hq
  have pos := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  rw [output,Int.natAbs_mul] at full pos
  apply scale_of_common_support pos _ full
  intro p _ hu hv
  have hu' := Int.ofNat_dvd_left.mpr hu
  have hv' := Int.ofNat_dvd_left.mpr hv
  have d := dvd_trans hu' (sub_dvd_eval_sub x r q)
  rw [slope,← Int.ofNat_dvd_left]
  have close : q.eval x - (q.eval x - q.eval r) = q.eval r := by ring
  exact close ▸ (dvd_sub hv' d)

private theorem supported_at_three {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (common : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p = 3)
    (whole : Cubefull (u*v)) : Cubefull (27*u) :=
  scale_of_common_support (D:=3) (Nat.mul_pos hu hv)
    (fun p prime du dv => by rw [common p prime du dv]) whole

/-- If the predecessor of a cube is cubefull, so is 27 times the predecessor of its base. -/
theorem cubefull_below_cube {a : ℕ} (ha : 1 < a) (h : Cubefull (a^3-1)) :
    Cubefull (27*(a-1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  let q := k*(k+3)+3
  have fac : (1+k)^3 = k*q+1 := by dsimp [q]; ring
  have w : Cubefull (k*q) := by simpa [fac] using h
  have du := supported_at_three (by omega : 0 < k) (by dsimp [q]; omega : 0 < q) (v:=q) (fun p prime d1 d2 => by
    have d3 : p ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d1 (k+3))).mpr d2
    exact ((Nat.dvd_prime Nat.prime_three).mp d3).resolve_left prime.ne_one) w
  simpa using du

/-- The same descent holds above a cube, using the successor of the base. -/
theorem cubefull_above_cube {a : ℕ} (ha : 2 ≤ a) (h : Cubefull (a^3+1)) :
    Cubefull (27*(a+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  let q := k*(k+3)+3
  have fac : (2+k)^3+1 = (k+3)*q := by dsimp [q]; ring
  have w : Cubefull ((k+3)*q) := fac ▸ h
  have du := supported_at_three (by omega : 0 < k+3) (by dsimp [q]; omega : 0 < q) (v:=q) (fun p prime d1 d2 => by
    have d3 : p ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d1 k)).mpr d2
    exact ((Nat.dvd_prime Nat.prime_three).mp d3).resolve_left prime.ne_one) w
  convert du using 1
  omega


/-- Bases up to `K` whose cube has a positive cubefull neighbor. -/
noncomputable def cubeNeighborBases (K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 K).filter fun a => Cubefull (a^3-1) ∨ Cubefull (a^3+1)

private theorem roots_injection_bound (K : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (inj : Set.InjOn f (↑S : Set ℕ))
    (valid : ∀ a ∈ S, 0 < f a ∧ f a ≤ 27*(K+1) ∧ Cubefull (f a)) :
    (S.card:ℝ) ≤ (↑(27*(K+1):ℕ):ℝ)^(1/3:ℝ) * (∑' b : ℕ, (b:ℝ)^(-(4/3):ℝ)) *
      (∑' c : ℕ, (c:ℝ)^(-(5/3):ℝ)) := by
  rw [← Finset.card_image_of_injOn inj]
  apply power_product_count
  intro n hn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨pos,le,full⟩ := valid a ha
  exact ⟨le,exists_power_product pos full⟩

/-- The bases up to K whose perfect cube has a cubefull neighbor number at
most twice the cube root of 27(K+1) times two convergent p-series. -/
theorem cube_neighbor_base_count (K : ℕ) :
    ((cubeNeighborBases K).card:ℝ) ≤
      2 * (↑(27*(K+1):ℕ):ℝ)^(1/3:ℝ) * (∑' b : ℕ, (b:ℝ)^(-(4/3):ℝ)) *
        (∑' c : ℕ, (c:ℝ)^(-(5/3):ℝ)) := by
  classical
  let B := Icc 2 K
  let L := B.filter (fun a => Cubefull (a^3-1))
  let R := B.filter (fun a => Cubefull (a^3+1))
  have same : cubeNeighborBases K = L ∪ R := by
    ext a
    simp [cubeNeighborBases,L,R,B,and_or_left]
  have lb := roots_injection_bound K L (fun a => 27*(a-1)) (by
    intro a ha b hb eq
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
    dsimp at eq; omega) (by
    intro a ha
    obtain ⟨hx,hf⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    exact ⟨by omega,by omega,cubefull_below_cube lo hf⟩)
  have rb := roots_injection_bound K R (fun a => 27*(a+1)) (by
    intro a ha b hb eq; dsimp at eq; omega) (by
    intro a ha
    obtain ⟨hx,hf⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    exact ⟨by omega,by omega,cubefull_above_cube lo hf⟩)
  rw [same]
  have union : (↑(L ∪ R).card:ℝ) ≤ (L.card:ℝ) + (R.card:ℝ) := by exact_mod_cast card_union_le L R
  linarith

/-- Among cubes up to T^9 the number with a cubefull neighbor is O(T),
with an absolute constant independent of T. -/
theorem cube_neighbor_ninth_power_bound (T : ℕ) (hT : 0 < T) :
    ((cubeNeighborBases (T^3)).card:ℝ) ≤
      8 * T * (∑' b : ℕ, (b:ℝ)^(-(4/3):ℝ)) * (∑' c : ℕ, (c:ℝ)^(-(5/3):ℝ)) := by
  have p : 1 ≤ T^3 := Nat.one_le_pow _ _ hT
  have bound : (27 * (T^3+1):ℝ) ≤ (4*T)^3 := by nlinarith [show (1:ℝ) ≤ (T:ℝ)^3 by exact_mod_cast p]
  have r := Real.rpow_le_rpow (by positivity) bound (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast (4*T:ℝ) 3,← Real.rpow_mul (by positivity)] at r
  norm_num at r
  have h := cube_neighbor_base_count (T^3)
  push_cast at h
  refine h.trans ?_
  have scale : 2 * (27 * ((T:ℝ)^3+1))^(1/3:ℝ) ≤ 8 * (T:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (tsum_nonneg fun _ => by positivity)) (tsum_nonneg fun _ => by positivity)

/-- The decreasing-integral bound for a p-series below exponent minus one. -/
theorem pseries_integral_bound {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n:ℝ)^s) ≤ 1 - 1/(s+1) := by
  let f := fun x : ℝ => x^s
  have hanti : AntitoneOn f (Set.Ici (1:ℝ)) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
  have tail := AntitoneOn.tsum_comp_add_le_integral (f:=f) 1 (by simpa using hanti)
    (by simpa [f] using (integrableOn_Ioi_rpow_of_lt hs zero_lt_one))
    (fun t ht => by
      have hp : (1:ℝ) < t := by simpa only [Set.mem_Ioi, Nat.cast_one] using ht
      exact Real.rpow_nonneg (lt_trans zero_lt_one hp).le _)
  dsimp [f] at tail
  rw [show ((1:ℕ):ℝ) = 1 by norm_num,integral_Ioi_rpow_of_lt hs zero_lt_one,Real.one_rpow] at tail
  have decomp := (Real.summable_nat_rpow.mpr hs).sum_add_tsum_nat_add 2
  simp [Finset.sum_range_succ,Real.zero_rpow (show s ≠ 0 by linarith)] at decomp
  norm_num [Nat.add_assoc] at tail
  rw [← decomp, sub_eq_add_neg]
  exact add_le_add (le_refl 1) (by simpa only [neg_div] using tail)

/-- At most `80*T` perfect cubes from 8 through `T^9` have a cubefull neighbor. -/
theorem at_most_eighty_mul_cube_neighbors (T : ℕ) (hT : 0 < T) :
    (cubeNeighborBases (T^3)).card ≤ 80*T := by
  have b : (∑' n : ℕ, (n:ℝ)^(-(4/3):ℝ)) ≤ 4 := by
    have h := pseries_integral_bound (show -(4/3:ℝ) < -1 by norm_num)
    norm_num at h ⊢; exact h
  have c : (∑' n : ℕ, (n:ℝ)^(-(5/3):ℝ)) ≤ 5/2 := by
    have h := pseries_integral_bound (show -(5/3:ℝ) < -1 by norm_num)
    norm_num at h ⊢; exact h
  have step := cube_neighbor_ninth_power_bound T hT
  have one := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 8*T)
  have pos : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-(5/3):ℝ) := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have two := mul_le_mul_of_nonneg_right one pos
  have three := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 8*T*4)
  exact_mod_cast (step.trans (two.trans three)).trans_eq (show (8*(T:ℝ)*4)*(5/2) = 80*T by ring)


/-- A simple root gives a uniform counting bound that depends only on the
absolute derivative at that root. Here `r` need not be a root of `f` itself:
we count nonzero differences from the fixed value `f(r)`. -/
theorem polynomial_cubefull_count {f : ℤ[X]} {r : ℤ} (hderiv : f.derivative.eval r ≠ 0)
    (T : ℕ) (S : Finset ℕ) (valid : ∀ n ∈ S, 0 < n ∧ n ≤ T^3 ∧
      f.eval (r+n) ≠ f.eval r ∧ Cubefull (f.eval (r+n) - f.eval r).natAbs) :
    S.card ≤ 10*(f.derivative.eval r).natAbs*T := by
  let D := (f.derivative.eval r).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hderiv
  let Z := S.image (fun n => D^3*n)
  have card : Z.card = S.card := Finset.card_image_of_injective S (fun x y e =>
    Nat.eq_of_mul_eq_mul_left (pow_pos hD 3) e)
  have upper := power_product_count ((D*T)^3) Z (by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨npos,le,diff,full⟩ := valid n hn
    have res := cubefull_input_of_polynomial_difference f r (r+n) diff full
    have full' : Cubefull (D^3*n) := by simpa [D] using res
    refine ⟨by simpa only [mul_pow] using Nat.mul_le_mul_left (D^3) le,?_⟩
    exact exists_power_product (Nat.mul_pos (pow_pos hD 3) npos) full')
  rw [card] at upper
  push_cast at upper
  rw [← Real.rpow_natCast ((D:ℝ)*T) 3,← Real.rpow_mul (by positivity)] at upper
  norm_num at upper
  have cb := pseries_integral_bound (show -(4/3:ℝ) < -1 by norm_num)
  have cc := pseries_integral_bound (show -(5/3:ℝ) < -1 by norm_num)
  norm_num at cb cc
  have nc : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-(5/3):ℝ) := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cb (by positivity : (0:ℝ) ≤ (D:ℝ)*T)) nc
  have b := mul_le_mul_of_nonneg_left cc (by positivity : (0:ℝ) ≤ (D:ℝ)*T*4)
  exact_mod_cast (upper.trans (a.trans b)).trans_eq (show ((D:ℝ)*T*4)*(5/2) = 10*D*T by ring)

/-- Candidate inputs up to X with all prime factors outside P occurring to at
least the third power. -/
noncomputable def fullOutside (P : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n => ∀ q ∈ n.primeFactors, q ∉ P → q^3 ∣ n

private theorem insert_fullOutside {P : Finset ℕ} {p : ℕ} (prime : p.Prime) (X : ℕ) :
    (fullOutside (insert p P) X).card ≤ 3*(fullOutside P X).card := by
  classical
  let V := fullOutside P X
  have sub : fullOutside (insert p P) X ⊆ (V ∪ V.image (fun x => p*x)) ∪ V.image (fun x => p^2*x) := by
    intro n hn
    obtain ⟨box,all⟩ := mem_filter.mp hn
    have pos : 0 < n := (mem_Icc.mp box).1
    by_cases good : p ∣ n → p^3 ∣ n
    · apply mem_union_left; apply mem_union_left; apply mem_filter.mpr
      refine ⟨box,fun q hq outside => ?_⟩
      by_cases eq : q=p
      · subst q; exact good (Nat.mem_primeFactors.mp hq).2.1
      · exact all q hq (by simp [eq,outside])
    push Not at good
    let m := n / p^(n.factorization p)
    have mp : 0 < m := Nat.ordCompl_pos p pos.ne'
    have product : p^(n.factorization p)*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have vmem : m ∈ V := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨mp,(Nat.ordCompl_le n p).trans (mem_Icc.mp box).2⟩,?_⟩
      intro q hq outside
      obtain ⟨hqprime,qd,-⟩ := Nat.mem_primeFactors.mp hq
      have eq : q ≠ p := by
        rintro rfl
        exact Nat.not_dvd_ordCompl prime pos.ne' qd
      have qn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime,product ▸ dvd_mul_of_dvd_right qd _,pos.ne'⟩
      have big := all q qn (by simp [eq,outside])
      have neutral : (q^3).Coprime (p^(n.factorization p)) := ((Nat.coprime_primes hqprime prime).mpr eq).pow_left 3 |>.pow_right _
      exact neutral.dvd_of_dvd_mul_left (by rw [product]; exact big)
    have nonzero := (prime.pow_dvd_iff_le_factorization pos.ne').mp (show p^1 ∣ n by simpa using good.1)
    have small : ¬3 ≤ n.factorization p := fun le => good.2 ((prime.pow_dvd_iff_le_factorization pos.ne').mpr le)
    rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by omega) with e | e
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m,vmem,by simpa only [e,pow_one] using product⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨m,vmem,by simpa only [e] using product⟩)
  have a := card_le_card sub
  have b := card_union_le (V ∪ V.image (fun x => p*x)) (V.image (fun x => p^2*x))
  have c := card_union_le V (V.image (fun x => p*x))
  have d : (V.image (fun x => p*x)).card ≤ V.card := card_image_le
  have e : (V.image (fun x => p^2*x)).card ≤ V.card := card_image_le
  change _ ≤ 3*V.card
  omega

/-- Uniform in the sizes of the exceptional primes: at most three choices
per prime are necessary, corresponding to exponents one, two, or unrestricted
cubefull divisibility. -/
theorem fullOutside_count (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime) (T : ℕ) :
    (fullOutside P (T^3)).card ≤ 10 * 3^P.card * T := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,mul_one]
    have h := polynomial_cubefull_count (f:=(X:ℤ[X])) (r:=0) (by simp) T (fullOutside ∅ (T^3)) (by
      intro n hn
      obtain ⟨box,good⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp box
      refine ⟨lo,hi,by simp [Nat.ne_of_gt lo],?_⟩
      simpa using (show Cubefull n from fun q hq => good q hq (by simp)))
    simpa using h
  | @insert p P fresh ih =>
    have h := ih (fun q hq => prime q (mem_insert_of_mem hq))
    have k := insert_fullOutside (P:=P) (prime p (mem_insert_self _ _)) (T^3)
    rw [card_insert_of_notMem fresh,pow_succ]
    exact k.trans ((Nat.mul_le_mul_left 3 h).trans_eq (by ring))

/-- The cubefull-value bound only needs the number of distinct primes in the
derivative. Their sizes and multiplicities do not enter the bound. -/
theorem polynomial_cubefull_count_by_support {f : ℤ[X]} {r : ℤ} (hderiv : f.derivative.eval r ≠ 0)
    (T : ℕ) (S : Finset ℕ) (valid : ∀ n ∈ S, 0 < n ∧ n ≤ T^3 ∧
      f.eval (r+n) ≠ f.eval r ∧ Cubefull (f.eval (r+n)-f.eval r).natAbs) :
    S.card ≤ 10 * 3^(f.derivative.eval r).natAbs.primeFactors.card * T := by
  let D := (f.derivative.eval r).natAbs
  have dp : 0 < D := Int.natAbs_pos.mpr hderiv
  have sub : S ⊆ fullOutside D.primeFactors (T^3) := by
    intro n hn
    obtain ⟨lo,hi,diff,full⟩ := valid n hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,fun q hq miss => ?_⟩
    obtain ⟨qp,qn,-⟩ := Nat.mem_primeFactors.mp hq
    have cop := qp.coprime_iff_not_dvd.mpr (fun h => miss (Nat.mem_primeFactors.mpr ⟨qp,h,dp.ne'⟩))
    have h : Cubefull (D^3*n) := by simpa [D] using cubefull_input_of_polynomial_difference f r (r+n) diff full
    have qr := h q (Nat.mem_primeFactors.mpr ⟨qp,dvd_mul_of_dvd_right qn _,by positivity⟩)
    exact (cop.pow_left 3 |>.pow_right 3).dvd_of_dvd_mul_left qr
  exact (card_le_card sub).trans (fullOutside_count _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1) _)

/-- If the only exceptional prime p occurs to exponent at least two whenever
it divides u, then u is cubefull or p squared times a positive cubefull integer. -/
theorem cubefull_or_square_mul_of_scaled {p u : ℕ} (prime : p.Prime) (pos : 0 < u)
    (scaled : Cubefull (p^3*u)) (high : p ∣ u → p^2 ∣ u) :
    Cubefull u ∨ ∃ v, 0<v ∧ u=p^2*v ∧ Cubefull v := by
  have other {q : ℕ} (qp : q.Prime) (different : q ≠ p) (du : q ∣ u) : q^3 ∣ u := by
    have all := scaled q (Nat.mem_primeFactors.mpr ⟨qp,dvd_mul_of_dvd_right du _,(Nat.mul_pos (pow_pos prime.pos _) pos).ne'⟩)
    exact (((Nat.coprime_primes qp prime).mpr different).pow_left 3 |>.pow_right 3).dvd_of_dvd_mul_left all
  by_cases ok : p ∣ u → p^3 ∣ u
  · left
    intro q hq
    obtain ⟨pr,du,-⟩ := Nat.mem_primeFactors.mp hq
    by_cases e : q=p
    · subst q; exact ok du
    exact other pr e du
  push Not at ok
  obtain ⟨v,hv⟩ := high ok.1
  right
  have vp : v ≠ 0 := fun h => pos.ne' (by simpa only [h,mul_zero] using hv)
  refine ⟨v,Nat.pos_of_ne_zero vp,hv,?_⟩
  intro q hq
  obtain ⟨qp,dv,-⟩ := Nat.mem_primeFactors.mp hq
  have diff : q ≠ p := by
    rintro rfl
    apply ok.2
    obtain ⟨w,rfl⟩ := dv
    exact ⟨w,by rw [hv]; ring⟩
  have du : q ∣ u := hv ▸ dvd_mul_of_dvd_right dv _
  exact (((Nat.coprime_primes qp prime).mpr diff).pow_left 3 |>.pow_right 2).dvd_of_dvd_mul_left (hv ▸ other qp diff du)

private theorem cube_mod_nine {a : ℕ} (h : a^3 % 27 = 1 ∨ a^3 % 27 = 26) :
    (a^3 % 27 = 1 → a % 9 = 1) ∧ (a^3 % 27 = 26 → a % 9 = 8) := by
  rw [Nat.pow_mod] at h ⊢
  have bound := Nat.mod_lt a (by decide : 0 < 27)
  have e : a%9 = a%27%9 := by omega
  rw [e]
  generalize a % 27 = r at *
  interval_cases r <;> norm_num at *

/-- A cubefull predecessor of a cube forces the base minus one to be cubefull
or nine times a positive cubefull integer. -/
theorem cube_predecessor_base {a : ℕ} (ha : 1<a) (h : Cubefull (a^3-1)) :
    Cubefull (a-1) ∨ ∃ v, 0<v ∧ a-1=9*v ∧ Cubefull v := by
  apply cubefull_or_square_mul_of_scaled Nat.prime_three (by omega) (cubefull_below_cube ha h)
  intro three
  obtain ⟨k,he⟩ := three
  have eq : a = 3*k+1 := by omega
  have form : a^3 = 3*(9*k^3+9*k^2+3*k)+1 := by rw [eq]; ring
  have d : 3 ∣ a^3-1 := ⟨9*k^3+9*k^2+3*k, by rw [form]; omega⟩
  have ap : 0 < a^3-1 := by have hle : a ≤ a^3 := Nat.le_self_pow (by decide) a; omega
  have cube := h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,ap.ne'⟩)
  norm_num at cube
  have e : a^3%27 = 1 := by omega
  have rem := (cube_mod_nine (Or.inl e)).1 e
  omega

/-- The successor of the base satisfies the same dichotomy when the successor
of its cube is cubefull. -/
theorem cube_successor_base {a : ℕ} (ha : 2≤a) (h : Cubefull (a^3+1)) :
    Cubefull (a+1) ∨ ∃ v, 0<v ∧ a+1=9*v ∧ Cubefull v := by
  apply cubefull_or_square_mul_of_scaled Nat.prime_three (by omega) (cubefull_above_cube ha h)
  intro three
  have eq : a=3*(a/3)+2 := by omega
  have form : a^3+1 = 3*(9*(a/3)^3+18*(a/3)^2+12*(a/3)+3) := by
    nth_rw 1 [eq]; ring
  have d : 3 ∣ a^3+1 := ⟨_,form⟩
  have cube := h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,by positivity⟩)
  norm_num at cube
  have e : a^3%27 = 26 := by omega
  have rem := (cube_mod_nine (Or.inr e)).2 e
  omega


/-- The number of positive cubefull integers up to X is at most ten times
the real cube root of X, including when X is not a perfect cube. -/
theorem cubefull_count_real (X : ℕ) :
    ((fullOutside ∅ X).card : ℝ) ≤ 10*(X:ℝ)^(1/3:ℝ) := by
  have b := pseries_integral_bound (show -(4/3:ℝ) < -1 by norm_num)
  have c := pseries_integral_bound (show -(5/3:ℝ) < -1 by norm_num)
  norm_num at b c
  have upper := power_product_count X (fullOutside ∅ X) (by
    intro n hn
    obtain ⟨box,good⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp box
    exact ⟨hi,exists_power_product lo (fun q hq => good q hq (by simp))⟩)
  have pos : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-(5/3):ℝ) := tsum_nonneg fun _ => by positivity
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (X:ℝ)^(1/3:ℝ))) pos
  have e := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (X:ℝ)^(1/3:ℝ)*4)
  linarith

/-- If a base has at least one adjacent integer of the form v or d*v with
v cubefull and d ≥ 9, then there are at most 30*T such bases up to T^3. -/
theorem shifted_cubefull_count (T d : ℕ) (hT : 0<T) (hd : 9≤d) (S : Finset ℕ)
    (valid : ∀ a ∈ S, 2≤a ∧ a≤T^3 ∧ ∃ u, (u=a-1 ∨ u=a+1) ∧
      (Cubefull u ∨ ∃ v, 0<v ∧ u=d*v ∧ Cubefull v)) : S.card ≤ 30*T := by
  classical
  let K := T^3
  let B := fullOutside ∅ K
  let C := fullOutside ∅ (K/9)
  let U := B ∪ C.image (fun x => d*x)
  have into {u : ℕ} (pos : 0<u) (bound : u≤K)
      (full : Cubefull u ∨ ∃ v, 0<v ∧ u=d*v ∧ Cubefull v) : u∈U := by
    rcases full with yes | ⟨v,hv,rfl,yes⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,bound⟩,fun q hq _ => yes q hq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hv,by have h := Nat.mul_le_mul_right v hd; omega⟩, fun q hq _ => yes q hq⟩,rfl⟩)
  have contained : S ⊆ (U.image (·+1) ∪ U.image (·-1)) ∪ {K} := by
    intro a ha
    obtain ⟨lo,hi,u,side,shape⟩ := valid a ha
    change a≤K at hi
    by_cases edge : a=K
    · exact mem_union_right _ (by simp [edge])
    apply mem_union_left
    rcases side with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨a-1,into (by omega) (by omega) shape,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a+1,into (by omega) (by omega) shape,by omega⟩)
  have b : B.card ≤ 10*T := by simpa [B,K] using fullOutside_count ∅ (by simp) T
  have small : 8*(K/9) < T^3 := by have pos : 0<K := pow_pos hT 3; change _ < K; omega
  have hp : ((K/9 : ℕ):ℝ) < ((T:ℝ)/2)^3 := by
    have hs : 8*((K/9 : ℕ):ℝ) < (T:ℝ)^3 := by exact_mod_cast small
    linarith
  have hr := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ ((K/9 : ℕ):ℝ)) hp (by norm_num : (0:ℝ)<1/3)
  rw [← Real.rpow_natCast ((T:ℝ)/2) 3,← Real.rpow_mul (by positivity)] at hr
  norm_num at hr
  have c : C.card < 5*T := by
    have h := cubefull_count_real (K/9)
    change ((C.card : ℕ):ℝ) ≤ _ at h
    exact_mod_cast (show (C.card:ℝ) < 5*(T:ℝ) by linarith)
  have hu := card_union_le B (C.image (fun x => d*x))
  have v : (C.image (fun x => d*x)).card ≤ C.card := card_image_le
  have sum := card_le_card contained
  have s1 := card_union_le (U.image (·+1) ∪ U.image (·-1)) {K}
  have s2 := card_union_le (U.image (·+1)) (U.image (·-1))
  have s3 : (U.image (·+1)).card ≤ U.card := card_image_le
  have s4 : (U.image (·-1)).card ≤ U.card := card_image_le
  change U.card ≤ _ at hu
  rw [card_singleton] at s1
  omega

/-- At most thirty times T cubes between 8 and T^9 have a cubefull neighbor. -/
theorem at_most_thirty_mul_cube_neighbors (T : ℕ) (hT : 0<T) :
    (cubeNeighborBases (T^3)).card ≤ 30*T := by
  classical
  apply shifted_cubefull_count T 9 hT (by decide)
  intro a ha
  obtain ⟨box,side⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Icc.mp box
  refine ⟨lo,hi,?_⟩
  rcases side with below | above
  · exact ⟨a-1,Or.inl rfl,cube_predecessor_base lo below⟩
  · exact ⟨a+1,Or.inr rfl,cube_successor_base lo above⟩

end CubeCheck

#print axioms CubeCheck.power_product_count
#print axioms CubeCheck.cubefull_below_cube
#print axioms CubeCheck.cubefull_above_cube
#print axioms CubeCheck.cube_neighbor_base_count
#print axioms CubeCheck.cube_neighbor_ninth_power_bound

#print axioms CubeCheck.at_most_eighty_mul_cube_neighbors

#print axioms CubeCheck.cubefull_input_of_polynomial_difference
#print axioms CubeCheck.polynomial_cubefull_count

#print axioms CubeCheck.fullOutside_count
#print axioms CubeCheck.polynomial_cubefull_count_by_support

#print axioms CubeCheck.cube_predecessor_base
#print axioms CubeCheck.cube_successor_base
#print axioms CubeCheck.cubefull_count_real
#print axioms CubeCheck.at_most_thirty_mul_cube_neighbors
