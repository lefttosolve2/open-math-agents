import OMAReductions.R_oeis_a047704_R1

/-!
# Signed binary norms on the rays of A047704
Credit: @ksepehr

Use four roots grouped into two pairs. An ellipse point can have differences
far too large to give positive summands directly. When u v is 7 modulo 8,
the dyadic norm-one group acts densely on the ellipse. If u³ + v³ > n, there
is an open arc where both differences fit, so multiplying by a power of 8
removes the positivity obstruction.

H1 is a separate statement about a circle, independent of sums of cubes.
H2 is the remaining arithmetic problem. It asks only for a representation
of a binary quadratic form with no box constraints on its two variables.
-/

namespace OMA.R_oeis_a047704_R1_H2_R2

open OMA.S_oeis_a047704

/-- The density premise can be studied independently of the cubic equation. -/
def H1 : Prop := ∀ D : ℕ, D % 8 = 7 → ∀ U : Set Circle, IsOpen U → U.Nonempty →
    ∃ z ∈ U, ∃ (k : ℕ) (a b : ℤ), (2:ℝ)^k * (z : ℂ).re = a ∧
      (2:ℝ)^k * (z : ℂ).im = Real.sqrt D * b

/-- A signed binary quadratic representation, without any bounds on x and y. -/
def H2 : Prop := ∀ m e : ℕ, ¬ (8 ∣ m) → needsFiveCubes (8^e*m) →
    ∃ j u v : ℕ, u*v % 8 = 7 ∧ 8^j*m < u^3+v^3 ∧
      ∃ x y : ℤ, 4*(↑(8^j*m):ℤ) = (u:ℤ)^3+v^3 + 3*((u:ℤ)*x^2+v*y^2)

section Rotation

private lemma point_on_circle {a b : ℝ} (h : a^2+b^2=1) :
    (⟨a,b⟩ : ℂ) ∈ Metric.sphere (0:ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_apply]
  change a*a+b*b = (1:ℝ)^2
  nlinarith

/-- A direction in which both coordinates fall strictly inside the required box. -/
private lemma interior {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u*x^2 + v*y^2 < u^3+v^3) :
    ∃ a b : ℝ, a^2 + u*v*b^2 = 1 ∧ |a*x-v*b*y| < u ∧ |u*b*x+a*y| < v := by
  let S := u^3+v^3
  let T := u*x^2 + v*y^2
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  rcases ht.eq_or_lt with he|hp
  · have hx : x = 0 := by
      by_contra hn
      have ht' : 0 < T := by unfold T; positivity
      exact ht'.ne he
    have hy : y = 0 := by
      by_contra hn
      have ht' : 0 < T := by unfold T; positivity
      exact ht'.ne he
    exact ⟨1,0,by ring,by simpa [hx] using hu,by simpa [hy] using hv⟩
  let r := Real.sqrt (T/S)
  have hr : r ^ 2 = T/S := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hq : r^2 < 1 := by rw [hr,div_lt_one hs]; exact h
    nlinarith
  let a := (u^2*x+v^2*y)*r/T
  let b := (v*x-u*y)*r/T
  have h₁ : a*x-v*b*y = u*r := by
    dsimp only [a,b]
    field_simp
    unfold T
    ring
  have h₂ : u*b*x+a*y = v*r := by
    dsimp only [a,b]
    field_simp
    unfold T
    ring
  refine ⟨a,b,?_,?_,?_⟩
  · have hid : (u^2*x+v^2*y)^2 + u*v*(v*x-u*y)^2 = S*T := by unfold S T; ring
    calc
      _ = ((u^2*x+v^2*y)^2 + u*v*(v*x-u*y)^2)*r^2/T^2 := by
        unfold a b
        field_simp
      _ = 1 := by rw [hid,hr]; field_simp
  · rw [h₁,abs_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right hu hr1
  · rw [h₂,abs_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_right hv hr1

private lemma choose_rotation (hdense : H1) {D : ℕ} (hd : D % 8 = 7)
    {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v) (he : (D:ℝ) = u*v)
    (h : u*x^2 + v*y^2 < u^3+v^3) :
    ∃ (k : ℕ) (A B : ℤ), A^2+D*B^2=((2:ℤ)^k)^2 ∧
      |(A:ℝ)*x-v*B*y| < 2^k*u ∧ |u*B*x+A*y| < 2^k*v := by
  have hd' : 0 < D := by omega
  have hs : 0 < Real.sqrt D := by positivity
  let U := {z : Circle |
    |(z:ℂ).re*x-v*((z:ℂ).im/Real.sqrt D)*y| < u ∧
    |u*((z:ℂ).im/Real.sqrt D)*x+(z:ℂ).re*y| < v}
  have ho : IsOpen U := by
    exact (isOpen_lt (f:=fun z : Circle =>
      |(z:ℂ).re*x-v*((z:ℂ).im/Real.sqrt D)*y|) (g:=fun _ => u) (by fun_prop) continuous_const).inter
      (isOpen_lt (f:=fun z : Circle =>
        |u*((z:ℂ).im/Real.sqrt D)*x+(z:ℂ).re*y|) (g:=fun _ => v) (by fun_prop) continuous_const)
  have hn : U.Nonempty := by
    obtain ⟨a,b,hab,hx,hy⟩ := interior hu hv h
    have heq : a^2+(Real.sqrt D*b)^2 = 1 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),he,hab]
    refine ⟨⟨⟨a,Real.sqrt D*b⟩,point_on_circle heq⟩,?_⟩
    change |a*x-v*(Real.sqrt D*b/Real.sqrt D)*y| < u ∧
      |u*(Real.sqrt D*b/Real.sqrt D)*x+a*y| < v
    rwa [mul_div_cancel_left₀ _ hs.ne',and_iff_right hx]
  obtain ⟨z,⟨h₁,h₂⟩,k,A,B,hA,hB⟩ := hdense D hd U ho hn
  have hk : 0 < (2:ℝ)^k := by positivity
  have hB' : 2^k*((z:ℂ).im/Real.sqrt D) = B := by
    rw [← mul_div_assoc,hB,mul_div_cancel_left₀ _ hs.ne']
  refine ⟨k,A,B,?_,?_,?_⟩
  · have hn' := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hn'
    have hq : (A:ℝ)^2+D*(B:ℝ)^2=((2:ℝ)^k)^2 := by
      calc
        _ = (2^k*(z:ℂ).re)^2+(2^k*(z:ℂ).im)^2 := by
          rw [hA,hB,mul_pow (Real.sqrt D), Real.sq_sqrt (by positivity)]
        _ = _ := by linear_combination ((2:ℝ)^k)^2 * hn'
    exact_mod_cast hq
  · have t := mul_lt_mul_of_pos_left h₁ hk
    rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk] at t
    rwa [← hA,← hB', show 2^k*(z:ℂ).re*x-v*(2^k*((z:ℂ).im/Real.sqrt D))*y =
      2^k*((z:ℂ).re*x-v*((z:ℂ).im/Real.sqrt D)*y) by ring]
  · have t := mul_lt_mul_of_pos_left h₂ hk
    rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk] at t
    rwa [← hA,← hB', show u*(2^k*((z:ℂ).im/Real.sqrt D))*x+2^k*(z:ℂ).re*y =
      2^k*(u*((z:ℂ).im/Real.sqrt D)*x+(z:ℂ).re*y) by ring]

private lemma from_integers {n : ℕ} {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : (n:ℤ) = a^3+b^3+c^3+d^3) : isSumOfKCubes 4 n := by
  refine ⟨![a.toNat,b.toNat,c.toNat,d.toNat],?_,?_⟩
  · intro i
    fin_cases i <;> simp [ha,hb,hc,hd]
  · rw [Fin.sum_univ_four]
    change n = a.toNat^3+b.toNat^3+c.toNat^3+d.toNat^3
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    rwa [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le,Int.toNat_of_nonneg hc.le,
      Int.toNat_of_nonneg hd.le]

/-- A norm-one rotation preserves the sum of two symmetric pairs of cubes. -/
private lemma sum_identity {k : ℕ} {n u v x y A B : ℤ}
    (he : 4*n = u^3+v^3 + 3*(u*x^2+v*y^2))
    (hN : A^2+u*v*B^2=((2:ℤ)^k)^2) :
    (8:ℤ)^(k+1)*n =
      (2^k*u+(A*x-v*B*y))^3 + (2^k*u-(A*x-v*B*y))^3 +
      (2^k*v+(u*B*x+A*y))^3 + (2^k*v-(u*B*x+A*y))^3 := by
  have hrot : u*(A*x-v*B*y)^2 + v*(u*B*x+A*y)^2 = (2^k)^2*(u*x^2+v*y^2) := by
    linear_combination (u*x^2+v*y^2) * hN
  have hpow : (8:ℤ)^(k+1) = 8*(2^k)^3 := by
    rw [pow_succ, mul_comm, ← pow_mul, mul_comm k, pow_mul]
    rfl
  rw [hpow]
  linear_combination 2*(2^k)^3 * he - 6*2^k * hrot

/-- Pass from any signed point on the specified ellipse to four positive cubes. -/
private lemma signed_to_positive (hdense : H1) {n u v : ℕ} {x y : ℤ}
    (hd : u*v % 8 = 7) (hs : n < u^3+v^3)
    (he : 4*(n:ℤ) = (u:ℤ)^3+v^3 + 3*((u:ℤ)*x^2+v*y^2)) :
    ∃ k : ℕ, isSumOfKCubes 4 (8^(k+1)*n) := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hd)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hd)
  have hsi : (n:ℤ) < (u:ℤ)^3+v^3 := by exact_mod_cast hs
  have hi : (u:ℤ)*x^2+v*y^2 < (u:ℤ)^3+v^3 := by omega
  obtain ⟨k,A,B,hN,h₁,h₂⟩ := choose_rotation hdense hd
    (u:=(u:ℝ)) (v:=(v:ℝ)) (x:=(x:ℝ)) (y:=(y:ℝ))
    (by positivity) (by positivity) (by push_cast; rfl) (by exact_mod_cast hi)
  have hx : |A*x-(v:ℤ)*B*y| < 2^k*(u:ℤ) := by exact_mod_cast h₁
  have hy : |(u:ℤ)*B*x+A*y| < 2^k*(v:ℤ) := by exact_mod_cast h₂
  rw [abs_lt] at hx hy
  push_cast at hN
  refine ⟨k,from_integers (a:=2^k*u+(A*x-(v:ℤ)*B*y)) (b:=2^k*u-(A*x-(v:ℤ)*B*y))
      (c:=2^k*v+((u:ℤ)*B*x+A*y)) (d:=2^k*v-((u:ℤ)*B*x+A*y))
      (by omega) (by omega) (by omega) (by omega) ?_⟩
  push_cast
  exact sum_identity he hN

end Rotation

theorem main : H1 → H2 → OMA.R_oeis_a047704_R1.H2 := by
  intro hdense hrep m e hm hn
  obtain ⟨j,u,v,hd,hs,x,y,he⟩ := hrep m e hm hn
  obtain ⟨k,hk⟩ := signed_to_positive hdense hd hs he
  exact ⟨k+1+j,4,by decide,by decide,by rwa [pow_add,mul_assoc]⟩

end OMA.R_oeis_a047704_R1_H2_R2
