import OMAStatements.S_oeis_a275297

/-!
Credit: @chenran818.

The identity 5(x²+y²)=(x+2y)²+(2x−y)² changes the square
restriction into a biquadrate and a binary quadratic form:
  5n = t⁴ + u² + 5z² + 5w³.
Require t²+2u divisible by 5 and -t² ≤ 2u ≤ 4t²; then
x=(t²+2u)/5 and y=(2t²−u)/5 are nonnegative integers.
For large n, one representation with even t and one with odd t
are automatically distinct. The two tail questions are independent
binary-form existence problems with opposite t parity.

Exact NTT convolution of the x²+y² and z²+w³ representation counts
through n=2,000,000 gives the listed 22 singletons and no zero.
The last tested n without an even-t representation is 2515; the last
without an odd-t representation is 2040. Thus both strengthened tail
hypotheses pass all these tests.
-/

namespace OMA.R_oeis_a275297_R1
open OMA.S_oeis_a275297

/-- Finite initial range, including all listed singletons. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 2515 →
  0 < a n ∧ (a n = 1 →
    n ∈ ({0, 3, 7, 8, 11, 12, 15, 23, 24, 32, 39, 47, 71, 103, 120, 136, 159, 176, 183, 218,
      359, 463} : Finset ℕ))

/-- Binary quadratic form witness using an even fourth-power root. -/
def H2 : Prop := ∀ n : ℕ, 2515 < n →
  ∃ t z w : ℕ, ∃ u : ℤ, Even t ∧ w ≤ z ∧
    5 * (n : ℤ) = (t : ℤ)^4 + u^2 + 5*(z : ℤ)^2 + 5*(w : ℤ)^3 ∧
    -(t : ℤ)^2 ≤ 2*u ∧ u ≤ 2*(t : ℤ)^2 ∧ ((t : ℤ)^2 + 2*u) % 5 = 0

/-- Binary quadratic form witness using an odd fourth-power root. -/
def H3 : Prop := ∀ n : ℕ, 2515 < n →
  ∃ t z w : ℕ, ∃ u : ℤ, Odd t ∧ w ≤ z ∧
    5 * (n : ℤ) = (t : ℤ)^4 + u^2 + 5*(z : ℤ)^2 + 5*(w : ℤ)^3 ∧
    -(t : ℤ)^2 ≤ 2*u ∧ u ≤ 2*(t : ℤ)^2 ∧ ((t : ℤ)^2 + 2*u) % 5 = 0

private theorem from_binary (n t z w : ℕ) (u : ℤ) (hw : w≤z)
    (h : 5*(n:ℤ)=(t:ℤ)^4+u^2+5*(z:ℤ)^2+5*(w:ℤ)^3)
    (hl : -(t:ℤ)^2≤2*u) (hu : u≤2*(t:ℤ)^2) (hm : ((t:ℤ)^2+2*u)%5=0) :
    ∃ x y : ℕ, x+2*y=t^2 ∧ w≤z ∧ IsSquare (x+2*y) ∧
      x^2+y^2+z^2+w^3=n := by
  let X : ℤ := ((t:ℤ)^2+2*u)/5
  let Y : ℤ := (2*(t:ℤ)^2-u)/5
  have hX : 5*X=(t:ℤ)^2+2*u := by
    have hm' := Int.ediv_mul_add_emod ((t:ℤ)^2+2*u) 5
    rw [hm,add_zero] at hm'
    dsimp [X]; omega
  have hYrem : (2*(t:ℤ)^2-u)%5=0 := by omega
  have hY : 5*Y=2*(t:ℤ)^2-u := by
    have hm' := Int.ediv_mul_add_emod (2*(t:ℤ)^2-u) 5
    rw [hYrem,add_zero] at hm'
    dsimp [Y]; omega
  have hXnonneg : 0≤X := by omega
  have hYnonneg : 0≤Y := by omega
  have hs : X+2*Y=(t:ℤ)^2 := by omega
  have hd : 2*X-Y=u := by omega
  have hid : 5*(X^2+Y^2)=(X+2*Y)^2+(2*X-Y)^2 := by ring
  rw [hs,hd] at hid
  have heq : X^2+Y^2+(z:ℤ)^2+(w:ℤ)^3=(n:ℤ) := by nlinarith
  let x := X.toNat
  let y := Y.toNat
  have hx : (x:ℤ)=X := Int.toNat_of_nonneg hXnonneg
  have hy : (y:ℤ)=Y := Int.toNat_of_nonneg hYnonneg
  have hsum : x+2*y=t^2 := by
    rw [←hx,←hy] at hs
    exact_mod_cast hs
  refine ⟨x,y,hsum,hw,?_,?_⟩
  · rw [hsum]; exact ⟨t,by ring⟩
  · rw [←hx,←hy] at heq
    exact_mod_cast heq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275297.main := by
  intro h1 h2 h3 n
  by_cases hn : n≤2515
  · exact h1 n hn
  obtain ⟨t,z,w,u,ht,hw,hq,hl,hu,hm⟩ := h2 n (by omega)
  obtain ⟨t',z',w',u',ht',hw',hq',hl',hu',hm'⟩ := h3 n (by omega)
  obtain ⟨x,y,hxy,hz,hs,hrep⟩ := from_binary n t z w u hw hq hl hu hm
  obtain ⟨x',y',hxy',hz',hs',hrep'⟩ := from_binary n t' z' w' u' hw' hq' hl' hu' hm'
  let S := {x : ℕ × ℕ × ℕ × ℕ | x.2.2.2 ≤ x.2.2.1 ∧ IsSquare (x.1+2*x.2.1) ∧
    x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^3=n}
  have hfin : S.Finite := by
    apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))))
    rintro ⟨i,j,k,l⟩ hi
    simp only [S,Set.mem_ofPred_eq] at hi
    simp only [Set.mem_prod, Set.mem_Iic]
    have hi' := Nat.le_self_pow (by decide : 2≠0) i
    have hj' := Nat.le_self_pow (by decide : 2≠0) j
    have hk' := Nat.le_self_pow (by decide : 2≠0) k
    have hl' := Nat.le_self_pow (by decide : 3≠0) l
    omega
  have hne : (x,y,z,w) ≠ (x',y',z',w') := by
    intro he
    have hxe := congrArg Prod.fst he
    have hye := congrArg (fun p : ℕ×ℕ×ℕ×ℕ => p.2.1) he
    change x=x' at hxe
    change y=y' at hye
    have ht2 : t^2=t'^2 := by
      rw [←hxy,←hxy',hxe,hye]
    have hte : t=t' := by
      rcases lt_trichotomy t t' with H|H|H
      · exact (ne_of_lt (Nat.pow_lt_pow_left H (by decide : 2≠0)) ht2).elim
      · exact H
      · exact (ne_of_gt (Nat.pow_lt_pow_left H (by decide : 2≠0)) ht2).elim
    exact (Nat.not_even_iff_odd.mpr ht') (hte ▸ ht)
  have hcard : 1 < S.ncard := (Set.one_lt_ncard hfin).mpr
    ⟨(x,y,z,w),⟨hz,hs,hrep⟩,(x',y',z',w'),⟨hz',hs',hrep'⟩,hne⟩
  change 1<a n at hcard
  exact ⟨by omega,fun h => (by omega : False).elim⟩

end OMA.R_oeis_a275297_R1
