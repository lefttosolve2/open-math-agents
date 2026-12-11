import FormalConjectures.OEIS.«255916»

-- Reduction OeisA255916.conjecture_1.R3 of Representations of $n$ as a sum of generalized heptagonal, octagonal, and nonagonal numbers — conjecture 1
-- Credit: @vovakirdan

/-!
# Descent at 13 for the heptagonal, octagonal and nonagonal sum

It suffices to solve the two representation problems from R1 on
indices for which 13^4 does not divide 210n+211. The descent uses a
stronger lifting statement: the original octagonal and nonagonal
coordinates need not even have the right signs or residues.

For the coordinate-to-index conversion we reuse the checked lemmas
from R1 below. The new similarities and the descent are independent
of finite search. In particular the exceptional terminal norm 1 is
handled explicitly at n = 135.
-/

namespace OMA.R_OeisA255916_conjecture_1_R3

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L12-L35 (via LTS Wiki)
private theorem heptagonal_twice (k : ℤ) :
    (2 : ℤ) * (Nat.generalizedPolygonalNumber 7 k : ℤ) = 5 * k ^ 2 - 3 * k := by
  have hnonneg : (0 : ℤ) ≤ 5 * k ^ 2 - 3 * k := by
    by_cases hk : k ≤ 0
    · nlinarith [sq_nonneg k]
    · have hk' : 1 ≤ k := by omega
      nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 5 * k - 3 by omega)]
  have hquot : 0 ≤ (5 * k ^ 2 - 3 * k) / 2 := Int.ediv_nonneg hnonneg (by decide)
  have hdvd : (2 : ℤ) ∣ 5 * k ^ 2 - 3 * k := by
    by_cases h : k % 2 = 0
    · use 10 * (k / 2) ^ 2 - 3 * (k / 2)
      have eq : k = 2 * (k / 2) := by omega
      conv_lhs => rw [eq]
      ring
    · use 10 * (k / 2) ^ 2 + 7 * (k / 2) + 1
      have eq : k = 2 * (k / 2) + 1 := by omega
      conv_lhs => rw [eq]
      ring
  have eq : (Nat.generalizedPolygonalNumber 7 k : ℤ) = (5 * k ^ 2 - 3 * k) / 2 := by
    unfold Nat.generalizedPolygonalNumber
    norm_num
    exact hquot
  rw [eq, mul_comm]
  exact Int.ediv_mul_cancel hdvd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L37-L50 (via LTS Wiki)
private theorem twice_polygonal (m x : ℕ) :
    2 * Nat.polygonalNumber m x = (m - 2) * x * (x - 1) + 2 * x := by
  have evenProduct : Even (x * (x - 1)) := by
    rcases Nat.even_or_odd x with he | ho
    · exact he.mul_right _
    · have hp : Even (x - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
      exact hp.mul_left _
  have ev : Even ((m - 2) * x * (x - 1)) := by
    rw [mul_assoc]
    exact evenProduct.mul_left _
  have rem := Nat.even_iff.mp ev
  unfold Nat.polygonalNumber
  have hdiv := Nat.mod_add_div ((m - 2) * x * (x - 1)) 2
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L52-L63 (via LTS Wiki)
private theorem octagonal_square (x : ℕ) :
    (3 : ℤ) * (Nat.polygonalNumber 8 x : ℤ) + 1 = (3 * (x : ℤ) - 1) ^ 2 := by
  cases x with
  | zero => norm_num
  | succ x =>
    have h := twice_polygonal 8 (x + 1)
    have e : (2 : ℤ) * (Nat.polygonalNumber 8 (x + 1) : ℤ) =
        6 * ((x : ℤ) + 1) * x + 2 * ((x : ℤ) + 1) := by
      simp only [show (8 : ℕ) - 2 = 6 by decide, Nat.add_sub_cancel] at h
      exact_mod_cast h
    push_cast
    nlinarith only [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L65-L76 (via LTS Wiki)
private theorem nonagonal_square (y : ℕ) :
    (56 : ℤ) * (Nat.polygonalNumber 9 y : ℤ) + 25 = (14 * (y : ℤ) - 5) ^ 2 := by
  cases y with
  | zero => norm_num
  | succ y =>
    have h := twice_polygonal 9 (y + 1)
    have e : (2 : ℤ) * (Nat.polygonalNumber 9 (y + 1) : ℤ) =
        7 * ((y : ℤ) + 1) * y + 2 * ((y : ℤ) + 1) := by
      simp only [show (9 : ℕ) - 2 = 7 by decide, Nat.add_sub_cancel] at h
      exact_mod_cast h
    push_cast
    nlinarith only [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L78-L149 (via LTS Wiki)
private theorem positive_of_coordinates (n : ℕ) (u v w : ℤ)
    (h : 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844)
    (hu : u % 10 = 7) (hv : v % 3 = 2) (hvmin : -1 ≤ v)
    (hw : w % 14 = 9) (hwmin : -5 ≤ w) : 0 < OeisA255916.a n := by
  let k := (u + 3) / 10
  let x := ((v + 1) / 3).toNat
  let y := ((w + 5) / 14).toNat
  have he₁ : u = 10 * k - 3 := by dsimp [k]; omega
  have xc : (x : ℤ) = (v + 1) / 3 := Int.toNat_of_nonneg (by omega)
  have yc : (y : ℤ) = (w + 5) / 14 := Int.toNat_of_nonneg (by omega)
  have he₂ : v = 3 * (x : ℤ) - 1 := by omega
  have he₃ : w = 14 * (y : ℤ) - 5 := by omega
  have hs₁ := heptagonal_twice k
  have hs₂ := octagonal_square x
  have hs₃ := nonagonal_square y
  have hs₇ : (40 : ℤ) * (Nat.generalizedPolygonalNumber 7 k : ℤ) + 9 = u ^ 2 := by
    rw [he₁]
    nlinarith only [hs₁]
  rw [← he₂] at hs₂
  rw [← he₃] at hs₃
  rw [← hs₇, ← hs₂, ← hs₃] at h
  have hsum : Nat.generalizedPolygonalNumber 7 k + Nat.polygonalNumber 8 x +
      Nat.polygonalNumber 9 y = n := by
    exact_mod_cast (by linarith only [h] : (Nat.generalizedPolygonalNumber 7 k : ℤ) +
      (Nat.polygonalNumber 8 x : ℤ) + (Nat.polygonalNumber 9 y : ℤ) = (n : ℤ))
  have hx : x < n + 1 := by
    have h := twice_polygonal 8 x
    omega
  have hy : y < n + 1 := by
    have h := twice_polygonal 9 y
    omega
  have hkle : k ≤ (n : ℤ) := by
    by_cases hₖ : k ≤ 0
    · omega
    · have hp : 0 ≤ k * (k - 1) := mul_nonneg (by omega) (by omega)
      have hk : k ≤ (Nat.generalizedPolygonalNumber 7 k : ℤ) := by nlinarith only [hp, hs₁]
      omega
  have hkge : -(n : ℤ) ≤ k := by
    by_cases hₖ : 0 ≤ k
    · omega
    · have hn : 0 ≤ 5 * k ^ 2 - k := by nlinarith [sq_nonneg k]
      have hk : -k ≤ (Nat.generalizedPolygonalNumber 7 k : ℤ) := by linarith only [hn, hs₁]
      omega
  let i := (k + (n : ℤ) + 1).toNat
  have hi : (i : ℤ) = k + (n : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
  have himem : i ∈ range (2 * n + 3) := mem_range.mpr (by omega)
  have hxmem : x ∈ range (n + 1) := mem_range.mpr hx
  have hymem : y ∈ range (n + 1) := mem_range.mpr hy
  let contribution (j : ℕ) : ℕ :=
    ∑ t ∈ range (n + 1), ∑ z ∈ range (n + 1),
      if Nat.generalizedPolygonalNumber 7 ((j : ℤ) - (n + 1 : ℤ)) +
          Nat.polygonalNumber 8 t + Nat.polygonalNumber 9 z = n then 1 else 0
  change 0 < ∑ j ∈ range (2 * n + 3), contribution j
  apply lt_of_lt_of_le (show 0 < (1 : ℕ) by decide)
  calc 1 = (if Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
        Nat.polygonalNumber 8 x + Nat.polygonalNumber 9 y = n then 1 else 0) := by
          rw [show (i : ℤ) - (n + 1 : ℤ) = k by omega, if_pos hsum]
    _ ≤ ∑ j ∈ range (n + 1), (if Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
        Nat.polygonalNumber 8 x + Nat.polygonalNumber 9 j = n then 1 else 0) :=
      Finset.single_le_sum
        (f := fun j ↦ if Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
            Nat.polygonalNumber 8 x + Nat.polygonalNumber 9 j = n then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hymem
    _ ≤ ∑ t ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (if Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
          Nat.polygonalNumber 8 t + Nat.polygonalNumber 9 j = n then 1 else 0) :=
      Finset.single_le_sum
        (f := fun t ↦ ∑ j ∈ range (n + 1),
          if Nat.generalizedPolygonalNumber 7 ((i : ℤ) - (n + 1 : ℤ)) +
            Nat.polygonalNumber 8 t + Nat.polygonalNumber 9 j = n then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hxmem
    _ ≤ _ := Finset.single_le_sum (f := contribution) (fun _ _ ↦ Nat.zero_le _) himem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA255916.conjecture_1.R1.lean#L151-L158 (via LTS Wiki)
private theorem heptagonal_residue {n : ℕ} {u v w : ℤ}
    (h : 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844)
    (ho : u % 2 = 1) : u % 10 = 7 ∨ (-u) % 10 = 7 := by
  have hu : (u * u) % 5 = 4 := by rw [← pow_two]; omega
  rw [Int.mul_emod] at hu
  have hlow : 0 ≤ u % 5 := Int.emod_nonneg _ (by decide)
  have hhigh : u % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
  interval_cases hr : u % 5 <;> norm_num [hr] at hu <;> omega

/-- Six integral similarities with common scale 169 suffice to put
the last two coordinates strictly inside the desired quadrant.
In the mixed case v positive and w negative the heptagonal coordinate
also participates, but it stays odd. -/
theorem signed_lift (u v w : ℤ) (ho : u%2=1) (hv : v % 3 = 2) (hw : w % 14 = 9) :
    ∃ U V W : ℤ, 21*U^2 + 280*V^2 + 15*W^2 = 28561*(21*u^2 + 280*v^2 + 15*w^2) ∧
      U%2=1 ∧ V % 3 = 2 ∧ W % 14 = 9 ∧ 0 < V ∧ 0 < W := by
  wlog hu : 0 ≤ u generalizing u
  · obtain ⟨U,V,W,h,ht⟩ := this (-u) (by omega) (by omega)
    exact ⟨U,V,W,by simpa using h,ht⟩
  rcases lt_or_ge 0 w with hw'|hw'
  · by_cases hv' : 0 < v
    · exact ⟨169*u,169*v,169*w,by ring,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨71*u+560*v,42*u-71*v,169*w,by ring,by omega,by omega,by omega,by omega,by omega⟩
  have hwneg : w < 0 := by omega
  by_cases hv' : 0 < v
  · by_cases h : 0 < -168*v-83*w+168*u
    · exact ⟨89*u+80*v+120*w,6*u+163*v-9*w,168*u-168*v-83*w,
        by ring,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨89*u-80*v+120*w,-6*u+163*v+9*w,168*u+168*v-83*w,
        by ring,by omega,by omega,by omega,by linarith,by linarith⟩
  have hvneg : v < 0 := by omega
  by_cases h : 0 < 112*v-167*w
  · exact ⟨169*u,-167*v-6*w,112*v-167*w,by ring,by omega,by omega,by omega,by omega,h⟩
  · exact ⟨169*u,-167*v+6*w,-112*v-167*w,by ring,by omega,by omega,by omega,
      by linarith,by linarith⟩

/-- All signed odd-coordinate representations, without either half-line
condition, give positive ordinary coordinates at the enlarged norm. -/
theorem scale_signed (n : ℕ) (u v w : ℤ)
    (h : 21*u^2 + 280*v^2 + 15*w^2 = 840*(n : ℤ) + 844)
    (ho : u % 2 = 1) :
    ∃ U V W : ℤ, 21*U^2 + 280*V^2 + 15*W^2 = 840*((28561*n+28696 : ℕ) : ℤ) + 844 ∧
      U % 2 = 1 ∧ V % 3 = 2 ∧ -1 ≤ V ∧ W % 14 = 9 ∧ -5 ≤ W := by
  have hv : ∃ t : ℤ, t^2 = v^2 ∧ t % 3 = 2 := by
    have hh : (v*v)%3 = 1 := by rw [← pow_two]; omega
    rw [Int.mul_emod] at hh
    by_cases h₀ : v%3 = 0
    · simp [h₀] at hh
    by_cases h₁ : v%3 = 2
    · exact ⟨v,rfl,h₁⟩
    exact ⟨-v,by ring,by omega⟩
  have hw : ∃ t : ℤ, t^2 = w^2 ∧ t % 14 = 9 := by
    have h₇ : (w*w)%7 = 4 := by rw [← pow_two]; omega
    have h₂ : (w*w)%2 = 1 := by
      have hh : (u*u)%2 = 1 := by rw [Int.mul_emod,ho]; decide
      rw [← pow_two] at hh ⊢
      omega
    have hodd : w%2 = 1 := by
      by_contra hn
      rw [Int.mul_emod,show w%2=0 by omega] at h₂
      norm_num at h₂
    have h57 : w%7 = 2 ∨ w%7 = 5 := by
      rw [Int.mul_emod] at h₇
      have hb : 0 ≤ w % 7 := Int.emod_nonneg _ (by decide)
      have ht : w % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
      interval_cases hr : w%7 <;> simp at h₇ ⊢
    by_cases hm : w%14 = 9
    · exact ⟨w,rfl,hm⟩
    exact ⟨-w,by ring,by omega⟩
  obtain ⟨v',hvs,hvr⟩ := hv
  obtain ⟨w',hws,hwr⟩ := hw
  obtain ⟨U,V,W,he,hU,hV,hW,hVp,hWp⟩ := signed_lift u v' w' ho hvr hwr
  rw [hvs,hws] at he
  refine ⟨U,V,W,?_,hU,hV,by omega,hW,by omega⟩
  push_cast
  linarith only [h,he]

theorem recover (n : ℕ) (u v w : ℤ)
    (h : 21*u^2 + 280*v^2 + 15*w^2 = 840*(n : ℤ) + 844)
    (ho : u%2=1) (hv : v%3=2) (hvmin : -1 ≤ v) (hw : w%14=9) (hwmin : -5 ≤ w) :
    0 < OeisA255916.a n := by
  rcases heptagonal_residue h ho with h₁ | h₂
  · exact positive_of_coordinates n u v w h h₁ hv hvmin hw hwmin
  · exact positive_of_coordinates n (-u) v w (by simpa using h) h₂ hv hvmin hw hwmin

def H1 : Prop :=
  ∀ n : ℕ, ¬ 28561 ∣ 210*n+211 → ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧
    u % 2 = 1

/-- The octagonal and nonagonal coordinates can be put in their specified
residue classes and the half-lines corresponding to nonnegative indices. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ 28561 ∣ 210*n+211 → (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧
      u % 2 = 1) →
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧
      u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w

theorem descent (hr : H1) (hs : H2) (n : ℕ) :
    ∃ U V W : ℤ, 21*U^2 + 280*V^2 + 15*W^2 = 840*(n : ℤ) + 844 ∧
      U%2=1 ∧ V%3=2 ∧ -1 ≤ V ∧ W%14=9 ∧ -5 ≤ W := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 28561 ∣ 210*n+211
    · by_cases hbase : n = 135
      · subst n
        exact ⟨7,20,9,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · obtain ⟨m,hm⟩ : ∃ m : ℕ, n = 28561*m+28696 := by
          refine ⟨n / 28561 - 1, ?_⟩
          omega
        obtain ⟨u,v,w,he,ho,_⟩ := ih m (by omega)
        rw [hm]
        exact scale_signed m u v w he ho
    · exact hs n h (hr n h)

theorem main : H1 → H2 → type_of% @OeisA255916.conjecture_1 := by
  intro hr hs n
  obtain ⟨u,v,w,he,ho,hv,hvmin,hw,hwmin⟩ := descent hr hs n
  exact recover n u v w he ho hv hvmin hw hwmin

end OMA.R_OeisA255916_conjecture_1_R3
