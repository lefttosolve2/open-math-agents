import OMAReductions.R_mo_478556_R1
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.SumTwoSquares

/-!
# (∀ d : ℕ, (∀ i, (d:ℤ) ∣ exceptional i) → d ≤ 1) integers in the four-cube problem

The four roots `c ± 3*x, c ± 3*y` give an explicit family in both exceptional
residue classes. The norm `x²-2y²` gives another family through `1 ± 3*u` and
`-2 ± 3*v`. A common divisor of a starting representation can be removed
by descent. Outside the family, it suffices to produce one mixed pairing for
each primitively represented integer in the two exceptional classes.

We use @mariebks's formalization of Mordell's Pell criterion in the parent
reduction. Mordell's corrigendum (DOI 10.1112/jlms/s1-32.3.383-t) records
the required nondegeneracy. The common root residue is Lemma 1 of his paper
*On sums of four cubes of polynomials*. The resulting automatic nonsquareness
was recorded by @brownjasonlee in the problem wiki. The source question is
https://mathoverflow.net/questions/478556.
-/

namespace OMA.R_mo_478556_R1_H2_R1

private lemma nonsquare_of_same_residue (u v : ℤ)
    (h : (u%3=1 ∧ v%3=1) ∨ (u%3=2 ∧ v%3=2)) : ¬ IsSquare (-u*v) := by
  rintro ⟨z, hz⟩
  have hn : (-u*v)%3 = 2 := by
    rw [Int.mul_emod]
    rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · rw [show (-u)%3=2 by omega, hv]
      decide
    · rw [show (-u)%3=1 by omega, hv]
      decide
  rw [hz, Int.mul_emod] at hn
  have hr : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases hr with h | h | h <;> rw [h] at hn <;> norm_num at hn

private lemma cube_digit (x : ℤ) : x^3%9 = ((x+1)%3-1) % 9 := by
  have he : (x+1)%3 = (x%9+1)%3 := by omega
  have he9 : x^3%9 = (x%9)^3%9 := Int.ModEq.pow 3 (Int.mod_modEq x 9).symm
  rw [he9, he]
  have hl : 0 ≤ x%9 := by omega
  have hu : x%9 ≤ 8 := by omega
  generalize x%9 = r at *
  interval_cases r <;> decide

private lemma root_residues (a b c d k : ℤ)
    (hs : a^3+b^3+c^3+d^3=k) (hr : k%9=4 ∨ k%9=5) :
    ((a+b)%3=1 ∧ (c+d)%3=1) ∨ ((a+b)%3=2 ∧ (c+d)%3=2) := by
  let digit (t : ℤ) := (t+1)%3-1
  have hb (t : ℤ) : -1 ≤ digit t ∧ digit t ≤ 1 := by unfold digit; omega
  have hm (t : ℤ) : t%3 = digit t %3 := by unfold digit; omega
  have hsum : digit a + digit b + digit c + digit d = 4 ∨
      digit a + digit b + digit c + digit d = -4 := by
    have ht (t : ℤ) : Int.ModEq 9 (t^3) (digit t) := cube_digit t
    have hmod : k%9 = (digit a+digit b+digit c+digit d)%9 := by
      rw [←hs]
      exact (((ht a).add (ht b)).add (ht c)).add (ht d)
    have hba := hb a
    have hbb := hb b
    have hbc := hb c
    have hbd := hb d
    omega
  have hba := hb a
  have hbb := hb b
  have hbc := hb c
  have hbd := hb d
  have ha := hm a
  have hB := hm b
  have hc := hm c
  have hd := hm d
  omega

theorem mixedPair_infinite {k : ℤ} (hr : k%9=4 ∨ k%9=5)
    (hm : (∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = k ∧ 0 < a+b ∧ c+d < 0 ∧
        b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d))) : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  obtain ⟨a,b,c,d, hs, hu, hv, hab, hcd, hgap⟩ := hm
  exact OMA.R_mo_478556_R1.pell_seed a b c d k hs hu hv hab hcd hgap
    (nonsquare_of_same_residue _ _ (root_residues _ _ _ _ _ hs hr))

/-- A genuine infinite-representation family from two squares. -/
theorem symmetricFamily_infinite {k : ℤ} (hk : (∃ c x y : ℤ, 0 < c ∧ c % 3 ≠ 0 ∧ 0 ≤ y ∧ y < x ∧
    2*c < 3*(x+y) ∧ k = 4*c^3 + 54*c*(x^2+y^2))) : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  obtain ⟨c,x,y,hc,hc3,hy,hxy,hwidth,rfl⟩ := hk
  apply OMA.R_mo_478556_R1.pell_seed (c+3*x) (c+3*y) (c-3*y) (c-3*x)
  · ring
  · omega
  · omega
  · omega
  · omega
  · omega
  · apply nonsquare_of_same_residue
    omega

private theorem mixedPair_neg {k : ℤ} (hk : (∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = k ∧ 0 < a+b ∧ c+d < 0 ∧
    b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d))) : (∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = (-k) ∧ 0 < a+b ∧ c+d < 0 ∧
        b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d)) := by
  obtain ⟨a,b,c,d,hs,hu,hv,hab,hcd,hgap⟩ := hk
  exact ⟨-d,-c,-b,-a,by rw [←hs]; ring,by omega,by omega,by omega,by omega,by omega⟩

/-- Multiplication by `3+2√2` moves every nonzero nonnegative norm witness
to coordinates `u,v` with `u-v ≥ 1`. This gives a nondegenerate mixed pair. -/
theorem normFamily_infinite {k : ℤ} (hk : (∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
    (k = 54*(x^2-2*y^2)-14 ∨ k = -(54*(x^2-2*y^2)-14)))) : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  obtain ⟨x,y,hx,hy,he⟩ := hk
  let u := 3*x+4*y
  let v := 2*x+3*y
  have hp : (∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = (54*(x^2-2*y^2)-14) ∧ 0 < a+b ∧ c+d < 0 ∧
      b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d)) := by
    by_cases hxy : 0 < x+y
    · refine ⟨1+3*u,-2+3*v,-2-3*v,1-3*u,?_,?_,?_,?_,?_,?_⟩
      · dsimp only [u,v]
        ring
      all_goals dsimp only [u,v]; omega
    · have hx0 : x=0 := by omega
      have hy0 : y=0 := by omega
      rw [hx0,hy0]
      exact ⟨22,-20,-11,-11,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  rcases he with rfl | rfl
  · exact mixedPair_infinite (Or.inl (by omega)) hp
  · exact mixedPair_infinite (Or.inr (by omega)) (mixedPair_neg hp)

theorem explicitFamily_infinite {k : ℤ} (hk : ((∃ c x y : ℤ, 0 < c ∧ c % 3 ≠ 0 ∧ 0 ≤ y ∧ y < x ∧
    2*c < 3*(x+y) ∧ k = 4*c^3 + 54*c*(x^2+y^2)) ∨
    (∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
    (k = 54*(x^2-2*y^2)-14 ∨ k = -(54*(x^2-2*y^2)-14))))) : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite :=
  hk.elim symmetricFamily_infinite normFamily_infinite

/-- Each prime congruent to one modulo four gives examples in both exceptional residues. -/
theorem prime_families (p : ℕ) (hp : p.Prime) (hp4 : p%4=1) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (54*(p:ℤ)+4)}).Infinite ∧ ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (108*(p:ℤ)+32)}).Infinite := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hunequal : x ≠ y := by
    intro he
    subst y
    omega
  have hwide : 2 ≤ x+y := by
    by_contra! h
    have hp2 := hp.two_le
    have hx : x ≤ 1 := by omega
    have hy : y ≤ 1 := by omega
    interval_cases x <;> interval_cases y <;> norm_num at hxy <;> omega
  have heq : (x:ℤ)^2+(y:ℤ)^2 = (p:ℤ) := by exact_mod_cast hxy
  have hf (u v : ℤ) (hv : 0 ≤ v) (huv : v < u) (hw : 2 ≤ u+v)
      (h : u^2+v^2 = (p:ℤ)) :
      ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (54*(p:ℤ)+4)}).Infinite ∧ ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (108*(p:ℤ)+32)}).Infinite := by
    constructor
    · apply symmetricFamily_infinite
      exact ⟨1,u,v,by decide,by decide,hv,huv,by omega,by rw [←h]; ring⟩
    · apply symmetricFamily_infinite
      exact ⟨2,u,v,by decide,by decide,hv,huv,by omega,by rw [←h]; ring⟩
  rcases lt_or_gt_of_ne hunequal with h | h
  · exact hf y x (by positivity) (by exact_mod_cast h) (by omega) (by rw [add_comm]; exact heq)
  · exact hf x y (by positivity) (by exact_mod_cast h) (by omega) heq

private lemma scale_infinite {d k : ℤ} (hd : d ≠ 0) (h : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (d^3*k)}).Infinite := by
  let f (v : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => d*v i
  have hi : Function.Injective f := by
    intro v w hvw
    funext i
    exact mul_left_cancel₀ hd (congrFun hvw i)
  apply (h.image (f := f) hi.injOn).mono
  rintro _ ⟨v,hv,rfl⟩
  change (∑ i, (d*v i)^3) = d^3*k
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  exact congrArg (d^3 * ·) hv

private lemma scale_residue (d k : ℤ) (h : (d^3*k)%9=4 ∨ (d^3*k)%9=5) :
    k%9=4 ∨ k%9=5 := by
  rw [Int.mul_emod, cube_digit] at h
  have hb : -1 ≤ ((d+1)%3-1) ∧ ((d+1)%3-1) ≤ 1 := by omega
  have hr : ((d+1)%3-1) = -1 ∨ ((d+1)%3-1) = 0 ∨ ((d+1)%3-1) = 1 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at h <;> norm_num at h <;> omega

/-- It remains to find one mixed pairing for a primitively represented integer in residue four. -/
def H1 : Prop := ∀ k : ℤ, 0 < k → k % 9 = 4 →
  (∃ v : Fin 4 → ℤ, (∑ i, v i ^ 3) = k ∧
    ∀ d : ℕ, (∀ i, (d : ℤ) ∣ v i) → d ≤ 1) →
  (¬ ((∃ c x y : ℤ, 0 < c ∧ c % 3 ≠ 0 ∧ 0 ≤ y ∧ y < x ∧
        2*c < 3*(x+y) ∧ k = 4*c^3 + 54*c*(x^2+y^2)) ∨
      (∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
        (k = 54*(x^2-2*y^2)-14 ∨ k = -(54*(x^2-2*y^2)-14))))) →
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = k ∧ 0 < a+b ∧ c+d < 0 ∧
    b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d)

/-- It remains to find one mixed pairing for a primitively represented integer in residue five. -/
def H2 : Prop := ∀ k : ℤ, 0 < k → k % 9 = 5 →
  (∃ v : Fin 4 → ℤ, (∑ i, v i ^ 3) = k ∧
    ∀ d : ℕ, (∀ i, (d : ℤ) ∣ v i) → d ≤ 1) →
  (¬ ((∃ c x y : ℤ, 0 < c ∧ c % 3 ≠ 0 ∧ 0 ≤ y ∧ y < x ∧
        2*c < 3*(x+y) ∧ k = 4*c^3 + 54*c*(x^2+y^2)) ∨
      (∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
        (k = 54*(x^2-2*y^2)-14 ∨ k = -(54*(x^2-2*y^2)-14))))) →
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3 = k ∧ 0 < a+b ∧ c+d < 0 ∧
    b ≤ a ∧ d ≤ c ∧ 0 < a-b+(c-d)

theorem main : H1 → H2 → OMA.R_mo_478556_R1.H2 := by
  intro h1 h2
  have alln (n : ℕ) : ((n:ℤ)%9=4 ∨ (n:ℤ)%9=5) →
      ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (n:ℤ)}).Nonempty →
      ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = (n:ℤ)}).Infinite := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hr ⟨v,hv⟩
      have hn : 0 < (n:ℤ) := by omega
      by_cases hp : (∀ d : ℕ, (∀ i, (d:ℤ) ∣ v i) → d ≤ 1)
      · by_cases hf : ((∃ c x y : ℤ, 0 < c ∧ c % 3 ≠ 0 ∧ 0 ≤ y ∧ y < x ∧
          2*c < 3*(x+y) ∧ (n : ℤ) = 4*c^3 + 54*c*(x^2+y^2)) ∨
          (∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
          ((n : ℤ) = 54*(x^2-2*y^2)-14 ∨ (n : ℤ) = -(54*(x^2-2*y^2)-14))))
        · exact explicitFamily_infinite hf
        · apply mixedPair_infinite hr
          rcases hr with h | h
          · exact h1 n hn h ⟨v,hv,hp⟩ hf
          · exact h2 n hn h ⟨v,hv,hp⟩ hf
      · push Not at hp
        obtain ⟨d,hdiv,hd⟩ := hp
        choose w hw using hdiv
        let k : ℤ := ∑ i, w i ^ 3
        have he : (n:ℤ) = (d:ℤ)^3*k := by
          change (∑ i, v i^3) = (n:ℤ) at hv
          rw [←hv]
          dsimp only [k]
          simp_rw [hw, mul_pow]
          rw [← Finset.mul_sum]
        have hd' : 1 < (d:ℤ) := by exact_mod_cast hd
        have hd3 : 1 < (d:ℤ)^3 := one_lt_pow₀ hd' (by decide)
        have hk : 0 < k := by
          by_contra! h
          have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (d:ℤ)^3) h
          omega
        have hkn : k < (n:ℤ) := by nlinarith [mul_pos (show 0 < (d:ℤ)^3-1 by omega) hk]
        have hcast : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk.le
        have hres : k%9=4 ∨ k%9=5 := by
          apply scale_residue d
          rwa [←he]
        have ihk : ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
          have hkNat : k.toNat < n := by omega
          have hf := ih k.toNat hkNat
          rw [hcast] at hf
          exact hf hres ⟨w,rfl⟩
        rw [he]
        exact scale_infinite (by omega) ihk
  intro k hk hr hv _
  have hh := alln k.toNat
  rw [Int.toNat_of_nonneg hk] at hh
  exact hh hr hv

end OMA.R_mo_478556_R1_H2_R1
