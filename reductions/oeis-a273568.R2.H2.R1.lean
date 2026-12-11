import OMAReductions.R_oeis_a273568_R2

/-!
# Three squares for the even companion cube coefficients

Right multiplication by the quaternion `(1,-1,-2,4)` has norm multiplier 22
and real part `w+x+2*y-4*z`. Inverting its integer matrix gives three-square
shells with three linear inequalities. At even norm the four inverse-
integrality tests are equivalent to two congruences modulo 11. A kernel-
checked table proves that signed permutations always supply these two
congruences for any point on the shell. The remaining conditions ask
for a point that satisfies the inequalities as well, for each of the two
cube coefficients. This separates the integral-lattice condition from the
sign restrictions in Sun's conjecture.
-/

namespace OMA.R_oeis_a273568_R2_H2_R1

/-- The two formulations agree for every fixed norm and linear value. -/
theorem representation_iff (n s : ℤ) :
    (∃ w x y z : ℤ, w^2+x^2+y^2+z^2=n ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧ w+x+2*y-4*z=s) ↔
    (∃ u v t : ℤ, u^2+v^2+t^2=22*n-s^2 ∧
      22 ∣ (s-u-2*v+4*t) ∧ 22 ∣ (s+u-4*v-2*t) ∧
      22 ∣ (2*s+4*u+v+t) ∧ 22 ∣ (-4*s+2*u-v+t) ∧
      0 ≤ (s+u-4*v-2*t) ∧ 0 ≤ (2*s+4*u+v+t) ∧ 0 ≤ (-4*s+2*u-v+t)) := by
  constructor
  · rintro ⟨w,x,y,z,hn,hx,hy,hz,rfl⟩
    let s := w+x+2*y-4*z
    let u := -w+x+4*y+2*z
    let v := -2*w-4*x+y-z
    let t := 4*w-2*x+y+z
    have eW : (s-u-2*v+4*t) = 22*w := by dsimp [s,u,v,t]; ring
    have eX : (s+u-4*v-2*t) = 22*x := by dsimp [s,u,v,t]; ring
    have eY : (2*s+4*u+v+t) = 22*y := by dsimp [s,u,v,t]; ring
    have eZ : (-4*s+2*u-v+t) = 22*z := by dsimp [s,u,v,t]; ring
    refine ⟨u,v,t,?_,⟨w,eW⟩,⟨x,eX⟩,⟨y,eY⟩,⟨z,eZ⟩,?_,?_,?_⟩
    · dsimp [u,v,t]
      linear_combination 22 * hn
    · rw [eX]; omega
    · rw [eY]; omega
    · rw [eZ]; omega
  · rintro ⟨u,v,t,hQ,⟨w,hw⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,px,py,pz⟩
    have hnorm : (s-u-2*v+4*t)^2 + (s+u-4*v-2*t)^2 +
        (2*s+4*u+v+t)^2 + (-4*s+2*u-v+t)^2 = 22*(s^2+u^2+v^2+t^2) := by
      ring
    have hdot : (s-u-2*v+4*t) + (s+u-4*v-2*t) +
        2*(2*s+4*u+v+t) - 4*(-4*s+2*u-v+t) = 22*s := by
      ring
    rw [hw,hx,hy,hz] at hnorm hdot
    rw [hx] at px
    rw [hy] at py
    rw [hz] at pz
    exact ⟨w,x,y,z,by nlinarith only [hnorm,hQ],by omega,by omega,by omega,by omega⟩

private theorem smallSignedResidue (x : ℤ) :
    ∃ (y : ℤ) (r : Fin 6), y^2=x^2 ∧ y ≡ (r.val : ℤ) [ZMOD 11] := by
  have h0 := Int.emod_nonneg x (by decide : (11 : ℤ) ≠ 0)
  have h11 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 11)
  by_cases h5 : x % 11 ≤ 5
  · let r : Fin 6 := ⟨(x%11).toNat, by omega⟩
    have hr : (r.val : ℤ) = x%11 := by dsimp [r]; omega
    refine ⟨x,r,rfl,?_⟩
    rw [hr]
    exact (Int.mod_modEq x 11).symm
  · have hneg : (-x)%11 = 11-x%11 := by
      have h := (Int.mod_modEq x 11).symm.neg
      change (-x)%11 = (-(x%11))%11 at h
      omega
    let r : Fin 6 := ⟨((-x)%11).toNat, by omega⟩
    have hr : (r.val : ℤ) = (-x)%11 := by dsimp [r]; omega
    refine ⟨-x,r,by ring,?_⟩
    rw [hr]
    exact (Int.mod_modEq (-x) 11).symm

private theorem signedSquare (b : Bool) (x : ℤ) : (if b then -x else x)^2 = x^2 := by
  cases b <;> simp

private theorem signedMod (b : Bool) {x y : ℤ} (h : x ≡ y [ZMOD 11]) :
    (if b then -x else x) ≡ (if b then -y else y) [ZMOD 11] := by
  cases b
  · exact h
  · exact h.neg

private theorem permutationNorm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ) :
    v (σ 0)^2+v (σ 1)^2+v (σ 2)^2=v 0^2+v 1^2+v 2^2 := by
  have h := Equiv.sum_comp σ (fun i => (v i)^2)
  simpa only [Fin.sum_univ_three] using h

private theorem permutation_of_choice (k : Fin 6) :
    let choices : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
      ![(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
    let p := choices k
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = p.1 ∧ σ 1 = p.2.1 ∧ σ 2 = p.2.2 := by
  fin_cases k
  · exact ⟨Equiv.refl _,rfl,rfl,rfl⟩
  · exact ⟨Equiv.swap 1 2,by decide,by decide,by decide⟩
  · exact ⟨Equiv.swap 0 1,by decide,by decide,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),by decide,by decide,by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1),by decide,by decide,by decide⟩
  · exact ⟨Equiv.swap 0 2,by decide,by decide,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem orientationTable (s : Fin 11) :
    ∀ a b c : Fin 6, (11 : ℤ) ∣ (s.val : ℤ)^2+(a.val : ℤ)^2+(b.val : ℤ)^2+(c.val : ℤ)^2 →
      ∃ (k : Fin 6) (l m r : Bool),
        let choices : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
          ![(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
        let i := choices k
        let p : Fin 3 → ℤ := ![(a.val : ℤ),(b.val : ℤ),(c.val : ℤ)]
        let u := if l then -p i.1 else p i.1
        let v := if m then -p i.2.1 else p i.2.1
        let t := if r then -p i.2.2 else p i.2.2
        11 ∣ u+v+3*(s.val : ℤ) ∧ 11 ∣ t-3*v+(s.val : ℤ) := by
  fin_cases s <;> intro a <;> fin_cases a <;> decide +kernel

private theorem squareParity (a : ℤ) : a^2 % 4 = a % 2 := by
  have hsq : a^2%4 = (a%4)^2%4 := (Int.mod_modEq a 4).symm.pow 2
  have hrs : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases hrs with h|h|h|h <;> rw [h] at hsq <;> norm_num at hsq <;> omega

private theorem sameParity {n s u v t : ℤ} (hn : (2 : ℤ) ∣ n)
    (h : s^2+u^2+v^2+t^2 = 22*n) :
    u%2=s%2 ∧ v%2=s%2 ∧ t%2=s%2 := by
  obtain ⟨k,hk⟩ := hn
  have hs := squareParity s
  have hu := squareParity u
  have hv := squareParity v
  have ht := squareParity t
  omega

/-- The inverse coordinates are integral exactly on this pair of residue classes. -/
theorem congruences_even {n s u v t : ℤ} (he : (2 : ℤ) ∣ n)
    (h : u^2+v^2+t^2=22*n-s^2) :
    (22 ∣ (s-u-2*v+4*t) ∧ 22 ∣ (s+u-4*v-2*t) ∧
      22 ∣ (2*s+4*u+v+t) ∧ 22 ∣ (-4*s+2*u-v+t)) ↔
    ((11 : ℤ) ∣ u+v+3*s ∧ (11 : ℤ) ∣ t-3*v+s) := by
  obtain ⟨hu,hv,ht⟩ := sameParity he (by linarith only [h] : s^2+u^2+v^2+t^2=22*n)
  constructor
  · rintro ⟨hw,hx,_,_⟩
    have hw' : (11 : ℤ) ∣ s-u-2*v+4*t := dvd_trans (by decide : (11 : ℤ) ∣ 22) hw
    have hx' : (11 : ℤ) ∣ s+u-4*v-2*t := dvd_trans (by decide : (11 : ℤ) ∣ 22) hx
    omega
  · rintro ⟨hr,hs⟩
    exact ⟨by omega,by omega,by omega,by omega⟩

/-- For even norm, the four lattice congruences never obstruct a three-square shell.
The signs of the inverse coordinates are a separate constraint. -/
theorem integral_orientation {n s u v t : ℤ} (he : (2 : ℤ) ∣ n)
    (h : u^2+v^2+t^2=22*n-s^2) :
    ∃ u' v' t' : ℤ, u'^2+v'^2+t'^2=22*n-s^2 ∧
      22 ∣ (s-u'-2*v'+4*t') ∧ 22 ∣ (s+u'-4*v'-2*t') ∧
      22 ∣ (2*s+4*u'+v'+t') ∧ 22 ∣ (-4*s+2*u'-v'+t') := by
  obtain ⟨x,a,hx,ha⟩ := smallSignedResidue u
  obtain ⟨y,b,hy,hb⟩ := smallSignedResidue v
  obtain ⟨z,c,hz,hc⟩ := smallSignedResidue t
  let d : Fin 11 := ⟨(s%11).toNat, by omega⟩
  have hd : (d.val : ℤ) = s%11 := by dsimp [d]; omega
  have hs : s ≡ (d.val : ℤ) [ZMOD 11] := by
    rw [hd]
    exact (Int.mod_modEq s 11).symm
  have hsum : (11 : ℤ) ∣ s^2+x^2+y^2+z^2 := by
    rw [hx,hy,hz]
    exact ⟨2*n,by linarith only [h]⟩
  have hr := (((hs.pow 2).add (ha.pow 2)).add (hb.pow 2)).add (hc.pow 2)
  obtain ⟨k,l,m,r,table⟩ := orientationTable d a b c (hr.dvd_iff.mp hsum)
  obtain ⟨σ,si,sj,sk⟩ := permutation_of_choice k
  let choices : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
    ![(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
  let i := choices k
  change σ 0 = i.1 at si
  change σ 1 = i.2.1 at sj
  change σ 2 = i.2.2 at sk
  let p : Fin 3 → ℤ := ![x,y,z]
  let q : Fin 3 → ℤ := ![(a.val : ℤ),(b.val : ℤ),(c.val : ℤ)]
  let U := if l then -p (σ 0) else p (σ 0)
  let V := if m then -p (σ 1) else p (σ 1)
  let T := if r then -p (σ 2) else p (σ 2)
  have hQ : U^2+V^2+T^2=22*n-s^2 := by
    dsimp only [U,V,T]
    rw [signedSquare,signedSquare,signedSquare,permutationNorm σ p]
    change x^2+y^2+z^2 = _
    rw [hx,hy,hz]
    exact h
  have hPointwise (i : Fin 3) : p i ≡ q i [ZMOD 11] := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have aU := signedMod l (hPointwise (σ 0))
  have aV := signedMod m (hPointwise (σ 1))
  have aT := signedMod r (hPointwise (σ 2))
  change (11 : ℤ) ∣ (if l then -q i.1 else q i.1) +
      (if m then -q i.2.1 else q i.2.1) + 3*(d.val : ℤ) ∧
    (11 : ℤ) ∣ (if r then -q i.2.2 else q i.2.2) -
      3*(if m then -q i.2.1 else q i.2.1) + (d.val : ℤ) at table
  rw [← si,← sj,← sk] at table
  have mU := ((aU.add aV).add (hs.mul_left 3)).dvd_iff.mpr table.1
  have mT := ((aT.sub (aV.mul_left 3)).add hs).dvd_iff.mpr table.2
  exact ⟨U,V,T,hQ,(congruences_even he hQ).mpr ⟨mU,mT⟩⟩

/-- A cube root of zero or one removes the classical three-square obstruction.
The shell radius is `q` or `4*q`, where `q` is nonnegative, not divisible by
four, and not congruent to seven modulo eight. -/
theorem candidate_radius {n c : ℤ} (hn : 0 ≤ n) (he : (2 : ℤ) ∣ n) (h8 : ¬ (8 : ℤ) ∣ n)
    (hc : c = 1 ∨ c = 4) :
    ∃ (m : ℕ) (q : ℤ), m ≤ 1 ∧ 0 ≤ q ∧ ¬ (4 : ℤ) ∣ q ∧ q%8 ≠ 7 ∧
      (22*n-(c*(m : ℤ)^3)^2 = q ∨ 22*n-(c*(m : ℤ)^3)^2 = 4*q) := by
  by_cases h4 : (4 : ℤ) ∣ n
  · have hq : (11*(n/2))%4 = 2 := by omega
    refine ⟨0,11*(n/2),by decide,by omega,by omega,by omega,Or.inr ?_⟩
    norm_num
    omega
  · rcases hc with rfl | rfl
    · refine ⟨1,22*n-1,by decide,by omega,by omega,by omega,Or.inl ?_⟩
      norm_num
    · by_cases hf : (11*(n/2))%8 = 7
      · refine ⟨1,11*(n/2)-4,by decide,by omega,by omega,by omega,Or.inr ?_⟩
        norm_num
        omega
      · refine ⟨0,11*(n/2),by decide,by omega,by omega,hf,Or.inr ?_⟩
        norm_num
        omega

/-- The coefficient-one case, expressed on its ternary shell. -/
def H1 : Prop := ∀ n : ℕ, 2 ∣ n → ¬ 8 ∣ n → ∃ (m : ℕ) (u v t : ℤ),
  let s := (m : ℤ)^3
  u^2+v^2+t^2 = 22*(n : ℤ)-s^2 ∧
  11 ∣ u+v+3*s ∧ 11 ∣ t-3*v+s ∧
  0 ≤ (s+u-4*v-2*t) ∧ 0 ≤ (2*s+4*u+v+t) ∧ 0 ≤ (-4*s+2*u-v+t)

/-- The coefficient-four case, expressed on its ternary shell. -/
def H2 : Prop := ∀ n : ℕ, 2 ∣ n → ¬ 8 ∣ n → ∃ (m : ℕ) (u v t : ℤ),
  let s := 4*(m : ℤ)^3
  u^2+v^2+t^2 = 22*(n : ℤ)-s^2 ∧
  11 ∣ u+v+3*s ∧ 11 ∣ t-3*v+s ∧
  0 ≤ (s+u-4*v-2*t) ∧ 0 ≤ (2*s+4*u+v+t) ∧ 0 ≤ (-4*s+2*u-v+t)

theorem main : H1 → H2 → OMA.R_oeis_a273568_R2.H2 := by
  intro h1 h2 n he hn c hc
  have h : ∃ (m : ℕ) (u v t : ℤ),
      let s := c*(m : ℤ)^3
      u^2+v^2+t^2 = 22*(n : ℤ)-s^2 ∧
      11 ∣ u+v+3*s ∧ 11 ∣ t-3*v+s ∧
      0 ≤ (s+u-4*v-2*t) ∧ 0 ≤ (2*s+4*u+v+t) ∧ 0 ≤ (-4*s+2*u-v+t) := by
    rcases hc with rfl | rfl
    · simpa only [one_mul] using h1 n he hn
    · exact h2 n he hn
  obtain ⟨m,u,v,t,hQ,hu,ht,px,py,pz⟩ := h
  have he' : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast he
  obtain ⟨dw,dx,dy,dz⟩ := (congruences_even he' hQ).mpr ⟨hu,ht⟩
  obtain ⟨w,x,y,z,hnorm,hx,hy,hz,hs⟩ :=
    (representation_iff n (c*(m : ℤ)^3)).mpr ⟨u,v,t,hQ,dw,dx,dy,dz,px,py,pz⟩
  exact ⟨w,x,y,z,hnorm,hx,hy,hz,m,hs⟩

end OMA.R_oeis_a273568_R2_H2_R1
