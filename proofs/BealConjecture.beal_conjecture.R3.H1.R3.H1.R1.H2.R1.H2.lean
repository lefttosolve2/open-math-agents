import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1

-- Step BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H2: hypothesis H2 of reduction BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1
-- Credit: @para1lel

/-!
The two indicated units generate modulo squares in the order ℤ[α], α⁵ = 2.
Dirichlet's unit theorem gives a nonzero integral relation modulo torsion
between any three units. Remove common factors of 2 from its coefficients.
If the arbitrary unit had even coefficient, a nonempty product of the two
specified units would be a square up to sign. This is impossible modulo 2,
where every square has vanishing coefficients at α and α³.

The ambient ring of integers is used only for the rank bound and torsion.
All square roots below are products of the original units and their inverses
in the order, so no information about its index or class group is needed.
-/

namespace QuinticUnits
noncomputable section
open Polynomial NumberField NumberField.InfinitePlace

private def poly : ℚ[X] := X^5 - C 2

local instance irr : Fact (Irreducible poly) := by
  refine ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 5) ?_⟩
  intro x h
  have h₁ := padicValRat.pow (p := 2) x (k := 5)
  have h₂ := padicValRat.self (p := 2) (by decide)
  rw [h] at h₁
  norm_num at h₁ h₂
  omega

private abbrev K := AdjoinRoot poly
private abbrev α := AdjoinRoot.root poly
private abbrev U := (𝓞 K)ˣ
private abbrev L := Additive (U ⧸ Units.torsion K)
local instance : Module ℤ L := AddCommGroup.toIntModule L

private theorem root_five : α ^ 5 = 2 := by
  have h := AdjoinRoot.mk_self (f := poly)
  change AdjoinRoot.mk poly (X^5 - C 2) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat] at h
  exact sub_eq_zero.mp h

private theorem degree_five : Module.finrank ℚ K = 5 := by
  rw [(AdjoinRoot.powerBasis irr.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

private theorem unit_rank : Module.finrank ℤ L = 2 := by
  have hr : nrRealPlaces K ≤ 1 := by
    classical
    apply Fintype.card_le_one_iff.mpr
    intro v w
    have h : embedding_of_isReal v.2 = embedding_of_isReal w.2 := by
      apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
      apply (Odd.strictMono_pow (by decide : Odd 5)).injective
      change (embedding_of_isReal v.2 α)^5 = (embedding_of_isReal w.2 α)^5
      rw [← map_pow, ← map_pow, root_five, map_ofNat, map_ofNat]
    apply Subtype.ext
    apply embedding_injective K
    apply RingHom.ext
    intro x
    rw [← embedding_of_isReal_apply v.2, ← embedding_of_isReal_apply w.2, h]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree_five] at h
  rw [Units.finrank_modTorsion, Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private def logClass (x : U) : L := Additive.ofMul (x : U ⧸ Units.torsion K)

private theorem primitive {A : Type} [AddCommGroup A] [Module.IsTorsionFree ℤ A]
    (x y z : A) (a b c : ℤ) (h : a • x + b • y + c • z = 0)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ i j k : ℤ, i • x + j • y + k • z = 0 ∧ (Odd i ∨ Odd j ∨ Odd k) := by
  by_cases ho : Odd a ∨ Odd b ∨ Odd c
  · exact ⟨a,b,c,h,ho⟩
  simp only [Int.odd_iff] at ho
  have hd : a = 2*(a/2) ∧ b = 2*(b/2) ∧ c = 2*(c/2) := by omega
  have h₂ : (2 : ℤ) • ((a/2) • x + (b/2) • y + (c/2) • z) = 0 := by
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
      ← hd.1, ← hd.2.1, ← hd.2.2, h]
  exact primitive x y z (a/2) (b/2) (c/2) ((smul_eq_zero.mp h₂).resolve_left (by decide))
    (by omega)
termination_by a.natAbs + b.natAbs + c.natAbs
decreasing_by omega

private theorem relation (x y z : U) :
    ∃ i j k : ℤ, (x^i * y^j * z^k = 1 ∨ x^i * y^j * z^k = -1) ∧
      (Odd i ∨ Odd j ∨ Odd k) := by
  let v : Fin 3 → L := ![logClass x,logClass y,logClass z]
  let : Module.Free ℤ L := Module.Free.of_basis (Units.basisModTorsion K)
  let : Module.Finite ℤ L := Module.Finite.of_basis (Units.basisModTorsion K)
  have hl : ¬ LinearIndependent ℤ v := by
    intro hi
    have hb := hi.fintype_card_le_finrank
    rw [unit_rank, Fintype.card_fin] at hb
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hl
  rw [Fin.sum_univ_three] at hg
  have hn : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨a,b,c,h,ho⟩ := primitive (logClass x) (logClass y) (logClass z) _ _ _ hg hn
  refine ⟨a,b,c,?_,ho⟩
  have ht : x^a * y^b * z^c ∈ Units.torsion K := by
    apply (QuotientGroup.eq_one_iff _).mp
    apply Additive.ofMul.injective
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ofMul_mul, ofMul_zpow, ofMul_one]
    exact h
  exact Units.torsion_eq_one_or_neg_one_of_odd_finrank
    (by rw [degree_five]; decide) ⟨_,ht⟩

private def r : 𝓞 K := ⟨α, by
  change IsIntegral ℤ α
  apply IsIntegral.of_pow (show 0 < 5 by decide)
  rw [root_five]
  exact_mod_cast (isIntegral_intCast (R := ℤ) (B := K) 2)⟩

private theorem r_five : r^5 = 2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_ofNat]
  exact root_five

private def E (a b c d e : ℤ) : 𝓞 K := a + b*r + c*r^2 + d*r^3 + e*r^4

private theorem E_inj {a b c d e f g h i j : ℤ} (he : E a b c d e = E f g h i j) :
    a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j := by
  let p := AdjoinRoot.powerBasis irr.out.ne_zero
  have hn : p.dim = 5 := p.finrank.symm.trans degree_five
  have hl : LinearIndependent ℚ (fun k : Fin 5 => α ^ k.val) := by
    have h₀ := p.basis.linearIndependent.comp (finCongr hn.symm) (finCongr hn.symm).injective
    simp only [Function.comp_def, PowerBasis.basis_eq_pow] at h₀
    exact h₀
  have hl' : LinearIndependent ℤ (fun k : Fin 5 => α ^ k.val) := by
    apply hl.restrict_scalars
    simpa only [zsmul_eq_mul, mul_one] using (Int.cast_injective (α := ℚ))
  have h' := congrArg (algebraMap (𝓞 K) K) he
  simp only [E, map_add, map_mul, map_pow, map_intCast, show algebraMap (𝓞 K) K r = α by rfl] at h'
  have h₁ := Fintype.linearIndependent_iffₛ.mp hl' ![a,b,c,d,e] ![f,g,h,i,j]
  have h₂ := h₁ (by simpa [Fin.sum_univ_five, zsmul_eq_mul] using h')
  exact ⟨h₂ 0, h₂ 1, h₂ 2, h₂ 3, h₂ 4⟩

private theorem E_mul (a b c d e f g h i j : ℤ) :
    E a b c d e * E f g h i j =
      E (a*f + 2*(b*j+c*i+d*h+e*g)) (a*g+b*f+2*(c*j+d*i+e*h))
        (a*h+b*g+c*f+2*(d*j+e*i)) (a*i+b*h+c*g+d*f+2*(e*j)) (a*j+b*i+c*h+d*g+e*f) := by
  unfold E
  push_cast
  linear_combination ((b:𝓞 K)*j+c*i+d*h+e*g + (c*j+d*i+e*h : 𝓞 K)*r +
    (d*j+e*i : 𝓞 K)*r^2 + (e*j : 𝓞 K)*r^3) * r_five

private theorem E_sq (a b c d e : ℤ) :
    E a b c d e ^ 2 = E (a*a + 2*(2*b*e+2*c*d)) (2*a*b+2*(2*c*e+d*d))
      (2*a*c+b*b+2*(2*d*e)) (2*a*d+2*b*c+2*(e*e)) (2*a*e+2*b*d+c*c) := by
  rw [pow_two, E_mul]
  congr 1 <;> ring

private def Inside (x : 𝓞 K) : Prop := ∃ a b c d e : ℤ, x = E a b c d e

private theorem Inside.mul {x y : 𝓞 K} (hx : Inside x) (hy : Inside y) : Inside (x*y) := by
  obtain ⟨a,b,c,d,e,rfl⟩ := hx
  obtain ⟨f,g,h,i,j,rfl⟩ := hy
  exact ⟨_,_,_,_,_,E_mul a b c d e f g h i j⟩

private theorem E_one : E 1 0 0 0 0 = 1 := by simp [E]

private theorem Inside.pow {x : 𝓞 K} (hx : Inside x) (n : ℕ) : Inside (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨1,0,0,0,0,E_one.symm⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx

private theorem inside_zpow {x : U} (hx : Inside x) (hi : Inside (↑x⁻¹ : 𝓞 K)) (n : ℤ) :
    Inside (↑(x^n) : 𝓞 K) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hx.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact hi.pow (n+1)

private def u : U := Units.mkOfMulEqOne (E 1 2 0 (-1) (-1)) (E 5 4 4 3 3) (by
  rw [E_mul]; norm_num; exact E_one)

private def v : U := Units.mkOfMulEqOne (E (-1) 1 0 0 0) (E 1 1 1 1 1) (by
  rw [E_mul]; norm_num; exact E_one)

private theorem uv : (↑u : 𝓞 K) * (↑v : 𝓞 K) = E (-3) (-1) 2 1 0 := by
  change E 1 2 0 (-1) (-1) * E (-1) 1 0 0 0 = _
  rw [E_mul]; norm_num

private def Valid (a b c d e : ℤ) : Prop :=
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = -1 ∧ e = -1) ∨
  (a = -1 ∧ b = -2 ∧ c = 0 ∧ d = 1 ∧ e = 1) ∨
  (a = -1 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = 1 ∧ b = -1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = -3 ∧ b = -1 ∧ c = 2 ∧ d = 1 ∧ e = 0) ∨
  (a = 3 ∧ b = 1 ∧ c = -2 ∧ d = -1 ∧ e = 0)

private theorem E_neg (a b c d e : ℤ) : -E a b c d e = E (-a) (-b) (-c) (-d) (-e) := by
  unfold E
  push_cast
  ring

private theorem choices (t : U) (ht : t = 1 ∨ t = -1) (j k : ℤ) :
    ∃ a b c d e : ℤ, Valid a b c d e ∧
      (↑(t * u^(j%2) * v^(k%2)) : 𝓞 K) = E a b c d e ∧
      (Odd b ∨ Odd d ∨ (j%2 = 0 ∧ k%2 = 0)) := by
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  have hk : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases hj with hj|hj <;> rcases hk with hk|hk <;> rw [hj,hk]
  · rcases ht with rfl | rfl
    · exact ⟨1,0,0,0,0,by simp [Valid,E_one]⟩
    · exact ⟨-1,0,0,0,0,by simp [Valid,E]⟩
  · rcases ht with rfl | rfl
    · refine ⟨-1,1,0,0,0,by simp [Valid],?_,by decide⟩
      rw [zpow_zero, zpow_one, one_mul, one_mul]; rfl
    · refine ⟨1,-1,0,0,0,by simp [Valid],?_,by decide⟩
      rw [zpow_zero, zpow_one, mul_one, neg_one_mul, Units.val_neg]
      change -E (-1) 1 0 0 0 = _
      rw [E_neg]; norm_num
  · rcases ht with rfl | rfl
    · refine ⟨1,2,0,-1,-1,by simp [Valid],?_,by decide⟩
      rw [zpow_one, zpow_zero, one_mul, mul_one]; rfl
    · refine ⟨-1,-2,0,1,1,by simp [Valid],?_,by decide⟩
      rw [zpow_one, zpow_zero, mul_one, neg_one_mul, Units.val_neg]
      change -E 1 2 0 (-1) (-1) = _
      rw [E_neg]; norm_num
  · rcases ht with rfl | rfl
    · refine ⟨-3,-1,2,1,0,by simp [Valid],?_,by decide⟩
      rw [zpow_one, zpow_one, one_mul, Units.val_mul, uv]
    · refine ⟨3,1,-2,-1,0,by simp [Valid],?_,by decide⟩
      rw [zpow_one, zpow_one, neg_one_mul, neg_mul, Units.val_neg, Units.val_mul, uv, E_neg]
      norm_num

-- Isolate the parity of each exponent in the relation. The resulting square root
-- involves only powers of the given units, including negative powers.
private theorem split_relation (x : U) (i j k : ℤ) :
    x^(i%2) = (x^i * u^j * v^k * u^(j%2) * v^(k%2)) *
      (x^((i%2-i)/2) * u^((-j-j%2)/2) * v^((-k-k%2)/2))^2 := by
  have hs (y : U) (n : ℤ) : (y^n)^2 = y^(n*2) := by rw [zpow_mul, zpow_two, pow_two]
  rw [mul_pow, mul_pow, hs, hs, hs]
  symm
  calc
    _ = (x^i * x^((i%2-i)/2*2)) * (u^j * u^(j%2) * u^((-j-j%2)/2*2)) *
        (v^k * v^(k%2) * v^((-k-k%2)/2*2)) := by ac_rfl
    _ = _ := by
      rw [← zpow_add, ← zpow_add u, ← zpow_add u, ← zpow_add v, ← zpow_add v,
        show i + (i%2-i)/2*2 = i%2 by omega, show j + j%2 + (-j-j%2)/2*2 = 0 by omega,
        show k + k%2 + (-k-k%2)/2*2 = 0 by omega, zpow_zero, zpow_zero, mul_one, mul_one]

private theorem square_parity {a b c d e : ℤ} {w : 𝓞 K} (hw : Inside w)
    (he : 1 = E a b c d e * w^2) : b%2 = 0 ∧ d%2 = 0 := by
  have hh : E a b c d e = (E a b c d e * w)^2 := by
    calc
      _ = E a b c d e * 1 := (mul_one _).symm
      _ = _ := by rw [he]; ring
  obtain ⟨p,q,s,t,m,hr⟩ := Inside.mul (x := E a b c d e) ⟨a,b,c,d,e,rfl⟩ hw
  rw [hr, E_sq] at hh
  obtain ⟨_,hb,_,hd,_⟩ := E_inj hh
  rw [hb,hd]
  simp only [mul_assoc, ← mul_add]
  omega

private theorem classify (x : U) (hx : Inside (↑x : 𝓞 K)) (hi : Inside (↑x⁻¹ : 𝓞 K)) :
    ∃ a b c d e : ℤ, Valid a b c d e ∧
      ∃ w : 𝓞 K, Inside w ∧ (↑x : 𝓞 K) = E a b c d e * w^2 := by
  obtain ⟨i,j,k,ht,ho⟩ := relation x u v
  obtain ⟨a,b,c,d,e,ha,hb,hc⟩ := choices _ ht j k
  let w := x^((i%2-i)/2) * u^((-j-j%2)/2) * v^((-k-k%2)/2)
  have hw : Inside (↑w : 𝓞 K) := by
    have hu := inside_zpow (x := u) ⟨1,2,0,-1,-1,rfl⟩ ⟨5,4,4,3,3,rfl⟩ ((-j-j%2)/2)
    have hv := inside_zpow (x := v) ⟨-1,1,0,0,0,rfl⟩ ⟨1,1,1,1,1,rfl⟩ ((-k-k%2)/2)
    exact ((inside_zpow hx hi ((i%2-i)/2)).mul hu).mul hv
  have hs : (↑(x^(i%2)) : 𝓞 K) = E a b c d e * (w : 𝓞 K)^2 := by
    rw [split_relation, Units.val_mul, hb, Units.val_pow_eq_pow_val]
  have hp : i%2 = 1 := by
    by_contra hp
    rw [show i%2 = 0 by omega, zpow_zero, Units.val_one] at hs
    have h := square_parity hw hs
    simp only [Int.odd_iff] at hc ho
    omega
  rw [hp, zpow_one] at hs
  exact ⟨a,b,c,d,e,ha,w,hw,hs⟩

end
end QuinticUnits

open QuinticUnits in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.H2 := by
  intro a b c d e f g h i j h₀ h₁ h₂ h₃ h₄
  have hx : E a b c d e * E f g h i j = 1 := by
    rw [E_mul,h₀,h₁,h₂,h₃,h₄,E_one]
  let x := Units.mkOfMulEqOne _ _ hx
  obtain ⟨p,q,s,t,m,hv,w,⟨a',b',c',d',e',hw⟩,he⟩ :=
    classify x ⟨a,b,c,d,e,rfl⟩ ⟨f,g,h,i,j,rfl⟩
  change E a b c d e = _ at he
  rw [hw, E_sq, E_mul] at he
  exact ⟨p,q,s,t,m,a',b',c',d',e',hv,E_inj he⟩

