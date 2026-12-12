import OMAReductions.R_oeis_a344621_R1
import Mathlib

/-!
# Simultaneous quadratic nonresidues in a Pythagorean triple

This proves the finite-field step H1 in the OMA reduction of Zhi-Wei Sun's
OEIS A344621. Yan Li and Haoyuan Wang previously evaluated the unrestricted
counts using Jacobi sums. Here a uniform norm estimate suffices. If `N`
counts the parameters with all three quadratic characters negative, then
`8 * N ≥ p - 33 - 16 * √p`. This is positive for every prime `p > 3120`.
The small positive integer representative required by Sun is the separate H2.

The OMA statement is due to @coleman415 and the reduction to @jh005479-sudo.
Li and Wang, *The number of quadratic residue Pythagorean triples*,
https://doi.org/10.1142/S1793042126500247
https://oeis.org/A344621
https://github.com/lefttosolve2/open-math-agents/pull/166691

Formalized with OpenAI Codex.
-/

open Finset
namespace OMA.PythagoreanNonresidues
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev Char (p : ℕ) := DirichletCharacter ℂ p

theorem char_norm_le (χ : Char p) (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    rw [MulChar.map_nonunit _ (not_isUnit_zero)]
    simp
  obtain ⟨u,rfl⟩ := (isUnit_iff_ne_zero.mpr hx)
  exact le_of_eq (by simpa only [MulChar.coe_equivToUnitHom] using
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u))

theorem star_jacobi (χ φ : Char p) :
    star (jacobiSum χ φ) = jacobiSum χ⁻¹ φ⁻¹ := by
  simp [jacobiSum, MulChar.star_apply']

theorem norm_jacobi (χ φ : Char p) (hφ : φ ≠ 1) :
    ‖jacobiSum χ φ‖ ≤ Real.sqrt p := by
  have one : (1:ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by
    rw [one_pow]; exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le)
  by_cases hc : χ=1
  · subst χ
    simpa [jacobiSum_one_nontrivial hφ] using one
  by_cases h : χ*φ=1
  · rw [←mul_eq_one_iff_inv_eq.mp h,jacobiSum_nontrivial_inv hc,norm_neg]
    exact (char_norm_le χ (-1)).trans one
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq (ZMod p) p]; simpa using (Fact.out : Nat.Prime p).ne_zero.symm
  have E := jacobiSum_mul_jacobiSum_inv hchar hc hφ h
  rw [←star_jacobi] at E
  have F := congrArg norm E
  rw [norm_mul,norm_star,ZMod.card] at F
  apply Real.le_sqrt_of_sq_le
  simpa [pow_two] using F.le

theorem lift_count (η : Char p) {d : ℕ} (hd : 0<d) :
    (Finset.univ.filter (fun θ : Char p => θ^d=η)).card ≤ d := by
  classical
  let e := (MulChar.mulEquiv_units (ZMod p) ℂ).some
  let a : ZMod p := e η
  let R := Polynomial.nthRoots d a
  calc
    _ ≤ R.toFinset.card := Finset.card_le_card_of_injOn (fun θ => (e θ : ZMod p))
          (by intro θ hθ
              apply Multiset.mem_toFinset.mpr
              apply (Polynomial.mem_nthRoots hd).mpr
              have h := (Finset.mem_filter.mp hθ).2
              change ((e θ : (ZMod p)ˣ) : ZMod p)^d = (e η : ZMod p)
              simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p))
                (by rw [←map_pow,h] : e θ ^ d=e η))
          (by intro x _ y _ h; exact e.injective (Units.ext h))
    _ ≤ R.card := Multiset.toFinset_card_le R
    _ ≤ d := Polynomial.card_nthRoots d a
end
end OMA.PythagoreanNonresidues

open Finset
namespace OMA.PythagoreanNonresidues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem orth_row (η θ : Char p) {d : ℕ} (hd : 0<d) :
    ∑ x : ZMod p, η x * θ (x^d)⁻¹ = if θ^d=η then (p.totient : ℂ) else 0 := by
  classical
  have h (x : ZMod p) : η x * θ (x^d)⁻¹ = (η*(θ^d)⁻¹) x := by
    rw [MulChar.mul_apply,MulChar.inv_apply',MulChar.pow_apply' _ hd.ne',←map_pow,inv_pow]
  simp_rw [h]
  by_cases heq : θ^d=η
  · subst η
    simp only [mul_inv_cancel,if_true]
    simpa only [ZMod.card_units_eq_totient] using
      (MulChar.sum_one_eq_card_units (R:=ZMod p) (R':=ℂ))
  · rw [if_neg heq]
    apply MulChar.sum_eq_zero_of_ne_one
    intro H
    apply heq
    exact (mul_inv_eq_one.mp H).symm

theorem delta (η : Char p) (f : ZMod p → ℂ) (d : ℕ) (x : ZMod p) :
    (p.totient : ℂ) * (η x*f (x^d)) =
      ∑ y : ZMod p, (η x*f y) * ∑ θ : Char p, θ (x^d)⁻¹ * θ y := by
  classical
  by_cases hx : x=0
  · subst x
    simp [MulChar.map_zero]
  have hu := isUnit_iff_ne_zero.mpr (pow_ne_zero d hx)
  simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  simp [mul_ite]
  ring

/-- Character orthogonality expresses a twisted sum over powers as a sum over the character lifts. -/
theorem power_transform (η : Char p) (f : ZMod p → ℂ) {d : ℕ} (hd : 0<d) :
    ∑ x : ZMod p, η x*f (x^d) =
      ∑ θ ∈ Finset.univ.filter (fun θ : Char p => θ^d=η), ∑ y : ZMod p, θ y*f y := by
  classical
  have hn : (p.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Fact.out : Nat.Prime p).pos).ne'
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ θ : Char p,
           (η x*θ (x^d)⁻¹) * (θ y*f y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [delta η f d x]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ θ : Char p, (∑ x : ZMod p, η x*θ (x^d)⁻¹)*(∑ y : ZMod p, θ y*f y) := by
      conv_lhs =>
        enter [2,x]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp_rw [orth_row η _ hd]
      rw [Finset.sum_filter,Finset.mul_sum]
      simp only [ite_mul,zero_mul,mul_ite,mul_zero]

end
end OMA.PythagoreanNonresidues

open Finset
namespace OMA.PythagoreanNonresidues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem affine (θ φ : Char p) {b : ZMod p} (hb : b ≠ 0) :
    ∑ y : ZMod p, θ y*φ (y-b) = (θ b*φ (-b))*jacobiSum θ φ := by
  classical
  calc
    _ = ∑ t : ZMod p, θ (b*t)*φ (b*t-b) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ b hb) (fun y => θ y*φ (y-b))).symm
    _ = _ := by
      rw [jacobiSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [show b*t-b = (-b)*(1-t) by ring,map_mul,map_mul]
      ring

/-- Each character lift contributes a Jacobi sum of norm at most the square root of the modulus. -/
theorem norm_binomial (η φ : Char p) (hφ : φ ≠ 1) {b : ZMod p} (hb : b ≠ 0)
    {d : ℕ} (hd : 0<d) :
    ‖∑ x : ZMod p, η x*φ (x^d-b)‖ ≤ (d:ℝ)*Real.sqrt p := by
  classical
  rw [power_transform η (fun y => φ (y-b)) hd]
  let L := Finset.univ.filter (fun θ : Char p => θ^d=η)
  change ‖∑ θ ∈ L, ∑ y : ZMod p, θ y * φ (y-b)‖ ≤ _
  calc
    _ ≤ ∑ θ ∈ L, ‖∑ y : ZMod p, θ y*φ (y-b)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ L, Real.sqrt p := by
      apply sum_le_sum
      intro θ _
      rw [affine _ _ hb,norm_mul,norm_mul]
      calc
        _ ≤ 1*1*Real.sqrt p := by
          gcongr
          · exact char_norm_le _ _
          · exact char_norm_le _ _
          · exact norm_jacobi θ φ hφ
        _ = _ := by simp
    _ = (L.card:ℝ)*Real.sqrt p := by simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast lift_count η hd

end
end OMA.PythagoreanNonresidues

open Finset
namespace OMA.PythagoreanNonresidues
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev quad (p : ℕ) [Fact p.Prime] := quadraticChar (ZMod p)
def q (x : ZMod p) : ℝ := quad p x
def unitTerm (x : ZMod p) : ℝ := (1 : MulChar (ZMod p) ℤ) x
def twist (η : MulChar (ZMod p) ℤ) (d : ℕ) (b : ZMod p) : ℝ :=
  ∑ x : ZMod p, (η x : ℝ)*q (x^d-b)

theorem twist_bound (hp : p ≠ 2) (η : MulChar (ZMod p) ℤ) {d : ℕ} (hd : 0<d)
    {b : ZMod p} (hb : b ≠ 0) : |twist η d b| ≤ (d:ℝ)*Real.sqrt p := by
  have hφ : (quad p).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rwa [ringChar.eq (ZMod p) p]))
  have H := norm_binomial (η.ringHomComp (Int.castRingHom ℂ)) _ hφ hb hd
  change ‖∑ x : ZMod p, (η x : ℂ)*((quad p) (x^d-b) : ℂ)‖ ≤ _ at H
  have E : (twist η d b : ℂ) = ∑ x : ZMod p, (η x : ℂ)*((quad p) (x^d-b) : ℂ) := by
    simp only [twist,q,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [← E,Complex.norm_real,Real.norm_eq_abs] at H
  exact H

theorem q_mul (a b : ZMod p) : q (a*b) = q a*q b := by
  simp [q,map_mul]
theorem unit_q (x : ZMod p) : unitTerm x*q x=q x := by
  by_cases h:x=0
  · subst x
    simp [q,MulChar.map_zero]
  · simp [unitTerm,MulChar.one_apply (isUnit_iff_ne_zero.mpr h)]
theorem sum_q (hp : p≠2) : ∑ x : ZMod p, q x=0 := by
  have h := quadraticChar_sum_zero (F:=ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  unfold q
  exact_mod_cast h
theorem sum_unit : ∑ x : ZMod p, unitTerm x=(p:ℝ)-1 := by
  have H := MulChar.sum_one_eq_card_units (R:=ZMod p) (R':=ℤ)
  rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)] at H
  unfold unitTerm
  rw [←Int.cast_sum,H]
  push_cast [Nat.cast_sub (Fact.out : Nat.Prime p).one_le]
  rfl

def weight (x : ZMod p) : ℝ :=
  unitTerm x*(1-q (2*x))*(1-q (x^2-1))*(1-q (x^2+1))

/-- Expand the three sign conditions. The identity `(x²-1)(x²+1)=x⁴-1` leaves six binomial sums. -/
theorem weight_formula (hp : p≠2) :
    ∑ x : ZMod p, weight x =
      (p:ℝ)-1 - twist (p:=p) 1 2 1 - twist (p:=p) 1 2 (-1) + twist (p:=p) 1 4 1 +
      q (2 : ZMod p) * (twist (quad p) 2 1 + twist (quad p) 2 (-1) - twist (quad p) 4 1) := by
  have H (x : ZMod p) : weight x =
      unitTerm x - q (2 : ZMod p)*q x - unitTerm x*q (x^2-1) - unitTerm x*q (x^2-(-1)) +
      unitTerm x*q (x^4-1) + q (2 : ZMod p)*(q x*q (x^2-1) + q x*q (x^2-(-1)) - q x*q (x^4-1)) := by
    rw [weight,q_mul,show x^4-1=(x^2-1)*(x^2+1) by ring,q_mul,sub_neg_eq_add]
    linear_combination (q (2 : ZMod p) * (q (x^2-1)-1) * (1-q (x^2+1))) * unit_q x
  simp_rw [H]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [sum_unit,sum_q hp,mul_zero,sub_zero]
  rfl
end
end OMA.PythagoreanNonresidues

open Finset
namespace OMA.PythagoreanNonresidues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem q_range (x : ZMod p) : -(1:ℝ) ≤ q x ∧ q x ≤ 1 := by
  by_cases hx : x=0
  · subst x
    simp [q,MulChar.map_zero]
  rcases quadraticChar_dichotomy hx with h|h <;>
    simp [q,h]

theorem factor_range (x : ZMod p) : 0 ≤ 1-q x ∧ 1-q x ≤ 2 := by
  obtain ⟨lo,hi⟩ := q_range x
  constructor <;> linarith

theorem unit_range (x : ZMod p) : 0 ≤ unitTerm x ∧ unitTerm x ≤ 1 := by
  by_cases hx : x=0
  · subst x
    simp [unitTerm,MulChar.map_zero]
  · simp [unitTerm,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

theorem weight_le_eight (x : ZMod p) : weight x ≤ 8 := by
  unfold weight
  obtain ⟨_,u⟩ := unit_range x
  obtain ⟨a0,a⟩ := factor_range (2*x)
  obtain ⟨b0,b⟩ := factor_range (x^2-1)
  obtain ⟨c0,c⟩ := factor_range (x^2+1)
  calc
    _ ≤ 1*2*2*2 := mul_le_mul (mul_le_mul (mul_le_mul u a a0 (by norm_num)) b b0 (by norm_num)) c c0 (by norm_num)
    _ = _ := by norm_num

def Witness (x : ZMod p) : Prop :=
  ¬IsSquare (2*x) ∧ ¬IsSquare (x^2-1) ∧ ¬IsSquare (x^2+1)

/-- Away from fourth roots of unity, a positive weight forces all three nonsquare conditions. -/
theorem off_support {x : ZMod p} (h2 : (2:ZMod p)≠0) (hr : x^4≠1) (hf : ¬Witness x) :
    weight x=0 := by
  by_cases hx : x=0
  · subst x
    simp [weight,unitTerm,MulChar.map_zero]
  have hb : x^2-1≠0 := by
    intro e
    apply hr
    rw [show x^4=(x^2)^2 by ring,sub_eq_zero.mp e,one_pow]
  have hc : x^2+1≠0 := by
    intro e
    apply hr
    rw [show x^4=(x^2)^2 by ring,eq_neg_of_add_eq_zero_left e]
    norm_num
  have sq (z : ZMod p) (nz : z≠0) (hz : IsSquare z) : q z=1 := by
    have e := (quadraticChar_one_iff_isSquare nz).mpr hz
    simp [q,e]
  by_cases a : IsSquare (2*x)
  · simp [weight,sq _ (mul_ne_zero h2 hx) a]
  by_cases b : IsSquare (x^2-1)
  · simp [weight,sq _ hb b]
  have c : IsSquare (x^2+1) := by
    by_contra hc'
    exact hf ⟨a,b,hc'⟩
  simp [weight,sq _ hc c]

theorem fourth_roots : (Finset.univ.filter (fun x : ZMod p => x^4=1)).card ≤ 4 := by
  classical
  let roots := Polynomial.nthRoots 4 (1:ZMod p)
  calc
    _ ≤ roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide : 0<4)).mpr (Finset.mem_filter.mp hx).2)
    _ ≤ roots.card := Multiset.toFinset_card_le roots
    _ ≤ 4 := Polynomial.card_nthRoots 4 1

open scoped Classical in
theorem weight_count (h2 : (2:ZMod p)≠0) :
    ∑ x : ZMod p, weight x ≤
      8 * ((Finset.univ.filter (Witness (p:=p))).card : ℝ) + 32 := by
  classical
  have point (x : ZMod p) : weight x ≤
      (if Witness x then (8:ℝ) else 0) + (if x^4=1 then 8 else 0) := by
    by_cases h : Witness x
    · split_ifs <;> linarith [weight_le_eight x]
    by_cases hr : x^4=1
    · simp [h,hr,weight_le_eight]
    · simp [h,hr,off_support h2 hr h]
  calc
    _ ≤ _ := sum_le_sum fun x _ => point x
    _ = 8 * ((Finset.univ.filter (Witness (p:=p))).card : ℝ) +
          8 * ((Finset.univ.filter (fun x : ZMod p => x^4=1)).card : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite,mul_comm]
    _ ≤ _ := by
      have h : (((Finset.univ.filter (fun x : ZMod p => x^4=1)).card : ℕ):ℝ) ≤ 4 := by exact_mod_cast fourth_roots (p:=p)
      linarith

theorem weight_lower (hp : p≠2) (h2 : (2:ZMod p)≠0) :
    (p:ℝ)-1-16*Real.sqrt p ≤ ∑ x : ZMod p, weight x := by
  have bound (η : MulChar (ZMod p) ℤ) (d : ℕ) (hd : 0<d) (b : ZMod p) (hb : b≠0) :=
    abs_le.mp (twist_bound hp η hd hb)
  obtain ⟨a,A⟩ := bound 1 2 (by decide) 1 one_ne_zero
  obtain ⟨b,B⟩ := bound 1 2 (by decide) (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨c,C⟩ := bound 1 4 (by decide) 1 one_ne_zero
  obtain ⟨d,D⟩ := bound (quad p) 2 (by decide) 1 one_ne_zero
  obtain ⟨e,E⟩ := bound (quad p) 2 (by decide) (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨f,F⟩ := bound (quad p) 4 (by decide) 1 one_ne_zero
  have h : q (2:ZMod p)=1 ∨ q (2:ZMod p) = -1 := by
    unfold q
    exact_mod_cast quadraticChar_dichotomy h2
  rw [weight_formula hp]
  rcases h with h|h <;> rw [h] <;> push_cast at * <;> linarith

open scoped Classical in
/-- A uniform lower bound on the number of unrestricted simultaneous nonsquare parameters. -/
theorem count_bound (hp : 2<p) :
    (p:ℝ)-33-16*Real.sqrt p ≤ 8*((Finset.univ.filter (Witness (p:=p))).card:ℝ) := by
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    exact mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  linarith [weight_lower hp.ne' h2,weight_count h2]

theorem exists_witness (hp : 3120<p) : ∃ x : ZMod p, Witness x := by
  classical
  have hi : (32:ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by
    norm_num
    exact_mod_cast (show 1024≤p by omega))
  have lower := count_bound (p:=p) (by omega)
  have ps : (3120:ℝ)<p := by exact_mod_cast hp
  have s := Real.sq_sqrt (show (0:ℝ)≤p by positivity)
  have pos : 0 < ((Finset.univ.filter (Witness (p:=p))).card:ℝ) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (p:ℝ)) (sub_nonneg.mpr hi)]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by exact_mod_cast pos)
  exact ⟨x,(Finset.mem_filter.mp hx).2⟩

end
end OMA.PythagoreanNonresidues

theorem OMA.solution : OMA.R_oeis_a344621_R1.H1 := by
  intro p hp large
  letI : Fact p.Prime := ⟨hp⟩
  exact OMA.PythagoreanNonresidues.exists_witness large
