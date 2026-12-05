import OMAStatements.S_mo_235203
import Mathlib

/-!
Take A = ℤ and choose a transcendental 2-adic integer a. Let B be the subring
of ℚ[X] consisting of the polynomials that take a 2-adically integral value
at a. The units of B are precisely the rational constants of 2-adic norm one,
so adding an even integer to a unit preserves invertibility. On the other hand
the ordinary Jacobson radical is zero and 2 is nonzero.

The proof that B is a principal ideal domain uses rational approximation in
the 2-adic field. Every ideal extends to a principal ideal in ℚ[X]. A suitably
rescaled generator belongs to B and generates the original ideal. This gives a
Jacobson principal ideal domain for the existence question in addition to the
catalog's assertion over the real and complex fields.

For the wider class of rings of integer-valued polynomials see Giulio
Peruginelli, *Polynomial Dedekind domains with finite residue fields of prime
characteristic* (https://arxiv.org/abs/2207.04280).
-/

namespace RelativeRadical
open Polynomial Ideal
open scoped Polynomial
noncomputable section

private theorem generic_point : ∃ a : ℚ_[2], ‖a‖ ≤ 1 ∧ Transcendental ℚ a := by
  let S := {x : ℚ_[2] | IsAlgebraic ℚ x}
  have : Countable S := (Algebraic.countable ℚ ℚ_[2]).to_subtype
  have hd := dense_iInter_of_isOpen (fun x : S => (isOpen_compl_singleton : IsOpen {x.val}ᶜ))
    (fun x : S => dense_compl_singleton x.val)
  obtain ⟨a,ha,hb⟩ := hd.exists_mem_open (Metric.isOpen_ball : IsOpen (Metric.ball (0:ℚ_[2]) 1))
    ⟨0, Metric.mem_ball_self (by norm_num)⟩
  refine ⟨a,(by simpa [Metric.mem_ball,dist_zero_right] using hb : ‖a‖ < 1).le,?_⟩
  intro h
  exact (Set.mem_iInter.mp ha ⟨a,h⟩) rfl

abbrev ev (a : ℚ_[2]) : ℚ[X] →+* ℚ_[2] := (aeval a).toRingHom
def B (a : ℚ_[2]) : Subring ℚ[X] := (PadicInt.subring 2).comap (ev a)
private theorem bounded {a : ℚ_[2]} (f : B a) : ‖ev a f.val‖ ≤ 1 := f.property
def values (a : ℚ_[2]) : B a →+* ℤ_[2] :=
  (ev a |>.comp (B a).subtype).codRestrict (PadicInt.subring 2) (fun f => f.property)

private theorem approximate (x y : ℚ_[2]) (hy : y ≠ 0) :
    ∃ q : ℚ, ‖x+q*y‖ ≤ 1 := by
  have op : IsOpen {z : ℚ_[2] | ‖x+z*y‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have ex : Set.Nonempty {z : ℚ_[2] | ‖x+z*y‖ < 1} := ⟨-x/y,by simp [hy]⟩
  obtain ⟨q,hq⟩ := (Padic.denseRange_ratCast (p := 2)).exists_mem_open op ex
  exact ⟨q,le_of_lt hq⟩

private theorem generic_onto (a : ℚ_[2]) (ha : Transcendental ℚ a) (f : ℚ[X]) (hf : f ≠ 0) :
    Function.Surjective ((AdjoinRoot.mk f).comp (B a).subtype) := by
  have he : ev a f ≠ 0 := fun h => ha ⟨f,hf,h⟩
  intro z
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨q,hq⟩ := approximate (ev a g) (ev a f) he
  refine ⟨⟨g+C q*f,?_⟩,?_⟩
  · change ‖ev a (g+C q*f)‖ ≤ 1
    simpa [ev] using hq
  · change AdjoinRoot.mk f (g+C q*f) = _
    simp [AdjoinRoot.mk_eq_zero.mpr (dvd_refl f)]

private theorem largest (a : ℚ_[2]) (ha : Transcendental ℚ a) (I : Ideal (B a)) (hI : I ≠ ⊥) :
    ∃ f ∈ I, 0 < ‖ev a f.val‖ ∧ ∀ g ∈ I, ‖ev a g.val‖ ≤ ‖ev a f.val‖ := by
  classical
  let D (n : ℕ) := ∃ x ∈ I, values a x ≠ 0 ∧ (values a x).valuation = n
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have evne {g : B a} (h : g ≠ 0) : values a g ≠ 0 := by
    intro h0
    exact ha ⟨g.val,fun hg => h (Subtype.ext hg),congrArg Subtype.val h0⟩
  have he : ∃ n, D n := ⟨_,x,hx,evne hx',rfl⟩
  obtain ⟨f,hf,hn,hk⟩ := Nat.find_spec he
  refine ⟨f,hf,norm_pos_iff.mpr (fun h => hn (Subtype.ext h)),?_⟩
  intro g hg
  change ‖values a g‖ ≤ ‖values a f‖
  by_cases h : values a g = 0
  · simp [h]
  have hmin := Nat.find_min' he (show D (values a g).valuation from ⟨g,hg,h,rfl⟩)
  rw [PadicInt.norm_eq_zpow_neg_valuation h,PadicInt.norm_eq_zpow_neg_valuation hn,hk]
  exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast neg_le_neg (Nat.cast_le.mpr hmin : (Nat.find he : ℤ) ≤ _))

private theorem lift_divisor {a : ℚ_[2]} {x y : B a} (hy : 0 < ‖ev a y.val‖)
    (hv : ‖ev a x.val‖ ≤ ‖ev a y.val‖) (h : y.val ∣ x.val) : y ∣ x := by
  obtain ⟨r,hr⟩ := h
  rw [hr,map_mul,norm_mul] at hv
  exact ⟨⟨r,(mul_le_mul_iff_right₀ hy).mp (by simpa using hv)⟩,Subtype.ext hr⟩

/-- Every ideal is principal. Normalize a generator over Q[X] to have the
largest 2-adic norm attained in the original ideal. Reduction modulo a member
attaining that norm descends the generator back to the original ideal. -/
theorem principal (a : ℚ_[2]) (ha : Transcendental ℚ a) : IsPrincipalIdealRing (B a) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · subst I; infer_instance
  obtain ⟨f,hf,hpos,hmax⟩ := largest a ha I hI
  let J := I.map (B a).subtype
  let d := Submodule.IsPrincipal.generator J
  have hspan : Ideal.span {d} = J := Ideal.span_singleton_generator J
  have hfJ : f.val ∈ J := Ideal.mem_map_of_mem _ hf
  have hd0 : d ≠ 0 := by
    intro h
    rw [← hspan,h] at hfJ
    simp at hfJ
    simp [hfJ] at hpos
  have hd : ev a d ≠ 0 := fun h => ha ⟨d,hd0,h⟩
  let v := ev a f.val / ev a d
  have hv : v ≠ 0 := div_ne_zero (norm_pos_iff.mp hpos) hd
  obtain ⟨c,hc⟩ := (Padic.denseRange_ratCast (p := 2)).exists_dist_lt v (norm_pos_iff.mpr hv)
  have hcn : ‖(c : ℚ_[2])‖ = ‖v‖ := Padic.norm_eq_of_norm_sub_lt_right (by rwa [← dist_eq_norm,dist_comm])
  have hc0 : c ≠ 0 := by
    intro hh
    exact (norm_pos_iff.mpr hv).ne (by simpa [hh] using hcn)
  have hnorm : ‖ev a (C c*d)‖ = ‖ev a f.val‖ := by
    rw [map_mul,norm_mul,show ev a (C c) = (c:ℚ_[2]) by simp [ev],hcn,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  let b : B a := ⟨C c*d,hnorm.le.trans (bounded f)⟩
  have hb : ‖ev a b.val‖ = ‖ev a f.val‖ := hnorm
  have hgen : Ideal.span {b.val} = J := by
    change Ideal.span {C c*d} = J
    rw [Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr hc0).map C),hspan]
  let L := (AdjoinRoot.mk f.val).comp (B a).subtype
  have hL : Function.Surjective L := generic_onto a ha _ (by intro h; simp [h] at hpos)
  have hmap : L b ∈ I.map L := by
    change AdjoinRoot.mk f.val b.val ∈ I.map ((AdjoinRoot.mk f.val).comp (B a).subtype)
    rw [← Ideal.map_map]
    apply Ideal.mem_map_of_mem
    change b.val ∈ J
    rw [← hgen]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨i,hi,he⟩ := (Ideal.mem_map_iff_of_surjective L hL).mp hmap
  have hdiv : f.val ∣ (b-i).val := AdjoinRoot.mk_eq_zero.mp (show L (b-i) = 0 by rw [map_sub,he,sub_self])
  have hsmall : ‖ev a (b-i).val‖ ≤ ‖ev a f.val‖ := by
    change ‖ev a (b.val-i.val)‖ ≤ _
    rw [map_sub,sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hb.le (by simpa using hmax i hi))
  have hbI : b ∈ I :=
    (I.sub_mem_iff_left hi).mp (I.mem_of_dvd (lift_divisor hpos hsmall hdiv) hf)
  refine ⟨b,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbI))⟩
  intro g hg
  apply Ideal.mem_span_singleton.mpr
  apply lift_divisor (hb.symm ▸ hpos) ((hmax g hg).trans hb.ge)
  apply Ideal.mem_span_singleton.mp
  rw [hgen]
  exact Ideal.mem_map_of_mem _ hg

private theorem jac_zero (a : ℚ_[2]) (ha : ‖a‖ ≤ 1) : (⊥ : Ideal (B a)).jacobson = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have xmem : X ∈ B a := by simpa [B,ev] using ha
  have h := (Ideal.mem_jacobson_bot.mp hf ⟨X,xmem⟩).map (B a).subtype
  change IsUnit (f.val * X + 1) at h
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp h
  have hr' := congrArg (Polynomial.eval 0) hr
  simp at hr'
  have hzero : f.val * X = 0 := by simpa [hr'] using hr.symm
  exact Subtype.ext ((mul_eq_zero.mp hzero).resolve_right Polynomial.X_ne_zero)

theorem jacobson (a : ℚ_[2]) (hb : ‖a‖ ≤ 1) (ha : Transcendental ℚ a) :
    IsJacobsonRing (B a) := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases h : P = ⊥
  · simpa [h] using jac_zero a hb
  · have := principal a ha
    have := hp.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem unit_const (a : ℚ_[2]) (g : B a) (q : ℚ) (hg : g.val = C q)
    (hq : ‖(q : ℚ_[2])‖ = 1) : IsUnit g := by
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  have hin : C q⁻¹ ∈ B a := by
    change ‖ev a (C q⁻¹)‖ ≤ 1
    simp [ev,hq]
  apply isUnit_iff_dvd_one.mpr
  refine ⟨⟨C q⁻¹,hin⟩,Subtype.ext ?_⟩
  change (1:ℚ[X]) = g.val * C q⁻¹
  simp [hg,← C_mul,hn]

theorem two_relative (a : ℚ_[2]) (m : ℤ) (u : B a) (hu : IsUnit u) :
    IsUnit (u + (m:B a)*2) := by
  obtain ⟨q,_,hq⟩ := Polynomial.isUnit_iff.mp (hu.map (B a).subtype)
  change C q = u.val at hq
  have hu' := PadicInt.isUnit_iff.mp (hu.map (values a))
  change ‖ev a u.val‖ = 1 at hu'
  have hqn : ‖(q : ℚ_[2])‖ = 1 := by simpa [← hq,ev] using hu'
  have hm : ‖(m : ℚ_[2])‖ ≤ 1 := (PadicInt.norm_le_one (m : ℤ_[2]))
  have htwo : ‖(2 : ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have ht : ‖(m : ℚ_[2])*2‖ < 1 := by rw [norm_mul,htwo]; linarith
  apply unit_const a _ (q+(m:ℚ)*2)
  · change u.val + (m:ℚ[X])*2 = _
    rw [← hq]
    simp only [map_add,map_mul,map_intCast,map_ofNat (C : ℚ →+* ℚ[X]) 2]
  · push_cast
    rw [Padic.add_eq_max_of_ne (hqn.symm ▸ ht.ne'),hqn,max_eq_left ht.le]

theorem exists_jacobson_example :
    ∃ a : ℚ_[2], IsPrincipalIdealRing (B a) ∧ IsJacobsonRing (B a) ∧ (2 : B a) ∉ (⊥ : Ideal (B a)).jacobson ∧
        ∀ (m : ℤ) (u : B a), IsUnit u → IsUnit (u + (m:B a)*2) := by
  obtain ⟨a,hb,ha⟩ := generic_point
  refine ⟨a,principal a ha,jacobson a hb ha,?_,two_relative a⟩
  rw [jac_zero a hb,Ideal.mem_bot]
  exact two_ne_zero

end
end RelativeRadical

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have := congrArg Complex.re h
    simp at this
  · intro z
    constructor
    · intro h
      by_contra hn
      have hu := h 1 (-z) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hn))
      simp at hu
    · rintro rfl a u hu
      simpa only [mul_zero,add_zero] using hu
