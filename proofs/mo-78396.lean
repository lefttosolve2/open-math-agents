import OMAStatements.S_mo_78396
/- MathOverflow question 78396, https://mathoverflow.net/questions/78396.
Lean statement by @max-otc. Degree-one counterexample formalization by
my-other-github-account with Hermes. Apache-2.0. -/
namespace OMA.S_mo_78396
open NumberField
namespace Counter
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]
theorem cocycleOne (f : G → M) (h : IsLocallyConstant f)
    (hf : ∀ g k, f (g*k) = g • f k + f g) : IsCocycle 1 (fun x => f (x 0)) := by
  refine ⟨h.comp_continuous (continuous_apply 0), ?_⟩
  funext x
  simp [cochainD, merge, hf]
theorem cobOne (f : G → M) (H : Subgroup G) :
    IsCoboundary (Γ := H) 1 (fun x => f (x 0)) ↔ ∃ m : M, ∀ g : H, f g = g • m - m := by
  constructor
  · rintro ⟨h, _, e⟩
    refine ⟨h (fun i => i.elim0), fun g => ?_⟩
    have := congrFun e (fun _ => g)
    have he : (fun _ : Fin 0 => g) = (fun i : Fin 0 => (i.elim0 : H)) := Subsingleton.elim _ _
    simpa [cochainD, he, sub_eq_add_neg] using this.symm
  · rintro ⟨m,hm⟩
    refine ⟨fun _ => m, IsLocallyConstant.const _, ?_⟩
    funext x
    simp [cochainD, hm, sub_eq_add_neg]
end Counter
end OMA.S_mo_78396
noncomputable section
open NumberField Polynomial Pointwise
namespace OMA.S_mo_78396.Counter
abbrev A := AlgebraicClosure ℚ
abbrev R := integralClosure (𝓞 ℚ) A
abbrev D (P : Ideal R) := MulAction.stabilizer (AbsGal ℚ) ((fun x : R => (x : A)) '' (P : Set _))
theorem localRoot (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (P : Ideal R) (hp : P.IsPrime)
    (hcom : P.comap (algebraMap (𝓞 ℚ) R) = p.asIdeal) :
    ∃ (n : ℕ) (r : A), 0 < n ∧ r^2-r+n=0 ∧ ∀ g : D P, g.val r = r := by
  let n := p.asIdeal.absNorm
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  have hnP : (n : R) ∈ P := by
    have : (n : 𝓞 ℚ) ∈ P.comap (algebraMap (𝓞 ℚ) R) := hcom ▸ p.asIdeal.absNorm_mem
    simpa [Ideal.mem_comap] using this
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (X^2-X+C (n:A)) (by
    have hd : (X^2-X+C (n:A)).degree = 2 := by compute_degree!
    rw [hd]; decide)
  have he : r^2-r+n=0 := by simpa [Polynomial.IsRoot] using hr
  have hi : IsIntegral (𝓞 ℚ) r := ⟨X^2-X+C (n:𝓞 ℚ), by rw [sub_eq_add_neg, add_assoc]; apply monic_X_pow_add; compute_degree!, by simpa using he⟩
  let t : R := ⟨r,hi⟩
  have ht : t^2-t+n=0 := by apply Subtype.ext; exact he
  have hprod : t*(1-t) ∈ P := by convert hnP using 1; linear_combination -ht
  obtain h | h := hp.mem_or_mem hprod
  · refine ⟨n,r,hn,he,fun g => ?_⟩
    have hm := Set.smul_mem_smul_set (a := g.val) (show r ∈ ((fun x : R => (x:A)) '' (P:Set R)) from ⟨t,h,rfl⟩)
    rw [MulAction.mem_stabilizer_iff.mp g.property] at hm
    have e := congrArg g.val he
    simp only [map_add,map_sub,map_pow,map_natCast,map_zero] at e
    have hh : g.val r = r ∨ g.val r = 1-r := by
      apply Or.imp sub_eq_zero.mp sub_eq_zero.mp; apply mul_eq_zero.mp; linear_combination e-he
    rcases hh with h'|h'
    · exact h'
    · obtain ⟨u,hu,eu⟩ := hm
      have eu' : u = 1-t := Subtype.ext (eu.trans h')
      rw [eu'] at hu
      exact False.elim (hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using P.add_mem hu h)))
  · have hr' : (1-r)^2-(1-r)+n=0 := by linear_combination he
    refine ⟨n,1-r,hn,hr',fun g => ?_⟩
    have hm := Set.smul_mem_smul_set (a := g.val) (show 1-r ∈ ((fun x : R => (x:A)) '' (P:Set R)) from ⟨1-t,h,rfl⟩)
    rw [MulAction.mem_stabilizer_iff.mp g.property] at hm
    have e := congrArg g.val hr'
    simp only [map_add,map_sub,map_pow,map_natCast,map_zero,map_one] at e ⊢
    have hh : 1-g.val r = 1-r ∨ 1-g.val r = r := by
      apply Or.imp sub_eq_zero.mp sub_eq_zero.mp; apply mul_eq_zero.mp; linear_combination e-he
    rcases hh with h'|h'
    · exact h'
    · obtain ⟨u,hu,eu⟩ := hm
      have eu' : u = t := Subtype.ext (eu.trans (by simpa using h'))
      rw [eu'] at hu
      exact False.elim (hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using P.add_mem h hu)))
end OMA.S_mo_78396.Counter
end
noncomputable section
open NumberField
namespace OMA.S_mo_78396.Counter
local instance : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
private abbrev algK (k : Type) [Field k] : Algebra k (AlgebraicClosure k) := inferInstance
local instance : Algebra ℚ A := algK ℚ
private theorem algCl (k : Type) [Field k] : IsAlgClosure k (AlgebraicClosure k) := inferInstance
local instance : IsAlgClosure ℚ A := algCl ℚ
noncomputable def emb := IsAlgClosure.equiv ℚ A (algebraicClosure ℚ ℂ)
noncomputable def cc : AbsGal ℚ := (emb.trans ((Complex.conjAe.restrictScalars ℚ).restrictNormal (algebraicClosure ℚ ℂ))).trans emb.symm
def incl (x : A) : ℂ := emb x
lemma incl_cc (x : A) : incl (cc x) = star (incl x) := by
  change (emb (emb.symm (((Complex.conjAe.restrictScalars ℚ).restrictNormal (algebraicClosure ℚ ℂ)) (emb x))) : ℂ) = _
  rw [AlgEquiv.apply_symm_apply]
  exact ((Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes (algebraicClosure ℚ ℂ) (emb x))
lemma incl_inj : Function.Injective incl := fun _ _ h => emb.injective (Subtype.ext h)
lemma cc_pos (x : A) (q : ℚ) (hq : 0 < q) (hx : x^2=q) : cc x = x := by
  have h : (incl x)^2=(q:ℂ) := by simpa [incl] using congrArg (fun z => (emb z : ℂ)) hx
  let t := Real.sqrt (q:ℝ)
  have ht : (t:ℂ)^2=(q:ℂ) := by exact_mod_cast Real.sq_sqrt (show 0 ≤ (q:ℝ) by exact_mod_cast hq.le)
  apply incl_inj
  rw [incl_cc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans ht.symm) with h'|h' <;> simp [h']
lemma cc_neg (x : A) (hx : x^2 = -1) : cc x ≠ x := by
  intro he
  have h : (incl x)^2=(-1:ℂ) := by simpa [incl] using congrArg (fun z => (emb z : ℂ)) hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans Complex.I_sq.symm) with e|e <;>
    have := congrArg incl he <;> rw [incl_cc,e] at this <;> have hh := congrArg Complex.im this <;> norm_num at hh
end OMA.S_mo_78396.Counter
end
noncomputable section
namespace OMA.S_mo_78396.Counter
def posUnits : Subgroup Aˣ where
  carrier := {u | ∃ q : ℚ, 0 < q ∧ (u:A)^2=q}
  one_mem' := ⟨1,by decide,by simp⟩
  mul_mem' := by rintro a b ⟨q,hq,e⟩ ⟨v,hv,f⟩; exact ⟨q*v,mul_pos hq hv,by simp [mul_pow,e,f]⟩
  inv_mem' := by rintro a ⟨q,hq,e⟩; exact ⟨q⁻¹,inv_pos.mpr hq,by simp [inv_pow,e]⟩
abbrev M := Additive posUnits
def valM (m : M) : A := m.toMul.val.val
lemma injM : Function.Injective valM := fun _ _ h => Additive.toMul.injective (Subtype.ext (Units.ext h))
def act (g : AbsGal ℚ) (m : M) : M := Additive.ofMul ⟨Units.map g.toMonoidHom m.toMul.val, by
  obtain ⟨q,hq,e⟩ := m.toMul.property
  exact ⟨q,hq,by simpa using congrArg g e⟩⟩
instance : DistribMulAction (AbsGal ℚ) M where
  smul := act
  one_smul _ := injM rfl
  mul_smul _ _ _ := injM rfl
  smul_zero g := injM (map_one g)
  smul_add g m n := injM (map_mul g (valM m) (valM n))
lemma val_smul (g : AbsGal ℚ) (m : M) : valM (g • m) = g (valM m) := rfl
lemma val_add (m n : M) : valM (m+n) = valM m * valM n := rfl
lemma val_sub (m n : M) : valM (m-n) = valM m / valM n := by change ((m.toMul.val / n.toMul.val : Aˣ) : A) = _; simp [valM]
lemma val_ne (m : M) : valM m ≠ 0 := m.toMul.val.ne_zero
lemma val_cc (m : M) : cc (valM m) = valM m := by obtain ⟨q,h,e⟩ := m.toMul.property; exact cc_pos _ q h e
private theorem openStabField (k : Type) [Field k] (x : AlgebraicClosure k) : IsOpen (MulAction.stabilizer (AbsGal k) x : Set (AbsGal k)) := stabilizer_isOpen_of_isIntegral x
lemma openStab (m : M) : IsOpen (MulAction.stabilizer (AbsGal ℚ) m : Set (AbsGal ℚ)) := by
  have he : MulAction.stabilizer (AbsGal ℚ) m = MulAction.stabilizer (AbsGal ℚ) (valM m) := by
    ext g; exact ⟨fun h => congrArg valM h, fun h => injM h⟩
  rw [he]; exact openStabField ℚ (valM m)
end OMA.S_mo_78396.Counter
end
noncomputable section
open NumberField Pointwise
namespace OMA.S_mo_78396.Counter
def mkM (x : A) (hx : x ≠ 0) (q : ℚ) (hq : 0 < q) (he : x^2=q) : M := Additive.ofMul ⟨Units.mk0 x hx, q,hq,he⟩
lemma orbitLC (k : Type) [Field k] (x : AlgebraicClosure k) : IsLocallyConstant (fun g : AbsGal k => g x) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let S := MulAction.stabilizer (AbsGal k) x
  refine ⟨(fun y : AbsGal k => g⁻¹*y) ⁻¹' (S : Set (AbsGal k)), (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), by simp [S], ?_⟩
  intro y hy
  have he : (g⁻¹*y) • x = x := hy
  have h := congrArg (fun a => g • a) he
  simpa [smul_smul,← mul_assoc, AlgEquiv.smul_def] using h
end OMA.S_mo_78396.Counter
open OMA.S_mo_78396 OMA.S_mo_78396.Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78396.main) := by
  intro hall
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:A) (n:=2) (by decide)
  have ni : i ≠ 0 := by rintro rfl; norm_num at hi
  let f (g : AbsGal ℚ) : M := mkM (g i / i) (div_ne_zero ((map_ne_zero g).mpr ni) ni) 1 (by decide) (by
    rw [div_pow, ← map_pow, hi]; simp)
  have fv (g : AbsGal ℚ) : valM (f g) = g i / i := rfl
  have fc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g; obtain ⟨U,hU,hg,h⟩ := (orbitLC ℚ i).exists_open g
    exact ⟨U,hU,hg,fun y hy => injM (by rw [fv,fv,h y hy])⟩
  have coc := cocycleOne f fc (by
    intro g k; apply injM; rw [val_add,val_smul,fv,fv,fv,map_div₀]; change g (k i) / i = _
    field_simp [(map_ne_zero g).mpr ni])
  have iff := hall ℚ M openStab 1 _ coc
  have allLocal : ∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (P : Ideal R), P.IsPrime → P.comap (algebraMap (𝓞 ℚ) R) = p.asIdeal → IsCoboundary (Γ := D P) 1 (fun x => f (x 0)) := by
    intro p P hp hcom
    obtain ⟨n,r,hn,he,hfix⟩ := localRoot p P hp hcom
    let z := 2*r-1
    have hz : z^2=1-4*n := by dsimp [z]; linear_combination 4*he
    have hq : 0 < (4*(n:ℚ)-1) := by
      have : (1:ℚ) ≤ n := by exact_mod_cast hn
      linarith
    have hw : (z/i)^2 = ((4*(n:ℚ)-1 : ℚ):A) := by push_cast; rw [div_pow,hz,hi]; ring
    have nw : z/i ≠ 0 := by intro e; rw [e,zero_pow (by decide : 2≠0)] at hw; exact (Rat.cast_ne_zero.mpr hq.ne') hw.symm
    refine (cobOne f (D P)).mpr ⟨mkM (z/i) nw _ hq hw, fun g => injM ?_⟩
    rw [fv,val_sub]; change g.val i / i = g.val (z/i) / (z/i)
    have hgz : g.val z = z := by simp [z,hfix g, show g.val (2:A) = 2 from map_ofNat g.val 2]
    rw [map_div₀,hgz]; have := (div_ne_zero_iff.mp nw).1
    have := (map_ne_zero g.val).mpr ni
    field_simp; rw [← map_pow,hi]; simp
  obtain ⟨m,hm⟩ := (cobOne f _).mp (iff.mpr (Filter.Eventually.of_forall allLocal) cc)
  let h : (Subgroup.zpowers cc).topologicalClosure := ⟨cc,Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers cc)⟩
  have e := congrArg valM (hm h)
  rw [fv,val_sub] at e
  change cc i / i = cc (valM m) / valM m at e
  rw [val_cc,div_self (val_ne m)] at e
  exact cc_neg i hi ((div_eq_one_iff_eq ni).mp e)
end
