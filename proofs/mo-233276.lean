import OMAStatements.S_mo_233276

open OMA.S_mo_233276

namespace OMA.P_mo_233276

lemma x_apply (t : ℂ) (v : Column) : x t v = shortStep t v := rfl
lemma y_apply (t : ℂ) (v : Column) : y t v = longStep t v := rfl

lemma short_exp (t : ℂ) (v : Column) :
    x t v = v + t • raiseShort v + (t^2 / 2) • raiseShort (raiseShort v) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  simp only [x_apply, shortStep, raiseShort, Prod.add_def, Prod.smul_def,
    Prod.fst, Prod.snd, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma long_exp (t : ℂ) (v : Column) :
    y t v = v + t • raiseLong v + (t^2 / 2) • raiseLong (raiseLong v) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  simp only [y_apply, longStep, raiseLong, Prod.add_def, Prod.smul_def,
    Prod.fst, Prod.snd, smul_eq_mul, Prod.mk.injEq, mul_zero, add_zero, and_self]

lemma range_exp (E : Column → Column) (f : ℂ → Equiv.Perm Column)
    (hf : ∀ t v, f t v = v + t • E v + (t^2 / 2) • E (E v)) :
    rootElements E = Set.range f := by
  ext u
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Equiv.ext (fun v => (hf t v).trans (ht v).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, hf t⟩

noncomputable def longHom : Multiplicative ℂ →* Equiv.Perm Column where
  toFun t := y t.toAdd
  map_one' := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep 0 (a,b,c,d,e,f,g) = (a,b,c,d,e,f,g)
    simp [longStep]
  map_mul' s t := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep (s.toAdd + t.toAdd) (a,b,c,d,e,f,g) =
      longStep s.toAdd (longStep t.toAdd (a,b,c,d,e,f,g))
    simp [longStep, add_mul, add_assoc, add_left_comm, add_comm]

lemma long_range : longHom.range = radicalA1 := by
  have h : (longHom.range : Set (Equiv.Perm Column)) = Set.range y := by
    ext u
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.toAdd, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨Multiplicative.ofAdd t, ht⟩
  rw [radicalA1, ← h, Subgroup.closure_eq]

lemma long_injective : Function.Injective longHom := by
  intro s t h
  apply Multiplicative.toAdd.injective
  have hv := congrArg (fun p : Equiv.Perm Column => (p (0,0,1,0,0,0,0)).2.1) h
  change 0 + s.toAdd * 1 = 0 + t.toAdd * 1 at hv
  simpa only [zero_add, mul_one] using hv

noncomputable def longEquiv : Multiplicative ℂ ≃* radicalA1 :=
  (MonoidHom.ofInjective long_injective).trans (MulEquiv.subgroupCongr long_range)

def commWord {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

lemma comm_image {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G)
    (h : f a * f b = f b * f a) : f (commWord a b) = 1 := by
  simp only [commWord, map_mul, map_inv]
  rw [h]
  group

lemma concrete_noncommute :
    let p := commWord (x 1) (y 1)
    let q := commWord (x 1) p
    p * q ≠ q * p := by
  dsimp only
  intro h
  have hv := congrArg (fun p : Equiv.Perm Column => (p (0,0,0,0,0,0,1)).2.1) h
  have hx (t : ℂ) (v : Column) : (x t)⁻¹ v = shortStep (-t) v := rfl
  have hy (t : ℂ) (v : Column) : (y t)⁻¹ v = longStep (-t) v := rfl
  norm_num [commWord, mul_inv_rev, Equiv.Perm.mul_apply, hx, hy, x_apply, y_apply,
    shortStep, longStep] at hv

end OMA.P_mo_233276

open OMA.P_mo_233276

theorem OMA.solution : type_of% @OMA.S_mo_233276.main := by
  refine ⟨?_, ?_, ?_, ⟨longEquiv, fun _ => rfl⟩, ?_⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    simp [raiseShort, raiseLong]
  · rw [range_exp raiseShort x short_exp, range_exp raiseLong y long_exp]
    rfl
  · rw [range_exp raiseLong y long_exp]
    rfl
  · rintro A _ φ ⟨e⟩
    have long_comm (g h : radicalA1) : g * h = h * g := by
      apply longEquiv.symm.injective
      simp only [map_mul, mul_comm]
    let a : radicalG2 := ⟨x 1, Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)⟩
    let b : radicalG2 := ⟨y 1, Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)⟩
    let p := commWord a b
    let q := commWord a p
    let f : radicalG2 →* radicalA1 := SemidirectProduct.rightHom.comp e.toMonoidHom
    have lift (g : radicalG2) (hg : f g = 1) :
        ∃ z : A, SemidirectProduct.inl z = e g := by
      change e g ∈ (SemidirectProduct.inl : A →* SemidirectProduct A radicalA1 φ).range
      rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact hg
    obtain ⟨c, hc⟩ := lift p (comm_image f a b (long_comm _ _))
    obtain ⟨d, hd⟩ := lift q (comm_image f a p (long_comm _ _))
    have hpq : p * q = q * p := by
      apply e.injective
      rw [map_mul, map_mul, ← hc, ← hd, ← map_mul, ← map_mul, mul_comm c d]
    exact concrete_noncommute (congrArg Subtype.val hpq)
