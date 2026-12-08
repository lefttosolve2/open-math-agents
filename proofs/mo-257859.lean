import OMAStatements.S_mo_257859

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

namespace OMA.H257859
universe u
section
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

noncomputable def pair (p : A →ₗ[k] k) : A →ₗ[k] (A →ₗ[k] k) where
  toFun x := p.comp ((LinearMap.mul k A).flip x)
  map_add' x y := by ext t; simp
  map_smul' c x := by ext t; simp

@[simp] lemma pair_def (p : A →ₗ[k] k) (a b : A) : pair p a b = p (b*a) := rfl

lemma pair_surj [Module.Finite k A] (p : A →ₗ[k] k) (h : ∀ a, (∀ b, p (b*a) = 0) → a = 0) :
    Function.Surjective (pair p) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  apply h
  intro b
  exact LinearMap.congr_fun ha b

lemma inj [Module.Finite k A] (p : A →ₗ[k] k) (h : ∀ a, (∀ b, p (b*a) = 0) → a = 0) : Module.Injective A A := by
  apply Module.Baer.injective
  intro I f
  let l : I →ₗ[k] k := p.comp (f.restrictScalars k)
  have H : Function.Injective ((I.subtype).restrictScalars k) := Subtype.val_injective
  obtain ⟨g,hg⟩ := LinearMap.dualMap_surjective_of_injective H l
  obtain ⟨t,ht⟩ := pair_surj p h g
  let extn : A →ₗ[A] A := { toFun := fun a => a*t, map_add' := fun a b => add_mul a b t,
                            map_smul' := fun a b => mul_assoc a b t }
  refine ⟨extn, ?_⟩
  intro a ha
  change a * t = f ⟨a,ha⟩
  apply sub_eq_zero.mp
  apply h
  intro b
  rw [mul_sub, map_sub, sub_eq_zero, ← mul_assoc]
  have hb := LinearMap.congr_fun hg (b • (⟨a,ha⟩ : I))
  change g (b*a) = p (f (b • (⟨a,ha⟩ : I))) at hb
  rw [← ht, pair_def, map_smul] at hb
  exact hb

noncomputable def ad (c : A) : A →ₗ[k] A := LinearMap.mul k A c - (LinearMap.mul k A).flip c
@[simp] lemma ad_apply (c x : A) : ad (k := k) c x = c*x-x*c := rfl
lemma ad_leib (c x y : A) : ad (k := k) c (x*y) = x * ad (k := k) c y + ad (k := k) c x * y := by
  simp only [ad_apply]
  noncomm_ring

lemma d_conj [Module.Finite k A] (p : A →ₗ[k] k) (h : ∀ a, (∀ b, p (b*a) = 0) → a = 0)
    (σ : A →ₐ[k] A) (ht : ∀ a b, p (a*b) = p (b*σ a))
    (d : A →ₗ[k] A) (hd : ∀ a b, d (a*b) = a*d b + d a*b) :
    ∃ c : A, ∀ x, σ (d x) - d (σ x) = ad (k := k) c (σ x) := by
  obtain ⟨c,hc⟩ := pair_surj p h (p.comp d)
  have H (x : A) : p (x*c) = p (d x) := LinearMap.congr_fun hc x
  refine ⟨c,fun x => sub_eq_zero.mp (h _ (fun y => ?_))⟩
  have hx := H (x*y)
  have hy := H (y*σ x)
  rw [hd, map_add, ht x, mul_assoc x y c, ht x (y*c)] at hx
  rw [hd, map_add] at hy
  simp only [ad_apply, mul_sub, map_sub, ← mul_assoc, ← ht (d x)]
  linear_combination -hx +hy

lemma adjustment (s : A →ₐ[k] A) (N : ℕ) (hN : (N : k) ≠ 0)
    (hs : ∀ x, s^[N] x = x)
    (hdec : ∀ c, ∃ b z, c = (s b - b) + z ∧ s z = z)
    (d : A →ₗ[k] A) (c : A)
    (hc : ∀ x, s (d x) - d (s x) = ad (k := k) c (s x)) :
    ∃ b, let e : A →ₗ[k] A := d - ad (k := k) b; ∀ x, s (e x) = e (s x) := by
  obtain ⟨b,z,he,hz⟩ := hdec c
  refine ⟨b, ?_⟩
  let e : A →ₗ[k] A := d - ad (k := k) b
  change ∀ x, s (e x) = e (s x)
  have H (x : A) : s (e x) = e (s x) + ad (k := k) z (s x) := by
    have hh := sub_eq_iff_eq_add.mp (hc x)
    simp only [e, LinearMap.sub_apply, ad_apply, map_sub, map_mul]
    rw [hh]
    simp only [he, ad_apply, add_mul, mul_add, sub_mul, mul_sub]
    abel
  have C (x : A) : s (ad (k := k) z x) = ad (k := k) z (s x) := by
    simp only [ad_apply, map_sub, map_mul, hz]
  have Hn (n : ℕ) (x : A) :
      s^[n] (e x) = e (s^[n] x) + n • ad (k := k) z (s^[n] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_add, map_nsmul, H, C, succ_nsmul]
      abel
  have h2 (x : A) : ad (k := k) z x = 0 := by
    have h0 := Hn N x
    rw [hs,hs] at h0
    have h1 : N • ad (k := k) z x = 0 := by
      apply add_left_cancel (a := e x)
      simpa only [add_zero] using h0.symm
    rw [← Nat.cast_smul_eq_nsmul k] at h1
    exact (smul_eq_zero.mp h1).resolve_left hN
  intro x
  rw [H,h2,add_zero]
end

section
variable {k A : Type u} [Field k] [Ring A]
lemma notSS (e : A →+* k) (h : ∀ a, e a = 0 → IsNilpotent a) (a : A) (ha : a ≠ 0)
    (he : e a = 0) : ¬ IsSemisimpleRing A := by
  intro hss
  let I : Ideal A := RingHom.ker e
  obtain ⟨b,hb,hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have bI : b ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
  have bz : b = 0 := hb.eq_zero_of_isNilpotent (h b bI)
  apply ha
  have : a ∈ I := he
  simpa [hI,bz] using this

lemma local_of_nil (e : A →+* k) (h : ∀ a, e a = 0 → IsNilpotent a) (hu : ∀ c : k, c ≠ 0 → ∃ x : A, e x = c ∧ IsUnit x) : IsLocalRing A := by
  letI : Nontrivial A := Function.Surjective.nontrivial (f := e) (by
    intro c
    by_cases hc : c = 0
    · exact ⟨0,by simp [hc]⟩
    · obtain ⟨a,ha,_⟩ := hu c hc
      exact ⟨a,ha⟩)
  have H (a : A) : IsUnit a ↔ e a ≠ 0 := by
    refine ⟨fun ha => (ha.map e).ne_zero, fun ha => ?_⟩
    obtain ⟨x,hx,ux⟩ := hu (e a) ha
    rcases ux with ⟨u,rfl⟩
    have hn : IsNilpotent (1 - a * (↑u⁻¹ : A)) := h _ (by
      rw [map_sub, map_one, map_mul, ← hx, ← map_mul]
      simp)
    have un : IsUnit (a * (↑u⁻¹ : A)) := by simpa using hn.isUnit_one_sub
    have hp := un.mul u.isUnit
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hp
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb hh
  have ea : e a = 0 := not_not.mp (mt (H a).mpr ha)
  have eb : e b = 0 := not_not.mp (mt (H b).mpr hb)
  exact (H (a+b)).mp hh (by rw [map_add, ea, eb, add_zero])
end

section
variable {R : Type u} [Ring R] {M : ModuleCat.{u} R}
lemma genext (g : R →ₗ[R] M) (hg : Function.Surjective g)
    (h : ∀ (f : g.ker →ₗ[R] M), ∃ b : R →ₗ[R] M, ∀ x : g.ker, b x = f x) :
    Subsingleton (Ext M M 1 : Type u) := by
  let f := ModuleCat.ofHom g.ker.subtype
  let g' : ModuleCat.of R R ⟶ M := ModuleCat.ofHom g
  let S := ShortComplex.mk f g' (by ext x; exact x.property)
  change Subsingleton (Ext S.X₃ M 1)
  have hs : S.ShortExact := by
    exact { exact := by
              rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
              exact Submodule.range_subtype _
            mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
            epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }
  letI : Projective S.X₂ := by
    change Projective (ModuleCat.of R R)
    infer_instance
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨v,hv⟩ := Ext.contravariant_sequence_exact₃ hs M x
    (Ext.eq_zero_of_projective _) (n₀ := 0) rfl
  obtain ⟨a,rfl⟩ := Ext.addEquiv₀.symm.surjective v
  obtain ⟨b,hb⟩ := h a.hom
  have e : S.f ≫ ModuleCat.ofHom b = a := by
    ext y
    exact hb y
  rw [← hv]
  change hs.extClass.comp (Ext.mk₀ a) _ = 0
  rw [← e, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  simp
end

section
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
abbrev R (k A : Type u) [Field k] [Ring A] [Algebra k A] := TensorProduct k A Aᵐᵒᵖ
instance : Module (R k A) A := instModuleTensorProductMop k A
lemma ts (a b x : A) : (a ⊗ₜ[k] MulOpposite.op b : R k A) • x = a * x * b := by
  change (Algebra.TensorProduct.lift (Algebra.lsmul k k A) (Algebra.lsmul k k A) (by
    intro a b
    change Algebra.lsmul k k A a * Algebra.lsmul k k A b = Algebra.lsmul k k A b * Algebra.lsmul k k A a
    apply LinearMap.ext
    intro y
    change a * (y * MulOpposite.unop b) = (a*y) * MulOpposite.unop b
    rw [mul_assoc]) (a ⊗ₜ[k] MulOpposite.op b) : Module.End k A) x = _
  rw [Algebra.TensorProduct.lift_tmul]
  change a * (x*b) = _
  rw [mul_assoc]

noncomputable def mulLin : R k A →ₗ[R k A] A where
  toFun r := r • (1 : A)
  map_add' := fun _ _ => add_smul _ _ _
  map_smul' := fun _ _ => mul_smul _ _ _

@[simp] lemma mul_t (a b : A) : mulLin (a ⊗ₜ[k] MulOpposite.op b) = a*b := by
  change (a ⊗ₜ[k] MulOpposite.op b : R k A) • (1 : A) = _
  rw [ts,mul_one]

lemma mul_surj : Function.Surjective (mulLin (k := k) (A := A)) := by
  intro x
  exact ⟨x ⊗ₜ[k] MulOpposite.op (1 : A), by rw [mul_t, mul_one]⟩

noncomputable abbrev J (k A : Type u) [Field k] [Ring A] [Algebra k A] : Submodule (R k A) (R k A) :=
  (mulLin (k := k) (A := A)).ker

noncomputable def elt (a : A) : J k A := ⟨a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a, by
  change mulLin (a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a) = 0
  simp only [map_sub, mul_t, mul_one, one_mul, sub_self]⟩

lemma elt_mul (a b : A) : elt (k := k) (a*b) =
    (a ⊗ₜ[k] MulOpposite.op (1 : A)) • elt (k := k) b + ((1 : A) ⊗ₜ[k] MulOpposite.op b) • elt (k := k) a := by
  apply Subtype.ext
  change (a*b) ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op (a*b) =
    (a ⊗ₜ[k] MulOpposite.op (1 : A)) * (b ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op b) +
    ((1 : A) ⊗ₜ[k] MulOpposite.op b) * (a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a)
  simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← MulOpposite.op_mul]
  abel

lemma scalar_t (c : k) : algebraMap k (R k A) c = (c • (1 : A)) ⊗ₜ[k] MulOpposite.op (1 : A) := by
  rw [Algebra.smul_def, mul_one]
  rfl

noncomputable def derived (f : J k A →ₗ[R k A] A) : A →ₗ[k] A where
  toFun a := f (elt a)
  map_add' a b := by
    have h : elt (k := k) (a+b) = elt (k := k) a + elt (k := k) b := by
      apply Subtype.ext
      change (a+b) ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op (a+b) =
        (a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a) +
        (b ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op b)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, MulOpposite.op_add]
      abel
    change f (elt (a+b)) = _
    rw [h,map_add]
  map_smul' c a := by
    have h : elt (k := k) (c • a) = (algebraMap k (R k A) c) • elt (k := k) a := by
      apply Subtype.ext
      change (c • a) ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op (c • a) =
        (algebraMap k (R k A) c) * (a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a)
      simp only [← Algebra.smul_def, smul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul, MulOpposite.op_smul]
    change f (elt (c • a)) = c • f (elt a)
    rw [h, map_smul, scalar_t, ts, mul_one, smul_mul_assoc, one_mul]

lemma dl (f : J k A →ₗ[R k A] A) (a b : A) :
    derived f (a*b) = a * derived f b + derived f a * b := by
  change f (elt (a*b)) = a * f (elt b) + f (elt a) * b
  rw [elt_mul, map_add, map_smul, map_smul]
  simp only [ts, mul_one, one_mul]

noncomputable def adj (r : R k A) : J k A := ⟨r - mulLin r ⊗ₜ[k] MulOpposite.op (1 : A), by
  change mulLin (r - mulLin r ⊗ₜ[k] MulOpposite.op (1 : A)) = 0
  simp only [map_sub, mul_t, mul_one, sub_self]⟩

lemma extlin (inner : ∀ (d : A →ₗ[k] A), (∀ a b, d (a*b) = a*d b + d a*b) →
    ∃ c : A, ∀ x, d x = c*x-x*c) (f : J k A →ₗ[R k A] A) :
    ∃ g : R k A →ₗ[R k A] A, ∀ x : J k A, g x = f x := by
  obtain ⟨c,hc⟩ := inner (derived f) (dl f)
  let g : R k A →ₗ[R k A] A := {
    toFun := fun r => r • (-c)
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => mul_smul _ _ _ }
  let h : J k A →ₗ[R k A] A := f - g.comp (J k A).subtype
  have h0 (a : A) : h (elt a) = 0 := by
    change derived f a - (a ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op a : R k A) • (-c) = 0
    simp only [hc, sub_smul, ts, one_mul, mul_one, mul_neg, neg_mul]
    abel
  have H (r : R k A) : h (adj r) = 0 := by
    induction r using TensorProduct.induction_on with
    | zero =>
      have e : adj (0 : R k A) = 0 := by
        apply Subtype.ext
        change (0 : R k A) - mulLin (0 : R k A) ⊗ₜ[k] MulOpposite.op (1 : A) = 0
        simp only [map_zero, TensorProduct.zero_tmul, sub_zero]
      rw [e,map_zero]
    | tmul a b =>
      obtain ⟨b,rfl⟩ := MulOpposite.op_surjective b
      have e : adj (a ⊗ₜ[k] MulOpposite.op b) + ((a ⊗ₜ[k] MulOpposite.op (1 : A)) • elt (k := k) b) = 0 := by
        apply Subtype.ext
        change (a ⊗ₜ[k] MulOpposite.op b - mulLin (a ⊗ₜ[k] MulOpposite.op b) ⊗ₜ[k] MulOpposite.op (1 : A)) +
          (a ⊗ₜ[k] MulOpposite.op (1 : A)) * (b ⊗ₜ[k] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[k] MulOpposite.op b) = 0
        simp only [mul_t, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, mul_one]
        abel
      simpa only [map_zero,map_add,map_smul,h0,smul_zero,add_zero] using congrArg h e
    | add a b ha hb =>
      have e : adj (a+b) = adj a + adj b := by
        apply Subtype.ext
        change a+b - mulLin (a+b) ⊗ₜ[k] MulOpposite.op (1 : A) =
          (a - mulLin a ⊗ₜ[k] MulOpposite.op (1 : A)) + (b - mulLin b ⊗ₜ[k] MulOpposite.op (1 : A))
        simp only [map_add, TensorProduct.add_tmul]
        abel
      rw [e,map_add,ha,hb,add_zero]
  refine ⟨g,fun x => (sub_eq_zero.mp ?_).symm⟩
  have h1 : adj (x : R k A) = x := by
    apply Subtype.ext
    change (x : R k A) - mulLin (x : R k A) ⊗ₜ[k] MulOpposite.op (1 : A) = (x : R k A)
    rw [show mulLin (x : R k A) = 0 from x.property, TensorProduct.zero_tmul, sub_zero]
  have hx := H (x : R k A)
  rw [h1] at hx
  exact hx

lemma exts (inner : ∀ (d : A →ₗ[k] A), (∀ a b, d (a*b) = a*d b + d a*b) →
    ∃ c : A, ∀ x, d x = c*x-x*c) :
    Subsingleton (Ext (ModuleCat.of (R k A) A) (ModuleCat.of (R k A) A) 1 : Type u) := by
  exact genext (R := R k A) (M := ModuleCat.of (R k A) A) mulLin mul_surj (extlin inner)
end
end OMA.H257859

namespace OMA.P257859
open OMA.H257859
universe u
instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
abbrev k := ZMod 67
abbrev K := ULift.{u} k
abbrev W := List (Fin 5)
abbrev F := MonoidAlgebra K.{u} (FreeMonoid (Fin 5))

def splits (w : W) : List (W × W) :=
  (List.range (w.length + 1)).map fun n => (w.take n, w.drop n)

lemma split_mem (a b : W) : (a,b) ∈ splits (a ++ b) := by
  apply List.mem_map.mpr
  refine ⟨a.length, List.mem_range.mpr (by simp), ?_⟩
  simp

def weight (w : W) : ℕ := (w.map fun i => 5 + 3 * i.val).sum

def wt (w : W) : k := (4 : k) ^ weight w

@[simp] lemma wt_app (a b : W) : wt (a ++ b) = wt a * wt b := by
  simp [wt, weight, pow_add]

lemma wt_nz (w : W) : wt w ≠ 0 := pow_ne_zero _ (by decide)

lemma wt_order (w : W) : wt w ^ 33 = 1 := by
  unfold wt
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (4 : k)^33 = 1 by decide, one_pow]

abbrev t (w : W) : K.{u} := ULift.up (wt w)

def tops : List W := [[0,2,4], [1,2,3], [0,3,3], [1,1,4],
  [3,4,4,4,4,4], [1,0,0,0,0,0]]

def table : List (W × k) := tops.flatMap fun w =>
  (splits w).map fun (p,s) => (s ++ p, (4 : k) ^ (33 - weight p % 33))

def coeff (w : W) : k := ((table.find? fun v => v.1 == w).map Prod.snd).getD 0

lemma coeff_mem {w : W} (h : coeff w ≠ 0) : ∃ c : k, (w,c) ∈ table := by
  unfold coeff at h
  cases he : table.find? (fun v => v.1 == w) with
  | none => exact False.elim (h (by simp [he]))
  | some v =>
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    have : v.1 = w := by simpa using hp
    exact ⟨v.2, by simpa [← this] using hm⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma table_test : table.all (fun e => decide (e.1.length ≤ 6) &&
  (splits e.1).all (fun (a,b) =>
    decide (coeff (a ++ b) = wt a * coeff (b ++ a)) &&
    ((List.finRange 5).all (fun i => !(decide (wt b = wt [i])) || (b == [i]))) &&
    (a.isEmpty || !(tops.contains b)))) = true := by
  decide +kernel

lemma support_test {a b : W} (h : coeff (a ++ b) ≠ 0) :
    (a ++ b).length ≤ 6 ∧ coeff (a ++ b) = wt a * coeff (b ++ a) ∧
      (∀ i : Fin 5, wt b = wt [i] → b = [i]) ∧ (a = [] ∨ b ∉ tops) := by
  obtain ⟨c,hc⟩ := coeff_mem h
  have H := List.all_eq_true.mp table_test _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  have H' := List.all_eq_true.mp H.2 _ (split_mem a b)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H'
  refine ⟨H.1, H'.1.1, fun i hi => ?_, ?_⟩
  · have e := List.all_eq_true.mp H'.1.2 i (by simp)
    simpa [hi] using e
  · simpa using H'.2

lemma coeff_cycle (a b : W) : coeff (a ++ b) = wt a * coeff (b ++ a) := by
  by_cases h : coeff (a ++ b) = 0
  · have z : coeff (b ++ a) = 0 := by
      by_contra hn
      exact hn (by rw [(support_test hn).2.1, h, mul_zero])
    rw [h,z,mul_zero]
  · exact (support_test h).2.1

set_option maxRecDepth 4000 in
lemma tops_test : tops.all (fun w => decide (coeff w = 1)) = true := by decide +kernel

lemma coeff_top {w : W} (hw : w ∈ tops) : coeff w = 1 :=
  of_decide_eq_true (List.all_eq_true.mp tops_test _ hw)

noncomputable def fw (w : W) : F.{u} := MonoidAlgebra.single (FreeMonoid.ofList w) 1

@[simp] lemma fw_nil : fw.{u} [] = 1 := rfl

@[simp] lemma fw_app (a b : W) : fw.{u} (a ++ b) = fw a * fw b := by
  unfold fw
  rw [MonoidAlgebra.single_mul_single, mul_one]
  rfl

noncomputable def phi : F.{u} →ₗ[K.{u}] K.{u} :=
  let g := Finsupp.linearCombination K.{u}
    (fun x : FreeMonoid (Fin 5) => (ULift.up (coeff (FreeMonoid.toList x)) : K.{u}))
  { toFun := fun x => g x.coeff
    map_add' := fun x y => g.map_add x.coeff y.coeff
    map_smul' := fun c x => g.map_smul c x.coeff }

@[simp] lemma phi_fw (w : W) : phi.{u} (fw w) = ULift.up (coeff w) := by
  change Finsupp.linearCombination K.{u} _ (Finsupp.single (FreeMonoid.ofList w) 1) = _
  simp

lemma find_F (P : F.{u} → Prop) (ha : ∀ a b, P a → P b → P (a+b))
    (hw : ∀ (c : K.{u}) (w : W), P (c • fw w)) (x : F.{u}) : P x := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using hw 0 []
  | add a b ih ja => exact ha _ _ ih ja
  | single a b => simpa [fw] using hw b (FreeMonoid.toList a)

noncomputable def tw : F.{u} →ₐ[K.{u}] F.{u} :=
  MonoidAlgebra.lift _ _ _
    { toFun := fun w => t.{u} (FreeMonoid.toList w) • fw (FreeMonoid.toList w)
      map_one' := by simp [t, wt, weight]
      map_mul' := by
        intro a b
        simp only [t, FreeMonoid.toList_mul, wt_app, fw_app, smul_mul_smul_comm]
        rfl }

@[simp] lemma tw_fw (w : W) : tw.{u} (fw w) = t.{u} w • fw w := by
  simp [tw, fw]

lemma tw_surj : Function.Surjective tw.{u} := by
  intro y
  apply find_F (fun y => ∃ x, tw x = y) (fun a b ha hb => ?_) (fun c w => ?_) y
  · obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y, map_add tw x y⟩
  · have ht : t.{u} w ≠ 0 := fun h => wt_nz w (congrArg ULift.down h)
    refine ⟨(c / t w) • fw w, ?_⟩
    rw [map_smul, tw_fw, smul_smul, div_mul_cancel₀ _ ht]

lemma phi_tw (x y : F.{u}) : phi (x*y) = phi (y*tw x) := by
  induction x using find_F with
  | ha a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]
  | hw c a =>
    induction y using find_F with
    | ha x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
    | hw d b =>
      simp only [map_smul, tw_fw, smul_smul, smul_mul_smul_comm, ← fw_app, phi_fw, smul_eq_mul]
      rw [coeff_cycle a b]
      change c * d * (t.{u} a * ULift.up (coeff (b ++ a))) = _
      ring

noncomputable def I : Ideal F.{u} where
  carrier := {a | ∀ b, phi (b*a) = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x; simp [mul_add, ha x, hb x]
  smul_mem' := by intro c a ha b; simpa [mul_assoc] using ha (b*c)

@[simp] lemma mem_I (x : F.{u}) : x ∈ I ↔ ∀ y : F.{u}, phi (y*x) = 0 := Iff.rfl

instance : (I.{u}).IsTwoSided where
  mul_mem_of_left := by
    intro a b ha x
    obtain ⟨c,rfl⟩ := tw_surj b
    calc
      phi (x * (a * tw c)) = phi ((x*a)*tw c) := by rw [mul_assoc]
      _ = phi (c*(x*a)) := (phi_tw c (x*a)).symm
      _ = 0 := by rw [← mul_assoc]; exact ha (c*x)

abbrev A := F.{u} ⧸ I.{u}

noncomputable def q : F.{u} →ₐ[K.{u}] A.{u} := Ideal.Quotient.mkₐ _ _
lemma qsurj : Function.Surjective q.{u} := Ideal.Quotient.mk_surjective
lemma q_zero (a : F.{u}) : q a = 0 ↔ ∀ b : F.{u}, phi (b*a) = 0 := Ideal.Quotient.eq_zero_iff_mem

noncomputable def aphi : A.{u} →ₗ[K.{u}] K.{u} :=
  ((I.{u}).restrictScalars K.{u}).liftQ phi (by
    intro a ha
    exact LinearMap.mem_ker.mpr (by simpa only [one_mul] using (mem_I a).mp ha 1))

@[simp] lemma aphi_q (a : F.{u}) : aphi (q a) = phi a := rfl

noncomputable def sig : A.{u} →ₐ[K.{u}] A.{u} :=
  Ideal.Quotient.liftₐ I (q.comp tw) (by
    intro a ha
    change q (tw a) = 0
    apply (q_zero _).mpr
    intro x
    rw [← phi_tw]
    obtain ⟨y,rfl⟩ := tw_surj x
    rw [← phi_tw]
    exact (mem_I a).mp ha y)

@[simp] lemma sig_q (a : F.{u}) : sig (q a) = q (tw a) := rfl

lemma trace_tw (a b : A.{u}) : aphi (a*b) = aphi (b * sig a) := by
  obtain ⟨x,rfl⟩ := qsurj a
  obtain ⟨y,rfl⟩ := qsurj b
  simpa only [sig_q, ← map_mul, aphi_q] using phi_tw x y

lemma trace_sig (a : A.{u}) : aphi (sig a) = aphi a := by simpa only [mul_one, one_mul] using (trace_tw a 1).symm

lemma nd (a : A.{u}) (h : ∀ b, aphi (b*a) = 0) : a = 0 := by
  obtain ⟨x,rfl⟩ := qsurj a
  exact (q_zero x).mpr (fun y => by simpa only [← map_mul, aphi_q] using h (q y))

noncomputable def aw (w : W) : A.{u} := q (fw w)

@[simp] lemma aw_nil : aw.{u} [] = 1 := by simp [aw]
@[simp] lemma aw_app (a b : W) : aw.{u} (a ++ b) = aw a * aw b := by simp [aw]
@[simp] lemma aphi_aw (w : W) : aphi (aw.{u} w) = ULift.up (coeff w) := by simp [aw]
@[simp] lemma sig_aw (w : W) : sig (aw.{u} w) = t.{u} w • aw w := by
  simp only [aw, sig_q, tw_fw, map_smul]

lemma aind (P : A.{u} → Prop) (ha : ∀ a b, P a → P b → P (a+b))
    (hw : ∀ (c : K.{u}) (w : W), P (c • aw w)) (x : A.{u}) : P x := by
  obtain ⟨x,rfl⟩ := qsurj x
  apply find_F (fun x => P (q x)) _ _ x
  · intro a b ha' hb'
    rw [map_add]
    exact ha _ _ ha' hb'
  · intro c w
    rw [map_smul]
    exact hw c w

lemma aw_vanish (w : W) (h : ∀ v, coeff (v ++ w) = 0) : aw.{u} w = 0 := by
  apply nd
  intro x
  induction x using aind with
  | ha a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | hw c v =>
    simp only [smul_mul_assoc, ← aw_app, map_smul, aphi_aw, h]
    exact smul_zero _

lemma aw_long (w : W) (h : 6 < w.length) : aw.{u} w = 0 := by
  apply aw_vanish
  intro v
  by_contra hc
  have hh := (support_test hc).1
  simp only [List.length_append] at hh
  omega

instance : Module.Finite K.{u} A.{u} := by
  let s : Set A.{u} := aw '' {w | w.length ≤ 6}
  have hs : s.Finite := (List.finite_length_le (Fin 5) 6).image _
  have ht : (⊤ : Submodule K.{u} A.{u}) ≤ Submodule.span K.{u} s := by
    intro a ha
    clear ha
    show a ∈ Submodule.span K.{u} s
    induction a using aind with
    | ha a b ha hb => exact Submodule.add_mem _ ha hb
    | hw c w =>
      by_cases h : w.length ≤ 6
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,h,rfl⟩)
      · rw [aw_long w (by omega), smul_zero]
        exact Submodule.zero_mem _
  apply Module.Finite.of_fg_top
  rw [← top_le_iff.mp ht]
  exact Submodule.fg_span hs

lemma top_eval (v w : W) (hw : w ∈ tops) : coeff (v ++ w) = if v = [] then 1 else 0 := by
  split
  · rename_i h
    simpa [h] using coeff_top hw
  · rename_i h
    by_contra hc
    exact ((support_test hc).2.2.2.resolve_left h) hw

lemma top_eq (v w : W) (hv : v ∈ tops) (hw : w ∈ tops) : aw.{u} v = aw w := by
  apply sub_eq_zero.mp
  apply nd
  intro x
  induction x using aind with
  | ha a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | hw c a =>
    simp only [smul_mul_assoc, mul_sub, ← aw_app, map_smul, map_sub, aphi_aw, top_eval a v hv, top_eval a w hw, sub_self]

noncomputable def augF : F.{u} →ₐ[K.{u}] K.{u} := MonoidAlgebra.lift _ _ _ {
  toFun := fun w => if FreeMonoid.toList w = [] then 1 else 0
  map_one' := rfl
  map_mul' := by
    intro a b
    simp only [FreeMonoid.toList_mul, List.append_eq_nil_iff]
    split_ifs <;> simp_all }

@[simp] lemma augF_fw (w : W) : augF.{u} (fw w) = if w = [] then 1 else 0 := by
  simp [augF, fw]
  rfl

lemma augF_trace (a : F.{u}) : augF a = phi (a * fw [0,2,4]) := by
  induction a using find_F with
  | ha a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hw c w =>
    simp only [map_smul, augF_fw, smul_mul_assoc, ← fw_app, phi_fw, top_eval w [0,2,4] (by decide)]
    split <;> rfl

noncomputable def aug : A.{u} →ₐ[K.{u}] K.{u} := Ideal.Quotient.liftₐ I augF (by
  intro x hx
  rw [augF_trace, phi_tw]
  have ht : tw x ∈ I := (q_zero _).mp (by
    change sig (q x) = 0
    rw [(q_zero x).mpr (mem_I x |>.mp hx), map_zero])
  exact (mem_I _).mp ht _)

@[simp] lemma aug_aw (w : W) : aug.{u} (aw w) = if w = [] then 1 else 0 := augF_fw w

lemma dshift (a z : A.{u}) (w : W) (n : ℕ) (h : 6 < w.length+n+1)
    (hz : ∀ v : W, 6 < v.length+n → z * aw v = 0) :
    (z*a) * aw w = aug a • (z * aw w) := by
  induction a using aind with
  | ha a b ha hb => simp only [mul_add, add_mul, map_add, add_smul, ha, hb]
  | hw c v =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, ← aw_app, aug_aw, smul_eq_mul, mul_smul]
    by_cases he : v = []
    · simp [he]
    · rw [if_neg he, zero_smul, hz (v ++ w), smul_zero]
      have hh : 0 < v.length := List.length_pos_iff.mpr he
      simp only [List.length_append]
      omega

lemma aug_nil (a : A.{u}) (ha : aug a = 0) : IsNilpotent a := by
  have H (n : ℕ) (v : W) (hv : 6 < v.length+n) : a^n * aw v = 0 := by
    induction n generalizing v with
    | zero => simpa only [pow_zero, one_mul] using aw_long v (by omega)
    | succ n ih =>
      rw [pow_succ, dshift a _ v n (by omega) ih, ha, zero_smul]
  refine ⟨7, ?_⟩
  simpa only [aw_nil, mul_one] using H 7 [] (by decide)

lemma spec_decomp (a : A.{u}) : ∃ b z, a = (sig b - b) + z ∧ sig z = z := by
  induction a using aind with
  | ha a b ha hb =>
    obtain ⟨x,z,hxz,hz⟩ := ha
    obtain ⟨y,v,hyv,hv⟩ := hb
    refine ⟨x+y,z+v, ?_, by rw [map_add,hz,hv]⟩
    rw [hxz,hyv,map_add]
    abel
  | hw c w =>
    by_cases h : t.{u} w = 1
    · refine ⟨0,c • aw w, ?_, ?_⟩
      · simp
      · rw [map_smul,sig_aw,h,one_smul]
    · refine ⟨(c / (t w - 1)) • aw w, 0, ?_, map_zero _⟩
      simp only [map_smul,sig_aw,add_zero,smul_smul, ← sub_smul]
      congr 1
      rw [← mul_sub_one, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma sig_iter (a : A.{u}) : (sig.{u})^[33] a = a := by
  have ha (j : ℕ) (a b : A.{u}) : (sig.{u})^[j] (a+b) = (sig.{u})^[j] a + (sig.{u})^[j] b := by
    induction j with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  induction a using aind with
  | ha a b h₁ h₂ => rw [ha,h₁,h₂]
  | hw c w =>
    have H (j : ℕ) : (sig.{u})^[j] (c • aw w) = (c * t w ^ j) • aw w := by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, sig_aw, smul_smul, pow_succ, mul_assoc]
    rw [H, show t.{u} w ^ 33 = 1 from congrArg ULift.up (wt_order w), mul_one]

lemma pair_van (a b : A.{u}) (x y : K.{u}) (ha : sig a = x • a) (hb : sig b = y • b)
    (h : x*y ≠ 1) : aphi (a*b) = 0 := by
  have H := trace_sig (a*b)
  rw [map_mul,ha,hb,smul_mul_smul_comm,map_smul,smul_eq_mul] at H
  by_contra h0
  exact h (mul_right_cancel₀ h0 (H.trans (one_mul _).symm))

lemma eig (i : Fin 5) (a : A.{u}) (ha : sig a = t.{u} [i] • a) : ∃ c : K.{u}, a = c • aw [i] := by
  have project (a : A.{u}) : ∃ c : K.{u}, ∀ v : W, t.{u} v * t.{u} [i] = 1 →
      aphi (aw v * a) = aphi (aw v * (c • aw [i])) := by
    induction a using aind with
    | ha a b ha hb =>
      obtain ⟨c,hc⟩ := ha
      obtain ⟨d,hd⟩ := hb
      exact ⟨c+d,fun v h => by simp only [add_smul,mul_add,map_add,hc v h,hd v h]⟩
    | hw c w =>
      by_cases he : w = [i]
      · exact ⟨c,fun _ _ => by rw [he]⟩
      refine ⟨0,fun v hv => ?_⟩
      simp only [zero_smul,mul_zero,map_zero,mul_smul_comm,map_smul]
      suffices aphi (aw.{u} v * aw w) = 0 by rw [this,smul_zero]
      by_cases hh : t.{u} w = t.{u} [i]
      · rw [← aw_app,aphi_aw]
        by_contra hn
        have hz : coeff (v ++ w) ≠ 0 := fun h => hn (congrArg ULift.up h)
        exact he ((support_test hz).2.2.1 i (congrArg ULift.down hh))
      · apply pair_van _ _ _ _ (sig_aw v) (sig_aw w)
        exact fun h => hh (mul_left_cancel₀ (by intro hz; simp [hz] at hv) (h.trans hv.symm))
  obtain ⟨c,hc⟩ := project a
  refine ⟨c,sub_eq_zero.mp (nd _ ?_)⟩
  intro x
  induction x using aind with
  | ha x y hx hy => simp only [add_mul,map_add,hx,hy,add_zero]
  | hw d v =>
    simp only [smul_mul_assoc,map_smul,mul_sub,map_sub]
    by_cases hv : t.{u} v*t.{u} [i]=1
    · simp only [hc v hv,sub_self]
    · have hc' : sig (c • aw [i]) = t.{u} [i] • (c • aw [i]) := by rw [map_smul,sig_aw,smul_comm c]
      simp only [pair_van _ _ _ _ (sig_aw v) ha hv,pair_van _ _ _ _ (sig_aw v) hc' hv,sub_self,smul_zero]

lemma scalars_van (c : Fin 5 → k) (H : ∀ w : W, w ∈ tops → (w.map c).sum = ([0,2,4].map c).sum) : ∀ i, c i = 0 := by
  have h1 := H [1,2,3] (by decide)
  have h2 := H [0,3,3] (by decide)
  have h3 := H [1,1,4] (by decide)
  have h4 := H [3,4,4,4,4,4] (by decide)
  have h5 := H [1,0,0,0,0,0] (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2 h3 h4 h5
  have e2 : c 2 = 2 * c 1 - c 0 := by linear_combination -h3
  have e3 : c 3 = 3 * c 1 - 2 * c 0 := by linear_combination -h1 + h2 - h3
  have e4 : c 4 = 4 * c 1 - 3 * c 0 := by linear_combination -2*h1 + h2 - h3
  have h : 22 * (c 1 - c 0) = 0 := by
    rw [e3,e4] at h4
    rw [e4] at h5
    linear_combination h4 - h5
  have e1 : c 1 = c 0 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide))
  have h' : 3 * c 0 = 0 := by
    rw [e2,e4,e1] at h5
    linear_combination h5
  have e0 : c 0 = 0 := (mul_eq_zero.mp h').resolve_left (by decide)
  intro i
  fin_cases i <;> simp [e4,e3,e2,e1,e0]

lemma d_van (d : A.{u} →ₗ[K.{u}] A.{u}) (hd : ∀ a b, d (a*b) = a*d b + d a*b)
    (hc : ∀ a, sig (d a) = d (sig a)) : ∀ a, d a = 0 := by
  classical
  have E (i : Fin 5) : ∃ c : K.{u}, d (aw [i]) = c • aw [i] := by
    apply eig
    rw [hc, sig_aw, map_smul]
  choose c h using E
  have dw (w : W) : d (aw w) = (w.map c).sum • aw w := by
    induction w with
    | nil =>
      simp only [aw_nil,List.map_nil,List.sum_nil,zero_smul]
      have h1 := hd 1 1
      simp only [one_mul,mul_one] at h1
      apply add_left_cancel (a := d 1)
      simpa only [add_zero] using h1.symm
    | cons i w ih =>
      rw [show aw.{u} (i::w) = aw [i] * aw w from aw_app [i] w, hd, ih, h i]
      simp only [List.map_cons,List.sum_cons,mul_smul_comm,smul_mul_assoc,add_smul]
      abel
  have htop (w : W) (hw : w ∈ tops) : (w.map c).sum = ([0,2,4].map c).sum := by
    have h2 := congrArg d (top_eq w [0,2,4] hw (by decide))
    rw [dw w,dw [0,2,4]] at h2
    have h3 := congrArg aphi h2
    simp only [map_smul,aphi_aw,coeff_top hw,coeff_top (show [0,2,4] ∈ tops by decide)] at h3
    change (w.map c).sum * 1 = ([0,2,4].map c).sum * 1 at h3
    simpa only [mul_one] using h3
  have hzero : ∀ i, c i = 0 := by
    let e : K.{u} ≃+* k := ULift.ringEquiv
    have H (w : W) (hw : w ∈ tops) : (w.map (e ∘ c)).sum = ([0,2,4].map (e ∘ c)).sum := by
      simpa only [map_list_sum,List.map_map] using congrArg e (htop w hw)
    intro i
    exact e.injective (scalars_van _ H i)
  have hs (w : W) : (w.map c).sum = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [List.map_cons,List.sum_cons,hzero,ih,add_zero]
  intro a
  induction a using aind with
  | ha a b ha hb => simp only [map_add,ha,hb,add_zero]
  | hw b w => simp only [map_smul,dw,hs,zero_smul,smul_zero]

lemma all_inner (d : A.{u} →ₗ[K.{u}] A.{u}) (hd : ∀ a b, d (a*b) = a*d b + d a*b) :
    ∃ c : A.{u}, ∀ a, d a = c*a-a*c := by
  obtain ⟨c,hc⟩ := d_conj aphi nd sig trace_tw d hd
  obtain ⟨b,hb⟩ := adjustment sig 33 (by decide) sig_iter spec_decomp d c hc
  let e : A.{u} →ₗ[K.{u}] A.{u} := d - ad (k := K.{u}) b
  have he (a b' : A.{u}) : e (a*b') = a*e b' + e a*b' := by
    simp only [e,LinearMap.sub_apply,hd,ad_leib,mul_sub,sub_mul]
    abel
  have hh := d_van e he hb
  exact ⟨b,fun a => sub_eq_zero.mp (hh a)⟩

lemma aug_lifts (c : K.{u}) (hc : c ≠ 0) : ∃ x : A.{u}, aug x = c ∧ IsUnit x := by
  exact ⟨algebraMap K.{u} A.{u} c, aug.commutes c, (isUnit_iff_ne_zero.mpr hc).map _⟩

lemma top_nz : aw.{u} [0,2,4] ≠ 0 := by
  intro h
  have hh := congrArg aphi h
  rw [aphi_aw,coeff_top (show [0,2,4] ∈ tops by decide),map_zero] at hh
  exact one_ne_zero (show (1 : K.{u}) = 0 from hh)
end OMA.P257859

open OMA.P257859 OMA.H257859

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257859.main) := by
  intro h
  have hl : IsLocalRing A.{0} := local_of_nil aug.toRingHom aug_nil aug_lifts
  have hn : ¬ IsSemisimpleRing A.{0} := by
    apply notSS aug.toRingHom aug_nil _ top_nz
    change aug (aw [0,2,4]) = 0
    simp only [aug_aw, List.cons_ne_nil, if_false]
  have hi : Module.Injective A.{0} A.{0} := inj aphi nd
  have hx := h K.{0} A.{0} hl hi hn
  change Nontrivial (Ext (ModuleCat.of (R K.{0} A.{0}) A.{0}) (ModuleCat.of (R K.{0} A.{0}) A.{0}) 1) at hx
  obtain ⟨x,y,hxy⟩ := hx
  exact hxy ((exts (k := K.{0}) (A := A.{0}) all_inner).elim x y)