import OMAStatements.S_mo_144802
import Mathlib

-- Problem: mo-144802
-- Upstream: https://mathoverflow.net/questions/144802
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_144802
open AddMonoidAlgebra
variable {k : Type} [Field k]
abbrev E (k : Type) [Field k] := AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)
abbrev P (k : Type) [Field k] := AddMonoidAlgebra k (ℕ × ℕ)

theorem splitVars (m : E k →ₐ[k] P k)
    (hm : ∀ a b c d : ℕ, m (single (a,b,c,d) 1) = single (a+c,b+d) 1)
    (x y : E k)
    (hx : x = single (1,0,0,0) 1 - single (0,0,1,0) 1)
    (hy : y = single (0,1,0,0) 1 - single (0,0,0,1) 1) :
    Function.Surjective m ∧ m x = 0 ∧ m y = 0 ∧ x ≠ 0 ∧
    (∀ z, m z = 0 → ∃ u v, x*u + y*v = z) ∧
    (∀ u v, x*u + y*v = 0 → ∃ w, (-y*w, x*w) = (u,v)) := by
  let f : E k →ₐ[k] E k := mapDomainAlgHom k k
    { toFun := fun t => (0,t.2.1,t.1+t.2.2.1,t.2.2.2)
      map_zero' := rfl
      map_add' := by intros; ext <;> simp [add_add_add_comm] }
  let g : P k →ₐ[k] E k := mapDomainAlgHom k k
    { toFun := fun t => (0,0,t.1,t.2)
      map_zero' := rfl
      map_add' := by intros; ext <;> simp }
  have hf (a b c d : ℕ) : f (single (a,b,c,d) 1) = single (0,b,a+c,d) 1 := by
    simp [f]
  have hg (a b : ℕ) : g (single (a,b) 1) = single (0,0,a,b) 1 := by
    simp [g]
  have dx (z : E k) : x ∣ z - f z := by
    induction z using AddMonoidAlgebra.induction_on with
    | of t =>
      obtain ⟨a,b,c,d⟩ := t
      rw [of_apply, hf, hx]
      have h := dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow
        (single (1,0,0,0) (1:k) : E k) (single (0,0,1,0) 1) a)
        (single (0,b,c,d) 1)
      simpa [sub_mul, single_pow, single_mul_single, Prod.smul_mk, nsmul_eq_mul] using h
    | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
    | smul r a ha =>
      rw [map_smul, ← smul_sub, Algebra.smul_def]
      exact dvd_mul_of_dvd_right ha _
  have dy (z : E k) : y ∣ f z - g (m z) := by
    induction z using AddMonoidAlgebra.induction_on with
    | of t =>
      obtain ⟨a,b,c,d⟩ := t
      rw [of_apply, hf, hm, hg, hy]
      have h := dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow
        (single (0,1,0,0) (1:k) : E k) (single (0,0,0,1) 1) b)
        (single (0,0,a+c,d) 1)
      simpa [sub_mul, single_pow, single_mul_single, Prod.smul_mk, nsmul_eq_mul] using h
    | add a b ha hb => rw [map_add, map_add, map_add, add_sub_add_comm]; exact dvd_add ha hb
    | smul r a ha =>
      rw [map_smul, map_smul, map_smul, ← smul_sub, Algebra.smul_def]
      exact dvd_mul_of_dvd_right ha _
  have nx : x ≠ 0 := by
    rw [hx, sub_ne_zero]
    exact (single_left_injective (one_ne_zero : (1:k) ≠ 0)).ne (by decide)
  refine ⟨?_, by rw [hx,map_sub,hm,hm]; simp, by rw [hy,map_sub,hm,hm]; simp, nx, ?_, ?_⟩
  · intro z
    refine ⟨g z, ?_⟩
    induction z using AddMonoidAlgebra.induction_on with
    | of t =>
      obtain ⟨a,b⟩ := t
      rw [of_apply, hg, hm, zero_add, zero_add]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | smul r a ha => rw [map_smul,map_smul,ha]
  · intro z hz
    obtain ⟨u,hu⟩ := dx z
    obtain ⟨v,hv⟩ := dy z
    exact ⟨u,v,by rw [← hu, ← hv,hz,map_zero,sub_zero,sub_add_cancel]⟩
  · intro u v h
    have ny : y ≠ 0 := by
      rw [hy, sub_ne_zero]
      exact (single_left_injective (one_ne_zero : (1:k) ≠ 0)).ne (by decide)
    have fx : f x = 0 := by rw [hx,map_sub,hf,hf]; simp
    have fy : f y = y := by rw [hy,map_sub,hf,hf]
    have hv := congrArg f h
    rw [map_add,map_mul,map_mul,fx,fy,zero_mul,zero_add,map_zero] at hv
    have dv := dx v
    rw [(mul_eq_zero.mp hv).resolve_left ny, sub_zero] at dv
    obtain ⟨w,rfl⟩ := dv
    refine ⟨w, Prod.ext ?_ rfl⟩
    change -y*w = u
    apply mul_left_cancel₀ nx
    linear_combination -h

open TensorAlgebra

theorem poly (e₀ e₁ : Fin 2 → k)
    (h₀ : e₀ = Pi.single 0 1) (h₁ : e₁ = Pi.single 1 1)
    (r : TensorAlgebra k (Fin 2 → k) → TensorAlgebra k (Fin 2 → k) → Prop)
    (hr : ∀ a b, r a b ↔ a = ι k e₀ * ι k e₁ - ι k e₁ * ι k e₀ ∧ b = 0) :
    Nonempty (RingQuot r ≃ₐ[k] P k) := by
  let q := RingQuot.mkAlgHom k r
  let x := q (ι k e₀)
  let y := q (ι k e₁)
  have hc : Commute x y := by
    have h := RingQuot.mkAlgHom_rel k ((hr _ _).mpr ⟨rfl,rfl⟩)
    rw [map_sub,map_mul,map_mul,map_zero] at h
    exact sub_eq_zero.mp h
  let X : P k := single (1,0) 1
  let Y : P k := single (0,1) 1
  let l : (Fin 2 → k) →ₗ[k] P k :=
    (LinearMap.proj 0).smulRight X + (LinearMap.proj 1).smulRight Y
  let t := TensorAlgebra.lift k l
  have ht : ∀ ⦃a b⦄, r a b → t a = t b := by
    intro a b h
    obtain ⟨rfl,rfl⟩ := (hr a b).mp h
    rw [map_sub,map_mul,map_mul,map_zero,mul_comm,sub_self]
  let F := RingQuot.liftAlgHom k (s := r) ⟨t,ht⟩
  have Fq (a) : F (q a) = t a := RingQuot.liftAlgHom_mkAlgHom_apply k t ht a
  let p : Multiplicative (ℕ × ℕ) →* RingQuot r :=
    { toFun := fun a => x ^ a.toAdd.1 * y ^ a.toAdd.2
      map_one' := by change x^0 * y^0 = 1; simp
      map_mul' := by
        intro a b
        change x^(a.toAdd.1+b.toAdd.1) * y^(a.toAdd.2+b.toAdd.2) = _
        rw [pow_add,pow_add]
        exact (hc.pow_pow _ _).mul_mul_mul_comm _ _ }
  let G := AddMonoidAlgebra.lift k (RingQuot r) _ p
  have Gs (a b : ℕ) : G (single (a,b) 1) = x^a * y^b :=
    lift_of p (Multiplicative.ofAdd (a,b))
  have Fx : F x = X := by
    change F (q (ι k e₀)) = X
    rw [Fq]
    simp [t,l,h₀]
  have Fy : F y = Y := by
    change F (q (ι k e₁)) = Y
    rw [Fq]
    simp [t,l,h₁]
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply AlgHom.ext
    intro z
    change F (G z) = z
    induction z using AddMonoidAlgebra.induction_on with
    | of a =>
      obtain ⟨a,b⟩ := a
      change F (G (single (a,b) 1)) = single (a,b) 1
      rw [Gs,map_mul,map_pow,map_pow,Fx,Fy]
      simp [X,Y,single_pow,single_mul_single,Prod.smul_mk]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | smul r a ha => rw [map_smul,map_smul,ha]
  · apply AlgHom.ext
    intro z
    obtain ⟨a,rfl⟩ := RingQuot.mkAlgHom_surjective k r z
    change G (F (q a)) = q a
    induction a using TensorAlgebra.induction with
    | algebraMap c => rw [q.commutes,F.commutes,G.commutes]
    | mul a b ha hb => rw [map_mul,map_mul,map_mul,ha,hb]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | ι v =>
      have hv : v = v 0 • e₀ + v 1 • e₁ := by
        funext i
        fin_cases i <;> simp [h₀,h₁]
      rw [hv]
      simp only [map_add,map_smul]
      change v 0 • G (F x) + v 1 • G (F y) = v 0 • x + v 1 • y
      rw [Fx,Fy]
      simp [X,Y,Gs]

theorem commuteAll {V A : Type} [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]
    (q : TensorAlgebra k V →ₐ[k] A) (b : A)
    (h : ∀ v, Commute (q (ι k v)) b) (a : TensorAlgebra k V) :
    Commute (q a) b := by
  induction a using TensorAlgebra.induction with
  | algebraMap c => rw [q.commutes]; exact Algebra.commutes _ _
  | ι v => exact h v
  | mul a c ha hc => rw [map_mul]; exact ha.mul_left hc
  | add a c ha hc => rw [map_add]; exact ha.add_left hc

theorem separate (e₀ e₁ e₂ : Fin 3 → k)
    (h₀ : e₀ = Pi.single 0 1) (h₁ : e₁ = Pi.single 1 1) (h₂ : e₂ = Pi.single 2 1)
    (r : TensorAlgebra k (Fin 3 → k) → TensorAlgebra k (Fin 3 → k) → Prop)
    (hr : ∀ a b, r a b ↔ a = ι k e₀ * ι k e₁ - ι k e₁ * ι k e₀ ∧ b = 0) :
    let q := RingQuot.mkAlgHom k r
    q (ι k e₀) * q (ι k e₂) ≠ q (ι k e₂) * q (ι k e₀) := by
  intro q
  let X : Matrix (Fin 2) (Fin 2) k := !![1,0;0,0]
  let Y : Matrix (Fin 2) (Fin 2) k := !![0,1;0,0]
  let l : (Fin 3 → k) →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    (LinearMap.proj 0).smulRight X + (LinearMap.proj 2).smulRight Y
  let t := TensorAlgebra.lift k l
  have ht : ∀ ⦃a b⦄, r a b → t a = t b := by
    intro a b h
    obtain ⟨rfl,rfl⟩ := (hr a b).mp h
    simp [t,l,h₁]
  let F := RingQuot.liftAlgHom k (s := r) ⟨t,ht⟩
  have Fq (a) : F (q a) = t a := RingQuot.liftAlgHom_mkAlgHom_apply k t ht a
  intro h
  have he := congrArg F h
  rw [map_mul,map_mul,Fq,Fq] at he
  have he' := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) he
  simp [t,l,h₀,h₂,X,Y,Matrix.mul_apply,Fin.sum_univ_two] at he'

end OMA.Aux_mo_144802

open OMA.Aux_mo_144802 TensorAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_144802.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ V _ _ S r A b c
    let q := RingQuot.mkAlgHom k r
    have h : LinearMap.range b ≤ (LinearMap.range c).comap q.toLinearMap := by
      rintro _ ⟨z,rfl⟩
      change q (b z) ∈ LinearMap.range c
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a d ha hd => rw [map_add,map_add]; exact Submodule.add_mem _ ha hd
      | tmul a d =>
        refine ⟨q a ⊗ₜ[k] q d, ?_⟩
        change q a * q d - q d * q a = q (a*d-d*a)
        rw [map_sub,map_mul,map_mul]
    constructor
    · refine ⟨Submodule.mapQ _ _ q.toLinearMap h, ?_, fun _ => rfl⟩
      intro z
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨x,rfl⟩ := RingQuot.mkAlgHom_surjective k r a
      exact ⟨Submodule.Quotient.mk x,rfl⟩
    intro hs
    have hc (a d : A) : a*d = d*a := by
      obtain ⟨u,rfl⟩ := RingQuot.mkAlgHom_surjective k r a
      obtain ⟨v,rfl⟩ := RingQuot.mkAlgHom_surjective k r d
      apply commuteAll q
      intro i
      apply Commute.symm
      apply commuteAll q
      intro j
      have hh := RingQuot.mkAlgHom_rel k (s := r) (x := ι k j * ι k i - ι k i * ι k j)
        (y := 0) ⟨(j,i),by rw [hs]; trivial,rfl,rfl⟩
      rw [map_sub,map_mul,map_mul,map_zero] at hh
      exact sub_eq_zero.mp hh
    have hz : c = 0 := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a d ha hd => rw [map_add,map_add,ha,hd]
      | tmul a d => exact sub_eq_zero.mpr (hc a d)
    exact ⟨hc, fun z => by rw [hz]; rfl,
      ⟨Submodule.quotEquivOfEqBot _ (by rw [hz]; simp)⟩⟩
  · intro k _ V e₀ e₁ r B D m μ x y d₁ d₂ f g
    obtain ⟨sur,mx,my,nx,hker,hrel⟩ := splitVars m
      (by intros; simp [m]) x y rfl rfl
    have hf : f = 0 := by
      apply LinearMap.ext
      intro z
      change m x * z.1 + m y * z.2 = 0
      rw [mx,my,zero_mul,zero_mul,add_zero]
    have hg : g = 0 := by
      apply LinearMap.ext
      intro z
      change (-m y*z,m x*z) = (0,0)
      rw [mx,my,neg_zero,zero_mul]
    refine ⟨poly e₀ e₁ rfl rfl r (fun _ _ => Iff.rfl), sur, ?_, ?_, ?_,
      fun z => by rw [hf]; rfl, fun z => by rw [hg]; rfl, ?_, ?_, ?_⟩
    · ext z
      rw [LinearMap.mem_ker,LinearMap.mem_range]
      constructor
      · intro h
        obtain ⟨a,b,hab⟩ := hker z h
        exact ⟨(a,b),hab⟩
      · rintro ⟨⟨a,b⟩,rfl⟩
        change m (x*a+y*b) = 0
        rw [map_add,map_mul,map_mul,mx,my,zero_mul,zero_mul,add_zero]
    · apply Submodule.ext
      rintro ⟨a,b⟩
      rw [LinearMap.mem_ker,LinearMap.mem_range]
      constructor
      · exact hrel a b
      · rintro ⟨w,h⟩
        rw [← h]
        change x*(-y*w)+y*(x*w) = 0
        ring
    · intro a b h
      exact mul_left_cancel₀ nx (show x*a = x*b from congrArg Prod.snd h)
    · exact ⟨Submodule.quotEquivOfEqBot _ (by rw [hf]; simp)⟩
    · rw [LinearMap.ker_eq_top.mpr hf]
      exact ⟨(Submodule.quotEquivOfEqBot _ (by rw [hg]; simp)).trans Submodule.topEquiv⟩
    · rw [LinearMap.ker_eq_top.mpr hg]
      exact ⟨Submodule.topEquiv⟩
  · intro k _ V e₀ e₁ e₂ r A q b
    have hn := separate e₀ e₁ e₂ rfl rfl rfl r (fun _ _ => Iff.rfl)
    refine ⟨?_,hn,?_⟩
    · have h := RingQuot.mkAlgHom_rel k (s := r)
        (x := ι k e₀ * ι k e₁ - ι k e₁ * ι k e₀) (y := 0) ⟨rfl,rfl⟩
      rw [map_sub,map_mul,map_mul,map_zero] at h
      exact sub_eq_zero.mp h
    · intro hi
      let z := q (ι k e₀) ⊗ₜ[k] q (ι k e₂)
      apply hn
      apply sub_eq_zero.mp
      change b z = 0
      apply hi
      rw [map_zero]
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨z,rfl⟩
