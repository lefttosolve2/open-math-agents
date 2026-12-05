import OMAStatements.S_mo_302735
import Mathlib

open OMA.S_mo_302735
noncomputable section

private def descend {ι : Type*} (N : Submodule ℤ (Free ι)) :
    stabilizer N →+* Module.End ℤ (Free ι ⧸ N) where
  toFun f := N.mapQ N f.val (by intro x hx; exact f.property x hx)
  map_one' := by apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := N.mkQ_surjective x; rfl
  map_zero' := by apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := N.mkQ_surjective x; simp
  map_add' f g := by apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := N.mkQ_surjective x; simp
  map_mul' f g := by apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := N.mkQ_surjective x; rfl

private theorem descend_surjective {ι : Type*} (N : Submodule ℤ (Free ι)) :
    Function.Surjective (descend N) := by
  classical
  intro g
  choose y hy using fun i : ι => N.mkQ_surjective (g (N.mkQ (Finsupp.single i 1)))
  let f : Module.End ℤ (Free ι) := Finsupp.linearCombination ℤ y
  have h : N.mkQ.comp f = g.comp N.mkQ := by
    ext i
    simpa [f] using hy i
  have hs : f ∈ stabilizer N := by
    intro x hx
    have he := LinearMap.congr_fun h x
    change N.mkQ (f x) = g (N.mkQ x) at he
    have hx0 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hx
    have hf0 : N.mkQ (f x) = 0 := by rw [he, hx0, map_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mp hf0
  refine ⟨⟨f, hs⟩, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := N.mkQ_surjective z
  exact LinearMap.congr_fun h x

private def endEquiv (A : Type*) [AddCommGroup A] :
    Module.End ℤ A ≃+* AddMonoid.End A where
  toFun f := f.toAddMonoidHom
  invFun f := f.toIntLinearMap
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
  map_add' f g := by ext; rfl
  map_mul' f g := by ext; rfl

private def conj {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddMonoid.End A ≃+* AddMonoid.End B where
  toFun f := e.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)
  invFun f := e.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  left_inv f := by
    ext x
    change e.symm (e (f (e.symm (e x)))) = f x
    simp
  right_inv f := by
    ext x
    change e (e.symm (f (e (e.symm x)))) = f x
    simp
  map_add' f g := by
    ext x
    change e (f (e.symm x) + g (e.symm x)) = e (f (e.symm x)) + e (g (e.symm x))
    exact e.map_add _ _
  map_mul' f g := by
    ext x
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    simp

private theorem mem_ker {ι : Type*} (N : Submodule ℤ (Free ι)) (f : stabilizer N) :
    f ∈ RingHom.ker (descend N) ↔ ∀ x, f.val x ∈ N := by
  change descend N f = 0 ↔ _
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h (N.mkQ x)
    change N.mkQ (f.val x) = 0 at hx
    exact (Submodule.Quotient.mk_eq_zero N).mp hx
  · intro h
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := N.mkQ_surjective z
    change N.mkQ (f.val x) = 0
    exact (Submodule.Quotient.mk_eq_zero N).mpr (h x)

private noncomputable def quotientEquiv {ι : Type*} (N : Submodule ℤ (Free ι)) :
    (stabilizer N ⧸ RingHom.ker (descend N)) ≃+* AddMonoid.End (Free ι ⧸ N) :=
  (RingHom.quotientKerEquivOfSurjective (descend_surjective N)).trans (endEquiv _)

theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  intro R _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    classical
    let p : Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
    have hp : Function.Surjective p := by
      intro a
      exact ⟨Finsupp.single a 1, by simp [p]⟩
    let N := LinearMap.ker p
    let q : (Free A ⧸ N) ≃+ A := (p.quotKerEquivOfSurjective hp).toAddEquiv
    exact ⟨A, N, RingHom.ker (descend N), inferInstance, mem_ker N,
      ⟨(e.trans (conj q.symm)).trans (quotientEquiv N).symm⟩⟩
  · rintro ⟨ι, N, I, _, hI, ⟨e⟩⟩
    have h : I = RingHom.ker (descend N) := Ideal.ext fun f => (hI f).trans (mem_ker N f).symm
    subst I
    exact ⟨Free ι ⧸ N, inferInstance, ⟨e.trans (quotientEquiv N)⟩⟩
