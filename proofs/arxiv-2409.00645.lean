import OMAStatements.S_arxiv_2409_00645
import Mathlib
open OMA.S_arxiv_2409_00645
private theorem conjR {G : Type} [Group G] {m : ℕ} (n p : Equiv.Perm (Fin m × G)) (g : G) : R m g = n * p * n⁻¹ ↔ ∀ z, n (p z) = ((n z).1, (n z).2 * g) := by
  constructor
  · intro e z
    have q := Equiv.congr_fun e (n z)
    simpa [Equiv.Perm.mul_apply, R, Prod.map] using q.symm
  · intro e
    ext1 w
    obtain ⟨z,rfl⟩ := n.surjective w
    simpa [Equiv.Perm.mul_apply, R, Prod.map] using (e z).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := by
  classical
  intro G _ _ m S _ n
  constructor
  · rintro ⟨A,N⟩
    cases m with
    | zero => exact ⟨MulEquiv.refl _, Equiv.refl _, fun _ => 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m =>
      have H (g : G) := (N (R _ g)).1 ⟨g,rfl⟩
      choose f hf using H
      have E (i : Fin (m+1)) (x g : G) : n (i,x*g) = ((n (i,x)).1,(n (i,x)).2 * f g) := (conjR n _ _ |>.1 (hf g)) (i,x)
      let h := fun i : Fin (m+1) => (n (i,1)).2
      let k := fun i : Fin (m+1) => (n (i,1)).1
      have F (i) (x : G) : n (i,x) = (k i,h i * f x) := by simpa [h,k] using E i 1 x
      have inj : Function.Injective f := by
        intro x y eq
        have q : n (0,x) = n (0,y) := by rw [F,F,eq]
        exact congrArg Prod.snd (n.injective q)
      let a : G ≃* G := { Equiv.ofBijective f ((Finite.injective_iff_bijective).1 inj) with
                            map_mul' := by
                              intro x y
                              have q := E 0 x y
                              rw [F,F] at q
                              exact mul_left_cancel (by simpa [mul_assoc] using congrArg Prod.snd q : h 0 * f (x*y) = h 0 * (f x * f y)) }
      have sur : Function.Surjective k := by
        intro j
        obtain ⟨⟨i,x⟩,q⟩ := n.surjective (j,1)
        rw [F] at q
        exact ⟨i,congrArg Prod.fst q⟩
      let b := Equiv.ofBijective k (Finite.surjective_iff_bijective.mp sur)
      refine ⟨a,b,h,F,?_⟩
      intro i j
      have T (s : G) : s ∈ S i j ↔ h j * a s * (h i)⁻¹ ∈ S (b i) (b j) := by
        have q := A (i,1) (j,s)
        rw [F,F] at q
        change s * 1⁻¹ ∈ S i j ↔ h j * a s * (h i * a 1)⁻¹ ∈ S (b i) (b j) at q
        simpa using q
      ext t
      constructor
      · intro ht
        obtain ⟨s,hs⟩ := a.surjective ((h j)⁻¹ * t * h i)
        have e : h j * a s * (h i)⁻¹ = t := by rw [hs]; group
        exact ⟨s,(T s).2 (e ▸ ht),e.symm⟩
      · rintro ⟨s,hs,rfl⟩
        exact (T s).1 hs
  · rintro ⟨a,b,h,F,T⟩
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      rw [F,F]
      change y*x⁻¹ ∈ S i j ↔ (h j*a y)*(h i*a x)⁻¹ ∈ S (b i) (b j)
      rw [T]
      constructor
      · intro hs
        refine ⟨_,hs,?_⟩
        simp [mul_assoc]
      · rintro ⟨s,hs,e⟩
        have q : a (y*x⁻¹) = a s := by
          apply mul_left_cancel (a := h j)
          apply mul_right_cancel (b := (h i)⁻¹)
          simpa [mul_assoc] using e
        exact a.injective q ▸ hs
    · intro p
      have C (g : G) (z : Fin m × G) : n (R m g z) = ((n z).1,(n z).2 * a g) := by
        obtain ⟨i,x⟩ := z
        change n (i,x*g) = _
        rw [F,F]; simp [mul_assoc]
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨a g,(conjR n _ _).2 (C g)⟩
      · rintro ⟨v,hv⟩
        obtain ⟨g,rfl⟩ := a.surjective v
        refine ⟨g,?_⟩
        ext1 z
        exact n.injective ((C g z).trans (((conjR n _ _).1 hv z).symm))