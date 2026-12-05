import OMAStatements.S_mo_190833
import Mathlib
open OMA.S_mo_190833
theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  classical
  let L := LS H a b
  let R := RS H a b
  have dm (g k : G) (t : T M N) : diag a b (g*k) t = diag a b g (diag a b k t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [diag, map_mul]
    | add x y hx hy => simp [hx, hy]
  have d1 (t : T M N) : diag a b 1 t = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [diag]
    | add x y hx hy => simp [hx, hy]
  have hr (h : H) (t : T M N) : R.mkQ (diag a b h.val t) = R.mkQ t :=
    (Submodule.Quotient.eq R).mpr (Submodule.subset_span ⟨h,t,rfl⟩)
  have hl {x y : G →₀ T M N} (h : LRel H a b (x-y)) : L.mkQ x = L.mkQ y :=
    (Submodule.Quotient.eq L).mpr (Submodule.subset_span h)
  let f : (G →₀ T M N) →ₗ[ℚ] T M N ⧸ R := Finsupp.lsum ℚ fun g => R.mkQ.comp (diag a b g)
  have fs (g : G) (t : T M N) : f (Finsupp.single g t) = R.mkQ (diag a b g t) := Finsupp.lsum_single ..
  have hf : L ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    change LRel H a b x at hx
    change f x = 0
    cases hx with
    | inner h g t => simp only [map_sub, fs, dm, hr, sub_self]
    | outer g k t => simp only [map_sub, fs, dm, sub_self]
  let p := L.liftQ f hf
  let j : T M N →ₗ[ℚ] (G →₀ T M N) ⧸ L := L.mkQ.comp (Finsupp.lsingle 1)
  have js (t : T M N) : j t = L.mkQ (Finsupp.single 1 t) := rfl
  have hj : R ≤ j.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨h,t,rfl⟩
    change j (diag a b h.val t - t) = 0
    rw [map_sub, sub_eq_zero, js, js]
    have e₁ := hl (LRel.outer (a := a) (b := b) (H := H) 1 h.val t)
    have e₂ := hl (LRel.inner (a := a) (b := b) h 1 t)
    rw [one_mul] at e₁
    rw [mul_one] at e₂
    exact e₁.symm.trans e₂
  let q := R.liftQ j hj
  have ps (g : G) (t : T M N) : p (L.mkQ (Finsupp.single g t)) = R.mkQ (diag a b g t) := fs g t
  have qs (t : T M N) : q (R.mkQ t) = L.mkQ (Finsupp.single 1 t) := rfl
  have qp : q.comp p = LinearMap.id := by
    have he : (q.comp p).comp L.mkQ = L.mkQ := by
      apply Finsupp.lhom_ext
      intro g t
      simp only [LinearMap.comp_apply, ps, qs]
      simpa only [one_mul] using (hl (LRel.outer 1 g t)).symm
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := L.mkQ_surjective x
    exact LinearMap.congr_fun he y
  have pq : p.comp q = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := R.mkQ_surjective x
    simp only [LinearMap.comp_apply, qs, ps, d1, LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap p q pq qp, ps⟩
