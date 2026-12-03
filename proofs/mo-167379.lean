import OMAStatements.S_mo_167379
namespace D8RowOrbit
open LinearMap Module
lemma split_surjection {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    ∃ e : V ≃ₗ[K] (LinearMap.ker f × W), ∀ x,(e x).2=f x := by
  classical
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hsf (w : W) : f (s w)=w := congrArg (fun u : W →ₗ[K] W => u w) hs
  let e : V ≃ₗ[K] (LinearMap.ker f × W) :=
    { toFun := fun x => (⟨x-s (f x),by change f (x-s (f x))=0; simp [map_sub,hsf]⟩,f x)
      invFun := fun y => (y.1 : V)+s y.2
      left_inv := by intro x; change x-s (f x)+s (f x)=x; abel
      right_inv := by
        rintro ⟨k,w⟩
        have hk : f (k : V)=0 := k.property
        apply Prod.ext
        · apply Subtype.ext
          change (k : V)+s w-s (f ((k : V)+s w))=k
          rw [map_add,hk,zero_add,hsf]
          abel
        · change f ((k : V)+s w)=w
          simp [map_add,hk,hsf]
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change x+y-s (f (x+y))=(x-s (f x))+(y-s (f y))
          rw [map_add,map_add]
          abel
        · exact f.map_add x y
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          change c • x-s (f (c • x))=c • (x-s (f x))
          rw [map_smul,map_smul,smul_sub]
        · exact f.map_smul c x }
  exact ⟨e,fun _ => rfl⟩
set_option maxHeartbeats 1000000 in
lemma compatible {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ∃ u : V ≃ₗ[K] V, ∀ x,f (u x)=g x := by
  classical
  obtain ⟨ef,hef⟩ := split_surjection f hf
  obtain ⟨eg,heg⟩ := split_surjection g hg
  have h₁ : finrank K V=finrank K (LinearMap.ker f)+finrank K W := by
    simpa only [Module.finrank_prod] using ef.finrank_eq
  have h₂ : finrank K V=finrank K (LinearMap.ker g)+finrank K W := by
    simpa only [Module.finrank_prod] using eg.finrank_eq
  have hk : finrank K (LinearMap.ker g)=finrank K (LinearMap.ker f) := by omega
  let ek : LinearMap.ker g ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hk
  let u := eg.trans ((ek.prodCongr (LinearEquiv.refl K W)).trans ef.symm)
  refine ⟨u,?_⟩
  intro x
  calc
    f (u x)=(ef (u x)).2 := (hef _).symm
    _=(eg x).2 := by simp [u]
    _=g x := heg x
noncomputable def presentation {m n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (v : Fin m → Fin n → ℝ) (hv : ∀ i,v i ∈ S) : (Fin m → ℝ) →ₗ[ℝ] S :=
  Fintype.linearCombination ℝ (fun i => ⟨v i,hv i⟩)
lemma presentation_surj {m n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (v : Fin m → Fin n → ℝ) (hv : ∀ i,v i ∈ S)
    (hspan : Submodule.span ℝ (Set.range v)=S) : Function.Surjective (presentation S v hv) := by
  classical
  intro y
  have hy : (y : Fin n → ℝ) ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; exact y.property
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  refine ⟨c,Subtype.ext ?_⟩
  simpa [presentation,Fintype.linearCombination_apply] using hc
lemma span_mul_le {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (P*M).row) ≤ Submodule.span ℝ (Set.range M.row) := by
  classical
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  have he : (P*M).row i = ∑ k : Fin m,P i k • M.row k := by
    funext j
    simp [Matrix.mul_apply]
  rw [he]
  apply Submodule.sum_mem
  intro k hk
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
lemma span_mul_eq {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsUnit P)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (P*M).row)=Submodule.span ℝ (Set.range M.row) := by
  classical
  obtain ⟨u,rfl⟩ := hP
  apply le_antisymm (span_mul_le _ _)
  have hh := span_mul_le (↑(u⁻¹) : Matrix (Fin m) (Fin m) ℝ) ((u : Matrix (Fin m) (Fin m) ℝ)*M)
  have he : (↑(u⁻¹) : Matrix (Fin m) (Fin m) ℝ)*((u : Matrix (Fin m) (Fin m) ℝ)*M)=M := by
    rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  rw [he] at hh
  exact hh
set_option maxHeartbeats 1000000 in
lemma multiplier {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (rows : Fin m → Fin n → ℝ)
    (hspan : Submodule.span ℝ (Set.range rows)=Submodule.span ℝ (Set.range M.row)) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧ P*M=rows := by
  classical
  let S := Submodule.span ℝ (Set.range M.row)
  have hm (i : Fin m) : M.row i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hr (i : Fin m) : rows i ∈ S := by
    change rows i ∈ Submodule.span ℝ (Set.range M.row)
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  let f := presentation S M.row hm
  let g := presentation S rows hr
  have hf : Function.Surjective f := presentation_surj S M.row hm rfl
  have hg : Function.Surjective g := presentation_surj S rows hr hspan
  obtain ⟨u,hu⟩ := compatible f g hf hg
  let P : Matrix (Fin m) (Fin m) ℝ := (LinearMap.toMatrix' u.toLinearMap).transpose
  have hP : IsUnit P := by
    change IsUnit (LinearMap.toMatrix' u.toLinearMap).transpose
    rw [Matrix.isUnit_transpose]
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    apply u.injective
    simpa using hxy
  refine ⟨P,hP,?_⟩
  ext i j
  have hh := congrArg (fun z : S => (z : Fin n → ℝ) j) (hu (Pi.single i 1))
  simpa [f,g,presentation,Fintype.linearCombination_apply,P,Matrix.mul_apply,
    LinearMap.toMatrix'_apply,Pi.single_apply] using hh
lemma whole : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (edge : Fin m → Fin n → Prop),
    (∃ P : Matrix (Fin m) (Fin m) ℝ,IsUnit P ∧ ∀ i j,edge i j ↔ (P*M) i j ≠ 0) ↔
    (∃ rows : Fin m → Fin n → ℝ,(∀ i j,edge i j ↔ rows i j ≠ 0) ∧
      Submodule.span ℝ (Set.range rows)=Submodule.span ℝ (Set.range M.row)) := by
  intro m n M edge
  constructor
  · rintro ⟨P,hP,he⟩
    exact ⟨(P*M).row,he,span_mul_eq P hP M⟩
  · rintro ⟨rows,he,hspan⟩
    obtain ⟨P,hP,hPM⟩ := multiplier M rows hspan
    refine ⟨P,hP,?_⟩
    intro i j
    rw [hPM]
    exact he i j

end D8RowOrbit

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := D8RowOrbit.whole
