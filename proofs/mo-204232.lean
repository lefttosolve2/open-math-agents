import OMAStatements.S_mo_204232

open OMA.S_mo_204232

open TensorProduct

private theorem mo204232_sharp_apply {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) (α : Module.Dual K V) :
    sharp c α = TensorProduct.lid K W (TensorProduct.map α LinearMap.id c) := rfl

private theorem mo204232_flat_apply {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) (β : Module.Dual K W) :
    flat c β = TensorProduct.rid K V (TensorProduct.map LinearMap.id β c) := rfl

private theorem mo204232_sharp_add {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (x y : V ⊗[K] W) (α : Module.Dual K V) :
    sharp (x + y) α = sharp x α + sharp y α := by
  rw [mo204232_sharp_apply, mo204232_sharp_apply, mo204232_sharp_apply, map_add, map_add]

private theorem mo204232_flat_add {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (x y : V ⊗[K] W) (β : Module.Dual K W) :
    flat (x + y) β = flat x β + flat y β := by
  rw [mo204232_flat_apply, mo204232_flat_apply, mo204232_flat_apply, map_add, map_add]

private theorem mo204232_sharp_zero {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (α : Module.Dual K V) :
    sharp (0 : V ⊗[K] W) α = 0 := by
  rw [mo204232_sharp_apply, map_zero, map_zero]

private theorem mo204232_flat_zero {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (β : Module.Dual K W) :
    flat (0 : V ⊗[K] W) β = 0 := by
  rw [mo204232_flat_apply, map_zero, map_zero]

private theorem mo204232_sharp_tmul {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (v : V) (w : W) (α : Module.Dual K V) :
    sharp (v ⊗ₜ[K] w) α = α v • w := by
  simp [mo204232_sharp_apply]

private theorem mo204232_flat_tmul {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (v : V) (w : W) (β : Module.Dual K W) :
    flat (v ⊗ₜ[K] w) β = β w • v := by
  simp [mo204232_flat_apply]

private theorem mo204232_tensor_eq_of_sharp_eq
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {x y : V ⊗[K] W}
    (h : ∀ α : Module.Dual K V, sharp x α = sharp y α) : x = y := by
  classical
  let bV : Module.Basis (Module.Basis.ofVectorSpaceIndex K V) K V :=
    Module.Basis.ofVectorSpace K V
  let bW : Module.Basis (Module.Basis.ofVectorSpaceIndex K W) K W :=
    Module.Basis.ofVectorSpace K W
  let b : Module.Basis
      (Module.Basis.ofVectorSpaceIndex K V × Module.Basis.ofVectorSpaceIndex K W) K
      (V ⊗[K] W) := bV.tensorProduct bW
  let C : Module.Dual K V → Module.Dual K W → (V ⊗[K] W) →ₗ[K] K :=
    fun α β => (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map α β)
  have hC (α : Module.Dual K V) (β : Module.Dual K W) (z : V ⊗[K] W) :
      C α β z = β (sharp z α) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [mo204232_sharp_zero]
    | tmul v w => simp [C, mo204232_sharp_tmul]
    | add z t hz ht => simp [map_add, hz, ht, mo204232_sharp_add]
  apply b.repr.injective
  ext ⟨i, j⟩
  let D : (V ⊗[K] W) →ₗ[K] K := C (bV.coord i) (bW.coord j)
  have hD : D = b.coord (i, j) := by
    apply b.ext
    rintro ⟨i', j'⟩
    have hb : b (i', j') = bV i' ⊗ₜ[K] bW j' := by
      simp [b, Module.Basis.tensorProduct_apply]
    have hR : b.coord (i, j) (b (i', j')) = if (i' = i ∧ j' = j) then 1 else 0 := by
      simp [Module.Basis.coord_apply, Finsupp.single_apply, Prod.ext_iff]
    have hL : D (b (i', j')) = if (i' = i ∧ j' = j) then 1 else 0 := by
      rw [hb]
      simp only [D, C, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
    rw [hL, hR]
  change b.repr x (i, j) = b.repr y (i, j)
  calc
    b.repr x (i, j) = D x := by
      change b.coord (i, j) x = D x
      rw [hD]
    _ = bW.coord j (sharp x (bV.coord i)) := hC _ _ _
    _ = bW.coord j (sharp y (bV.coord i)) := by rw [h]
    _ = D y := (hC _ _ _).symm
    _ = b.repr y (i, j) := by
      change D y = b.coord (i, j) y
      rw [hD]

private theorem mo204232_dual_separates
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (v : V) (h : ∀ φ : Module.Dual K V, φ v = 0) : v = 0 := by
  classical
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex K V) K V :=
    Module.Basis.ofVectorSpace K V
  apply b.repr.injective
  ext i
  simpa using h (b.coord i)

private theorem mo204232_dual_separates_eq
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (v w : V) (h : ∀ φ : Module.Dual K V, φ v = φ w) : v = w := by
  have h' : ∀ φ : Module.Dual K V, φ (v - w) = 0 := by
    intro φ
    rw [map_sub, h φ, sub_self]
  exact sub_eq_zero.mp (mo204232_dual_separates (v - w) h')

private theorem mo204232_flat_sharp
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W)
    (α : Module.Dual K V) (β : Module.Dual K W) :
    α (flat c β) = β (sharp c α) := by
  induction c using TensorProduct.induction_on with
  | zero => simp [mo204232_flat_zero, mo204232_sharp_zero]
  | tmul v w => simp [mo204232_flat_tmul, mo204232_sharp_tmul, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, mo204232_flat_add, mo204232_sharp_add]

private theorem mo204232_flat_list
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (l : List (V × W)) (β : Module.Dual K W) :
    flat ((l.map fun p : V × W => p.1 ⊗ₜ[K] p.2).sum) β =
      (l.map fun p : V × W => β p.2 • p.1).sum := by
  induction l with
  | nil => simp [mo204232_flat_zero]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mo204232_flat_add, ih, mo204232_flat_tmul]

private theorem mo204232_sharp_list
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (l : List (V × W)) (α : Module.Dual K V) :
    sharp ((l.map fun p : V × W => p.1 ⊗ₜ[K] p.2).sum) α =
      (l.map fun p : V × W => α p.1 • p.2).sum := by
  induction l with
  | nil => simp [mo204232_sharp_zero]
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mo204232_sharp_add, ih, mo204232_sharp_tmul]

private theorem mo204232_finite_ranges
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) :
    Nonempty (FiniteDimensional K (LinearMap.range (flat c))) ∧
      Nonempty (FiniteDimensional K (LinearMap.range (sharp c))) := by
  classical
  have repr : ∀ x : V ⊗[K] W,
      ∃ l : List (V × W), x = (l.map fun p : V × W => p.1 ⊗ₜ[K] p.2).sum := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨[], by simp⟩
    | tmul v w => exact ⟨[(v, w)], by simp⟩
    | add x y hx hy =>
      obtain ⟨l, hl⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨l ++ m, by simp [hl, hm]⟩
  obtain ⟨l, hl⟩ := repr c
  let sV : Finset V := (l.map Prod.fst).toFinset
  let sW : Finset W := (l.map Prod.snd).toFinset
  let SV : Submodule K V := Submodule.span K (sV : Set V)
  let SW : Submodule K W := Submodule.span K (sW : Set W)
  have hmemV (v : V) (hv : v ∈ l.map Prod.fst) : v ∈ SV := by
    apply Submodule.subset_span
    simpa [sV] using hv
  have hmemW (w : W) (hw : w ∈ l.map Prod.snd) : w ∈ SW := by
    apply Submodule.subset_span
    simpa [sW] using hw
  have hflat : LinearMap.range (flat c) ≤ SV := by
    rintro v ⟨β, rfl⟩
    rw [hl, mo204232_flat_list]
    apply list_sum_mem
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    apply SV.smul_mem
    apply hmemV
    exact List.mem_map_of_mem hp
  have hsharp : LinearMap.range (sharp c) ≤ SW := by
    rintro w ⟨α, rfl⟩
    rw [hl, mo204232_sharp_list]
    apply list_sum_mem
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    apply SW.smul_mem
    apply hmemW
    exact List.mem_map_of_mem hp
  have : FiniteDimensional K SV :=
    FiniteDimensional.span_of_finite K (Finset.finite_toSet sV)
  have : FiniteDimensional K SW :=
    FiniteDimensional.span_of_finite K (Finset.finite_toSet sW)
  constructor
  · exact ⟨FiniteDimensional.of_injective (Submodule.inclusion hflat)
      (Submodule.inclusion_injective hflat)⟩
  · exact ⟨FiniteDimensional.of_injective (Submodule.inclusion hsharp)
      (Submodule.inclusion_injective hsharp)⟩

private noncomputable def mo204232_extend_functional
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) (φ : Module.Dual K A) : Module.Dual K V := by
  classical
  let C : Submodule K V := Classical.choose (Submodule.exists_isCompl A)
  let hC : IsCompl A C := Classical.choose_spec (Submodule.exists_isCompl A)
  exact φ.comp (Submodule.linearProjOfIsCompl A C hC)

private theorem mo204232_extend_functional_apply
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) (φ : Module.Dual K A) (a : A) :
    mo204232_extend_functional A φ a.1 = φ a := by
  classical
  let C : Submodule K V := Classical.choose (Submodule.exists_isCompl A)
  let hC : IsCompl A C := Classical.choose_spec (Submodule.exists_isCompl A)
  change φ (Submodule.linearProjOfIsCompl A C hC a.1) = φ a
  congr 1
  exact Submodule.linearProjOfIsCompl_apply_left hC a

private noncomputable def mo204232_pairing
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) :
    LinearMap.range (sharp c) →ₗ[K] LinearMap.range (flat c) →ₗ[K] K where
  toFun b := (Classical.choose b.2).comp (LinearMap.range (flat c)).subtype
  map_add' b₁ b₂ := by
    ext a
    obtain ⟨β, hβ⟩ := a.2
    change Classical.choose (b₁ + b₂).2 a.1 =
      Classical.choose b₁.2 a.1 + Classical.choose b₂.2 a.1
    rw [← hβ, mo204232_flat_sharp, mo204232_flat_sharp,
      mo204232_flat_sharp]
    have h₁ := Classical.choose_spec b₁.2
    have h₂ := Classical.choose_spec b₂.2
    have h₃ := Classical.choose_spec (b₁ + b₂).2
    change sharp c (Classical.choose (b₁ + b₂).2) = b₁.1 + b₂.1 at h₃
    change sharp c (Classical.choose b₁.2) = b₁.1 at h₁
    change sharp c (Classical.choose b₂.2) = b₂.1 at h₂
    rw [h₁, h₂, h₃]
    simp
  map_smul' r b := by
    ext a
    obtain ⟨β, hβ⟩ := a.2
    change Classical.choose (r • b).2 a.1 = r • Classical.choose b.2 a.1
    rw [← hβ, mo204232_flat_sharp, mo204232_flat_sharp]
    have h₁ := Classical.choose_spec b.2
    have h₂ := Classical.choose_spec (r • b).2
    change sharp c (Classical.choose b.2) = b.1 at h₁
    change sharp c (Classical.choose (r • b).2) = r • b.1 at h₂
    rw [h₁, h₂]
    simp

private theorem mo204232_pairing_eq
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W)
    (b : LinearMap.range (sharp c)) (α : Module.Dual K V)
    (hα : sharp c α = b.1) (a : LinearMap.range (flat c)) :
    mo204232_pairing c b a = α a.1 := by
  obtain ⟨β, hβ⟩ := a.2
  change Classical.choose b.2 a.1 = α a.1
  rw [← hβ, mo204232_flat_sharp, mo204232_flat_sharp]
  have h := Classical.choose_spec b.2
  change sharp c (Classical.choose b.2) = b.1 at h
  rw [h, hα]

private theorem mo204232_pairing_bijective
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) :
    Function.Bijective (mo204232_pairing c) ∧
      Function.Bijective (mo204232_pairing c).flip := by
  let A := LinearMap.range (flat c)
  let B := LinearMap.range (sharp c)
  have hinj : Function.Injective (mo204232_pairing c) := by
    intro b₁ b₂ hab
    apply Subtype.ext
    refine mo204232_dual_separates_eq (K := K) _ _ ?_
    intro β
    have key : ∀ b : B, β b.1 = mo204232_pairing c b ⟨flat c β, ⟨β, rfl⟩⟩ := by
      intro b
      have ha := mo204232_pairing_eq c b (Classical.choose b.2)
        (Classical.choose_spec b.2) ⟨flat c β, ⟨β, rfl⟩⟩
      have hs : sharp c (Classical.choose b.2) = b.1 := Classical.choose_spec b.2
      rw [ha]
      change β b.1 = Classical.choose b.2 (flat c β)
      rw [mo204232_flat_sharp, hs]
    have h₁ := key b₁
    have h₂ := key b₂
    rw [h₁, h₂]
    change (mo204232_pairing c b₁) ⟨flat c β, ⟨β, rfl⟩⟩ =
      (mo204232_pairing c b₂) ⟨flat c β, ⟨β, rfl⟩⟩
    rw [hab]
  have hsurj : Function.Surjective (mo204232_pairing c) := by
    intro φ
    let α : Module.Dual K V := mo204232_extend_functional A φ
    let b : B := ⟨sharp c α, ⟨α, rfl⟩⟩
    refine ⟨b, ?_⟩
    ext a
    change mo204232_pairing c b a = φ a
    rw [mo204232_pairing_eq c b α rfl a]
    exact mo204232_extend_functional_apply A φ a
  have hinjflip : Function.Injective (mo204232_pairing c).flip := by
    intro a₁ a₂ haa
    apply Subtype.ext
    refine mo204232_dual_separates_eq (K := K) _ _ ?_
    intro α
    let b : B := ⟨sharp c α, ⟨α, rfl⟩⟩
    have h₁ := mo204232_pairing_eq c b α rfl a₁
    have h₂ := mo204232_pairing_eq c b α rfl a₂
    change α a₁.1 = α a₂.1
    rw [← h₁, ← h₂]
    have he := LinearMap.congr_fun haa b
    exact he
  have hsurjflip : Function.Surjective (mo204232_pairing c).flip := by
    intro ψ
    let β : Module.Dual K W := mo204232_extend_functional B ψ
    let a : A := ⟨flat c β, ⟨β, rfl⟩⟩
    refine ⟨a, ?_⟩
    ext b
    change (mo204232_pairing c).flip a b = ψ b
    change mo204232_pairing c b a = ψ b
    rw [mo204232_pairing_eq c b (Classical.choose b.2)
      (Classical.choose_spec b.2) a]
    change Classical.choose b.2 (flat c β) = ψ b
    rw [mo204232_flat_sharp]
    have hb := Classical.choose_spec b.2
    change sharp c (Classical.choose b.2) = b.1 at hb
    rw [hb]
    exact mo204232_extend_functional_apply B ψ b
  exact ⟨⟨hinj, hsurj⟩, ⟨hinjflip, hsurjflip⟩⟩

private theorem mo204232_sharp_map_subtype
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W)
    (x : LinearMap.range (flat c) ⊗[K] LinearMap.range (sharp c))
    (α : Module.Dual K V) :
    sharp (TensorProduct.map (LinearMap.range (flat c)).subtype
      (LinearMap.range (sharp c)).subtype x) α =
      (LinearMap.range (sharp c)).subtype
        (TensorProduct.lid K (LinearMap.range (sharp c))
          (TensorProduct.map (α.comp (LinearMap.range (flat c)).subtype)
            LinearMap.id x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [mo204232_sharp_zero]
  | tmul a b => simp [mo204232_sharp_tmul]
  | add x y hx hy =>
    rw [map_add, mo204232_sharp_add, hx, hy]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_204232.main := by
  intro K V W _ _ _ _ _ c
  classical
  let A := LinearMap.range (flat c)
  let B := LinearMap.range (sharp c)
  let ε : B →ₗ[K] A →ₗ[K] K := mo204232_pairing c
  have hε : Function.Bijective ε := (mo204232_pairing_bijective c).1
  have hflip : Function.Bijective ε.flip := (mo204232_pairing_bijective c).2
  have hA : Nonempty (FiniteDimensional K A) := (mo204232_finite_ranges c).1
  let _ : FiniteDimensional K A := Classical.choice hA
  let a : Module.Basis (Fin (Module.finrank K A)) K A := Module.finBasis K A
  let e : B ≃ₗ[K] Module.Dual K A := LinearEquiv.ofBijective ε hε
  let b : Fin (Module.finrank K A) → B := fun i => e.symm (a.coord i)
  let c' : A ⊗[K] B := ∑ i, a i ⊗ₜ[K] b i
  have hz₁ (x : A) :
      TensorProduct.rid K A (TensorProduct.map LinearMap.id (ε.flip x) c') = x := by
    have hx := a.sum_repr x
    simpa [c', b, e, LinearMap.flip_apply] using hx
  have hz₂ (y : B) :
      TensorProduct.lid K B (TensorProduct.map (ε y) LinearMap.id c') = y := by
    apply e.injective
    apply a.ext
    intro j
    simp [c', b, e, LinearMap.flip_apply, a.coord_apply]
  have hfactor : TensorProduct.map A.subtype B.subtype c' = c := by
    apply mo204232_tensor_eq_of_sharp_eq
    intro α
    let y : B := ⟨sharp c α, ⟨α, rfl⟩⟩
    have hy : ε y = α.comp A.subtype := by
      ext x
      exact mo204232_pairing_eq c y α rfl x
    change sharp (TensorProduct.map A.subtype B.subtype c') α = sharp c α
    rw [mo204232_sharp_map_subtype c c' α]
    change B.subtype (TensorProduct.lid K B
      (TensorProduct.map (α.comp A.subtype) LinearMap.id c')) = sharp c α
    rw [← hy, hz₂]
    rfl
  refine ⟨c', ε, hfactor, hz₁, hz₂, hε, hflip⟩
