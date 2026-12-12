import OMAStatements.S_mo_337937

open scoped TensorProduct

namespace OMA.S_mo_337937

private theorem irreducible_of_orbitTest {ι M : Type} [AddCommGroup M] [Module ℝ M]
    {f : ι → M ≃ₗ[ℝ] M} (h : OrbitTest f) : IrreducibleFamily f := by
  intro U hU
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  obtain ⟨x, hx, hxU⟩ := (U.ne_bot_iff).mp hbot
  obtain ⟨ℓ, hℓ, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr htop) inferInstance
  obtain ⟨i, hi⟩ := h x hxU ℓ hℓ
  have : ℓ (f i x) ∈ U.map ℓ := Submodule.mem_map_of_mem (hU i x hx)
  rw [hzero] at this
  exact hi (by simpa using this)

private theorem orbitTest_of_group {G M : Type} [Group G] [AddCommGroup M] [Module ℝ M]
    {f : G →* M ≃ₗ[ℝ] M} (h : IrreducibleFamily f) : OrbitTest f := by
  intro x hx ℓ hℓ
  by_contra! noWitness
  let U := Submodule.span ℝ (Set.range fun g => f g x)
  have hxU : x ∈ U := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hU : ∀ g y, y ∈ U → f g y ∈ U := by
    intro g y hy
    have hinv : U ≤ U.comap (f g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change f g (f a x) ∈ U
      apply Submodule.subset_span
      exact ⟨g * a, by simp [map_mul]⟩
    exact hinv hy
  have hker : U ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact noWitness g
  rcases h U hU with hbot | htop
  · exact hx (by simpa [hbot] using hxU)
  · apply hℓ
    exact LinearMap.ker_eq_top.mp (top_unique (htop ▸ hker))

private def actionEnd {n : ℕ} {d : Fin 4 → ℕ} (p : Actions n d) : Endomorphisms n d :=
  (p.1.toLinearMap, fun j => (p.2 j).toLinearMap)

private theorem restrict_orbitTest {ι κ M : Type} [AddCommGroup M] [Module ℝ M]
    {f : ι → M ≃ₗ[ℝ] M} {g : κ → M ≃ₗ[ℝ] M} {E : Type} [AddCommGroup E] [Module ℝ E]
    {a : ι → E} {b : κ → E} (L : E →ₗ[ℝ] Module.End ℝ M)
    (hf : ∀ i, L (a i) = (f i).toLinearMap) (hg : ∀ i, L (b i) = (g i).toLinearMap)
    (hs : Submodule.span ℝ (Set.range a) = Submodule.span ℝ (Set.range b))
    (h : OrbitTest f) : OrbitTest g := by
  intro x hx ℓ hℓ
  by_contra! noWitness
  let eval : E →ₗ[ℝ] ℝ :=
    { toFun := fun z => ℓ (L z x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hker : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ℓ ((L (b i)) x) = 0
    rw [hg]
    exact noWitness i
  obtain ⟨i, hi⟩ := h x hx ℓ hℓ
  have hz := hker (hs ▸ Submodule.subset_span (Set.mem_range_self i))
  change ℓ ((L (a i)) x) = 0 at hz
  rw [hf] at hz
  exact hi hz

private theorem finite_test_of_realizes {n : ℕ} {d : Fin 4 → ℕ}
    {self : Bool} (h : Realizes n d self) : MatrixTest n d self := by
  classical
  obtain ⟨G, _, ρ, hn, hd0, hd, σ, e, _, hp, hc, hρ, hσ, hu⟩ := h
  let a : G → Endomorphisms n d := fun g => actionEnd (ρ g, fun j => σ j g)
  obtain ⟨b, hb, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range a)
  choose g hg using hb
  have hs' : Submodule.span ℝ (Set.range a) =
      Submodule.span ℝ (Set.range fun i => a (g i)) := by simpa only [hg] using hs.symm
  refine ⟨hn, hd0, hd, e, _, fun i => (ρ (g i), fun j => σ j (g i)),
    Submodule.finrank_le _, hp, fun i => hc (g i), ?_, ?_, ?_⟩
  · exact restrict_orbitTest (LinearMap.fst ℝ _ _) (fun _ => rfl)
      (fun _ => rfl) hs' (orbitTest_of_group hρ)
  · intro j
    exact restrict_orbitTest ((LinearMap.proj j).comp (LinearMap.snd ℝ _ _))
      (fun _ => rfl) (fun _ => rfl) hs' (orbitTest_of_group (hσ j))
  · intro hself
    obtain ⟨u, hu⟩ := hu hself
    exact ⟨u, fun i => hu (g i)⟩

private def tensorAction {n : ℕ} (d : Fin 4 → ℕ) (e : Splitting n d) :
    Actions n d →* (Blocks d ≃ₗ[ℝ] Blocks d) where
  toFun p := e.symm.trans ((TensorProduct.congr p.1 p.1).trans e)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change e ((TensorProduct.congr (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _)) (e.symm x)) = x
    simp
  map_mul' p q := by
    ext x j i
    simp [TensorProduct.congr_mul]

private def blockAction (n : ℕ) (d : Fin 4 → ℕ) :
    Actions n d →* (Blocks d ≃ₗ[ℝ] Blocks d) where
  toFun p := LinearEquiv.piCongrRight p.2
  map_one' := by ext x j i; rfl
  map_mul' p q := by ext x j i; rfl

private def firstBlock (n : ℕ) (d : Fin 4 → ℕ) :
    Actions n d →* (Coordinates (d 0) ≃ₗ[ℝ] Coordinates (d 0)) where
  toFun p := p.2 0
  map_one' := rfl
  map_mul' _ _ := rfl

private def compatibleGroup {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d) :
    Subgroup (Actions n d) :=
  (firstBlock n d).ker ⊓ (tensorAction d e).eqLocus (blockAction n d)

private theorem mem_compatibleGroup {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d)
    (p : Actions n d) : p ∈ compatibleGroup e ↔ Compatible e p := by
  change (p.2 0 = 1 ∧ tensorAction d e p = blockAction n d p) ↔ Compatible e p
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hp t j
    have heq := congrArg (fun f : Blocks d ≃ₗ[ℝ] Blocks d => f (e t) j) hp
    change e (TensorProduct.congr p.1 p.1 (e.symm (e t))) j = p.2 j (e t j) at heq
    rwa [e.symm_apply_apply] at heq
  · intro hp
    apply LinearEquiv.ext
    intro x
    funext j
    simpa [tensorAction, blockAction] using hp (e.symm x) j

private theorem faithful_compatible {n : ℕ} {d : Fin 4 → ℕ} {e : Splitting n d}
    {p q : Actions n d} (hp : Compatible e p) (hq : Compatible e q)
    (h : p.1 = q.1) : p = q := by
  classical
  apply Prod.ext h
  funext j
  apply LinearEquiv.ext
  intro x
  let y : Blocks d := Pi.single j x
  have heq := (hp.2 (e.symm y) j).symm.trans (by simpa only [h] using hq.2 (e.symm y) j)
  simpa [y] using heq

private def conjugateFirst {n : ℕ} {d : Fin 4 → ℕ}
    (u : Coordinates n ≃ₗ[ℝ] Coordinates (d 1)) :
    Actions n d →* (Coordinates (d 1) ≃ₗ[ℝ] Coordinates (d 1)) where
  toFun p := u.symm.trans (p.1.trans u)
  map_one' := by ext x i; change u (u.symm x) i = x i; simp
  map_mul' p q := by
    ext x i
    change u (p.1 (q.1 (u.symm x))) i = u (p.1 (u.symm (u (q.1 (u.symm x))))) i
    rw [u.symm_apply_apply]

private def secondBlock (n : ℕ) (d : Fin 4 → ℕ) :
    Actions n d →* (Coordinates (d 1) ≃ₗ[ℝ] Coordinates (d 1)) where
  toFun p := p.2 1
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem mem_intertwinerGroup {n : ℕ} {d : Fin 4 → ℕ}
    (u : Coordinates n ≃ₗ[ℝ] Coordinates (d 1)) (p : Actions n d) :
    p ∈ (conjugateFirst u).eqLocus (secondBlock n d) ↔ Intertwines u p := by
  change conjugateFirst u p = secondBlock n d p ↔ Intertwines u p
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h (u x)
    change u (p.1 (u.symm (u x))) = p.2 1 (u x) at hx
    simpa only [u.symm_apply_apply] using hx
  · intro h
    ext x i
    have hx := h (u.symm x)
    rw [u.apply_symm_apply] at hx
    exact congrFun hx i

private theorem realizes_of_finite_test {n : ℕ} {d : Fin 4 → ℕ}
    {self : Bool} (h : MatrixTest n d self) : Realizes n d self := by
  obtain ⟨hn, hd0, hd, e, k, p, _, hp, hc, ht, hblocks, hu⟩ := h
  let G := Subgroup.closure (Set.range p)
  have hG : G ≤ compatibleGroup e := by
    change Subgroup.closure (Set.range p) ≤ compatibleGroup e
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_compatibleGroup e _).mpr (hc i)
  let ρ : G →* Coordinates n ≃ₗ[ℝ] Coordinates n :=
    { toFun := fun g => g.val.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let σ (j : Fin 4) : G →* Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j) :=
    { toFun := fun g => g.val.2 j, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hcompat (g : G) : Compatible e g.val := (mem_compatibleGroup e _).mp (hG g.property)
  refine ⟨G, inferInstance, ρ, hn, hd0, hd, σ, e, ?_, hp, hcompat, ?_, ?_, ?_⟩
  · exact fun g g' he => Subtype.ext (faithful_compatible (hcompat g) (hcompat g') he)
  · apply irreducible_of_orbitTest
    intro x hx ℓ hℓ
    obtain ⟨i, hi⟩ := ht x hx ℓ hℓ
    exact ⟨⟨p i, Subgroup.subset_closure (Set.mem_range_self i)⟩, hi⟩
  · intro j
    apply irreducible_of_orbitTest
    intro x hx ℓ hℓ
    obtain ⟨i, hi⟩ := hblocks j x hx ℓ hℓ
    exact ⟨⟨p i, Subgroup.subset_closure (Set.mem_range_self i)⟩, hi⟩

  · intro hself
    obtain ⟨u, hu⟩ := hu hself
    have hsub : G ≤ (conjugateFirst u).eqLocus (secondBlock n d) := by
      change Subgroup.closure (Set.range p) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (mem_intertwinerGroup u _).mpr (hu i)
    exact ⟨u, fun g => (mem_intertwinerGroup u _).mp (hsub g.property)⟩

private theorem no_one_dimensional (d : Fin 4 → ℕ) (self : Bool) :
    ¬ Realizes 1 d self := by
  rintro ⟨G, _, ρ, _, _, hd, σ, e, _⟩
  have hr := LinearEquiv.finrank_eq e
  have hdim : (1 : ℕ) = ∑ j, d j := by
    simpa [TensorSquare, Blocks, Coordinates, Module.finrank_tensorProduct,
      Module.finrank_pi_fintype] using hr
  rw [Fin.sum_univ_four] at hdim
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  omega

end OMA.S_mo_337937

namespace OMA.S_mo_337937

private def diagonalCycle : Coordinates 2 ≃ₗ[ℝ] Coordinates 2 where
  toFun x := ![x 1 - x 0, -x 0]
  invFun x := ![-x 1, x 0 - x 1]
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext i; fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

@[simp] private theorem tetraCycle_apply (x : Coordinates 3) :
    tetraCycle x = ![x 1, x 2, x 0] := rfl

@[simp] private theorem tetraFlip_apply (x : Coordinates 3) :
    tetraFlip x = ![x 0, -x 1, -x 2] := rfl

@[simp] private theorem diagonalCycle_apply (x : Coordinates 2) :
    diagonalCycle x = ![x 1 - x 0, -x 0] := rfl

@[simp] private theorem coordinate_one_apply {n : ℕ} (x : Coordinates n) :
    (1 : Coordinates n ≃ₗ[ℝ] Coordinates n) x = x := rfl

private def cycleBlocks (j : Fin 4) : Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j) :=
  Fin.cons (α := fun j => Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j)) 1
    (Fin.cons tetraCycle (Fin.cons diagonalCycle (Fin.cons tetraCycle (fun i => i.elim0)))) j

private def flipBlocks (j : Fin 4) : Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j) :=
  Fin.cons (α := fun j => Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j)) 1
    (Fin.cons tetraFlip (Fin.cons 1 (Fin.cons tetraFlip (fun i => i.elim0)))) j

@[simp] private theorem cycleBlocks_0 : cycleBlocks 0 = 1 := rfl
@[simp] private theorem cycleBlocks_1 : cycleBlocks 1 = tetraCycle := rfl
@[simp] private theorem cycleBlocks_2 : cycleBlocks 2 = diagonalCycle := rfl
@[simp] private theorem cycleBlocks_3 : cycleBlocks 3 = tetraCycle := rfl
@[simp] private theorem flipBlocks_0 : flipBlocks 0 = 1 := rfl
@[simp] private theorem flipBlocks_1 : flipBlocks 1 = tetraFlip := rfl
@[simp] private theorem flipBlocks_2 : flipBlocks 2 = 1 := rfl
@[simp] private theorem flipBlocks_3 : flipBlocks 3 = tetraFlip := rfl

private theorem cycleBlocks_apply_0 (x : Coordinates (tetraDims 0)) :
    cycleBlocks 0 x = x := rfl

private theorem cycleBlocks_apply_1 (x : Coordinates (tetraDims 1)) :
    cycleBlocks 1 x = (let y : Coordinates 3 := x; ![y 1, y 2, y 0]) := rfl

private theorem cycleBlocks_apply_2 (x : Coordinates (tetraDims 2)) :
    cycleBlocks 2 x = (let y : Coordinates 2 := x; ![y 1 - y 0, -y 0]) := rfl

private theorem cycleBlocks_apply_3 (x : Coordinates (tetraDims 3)) :
    cycleBlocks 3 x = (let y : Coordinates 3 := x; ![y 1, y 2, y 0]) := rfl

private theorem flipBlocks_apply_0 (x : Coordinates (tetraDims 0)) :
    flipBlocks 0 x = x := rfl

private theorem flipBlocks_apply_1 (x : Coordinates (tetraDims 1)) :
    flipBlocks 1 x = (let y : Coordinates 3 := x; ![y 0, -y 1, -y 2]) := rfl

private theorem flipBlocks_apply_2 (x : Coordinates (tetraDims 2)) :
    flipBlocks 2 x = x := rfl

private theorem flipBlocks_apply_3 (x : Coordinates (tetraDims 3)) :
    flipBlocks 3 x = (let y : Coordinates 3 := x; ![y 0, -y 1, -y 2]) := rfl

private abbrev TensorEntries := (Fin 3 × Fin 3) → ℝ

private noncomputable def tensorEntries : TensorSquare 3 ≃ₗ[ℝ] TensorEntries :=
  ((Pi.basisFun ℝ (Fin 3)).tensorProduct (Pi.basisFun ℝ (Fin 3))).repr.trans
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3 × Fin 3))

private theorem tensorEntries_tmul (x y : Coordinates 3) (i j : Fin 3) :
    tensorEntries (x ⊗ₜ[ℝ] y) (i, j) = x i * y j := by
  simp [tensorEntries, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

private def splitEntries (m : TensorEntries) : Blocks tetraDims :=
  Fin.cons (α := fun j => Coordinates (tetraDims j))
    (fun _ => m (0,0) + m (1,1) + m (2,2))
    (Fin.cons ![m (1,2) + m (2,1), m (2,0) + m (0,2), m (0,1) + m (1,0)]
      (Fin.cons ![m (0,0) - m (2,2), m (1,1) - m (2,2)]
        (Fin.cons ![m (1,2) - m (2,1), m (2,0) - m (0,2), m (0,1) - m (1,0)] (fun i => i.elim0))))

@[simp] private theorem splitEntries_0 (m : TensorEntries) :
    splitEntries m 0 = fun _ => m (0,0) + m (1,1) + m (2,2) := rfl

@[simp] private theorem splitEntries_1 (m : TensorEntries) :
    splitEntries m 1 = ![m (1,2) + m (2,1), m (2,0) + m (0,2), m (0,1) + m (1,0)] := rfl

@[simp] private theorem splitEntries_2 (m : TensorEntries) :
    splitEntries m 2 = ![m (0,0) - m (2,2), m (1,1) - m (2,2)] := rfl

@[simp] private theorem splitEntries_3 (m : TensorEntries) :
    splitEntries m 3 = ![m (1,2) - m (2,1), m (2,0) - m (0,2), m (0,1) - m (1,0)] := rfl

private noncomputable def joinEntries (x : Blocks tetraDims) : TensorEntries :=
  let trace := (show Coordinates 1 from x 0) 0
  let a : Coordinates 3 := x 1
  let b : Coordinates 2 := x 2
  let c : Coordinates 3 := x 3
  let z := (trace - b 0 - b 1) / 3
  fun ij =>
    (![ ![z + b 0, (a 2 + c 2) / 2, (a 1 - c 1) / 2],
        ![(a 2 - c 2) / 2, z + b 1, (a 0 + c 0) / 2],
        ![(a 1 + c 1) / 2, (a 0 - c 0) / 2, z] ] : Fin 3 → Fin 3 → ℝ) ij.1 ij.2

private noncomputable def splitEntryEquiv : TensorEntries ≃ₗ[ℝ] Blocks tetraDims where
  toFun := splitEntries
  invFun := joinEntries
  left_inv m := by
    funext ij
    obtain ⟨i, j⟩ := ij
    fin_cases i <;> fin_cases j <;> simp [joinEntries, Matrix.vecHead, Matrix.vecTail] <;> ring
  right_inv x := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [joinEntries, Matrix.vecHead, Matrix.vecTail] <;> ring
  map_add' x y := by
    funext j i
    change splitEntries (x + y) j i = splitEntries x j i + splitEntries y j i
    fin_cases j <;> fin_cases i <;> simp <;> ring
  map_smul' r x := by
    funext j i
    change splitEntries (r • x) j i = r * splitEntries x j i
    fin_cases j <;> fin_cases i <;> simp <;> ring

private noncomputable def tetraSplit : Splitting 3 tetraDims :=
  tensorEntries.trans splitEntryEquiv

private theorem tetraParity : HasParity tetraSplit := by
  intro t j
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    by_cases h : j = 3
    · subst j
      rw [if_pos rfl]
      funext i
      change tetraSplit _ 3 i = -(tetraSplit _ 3 i)
      fin_cases i <;> simp [tetraSplit, splitEntryEquiv, tensorEntries_tmul] <;> ring
    · rw [if_neg h]
      funext i
      fin_cases j
      all_goals
        first
        | exact (h rfl).elim
        | fin_cases i <;> simp [tetraSplit, splitEntryEquiv, tensorEntries_tmul] <;> ring
  | add x y hx hy =>
    by_cases hj : j = 3 <;> simp [hj, map_add, hx, hy, add_comm]

private theorem compatible_cycle : Compatible tetraSplit (tetraCycle, cycleBlocks) := by
  refine ⟨rfl, ?_⟩
  intro t j
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    let t := TensorProduct.congr tetraCycle tetraCycle (x ⊗ₜ[ℝ] y)
    let s := x ⊗ₜ[ℝ] y
    change tetraSplit t j = cycleBlocks j (tetraSplit s j)
    fin_cases j
    case' «0» =>
      change tetraSplit t 0 = cycleBlocks 0 (tetraSplit s 0)
      rw [cycleBlocks_apply_0]
    case' «1» =>
      change tetraSplit t 1 = cycleBlocks 1 (tetraSplit s 1)
      rw [cycleBlocks_apply_1]
    case' «2» =>
      change tetraSplit t 2 = cycleBlocks 2 (tetraSplit s 2)
      rw [cycleBlocks_apply_2]
    case' «3» =>
      change tetraSplit t 3 = cycleBlocks 3 (tetraSplit s 3)
      rw [cycleBlocks_apply_3]
    all_goals
      funext i
      fin_cases i <;> simp [t, s, tetraSplit, splitEntryEquiv, tensorEntries_tmul] <;> ring
  | add x y hx hy =>
    simp [map_add, hx, hy]

private theorem compatible_flip : Compatible tetraSplit (tetraFlip, flipBlocks) := by
  refine ⟨rfl, ?_⟩
  intro t j
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    let t := TensorProduct.congr tetraFlip tetraFlip (x ⊗ₜ[ℝ] y)
    let s := x ⊗ₜ[ℝ] y
    change tetraSplit t j = flipBlocks j (tetraSplit s j)
    fin_cases j
    case' «0» =>
      change tetraSplit t 0 = flipBlocks 0 (tetraSplit s 0)
      rw [flipBlocks_apply_0]
    case' «1» =>
      change tetraSplit t 1 = flipBlocks 1 (tetraSplit s 1)
      rw [flipBlocks_apply_1]
    case' «2» =>
      change tetraSplit t 2 = flipBlocks 2 (tetraSplit s 2)
      rw [flipBlocks_apply_2]
    case' «3» =>
      change tetraSplit t 3 = flipBlocks 3 (tetraSplit s 3)
      rw [flipBlocks_apply_3]
    all_goals
      funext i
      fin_cases i <;> simp [t, s, tetraSplit, splitEntryEquiv, tensorEntries_tmul] <;> ring
  | add x y hx hy =>
    simp [map_add, hx, hy]

private theorem tetra_invariant (U : Submodule ℝ (Coordinates 3))
    (hc : ∀ x ∈ U, tetraCycle x ∈ U) (hf : ∀ x ∈ U, tetraFlip x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hn⟩ := U.ne_bot_iff.mp hb
  have hcoord : ∃ y ∈ U, y 0 ≠ 0 := by
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · refine ⟨tetraCycle (tetraCycle x), hc _ (hc _ hx), ?_⟩
        change x 2 ≠ 0
        intro h2
        apply hn
        ext i
        fin_cases i <;> assumption
      · exact ⟨tetraCycle x, hc _ hx, h1⟩
    · exact ⟨x, hx, h0⟩
  obtain ⟨y, hy, hy0⟩ := hcoord
  have hv := U.smul_mem (1 / (2 * y 0)) (U.add_mem hy (hf y hy))
  have e0 : (![1, 0, 0] : Coordinates 3) ∈ U := by
    convert hv using 1
    funext i
    fin_cases i <;> simp [tetraFlip, Matrix.vecHead, Matrix.vecTail] <;> field_simp [hy0] <;> ring
  have e2 : (![0, 0, 1] : Coordinates 3) ∈ U := hc _ e0
  have e1 : (![0, 1, 0] : Coordinates 3) ∈ U := hc _ e2
  apply eq_top_iff.mpr
  intro z _
  have hz := U.add_mem (U.add_mem (U.smul_mem (z 0) e0) (U.smul_mem (z 1) e1))
    (U.smul_mem (z 2) e2)
  convert hz using 1
  funext i
  fin_cases i <;> simp

private theorem diagonal_invariant (U : Submodule ℝ (Coordinates 2))
    (hc : ∀ x ∈ U, diagonalCycle x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hn⟩ := U.ne_bot_iff.mp hb
  let y := diagonalCycle x
  let D := x 0 * y 1 - x 1 * y 0
  have hD : D ≠ 0 := by
    intro h
    change x 0 * (-x 0) - x 1 * (x 1 - x 0) = 0 at h
    have h0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    have h1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
    apply hn
    funext i
    fin_cases i
    · exact (mul_self_eq_zero.mp (by simpa [pow_two] using h0))
    · exact (mul_self_eq_zero.mp (by simpa [pow_two] using h1))
  apply eq_top_iff.mpr
  intro z _
  have hz := U.add_mem
    (U.smul_mem ((z 0 * y 1 - z 1 * y 0) / D) hx)
    (U.smul_mem ((x 0 * z 1 - x 1 * z 0) / D) (hc x hx))
  change ((z 0 * y 1 - z 1 * y 0) / D) • x +
    ((x 0 * z 1 - x 1 * z 0) / D) • y ∈ U at hz
  convert hz using 1
  funext i
  change z i = ((z 0 * y 1 - z 1 * y 0) / D) * x i + ((x 0 * z 1 - x 1 * z 0) / D) * y i
  fin_cases i <;> field_simp [hD] <;> dsimp [D] <;> ring

end OMA.S_mo_337937

namespace OMA.S_mo_337937

private theorem one_invariant (U : Submodule ℝ (Coordinates 1)) : U = ⊥ ∨ U = ⊤ := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hn⟩ := U.ne_bot_iff.mp hb
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hn
    funext i
    fin_cases i
    exact h
  apply eq_top_iff.mpr
  intro z _
  have hz := U.smul_mem (z 0 / x 0) hx
  convert hz using 1
  funext i
  fin_cases i
  exact (div_mul_cancel₀ _ hx0).symm

private theorem tetrahedral_realizes :
    RealizesOn (d := tetraDims) tetrahedralGroup.subtype true := by
  let p : Actions 3 tetraDims := (tetraCycle, cycleBlocks)
  let q : Actions 3 tetraDims := (tetraFlip, flipBlocks)
  let generators : Set (Actions 3 tetraDims) := {p, q}
  let K := Subgroup.closure generators
  have hp : p ∈ K := Subgroup.subset_closure (by simp [generators])
  have hq : q ∈ K := Subgroup.subset_closure (by simp [generators])
  have hK : K ≤ compatibleGroup tetraSplit := by
    change Subgroup.closure generators ≤ _
    rw [Subgroup.closure_le]
    intro a ha
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (mem_compatibleGroup _ _).mpr compatible_cycle
    · exact (mem_compatibleGroup _ _).mpr compatible_flip
  have hcompat (g : K) : Compatible tetraSplit g.val :=
    (mem_compatibleGroup _ _).mp (hK g.property)
  let f : Actions 3 tetraDims →* (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) :=
    { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hmap : K.map f = tetrahedralGroup := by
    change (Subgroup.closure generators).map f = _
    rw [MonoidHom.map_closure]
    simp [generators, tetrahedralGroup, f, p, q, Set.image_insert_eq]
  let proj : K →* tetrahedralGroup :=
    { toFun := fun g => ⟨f g, hmap ▸ Subgroup.mem_map_of_mem f g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hequiv : Function.Bijective proj := by
    constructor
    · intro g h heq
      apply Subtype.ext
      exact faithful_compatible (hcompat g) (hcompat h) (congrArg Subtype.val heq)
    · intro g
      have hg : g.val ∈ K.map f := hmap.symm ▸ g.property
      obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hg
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let E := MulEquiv.ofBijective proj hequiv
  let σ (j : Fin 4) : tetrahedralGroup →* Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j) :=
    ({ toFun := fun g : K => g.val.2 j
       map_one' := rfl
       map_mul' := fun _ _ => rfl } :
       K →* (Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j))).comp E.symm.toMonoidHom
  have hfst (g : tetrahedralGroup) : (E.symm g).val.1 = g.val :=
    congrArg Subtype.val (E.apply_symm_apply g)
  have hσ (g : K) (j : Fin 4) : σ j (E g) = g.val.2 j := by
    change (E.symm (E g)).val.2 j = _
    rw [E.symm_apply_apply]
  refine ⟨by decide, rfl, ?_, σ, tetraSplit, Subtype.val_injective, tetraParity, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro g
    have h := hcompat (E.symm g)
    change Compatible tetraSplit ((E.symm g).val.1, (E.symm g).val.2) at h
    change Compatible tetraSplit (g.val, fun j => (E.symm g).val.2 j)
    rwa [hfst g] at h
  · intro U hU
    exact tetra_invariant U (hU (proj ⟨p, hp⟩)) (hU (proj ⟨q, hq⟩))
  · intro j U hU
    have hc := hU (E ⟨p, hp⟩)
    have hf := hU (E ⟨q, hq⟩)
    rw [hσ] at hc hf
    fin_cases j
    · exact one_invariant U
    · exact tetra_invariant U hc hf
    · exact diagonal_invariant U hc
    · exact tetra_invariant U hc hf
  · intro _
    let u : Coordinates 3 ≃ₗ[ℝ] Coordinates (tetraDims 1) := LinearEquiv.refl ℝ _
    have hsub : K ≤ (conjugateFirst u).eqLocus (secondBlock 3 tetraDims) := by
      change Subgroup.closure generators ≤ _
      rw [Subgroup.closure_le]
      intro a ha
      simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> exact (mem_intertwinerGroup u _).mpr (fun _ => rfl)
    refine ⟨u, fun g => ?_⟩
    have h := (mem_intertwinerGroup u _).mp (hsub (E.symm g).property)
    change Intertwines u ((E.symm g).val.1, (E.symm g).val.2) at h
    change Intertwines u (g.val, fun j => (E.symm g).val.2 j)
    rwa [hfst g] at h

private def tetraVertex : Fin 4 → Coordinates 3 :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private abbrev VertexActions := (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) × alternatingGroup (Fin 4)

private def vertexActions : Subgroup VertexActions where
  carrier := {p | ∀ i, p.1 (tetraVertex i) = tetraVertex (p.2.val i)}
  one_mem' := fun _ => rfl
  mul_mem' {p q} hp hq i := by
    change p.1 (q.1 (tetraVertex i)) = tetraVertex (p.2.val (q.2.val i))
    rw [hq i, hp]
  inv_mem' {p} hp i := by
    change p.1.symm (tetraVertex i) = tetraVertex (p.2.val.symm i)
    have he := hp (p.2.val.symm i)
    rw [Equiv.apply_symm_apply] at he
    rw [← he, p.1.symm_apply_apply]

private def cycleVertices : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp)⟩

private def flipVertices : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp)⟩

private theorem vertex_values_determine
    {g h : Coordinates 3 ≃ₗ[ℝ] Coordinates 3}
    (hv : ∀ i, g (tetraVertex i) = h (tetraVertex i)) : g = h := by
  apply LinearEquiv.ext
  intro x
  have hv1 : tetraVertex 0 + tetraVertex 1 = (![ 2, 0, 0 ] : Coordinates 3) := by
    funext i
    fin_cases i
    · change (1 : ℝ) + (1) = 2
      norm_num
    · change (1 : ℝ) + (-1) = 0
      norm_num
    · change (1 : ℝ) + (-1) = 0
      norm_num
  have hv2 : tetraVertex 0 + tetraVertex 2 = (![ 0, 2, 0 ] : Coordinates 3) := by
    funext i
    fin_cases i
    · change (1 : ℝ) + (-1) = 0
      norm_num
    · change (1 : ℝ) + (1) = 2
      norm_num
    · change (1 : ℝ) + (-1) = 0
      norm_num
  have hv3 : tetraVertex 0 + tetraVertex 3 = (![ 0, 0, 2 ] : Coordinates 3) := by
    funext i
    fin_cases i
    · change (1 : ℝ) + (-1) = 0
      norm_num
    · change (1 : ℝ) + (-1) = 0
      norm_num
    · change (1 : ℝ) + (1) = 2
      norm_num
  have hx : x =
      (x 0 / 2) • (tetraVertex 0 + tetraVertex 1) +
      (x 1 / 2) • (tetraVertex 0 + tetraVertex 2) +
      (x 2 / 2) • (tetraVertex 0 + tetraVertex 3) := by
    rw [hv1, hv2, hv3]
    funext i
    fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply] <;> first | rfl | ring
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_add, map_smul, hv]

private theorem tetrahedral_card_le : Nat.card tetrahedralGroup ≤ 12 := by
  let fst : VertexActions →* (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) :=
    { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : (tetraCycle, cycleVertices) ∈ vertexActions := by
    intro i
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hf : (tetraFlip, flipVertices) ∈ vertexActions := by
    intro i
    funext j
    fin_cases i <;> fin_cases j <;> first | rfl | exact neg_neg (1 : ℝ)
  have hsub : tetrahedralGroup ≤ vertexActions.map fst := by
    rw [tetrahedralGroup, Subgroup.closure_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hc, rfl⟩
    · exact ⟨_, hf, rfl⟩
  have hperm (g : tetrahedralGroup) :
      ∃ w : alternatingGroup (Fin 4), ∀ i, g.val (tetraVertex i) = tetraVertex (w.val i) := by
    obtain ⟨p, hp, hg⟩ := Subgroup.mem_map.mp (hsub g.property)
    exact ⟨p.2, fun i => (congrArg (fun t : Coordinates 3 ≃ₗ[ℝ] Coordinates 3 =>
      t (tetraVertex i)) hg).symm.trans (hp i)⟩
  choose w hw using hperm
  have hw_inj : Function.Injective w := by
    intro g h he
    apply Subtype.ext
    exact vertex_values_determine fun i => (hw g i).trans (by rw [he, hw h i])
  calc
    Nat.card tetrahedralGroup ≤ Nat.card (alternatingGroup (Fin 4)) :=
      Nat.card_le_card_of_injective _ hw_inj
    _ = 12 := by rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

private theorem no_central_involution {G : Type} [Group G] {n : ℕ} {d : Fin 4 → ℕ}
    (ρ : G →* Coordinates n ≃ₗ[ℝ] Coordinates n) (h : RealizesOn (d := d) ρ true)
    (z : G) (hz : ∀ g : G, z * g = g * z) (hz2 : z * z = 1) : z = 1 := by
  obtain ⟨_, _, _, σ, e, hfaith, _, hcompat, hirr, _, hu⟩ := h
  let U := LinearMap.ker ((ρ z).toLinearMap - LinearMap.id)
  have mem_U (x : Coordinates n) : x ∈ U ↔ ρ z x = x := by
    simp [U, sub_eq_zero]
  have hinv (g : G) (x : Coordinates n) (hx : x ∈ U) : ρ g x ∈ U := by
    apply (mem_U _).mpr
    have hcomm : ρ z (ρ g x) = ρ g (ρ z x) := by
      have hh := DFunLike.congr_fun (congrArg ρ (hz g)) x
      simpa only [map_mul, LinearEquiv.mul_apply] using hh
    rw [hcomm, (mem_U _).mp hx]
  apply hfaith
  rw [map_one]
  apply LinearEquiv.ext
  intro x
  rcases hirr U hinv with hb | ht
  · have hneg (y : Coordinates n) : ρ z y = -y := by
      have he : ρ z (ρ z y) = y := by
        have hh := DFunLike.congr_fun (congrArg ρ hz2) y
        simpa [LinearEquiv.mul_apply] using hh
      have hy : ρ z y + y ∈ U := (mem_U _).mpr (by rw [map_add, he, add_comm])
      rw [hb, Submodule.mem_bot] at hy
      exact eq_neg_of_add_eq_zero_left hy
    have htensor (t : TensorSquare n) : TensorProduct.congr (ρ z) (ρ z) t = t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hneg, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      | add t s ht hs => simp [ht, hs]
    obtain ⟨u, hu⟩ := hu rfl
    have hfix (y : Coordinates (d 1)) : σ 1 z y = y := by
      classical
      let b : Blocks d := Pi.single 1 y
      have he := (hcompat z).2 (e.symm b) 1
      rw [htensor, e.apply_symm_apply] at he
      simpa [b] using he.symm
    apply u.injective
    exact (hu z x).trans (hfix (u x))
  · have hx : x ∈ U := ht.symm ▸ Submodule.mem_top
    exact (mem_U _).mp hx

end OMA.S_mo_337937

theorem OMA.solution : type_of% @OMA.S_mo_337937.main :=
  ⟨fun _ _ _ => ⟨OMA.S_mo_337937.finite_test_of_realizes, OMA.S_mo_337937.realizes_of_finite_test⟩,
    OMA.S_mo_337937.no_one_dimensional, OMA.S_mo_337937.tetrahedral_realizes,
    OMA.S_mo_337937.tetrahedral_card_le,
    fun _ _ _ _ _ => OMA.S_mo_337937.no_central_involution _⟩
