import OMAReductions.R_mo_155196_R1

-- The sign-cell approach and the linear-functional description of a line
-- were recorded by @yuiseki on the root board (#500718 and #505886).
namespace OMA.R_mo_155196_R1_H2_R1
open OMA.S_mo_155196 Set

theorem fiber_line (f : Plane →ᵃ[ℝ] ℝ) (hf : f ≠ 0) {x : Plane} (hx : f x = 0) :
    let L := (affineSpan ℝ ({0} : Set ℝ)).comap f
    IsLine L := by
  intro L
  have mem (y : Plane) : y ∈ L ↔ f y = 0 := by
    change f y ∈ affineSpan ℝ ({0} : Set ℝ) ↔ _
    simp
  have hn : f.linear ≠ 0 := by
    intro h
    apply hf; ext y
    have eq := f.linearMap_vsub y x
    simpa [h,hx] using eq.symm
  have eq : L=AffineSubspace.mk' x (LinearMap.ker f.linear) := by
    ext y
    rw [mem,AffineSubspace.mem_mk',LinearMap.mem_ker, f.linearMap_vsub,hx]
    simp
  refine ⟨⟨x,(mem x).mpr hx⟩,?_⟩
  rw [eq,AffineSubspace.direction_mk']
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have dp : Module.finrank ℝ Plane=2 := by simp [Plane]
  omega

/-- Complete the proper coincidence lines of a tuple of affine functions.
Each chamber is precisely one strict ordering of the functions. -/
theorem order_arrangement {n : ℕ} (f : Fin n → Plane →ᵃ[ℝ] ℝ) (inj : Function.Injective f) :
    let eqLine (i j : Fin n) := (affineSpan ℝ ({0}:Set ℝ)).comap (f i-f j)
    let L : Set (AffineSubspace ℝ Plane) := {l | IsLine l} ∩ range (fun ij : Fin n×Fin n => eqLine ij.1 ij.2)
    L.Finite ∧ (∀ l∈L, IsLine l) ∧ (∀ x, x∈OMA.S_mo_155196.Complement L ↔ Function.Injective (fun i => f i x)) ∧
    ∀ x∈OMA.S_mo_155196.Complement L, ∃ σ : Equiv.Perm (Fin n),
      connectedComponentIn (OMA.S_mo_155196.Complement L) x = {y | StrictMono (fun i => f (σ i) y)} := by
  intro eqLine L
  have mem (i j : Fin n) (y : Plane) : y∈eqLine i j ↔ f i y=f j y := by
    change (f i-f j) y ∈ affineSpan ℝ ({0}:Set ℝ) ↔ _
    simp [sub_eq_zero]
  have outside (x : Plane) : x∈OMA.S_mo_155196.Complement L ↔ Function.Injective (fun i => f i x) := by
    change (x ∉ ⋃ l∈L, (l:Set Plane)) ↔ _
    constructor
    · intro h i j he
      by_contra hn
      have line := fiber_line (f i-f j) (sub_ne_zero.mpr (inj.ne hn)) (show (f i-f j) x=0 by simpa using sub_eq_zero.mpr he)
      exact h (mem_iUnion₂.mpr ⟨eqLine i j,⟨line,⟨(i,j),rfl⟩⟩,(mem i j x).mpr he⟩)
    · intro hi h
      obtain ⟨l,⟨hl,⟨⟨i,j⟩,rfl⟩⟩,hm⟩ := mem_iUnion₂.mp h
      have same := hi ((mem i j x).mp hm)
      subst j
      have top : eqLine i i=⊤ := by ext y; simp [mem]
      have rk : Module.finrank ℝ (eqLine i i).direction = 1 := hl.2
      rw [top,AffineSubspace.direction_top] at rk
      simp [Plane] at rk
  refine ⟨(finite_range _).subset inter_subset_right, fun _ h => h.1, outside, ?_⟩
  intro x hx
  let σ := Tuple.sort (fun i => f i x)
  have strict : StrictMono (fun i => f (σ i) x) :=
    (Tuple.monotone_sort (fun i => f i x)).strictMono_of_injective (((outside x).mp hx).comp σ.injective)
  let C := connectedComponentIn (OMA.S_mo_155196.Complement L) x
  let U : Set Plane := {y | StrictMono (fun i => f (σ i) y)}
  have sub : U ⊆ OMA.S_mo_155196.Complement L := by
    intro y hy
    apply (outside y).mpr
    intro i j e
    apply σ.symm.injective
    apply (show StrictMono (fun i => f (σ i) y) from hy).injective
    simpa using e
  have cv : Convex ℝ U := by
    intro y hy z hz a b ha hb hab i j hij
    let g := f (σ j)-f (σ i)
    have cv' := (convex_Ioi (𝕜:=ℝ) (0:ℝ)).affine_preimage g
    have yy : (0:ℝ)<g y := sub_pos.mpr (hy hij)
    have zz : (0:ℝ)<g z := sub_pos.mpr (hz hij)
    exact sub_pos.mp (cv' yy zz ha hb hab)
  refine ⟨σ,Subset.antisymm ?_ (cv.isPreconnected.subset_connectedComponentIn strict sub)⟩
  intro y hy i j hij
  by_contra! h
  obtain ⟨z,hz,eq⟩ := (isPreconnected_connectedComponentIn (F:=OMA.S_mo_155196.Complement L) (x:=x)).intermediate_value₂
    (mem_connectedComponentIn hx) hy
    (f (σ i)).continuous_of_finiteDimensional.continuousOn (f (σ j)).continuous_of_finiteDimensional.continuousOn (strict hij).le h
  exact hij.ne (σ.injective (((outside z).mp (connectedComponentIn_subset _ _ hz)) eq))


/-- In a bounded nonempty intersection of open half-planes, no nonzero
direction can weakly increase all the defining affine functions. -/
theorem no_ray {n : ℕ} (f : Fin n → Plane →ᵃ[ℝ] ℝ) (x : Plane)
    (hx : ∀ i, 0<f i x) (hb : Bornology.IsBounded {y | ∀ i, 0<f i y})
    (v : Plane) (hv : ∀ i, 0≤(f i).linear v) : v=0 := by
  by_contra hn
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  have hn' := norm_pos_iff.mpr hn
  let t := (|R|+‖x‖+1)/‖v‖
  have ht : 0≤t := by dsimp [t]; positivity
  have ht' : t*‖v‖=|R|+‖x‖+1 := by dsimp [t]; field_simp
  have he (i : Fin n) : f i (t • v+x)=(t*(f i).linear v)+f i x := by
    simpa [smul_eq_mul] using (f i).map_vadd x (t • v)
  have hh := hR (t • v+x) (fun i => by rw [he]; linarith [hx i,mul_nonneg ht (hv i)])
  have H := norm_sub_le (t • v+x) x
  simp only [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at H
  linarith [le_abs_self R]

/-- Every bounded order chamber with three comparisons admits a barycentric
frame. The two complementary linear forms have trivial joint kernel; moving
to their common zero increases the remaining form. -/
theorem triangle_three (f : Fin 3 → Plane →ᵃ[ℝ] ℝ) (x : Plane)
    (hx : ∀ i, 0<f i x) (hb : Bornology.IsBounded {y | ∀ i, 0<f i y}) :
    ∃ q : Fin 3 → Plane, AffineIndependent ℝ q ∧
      {y | ∀ i, 0<f i y}=interior (convexHull ℝ (range q)) := by
  have corner (i : Fin 3) : ∃ p : Plane, 0<f i p ∧ ∀ j, j≠i → f j p=0 := by
    let j := i+1
    let k := i+2
    have cover (s : Fin 3) : s=i ∨ s=j ∨ s=k := by
      fin_cases i <;> fin_cases s <;> decide
    let L := ((f j).linear).prod (f k).linear
    have ker (v : Plane) (h : L v=0) : v=0 := by
      have hj : (f j).linear v=0 := congrArg Prod.fst h
      have hk : (f k).linear v=0 := congrArg Prod.snd h
      by_cases hi : 0≤(f i).linear v
      · apply no_ray f x hx hb v
        intro s; rcases cover s with rfl|rfl|rfl <;> linarith
      · have : -v=0 := by
          apply no_ray f x hx hb (-v)
          intro s; rw [map_neg]; rcases cover s with rfl|rfl|rfl <;> linarith
        simpa using this
    have inj : Function.Injective L := (LinearMap.ker_eq_bot).mp ((LinearMap.ker_eq_bot').mpr ker)
    have sur : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Plane] : Module.finrank ℝ Plane=Module.finrank ℝ (ℝ×ℝ))).mp inj
    obtain ⟨v,hv⟩ := sur (-f j x,-f k x)
    have hj : (f j).linear v= -f j x := congrArg Prod.fst hv
    have hk : (f k).linear v= -f k x := congrArg Prod.snd hv
    have hi : 0 < (f i).linear v := by
      by_contra! h
      have neg : -v=0 := by
        apply no_ray f x hx hb (-v)
        intro s; rw [map_neg]; rcases cover s with rfl|rfl|rfl <;> first | linarith [hx j,hx k] | assumption
      have vz : v=0 := by simpa using neg
      rw [vz,map_zero] at hj
      linarith [hx j]
    have ev (s : Fin 3) : f s (v+x)=(f s).linear v+f s x := (f s).map_vadd x v
    refine ⟨v+x, by rw [ev]; linarith [hx i], fun s hs => ?_⟩
    rw [ev]; rcases cover s with eq|rfl|rfl
    · exact (hs eq).elim
    · linarith
    · linarith
  choose q pos off using corner
  let g (i : Fin 3) := (f i (q i))⁻¹ • f i
  have delta (i j : Fin 3) : g i (q j) = if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j; simp [g,(pos i).ne',smul_eq_mul]
    · simp [g,off j i h,h,smul_eq_mul]
  have eval (i : Fin 3) (w : Fin 3 → ℝ) (hw : ∑ j,w j=1) :
      g i (Finset.univ.affineCombination ℝ q w)=w i := by
    rw [Finset.map_affineCombination _ _ _ hw]
    simp [Finset.affineCombination_eq_linear_combination _ _ _ hw,Function.comp_def,delta,smul_eq_mul]
  have ind : AffineIndependent ℝ q := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro a b ha hb eq
    funext i
    rw [← eval i a ha,eq,eval i b hb]
  let basis : AffineBasis (Fin 3) ℝ Plane :=
    ⟨q,ind,(ind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [Plane])⟩
  have coord (i : Fin 3) : g i=basis.coord i := by
    apply AffineMap.ext_on basis.tot
    rintro _ ⟨j,rfl⟩
    exact (delta i j).trans (basis.coord_apply i j).symm
  refine ⟨q,ind,?_⟩
  change _ = interior (convexHull ℝ (range basis))
  rw [basis.interior_convexHull]
  ext p
  simp only [Set.mem_ofPred_eq,← coord]
  exact forall_congr' (fun i => by
    change 0<f i p ↔ 0<(f i (q i))⁻¹*f i p
    have hi : 0<(f i (q i))⁻¹ := inv_pos.mpr (pos i)
    exact (mul_pos_iff_of_pos_left hi).symm)

/-- Four affine functions on the plane have a linear dependence. Evaluating
at the origin and taking the linear part embeds them into a space of dimension three. -/
theorem dep_four (f : Fin 4 → Plane →ᵃ[ℝ] ℝ) :
    ∃ c : Fin 4 → ℝ, (∑ i, c i • f i)=0 ∧ ∃ i, c i≠0 := by
  let E : (Plane →ᵃ[ℝ] ℝ) →ₗ[ℝ] ((Plane →ₗ[ℝ] ℝ)×ℝ) :=
    { toFun := fun g => (g.linear,g 0)
      map_add' := fun a b => by ext <;> rfl
      map_smul' := fun r a => by ext <;> rfl }
  have inj : Function.Injective E := fun a b h =>
    AffineMap.ext_linear (congrArg Prod.fst h) (p:=0) (congrArg Prod.snd h)
  by_contra! h
  have li : LinearIndependent ℝ f := Fintype.linearIndependent_iff.mpr h
  have bound := (li.map' E (LinearMap.ker_eq_bot.mpr inj)).fintype_card_le_finrank
  change 4 ≤ Module.finrank ℝ ((Module.Dual ℝ Plane)×ℝ) at bound
  simp [Module.finrank_prod,Plane] at bound

/-- Turn a dependence into a cycle of nonzero scaled edges. An edge with
coefficient zero is attached as a branch from the initial vertex. -/
theorem edges_four (f : Fin 4 → Plane →ᵃ[ℝ] ℝ) :
    ∃ g : Fin 4 → Plane →ᵃ[ℝ] ℝ, ∀ i, ∃ u v : Fin 4, ∃ a : ℝ, a≠0 ∧ g u-g v=a • f i := by
  obtain ⟨c,rel,r,nonzero⟩ := dep_four f
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 3 r
  let F := f ∘ σ
  let C := c ∘ σ
  have nz : C 3≠0 := by simpa [C,σ] using nonzero
  have sum : C 0 • F 0+C 1 • F 1+C 2 • F 2+C 3 • F 3=0 := by
    have same := Equiv.sum_comp σ (fun i => c i • f i)
    simpa [C,F,Fin.sum_univ_four,add_assoc] using same.trans rel
  suffices existsEdges : ∃ g : Fin 4 → Plane →ᵃ[ℝ] ℝ, ∀ i, ∃ u v : Fin 4, ∃ a : ℝ, a≠0 ∧ g u-g v=a • F i by
    obtain ⟨g,hg⟩ := existsEdges
    exact ⟨g,fun i => by simpa [F] using hg (σ.symm i)⟩
  by_cases h0 : C 0=0
  · by_cases h1 : C 1=0
    · by_cases h2 : C 2=0
      · refine ⟨![0, F 0, F 1, F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨3,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨0,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h0,h1,h2,add_assoc] using sum
      · refine ⟨![0, F 0, F 1, C 2 • F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨3,0,C 2,h2,?_⟩
          simp <;> abel
        · refine ⟨3,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h0,h1,add_assoc] using sum
    · by_cases h2 : C 2=0
      · refine ⟨![0, F 0, C 1 • F 1, F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,C 1,h1,?_⟩
          simp <;> abel
        · refine ⟨3,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h0,h2,add_assoc] using sum
      · refine ⟨![0, F 0, C 1 • F 1, C 1 • F 1 + C 2 • F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,C 1,h1,?_⟩
          simp <;> abel
        · refine ⟨3,2,C 2,h2,?_⟩
          simp <;> abel
        · refine ⟨3,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h0,add_assoc] using sum
  · by_cases h1 : C 1=0
    · by_cases h2 : C 2=0
      · refine ⟨![0, C 0 • F 0, F 1, F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,C 0,h0,?_⟩
          simp <;> abel
        · refine ⟨2,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨3,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨1,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h1,h2,add_assoc] using sum
      · refine ⟨![0, C 0 • F 0, F 1, C 0 • F 0 + C 2 • F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,C 0,h0,?_⟩
          simp <;> abel
        · refine ⟨2,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨3,1,C 2,h2,?_⟩
          simp <;> abel
        · refine ⟨3,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h1,add_assoc] using sum
    · by_cases h2 : C 2=0
      · refine ⟨![0, C 0 • F 0, C 0 • F 0 + C 1 • F 1, F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,C 0,h0,?_⟩
          simp <;> abel
        · refine ⟨2,1,C 1,h1,?_⟩
          simp <;> abel
        · refine ⟨3,0,1,one_ne_zero,?_⟩
          simp <;> abel
        · refine ⟨2,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [h2,add_assoc] using sum
      · refine ⟨![0, C 0 • F 0, C 0 • F 0 + C 1 • F 1, C 0 • F 0 + C 1 • F 1 + C 2 • F 2], ?_⟩
        intro i; fin_cases i
        · refine ⟨1,0,C 0,h0,?_⟩
          simp <;> abel
        · refine ⟨2,1,C 1,h1,?_⟩
          simp <;> abel
        · refine ⟨3,2,C 2,h2,?_⟩
          simp <;> abel
        · refine ⟨3,0,-C 3,neg_ne_zero.mpr nz,?_⟩
          simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,sub_zero,neg_smul]
          apply eq_neg_of_add_eq_zero_left
          simpa [add_assoc] using sum

/-- Linear-functional representation recorded by @yuiseki, board note 505886. -/
theorem line_is_fiber (L : AffineSubspace ℝ Plane)
    (hne : (L : Set Plane).Nonempty) (hrank : Module.finrank ℝ L.direction = 1) :
    ∃ f : Plane →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ b : ℝ, (L : Set Plane) = {x | f x = b} := by
  have hd : L.direction < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have htwo : Module.finrank ℝ L.direction = 2 := by
      rw [he]
      simp [Plane]
    omega
  obtain ⟨f, hf, hker⟩ := L.direction.exists_le_ker_of_lt_top hd
  have hf_rank := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have heq : L.direction = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hker (by omega)
  obtain ⟨p, hp⟩ := hne
  refine ⟨f, hf, f p, ?_⟩
  ext x
  have hmem : x ∈ L ↔ x - p ∈ L.direction := by
    simpa using (L.vadd_mem_iff_mem_direction (x - p) hp)
  change x ∈ L ↔ f x = f p
  rw [hmem, heq]
  simp [LinearMap.mem_ker, map_sub, sub_eq_zero]



/-- A tuple supplies an extension whenever each feasible ordering either has a
recession ray or is cut out by three of its consecutive gaps. -/
theorem from_scores {n : ℕ} (f : Fin (n+1) → Plane →ᵃ[ℝ] ℝ) (hf : Function.Injective f)
    (lines : Set (AffineSubspace ℝ Plane)) (proper : ∀ l∈lines, IsLine l)
    (embed : ∀ l∈lines, ∃ i j, (l:Set Plane)={p | f i p=f j p}) :
    let G (σ : Equiv.Perm (Fin (n+1))) (j : Fin n) := f (σ j.succ)-f (σ j.castSucc)
    (∀ σ, (∃ x, ∀ j, 0<G σ j x) →
      (∃ v : Plane, v≠0 ∧ ∀ j, 0≤(G σ j).linear v) ∨
      ∃ e : Fin 3 → Fin n, ∀ y, (∀ s, 0<G σ (e s) y) → ∀ j, 0<G σ j y) →
    let eqLine (i j : Fin (n+1)) := (affineSpan ℝ ({0}:Set ℝ)).comap (f i-f j)
    ∃ ext : Set (AffineSubspace ℝ Plane), ext=({l | IsLine l} ∩ range (fun ij : Fin (n+1)×Fin (n+1) => eqLine ij.1 ij.2)) ∧ ext.Finite ∧ lines⊆ext ∧ (∀ l∈ext, IsLine l) ∧
      ∀ x∈OMA.S_mo_155196.Complement ext, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
      ∃ q : Fin 3 → Plane, AffineIndependent ℝ q ∧ connectedComponentIn (OMA.S_mo_155196.Complement ext) x=interior (convexHull ℝ (range q)) := by
  intro G cert
  intro eqLine
  let L : Set (AffineSubspace ℝ Plane) := {l | IsLine l} ∩ range (fun ij : Fin (n+1)×Fin (n+1) => eqLine ij.1 ij.2)
  obtain ⟨fin,ok,_,orders⟩ := order_arrangement f hf
  refine ⟨L,rfl,fin,?_,ok,?_⟩
  · intro l hl
    obtain ⟨i,j,h⟩ := embed l hl
    refine ⟨proper l hl,⟨(i,j),?_⟩⟩
    ext y
    change (f i-f j) y ∈ affineSpan ℝ ({0}:Set ℝ) ↔ y∈(l:Set Plane)
    rw [h]; simp [sub_eq_zero]
  · intro x hx hb
    obtain ⟨σ,eq⟩ := orders x hx
    have chamber : connectedComponentIn (OMA.S_mo_155196.Complement L) x={y | ∀ j, 0<G σ j y} := by
      rw [eq]; ext y
      exact Fin.strictMono_iff_lt_succ.trans (forall_congr' (fun _ => sub_pos.symm))
    have pos := mem_connectedComponentIn hx
    rw [chamber] at hb pos ⊢
    rcases cert σ ⟨x,pos⟩ with ⟨v,hv,ray⟩|⟨e,im⟩
    · exact (hv (no_ray (G σ) x pos hb v ray)).elim
    · have eq' : {y | ∀ j, 0<G σ j y}={y | ∀ s, 0<G σ (e s) y} :=
        Set.ext (fun y => ⟨fun h s => h (e s),im y⟩)
      rw [eq'] at hb ⊢
      exact triangle_three (fun s => G σ (e s)) x (fun s => pos (e s)) hb


theorem six_comparisons (f : Fin 4 → Plane →ᵃ[ℝ] ℝ) :
    let E (i j : Fin 4) := (affineSpan ℝ ({0}:Set ℝ)).comap (f i-f j)
    ({l | IsLine l} ∩ range (fun ij : Fin 4×Fin 4 => E ij.1 ij.2)).ncard≤6 := by
  classical
  intro E
  let pairs : Fin 6 → Fin 4×Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let S := Finset.univ.image (fun k => E (pairs k).1 (pairs k).2)
  have mem (i j : Fin 4) (p : Plane) : p∈E i j ↔ f i p=f j p := by
    change (f i-f j) p∈affineSpan ℝ ({0}:Set ℝ) ↔ _
    simp [sub_eq_zero]
  have sub : ({l | IsLine l} ∩ range (fun ij : Fin 4×Fin 4 => E ij.1 ij.2)) ⊆ (S:Set _) := by
    rintro l ⟨h,⟨⟨i,j⟩,rfl⟩⟩
    have ne : i≠j := by
      intro he; subst j
      have top : E i i=⊤ := by ext y; simp [mem]
      have rk : Module.finrank ℝ (E i i).direction=1 := h.2
      rw [top,AffineSubspace.direction_top] at rk
      simp [Plane] at rk
    have enumerated : ∀ i j : Fin 4, i≠j → ∃ k : Fin 6, pairs k=(i,j) ∨ pairs k=(j,i) := by decide +kernel
    obtain ⟨k,hk⟩ := enumerated i j ne
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_univ _,?_⟩
    rcases hk with h|h
    · rw [h]
    · rw [h]; ext p; exact (mem j i p).trans (eq_comm.trans (mem i j p).symm)
  exact (Set.ncard_le_ncard sub S.finite_toSet).trans (by
    rw [Set.ncard_coe_finset]; exact (Finset.card_image_le.trans (by simp)))

/-- Adding the complete comparison arrangement of four scores resolves every
bounded cell. Four original line equations can always be encoded this way. -/
theorem four_score_cover (f : Fin 4 → Plane →ᵃ[ℝ] ℝ)
    (lines : Set (AffineSubspace ℝ Plane)) (proper : ∀ l∈lines, IsLine l)
    (embed : ∀ l∈lines, ∃ i j, (l:Set Plane)={p | f i p=f j p}) :
    ∃ ext : Set (AffineSubspace ℝ Plane), ext.ncard≤6 ∧ ext.Finite ∧ lines⊆ext ∧ (∀ l∈ext, IsLine l) ∧
      ∀ x∈OMA.S_mo_155196.Complement ext, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
      ∃ q : Fin 3 → Plane, AffineIndependent ℝ q ∧ connectedComponentIn (OMA.S_mo_155196.Complement ext) x=interior (convexHull ℝ (range q)) := by
  classical
  letI : Infinite (Plane →ᵃ[ℝ] ℝ) := Infinite.of_injective (AffineMap.const ℝ Plane)
    (fun a b h => show a=b from congrArg (fun g : Plane →ᵃ[ℝ] ℝ => g 0) h)
  let S := Finset.univ.image f
  obtain ⟨V,sub,card⟩ := Infinite.exists_superset_card_eq S 4
    (by simpa [S] using (Finset.card_image_le (s:=Finset.univ) (f:=f)))
  let e : (V:Set (Plane →ᵃ[ℝ] ℝ)) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using card)
  let g (i : Fin 4) : Plane →ᵃ[ℝ] ℝ := e.symm i
  have ig : Function.Injective g := Subtype.coe_injective.comp e.symm.injective
  have emb : ∀ l∈lines, ∃ i j, (l:Set Plane)={p | g i p=g j p} := by
    intro l hl
    obtain ⟨i,j,eq⟩ := embed l hl
    have mem (r : Fin 4) : f r∈V := sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨e ⟨f i,mem i⟩,e ⟨f j,mem j⟩,by simpa [g] using eq⟩
  obtain ⟨ext,rfl,fin,sub,pr,tri⟩ := from_scores (n:=3) g ig lines proper emb (fun _ _ => Or.inr ⟨id,fun _ h => h⟩)
  exact ⟨_,six_comparisons g,fin,sub,pr,tri⟩

theorem four_lines (lines : Set (AffineSubspace ℝ Plane)) (fin : lines.Finite)
    (proper : ∀ l∈lines, IsLine l) (card : lines.ncard≤4) :
    ∃ ext : Set (AffineSubspace ℝ Plane), ext.ncard≤6 ∧ ext.Finite ∧ lines⊆ext ∧ (∀ l∈ext, IsLine l) ∧
      ∀ x∈OMA.S_mo_155196.Complement ext, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
      ∃ q : Fin 3 → Plane, AffineIndependent ℝ q ∧ connectedComponentIn (OMA.S_mo_155196.Complement ext) x=interior (convexHull ℝ (range q)) := by
  classical
  rcases lines.eq_empty_or_nonempty with rfl|nonempty
  · exact four_score_cover (fun _ => 0) ∅ proper (by simp)
  letI : Nonempty lines := nonempty.to_subtype
  letI : Fintype lines := fin.fintype
  let e := Fintype.equivFin lines
  have hc : Fintype.card lines≤4 := by simpa [Set.ncard,Nat.card_eq_fintype_card] using card
  let emb (l : lines) : Fin 4 := ⟨(e l).val,lt_of_lt_of_le (e l).isLt hc⟩
  have inj : Function.Injective emb := fun _ _ h => e.injective (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))
  let a := Function.invFun emb
  have left : Function.LeftInverse a emb := Function.leftInverse_invFun inj
  have rep (i : Fin 4) := line_is_fiber (a i).val (proper _ (a i).property).1 (proper _ (a i).property).2
  choose f nz B eq using rep
  let F (i : Fin 4) := (f i).toAffineMap - AffineMap.const ℝ Plane (B i)
  obtain ⟨g,ed⟩ := edges_four F
  apply four_score_cover g lines proper
  intro l hl
  let r := emb ⟨l,hl⟩
  obtain ⟨u,v,c,nc,ee⟩ := ed r
  refine ⟨u,v,?_⟩
  have lr : (a r).val=l := congrArg Subtype.val (left ⟨l,hl⟩)
  have eql : (l:Set Plane)={p | f r p=B r} := lr ▸ eq r
  rw [eql]; ext p
  have val : g u p-g v p=c*(f r p-B r) := congrArg (fun h : Plane →ᵃ[ℝ] ℝ => h p) ee
  change f r p=B r ↔ g u p=g v p
  rw [← sub_eq_zero,← sub_eq_zero (a:=g u p),val,mul_eq_zero]
  simp [nc]

/-- A nonnegative affine combination with a positive constant or coefficient
preserves strict positivity. This checks implication of gap inequalities. -/
theorem implied_gap (g : Fin 3 → Plane →ᵃ[ℝ] ℝ) (h : Plane →ᵃ[ℝ] ℝ)
    (a : Fin 3 → ℝ) (c : ℝ) (hc : 0≤c) (ha : ∀ i, 0≤a i)
    (pos : 0<c ∨ ∃ i, 0<a i) (eq : ∀ p : Plane, h p=c+∑ i, a i*g i p)
    (p : Plane) (hp : ∀ i, 0<g i p) : 0<h p := by
  rw [eq]
  have nn (i : Fin 3) : 0≤a i*g i p := mul_nonneg (ha i) (hp i).le
  rcases pos with h|⟨i,hi⟩
  · exact add_pos_of_pos_of_nonneg h (Finset.sum_nonneg fun j _ => nn j)
  · exact add_pos_of_nonneg_of_pos hc ((mul_pos hi (hp i)).trans_le
      (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)))

/-- The extension in the remaining cases may be any finite arrangement.
Signs describe its actual chambers. A nonnegative certificate for every
redundant signed inequality reduces a bounded feasible chamber to three. -/
theorem signed_certificate (lines : Set (AffineSubspace ℝ Plane)) (proper : ∀ l∈lines, IsLine l)
    {n : ℕ} (f : Fin n → Plane →ᵃ[ℝ] ℝ) (nz : ∀ i, f i≠0)
    (emb : ∀ l∈lines, ∃ i, (l:Set Plane)={p | f i p=0}) :
    let G (s : Fin n → Bool) (i : Fin n) := if s i then f i else -f i
    (∀ s, (∃ x, ∀ j, 0<G s j x) →
      (∃ v : Plane, v≠0 ∧ ∀ j, 0≤(G s j).linear v) ∨
      ∃ e : Fin 3 → Fin n, ∀ j, ∃ (a : Fin 3 → ℝ) (c : ℝ), 0≤c ∧ (∀ t, 0≤a t) ∧
        (0<c ∨ ∃ t, 0<a t) ∧ ∀ p : Plane, G s j p=c+∑ t,a t*G s (e t) p) →
    ∃ ext : Set (AffineSubspace ℝ Plane), ext.Finite ∧ lines⊆ext ∧ (∀ l∈ext, IsLine l) ∧
      ∀ x∈OMA.S_mo_155196.Complement ext, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
      ∃ q : Fin 3 → Plane, AffineIndependent ℝ q ∧ connectedComponentIn (OMA.S_mo_155196.Complement ext) x=interior (convexHull ℝ (range q)) := by
  intro G cert
  let hyper (i : Fin n) := (affineSpan ℝ ({0}:Set ℝ)).comap (f i)
  let L : Set (AffineSubspace ℝ Plane) := {l | IsLine l} ∩ range hyper
  have mem (i : Fin n) (p : Plane) : p∈hyper i ↔ f i p=0 := by
    change f i p ∈ affineSpan ℝ ({0}:Set ℝ) ↔ _; simp
  have outside (x : Plane) : x∈OMA.S_mo_155196.Complement L ↔ ∀ i, f i x≠0 := by
    change (x ∉ ⋃ l∈L, (l:Set Plane)) ↔ _
    refine ⟨fun h i he => h (mem_iUnion₂.mpr ⟨hyper i,⟨fiber_line (f i) (nz i) he,i,rfl⟩,(mem i x).mpr he⟩),?_⟩
    rintro h hh
    obtain ⟨l,⟨_,i,rfl⟩,hl⟩ := mem_iUnion₂.mp hh
    exact h i ((mem i x).mp hl)
  refine ⟨L,(finite_range _).subset inter_subset_right,?_,fun _ h => h.1,?_⟩
  · intro l hl
    obtain ⟨i,hi⟩ := emb l hl
    refine ⟨proper l hl,⟨i,?_⟩⟩
    ext y; change y∈hyper i ↔ y∈(l:Set Plane); rw [mem,hi]; rfl
  · intro x hx hb
    let s (i : Fin n) := decide (0<f i x)
    have pos (i : Fin n) : 0<G s i x := by
      by_cases h : 0<f i x
      · simpa [G,s,h] using h
      · simpa [G,s,h] using (lt_of_le_of_ne (le_of_not_gt h) ((outside x).mp hx i))
    have nozero (y : Plane) (hy : y∈OMA.S_mo_155196.Complement L) (i : Fin n) : G s i y≠0 := by
      by_cases h : s i <;> simpa [G,h] using (outside y).mp hy i
    have stay : {y | ∀ i, 0<G s i y}⊆OMA.S_mo_155196.Complement L := by
      intro y hy; apply (outside y).mpr
      intro i eq
      have hh := hy i
      by_cases h : s i <;> simp [G,h,eq] at hh
    have cv : Convex ℝ {y | ∀ i, 0<G s i y} := by
      intro y hy z hz a b ha hb hsum i
      exact ((convex_Ioi (𝕜:=ℝ) (0:ℝ)).affine_preimage (G s i)) (hy i) (hz i) ha hb hsum
    have cell : connectedComponentIn (OMA.S_mo_155196.Complement L) x={y | ∀ i, 0<G s i y} := by
      refine Subset.antisymm ?_ (cv.isPreconnected.subset_connectedComponentIn pos stay)
      intro y hy i
      by_contra! h
      obtain ⟨z,hz,eq⟩ := (isPreconnected_connectedComponentIn (F:=OMA.S_mo_155196.Complement L) (x:=x)).intermediate_value₂
        (mem_connectedComponentIn hx) hy continuousOn_const (G s i).continuous_of_finiteDimensional.continuousOn (pos i).le h
      exact nozero z (connectedComponentIn_subset _ _ hz) i eq.symm
    rw [cell] at hb ⊢
    rcases cert s ⟨x,pos⟩ with ⟨v,hv,ray⟩|⟨e,im⟩
    · exact (hv (no_ray (G s) x pos hb v ray)).elim
    · have eq : {y | ∀ i, 0<G s i y}={y | ∀ t, 0<G s (e t) y} := by
        ext y
        refine ⟨fun h t => h (e t),fun h j => ?_⟩
        obtain ⟨a,c,hc,ha,hpos,he⟩ := im j
        exact implied_gap (fun t => G s (e t)) (G s j) a c hc ha hpos he y h
      rw [eq] at hb ⊢
      exact triangle_three (fun t => G s (e t)) x (fun t => pos (e t)) hb
/-- Without parallel input lines, find a finite augmentation with a ray or three dominating inequalities in each feasible sign pattern. -/
def H1 : Prop := ∀ lines : Set (AffineSubspace ℝ Plane), lines.Finite → (∀ l∈lines, IsLine l) →
  4<lines.ncard →
  (∀ x∈OMA.S_mo_155196.Complement lines, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement lines) x) →
    ∃ v : Fin 4 → Plane, connectedComponentIn (OMA.S_mo_155196.Complement lines) x=interior (convexHull ℝ (range v))) →
  (∀ A∈lines, ∀ B∈lines, A.direction=B.direction → A=B) →
  ∃ (n : ℕ) (f : Fin n → Plane →ᵃ[ℝ] ℝ), (∀ i, f i≠0) ∧
    (∀ l∈lines, ∃ i, (l:Set Plane)={p | f i p=0}) ∧
    let G (s : Fin n → Bool) (i : Fin n) := if s i then f i else -f i
    ∀ s, (∃ x, ∀ j, 0<G s j x) →
      (∃ v : Plane, v≠0 ∧ ∀ j, 0≤(G s j).linear v) ∨
      ∃ e : Fin 3 → Fin n, ∀ j, ∃ (a : Fin 3 → ℝ) (c : ℝ), 0≤c ∧ (∀ t, 0≤a t) ∧
        (0<c ∨ ∃ t, 0<a t) ∧ ∀ p : Plane, G s j p=c+∑ t,a t*G s (e t) p

/-- With a parallel input pair, find such a finite augmentation. Multiple points and additional parallel classes are allowed. -/
def H2 : Prop := ∀ lines : Set (AffineSubspace ℝ Plane), lines.Finite → (∀ l∈lines, IsLine l) →
  4<lines.ncard →
  (∀ x∈OMA.S_mo_155196.Complement lines, Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement lines) x) →
    ∃ v : Fin 4 → Plane, connectedComponentIn (OMA.S_mo_155196.Complement lines) x=interior (convexHull ℝ (range v))) →
  (∃ A∈lines, ∃ B∈lines, A.direction=B.direction ∧ A≠B) →
  ∃ (n : ℕ) (f : Fin n → Plane →ᵃ[ℝ] ℝ), (∀ i, f i≠0) ∧
    (∀ l∈lines, ∃ i, (l:Set Plane)={p | f i p=0}) ∧
    let G (s : Fin n → Bool) (i : Fin n) := if s i then f i else -f i
    ∀ s, (∃ x, ∀ j, 0<G s j x) →
      (∃ v : Plane, v≠0 ∧ ∀ j, 0≤(G s j).linear v) ∨
      ∃ e : Fin 3 → Fin n, ∀ j, ∃ (a : Fin 3 → ℝ) (c : ℝ), 0≤c ∧ (∀ t, 0≤a t) ∧
        (0<c ∨ ∃ t, 0<a t) ∧ ∀ p : Plane, G s j p=c+∑ t,a t*G s (e t) p

theorem main : H1 → H2 → OMA.R_mo_155196_R1.H2 := by
  intro separated parallel lines fin proper quad
  by_cases small : lines.ncard≤4
  · obtain ⟨ext,_,result⟩ := four_lines lines fin proper small
    exact ⟨ext,result⟩
  have large := lt_of_not_ge small
  by_cases sep : ∀ A∈lines, ∀ B∈lines, A.direction=B.direction → A=B
  · obtain ⟨n,f,nz,emb,cert⟩ := separated lines fin proper large quad sep
    exact signed_certificate lines proper f nz emb cert
  · push_neg at sep
    obtain ⟨n,f,nz,emb,cert⟩ := parallel lines fin proper large quad sep
    exact signed_certificate lines proper f nz emb cert
end OMA.R_mo_155196_R1_H2_R1
