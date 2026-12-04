import OMAStatements.S_mo_338386

open Set Function Finsupp CategoryTheory
open scoped BigOperators Simplicial
namespace OMA.X_mo_338386

open OMA.S_mo_338386

abbrev Tuple (V : Type) (n : ℕ) := Fin n → V
abbrev Chain (V : Type) (n : ℕ) := Tuple V n →₀ ℤ

noncomputable def gen {A : Type} (a : A) : A →₀ ℤ := Finsupp.single a 1

noncomputable def extend {A M : Type} [AddCommGroup M] (f : A → M) :
    (A →₀ ℤ) →ₗ[ℤ] M := Finsupp.linearCombination ℤ f

@[simp] lemma extend_gen {A M : Type} [AddCommGroup M] (f : A → M) (a : A) :
    extend f (gen a) = f a := by simp [extend,gen]

lemma linear_ext_gen {A M : Type} [AddCommGroup M]
    {f g : (A →₀ ℤ) →ₗ[ℤ] M} (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a r
  have hgen : Finsupp.single a r = r • gen a := by simp [gen]
  rw [hgen, map_zsmul, map_zsmul, h a]

def del {V : Type} {n : ℕ} (s : Tuple V (n+1)) (i : Fin (n+1)) : Tuple V n :=
  s ∘ i.succAbove

noncomputable def boundary {V : Type} (n : ℕ) : Chain V (n+1) →ₗ[ℤ] Chain V n :=
  extend (fun s => ∑ i : Fin (n+1), (-1 : ℤ)^i.val • gen (del s i))

@[simp] lemma boundary_gen {V : Type} {n : ℕ} (s : Tuple V (n+1)) :
    boundary n (gen s) = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • gen (del s i) := extend_gen _ _

abbrev tupleSSet (V : Type) : SSet where
  obj n := Fin (n.unop.len + 1) → V
  map f := ↾fun v => fun i => v (f.unop i)
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable abbrev tupleModule (V : Type) : SimplicialObject (ModuleCat ℤ) :=
  tupleSSet V ⋙ ModuleCat.free ℤ

lemma objD_eq_boundary (V : Type) (n : ℕ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (tupleModule V) n).hom =
      (boundary (V := V) (n+1)) := by
  apply linear_ext_gen
  intro s
  change Tuple V (n+2) at s
  refine Eq.trans ?_ (boundary_gen s).symm
  unfold AlgebraicTopology.AlternatingFaceMapComplex.objD
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (show Chain V (n+2) →ₗ[ℤ] Chain V (n+1) from ((tupleModule V).δ i).hom)) (gen s) = _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val • Finsupp.mapDomain
    (fun v => fun k => v ((SimplexCategory.δ i) k)) (gen s) = _
  rw [gen, Finsupp.mapDomain_single]
  rfl

lemma boundary_boundary {V : Type} (n : ℕ) (c : Chain V (n+2)) :
    boundary n (boundary (n+1) c) = 0 := by
  cases n with
  | zero =>
    have h : (boundary (V := V) 0).comp (boundary 1) = 0 := by
      apply linear_ext_gen
      intro s
      simp [boundary_gen, Fin.sum_univ_two, Fin.sum_univ_one, Subsingleton.elim
        (del (del s (0 : Fin 2)) (0 : Fin 1)) (del (del s (1 : Fin 2)) (0 : Fin 1))]
    exact DFunLike.congr_fun h c
  | succ n =>
    have h := AlgebraicTopology.AlternatingFaceMapComplex.d_squared (tupleModule V) n
    have he := congrArg (fun f => ModuleCat.Hom.hom f) h
    rw [ModuleCat.hom_comp, ModuleCat.hom_zero, objD_eq_boundary, objD_eq_boundary] at he
    exact DFunLike.congr_fun he c

noncomputable def cone {V : Type} (x : V) (n : ℕ) : Chain V n →ₗ[ℤ] Chain V (n+1) :=
  Finsupp.lmapDomain ℤ ℤ (fun s : Tuple V n => Fin.cons x s)

@[simp] lemma cone_gen {V : Type} (x : V) {n : ℕ} (s : Tuple V n) :
    cone x n (gen s) = gen (Fin.cons x s) := by simp [cone,gen]

lemma del_cone_zero {V : Type} {n : ℕ} (x : V) (s : Tuple V n) :
    del (Fin.cons x s) 0 = s := by funext i; simp [del]

lemma del_cone_succ {V : Type} {n : ℕ} (x : V) (s : Tuple V (n+1)) (i : Fin (n+1)) :
    del (Fin.cons x s) i.succ = Fin.cons x (del s i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [del, Fin.succ_succAbove_zero]
  · simp [del]

lemma boundary_cone_zero {V : Type} (x : V) (c : Chain V 0) :
    boundary 0 (cone x 0 c) = c := by
  have he : (boundary 0).comp (cone x 0) = LinearMap.id := by
    apply linear_ext_gen
    intro s
    simp [Fin.sum_univ_one,del_cone_zero]
  exact DFunLike.congr_fun he c

lemma boundary_cone {V : Type} (x : V) (n : ℕ) (c : Chain V (n+1)) :
    boundary (n+1) (cone x (n+1) c) = c - cone x n (boundary n c) := by
  have he : (boundary (n+1)).comp (cone x (n+1)) = LinearMap.id - (cone x n).comp (boundary n) := by
    apply linear_ext_gen
    intro s
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cone_gen,
      boundary_gen, map_sum, map_zsmul]
    conv_lhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, del_cone_zero,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_zsmul, del_cone_succ, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact DFunLike.congr_fun he c

noncomputable def compress {V : Type} (center : ∀ n, Tuple V (n+1) → V) :
    (n : ℕ) → (Chain V n →ₗ[ℤ] Chain V n) :=
  Nat.rec (motive := fun n => Chain V n →ₗ[ℤ] Chain V n)
    LinearMap.id (fun n prev => extend fun s => cone (center n s) n (prev (boundary n (gen s))))

@[simp] lemma compress_gen {V : Type} (center : ∀ n, Tuple V (n+1) → V)
    (n : ℕ) (s : Tuple V (n+1)) :
    compress center (n+1) (gen s) = cone (center n s) n (compress center n (boundary n (gen s))) :=
  extend_gen _ _

lemma compress_comm {V : Type} (center : ∀ n, Tuple V (n+1) → V)
    (n : ℕ) (c : Chain V (n+1)) :
    boundary n (compress center (n+1) c) = compress center n (boundary n c) := by
  induction n with
  | zero =>
    have he : (boundary 0).comp (compress center 1) = (compress center 0).comp (boundary 0) := by
      apply linear_ext_gen
      intro s
      simp [boundary_cone_zero]
    exact DFunLike.congr_fun he c
  | succ n ih =>
    have he : (boundary (n+1)).comp (compress center (n+2)) =
        (compress center (n+1)).comp (boundary (n+1)) := by
      apply linear_ext_gen
      intro s
      simp only [LinearMap.comp_apply, compress_gen, boundary_cone, ih,
        boundary_boundary, map_zero, sub_zero]
    exact DFunLike.congr_fun he c

noncomputable def homotopy {V : Type} (center : ∀ n, Tuple V (n+1) → V)
    (F G : ∀ n, Chain V n →ₗ[ℤ] Chain V n) :
    (n : ℕ) → (Chain V n →ₗ[ℤ] Chain V (n+1)) :=
  Nat.rec (motive := fun n => Chain V n →ₗ[ℤ] Chain V (n+1)) 0
    (fun n prev => extend fun s => cone (center n s) (n+1)
      (F (n+1) (gen s) - G (n+1) (gen s) - prev (boundary n (gen s))))

@[simp] lemma homotopy_gen {V : Type} (center : ∀ n, Tuple V (n+1) → V)
    (F G : ∀ n, Chain V n →ₗ[ℤ] Chain V n) (n : ℕ) (s : Tuple V (n+1)) :
    homotopy center F G (n+1) (gen s) = cone (center n s) (n+1)
      (F (n+1) (gen s) - G (n+1) (gen s) - homotopy center F G n (boundary n (gen s))) :=
  extend_gen _ _

lemma homotopy_identity {V : Type} (center : ∀ n, Tuple V (n+1) → V)
    (F G : ∀ n, Chain V n →ₗ[ℤ] Chain V n)
    (h0 : F 0 = G 0)
    (hF : ∀ n c, boundary n (F (n+1) c) = F n (boundary n c))
    (hG : ∀ n c, boundary n (G (n+1) c) = G n (boundary n c))
    (n : ℕ) (c : Chain V (n+1)) :
    boundary (n+1) (homotopy center F G (n+1) c) +
      homotopy center F G n (boundary n c) = F (n+1) c - G (n+1) c := by
  induction n with
  | zero =>
    have he : (boundary 1).comp (homotopy center F G 1) +
        (homotopy center F G 0).comp (boundary 0) = F 1 - G 1 := by
      apply linear_ext_gen
      intro s
      simp [boundary_cone, homotopy, hF, hG, h0]
    exact DFunLike.congr_fun he c
  | succ n ih =>
    have he : (boundary (n+2)).comp (homotopy center F G (n+2)) +
        (homotopy center F G (n+1)).comp (boundary (n+1)) = F (n+2) - G (n+2) := by
      apply linear_ext_gen
      intro s
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,homotopy_gen,
        boundary_cone, map_sub, hF, hG]
      have hh := ih (boundary (n+1) (gen s))
      rw [boundary_boundary, map_zero, add_zero] at hh
      rw [hh]
      simp only [map_sub]
      abel
    exact DFunLike.congr_fun he c

noncomputable def induced {V : Type} (f : V → V) (n : ℕ) :
    Chain V n →ₗ[ℤ] Chain V n := Finsupp.lmapDomain ℤ ℤ (fun s => f ∘ s)

@[simp] lemma induced_gen {V : Type} (f : V → V) {n : ℕ} (s : Tuple V n) :
    induced f n (gen s) = gen (f ∘ s) := by simp [induced,gen]

lemma induced_comm {V : Type} (f : V → V) (n : ℕ) (c : Chain V (n+1)) :
    boundary n (induced f (n+1) c) = induced f n (boundary n c) := by
  have he : (boundary n).comp (induced f (n+1)) = (induced f n).comp (boundary n) := by
    apply linear_ext_gen
    intro s
    simp only [LinearMap.comp_apply, induced_gen, boundary_gen, map_sum, map_zsmul,del]
    rfl
  exact DFunLike.congr_fun he c

lemma induced_zero_length {V : Type} (f : V → V) : induced f 0 = LinearMap.id := by
  apply linear_ext_gen
  intro s
  rw [induced_gen]
  congr 1
  exact Subsingleton.elim _ _

lemma induced_id {V : Type} (n : ℕ) : induced (id : V → V) n = LinearMap.id := by
  apply linear_ext_gen
  intro s
  simp

end OMA.X_mo_338386

open Set Function Finsupp
open scoped BigOperators
namespace OMA.X_mo_338386

open OMA.S_mo_338386

lemma support_extend {A B : Type} (f : A → B →₀ ℤ) (c : A →₀ ℤ) {t : B}
    (ht : t ∈ (extend f c).support) : ∃ a ∈ c.support, t ∈ (f a).support := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp ht
  simp only [extend, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply,
    Finsupp.smul_apply]
  exact Finset.sum_eq_zero (fun a ha => by rw [Finsupp.notMem_support_iff.mp (h a ha), smul_zero])

lemma support_linear {A B : Type} (F : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) (c : A →₀ ℤ) {t : B}
    (ht : t ∈ (F c).support) : ∃ a ∈ c.support, t ∈ (F (gen a)).support := by
  have h : F = extend (fun a => F (gen a)) := by
    apply linear_ext_gen
    intro a
    simp
  rw [show F c = extend (fun a => F (gen a)) c by exact DFunLike.congr_fun h c] at ht
  exact support_extend _ _ ht

lemma support_sub {A : Type} {x y : A →₀ ℤ} {t : A}
    (h : t ∈ (x-y).support) : t ∈ x.support ∨ t ∈ y.support := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  simp [Finsupp.notMem_support_iff.mp hn.1, Finsupp.notMem_support_iff.mp hn.2]

lemma support_gen {A : Type} {s t : A} (h : t ∈ (gen s).support) : t = s := by
  simpa [gen, Finsupp.support_single _ (by decide : (1 : ℤ) ≠ 0)] using h

lemma support_boundary_gen {V : Type} {n : ℕ} {s : Tuple V (n+1)} {t : Tuple V n}
    (h : t ∈ (boundary n (gen s)).support) : ∃ i, t = del s i := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  rw [boundary_gen]
  simp [Finsupp.finset_sum_apply, Finsupp.smul_apply, gen, Finsupp.single_apply, Ne.symm (hn _), hn]

lemma support_cone {V : Type} (x : V) {n : ℕ} {c : Chain V n} {t : Tuple V (n+1)}
    (h : t ∈ (cone x n c).support) : ∃ s ∈ c.support, t = Fin.cons x s := by
  have he : cone x n = extend (fun s : Tuple V n => gen (Fin.cons x s)) := by
    apply linear_ext_gen
    intro s
    simp
  rw [he] at h
  obtain ⟨s,hs,ht⟩ := support_extend _ _ h
  exact ⟨s,hs,support_gen ht⟩

lemma support_induced {V : Type} (f : V → V) {n : ℕ} {c : Chain V n} {t : Tuple V n}
    (h : t ∈ (induced f n c).support) : ∃ s ∈ c.support, t = f ∘ s := by
  have he : induced f n = extend (fun s : Tuple V n => gen (f ∘ s)) := by
    apply linear_ext_gen
    intro s
    simp
  rw [he] at h
  obtain ⟨s,hs,ht⟩ := support_extend _ _ h
  exact ⟨s,hs,support_gen ht⟩

abbrev Carrier (V : Type) := {n m : ℕ} → Tuple V n → Tuple V m → Prop

lemma compress_basis_carried {V : Type} (R : Carrier V)
    (center : ∀ n, Tuple V (n+1) → V)
    (h0 : ∀ s t : Tuple V 0, R s t)
    (hface : ∀ {n m} (s : Tuple V (n+1)) (i : Fin (n+1)) (t : Tuple V m),
      R (del s i) t → R s t)
    (hcone : ∀ {n} (s : Tuple V (n+1)) (t : Tuple V n),
      R s t → R s (Fin.cons (center n s) t))
    {n : ℕ} (s t : Tuple V n) (ht : t ∈ (compress center n (gen s)).support) :
    R s t := by
  induction n with
  | zero => exact h0 _ _
  | succ n ih =>
    rw [compress_gen] at ht
    obtain ⟨l,hl,rfl⟩ := support_cone _ ht
    apply hcone
    obtain ⟨u,hu,hl⟩ := support_linear _ _ hl
    obtain ⟨i,rfl⟩ := support_boundary_gen hu
    exact hface s i l (ih (del s i) l hl)

lemma homotopy_basis_carried {V : Type} (R : Carrier V)
    (center : ∀ n, Tuple V (n+1) → V)
    (F G : ∀ n, Chain V n →ₗ[ℤ] Chain V n)
    (hF : ∀ {n} (s t : Tuple V (n+1)), t ∈ (F (n+1) (gen s)).support → R s t)
    (hG : ∀ {n} (s t : Tuple V (n+1)), t ∈ (G (n+1) (gen s)).support → R s t)
    (hface : ∀ {n m} (s : Tuple V (n+1)) (i : Fin (n+1)) (t : Tuple V m),
      R (del s i) t → R s t)
    (hcone : ∀ {n} (s t : Tuple V (n+1)),
      R s t → R s (Fin.cons (center n s) t))
    {n : ℕ} (s : Tuple V n) (t : Tuple V (n+1))
    (ht : t ∈ (homotopy center F G n (gen s)).support) : R s t := by
  induction n with
  | zero => simp [homotopy] at ht
  | succ n ih =>
    rw [homotopy_gen] at ht
    obtain ⟨l,hl,rfl⟩ := support_cone _ ht
    apply hcone
    rcases support_sub hl with hh | hh
    · rcases support_sub hh with hh | hh
      · exact hF _ _ hh
      · exact hG _ _ hh
    · obtain ⟨u,hu,hl⟩ := support_linear _ _ hh
      obtain ⟨i,rfl⟩ := support_boundary_gen hu
      exact hface s i l (ih (del s i) l hl)

end OMA.X_mo_338386

open Set Function Finsupp
namespace OMA.X_mo_338386

open OMA.S_mo_338386

section Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E}

def Short (r : ℝ) {n : ℕ} (s : Tuple K n) : Prop :=
  ∀ i j, dist (s i : E) (s j : E) ≤ r

lemma Short.mono {r s : ℝ} {n : ℕ} {u : Tuple K n} (hu : Short r u) (hs : r ≤ s) :
    Short s u := fun i j => (hu i j).trans hs

lemma Short.del {r : ℝ} {n : ℕ} {s : Tuple K (n+1)} (hs : Short r s) (i : Fin (n+1)) :
    Short r (del s i) := fun j k => hs (i.succAbove j) (i.succAbove k)

noncomputable def halfSum (x y : E) : E := (1/2 : ℝ) • (x+y)

lemma halfSum_same (x : E) : halfSum x x = x := by
  rw [halfSum, ← two_smul ℝ x, smul_smul]
  norm_num

lemma halfSum_bound (x y z : E) {D : ℝ} (hx : dist x z ≤ D) (hy : dist y z ≤ D) :
    dist (halfSum x y) z ≤ D := by
  repeat rw [dist_eq_norm] at *
  have he : halfSum x y - z = (1/2 : ℝ) • ((x-z)+(y-z)) := by
    unfold halfSum
    module
  rw [he,norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have ht := norm_add_le (x-z) (y-z)
  linarith

lemma diameter_halfSum (x y z : E)
    (hx : dist x z ≤ dist x y) (hy : dist y z ≤ dist x y) :
    dist (halfSum x y) z ≤ (7/8) * dist x y := by
  simp only [dist_eq_norm] at *
  have he : halfSum x y - z = (1/2 : ℝ) • ((x-z)+(y-z)) := by
    unfold halfSum
    module
  have hi : (x-z) - (y-z) = x-y := by abel
  have hp := parallelogram_law_with_norm ℝ (x-z) (y-z)
  rw [hi] at hp
  have hx' : ‖x-z‖^2 ≤ ‖x-y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy' : ‖y-z‖^2 ≤ ‖x-y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [he,norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h : ‖(x-z)+(y-z)‖ ≤ (7/4) * ‖x-y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg ‖x-y‖]
  linarith

noncomputable def diamPair {n : ℕ} (s : Tuple K (n+1)) : Fin (n+1) × Fin (n+1) :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin (n+1) × Fin (n+1)))
    (fun p => dist (s p.1 : E) (s p.2 : E)) Finset.univ_nonempty)

lemma diamPair_max {n : ℕ} (s : Tuple K (n+1)) (i j : Fin (n+1)) :
    dist (s i : E) (s j : E) ≤ dist (s (diamPair s).1 : E) (s (diamPair s).2 : E) :=
  (Classical.choose_spec (Finset.exists_max_image
    (Finset.univ : Finset (Fin (n+1) × Fin (n+1)))
    (fun p => dist (s p.1 : E) (s p.2 : E)) Finset.univ_nonempty)).2 (i,j) (Finset.mem_univ _)

noncomputable def mid {n : ℕ} (s : Tuple K (n+1)) : E :=
  halfSum (s (diamPair s).1 : E) (s (diamPair s).2 : E)

lemma mid_bound {r : ℝ} {n : ℕ} {s : Tuple K (n+1)} (hs : Short r s) (i : Fin (n+1)) :
    dist (mid s) (s i : E) ≤ (7/8)*r := by
  exact (diameter_halfSum _ _ _ (diamPair_max s _ i) (diamPair_max s _ i)).trans
    (mul_le_mul_of_nonneg_left (hs _ _) (by norm_num))

noncomputable def snap (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) (x : E) : K := by
  classical
  exact if hx : x ∈ K then ⟨x,hx⟩ else
    ⟨Classical.choose (hK x),(Classical.choose_spec (hK x)).1⟩

lemma snap_dist (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) (x : E) :
    dist (snap hK x : E) x ≤ 1 := by
  classical
  unfold snap
  split_ifs with h
  · simp
  · rw [dist_comm]
    exact (Classical.choose_spec (hK x)).2

@[simp] lemma snap_self (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) (x : K) :
    snap hK (x : E) = x := by
  classical
  unfold snap
  rw [dif_pos x.property]

noncomputable def center (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    (n : ℕ) (s : Tuple K (n+1)) : K := snap hK (mid s)

def MidNear {n : ℕ} (s : Tuple K n) (x : K) : Prop :=
  ∃ i j, dist (x : E) (halfSum (s i : E) (s j : E)) ≤ 1

lemma midNear_vertex {n : ℕ} (s : Tuple K n) (i : Fin n) : MidNear s (s i) :=
  ⟨i,i,by rw [halfSum_same,dist_self]; norm_num⟩

lemma MidNear.del {n : ℕ} {s : Tuple K (n+1)} {i : Fin (n+1)} {x : K}
    (h : MidNear (del s i) x) : MidNear s x := by
  obtain ⟨j,k,h⟩ := h
  exact ⟨i.succAbove j,i.succAbove k,h⟩

lemma midNear_center (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {n : ℕ} (s : Tuple K (n+1)) : MidNear s (center hK n s) :=
  ⟨(diamPair s).1,(diamPair s).2,snap_dist hK _⟩

lemma center_near (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {r : ℝ} {n : ℕ} {s : Tuple K (n+1)} {x : K}
    (hs : Short r s) (hx : MidNear s x) :
    dist (center hK n s : E) (x : E) ≤ (7/8)*r+2 := by
  obtain ⟨i,j,hij⟩ := hx
  have hm : dist (halfSum (s i : E) (s j : E)) (mid s) ≤ (7/8)*r :=
    halfSum_bound _ _ _ (by rw [dist_comm]; exact mid_bound hs i) (by rw [dist_comm]; exact mid_bound hs j)
  have h1 := dist_triangle (center hK n s : E) (mid s) (x : E)
  have h2 := dist_triangle (mid s) (halfSum (s i : E) (s j : E)) (x : E)
  have ha := snap_dist hK (mid s)
  rw [dist_comm (mid s) (halfSum (s i : E) (s j : E))] at h2
  rw [dist_comm (x : E)] at hij
  change dist (center hK n s : E) (mid s) ≤ 1 at ha
  linarith

def NearCarrier (δ r : ℝ) : Carrier K :=
  fun s t => Short δ s → (∀ i, MidNear s (t i)) ∧ Short r t

lemma nearCarrier_face {δ r : ℝ} {n m : ℕ} (s : Tuple K (n+1)) (i : Fin (n+1))
    (t : Tuple K m) (h : NearCarrier δ r (del s i) t) : NearCarrier δ r s t := by
  intro hs
  obtain ⟨hn,hd⟩ := h (hs.del i)
  exact ⟨fun j => (hn j).del,hd⟩

lemma nearCarrier_cone (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ r : ℝ} (hr0 : 0 ≤ r) (hr : (7/8)*δ+2 ≤ r)
    {n m : ℕ} (s : Tuple K (n+1)) (t : Tuple K m) (h : NearCarrier δ r s t) :
    NearCarrier δ r s (Fin.cons (center hK n s) t) := by
  intro hs
  obtain ⟨hn,hd⟩ := h hs
  refine ⟨fun i => Fin.cases (midNear_center hK s) (fun j => hn j) i, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · simpa using hr0
    · exact (center_near hK hs (hn l)).trans hr
  · refine Fin.cases ?_ (fun l => ?_) j
    · rw [dist_comm]
      exact (center_near hK hs (hn k)).trans hr
    · exact hd k l

lemma compress_basis_short (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} {s t : Tuple K n} (hs : Short δ s)
    (ht : t ∈ (compress (center hK) n (gen s)).support) :
    (∀ i, MidNear s (t i)) ∧ Short ((7/8)*δ+2) t := by
  have h := compress_basis_carried (NearCarrier δ ((7/8)*δ+2)) (center hK)
    (fun _ _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩)
    (fun s i t h => nearCarrier_face s i t h)
    (fun s t h => nearCarrier_cone hK (by linarith) le_rfl s t h) s t ht
  exact h hs

lemma compression_homotopy_short (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 16 ≤ δ) {n : ℕ} {s : Tuple K n} {t : Tuple K (n+1)}
    (hs : Short δ s)
    (ht : t ∈ (homotopy (center hK) (fun _ => LinearMap.id) (compress (center hK)) n (gen s)).support) :
    Short δ t := by
  have hδ0 : 0 ≤ δ := by linarith
  have hr : (7/8)*δ+2 ≤ δ := by linarith
  have h := homotopy_basis_carried (NearCarrier δ δ) (center hK)
    (fun _ => LinearMap.id) (compress (center hK))
    (fun s t ht hs => by
      have he : t = s := support_gen ht
      subst t
      exact ⟨midNear_vertex s,hs⟩)
    (fun _ _ ht hs => let h := compress_basis_short hK hδ0 hs ht
      ⟨h.1,h.2.mono hr⟩)
    (fun s i t h => nearCarrier_face s i t h)
    (fun s t h => nearCarrier_cone hK hδ0 hr s t h) s t ht
  exact (h hs).2

end Geometry

end OMA.X_mo_338386

open Set Function Finsupp
open scoped BigOperators
namespace OMA.X_mo_338386

open OMA.S_mo_338386

section Contraction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

def ImageCarrier (f g : K → K) : Carrier K := fun s t =>
  ∀ i, (∃ j, t i = f (s j)) ∨ (∃ j, t i = g (s j))

noncomputable def stepHomotopy (f g : K → K) (n : ℕ) :
    Chain K n →ₗ[ℤ] Chain K (n+1) :=
  homotopy (fun _ s => f (s 0)) (induced f) (induced g) n

lemma step_carried (f g : K → K) {n : ℕ} (s : Tuple K n) (t : Tuple K (n+1))
    (h : t ∈ (stepHomotopy f g n (gen s)).support) :
    ImageCarrier f g s t := by
  apply homotopy_basis_carried (ImageCarrier f g) (fun _ s => f (s 0)) (induced f) (induced g)
    _ _ _ _ s t h
  · intro m u v hv
    rw [induced_gen] at hv
    obtain rfl := support_gen hv
    exact fun i => Or.inl ⟨i,rfl⟩
  · intro m u v hv
    rw [induced_gen] at hv
    obtain rfl := support_gen hv
    exact fun i => Or.inr ⟨i,rfl⟩
  · intro m l u i v hv j
    rcases hv j with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact Or.inl ⟨i.succAbove k,hk⟩
    · exact Or.inr ⟨i.succAbove k,hk⟩
  · intro m u v hv i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl ⟨0,rfl⟩
    · exact hv j

lemma step_short {δ : ℝ} {f g : K → K} {n : ℕ} {s : Tuple K n} {t : Tuple K (n+1)}
    (h : t ∈ (stepHomotopy f g n (gen s)).support)
    (hf : ∀ i j, dist (f (s i) : E) (f (s j) : E) ≤ δ)
    (hg : ∀ i j, dist (g (s i) : E) (g (s j) : E) ≤ δ)
    (hfg : ∀ i j, dist (f (s i) : E) (g (s j) : E) ≤ δ) :
    Short δ t := by
  have ht := step_carried f g s t h
  intro i j
  rcases ht i with ⟨k,hk⟩ | ⟨k,hk⟩ <;> rcases ht j with ⟨l,hl⟩ | ⟨l,hl⟩ <;> rw [hk,hl]
  · exact hf k l
  · exact hfg k l
  · rw [dist_comm]
    exact hfg l k
  · exact hg k l

lemma step_boundary (f g : K → K) {n : ℕ} {c : Chain K (n+1)}
    (hc : boundary n c = 0) :
    boundary (n+1) (stepHomotopy f g (n+1) c) = induced f (n+1) c - induced g (n+1) c := by
  have h := homotopy_identity (fun _ s => f (s 0)) (induced f) (induced g)
    ((induced_zero_length f).trans (induced_zero_length g).symm)
    (induced_comm f) (induced_comm g) n c
  simpa only [hc,map_zero,add_zero,stepHomotopy] using h

def InScale (δ : ℝ) {n : ℕ} (c : Chain K n) : Prop :=
  ∀ s ∈ c.support, Short δ s

lemma inScale_zero (δ : ℝ) (n : ℕ) : InScale (K := K) δ (0 : Chain K n) :=
  fun _ h => (by simpa using h : False).elim

lemma InScale.add {δ : ℝ} {n : ℕ} {a b : Chain K n} (ha : InScale δ a) (hb : InScale δ b) :
    InScale δ (a+b) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact ha s h
  · exact hb s h

lemma snap_rescale_bound (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x y : E)
    (hab : |a-b| * ‖y‖ ≤ 1) :
    dist (snap hK (a • x) : E) (snap hK (b • y) : E) ≤ dist x y + 3 := by
  have h0 : dist (a • x) (a • y) ≤ dist x y := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left dist_nonneg ha.2
  have h1 : dist (a • y) (b • y) ≤ 1 := by
    simpa only [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] using hab
  have h2 := snap_dist hK (a • x)
  have h3 := snap_dist hK (b • y)
  have h4 := dist_triangle (snap hK (a • x) : E) (a • x) (snap hK (b • y) : E)
  have h5 := dist_triangle (a • x) (a • y) (snap hK (b • y) : E)
  have h6 := dist_triangle (a • y) (b • y) (snap hK (b • y) : E)
  rw [dist_comm (b • y)] at h6
  linarith

noncomputable def flight (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) (N j : ℕ) (x : K) : K :=
  snap hK ((1-(j:ℝ)/(N:ℝ)) • (x : E))

lemma flight_zero (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) (N : ℕ) :
    flight hK N 0 = id := by
  funext x
  simp [flight]

lemma flight_end (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1) {N : ℕ} (hN : 0 < N) :
    flight hK N N = fun _ => snap hK 0 := by
  funext x
  simp [flight, Nat.cast_ne_zero.mpr hN.ne']

lemma flight_step_bound (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {N j : ℕ} (hj : j ≤ N) (x y : K) :
    dist (flight hK N j x : E) (flight hK N j y : E) ≤ dist (x : E) (y : E) + 3 := by
  have hN : 0 ≤ (N:ℝ) := by positivity
  have hrat : (j : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hN
  exact snap_rescale_bound hK ⟨sub_nonneg.mpr hrat,sub_le_self _ (by positivity)⟩
    _ _ (by simp)

lemma flight_cross_bound (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {N j : ℕ} (hj : j < N) (x y : K)
    (hy : ‖(y : E)‖ ≤ (N:ℝ)) :
    dist (flight hK N j x : E) (flight hK N (j+1) y : E) ≤ dist (x : E) (y : E) + 3 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hrat : (j : ℝ) / N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hj.le)
  apply snap_rescale_bound hK ⟨sub_nonneg.mpr hrat,sub_le_self _ (by positivity)⟩
  have hs : (1-(j:ℝ)/(N:ℝ)) - (1-((j+1:ℕ):ℝ)/(N:ℝ)) = 1/(N:ℝ) := by
    push_cast
    ring
  rw [hs,abs_of_nonneg (by positivity),one_div, ← div_eq_inv_mul, div_le_one hN]
  exact hy

lemma inScale_compress (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} {c : Chain K n} (hc : InScale δ c) :
    InScale ((7/8)*δ+2) (compress (center hK) n c) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := support_linear _ _ ht
  exact (compress_basis_short hK hδ (hc s hs) ht).2

lemma inScale_compression_homotopy (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 16 ≤ δ) {n : ℕ} {c : Chain K n} (hc : InScale δ c) :
    InScale δ (homotopy (center hK) (fun _ => LinearMap.id) (compress (center hK)) n c) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := support_linear _ _ ht
  exact compression_homotopy_short hK hδ (hc s hs) ht

lemma fill_short (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {r δ : ℝ} (hδ : 0 ≤ δ) (hr : r+3 ≤ δ)
    {n : ℕ} (c : Chain K (n+1))
    (hc : InScale r c) (hz : boundary n c = 0) :
    ∃ b : Chain K (n+2), InScale δ b ∧ boundary (n+1) b = c := by
  classical
  let R := ∑ s ∈ c.support, ∑ i, ‖(s i : E)‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have hN0 : 0 < N := by exact_mod_cast hR0.trans_lt hN
  have hbound (s : Tuple K (n+1)) (hs : s ∈ c.support) (i : Fin (n+1)) :
      ‖(s i : E)‖ ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ j, ‖(s j : E)‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (s j : E)) (Finset.mem_univ i)
      _ ≤ R := Finset.single_le_sum
        (fun t _ => Finset.sum_nonneg fun j _ => norm_nonneg (t j : E)) hs
      _ ≤ _ := hN.le
  let F := flight hK N
  have hshift (i : ℕ) (hi : i < N) :
      InScale δ (stepHomotopy (F i) (F (i+1)) (n+1) c) := by
    intro t ht
    obtain ⟨s,hs,ht⟩ := support_linear _ _ ht
    apply step_short ht
    · intro j k
      exact (flight_step_bound hK hi.le _ _).trans
        (by linarith [hc s hs j k])
    · intro j k
      exact (flight_step_bound hK (by omega : i+1 ≤ N) _ _).trans
        (by linarith [hc s hs j k])
    · intro j k
      exact (flight_cross_bound hK hi _ _ (hbound s hs k)).trans
        (by linarith [hc s hs j k])
  have hsteps (j : ℕ) (hj : j ≤ N) :
      ∃ b : Chain K (n+2), InScale δ b ∧
        boundary (n+1) b = c - induced (F j) (n+1) c := by
    induction j with
    | zero =>
      refine ⟨0,inScale_zero δ _,?_⟩
      simp [F,flight_zero,induced_id]
    | succ j ih =>
      obtain ⟨b,hb,hbd⟩ := ih (by omega)
      refine ⟨b + stepHomotopy (F j) (F (j+1)) (n+1) c,
        hb.add (hshift j (by omega)),?_⟩
      rw [map_add,hbd,step_boundary _ _ hz]
      abel
  obtain ⟨b,hb,hbd⟩ := hsteps N le_rfl
  let a := snap hK 0
  let v := induced (F N) (n+1) c
  have hclose : InScale δ (cone a (n+1) v) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := support_cone _ ht
    obtain ⟨s,_,rfl⟩ := support_induced _ hu
    have he (i : Fin (n+2)) : (Fin.cons a (F N ∘ s) : Tuple K (n+2)) i = a := by
      refine Fin.cases rfl (fun j => ?_) i
      have hf : F N = fun _ => a := flight_end hK hN0
      simp [hf]
    intro i j
    rw [he i,he j,dist_self]
    exact hδ
  have hv : boundary n v = 0 := by
    simp only [v,induced_comm,hz,map_zero]
  refine ⟨b + cone a (n+1) v, hb.add hclose, ?_⟩
  rw [map_add,hbd,boundary_cone,hv,map_zero,sub_zero]
  change (c - v) + v = c
  abel

lemma fill_in_scale (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 40 ≤ δ) {n : ℕ} (c : Chain K (n+1))
    (hc : InScale δ c) (hz : boundary n c = 0) :
    ∃ b : Chain K (n+2), InScale δ b ∧ boundary (n+1) b = c := by
  let Q := compress (center hK)
  let H := homotopy (center hK) (fun _ => LinearMap.id) Q
  have hh : InScale δ (H (n+1) c) :=
    inScale_compression_homotopy hK (by linarith) hc
  have he := homotopy_identity (center hK) (fun _ => LinearMap.id) Q
    rfl (fun _ _ => rfl) (compress_comm _) n c
  have hbc : boundary (n+1) (H (n+1) c) = c - Q (n+1) c := by
    simpa only [H,hz,map_zero,add_zero,LinearMap.id_apply] using he
  have hq := inScale_compress hK (by linarith : 0 ≤ δ) hc
  have hqz : boundary n (Q (n+1) c) = 0 := by simp [Q,compress_comm,hz]
  obtain ⟨b,hb,hbd⟩ := fill_short hK (by linarith) (by linarith) _ hq hqz
  exact ⟨H (n+1) c+b,hh.add hb,by rw [map_add,hbc,hbd,sub_add_cancel]⟩

end Contraction

end OMA.X_mo_338386

open Set Finsupp Function
open scoped BigOperators
namespace OMA.X_mo_338386

open OMA.S_mo_338386

section Bridge
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

noncomputable def includeChain (δ : ℝ) (n : ℕ) :
    (Simp K δ n →₀ ℤ) →ₗ[ℤ] Chain K (n+1) :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val

@[simp] lemma include_gen {δ : ℝ} {n : ℕ} (s : Simp K δ n) :
    includeChain δ n (gen s) = gen s.val := by
  change Finsupp.mapDomain Subtype.val (Finsupp.single s 1) = Finsupp.single s.val 1
  exact Finsupp.mapDomain_single (f := (Subtype.val : Simp K δ n → Tuple K (n+1))) (a := s) (b := (1 : ℤ))

lemma include_injective (δ : ℝ) (n : ℕ) :
    Function.Injective (includeChain (K := K) δ n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

lemma include_valid {δ : ℝ} {n : ℕ} (c : Simp K δ n →₀ ℤ) :
    InScale δ (includeChain δ n c) := by
  intro t ht
  obtain ⟨s,_,hs⟩ := support_linear _ _ ht
  rw [include_gen] at hs
  obtain rfl := support_gen hs
  exact s.property

lemma restrict_chain {δ : ℝ} {n : ℕ} {c : Chain K (n+1)} (hc : InScale δ c) :
    ∃ b : Simp K δ n →₀ ℤ, includeChain δ n b = c := by
  apply (Finsupp.mem_range_mapDomain_iff
    (Subtype.val : Simp K δ n → Tuple K (n+1)) Subtype.val_injective c).mpr
  intro s hs
  by_contra hn
  exact hs ⟨⟨s,hc s (Finsupp.mem_support_iff.mpr hn)⟩,rfl⟩

noncomputable def restrictedBoundary (δ : ℝ) (n : ℕ) :
    (Simp K δ (n+1) →₀ ℤ) →ₗ[ℤ] (Simp K δ n →₀ ℤ) :=
  extend (fun s => ∑ i : Fin (n+2), (-1 : ℤ)^i.val • gen (face s i))

lemma include_boundary {δ : ℝ} {n : ℕ} (c : Simp K δ (n+1) →₀ ℤ) :
    includeChain δ n (bd K δ n c) = boundary (n+1) (includeChain δ (n+1) c) := by
  have h : (includeChain δ n).comp (restrictedBoundary δ n) =
      (boundary (n+1)).comp (includeChain (K := K) δ (n+1)) := by
    apply linear_ext_gen
    intro s
    simp only [LinearMap.comp_apply, restrictedBoundary, extend_gen, map_sum, map_zsmul,
      include_gen, boundary_gen]
    rfl
  exact DFunLike.congr_fun h c

noncomputable def augment (δ : ℝ) : (Simp K δ 0 →₀ ℤ) →ₗ[ℤ] (Chain K 0) :=
  extend (fun _ => gen (Fin.elim0 : Tuple K 0))

lemma boundary_aug {δ : ℝ} (c : Simp K δ 0 →₀ ℤ) :
    boundary 0 (includeChain δ 0 c) = aug K δ c • gen (Fin.elim0 : Tuple K 0) := by
  have he : (boundary 0).comp (includeChain (K := K) δ 0) = augment δ := by
    apply linear_ext_gen
    intro s
    simp only [LinearMap.comp_apply, include_gen, boundary_gen,
      Fin.sum_univ_one, Fin.val_zero,pow_zero, one_zsmul, augment, extend_gen]
    change (∑ i : Fin 1, (-1 : ℤ)^i.val • gen (del s.val i)) = _
    rw [Fin.sum_univ_one]
    have he : del s.val (0 : Fin 1) = (Fin.elim0 : Tuple K 0) := Subsingleton.elim _ _
    simp [he]
  calc
    boundary 0 (includeChain δ 0 c) = augment δ c := DFunLike.congr_fun he c
    _ = _ := by
      change (∑ i ∈ c.support, c i • gen (Fin.elim0 : Tuple K 0)) =
        (∑ i ∈ c.support, c i) • gen (Fin.elim0 : Tuple K 0)
      rw [Finset.sum_smul]

lemma fills_all (hK : ∀ x : E, ∃ y ∈ K, dist x y ≤ 1)
    {δ : ℝ} (hδ : 40 ≤ δ) {n : ℕ} (c : Simp K δ n →₀ ℤ)
    (hc : boundary n (includeChain δ n c) = 0) :
    ∃ b : Simp K δ (n+1) →₀ ℤ, bd K δ n b = c := by
  obtain ⟨b,hb,hbd⟩ := fill_in_scale hK hδ (includeChain δ n c) (include_valid c) hc
  obtain ⟨b',hb'⟩ := restrict_chain hb
  refine ⟨b',include_injective δ n ?_⟩
  rw [include_boundary,hb',hbd]

end Bridge

end OMA.X_mo_338386

theorem OMA.solution : type_of% @OMA.S_mo_338386.main := by
  intro d K _ _ hK _
  refine ⟨40,fun δ hδ => ⟨?_,?_⟩⟩
  · intro c hc
    apply OMA.X_mo_338386.fills_all hK hδ c
    rw [OMA.X_mo_338386.boundary_aug,hc,zero_smul]
  · intro n c hc
    apply OMA.X_mo_338386.fills_all hK hδ c
    rw [← OMA.X_mo_338386.include_boundary,hc,map_zero]
