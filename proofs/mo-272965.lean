import OMAStatements.S_mo_272965

/-
Crux. For every universe u, every A T : ℕ → Type u and B L V : Type u
with NonUnitalCStarAlgebra instances on every A n, T n, B, L, and V, and for
every φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1), ι : ∀ n, A n →⋆ₙₐ[ℂ] L,
hL : IsInductiveLimit φ ι, stageTensor : ∀ n, MaxTensorProduct (A n) B (T n),
ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1), and κ : ∀ n, T n →⋆ₙₐ[ℂ] V, assume
  ∀ (n : ℕ) (a : A n) (b : B),
    ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b)
and
  ∀ (n : ℕ) (x : T n), κ (n + 1) (ψ n x) = κ n x.
Then for every (n : ℕ) (a : A n) (b : B),
  ‖κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))‖ ≤ ‖ι n a‖ * ‖b‖.
-/

open OMA.S_mo_272965
open scoped TensorProduct Topology CStarAlgebra

universe u

section Stage
variable {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
variable {L : Type u} [NonUnitalCStarAlgebra L]
variable (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (ι : ∀ n, A n →⋆ₙₐ[ℂ] L)

private theorem compatibleAdvance {W : Type*} (f : ∀ n, A n → W)
    (hf : ∀ n x, f (n + 1) (φ n x) = f n x) (n : ℕ) (a : A n) (k : ℕ) :
    f (n + k) (advance φ n k a) = f n a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advance]
    exact (hf _ _).trans ih

private theorem tensorStageBound {T : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (T n)]
    {B V : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra V]
    (hL : IsInductiveLimit φ ι)
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (κ : ∀ n, T n →⋆ₙₐ[ℂ] V)
    (hκ : ∀ n x, κ (n + 1) (ψ n x) = κ n x)
    (n : ℕ) (a : A n) (b : B) :
    ‖κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))‖ ≤ ‖ι n a‖ * ‖b‖ := by
  let f (i : ℕ) (x : A i) := κ i ((stageTensor i).includeTensor (x ⊗ₜ[ℂ] b))
  have hf (i : ℕ) (x : A i) : f (i + 1) (φ i x) = f i x := by
    dsimp [f]
    rw [← hψ, hκ]
  change ‖f n a‖ ≤ _
  apply ge_of_tendsto' ((hL.norm_limit n a).mul_const ‖b‖)
  intro k
  rw [← compatibleAdvance φ f hf n a k]
  exact (NonUnitalStarAlgHom.norm_apply_le (κ (n + k)) _).trans_eq
    ((stageTensor (n + k)).cross_norm _ _)

private theorem extendLinearCocone {V : Type u} [NonUnitalCStarAlgebra V]
    (hL : IsInductiveLimit φ ι) (f : ∀ n, A n →ₗ[ℂ] V)
    (hf : ∀ n a, f (n + 1) (φ n a) = f n a)
    (C : ℝ) (hb : ∀ n (a : A n), ‖f n a‖ ≤ C * ‖ι n a‖) :
    ∃ F : L →L[ℂ] V, ∀ n (a : A n), F (ι n a) = f n a := by
  -- The compatible graph images form a directed union.
  let g (n : ℕ) : A n →ₗ[ℂ] L × V := (ι n : A n →ₗ[ℂ] L).prod (f n)
  have hg : Monotone (fun n => LinearMap.range (g n)) := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨a, rfl⟩
    exact ⟨φ n a, Prod.ext (hL.compatible n a) (hf n a)⟩
  let D : Submodule ℂ (L × V) := ⨆ n, LinearMap.range (g n)
  have hD (x : L × V) : x ∈ D ↔ ∃ (n : ℕ) (a : A n), g n a = x :=
    Submodule.mem_iSup_of_directed _ hg.directed_le
  let e : D →ₗ[ℂ] L := (LinearMap.fst ℂ L V).comp D.subtype
  let p : D →ₗ[ℂ] V := (LinearMap.snd ℂ L V).comp D.subtype
  let incl (n : ℕ) (a : A n) : D := ⟨g n a, (hD _).2 ⟨n, a, rfl⟩⟩
  have he : DenseRange e := by
    apply hL.dense.mono
    intro x hx
    obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨incl n a, rfl⟩
  have hp : ∃ c : ℝ, ∀ x : D, ‖p x‖ ≤ c * ‖e x‖ := by
    refine ⟨C, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨n, a, ha⟩ := (hD x).1 hx
    change ‖x.2‖ ≤ C * ‖x.1‖
    rw [← ha]
    exact hb n a
  exact ⟨p.extendOfNorm e, fun n a => LinearMap.extendOfNorm_eq he hp (incl n a)⟩

end Stage

theorem OMA.solution : type_of% @OMA.S_mo_272965.main := by
  intro A T B L U V instA instT instB instL instU instV
  intro φ ι hL stageTensor limitTensor ψ hψ κ hV comparison hComparison
  let f (b : B) (n : ℕ) : A n →ₗ[ℂ] V :=
    (κ n : T n →ₗ[ℂ] V).comp
      ((stageTensor n).includeTensor : A n ⊗[ℂ] B →ₗ[ℂ] T n) |>.comp
      ((TensorProduct.mk ℂ (A n) B).flip b)
  have hf (b : B) (n : ℕ) (a : A n) :
      f b n a = κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) := rfl
  have hfCompat (b : B) (n : ℕ) (a : A n) : f b (n + 1) (φ n a) = f b n a := by
    rw [hf, hf, ← hψ, hV.compatible]
  have hExtend (b : B) : ∃ F : L →L[ℂ] V, ∀ n (a : A n), F (ι n a) = f b n a := by
    refine extendLinearCocone φ ι hL (f b) (hfCompat b) ‖b‖ (fun n a => ?_)
    rw [hf, mul_comm]
    exact tensorStageBound φ ι hL stageTensor ψ hψ κ hV.compatible n a b
  choose F hF using hExtend
  have hFStage (b : B) (n : ℕ) (a : A n) :
      F b (ι n a) = κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) :=
    (hF b n a).trans (hf b n a)
  let iStage : (Σ n, A n) → L := fun x => ι x.1 x.2
  have hd : DenseRange iStage := by
    apply hL.dense.mono
    intro x hx
    obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨⟨n, a⟩, rfl⟩
  have hMono : Monotone (fun n => Set.range (ι n)) := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨a, rfl⟩
    exact ⟨φ n a, hL.compatible n a⟩
  let G : B →ₗ[ℂ] L →ₗ[ℂ] V :=
    { toFun := fun b => (F b).toLinearMap
      map_add' := by
        intro b d
        apply LinearMap.ext
        intro a
        change F (b + d) a = F b a + F d a
        refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
        rintro ⟨n, x⟩
        change F (b + d) (ι n x) = F b (ι n x) + F d (ι n x)
        simp only [hFStage, TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro s b
        apply LinearMap.ext
        intro a
        change F (s • b) a = s • F b a
        refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
        rintro ⟨n, x⟩
        change F (s • b) (ι n x) = s • F b (ι n x)
        simp only [hFStage, TensorProduct.tmul_smul, map_smul] }
  -- Move both elements to one stage before checking multiplicativity.
  have hFMul (b d : B) (a c : L) : F (b * d) (a * c) = F b a * F d c := by
    refine hd.induction_on₂ (p := fun x y => F (b * d) (x * y) = F b x * F d y)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ a c
    rintro ⟨n, x⟩ ⟨m, y⟩
    let k := max n m
    obtain ⟨x', hx⟩ : ι n x ∈ Set.range (ι k) :=
      hMono (le_max_left n m) (Set.mem_range_self x)
    obtain ⟨y', hy⟩ : ι m y ∈ Set.range (ι k) :=
      hMono (le_max_right n m) (Set.mem_range_self y)
    change F (b * d) (ι n x * ι m y) = F b (ι n x) * F d (ι m y)
    rw [← hx, ← hy, ← map_mul (ι k), hFStage, hFStage, hFStage]
    simp only [← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
  have hFStar (b : B) (a : L) : F (star b) (star a) = star (F b a) := by
    refine hd.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨n, x⟩
    change F (star b) (star (ι n x)) = star (F b (ι n x))
    rw [← map_star (ι n), hFStage, hFStage, ← TensorProduct.star_tmul, map_star, map_star]
  let Q : L ⊗[ℂ] B →ₗ[ℂ] V := TensorProduct.lift G.flip
  have hQ (a : L) (b : B) : Q (a ⊗ₜ[ℂ] b) = F b a := rfl
  have hQMul (x y : L ⊗[ℂ] B) : Q (x * y) = Q x * Q y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul c d => simpa only [Algebra.TensorProduct.tmul_mul_tmul, hQ] using hFMul b d a c
  have hQStar (x : L ⊗[ℂ] B) : Q (star x) = star (Q x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | tmul a b => simpa only [TensorProduct.star_tmul, hQ] using hFStar b a
  let q : L ⊗[ℂ] B →⋆ₙₐ[ℂ] V :=
    { toFun := Q
      map_zero' := Q.map_zero
      map_add' := Q.map_add
      map_smul' := Q.map_smul
      map_mul' := hQMul
      map_star' := hQStar }
  have hq (a : L) (b : B) : q (a ⊗ₜ[ℂ] b) = F b a := hQ a b
  let j (n : ℕ) : A n ⊗[ℂ] B →ₗ[ℂ] L ⊗[ℂ] B :=
    TensorProduct.map (ι n : A n →ₗ[ℂ] L) LinearMap.id
  have hj (n : ℕ) (a : A n) (b : B) : j n (a ⊗ₜ[ℂ] b) = ι n a ⊗ₜ[ℂ] b :=
    TensorProduct.map_tmul _ _ _ _
  have hStage (n : ℕ) (z : A n ⊗[ℂ] B) :
      q (j n z) = κ n ((stageTensor n).includeTensor z) ∧
        limitTensor.includeTensor (j n z) = comparison (κ n ((stageTensor n).includeTensor z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [hj, hq, hFStage, hComparison]; exact ⟨rfl, rfl⟩
    | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
  have hNormStage (n : ℕ) (x : T n) : ‖κ n x‖ = ‖comparison (κ n x)‖ := by
    refine (stageTensor n).dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro z
    refine le_antisymm ?_ (NonUnitalStarAlgHom.norm_apply_le comparison _)
    simpa only [(hStage n z).1, (hStage n z).2] using limitTensor.maximal V q (j n z)
  have hNorm (x : V) : ‖x‖ = ‖comparison x‖ := by
    refine hV.dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
    intro y hy
    obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.1 hy
    exact hNormStage n a
  intro x y hxy
  apply sub_eq_zero.mp
  simpa [map_sub, hxy] using hNorm (x - y)
