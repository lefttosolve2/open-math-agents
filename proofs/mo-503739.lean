import OMAStatements.S_mo_503739


namespace Sol503739
open OMA.S_mo_503739

theorem sol : ∀ (L M : Type*) [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M]
    (G : Subgroup (L ≃ₗ[ℝ] L)) [Finite G]
    (preservesBracket : ∀ (g : G) (x y : L), g.val ⁅x, y⁆ = ⁅g.val x, g.val y⁆),
    let K := fixedSubalgebra G preservesBracket
    ∃ res : ∀ n, Cochain L M n →ₗ[ℝ] Cochain K M n,
      (∀ n, Function.Surjective (res n)) ∧
      (∀ n (f : Cochain L M n) (x : Fin n → K),
        res n f x = f (fun i => (x i : L))) ∧
      (∀ n (f : Cochain L M n) (x : Fin (n + 1) → K),
        differential n (res n f) x = differential n f (fun i => (x i : L))) := by
  intro L M _ _ _ _ _ _ G _ pb K
  let ι : K →ₗ[ℝ] L := (K.incl : K →ₗ[ℝ] L)
  have hι : ∀ y : K, ι y = (y : L) := fun _ => rfl
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective ι (by
    rw [LinearMap.ker_eq_bot]; intro a b h; exact Subtype.ext h)
  have hP' : ∀ y : K, P (y : L) = y := fun y => LinearMap.congr_fun hP y
  have hcons : ∀ (n : ℕ) (a : K) (t : Fin n → K),
      (fun i : Fin (n+1) => (((Fin.cons a t : Fin (n+1) → K) i : K) : L)) =
        (Fin.cons (a : L) (fun i => (t i : L)) : Fin (n+1) → L) := by
    intro n a t; funext i; refine Fin.cases rfl (fun j => rfl) i
  refine ⟨fun n => { toFun := fun f => f.compLinearMap ι, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
  · intro f g; ext x; simp
  · intro c f; ext x; simp
  · intro n g
    refine ⟨g.compLinearMap P, ?_⟩
    ext x
    simp [hι, hP']
  · intro n f x
    rfl
  · intro n f x
    cases n with
    | zero =>
      simp [differential, actionSum, LieSubalgebra.coe_bracket_of_module, hι]
    | succ n =>
      simp [differential, actionSum, bracketSum, LieSubalgebra.coe_bracket_of_module, hι, hcons,
        LieSubalgebra.coe_bracket]

end Sol503739

theorem OMA.solution : type_of% @OMA.S_mo_503739.main := Sol503739.sol
