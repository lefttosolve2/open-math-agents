import OMAStatements.S_mo_467718

open OMA.S_mo_467718

namespace OMA.MO467718

private theorem homologySize_eq {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (d : V →ₗ[K] V) :
    homologySize d = 2 * Module.finrank K d.ker := by
  let e : (d.ker × V) ≃ₗ[K] (epsilonDiff d).ker :=
    { toFun := fun v => ⟨(v.1.val, v.2), by
        change (0, d v.1.val) = (0, 0)
        rw [LinearMap.mem_ker.mp v.1.property]⟩
      invFun := fun v => (⟨v.val.1, by
        have h := LinearMap.mem_ker.mp v.property
        exact LinearMap.mem_ker.mpr (congrArg Prod.snd h)⟩, v.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank K (epsilonDiff d).ker =
      Module.finrank K d.ker + Module.finrank K V := by
    rw [← e.finrank_eq, Module.finrank_prod]
  have hr := (epsilonDiff d).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, hker] at hr
  unfold homologySize
  omega

private theorem grid_kernel_le (n : ℕ) :
    Module.finrank K (gridDiff n).ker ≤ n + 1 := by
  let evalLast : (gridDiff n).ker →ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun f => f.val (Fin.last n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective evalLast := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.2
    intro f hf
    apply Subtype.ext
    have hgrid := LinearMap.mem_ker.mp f.property
    have hlast : f.val (Fin.last n) = 0 := hf
    have step : ∀ y : ℕ, ∀ j : Fin (n + 1), j.val = y →
        ∀ i : Fin (n + 1), f.val i j = 0 := by
      intro y
      induction y with
      | zero =>
        intro j hj i
        by_cases h : i.val = n
        · have hi : i = Fin.last n := Fin.ext h
          rw [hi]
          exact congrFun hlast j
        · let i' : Fin (n + 1) := ⟨i.val + 1, by omega⟩
          have hi' : 0 < i'.val := by dsimp [i']; omega
          have he := congrFun (congrFun hgrid i') j
          change ((if hx : 0 < i'.val then f.val ⟨i'.val - 1, by omega⟩ j else 0) +
            (if hy : 0 < j.val then f.val i' ⟨j.val - 1, by omega⟩ else 0)) = 0 at he
          have prev : (⟨i'.val - 1, by omega⟩ : Fin (n + 1)) = i := by
            apply Fin.ext
            simp [i']
          simpa [hi', hj, prev] using he
      | succ y ih =>
        intro j hj i
        by_cases h : i.val = n
        · have hi : i = Fin.last n := Fin.ext h
          rw [hi]
          exact congrFun hlast j
        · let i' : Fin (n + 1) := ⟨i.val + 1, by omega⟩
          have hi' : 0 < i'.val := by dsimp [i']; omega
          have hj' : 0 < j.val := by omega
          have he := congrFun (congrFun hgrid i') j
          change ((if hx : 0 < i'.val then f.val ⟨i'.val - 1, by omega⟩ j else 0) +
            (if hy : 0 < j.val then f.val i' ⟨j.val - 1, by omega⟩ else 0)) = 0 at he
          have prev : (⟨i'.val - 1, by omega⟩ : Fin (n + 1)) = i := by
            apply Fin.ext
            simp [i']
          have hsmall : f.val i' ⟨j.val - 1, by omega⟩ = 0 :=
            ih _ (by simp [hj]) i'
          simpa [hi', hj', prev, hsmall] using he
    ext i j
    exact step j.val j rfl i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

private theorem periodic_kernel_ge (n : ℕ) :
    n + 1 ≤ Module.finrank K (periodicDiff n).ker := by
  let diagonal : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K × K) :=
    { toFun := fun f x => (f x, f x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz (f : Fin (n + 1) → K) : diagonal f ∈ (periodicDiff n).ker := by
    apply LinearMap.mem_ker.mpr
    ext x <;> dsimp [periodicDiff, diagonal] <;> split_ifs <;>
      simp [← two_mul, show (2 : K) = 0 by decide]
  let e := diagonal.codRestrict (periodicDiff n).ker hz
  have hi : Function.Injective e := by
    intro f g h
    funext x
    exact congrArg (fun v : (periodicDiff n).ker => (v.val x).1) h
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end OMA.MO467718

open OMA.MO467718

theorem OMA.solution : type_of% @OMA.S_mo_467718.main := by
  intro B i hi
  let n := 2 * i - 1
  have hn : n + 1 = 2 * i := by dsimp [n]; omega
  change homologySize (gridDiff n) + B < i * homologySize (periodicDiff n)
  rw [homologySize_eq, homologySize_eq]
  have hg := grid_kernel_le n
  have hp := periodic_kernel_ge n
  have step : 2 * (n + 1) + B < i * (2 * (n + 1)) := by
    have ht : 2 ≤ i := by omega
    exact lt_of_lt_of_le (by omega : 2 * (n + 1) + B < 2 * (2 * (n + 1)))
      (Nat.mul_le_mul_right _ ht)
  exact lt_of_lt_of_le (lt_of_le_of_lt (by omega) step)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp))
