import OMAStatements.S_arxiv_2309_16187
import Mathlib

/-!
# Rank of the Chevalley lattice (arXiv:2309.16187)

Constructs an explicit `ℤ`-linear isomorphism between `(augmentation n).ker` and
`Fin (n - 1) → ℤ` by dropping the index `0`, dualizes it to a `ℤ`-linear equivalence
`Module.Dual ℤ (augmentation n).ker ≃ₗ[ℤ] (Fin (n - 1) → ℤ)`, and deduces that its
`ℤ`-rank equals `n - 1`.
-/

open scoped BigOperators

private def idxEquiv (n : ℕ) (hn : 0 < n) : Option (Fin (n - 1)) ≃ Fin n where
  toFun
    | none => ⟨0, hn⟩
    | some i => ⟨i.val + 1, by omega⟩
  invFun j := if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
  left_inv x := by
    rcases x with _ | i <;> simp
  right_inv j := by
    by_cases h : j.val = 0 <;> simp [h, Fin.ext_iff]
    omega

private lemma sum_fin_split (n : ℕ) (hn : 0 < n) (f : Fin n → ℤ) :
    ∑ j : Fin n, f j = f ⟨0, hn⟩ + ∑ i : Fin (n - 1), f ⟨i.val + 1, by omega⟩ := by
  rw [← Equiv.sum_comp (idxEquiv n hn), Fintype.sum_option]
  rfl

private def kerEquiv (n : ℕ) (hn : 0 < n) :
    (OMA.S_arxiv_2309_16187.augmentation n).ker ≃ₗ[ℤ] (Fin (n - 1) → ℤ) where
  toFun x i := x.1 ⟨i.val + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    ⟨fun j => if h : j.val = 0 then -(∑ i : Fin (n - 1), y i) else y ⟨j.val - 1, by omega⟩, by
      rw [LinearMap.mem_ker]
      change ∑ j : Fin n, _ = 0
      rw [sum_fin_split n hn]
      simp⟩
  left_inv x := by
    ext j
    by_cases h : j.val = 0
    · have hx : ∑ k : Fin n, x.1 k = 0 := x.2
      rw [sum_fin_split n hn] at hx
      have hj : j = ⟨0, hn⟩ := Fin.ext h
      subst hj
      simp only [↓reduceDIte]
      linarith
    · simp only [h, ↓reduceDIte]
      exact congrArg x.1 (Fin.ext (by dsimp; omega))
  right_inv y := by
    ext i
    simp

private def dualEquiv (n : ℕ) (hn : 0 < n) :
    Module.Dual ℤ (OMA.S_arxiv_2309_16187.augmentation n).ker ≃ₗ[ℤ] (Fin (n - 1) → ℤ) :=
  let e := kerEquiv n hn
  { toFun := fun φ i => φ (e.symm (Pi.single i 1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun v =>
      { toFun := fun x => ∑ i : Fin (n - 1), v i * e x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
    left_inv := fun φ => by
      ext x
      change (∑ i : Fin (n - 1), φ (e.symm (Pi.single i 1)) * e x i) = φ x
      have hex : e x = ∑ i : Fin (n - 1), e x i • Pi.single i (1 : ℤ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hx : x = ∑ i : Fin (n - 1), e x i • e.symm (Pi.single i 1) := by
        calc x = e.symm (e x) := (e.symm_apply_apply x).symm
          _ = e.symm (∑ i : Fin (n - 1), e x i • Pi.single i (1 : ℤ)) := by
            conv_lhs => rw [hex]
          _ = ∑ i : Fin (n - 1), e x i • e.symm (Pi.single i 1) := by
            simp only [map_sum, LinearEquiv.map_smul]
      conv_rhs => rw [hx]
      simp [map_sum, map_smul, mul_comm]
    right_inv := fun v => by
      ext i
      change (∑ j : Fin (n - 1), v j * e (e.symm (Pi.single i 1)) j) = v i
      simp [e.apply_symm_apply, Pi.single_apply] }

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  refine ⟨⟨dualEquiv n hn⟩, ?_⟩
  rw [(dualEquiv n hn).finrank_eq]
  simp
