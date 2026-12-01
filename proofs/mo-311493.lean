import OMAStatements.S_mo_311493

/-!
Disproof. The super Jordan braiding on a 2-dimensional space, with basis `e₀, e₁`,
`c (eᵢ ⊗ e₀) = -e₀ ⊗ eᵢ` and `c (eᵢ ⊗ e₁) = (-e₁ + e₀) ⊗ eᵢ`, is invertible and satisfies the
braid relation. For `n = 2`, `ш₂ = (1 + c) / 2`, and the vector `e₀ ⊗ e₁ + e₁ ⊗ e₀` lies in the
kernel of `ш₂²` but not in the kernel of `ш₂`.
-/

namespace OMA.P311493

open OMA.S_mo_311493

/-- The super Jordan braiding over `ℤ`. -/
def cZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := fun p q =>
  if p.2 = q.1 then (if p.1 = q.2 then -1 else 0) + (if q.2 = 1 ∧ p.1 = 0 then 1 else 0) else 0

/-- Its inverse over `ℤ`. -/
def dZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := fun p q =>
  if (p = (0, 0) ∧ q = (0, 0)) ∨ (p = (0, 0) ∧ q = (1, 0)) ∨ (p = (0, 1) ∧ q = (1, 0)) ∨
      (p = (1, 0) ∧ q = (0, 1)) ∨ (p = (1, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (1, 1))
  then -1 else 0

theorem cZ_dZ : cZ * dZ = 1 := by decide

theorem dZ_cZ : dZ * cZ = 1 := by decide

noncomputable def c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := cZ.map (Int.castRingHom ℂ)

theorem braidAt_map {n : ℕ} (i : ℕ) :
    braidAt (n := n) c i = (braidAt (n := n) cZ i).map (Int.castRingHom ℂ) := by
  ext u w
  simp only [braidAt, c, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem braidZ :
    braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 =
      braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 := by
  decide +kernel

theorem c_unit : IsUnit c :=
  (show IsUnit cZ from ⟨⟨cZ, dZ, cZ_dZ, dZ_cZ⟩, rfl⟩).map (Int.castRingHom ℂ).mapMatrix

theorem c_braid :
    braidAt (n := 3) c 0 * braidAt (n := 3) c 1 * braidAt (n := 3) c 0 =
      braidAt (n := 3) c 1 * braidAt (n := 3) c 0 * braidAt (n := 3) c 1 := by
  simp only [braidAt_map, ← Matrix.map_mul, braidZ]

theorem adjSwap_two : adjSwap 2 0 = Equiv.swap 0 1 := by decide

theorem lift_one : lift c 2 1 = 1 := by
  have hw : IsReducedWord 2 1 [] := ⟨⟨by simp, by simp⟩, fun l' _ => by simp⟩
  have hs := Classical.epsilon_spec (p := IsReducedWord 2 1) ⟨_, hw⟩
  have hl : Classical.epsilon (IsReducedWord 2 1) = [] := by
    have := hs.2 [] hw.1
    simpa using this
  simp [lift, hl]

theorem lift_swap : lift c 2 (Equiv.swap 0 1) = braidAt (n := 2) c 0 := by
  have hw : IsReducedWord 2 (Equiv.swap 0 1) [0] := by
    refine ⟨⟨by simp, by simp [adjSwap_two]⟩, fun l' hl' => ?_⟩
    rcases l' with _ | ⟨a, l'⟩
    · exfalso
      have := hl'.2
      simp at this
      exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) this) (by decide)
    · simp
  have hs := Classical.epsilon_spec (p := IsReducedWord 2 (Equiv.swap 0 1)) ⟨_, hw⟩
  have hl : Classical.epsilon (IsReducedWord 2 (Equiv.swap 0 1)) = [0] := by
    set l := Classical.epsilon (IsReducedWord 2 (Equiv.swap 0 1)) with hlx
    have hlen := hs.2 [0] hw.1
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exfalso
      have := hs.1.2
      simp at this
      exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) this) (by decide)
    · have ha := hs.1.1 a (by simp)
      have : a = 0 := by omega
      rw [this]
    · simp at hlen
  simp [lift, hl]

theorem univ_perm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

/-- `2 • ш₂ = 1 + c` over `ℤ`. -/
def MZ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ := 1 + braidAt (n := 2) cZ 0

def xZ : (Fin 2 → Fin 2) → ℤ := fun u => if u 0 = u 1 then 0 else 1

theorem MZ_sq : (MZ * MZ).mulVec xZ = 0 := by decide +kernel

theorem MZ_ne : MZ.mulVec xZ ≠ 0 := by decide +kernel

theorem shuffle_two : shuffle c 2 = ((2 : ℂ)⁻¹) • MZ.map (Int.castRingHom ℂ) := by
  rw [shuffle, univ_perm, Finset.sum_pair (by decide), lift_one, lift_swap, MZ, Matrix.map_add _ (map_add _),
    Matrix.map_one _ (by simp) (by simp), braidAt_map]
  norm_num

end OMA.P311493

open OMA.S_mo_311493 OMA.P311493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311493.main) := by
  intro h
  have key := (h 2 c c_unit c_braid 2 (fun u => ((xZ u : ℤ) : ℂ))).2
  have cast : ∀ (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ),
      (M.map (Int.castRingHom ℂ)).mulVec (fun u => ((xZ u : ℤ) : ℂ)) =
        fun u => ((M.mulVec xZ u : ℤ) : ℂ) := by
    intro M
    funext u
    exact (RingHom.map_mulVec (Int.castRingHom ℂ) M xZ u).symm
  rw [shuffle_two, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, sq (MZ.map (Int.castRingHom ℂ)), ← Matrix.map_mul,
    cast, cast, MZ_sq] at key
  apply MZ_ne
  have := key (by funext u; simp)
  funext u
  have hu := congrFun this u
  simp at hu
  exact_mod_cast hu
