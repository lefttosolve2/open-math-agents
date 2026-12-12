import OMAStatements.S_mo_338452

open OMA.S_mo_338452 MeasureTheory
open scoped ComplexConjugate Matrix

universe u

private theorem scalar_idempotent {m : ℕ} [NeZero m] {A : Block m}
    (hc : ∀ B : Block m, Commute A B) (hid : A * A = A) : A = 0 ∨ A = 1 := by
  obtain ⟨a, rfl⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => (hc _).symm)
  have ha : a * a = a := by
    have h := congrArg (fun X : Block m => X 0 0) hid
    simpa [← map_mul, Matrix.scalar_apply] using h
  have h : a * (a - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · simp [h0]
  · simp [sub_eq_zero.mp h1]

private def E {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : Blocks d :=
  Pi.single i 1

private theorem E_mul {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (x : Blocks d) :
    E d i * x = Pi.single i (x i) := by
  ext j a b
  by_cases hij : j = i
  · subst j
    simp [E]
  · simp [E, Pi.single_eq_of_ne hij]

private theorem mul_E {n : ℕ} (d : Fin n → ℕ) (i : Fin n) (x : Blocks d) :
    x * E d i = Pi.single i (x i) := by
  ext j a b
  by_cases hij : j = i
  · subst j
    simp [E]
  · simp [E, Pi.single_eq_of_ne hij]

private theorem map_E_idem {n : ℕ} {d : Fin n → ℕ} (f : Blocks d ≃ₐ[ℂ] Blocks d)
    (i j : Fin n) : f (E d i) j * f (E d i) j = f (E d i) j := by
  change (f (E d i) * f (E d i)) j = _
  rw [← map_mul, E_mul]
  simp [E]

private theorem map_E_commutes {n : ℕ} {d : Fin n → ℕ} (f : Blocks d ≃ₐ[ℂ] Blocks d)
    (i j : Fin n) (y : Block (d j)) : Commute (f (E d i) j) y := by
  obtain ⟨x, hx⟩ := f.surjective (Pi.single j y : Blocks d)
  have hcoord : f x j = y := by simpa using congrFun hx j
  rw [← hcoord]
  change (f (E d i) * f x) j = (f x * f (E d i)) j
  rw [← map_mul, ← map_mul, E_mul, mul_E]

private theorem map_E_exists {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i))
    (f : Blocks d ≃ₐ[ℂ] Blocks d) (j : Fin n) : ∃ i, f (E d i) j = 1 := by
  classical
  have := hd j
  by_contra! h
  have hz (i : Fin n) : f (E d i) j = 0 :=
    (scalar_idempotent (map_E_commutes f i j) (map_E_idem f i j)).resolve_right (h i)
  have hsum : (∑ i, E d i) = (1 : Blocks d) := by
    funext i
    simp [E, Finset.sum_apply]
  have h1 := congrArg (fun a : Blocks d => f a j) hsum
  simp only [map_sum, Finset.sum_apply, hz, Finset.sum_const_zero, map_one, Pi.one_apply] at h1
  exact zero_ne_one h1

private theorem acts_on_block {n : ℕ} {d : Fin n → ℕ} (f : Blocks d ≃ₐ[ℂ] Blocks d)
    {i j : Fin n} (h : f (E d i) j = 1) (x : Blocks d) :
    f (Pi.single i (x i)) j = f x j := by
  rw [← E_mul, map_mul]
  change (f (E d i) j) * f x j = f x j
  rw [h, one_mul]

private theorem indices_inverse {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i))
    (f : Blocks d ≃ₐ[ℂ] Blocks d) (τ ρ : Fin n → Fin n)
    (hf : ∀ j, f (E d (τ j)) j = 1) (hg : ∀ i, f.symm (E d (ρ i)) i = 1)
    (j : Fin n) : ρ (τ j) = j := by
  classical
  have := hd j
  by_contra hne
  have h0 : f.symm (E d j) (τ j) = 0 := by
    rw [← acts_on_block f.symm (hg (τ j)) (E d j)]
    simp [E, Pi.single_eq_of_ne hne]
  have h := acts_on_block f (hf j) (f.symm (E d j))
  rw [h0, Pi.single_zero, map_zero] at h
  exact zero_ne_one (h.trans (by simp [E]))

private noncomputable def blockEquiv {n : ℕ} {d : Fin n → ℕ}
    (f : Blocks d ≃ₐ[ℂ] Blocks d) {i j : Fin n}
    (hf : f (E d i) j = 1) (hg : f.symm (E d j) i = 1) :
    Block (d i) ≃ₐ[ℂ] Block (d j) where
  toFun a := f (Pi.single i a) j
  invFun a := f.symm (Pi.single j a) i
  left_inv a := by
    change f.symm (Pi.single j (f (Pi.single i a) j)) i = a
    rw [acts_on_block f.symm hg (f (Pi.single i a))]
    simp
  right_inv a := by
    change f (Pi.single i (f.symm (Pi.single j a) i)) j = a
    rw [acts_on_block f hf (f.symm (Pi.single j a))]
    simp
  map_mul' a b := by
    rw [Pi.single_mul, map_mul]
    rfl
  map_add' a b := by
    rw [Pi.single_add, map_add]
    rfl
  commutes' c := by
    change f (Pi.single i ((algebraMap ℂ (Blocks d) c) i)) j =
      (algebraMap ℂ (Blocks d) c) j
    rw [acts_on_block f hf (algebraMap ℂ (Blocks d) c), AlgEquiv.commutes]

private theorem classify {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, NeZero (d i))
    (f : Blocks d ≃ₐ[ℂ] Blocks d) : ByBlocks d f := by
  classical
  choose τ hf using map_E_exists hd f
  choose ρ hg using map_E_exists hd f.symm
  have hl := indices_inverse hd f τ ρ hf hg
  have hr := indices_inverse hd f.symm ρ τ hg hf
  let σ : Equiv.Perm (Fin n) := ⟨τ, ρ, hl, hr⟩
  let block (j : Fin n) : Block (d (σ j)) ≃ₐ[ℂ] Block (d j) :=
    blockEquiv f (hf j) (by
      change f.symm (E d j) (τ j) = 1
      simpa only [hl] using hg (τ j))
  let φ (j : Fin n) := (asEnd (d (σ j))).symm.trans ((block j).trans (asEnd (d j)))
  have hex (j : Fin n) : ∃ T : Vec (d (σ j)) ≃ₗ[ℂ] Vec (d j),
      φ j = T.conjAlgEquiv ℂ := (φ j).eq_linearEquivConjAlgEquiv
  choose T hT using hex
  refine ⟨σ, T, ?_, ?_⟩
  · intro j
    simpa [Vec] using (T j).finrank_eq
  · intro x j
    have h := DFunLike.congr_fun (hT j) (asEnd (d (σ j)) (x (σ j)))
    change asEnd (d j) ((block j) ((asEnd (d (σ j))).symm
      (asEnd (d (σ j)) (x (σ j))))) = _ at h
    rw [AlgEquiv.symm_apply_apply] at h
    have hblock : block j (x (σ j)) = f x j := by
      change f (Pi.single (τ j) (x (τ j))) j = f x j
      exact acts_on_block f (hf j) x
    rwa [hblock] at h

private theorem blocks_exist : BlocksExist := by
  intro n d σ T
  let e := AlgEquiv.piCongrLeft' ℂ (fun i => Block (d i)) σ.symm
  let b (j : Fin n) : Block (d (σ j)) ≃ₐ[ℂ] Block (d j) :=
    (asEnd (d (σ j))).trans (((T j).conjAlgEquiv ℂ).trans (asEnd (d j)).symm)
  refine ⟨e.trans (AlgEquiv.piCongrRight b), ?_⟩
  intro x j
  change asEnd (d j) ((asEnd (d j)).symm
    ((T j).conjAlgEquiv ℂ (asEnd (d (σ j)) (x (σ j))))) = _
  rw [AlgEquiv.apply_symm_apply]


private theorem compact_averaging : Averaging.{u} := by
  intro H _ _ _ _ _ _ _ μ _ _ m ρ hρ
  let F (x y : Vec m) (g : H) : ℂ := star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ y)
  have hF (x y : Vec m) : Integrable (F x y) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    dsimp only [F, Matrix.mulVec]
    fun_prop
  refine ⟨fun x y => ∫ g, F x y g ∂μ, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with g
    exact Matrix.star_dotProduct _ _
  · intro x y z c
    have h (g : H) : F x (c • y + z) g = c * F x y g + F x z g := by
      simp [F, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul]
    simp_rw [h]
    rw [integral_add ((hF x y).const_mul c) (hF x z), integral_const_mul]
  · intro x hx
    change 0 < RCLike.re (∫ g, F x x g ∂μ)
    rw [← integral_re (hF x x)]
    have hpos (g : H) : 0 < RCLike.re (F x x g) := by
      have hn : ρ g *ᵥ x ≠ 0 := by
        intro hz
        apply hx
        calc
          x = (ρ g⁻¹ * ρ g) *ᵥ x := by rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
      change 0 < (star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x)).re
      have hre (z : ℂ) : (star z * z).re = Complex.normSq z := by
        change (conj z * z).re = Complex.normSq z
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, hre]
      obtain ⟨i, hi⟩ : ∃ i, (ρ g *ᵥ x) i ≠ 0 := by simpa [funext_iff] using hn
      exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i,
        Complex.normSq_pos.mpr hi⟩
    apply (integral_pos_iff_support_of_nonneg (fun g => (hpos g).le) (hF x x).re).mpr
    have hs : Function.support (fun g => (F x x g).re) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun g => (hpos g).ne'
    change 0 < μ (Function.support (fun g => (F x x g).re))
    rw [hs, measure_univ]
    exact zero_lt_one
  · intro g x y
    have h (t : H) : F (ρ g *ᵥ x) (ρ g *ᵥ y) t = F x y (t * g) := by
      simp [F, Matrix.mulVec_mulVec, map_mul]
    simp_rw [h]
    exact integral_mul_right_eq_self (F x y) g

theorem OMA.solution : type_of% @OMA.S_mo_338452.main := by
  refine ⟨compact_averaging, blocks_exist, ?_⟩
  intro G _ _
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    ℂ (MonoidAlgebra ℂ G)
  exact ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, classify d hd⟩

