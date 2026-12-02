import OMAStatements.S_mo_261006
import Mathlib


open Matrix in
theorem sp_central_sq {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℂ)
    (hc : ∀ g ∈ Matrix.symplecticGroup (Fin n) ℂ, M * g = g * M) : M * M = 1 := by
  let d : Fin n ⊕ Fin n → ℂ :=
    Sum.elim (fun k => (2:ℂ) ^ (k.val + 1)) (fun k => ((2:ℂ) ^ (k.val + 1))⁻¹)
  have hd : Function.Injective d := by
    have h2 : ∀ m : ℕ, (2:ℂ) ^ m = ((2 ^ m : ℕ) : ℂ) := by intro m; push_cast; rfl
    have hne : ∀ a b : ℕ, (2:ℂ) ^ (a + 1) ≠ ((2:ℂ) ^ (b + 1))⁻¹ := by
      intro a b h
      have h1 : (2:ℂ) ^ (a + 1) * (2:ℂ) ^ (b + 1) = 1 := by
        rw [h]; exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
      rw [← pow_add, h2] at h1
      have h3 : 2 ^ (a + 1 + (b + 1)) = 1 := by exact_mod_cast h1
      have h4 := Nat.one_lt_two_pow (n := a + 1 + (b + 1)) (by omega)
      omega
    have hinj : ∀ a b : ℕ, (2:ℂ) ^ (a + 1) = (2:ℂ) ^ (b + 1) → a = b := by
      intro a b h
      rw [h2, h2] at h
      have h3 : 2 ^ (a + 1) = 2 ^ (b + 1) := by exact_mod_cast h
      have := Nat.pow_right_injective (le_refl 2) h3
      omega
    intro x y hxy
    rcases x with a | a <;> rcases y with b | b <;> simp only [d, Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl (Fin.ext (hinj _ _ hxy))
    · exact absurd hxy (hne _ _)
    · exact absurd hxy.symm (hne _ _)
    · exact congrArg Sum.inr (Fin.ext (hinj _ _ (inv_injective hxy)))
  have hD : diagonal d ∈ symplecticGroup (Fin n) ℂ := by
    rw [SymplecticGroup.mem_iff]
    ext i j
    rcases i with a | a <;> rcases j with b | b <;>
      simp [J, d, diagonal_transpose, Matrix.one_apply]
    all_goals split_ifs with h <;> simp [h]
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun (hc _ hD) i) j
    simp only [mul_diagonal, diagonal_mul] at h
    have : M i j * (d j - d i) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.mp h1).symm (fun e => hij (hd e))
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1
  have hU : fromBlocks 1 S 0 1 ∈ symplecticGroup (Fin n) ℂ := by
    rw [SymplecticGroup.mem_iff]
    ext i j
    rcases i with a | a <;> rcases j with b | b <;>
      simp [J, S, fromBlocks_transpose, fromBlocks_multiply, Matrix.one_apply]
  have hdiag : ∀ a b : Fin n, M (Sum.inl a) (Sum.inl a) = M (Sum.inr b) (Sum.inr b) := by
    intro a b
    have h := congrFun (congrFun (hc _ hU) (Sum.inl a)) (Sum.inr b)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂] at h
    rw [Finset.sum_eq_single a, Finset.sum_eq_zero, Finset.sum_eq_zero,
      Finset.sum_eq_single b] at h
    · simpa [S] using h
    all_goals first
      | (intro x _ hx; simp [hoff (Sum.inl a) (Sum.inl x) (fun e => hx (Sum.inl_injective e).symm)]; done)
      | (intro x _ hx; simp [hoff (Sum.inr x) (Sum.inr b) (fun e => hx (Sum.inr_injective e))]; done)
      | (intro x _; simp [hoff _ _ (Sum.inl_ne_inr (a := a) (b := x))]; done)
      | (intro x _; simp [hoff (Sum.inl x) (Sum.inr b) Sum.inl_ne_inr]; done)
      | simp
  set z : Fin n := ⟨0, hn⟩
  set c := M (Sum.inr z) (Sum.inr z)
  have hMc : M = c • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases i with a | a
      · simp [Matrix.one_apply, c, hdiag a z]
      · simp [Matrix.one_apply, c, ← hdiag z a, hdiag z z]
    · simp [Matrix.one_apply, hij, hoff i j hij]
  rw [SymplecticGroup.mem_iff, hMc] at hM
  have h1 := congrFun (congrFun hM (Sum.inr z)) (Sum.inl z)
  simp [J, Matrix.one_apply] at h1
  rw [hMc, smul_mul_smul_comm, one_mul]
  rw [h1, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_261006.main := by
  intro n
  constructor
  · rintro ⟨ψ⟩
    by_contra hn0
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hz : (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) ∈
        OMA.S_mo_261006.Herm n := by
      change Matrix.conjTranspose _ * _ * _ = _
      simp [Matrix.conjTranspose_smul, smul_smul]
    let z : OMA.S_mo_261006.Herm n := ⟨_, hz⟩
    let w := ψ.symm z
    have hcen : ∀ g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
        g ∈ Matrix.symplecticGroup (Fin n) ℂ → w.1 * g = g * w.1 := by
      intro g hg
      have e1 : ψ.symm z * ⟨g, hg⟩ = ⟨g, hg⟩ * ψ.symm z := by
        apply ψ.injective
        rw [map_mul, map_mul, ψ.apply_symm_apply]
        apply Subtype.ext
        change (Complex.I • (1 : Matrix _ _ ℂ)) * _ = _ * (Complex.I • (1 : Matrix _ _ ℂ))
        rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      exact congrArg Subtype.val e1
    have hsq := sp_central_sq hn _ w.2 hcen
    have hw : w * w = 1 := Subtype.ext hsq
    have hzz : z * z = 1 := by
      have := congrArg ψ hw
      rw [map_mul, map_one] at this
      simpa [w] using this
    have hval := congrArg (fun x : OMA.S_mo_261006.Herm n => x.1 (Sum.inl (⟨0, hn⟩ : Fin n)) (Sum.inl (⟨0, hn⟩ : Fin n))) hzz
    simp [z, smul_smul] at hval
    norm_num at hval
  · rintro rfl
    refine ⟨
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => Subtype.ext (by ext i; exact (IsEmpty.false i).elim)
        right_inv := fun x => Subtype.ext (by ext i; exact (IsEmpty.false i).elim)
        map_mul' := fun x y => Subtype.ext (by ext i; exact (IsEmpty.false i).elim) }⟩

