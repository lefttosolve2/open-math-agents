import OMAStatements.S_mo_301111
import Mathlib

namespace P301111

open Matrix OMA.S_mo_301111

lemma qpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) {x : Fin n → ℤ}
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_pos hx

lemma qnonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) (x : Fin n → ℤ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.posSemidef.dotProduct_mulVec_nonneg x

lemma bsymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) (u v : Fin n → ℤ) :
    v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  have h : Aᵀ = A := by
    have := hA.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

lemma cs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) (u v : Fin n → ℤ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hq := qpos hA hv
  have h0 := qnonneg hA ((v ⬝ᵥ (A *ᵥ v)) • u - (u ⬝ᵥ (A *ᵥ v)) • v)
  have hs := bsymm hA u v
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hs] at h0
  have : 0 ≤ (v ⬝ᵥ (A *ᵥ v)) * ((u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2) := by
    nlinarith
  have := (mul_nonneg_iff_of_pos_left hq).1 this
  linarith

lemma shell_finite {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) (d : ℤ) :
    {y : Fin n → ℤ | y ⬝ᵥ (A *ᵥ y) = d}.Finite := by
  let c : Fin n → ℤ := fun k => d * (Pi.single k 1 ⬝ᵥ (A *ᵥ Pi.single k 1))
  have hfin : (Set.Icc (-c) c).Finite := Set.finite_Icc _ _
  have hinj : Set.InjOn (fun y : Fin n → ℤ => y ᵥ* A) ((fun y : Fin n → ℤ => y ᵥ* A) ⁻¹' Set.Icc (-c) c) := by
    intro y _ y' _ h
    simp only at h
    have h1 : (y - y') ᵥ* A = 0 := by rw [Matrix.sub_vecMul, h, sub_self]
    have h2 : (y - y') ⬝ᵥ (A *ᵥ (y - y')) = 0 := by
      rw [Matrix.dotProduct_mulVec, h1, zero_dotProduct]
    by_contra hne
    have := qpos hA (sub_ne_zero.mpr hne)
    omega
  refine (hfin.preimage hinj).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  simp only [Set.mem_preimage, Set.mem_Icc]
  have key : ∀ k, |(y ᵥ* A) k| ≤ c k := by
    intro k
    have e : (y ᵥ* A) k = y ⬝ᵥ (A *ᵥ Pi.single k 1) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_single_one]
    have h := cs hA y (Pi.single k 1)
    rw [← e, hy] at h
    have : |(y ᵥ* A) k| ≤ ((y ᵥ* A) k) ^ 2 := by
      rcases eq_or_ne ((y ᵥ* A) k) 0 with h0 | h0
      · simp [h0]
      · rw [sq, ← abs_mul_abs_self]
        exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h0)
    exact this.trans h
  constructor
  · intro k
    have := key k
    simp only [Pi.neg_apply]
    rw [abs_le] at this
    linarith [this.1]
  · intro k
    exact (abs_le.mp (key k)).2

lemma digits : ∀ (n : ℕ) (c : Fin n → ℤ) (M : ℤ), (∀ j, |c j| < M) →
    ∑ j, c j * M ^ (j : ℕ) = 0 → ∀ j, c j = 0 := by
  intro n
  induction n with
  | zero => intro c M _ _ j; exact j.elim0
  | succ n ih =>
    intro c M hc hs
    rw [Fin.sum_univ_succ] at hs
    have hM : 0 < M := lt_of_le_of_lt (abs_nonneg _) (hc 0)
    have hs' : c 0 + M * ∑ j : Fin n, c j.succ * M ^ (j : ℕ) = 0 := by
      rw [← hs, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have h0 : c 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hc 0)
      exact ⟨-∑ j : Fin n, c j.succ * M ^ (j : ℕ), by linarith⟩
    rw [h0, zero_add] at hs'
    have hr : ∑ j : Fin n, c j.succ * M ^ (j : ℕ) = 0 := by
      rcases mul_eq_zero.mp hs' with h | h
      · omega
      · exact h
    have := ih (fun j => c j.succ) M (fun j => hc _) hr
    intro j
    refine Fin.cases h0 (fun j => this j) j

lemma free {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.PosDef) (D : ℕ) :
    ∃ x₀ : Fin n → ℤ, (D : ℤ) < x₀ ⬝ᵥ (A *ᵥ x₀) ∧
      ∀ g h : orthGroup A, g.1 x₀ = h.1 x₀ → g = h := by
  let S := ⋃ j : Fin n, {y : Fin n → ℤ | y ⬝ᵥ (A *ᵥ y) =
    (Pi.single j 1 : Fin n → ℤ) ⬝ᵥ (A *ᵥ Pi.single j 1)}
  have hS : S.Finite := Set.finite_iUnion fun j => shell_finite hA _
  have hT := ((hS.prod (Set.finite_univ (α := Fin n))).image
    (fun p : (Fin n → ℤ) × Fin n => |p.1 p.2|)).bddAbove
  obtain ⟨B, hB⟩ := hT
  have hBy : ∀ y ∈ S, ∀ i, |y i| ≤ B := fun y hy i =>
    hB ⟨(y, i), ⟨hy, trivial⟩, rfl⟩
  let M : ℤ := B + 2
  let xM : Fin n → ℤ := fun i => M ^ (i : ℕ)
  have fixes : ∀ g : orthGroup A, g.1 xM = xM → g = 1 := by
    intro g hg
    let N := LinearMap.toMatrix' g.1.toLinearMap - 1
    have hN : ∀ i j, N i j = 0 := by
      intro i
      apply digits n (fun j => N i j) M
      · intro j
        have e : N i j = g.1 (Pi.single j 1) i - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
          simp only [N, Matrix.sub_apply, LinearMap.toMatrix'_apply]
          congr 2
        have h1 : |g.1 (Pi.single j 1) i| ≤ B := by
          apply hBy
          refine Set.mem_iUnion.mpr ⟨j, ?_⟩
          exact g.2 _
        have h2 : |(1 : Matrix (Fin n) (Fin n) ℤ) i j| ≤ 1 := by
          rw [Matrix.one_apply]; split_ifs <;> simp
        rw [e]
        calc _ ≤ |g.1 (Pi.single j 1) i| + |(1 : Matrix (Fin n) (Fin n) ℤ) i j| := abs_sub _ _
          _ < M := by simp only [M]; linarith
      · have : N *ᵥ xM = 0 := by
          simp only [N, Matrix.sub_mulVec, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
          exact sub_eq_zero.mpr hg
        have := congrFun this i
        simpa [Matrix.mulVec, dotProduct, xM] using this
    have hM : LinearMap.toMatrix' g.1.toLinearMap = LinearMap.toMatrix' LinearMap.id := by
      rw [LinearMap.toMatrix'_id]
      apply sub_eq_zero.mp
      ext i j
      exact hN i j
    have := LinearMap.toMatrix'.injective hM
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    simpa using this
  let k : ℤ := (D : ℤ) + 1
  refine ⟨k • xM, ?_, ?_⟩
  · have hx : xM ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [xM] at this
    have h1 := qpos hA hx
    have e : (k • xM) ⬝ᵥ (A *ᵥ (k • xM)) = k * k * (xM ⬝ᵥ (A *ᵥ xM)) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [e]
    have hk : (D : ℤ) < k := by simp [k]
    have hk1 : 1 ≤ k := by simp [k]
    nlinarith
  · intro g h hgh
    have hk : k ≠ 0 := by simp [k]; omega
    have e : (h⁻¹ * g).1 xM = xM := by
      apply smul_right_injective _ hk
      simp only
      rw [← LinearEquiv.map_smul, Subgroup.coe_mul, LinearEquiv.mul_apply, hgh,
        Subgroup.coe_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
    have := fixes _ e
    exact (inv_mul_eq_one.mp this).symm

end P301111

open P301111 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_301111.main := by
  intro n hn A hA V _ _ _ ρ _ D
  classical
  obtain ⟨x₀, hD, hfree⟩ := free hn hA D
  have hq0 := qnonneg hA x₀
  refine ⟨(x₀ ⬝ᵥ (A *ᵥ x₀)).toNat, by omega, ?_⟩
  set d := (x₀ ⬝ᵥ (A *ᵥ x₀)).toNat with hd
  have hd' : x₀ ⬝ᵥ (A *ᵥ x₀) = (d : ℤ) := by omega
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv₀
  let F : V →ₗ[ℂ] (OMA.S_mo_301111.shell A d → ℂ) := LinearMap.pi (fun x =>
    if h : ∃ g : OMA.S_mo_301111.orthGroup A, g.1 x₀ = x.1 then φ ∘ₗ ρ (h.choose⁻¹) else 0)
  have hF : ∀ v x, F v x = if h : ∃ g : OMA.S_mo_301111.orthGroup A, g.1 x₀ = x.1
      then φ (ρ (h.choose⁻¹) v) else 0 := by
    intro v x
    simp only [F, LinearMap.pi_apply]
    split_ifs <;> rfl
  have equi : ∀ (g : OMA.S_mo_301111.orthGroup A) (v : V) (x : OMA.S_mo_301111.shell A d),
      F (ρ g v) (OMA.S_mo_301111.shellAction g x) = F v x := by
    intro g v x
    rw [hF, hF]
    by_cases h : ∃ c : OMA.S_mo_301111.orthGroup A, c.1 x₀ = x.1
    · have h' : ∃ c : OMA.S_mo_301111.orthGroup A, c.1 x₀ = (OMA.S_mo_301111.shellAction g x).1 :=
        ⟨g * h.choose, by
          simp only [OMA.S_mo_301111.shellAction, Subgroup.coe_mul, LinearEquiv.mul_apply,
            h.choose_spec]⟩
      rw [dif_pos h', dif_pos h]
      have hc : h'.choose = g * h.choose := by
        apply hfree
        rw [h'.choose_spec]
        simp only [OMA.S_mo_301111.shellAction, Subgroup.coe_mul, LinearEquiv.mul_apply,
          h.choose_spec]
      rw [hc, ← Module.End.mul_apply, ← map_mul]
      congr 3
      group
    · have h' : ¬ ∃ c : OMA.S_mo_301111.orthGroup A, c.1 x₀ = (OMA.S_mo_301111.shellAction g x).1 := by
        rintro ⟨c, hc⟩
        apply h
        refine ⟨g⁻¹ * c, ?_⟩
        simp only [OMA.S_mo_301111.shellAction] at hc
        simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, hc, Subgroup.coe_inv,
          LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
      rw [dif_neg h', dif_neg h]
  refine ⟨F, ?_, equi⟩
  have inv : ∀ (g : OMA.S_mo_301111.orthGroup A) (v : V), F v = 0 → F (ρ g v) = 0 := by
    intro g v hv
    funext y
    have : y = OMA.S_mo_301111.shellAction g (OMA.S_mo_301111.shellAction g⁻¹ y) := by
      apply Subtype.ext
      simp only [OMA.S_mo_301111.shellAction, Subgroup.coe_inv, LinearEquiv.coe_inv,
        LinearEquiv.apply_symm_apply]
    rw [this, equi, hv]
    rfl
  let K : Subrepresentation ρ := ⟨LinearMap.ker F, fun g v hv => by
    simp only [LinearMap.mem_ker] at hv ⊢
    exact inv g v hv⟩
  let p₀ : OMA.S_mo_301111.shell A d := ⟨x₀, hd'⟩
  have hx₀ : ∃ c : OMA.S_mo_301111.orthGroup A, c.1 x₀ = p₀.1 := ⟨1, rfl⟩
  have hnz : F v₀ ≠ 0 := by
    intro h
    have h2 := hF v₀ p₀
    rw [h, dif_pos hx₀] at h2
    have hc : hx₀.choose = 1 := hfree _ _ hx₀.choose_spec
    rw [hc, inv_one, map_one] at h2
    exact hφ h2.symm
  rcases IsSimpleOrder.eq_bot_or_eq_top K with hK | hK
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have : v ∈ K := by
      show v ∈ LinearMap.ker F
      simpa using hv
    rw [hK] at this
    exact (Submodule.mem_bot ℂ).mp this
  · exfalso
    have : v₀ ∈ K := by rw [hK]; trivial
    exact hnz this
