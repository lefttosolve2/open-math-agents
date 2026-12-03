import OMAStatements.S_mo_407493
import Mathlib

namespace OMA.S_mo_407493.Proof

open Matrix

private lemma ortho_mul_transpose (g : Matrix.orthogonalGroup (Fin 4) ℝ) :
    g.1 * g.1ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp g.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma ortho_transpose_mul (g : Matrix.orthogonalGroup (Fin 4) ℝ) :
    g.1ᵀ * g.1 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp g.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma ortho_inv_val (g : Matrix.orthogonalGroup (Fin 4) ℝ) :
    (g⁻¹).1 = g.1ᵀ := rfl

private lemma ortho_dotProduct (g : Matrix.orthogonalGroup (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    dotProduct (g.1.mulVec x) (g.1.mulVec y) = dotProduct x y := by
  rw [← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, ortho_transpose_mul, vecMul_one]

private lemma ortho_sum_sq (g : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    (∑ k : Fin 4, (g.1.mulVec x k) ^ 2) = ∑ k : Fin 4, (x k) ^ 2 := by
  have h := ortho_dotProduct g x x
  simpa [dotProduct, sq] using h

private lemma inertiaTensor_isHermitian (m : (Fin 4 → ℝ) →₀ ℝ) :
    (inertiaTensor m).IsHermitian := by
  unfold inertiaTensor Finsupp.sum
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ext i j
  simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm, mul_comm]

private lemma inertiaTensor_conj (g : Matrix.orthogonalGroup (Fin 4) ℝ)
    (m : (Fin 4 → ℝ) →₀ ℝ) (hinv : ∀ x, m (g.1.mulVec x) = m x) :
    g.1 * inertiaTensor m * g.1ᵀ = inertiaTensor m := by
  unfold inertiaTensor Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul]
  let e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) :=
    { toFun := fun x => g.1.mulVec x
      invFun := fun x => g.1ᵀ.mulVec x
      left_inv := fun x => by dsimp only; rw [mulVec_mulVec, ortho_transpose_mul, one_mulVec]
      right_inv := fun x => by dsimp only; rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec] }
  have hsupp : m.support.map e.toEmbedding = m.support := by
    ext y
    simp only [Finset.mem_map, Finsupp.mem_support_iff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [e, hinv x] using hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have h1 : m (e (e.symm y)) = m (e.symm y) := hinv (e.symm y)
      rw [e.apply_symm_apply] at h1
      rwa [← h1]
  conv_rhs => rw [← hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  change g.1 * (m x • ((∑ k : Fin 4, (x k) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      Matrix.of fun i j => x i * x j)) * g.1ᵀ =
    m (g.1.mulVec x) • ((∑ k : Fin 4, (g.1.mulVec x k) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      Matrix.of fun i j => (g.1.mulVec x) i * (g.1.mulVec x) j)
  rw [hinv x, ortho_sum_sq g x, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ortho_mul_transpose]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  calc ∑ k : Fin 4, (∑ l : Fin 4, g.1 i l * (x l * x k)) * g.1 j k
      = ∑ k : Fin 4, ∑ l : Fin 4, (g.1 i l * x l) * (g.1 j k * x k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : Fin 4, ∑ k : Fin 4, (g.1 i l * x l) * (g.1 j k * x k) := Finset.sum_comm
    _ = (∑ l : Fin 4, g.1 i l * x l) * (∑ k : Fin 4, g.1 j k * x k) := by
          rw [Finset.sum_mul_sum]

private lemma irred_implies_forces (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hirr : IsIrreducibleAction G) : ForcesIsotropicInertia G := by
  intro m _ hinv
  let I := inertiaTensor m
  have hIh : I.IsHermitian := inertiaTensor_isHermitian m
  let c : ℝ := hIh.eigenvalues 0
  let v₀ : Fin 4 → ℝ := (hIh.eigenvectorBasis 0).ofLp
  have hv₀_eig : I.mulVec v₀ = c • v₀ := hIh.mulVec_eigenvectorBasis 0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hnorm : ‖hIh.eigenvectorBasis 0‖ = 1 := hIh.eigenvectorBasis.orthonormal.1 0
    have hzero : hIh.eigenvectorBasis 0 = 0 := by
      ext i
      exact congrFun h0 i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  let W : Submodule ℝ (Fin 4 → ℝ) :=
    LinearMap.ker (I.mulVecLin - c • LinearMap.id)
  have hW_mem : ∀ v : Fin 4 → ℝ, v ∈ W ↔ I.mulVec v = c • v := by
    intro v
    simp [W, sub_eq_zero]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have : v₀ ∈ (⊥ : Submodule ℝ (Fin 4 → ℝ)) := by
      rw [← hbot, hW_mem]
      exact hv₀_eig
    exact hv₀_ne (by simpa using this)
  have hW_inv : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W := by
    intro g hg v hv
    rw [hW_mem] at hv ⊢
    have hcomm : g.1 * I = I * g.1 := by
      have hconj := inertiaTensor_conj g m (hinv g hg)
      calc g.1 * I = g.1 * I * (g.1ᵀ * g.1) := by rw [ortho_transpose_mul, Matrix.mul_one]
        _ = (g.1 * I * g.1ᵀ) * g.1 := by simp only [Matrix.mul_assoc]
        _ = I * g.1 := by rw [hconj]
    calc I.mulVec (g.1.mulVec v) = (I * g.1).mulVec v := by rw [mulVec_mulVec]
      _ = (g.1 * I).mulVec v := by rw [hcomm]
      _ = g.1.mulVec (I.mulVec v) := by rw [mulVec_mulVec]
      _ = g.1.mulVec (c • v) := by rw [hv]
      _ = c • g.1.mulVec v := by rw [mulVec_smul]
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne_bot
  refine ⟨c, ?_⟩
  ext i j
  have hcol : I.mulVec (Pi.single j (1 : ℝ)) = c • Pi.single j (1 : ℝ) := by
    rw [← hW_mem, hW_top]
    trivial
  have hi := congrFun hcol i
  simpa [mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi

private lemma inertiaTensor_quad (m : (Fin 4 → ℝ) →₀ ℝ) (u : Fin 4 → ℝ) :
    dotProduct u ((inertiaTensor m).mulVec u) =
      m.sum fun x w => w * ((∑ k : Fin 4, (x k) ^ 2) * (∑ k : Fin 4, (u k) ^ 2) -
        (dotProduct u x) ^ 2) := by
  unfold inertiaTensor Finsupp.sum
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : dotProduct u u = ∑ k : Fin 4, (u k) ^ 2 := by
    simp [dotProduct, sq]
  have h2 : dotProduct u ((Matrix.of fun i j => x i * x j).mulVec u) = (dotProduct u x) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
    calc ∑ i : Fin 4, u i * ∑ j : Fin 4, x i * x j * u j
        = ∑ i : Fin 4, ∑ j : Fin 4, (u i * x i) * (u j * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin 4, u i * x i) * (∑ j : Fin 4, u j * x j) := by
            rw [Finset.sum_mul_sum]
  rw [h1, h2]

private lemma forces_implies_irred (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hfin : Finite G) (hforce : ForcesIsotropicInertia G) : IsIrreducibleAction G := by
  have : Fintype G := Fintype.ofFinite G
  intro W hW_inv
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hW_ne_bot, hW_ne_top⟩
  obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := W.map e.toLinearMap
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    apply hW_ne_top
    rw [eq_top_iff]
    intro x _
    have hxU : e x ∈ U := by rw [htop]; trivial
    rcases Submodule.mem_map.mp hxU with ⟨y, hyW, hyx⟩
    have : y = x := e.injective hyx
    rwa [← this]
  have hU_ortho_ne_bot : Uᗮ ≠ ⊥ := by
    intro hbot
    apply hU_ne_top
    rw [← Submodule.orthogonal_orthogonal U, hbot]
    simp
  obtain ⟨wE, hwE_mem, hwE_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ortho_ne_bot
  let w : Fin 4 → ℝ := wE.ofLp
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hwE_ne
    ext i
    exact congrFun h0 i
  have hw_ortho : ∀ y ∈ W, dotProduct w y = 0 := by
    intro y hy
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ (e y) wE = 0 :=
      (Submodule.mem_orthogonal U wE).mp hwE_mem (e y) (Submodule.mem_map_of_mem hy)
    simpa [e, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner
  let m : (Fin 4 → ℝ) →₀ ℝ := ∑ g : G, Finsupp.single (g.1.1.mulVec v) (1 : ℝ)
  have hm_nonneg : ∀ x, 0 ≤ m x := by
    intro x
    simp only [m, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun g _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> linarith
  have hm_inv : ∀ h ∈ G, ∀ x, m (h.1.mulVec x) = m x := by
    intro h hh x
    simp only [m, Finsupp.finsetSum_apply]
    let hG : G := ⟨h, hh⟩
    rw [← Equiv.sum_comp (Equiv.mulLeft hG)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finsupp.single_apply]
    have hmul : ((Equiv.mulLeft hG) g).1.1.mulVec v = h.1.mulVec (g.1.1.mulVec v) := by
      change (h.1 * g.1.1).mulVec v = h.1.mulVec (g.1.1.mulVec v)
      rw [mulVec_mulVec]
    rw [hmul]
    have hinj : Function.Injective h.1.mulVec := by
      intro a b hab
      have := congrArg h.1ᵀ.mulVec hab
      simpa [mulVec_mulVec, ortho_transpose_mul, one_mulVec] using this
    simp only [hinj.eq_iff]
  obtain ⟨c, hc⟩ := hforce m hm_nonneg hm_inv
  have hquad : ∀ u : Fin 4 → ℝ,
      c * (∑ k : Fin 4, (u k) ^ 2) =
        (Fintype.card G : ℝ) * (∑ k : Fin 4, (v k) ^ 2) * (∑ k : Fin 4, (u k) ^ 2) -
          ∑ g : G, (dotProduct u (g.1.1.mulVec v)) ^ 2 := by
    intro u
    have hL : dotProduct u ((inertiaTensor m).mulVec u) = c * (∑ k : Fin 4, (u k) ^ 2) := by
      rw [hc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, sq]
    rw [← hL, inertiaTensor_quad]
    have hsum :
        (m.sum fun x w => w * ((∑ k : Fin 4, (x k) ^ 2) * (∑ k : Fin 4, (u k) ^ 2) -
          (dotProduct u x) ^ 2)) =
        ∑ g : G, ((∑ k : Fin 4, (v k) ^ 2) * (∑ k : Fin 4, (u k) ^ 2) -
          (dotProduct u (g.1.1.mulVec v)) ^ 2) := by
      have hlin : ∀ (f : (Fin 4 → ℝ) → ℝ),
          (m.sum fun x w => w * f x) = ∑ g : G, f (g.1.1.mulVec v) := by
        intro f
        change (Finsupp.linearCombination ℝ f) m = _
        simp [m, map_sum, Finsupp.linearCombination_single]
      rw [hlin]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [ortho_sum_sq g.1 v]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsum_sq_pos : ∀ z : Fin 4 → ℝ, z ≠ 0 → 0 < ∑ k : Fin 4, (z k) ^ 2 := by
    intro z hz
    have hex : ∃ k : Fin 4, z k ≠ 0 := Function.ne_iff.mp hz
    rcases hex with ⟨k₀, hk₀⟩
    have hpos : 0 < (z k₀) ^ 2 := sq_pos_of_ne_zero hk₀
    have hle : (z k₀) ^ 2 ≤ ∑ k : Fin 4, (z k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ k₀)
    linarith
  have hw_eq := hquad w
  have hw_zero : ∑ g : G, (dotProduct w (g.1.1.mulVec v)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    rw [hw_ortho _ (hW_inv g.1 g.2 v hvW), zero_pow (by norm_num)]
  rw [hw_zero, sub_zero] at hw_eq
  have hc_eq : c = (Fintype.card G : ℝ) * ∑ k : Fin 4, (v k) ^ 2 := by
    have hw_pos : 0 < ∑ k : Fin 4, (w k) ^ 2 := hsum_sq_pos w hw_ne
    nlinarith
  have hv_eq := hquad v
  rw [hc_eq] at hv_eq
  have hsum_v_zero : ∑ g : G, (dotProduct v (g.1.1.mulVec v)) ^ 2 = 0 := by linarith
  have hterm_one : (dotProduct v ((1 : G).1.1.mulVec v)) ^ 2 ≤
      ∑ g : G, (dotProduct v (g.1.1.mulVec v)) ^ 2 :=
    Finset.single_le_sum (f := fun g : G => (dotProduct v (g.1.1.mulVec v)) ^ 2)
      (fun g _ => sq_nonneg _) (Finset.mem_univ (1 : G))
  have hv_pos : 0 < ∑ k : Fin 4, (v k) ^ 2 := hsum_sq_pos v hv_ne
  have hdot_v : dotProduct v ((1 : G).1.1.mulVec v) = ∑ k : Fin 4, (v k) ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot_v, hsum_v_zero] at hterm_one
  nlinarith

private lemma conj_block_implies_not_irred (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hconj : ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO1O3) ∨
      (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO2O2)) :
    ¬ IsIrreducibleAction G := by
  intro hirr
  rcases hconj with ⟨Q, h13 | h22⟩
  · let W : Submodule ℝ (Fin 4 → ℝ) :=
      { carrier := {v | ∀ i : Fin 4, i ≠ 0 → (Q.1.mulVec v) i = 0}
        add_mem' := fun ha hb i hi => by rw [mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun r v hv i hi => by rw [mulVec_smul, Pi.smul_apply, hv i hi, smul_zero] }
    have hW_inv : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W := by
      intro g hg v hv i hi
      have hQg : Q * g * Q⁻¹ ∈ BlockO1O3 := h13 g hg
      have hmul : Q.1.mulVec (g.1.mulVec v) = (Q * g * Q⁻¹).1.mulVec (Q.1.mulVec v) := by
        change Q.1.mulVec (g.1.mulVec v) = (Q.1 * g.1 * Q.1ᵀ).mulVec (Q.1.mulVec v)
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          ortho_transpose_mul, Matrix.mul_one]
      rw [hmul, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = 0
      · rw [hj, hQg i 0 (by simp [hi]), zero_mul]
      · rw [hv j hj, mul_zero]
    rcases hirr W hW_inv with hbot | htop
    · let v₀ : Fin 4 → ℝ := Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ))
      have hv₀W : v₀ ∈ W := by
        intro i hi
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ)))) i = 0
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec, Pi.single_eq_of_ne hi]
      rw [hbot] at hv₀W
      have hv₀0 : v₀ = 0 := by simpa using hv₀W
      have h1 : (Q.1.mulVec v₀) 0 = (1 : ℝ) := by
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ)))) 0 = 1
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec, Pi.single_eq_same]
      rw [hv₀0, mulVec_zero, Pi.zero_apply] at h1
      norm_num at h1
    · let v₁ : Fin 4 → ℝ := Q.1ᵀ.mulVec (Pi.single 1 (1 : ℝ))
      have hv₁W : v₁ ∈ W := by rw [htop]; trivial
      have h0 : (Q.1.mulVec v₁) 1 = 0 := hv₁W 1 (by decide)
      have h1 : (Q.1.mulVec v₁) 1 = (1 : ℝ) := by
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 1 (1 : ℝ)))) 1 = 1
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec, Pi.single_eq_same]
      linarith
  · let W : Submodule ℝ (Fin 4 → ℝ) :=
      { carrier := {v | ∀ i : Fin 4, 2 ≤ i.val → (Q.1.mulVec v) i = 0}
        add_mem' := fun ha hb i hi => by rw [mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun r v hv i hi => by rw [mulVec_smul, Pi.smul_apply, hv i hi, smul_zero] }
    have hW_inv : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W := by
      intro g hg v hv i hi
      have hQg : Q * g * Q⁻¹ ∈ BlockO2O2 := h22 g hg
      have hmul : Q.1.mulVec (g.1.mulVec v) = (Q * g * Q⁻¹).1.mulVec (Q.1.mulVec v) := by
        change Q.1.mulVec (g.1.mulVec v) = (Q.1 * g.1 * Q.1ᵀ).mulVec (Q.1.mulVec v)
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          ortho_transpose_mul, Matrix.mul_one]
      rw [hmul, Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < 2
      · rw [hQg i j (by omega), zero_mul]
      · rw [hv j (by omega), mul_zero]
    rcases hirr W hW_inv with hbot | htop
    · let v₀ : Fin 4 → ℝ := Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ))
      have hv₀W : v₀ ∈ W := by
        intro i hi
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ)))) i = 0
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec]
        have hne : i ≠ 0 := by intro h; subst h; omega
        rw [Pi.single_eq_of_ne hne]
      rw [hbot] at hv₀W
      have hv₀0 : v₀ = 0 := by simpa using hv₀W
      have h1 : (Q.1.mulVec v₀) 0 = (1 : ℝ) := by
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 0 (1 : ℝ)))) 0 = 1
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec, Pi.single_eq_same]
      rw [hv₀0, mulVec_zero, Pi.zero_apply] at h1
      norm_num at h1
    · let v₂ : Fin 4 → ℝ := Q.1ᵀ.mulVec (Pi.single 2 (1 : ℝ))
      have hv₂W : v₂ ∈ W := by rw [htop]; trivial
      have h0 : (Q.1.mulVec v₂) 2 = 0 := hv₂W 2 (by decide)
      have h1 : (Q.1.mulVec v₂) 2 = (1 : ℝ) := by
        change (Q.1.mulVec (Q.1ᵀ.mulVec (Pi.single 2 (1 : ℝ)))) 2 = 1
        rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec, Pi.single_eq_same]
      linarith

private lemma not_irred_implies_conj_block (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hnot : ¬ IsIrreducibleAction G) :
    ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO1O3) ∨
      (∀ g ∈ G, Q * g * Q⁻¹ ∈ BlockO2O2) := by
  unfold IsIrreducibleAction at hnot
  push Not at hnot
  rcases hnot with ⟨W, hW_inv, hW_ne_bot, hW_ne_top⟩
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have he_ofLp : ∀ v : Fin 4 → ℝ, (e v).ofLp = v := fun _ => rfl
  let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := W.map e.toLinearMap
  have hU₀_inv : ∀ g ∈ G, ∀ u ∈ U₀, e (g.1.mulVec u.ofLp) ∈ U₀ := by
    intro g hg u hu
    rcases Submodule.mem_map.mp hu with ⟨v, hvW, rfl⟩
    exact Submodule.mem_map_of_mem (hW_inv g hg v hvW)
  have hU₀_ortho_inv : ∀ g ∈ G, ∀ u ∈ U₀ᗮ, e (g.1.mulVec u.ofLp) ∈ U₀ᗮ := by
    intro g hg u hu
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : e (g⁻¹.1.mulVec w.ofLp) ∈ U₀ := hU₀_inv g⁻¹ (G.inv_mem hg) w hw
    have h0 : @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ (e (g⁻¹.1.mulVec w.ofLp)) u = 0 :=
      (Submodule.mem_orthogonal U₀ u).mp hu _ hw'
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ w (e (g.1.mulVec u.ofLp)) =
        @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ (e (g⁻¹.1.mulVec w.ofLp)) u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, he_ofLp, ortho_inv_val]
      have hdot := ortho_dotProduct g (g.1ᵀ.mulVec w.ofLp) u.ofLp
      rw [mulVec_mulVec, ortho_mul_transpose, one_mulVec] at hdot
      exact (dotProduct_comm _ _).trans (hdot.trans (dotProduct_comm _ _))
    rw [hinner, h0]
  have hsum_dim : Module.finrank ℝ U₀ + Module.finrank ℝ U₀ᗮ = 4 := by
    have h := Submodule.finrank_add_finrank_orthogonal U₀
    simpa [finrank_euclideanSpace_fin] using h
  have hU₀_pos : 0 < Module.finrank ℝ U₀ := by
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
    have : Nontrivial U₀ :=
      ⟨⟨⟨e v, Submodule.mem_map_of_mem hvW⟩, 0, fun h => by
        apply hv_ne
        have : e v = 0 := congrArg Subtype.val h
        exact e.injective (by simpa using this)⟩⟩
    exact Module.finrank_pos
  have hU₀_lt : Module.finrank ℝ U₀ < 4 := by
    have hne : U₀ ≠ ⊤ := by
      intro htop
      apply hW_ne_top
      rw [eq_top_iff]
      intro v _
      have : e v ∈ U₀ := by rw [htop]; trivial
      rcases Submodule.mem_map.mp this with ⟨y, hy, hyx⟩
      rwa [← e.injective hyx]
    have hle : Module.finrank ℝ U₀ ≤ 4 := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le U₀
    by_contra hge
    have heq : Module.finrank ℝ U₀ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      rw [finrank_euclideanSpace_fin]; omega
    exact hne (Submodule.eq_top_of_finrank_eq heq)
  have hU_exists : ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      (∀ g ∈ G, ∀ u ∈ U, e (g.1.mulVec u.ofLp) ∈ U) ∧
      (∀ g ∈ G, ∀ u ∈ Uᗮ, e (g.1.mulVec u.ofLp) ∈ Uᗮ) ∧
      (Module.finrank ℝ U = 1 ∨ Module.finrank ℝ U = 2) := by
    by_cases hle : Module.finrank ℝ U₀ ≤ 2
    · exact ⟨U₀, hU₀_inv, hU₀_ortho_inv, by omega⟩
    · refine ⟨U₀ᗮ, hU₀_ortho_inv, ?_, by omega⟩
      rw [Submodule.orthogonal_orthogonal]
      exact hU₀_inv
  rcases hU_exists with ⟨U, hU_inv, hU_ortho_inv, hU_dim⟩
  have hU_sum : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = 4 := by
    have h := Submodule.finrank_add_finrank_orthogonal U
    simpa [finrank_euclideanSpace_fin] using h
  let k := Module.finrank ℝ U
  let b₁ : OrthonormalBasis (Fin k) ℝ U := stdOrthonormalBasis ℝ U
  let b₂ : OrthonormalBasis (Fin (Module.finrank ℝ Uᗮ)) ℝ Uᗮ := stdOrthonormalBasis ℝ Uᗮ
  let b : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
    if hi : i.val < k then (b₁ ⟨i.val, hi⟩).1
    else (b₂ ⟨i.val - k, by omega⟩).1
  have hb_ortho : ∀ i j : Fin 4,
      @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [b]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [dif_pos hi, dif_pos hj]
      have h := orthonormal_iff_ite.mp b₁.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
      change @inner ℝ U _ (b₁ ⟨i.val, hi⟩) (b₁ ⟨j.val, hj⟩) = _
      rw [h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ :=
          fun h => hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        rw [if_neg hne, if_neg hij]
    · rw [dif_pos hi, dif_neg hj]
      have hij : i ≠ j := fun h => by subst h; exact hj hi
      rw [if_neg hij]
      exact (Submodule.mem_orthogonal U _).mp (b₂ ⟨j.val - k, by omega⟩).2 _ (b₁ ⟨i.val, hi⟩).2
    · rw [dif_neg hi, dif_pos hj]
      have hij : i ≠ j := fun h => by subst h; exact hi hj
      rw [if_neg hij, real_inner_comm]
      exact (Submodule.mem_orthogonal U _).mp (b₂ ⟨i.val - k, by omega⟩).2 _ (b₁ ⟨j.val, hj⟩).2
    · rw [dif_neg hi, dif_neg hj]
      have h := orthonormal_iff_ite.mp b₂.orthonormal ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩
      change @inner ℝ Uᗮ _ (b₂ ⟨i.val - k, by omega⟩) (b₂ ⟨j.val - k, by omega⟩) = _
      rw [h]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - k, by omega⟩ : Fin (Module.finrank ℝ Uᗮ)) ≠ ⟨j.val - k, by omega⟩ := by
          intro h
          have hv : i.val - k = j.val - k := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
        rw [if_neg hne, if_neg hij]
  let Qmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (b i).ofLp j
  have hQ_mem : Qmat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hb_ortho i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h]
    simp only [star_trivial, dotProduct, Matrix.transpose_apply, Qmat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  let Q : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨Qmat, hQ_mem⟩
  have hQ_entry : ∀ (g : Matrix.orthogonalGroup (Fin 4) ℝ) (i j : Fin 4),
      (Q * g * Q⁻¹).1 i j = @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ (b i) (e (g.1.mulVec (b j).ofLp)) := by
    intro g i j
    change (Qmat * g.1 * Qmatᵀ) i j = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, he_ofLp, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Qmat, Matrix.of_apply, Matrix.mulVec]
    calc ∑ l : Fin 4, (∑ r : Fin 4, (b i).ofLp r * g.1 r l) * (b j).ofLp l
        = ∑ l : Fin 4, ∑ r : Fin 4, (g.1 r l * (b j).ofLp l) * (b i).ofLp r := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin 4, ∑ l : Fin 4, (g.1 r l * (b j).ofLp l) * (b i).ofLp r := Finset.sum_comm
      _ = ∑ r : Fin 4, (∑ l : Fin 4, g.1 r l * (b j).ofLp l) * (b i).ofLp r := by
            refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
  refine ⟨Q, ?_⟩
  rcases hU_dim with hk1 | hk2
  · left
    intro g hg i j hij
    rw [hQ_entry g i j]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := hij.mp hi
      have hbi : b i ∈ U := by
        dsimp only [b]; rw [dif_pos (by omega)]; exact (b₁ _).2
      have hbj : b j ∈ Uᗮ := by
        dsimp only [b]; rw [dif_neg (by omega)]; exact (b₂ _).2
      exact (Submodule.mem_orthogonal U _).mp (hU_ortho_inv g hg _ hbj) _ hbi
    · have hj : j = 0 := by by_contra h; exact hi (hij.mpr h)
      have hbi : b i ∈ Uᗮ := by
        dsimp only [b]; rw [dif_neg (by omega)]; exact (b₂ _).2
      have hbj : b j ∈ U := by
        dsimp only [b]; rw [dif_pos (by omega)]; exact (b₁ _).2
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal U _).mp hbi _ (hU_inv g hg _ hbj)
  · right
    intro g hg i j hij
    rw [hQ_entry g i j]
    by_cases hi : i.val < 2
    · have hj : 2 ≤ j.val := hij.mp hi
      have hbi : b i ∈ U := by
        dsimp only [b]; rw [dif_pos (by omega)]; exact (b₁ _).2
      have hbj : b j ∈ Uᗮ := by
        dsimp only [b]; rw [dif_neg (by omega)]; exact (b₂ _).2
      exact (Submodule.mem_orthogonal U _).mp (hU_ortho_inv g hg _ hbj) _ hbi
    · have hj : j.val < 2 := by omega
      have hbi : b i ∈ Uᗮ := by
        dsimp only [b]; rw [dif_neg (by omega)]; exact (b₂ _).2
      have hbj : b j ∈ U := by
        dsimp only [b]; rw [dif_pos (by omega)]; exact (b₁ _).2
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal U _).mp hbi _ (hU_inv g hg _ hbj)

end OMA.S_mo_407493.Proof

theorem OMA.solution : type_of% @OMA.S_mo_407493.main := by
  intro G hfin
  refine ⟨⟨OMA.S_mo_407493.Proof.forces_implies_irred G hfin,
           OMA.S_mo_407493.Proof.irred_implies_forces G⟩,
          ⟨fun hirr hconj => OMA.S_mo_407493.Proof.conj_block_implies_not_irred G hconj hirr,
           fun hnot => by
             by_contra hnotirr
             exact hnot (OMA.S_mo_407493.Proof.not_irred_implies_conj_block G hnotirr)⟩⟩
