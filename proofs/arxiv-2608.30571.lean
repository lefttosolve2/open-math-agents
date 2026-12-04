import OMAStatements.S_arxiv_2608_30571
import Mathlib

open Matrix

theorem OMA.a2608_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : Aᵀ = A) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem OMA.a2608_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : Aᵀ = A)
    (y v : Fin n → ℝ) (α β : ℝ) :
    (α • y + β • v) ⬝ᵥ (A *ᵥ (α • y + β • v)) =
      α ^ 2 * (y ⬝ᵥ (A *ᵥ y)) + 2 * α * β * (y ⬝ᵥ (A *ᵥ v)) + β ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [OMA.a2608_symm A hs v y]
  ring

/-- Spectral input: a vector with negative form value, orthogonal to which the form is
nonnegative. -/
theorem OMA.a2608_spectral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hneg : (Finset.univ.filter fun i => hA.eigenvalues i < 0).card = 1) :
    ∃ e : Fin n → ℝ, e ⬝ᵥ (A *ᵥ e) < 0 ∧
      ∀ x : Fin n → ℝ, e ⬝ᵥ x = 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hneg
  have hneg0 : hA.eigenvalues i0 < 0 := by
    have : i0 ∈ (Finset.univ.filter fun i => hA.eigenvalues i < 0) := by rw [hi0]; simp
    simpa using this
  have hpos : ∀ i, i ≠ i0 → 0 ≤ hA.eigenvalues i := by
    intro i hi
    by_contra hlt
    have : i ∈ (Finset.univ.filter fun i => hA.eigenvalues i < 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
    rw [hi0] at this
    exact hi (Finset.mem_singleton.mp this)
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hAeq : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h
    rw [← hstar]
    exact h
  have hQ : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) =
      ∑ i, hA.eigenvalues i * (Uᵀ *ᵥ x) i ^ 2 := by
    intro x
    have hAx : A *ᵥ x = (U * diagonal hA.eigenvalues * Uᵀ) *ᵥ x := congrArg (· *ᵥ x) hAeq
    rw [hAx, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdot : ∀ x : Fin n → ℝ, (U *ᵥ Pi.single i0 1) ⬝ᵥ x = (Uᵀ *ᵥ x) i0 := by
    intro x
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]
  refine ⟨U *ᵥ Pi.single i0 1, ?_, ?_⟩
  · rw [hQ, mulVec_mulVec, hUU, one_mulVec]
    rw [Finset.sum_eq_single i0]
    · simp [hneg0]
    · intro i _ hi
      simp [hi]
    · simp
  · intro x hx
    rw [hdot] at hx
    rw [hQ]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i = i0
    · subst hi; rw [hx]; simp
    · exact mul_nonneg (hpos i hi) (sq_nonneg _)

theorem OMA.a2608_eps (B q qb m : ℝ) (hB : 0 < B) (hq : q < 0) :
    ∃ ε : ℝ, ε < 0 ∧ 2 * ε * B + ε ^ 2 * qb < 0 ∧
      0 < q * (2 * ε * B + ε ^ 2 * qb) - ε ^ 2 * m ^ 2 := by
  set K1 : ℝ := |qb| + 1
  set K2 : ℝ := |q * qb - m ^ 2| + 1
  have hK1 : 0 < K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  set δ : ℝ := min (B / K1) ((-q) * B / K2)
  have hδpos : 0 < δ := lt_min (div_pos hB hK1) (div_pos (by nlinarith) hK2)
  have hδ1 : δ * K1 ≤ B := by
    have := min_le_left (B / K1) ((-q) * B / K2)
    rwa [le_div_iff₀ hK1] at this
  have hδ2 : δ * K2 ≤ (-q) * B := by
    have := min_le_right (B / K1) ((-q) * B / K2)
    rwa [le_div_iff₀ hK2] at this
  have a1 : qb ≤ |qb| := le_abs_self qb
  have a2 : -(q * qb - m ^ 2) ≤ |q * qb - m ^ 2| := neg_le_abs _
  refine ⟨-δ, by linarith, ?_, ?_⟩
  · have h1 : δ * qb < 2 * B := by nlinarith
    nlinarith
  · have h2 : δ * (-(q * qb - m ^ 2)) < -2 * q * B := by nlinarith
    nlinarith

theorem OMA.a2608_negdef (q X Qv h α β : ℝ) (hq : q < 0) (hX : X < 0) (hQv : Qv ≤ X)
    (hdet : 0 < q * X - h ^ 2) (hne : α ≠ 0 ∨ β ≠ 0) :
    α ^ 2 * q + 2 * α * β * h + β ^ 2 * Qv < 0 := by
  have hqQ : q * X ≤ q * Qv := by nlinarith
  have key : q * (α ^ 2 * q + 2 * α * β * h + β ^ 2 * Qv) =
      (α * q + β * h) ^ 2 + β ^ 2 * (q * Qv - h ^ 2) := by ring
  rcases hne with hα | hβ
  · by_cases hβ : β = 0
    · subst hβ
      have : 0 < α ^ 2 := by positivity
      nlinarith
    · have hb2 : 0 < β ^ 2 := by positivity
      have : 0 < q * (α ^ 2 * q + 2 * α * β * h + β ^ 2 * Qv) := by
        rw [key]; nlinarith [sq_nonneg (α * q + β * h)]
      nlinarith
  · have hb2 : 0 < β ^ 2 := by positivity
    have : 0 < q * (α ^ 2 * q + 2 * α * β * h + β ^ 2 * Qv) := by
      rw [key]; nlinarith [sq_nonneg (α * q + β * h)]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main := by
  intro n A hA b V P hneg hb hV h1 h2 h3 h4
  have hs : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hA
  obtain ⟨e, he, hepos⟩ := OMA.a2608_spectral A hA hneg
  -- the hyperplane reformulation
  have hPSD : (Vᵀ * A * V).PosSemidef ↔ ∀ y : Fin n → ℝ, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    rw [posSemidef_iff_dotProduct_mulVec]
    have herm : (Vᵀ * A * V).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose,
        hs, Matrix.mul_assoc]
    have hform : ∀ x : Fin (n - 1) → ℝ, star x ⬝ᵥ ((Vᵀ * A * V) *ᵥ x) =
        (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x)) := by
      intro x
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    constructor
    · rintro ⟨-, hx⟩ y hy
      have : y ∈ Set.range V.mulVec := by rw [hV]; exact hy
      obtain ⟨x, rfl⟩ := this
      rw [← hform]; exact hx x
    · intro hy
      refine ⟨herm, fun x => ?_⟩
      rw [hform]
      apply hy
      have : V *ᵥ x ∈ Set.range V.mulVec := ⟨x, rfl⟩
      rw [hV] at this
      exact this
  rw [hPSD]
  have hbPb : ∀ c : Fin n → ℝ, A *ᵥ c = b → b ⬝ᵥ (P *ᵥ b) = c ⬝ᵥ (A *ᵥ c) := by
    intro c hc
    rw [← hc, dotProduct_comm, OMA.a2608_symm A hs (P *ᵥ (A *ᵥ c)) c, mulVec_mulVec,
      mulVec_mulVec, h1]
  have hbb : 0 < b ⬝ᵥ b := by
    have h0 : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)
    exact lt_of_le_of_ne h0 (fun h => hb (dotProduct_self_eq_zero.mp h.symm))
  constructor
  · intro hy
    -- b lies in the range of A
    have hrange : b ∈ Set.range A.mulVec := by
      by_contra hnot
      set z : Fin n → ℝ := b - (A * P) *ᵥ b with hz
      have hzne : z ≠ 0 := by
        intro h0
        apply hnot
        refine ⟨P *ᵥ b, ?_⟩
        rw [mulVec_mulVec]
        exact (sub_eq_zero.mp h0).symm
      have hAz : A *ᵥ z = 0 := by
        rw [← hs, mulVec_transpose, hz, sub_vecMul, ← vecMul_transpose (A * P) b, vecMul_vecMul,
          h3, h1, sub_self]
      have hAP : (A * P) * (A * P) = A * P := by
        rw [← Matrix.mul_assoc, h1]
      have e1 : ((A * P) *ᵥ b) ⬝ᵥ z = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h3, hz, mulVec_sub,
          mulVec_mulVec, hAP, sub_self, zero_dotProduct]
      have hbz : b ⬝ᵥ z = z ⬝ᵥ z := by
        have : z ⬝ᵥ z = b ⬝ᵥ z - ((A * P) *ᵥ b) ⬝ᵥ z := by
          conv_lhs => rw [hz]
          rw [sub_dotProduct]
        rw [this, e1, sub_zero]
      have hzz : 0 < z ⬝ᵥ z := by
        have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
        exact lt_of_le_of_ne h0 (fun h => hzne (dotProduct_self_eq_zero.mp h.symm))
      have hbz0 : b ⬝ᵥ z ≠ 0 := by rw [hbz]; exact ne_of_gt hzz
      set t : ℝ := -(b ⬝ᵥ e) / (b ⬝ᵥ z) with ht
      have hw : b ⬝ᵥ ((1 : ℝ) • e + t • z) = 0 := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ht]
        field_simp
        ring
      have hQ := hy _ hw
      rw [OMA.a2608_expand A hs, hAz, dotProduct_zero, dotProduct_zero] at hQ
      nlinarith
    obtain ⟨c, hc⟩ := hrange
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [hbPb c hc]
    by_contra hpos
    push Not at hpos
    have hbc : b ⬝ᵥ c = c ⬝ᵥ (A *ᵥ c) := by
      rw [← hc, dotProduct_comm]
    have hec : e ⬝ᵥ (A *ᵥ c) = b ⬝ᵥ e := by
      rw [hc, dotProduct_comm]
    set Qc : ℝ := c ⬝ᵥ (A *ᵥ c) with hQc
    have hQc0 : Qc ≠ 0 := ne_of_gt hpos
    set t : ℝ := -(b ⬝ᵥ e) / Qc with ht
    have hw : b ⬝ᵥ ((1 : ℝ) • e + t • c) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hbc, ht]
      field_simp
      ring
    have hQ := hy _ hw
    rw [OMA.a2608_expand A hs, hec] at hQ
    have key : (1 : ℝ) ^ 2 * (e ⬝ᵥ (A *ᵥ e)) + 2 * 1 * t * (b ⬝ᵥ e) + t ^ 2 * Qc =
        (e ⬝ᵥ (A *ᵥ e)) - (b ⬝ᵥ e) ^ 2 / Qc := by
      rw [ht]; field_simp; ring
    rw [key] at hQ
    have : 0 ≤ (b ⬝ᵥ e) ^ 2 / Qc := div_nonneg (sq_nonneg _) hpos.le
    linarith
  · rintro ⟨⟨c, hc⟩, hbP⟩ y hy
    by_contra hneg'
    push Not at hneg'
    rw [hbPb c hc] at hbP
    obtain ⟨ε, hε, hX, hdet⟩ := OMA.a2608_eps (b ⬝ᵥ b) (y ⬝ᵥ (A *ᵥ y)) (b ⬝ᵥ (A *ᵥ b))
      (y ⬝ᵥ (A *ᵥ b)) hbb hneg'
    set v : Fin n → ℝ := (1 : ℝ) • c + ε • b with hv
    have hyc : y ⬝ᵥ (A *ᵥ c) = 0 := by rw [hc, dotProduct_comm, hy]
    have hyv : y ⬝ᵥ (A *ᵥ v) = ε * (y ⬝ᵥ (A *ᵥ b)) := by
      rw [hv, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hyc]
      simp
    have hcb : c ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ b := by
      rw [OMA.a2608_symm A hs c b, hc]
    have hQv : v ⬝ᵥ (A *ᵥ v) ≤ 2 * ε * (b ⬝ᵥ b) + ε ^ 2 * (b ⬝ᵥ (A *ᵥ b)) := by
      rw [hv, OMA.a2608_expand A hs, hcb]
      nlinarith
    set α : ℝ := e ⬝ᵥ v with hα
    set β : ℝ := -(e ⬝ᵥ y) with hβ
    have hex : e ⬝ᵥ (α • y + β • v) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hα, hβ]
      ring
    have hQx := hepos _ hex
    rw [OMA.a2608_expand A hs, hyv] at hQx
    by_cases hz : α = 0 ∧ β = 0
    · have : e ⬝ᵥ y = 0 := by
        have := hz.2
        rw [hβ] at this
        linarith
      have := hepos y this
      linarith
    · have hne : α ≠ 0 ∨ β ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hz hcon
      have hlt := OMA.a2608_negdef (y ⬝ᵥ (A *ᵥ y))
        (2 * ε * (b ⬝ᵥ b) + ε ^ 2 * (b ⬝ᵥ (A *ᵥ b))) (v ⬝ᵥ (A *ᵥ v))
        (ε * (y ⬝ᵥ (A *ᵥ b))) α β hneg' hX hQv (by nlinarith [hdet]) hne
      linarith
