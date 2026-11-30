import OMAStatements.S_arxiv_2608_30571

/-!
Proof (Doğa Özden and Claude) of Lemma 11 of arXiv:2608.30571 (Wang–Sheu–Nguyen).

As in the paper, pass to eigen-coordinates of `A` (spectral theorem, `A = U diag(α) Uᵀ` with `U`
orthogonal). With `z = Uᵀ y` and `β = Uᵀ b`, the condition `Vᵀ A V ⪰ 0`, i.e. `yᵀAy ≥ 0` on
`N(bᵀ)` (the column space of `V`), becomes `Σ αᵢ zᵢ² ≥ 0` whenever `Σ βᵢ zᵢ = 0`; and
`b ∈ R(A)`, `bᵀA†b ≤ 0` becomes: some `w` has `αᵢ wᵢ = βᵢ` and `Σ wᵢ βᵢ ≤ 0` (for `b = Ax`,
`bᵀ A† b = xᵀ A A† A x = xᵀ b` by the Penrose equation `A A† A = A`). The diagonal statement `diag`
is proved as in the paper: for necessity, test vectors `βⱼ e₁ − β₁ eⱼ` (a zero eigenvalue with
`βⱼ ≠ 0`) and `z = (c, β₂/α₂, …)` built from `A† b` (the sign of `bᵀA†b`); for sufficiency, the
Cauchy–Schwarz inequality on the nonnegative eigenvalues.
-/

namespace OMA.P2608_30571

open Finset

theorem diag {n : ℕ} (α β : Fin n → ℝ) (i0 : Fin n) (hneg : α i0 < 0)
    (hpos : ∀ i, i ≠ i0 → 0 ≤ α i) (hβ : β ≠ 0) :
    (∀ z : Fin n → ℝ, ∑ i, β i * z i = 0 → 0 ≤ ∑ i, α i * z i ^ 2) ↔
      ∃ w : Fin n → ℝ, (∀ i, α i * w i = β i) ∧ ∑ i, w i * β i ≤ 0 := by
  have split : ∀ f : Fin n → ℝ, ∑ i, f i = f i0 + ∑ i ∈ univ.erase i0, f i := fun f =>
    (add_sum_erase univ f (mem_univ i0)).symm
  constructor
  · intro H
    have ha : ∀ j, α j = 0 → β j = 0 := by
      intro j hj
      by_contra hb
      have hj0 : j ≠ i0 := fun h => by rw [h] at hj; linarith
      set z : Fin n → ℝ := fun i => if i = i0 then β j else if i = j then -β i0 else 0 with hz
      have h1 : ∑ i, β i * z i = 0 := by
        rw [Fintype.sum_eq_add i0 j (Ne.symm hj0)]
        · simp [hz, hj0]; ring
        · intro x hx; simp [hz, hx.1, hx.2]
      have h2 := H z h1
      rw [Fintype.sum_eq_add i0 j (Ne.symm hj0)] at h2
      · simp [hz, hj0, hj] at h2
        have : 0 < β j ^ 2 := by positivity
        nlinarith
      · intro x hx; simp [hz, hx.1, hx.2]
    have hb0 : β i0 ≠ 0 := by
      intro hb
      have := H (fun i => if i = i0 then 1 else 0) (by simp [hb])
      simp at this; linarith
    set w : Fin n → ℝ := fun i => if α i = 0 then 0 else β i / α i with hw
    have hαw : ∀ i, α i * w i = β i := by
      intro i; by_cases h : α i = 0
      · simp [hw, h, ha i h]
      · simp only [hw, h, if_false]; field_simp
    refine ⟨w, hαw, ?_⟩
    set s := ∑ i ∈ univ.erase i0, w i * β i with hs
    have hwb : ∀ i, i ≠ i0 → 0 ≤ w i * β i := by
      intro i hi
      by_cases h : α i = 0
      · simp [hw, h]
      · have : w i * β i = β i ^ 2 / α i := by simp only [hw, h, if_false]; ring
        rw [this]; exact div_nonneg (sq_nonneg _) (hpos i hi)
    have hs0 : 0 ≤ s := sum_nonneg fun i hi => hwb i (ne_of_mem_erase hi)
    set c := -s / β i0 with hc
    set z : Fin n → ℝ := fun i => if i = i0 then c else w i with hz
    have hz1 : ∑ i, β i * z i = 0 := by
      rw [split]
      have : ∑ i ∈ univ.erase i0, β i * z i = s := by
        apply sum_congr rfl; intro i hi; simp [hz, ne_of_mem_erase hi]; ring
      rw [this]; simp only [hz, if_true, hc]; field_simp; ring
    have hQ := H z hz1
    rw [split] at hQ
    have : ∑ i ∈ univ.erase i0, α i * z i ^ 2 = s := by
      apply sum_congr rfl; intro i hi
      simp only [hz, ne_of_mem_erase hi, if_false]
      rw [← hαw i]; ring
    rw [this] at hQ
    simp only [hz, if_true, hc] at hQ
    rw [split, ← hs]
    have hw0 : w i0 * β i0 = β i0 ^ 2 / α i0 := by
      simp only [hw, ne_of_lt hneg, if_false]; ring
    rw [hw0]
    have hB : 0 < β i0 ^ 2 := by positivity
    rw [div_add' _ _ _ (ne_of_lt hneg)]
    apply div_nonpos_of_nonneg_of_nonpos _ (le_of_lt hneg)
    · rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h]; nlinarith
      · have e : α i0 * (-s / β i0) ^ 2 = α i0 * s ^ 2 / β i0 ^ 2 := by ring
        rw [e] at hQ
        have : 0 ≤ s * β i0 ^ 2 + α i0 * s ^ 2 := by
          have := mul_nonneg hQ (le_of_lt hB)
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hB)] at this; linarith
        nlinarith
  · rintro ⟨w, hαw, hsum⟩ z hz
    have hβi : ∀ i, β i = α i * w i := fun i => (hαw i).symm
    set S := ∑ i ∈ univ.erase i0, α i * w i ^ 2 with hS
    set Qp := ∑ i ∈ univ.erase i0, α i * z i ^ 2 with hQp
    set T := ∑ i ∈ univ.erase i0, α i * w i * z i with hT
    have hS0 : 0 ≤ S := sum_nonneg fun i hi => mul_nonneg (hpos i (ne_of_mem_erase hi)) (sq_nonneg _)
    have hQ0 : 0 ≤ Qp := sum_nonneg fun i hi => mul_nonneg (hpos i (ne_of_mem_erase hi)) (sq_nonneg _)
    have hCS : T ^ 2 ≤ S * Qp := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro i hi; exact mul_nonneg (hpos i (ne_of_mem_erase hi)) (sq_nonneg _)
      · intro i hi; exact mul_nonneg (hpos i (ne_of_mem_erase hi)) (sq_nonneg _)
      · intro i hi; exact le_of_eq (by ring)
    have hz' : α i0 * w i0 * z i0 + T = 0 := by
      rw [split] at hz; simp only [hβi] at hz; rw [← hz]
    have hsum' : α i0 * w i0 ^ 2 + S ≤ 0 := by
      rw [split] at hsum; simp only [hβi] at hsum
      have e : ∑ i ∈ univ.erase i0, w i * (α i * w i) = S := by
        apply sum_congr rfl; intro i _; ring
      rw [e] at hsum; nlinarith
    rw [split]
    by_cases hw0 : w i0 = 0
    · exfalso
      apply hβ
      have hS' : S = 0 := by rw [hw0] at hsum'; linarith
      funext i
      by_cases hi : i = i0
      · rw [hi, hβi, hw0, mul_zero]; rfl
      · have hz2 : α i * w i ^ 2 = 0 := by
          have := (sum_eq_zero_iff_of_nonneg (fun j hj =>
            mul_nonneg (hpos j (ne_of_mem_erase hj)) (sq_nonneg (w j)))).mp hS' i (by simp [hi])
          exact this
        show β i = 0
        rw [hβi]
        rcases mul_eq_zero.mp hz2 with h | h
        · rw [h, zero_mul]
        · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h, mul_zero]
    · have hT2 : T ^ 2 = α i0 ^ 2 * w i0 ^ 2 * z i0 ^ 2 := by
        have : T = -(α i0 * w i0 * z i0) := by linarith
        rw [this]; ring
      have hpos2 : 0 < -α i0 * w i0 ^ 2 := by
        have : 0 < w i0 ^ 2 := by positivity
        nlinarith
      have key : (-α i0 * w i0 ^ 2) * (α i0 * z i0 ^ 2 + Qp) ≥ 0 := by
        have h1 : α i0 ^ 2 * w i0 ^ 2 * z i0 ^ 2 ≤ S * Qp := hT2 ▸ hCS
        have h2 : S * Qp ≤ (-α i0 * w i0 ^ 2) * Qp := mul_le_mul_of_nonneg_right (by linarith) hQ0
        nlinarith
      have := nonneg_of_mul_nonneg_right (by linarith [key] : 0 ≤ (-α i0 * w i0 ^ 2) * (α i0 * z i0 ^ 2 + Qp)) hpos2
      rw [show (∑ i ∈ univ.erase i0, α i * z i ^ 2) = Qp from rfl]
      linarith

open Matrix in
theorem main_proof : type_of% @OMA.S_arxiv_2608_30571.main := by
  intro n A hA b V P hcard hb hV hAPA _ _ _
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  set α := hA.eigenvalues with hα
  have hneg : α i0 < 0 := by
    have : i0 ∈ Finset.univ.filter fun i => hA.eigenvalues i < 0 := by rw [hi0]; simp
    simpa using this
  have hpos : ∀ i, i ≠ i0 → 0 ≤ α i := by
    intro i hi; by_contra h; push Not at h
    have : i ∈ Finset.univ.filter fun i => hA.eigenvalues i < 0 := by simpa using h
    rw [hi0] at this; simp at this; exact hi this
  have hAt : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdot : ∀ {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℝ) (u : Fin k → ℝ) (v : Fin m → ℝ),
      u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
    intro k m M u v
    rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  have hst : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU1 : U * Uᵀ = 1 := by
    rw [← hst]; exact mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU2 : Uᵀ * U = 1 := by
    rw [← hst]; exact mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hAeq : A = U * diagonal α * Uᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    have hd : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = α := by funext i; simp [hα]
    rw [hd] at this
    rw [← hst]; exact this
  have hUU : ∀ v, U *ᵥ (Uᵀ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hU1, one_mulVec]
  have hUU' : ∀ v, Uᵀ *ᵥ (U *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hU2, one_mulVec]
  have hdiag : ∀ v : Fin n → ℝ, diagonal α *ᵥ v = fun i => α i * v i := fun v => by
    funext i; simp [mulVec_diagonal]
  have hAU : ∀ v, A *ᵥ (U *ᵥ v) = U *ᵥ (diagonal α *ᵥ v) := fun v => by
    rw [hAeq, ← mulVec_mulVec, ← mulVec_mulVec, hUU']
  set β := Uᵀ *ᵥ b with hβdef
  have hβ : β ≠ 0 := by
    intro h; apply hb; rw [← hUU b, ← hβdef, h, mulVec_zero]
  -- left side
  have L : (Vᵀ * A * V).PosSemidef ↔ ∀ y, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    rw [posSemidef_iff_dotProduct_mulVec]
    have herm : (Vᵀ * A * V).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose, hAt,
        Matrix.mul_assoc]
    have key : ∀ c, star c ⬝ᵥ ((Vᵀ * A * V) *ᵥ c) = (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c)) := by
      intro c
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, hdot Vᵀ, transpose_transpose]
    constructor
    · rintro ⟨_, h⟩ y hy
      have : y ∈ Set.range V.mulVec := by rw [hV]; exact hy
      obtain ⟨c, rfl⟩ := this
      rw [← key]; exact h c
    · intro h
      refine ⟨herm, fun c => ?_⟩
      rw [key]
      apply h
      have : V *ᵥ c ∈ Set.range V.mulVec := ⟨c, rfl⟩
      rw [hV] at this; exact this
  have L2 : (∀ y, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y)) ↔
      ∀ z : Fin n → ℝ, ∑ i, β i * z i = 0 → 0 ≤ ∑ i, α i * z i ^ 2 := by
    have e1 : ∀ z, b ⬝ᵥ (U *ᵥ z) = ∑ i, β i * z i := fun z => by
      rw [hdot]; rfl
    have e2 : ∀ z, (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) = ∑ i, α i * z i ^ 2 := fun z => by
      rw [hAU, hdot, hUU', hdiag]
      simp only [dotProduct]
      apply Finset.sum_congr rfl; intro i _; ring
    constructor
    · intro h z hz
      rw [← e2]; apply h; rw [e1]; exact hz
    · intro h y hy
      have := h (Uᵀ *ᵥ y) (by rw [← e1, hUU]; exact hy)
      rwa [← e2, hUU] at this
  have hxb : ∀ x, A *ᵥ x = b → b ⬝ᵥ (P *ᵥ b) = x ⬝ᵥ b := by
    intro x hx
    rw [← hx, dotProduct_comm, hdot A, hAt, mulVec_mulVec, mulVec_mulVec, hAPA,
      dotProduct_comm]
  have R2 : (∃ w : Fin n → ℝ, (∀ i, α i * w i = β i) ∧ ∑ i, w i * β i ≤ 0) ↔
      (b ∈ Set.range A.mulVec ∧ b ⬝ᵥ (P *ᵥ b) ≤ 0) := by
    constructor
    · rintro ⟨w, hw, hs⟩
      have hDw : diagonal α *ᵥ w = β := by rw [hdiag]; funext i; exact hw i
      have hx : A *ᵥ (U *ᵥ w) = b := by rw [hAU, hDw, hUU]
      refine ⟨⟨_, hx⟩, ?_⟩
      rw [hxb _ hx, dotProduct_comm, hdot]
      simpa [dotProduct, mul_comm] using hs
    · rintro ⟨⟨x, hx⟩, hs⟩
      refine ⟨Uᵀ *ᵥ x, fun i => ?_, ?_⟩
      · have : diagonal α *ᵥ (Uᵀ *ᵥ x) = β := by
          rw [hβdef, ← hx, ← hUU' (diagonal α *ᵥ (Uᵀ *ᵥ x)), ← hAU, hUU]
        rw [← this, hdiag]
      · rw [hxb x hx] at hs
        have : ∑ i, (Uᵀ *ᵥ x) i * β i = x ⬝ᵥ b := by
          rw [show ∑ i, (Uᵀ *ᵥ x) i * β i = (Uᵀ *ᵥ x) ⬝ᵥ β from rfl, hβdef, ← hdot U x (Uᵀ *ᵥ b), hUU]
        rw [this]; exact hs
  rw [L, L2, diag α β i0 hneg hpos hβ, R2]

end OMA.P2608_30571

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main := OMA.P2608_30571.main_proof
