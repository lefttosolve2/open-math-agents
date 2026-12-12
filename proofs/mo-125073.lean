-- Upstream: statements/mo-125073.lean (declaration OMA.S_mo_125073.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_125073
import Mathlib

namespace OMA.S_mo_125073

theorem sb_p1 (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  refine ⟨((1/2 : ℂ) • (X - X.conjTranspose), (-Complex.I / 2) • (X + X.conjTranspose)), ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold isSkewHermitian; ext i j; simp [Matrix.conjTranspose_apply]; ring
  · unfold isSkewHermitian; ext i j; simp [Matrix.conjTranspose_apply]; ring
  · ext i j; simp; ring_nf; simp [Complex.I_sq]; ring
  · rintro ⟨A, B⟩ ⟨hA, hB, hX⟩
    unfold isSkewHermitian at hA hB
    simp only at hX
    have hX' : X.conjTranspose = -A + Complex.I • B := by
      rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA, hB]; ext i j; simp
    rw [hX', hX]
    ext i j
    · simp; ring
    · simp; ring_nf; try simp [Complex.I_sq]; try ring

theorem sb_tr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : isSkewHermitian A) : A.trace.re = 0 := by
  have h2 := congrArg Matrix.trace h
  rw [Matrix.trace_conjTranspose, Matrix.trace_neg] at h2
  have h3 := congrArg Complex.re h2
  simp at h3; linarith

theorem sb_p2 (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : isSkewHermitian A) (hB : isSkewHermitian B) :
    ((A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0) := by
  have a := sb_tr hA; have b := sb_tr hB
  rw [Matrix.trace_add, Matrix.trace_smul]
  constructor
  · intro h
    have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp at h1 h2
    constructor <;> apply Complex.ext <;> simp <;> linarith
  · rintro ⟨h1, h2⟩; simp [h1, h2]

theorem sb_br (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) : matBr n X Y = X * Y - Y * X := rfl

theorem sb_trd {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ} (h : z ∈ derivedIdeal ℂ _ (matBr n)) : z.trace = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨u, v, rfl⟩ := hx; rw [sb_br, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.trace_smul, hx, smul_zero]

theorem sb_comm {n : ℕ} (u v : Matrix (Fin n) (Fin n) ℂ) : u * v - v * u ∈ derivedIdeal ℂ _ (matBr n) :=
  Submodule.subset_span ⟨u, v, rfl⟩

theorem sb_tz {n : ℕ} (X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hX : X.trace = 0) :
    X ∈ derivedIdeal ℂ _ (matBr (n+1)) := by
  have h0 : ∑ i, X i i = 0 := hX
  have h2 : ∑ i, ∑ j, (if i = j then Matrix.single (0 : Fin (n+1)) (0 : Fin (n+1)) (X i j) else 0) = 0 := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, apply_ite (fun M : Matrix _ _ ℂ => M a b)]
    intro _ _; exact h0
  have e : X = (∑ i, ∑ j, Matrix.single i j (X i j)) - ∑ i, ∑ j, (if i = j then Matrix.single (0 : Fin (n+1)) 0 (X i j) else 0) := by
    refine (Matrix.matrix_eq_sum_single X).trans ?_
    refine (sub_zero _).symm.trans ?_
    congr 1
    exact h2.symm
  rw [e, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs with hij
  · subst hij
    have : Matrix.single i i (X i i) - Matrix.single 0 0 (X i i) = Matrix.single i 0 1 * Matrix.single 0 i (X i i) - Matrix.single 0 i (X i i) * Matrix.single i 0 1 := by
      simp [Matrix.single_mul_single_same]
    rw [this]; exact sb_comm _ _
  · have : Matrix.single i j (X i j) - 0 = Matrix.single i i 1 * Matrix.single i j (X i j) - Matrix.single i j (X i j) * Matrix.single i i 1 := by
      simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Ne.symm hij]
    rw [this]; exact sb_comm _ _

theorem sb_p3 (n : ℕ) (hn : 1 ≤ n) : isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ c : ℂ, (c • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)) ∈ lieCenter ℂ _ (matBr (m+1)) := by
    intro c x; show c • 1 * x - x * c • 1 = 0; simp
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]; intro X _
    have : X = (X - (X.trace / (m+1 : ℂ)) • 1) + (X.trace / (m+1 : ℂ)) • 1 := by abel
    rw [this]
    refine Submodule.add_mem_sup (sb_tz _ ?_) (hc _)
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp; field_simp; ring
  · rw [eq_bot_iff]; rintro z ⟨hd, hz⟩
    have ht := sb_trd hd
    have hs : z ∈ Set.range (Matrix.scalar (Fin (m+1))) := by
      rw [Matrix.mem_range_scalar_iff_commute_single']
      intro i j; have := hz (Matrix.single i j 1)
      rw [sb_br, sub_eq_zero] at this; exact this.symm
    obtain ⟨c, rfl⟩ := hs
    simp [Matrix.trace_smul] at ht
    rw [Submodule.mem_bot]
    rcases ht with h | h
    · norm_cast at h
    · simp [h]

theorem sb_unip_pow (z : ℂ) (m : ℕ) : unipMat z ^ m = unipMat (m * z) := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat] <;> ring

theorem sb_bmul (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) := by
  ext r c
  rcases r with i | _ | i <;> rcases c with j | _ | j <;>
    simp [Matrix.mul_apply, blockExt, Fintype.sum_sum_type, Finset.sum_ite_eq, Finset.sum_ite_eq', add_comm]

theorem sb_main : type_of% @main := by
  refine ⟨sb_p1, fun n A B hA hB => sb_p2 n A B hA hB, sb_p3, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z₁ z₂
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat] <;> ring
    · rw [sb_br]; ext i j; fin_cases i <;> fin_cases j <;> simp [unipLie]
  · intro z h
    rcases h with h | ⟨m, hm, h⟩
    · have := congrFun (congrFun h 0) 1
      simpa [isUnitary, unipMat, Matrix.mul_apply, Fin.sum_univ_two] using this
    · rw [sb_unip_pow] at h
      have := congrFun (congrFun h 0) 1
      simp [unipMat] at this
      rcases this with h1 | h1
      · omega
      · exact h1
  · intro φ hφ w m hm hw
    have hw0 : w ≠ 0 := by rintro rfl; simp [zero_pow (Nat.pos_iff_ne_zero.mp hm)] at hw
    have h1 : φ 1 = 0 := by have := hφ 1 1 one_ne_zero one_ne_zero; rw [one_mul] at this; linear_combination -this
    have hp : ∀ k : ℕ, φ (w ^ (k+1)) = (k+1 : ℕ) * φ w := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, hφ _ _ (pow_ne_zero _ hw0) hw0, ih]; push_cast; ring
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := hp k; rw [hw, h1] at this
    have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp this.symm).resolve_left hk
  · intro ψ hψ h1 hI a b
    let f : ℂ →+ ℂ := AddMonoidHom.mk' ψ hψ
    have ha : ψ (a : ℂ) = 0 := by
      have : (a : ℂ) = (a : ℚ) • (1 : ℂ) := by simp
      rw [this]; show f _ = 0; rw [map_rat_smul]; show (a : ℚ) • ψ 1 = 0; rw [h1, smul_zero]
    have hb : ψ ((b : ℂ) * Complex.I) = 0 := by
      have : (b : ℂ) * Complex.I = (b : ℚ) • Complex.I := (Rat.smul_def _ _).symm
      rw [this]; show f _ = 0; rw [map_rat_smul]; show (b : ℚ) • ψ Complex.I = 0; rw [hI, smul_zero]
    rw [hψ, ha, hb, add_zero]
  · intro k m v₁ v₂ A₁ A₂
    refine ⟨sb_bmul _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · ext r c; rcases r with i | _ | i <;> rcases c with j | _ | j <;> simp [blockExt, Matrix.one_apply]
    · have e : (1 : Matrix (Fin m) (Fin m) ℂ) * A₂ = A₂ * 1 := by simp
      rw [sb_bmul, sb_bmul, e, add_comm]
    · rw [sq]; ext r c
      rcases r with i | _ | i <;> rcases c with j | _ | j <;>
        simp [Matrix.mul_apply, blockExt, Fintype.sum_sum_type, Matrix.one_apply]
    · constructor
      · intro h
        refine ⟨funext fun i => ?_, Matrix.ext fun i j => ?_⟩
        · simpa [blockExt] using congrFun (congrFun h (Sum.inl i)) (Sum.inr (Sum.inl ()))
        · simpa [blockExt] using congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      · rintro ⟨rfl, rfl⟩; rfl

end OMA.S_mo_125073

theorem OMA.solution : type_of% @OMA.S_mo_125073.main := OMA.S_mo_125073.sb_main
