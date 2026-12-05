import OMAStatements.S_mo_468831
import Mathlib

namespace Mo468831

open OMA.S_mo_468831 Matrix MvPolynomial

private lemma mem_zeroLocus_span_iff {K : Type*} [Field K] {σ : Type*}
    (S : Set (MvPolynomial σ K)) (x : σ → K) :
    x ∈ zeroLocus K (Ideal.span S) ↔ ∀ p ∈ S, eval x p = 0 := by
  constructor
  · intro hx p hp
    have := hx p (Ideal.subset_span hp)
    simpa [aeval_eq_eval] using this
  · intro hx p hp
    have hle : Ideal.span S ≤ vanishingIdeal K {x} := by
      rw [Ideal.span_le]
      intro q hq
      rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
      exact hx q hq
    exact (mem_vanishingIdeal_singleton_iff x p).mp (hle hp)

private lemma eval_mat_mul {K : Type*} [Field K] {σ ι : Type*} [Fintype ι]
    (M N : Matrix ι ι (MvPolynomial σ K)) (x : σ → K) (i j : ι) :
    eval x ((M * N) i j) = ((M.map (eval x)) * (N.map (eval x))) i j := by
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma eval_equations_iff {K : Type*} [Field K] {r s : ℕ}
    (A' : Matrix (Position r s) (Position r s) K) (x : Variables r s → K) :
    let Px : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j))
    let Qx : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j))
    x ∈ zeroLocus K (Ideal.span (equations A')) ↔
      Px * Qx = 1 ∧ Qx * Px = 1 ∧
      ∀ i i' j j',
        flatten (Qx * A' * Px) i j * flatten (Qx * A' * Px) i' j' =
          flatten (Qx * A' * Px) i j' * flatten (Qx * A' * Px) i' j := by
  intro Px Qx
  rw [mem_zeroLocus_span_iff]
  let P : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inl (i, j))
  let Q : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inr (i, j))
  have hPmap : P.map (eval x) = Px := by ext i j; rw [Matrix.map_apply]; exact eval_X _
  have hQmap : Q.map (eval x) = Qx := by ext i j; rw [Matrix.map_apply]; exact eval_X _
  have hAmap : (A'.map C).map (eval x) = A' := by ext i j; simp
  have hPQ_eval : ∀ i j, eval x ((P * Q - 1) i j) = (Px * Qx - 1) i j := by
    intro i j
    simp only [Matrix.sub_apply, map_sub, eval_mat_mul, hPmap, hQmap]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hQP_eval : ∀ i j, eval x ((Q * P - 1) i j) = (Qx * Px - 1) i j := by
    intro i j
    simp only [Matrix.sub_apply, map_sub, eval_mat_mul, hPmap, hQmap]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hQA : (Q * A'.map C).map (eval x) = Qx * A' := by
    ext a b
    rw [Matrix.map_apply, eval_mat_mul, hQmap, hAmap]
  have hF_eval : ∀ i j, eval x (flatten (Q * A'.map C * P) i j) = flatten (Qx * A' * Px) i j := by
    intro i j
    unfold flatten
    rw [eval_mat_mul, hQA, hPmap]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have hp := h ((P * Q - 1) i j) (Or.inl ⟨i, j, rfl⟩)
      rw [hPQ_eval] at hp
      exact sub_eq_zero.mp hp
    · ext i j
      have hp := h ((Q * P - 1) i j) (Or.inr (Or.inl ⟨i, j, rfl⟩))
      rw [hQP_eval] at hp
      exact sub_eq_zero.mp hp
    · intro i i' j j'
      have hp := h (flatten (Q * A'.map C * P) i j * flatten (Q * A'.map C * P) i' j' -
        flatten (Q * A'.map C * P) i j' * flatten (Q * A'.map C * P) i' j)
        (Or.inr (Or.inr ⟨i, i', j, j', rfl⟩))
      simp only [map_sub, map_mul, hF_eval] at hp
      exact sub_eq_zero.mp hp
  · rintro ⟨hPQ, hQP, hmin⟩ p hp
    rcases hp with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, j', rfl⟩
    · change eval x ((P * Q - 1) i j) = 0; rw [hPQ_eval, hPQ, sub_self]; rfl
    · change eval x ((Q * P - 1) i j) = 0; rw [hQP_eval, hQP, sub_self]; rfl
    · change eval x (flatten (Q * A'.map C * P) i j * flatten (Q * A'.map C * P) i' j' -
        flatten (Q * A'.map C * P) i j' * flatten (Q * A'.map C * P) i' j) = 0
      simp only [map_sub, map_mul, hF_eval, hmin i i' j j', sub_self]

private theorem proof_main :
    ∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
      {r s : ℕ} (e : Fin n ≃ Position r s), 1 < r → 1 < s →
      let A' := Matrix.reindex e e A
      let splits := ∃ P : (Matrix (Position r s) (Position r s) K)ˣ,
        ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
          ∀ i j, flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j = B i.1 i.2 * D j.1 j.2
      (splits ↔ (zeroLocus K (Ideal.span (equations A'))).Nonempty) ∧
      (∀ [IsAlgClosed K], splits ↔ Ideal.span (equations A') ≠ ⊤) := by
  intro K _ n A r s e _ _ A' splits
  have h1 : splits ↔ (zeroLocus K (Ideal.span (equations A'))).Nonempty := by
    constructor
    · rintro ⟨P, B, D, hBD⟩
      let x : Variables r s → K := fun v => match v with
        | .inl (i, j) => (P : Matrix (Position r s) (Position r s) K) i j
        | .inr (i, j) => (↑P⁻¹ : Matrix (Position r s) (Position r s) K) i j
      refine ⟨x, (eval_equations_iff A' x).mpr ⟨P.mul_inv, P.inv_mul, ?_⟩⟩
      intro i i' j j'
      change flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j *
          flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i' j' =
        flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j' *
          flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i' j
      rw [hBD, hBD, hBD, hBD]
      ring
    · rintro ⟨x, hx⟩
      obtain ⟨hPQ, hQP, hmin⟩ := (eval_equations_iff A' x).mp hx
      let Px : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j))
      let Qx : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j))
      let P : (Matrix (Position r s) (Position r s) K)ˣ := ⟨Px, Qx, hPQ, hQP⟩
      let M := flatten (Qx * A' * Px)
      by_cases hall : ∀ i j, M i j = 0
      · exact ⟨P, 0, 0, fun i j => by simpa [P, M] using hall i j⟩
      · push Not at hall
        obtain ⟨i₀, j₀, hne⟩ := hall
        let B : Matrix (Fin r) (Fin r) K := fun a b => M (a, b) j₀
        let D : Matrix (Fin s) (Fin s) K := fun c d => (M i₀ j₀)⁻¹ * M i₀ (c, d)
        refine ⟨P, B, D, fun i j => ?_⟩
        change M i j = M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j)
        have hm := hmin i i₀ j j₀
        calc M i j = (M i₀ j₀)⁻¹ * (M i j * M i₀ j₀) := by
              rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
          _ = (M i₀ j₀)⁻¹ * (M i j₀ * M i₀ j) := by rw [hm]
          _ = M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j) := by ring
  refine ⟨h1, ?_⟩
  intro _
  rw [h1]
  let I := Ideal.span (equations A')
  constructor
  · rintro ⟨x, hx⟩ htop
    have h1mem : (1 : MvPolynomial (Variables r s) K) ∈ Ideal.span (equations A') := by rw [htop]; trivial
    have h0 := hx (1 : MvPolynomial (Variables r s) K) h1mem
    simp at h0
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hrad : I.radical = ⊤ := by
      have h := vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K) I
      rw [hempty] at h
      rw [← h, eq_top_iff]
      intro p _
      rw [mem_vanishingIdeal_iff]
      intro x hx
      exact False.elim hx
    have h1rad : (1 : MvPolynomial (Variables r s) K) ∈ I.radical := by rw [hrad]; trivial
    obtain ⟨m, hm⟩ := h1rad
    rw [one_pow] at hm
    exact hne (Ideal.eq_top_of_isUnit_mem I hm isUnit_one)

end Mo468831

theorem OMA.solution : type_of% @OMA.S_mo_468831.main := Mo468831.proof_main
