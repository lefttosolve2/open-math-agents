import OMAStatements.S_mo_250205
import Mathlib

/-!
The derivations are `mkDerivation` of `X α ↦ X (α + single i 1)`; they commute since their
bracket kills every variable. The ideal `I n` is spanned by the variables `X α` with `α i ≠ 0`
for some `i < n`; it is stable under every `D i`, it is the kernel of the substitution killing
these variables (hence prime), and `X (single n 1)` lies in `I (n+1)` but not in `I n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250205.main := by
  classical
  intro J A
  let D : ℕ → Derivation ℚ A A := fun i =>
    MvPolynomial.mkDerivation ℚ (fun α : J => (MvPolynomial.X (α + Finsupp.single i 1) : A))
  have hDX : ∀ i α, D i (MvPolynomial.X α) = MvPolynomial.X (α + Finsupp.single i 1) := by
    intro i α
    exact MvPolynomial.mkDerivation_X ℚ _ α
  obtain ⟨T, hTm⟩ : ∃ T : ℕ → Set J, ∀ n α, α ∈ T n ↔ ∃ i < n, α i ≠ 0 :=
    ⟨fun n => {α | ∃ i < n, α i ≠ 0}, fun _ _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Ideal A, ∀ n, I n = Ideal.span (MvPolynomial.X '' T n) :=
    ⟨fun n => Ideal.span (MvPolynomial.X '' T n), fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → A →ₐ[ℚ] A, ∀ n α,
      φ n (MvPolynomial.X α) = if α ∈ T n then 0 else MvPolynomial.X α :=
    ⟨fun n => MvPolynomial.aeval (fun α : J => if α ∈ T n then (0 : A) else MvPolynomial.X α),
      fun _ _ => MvPolynomial.aeval_X _ _⟩
  have hC : ∀ n a, φ n (MvPolynomial.C a) = MvPolynomial.C a := fun n a => (φ n).commutes a
  have hTadd : ∀ n i α, α ∈ T n → α + Finsupp.single i 1 ∈ T n := by
    intro n i α hα
    rw [hTm] at hα ⊢
    obtain ⟨k, hk, h⟩ := hα
    refine ⟨k, hk, ?_⟩
    rw [Finsupp.add_apply]
    omega
  have hXmem : ∀ n α, α ∈ T n → (MvPolynomial.X α : A) ∈ I n := by
    intro n α h
    rw [hI]
    exact Ideal.subset_span ⟨α, h, rfl⟩
  have hdiff : ∀ n (p : A), p - φ n p ∈ I n := by
    intro n p
    induction p using MvPolynomial.induction_on with
    | C a => rw [hC, sub_self]; exact zero_mem _
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p α hp =>
      have hX : (MvPolynomial.X α : A) - φ n (MvPolynomial.X α) ∈ I n := by
        rw [hφ]
        split_ifs with h
        · rw [sub_zero]; exact hXmem n α h
        · rw [sub_self]; exact zero_mem _
      have e : p * MvPolynomial.X α - φ n (p * MvPolynomial.X α) =
          (p - φ n p) * MvPolynomial.X α +
            φ n p * (MvPolynomial.X α - φ n (MvPolynomial.X α)) := by
        rw [map_mul]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hX)
  have hker : ∀ n, I n = RingHom.ker (φ n) := by
    intro n
    apply le_antisymm
    · rw [hI, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ, if_pos hα]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have := hdiff n p
      rwa [hp, sub_zero] at this
  refine ⟨D, ?_, hDX, I, ?_, ?_, ?_⟩
  · intro i j p
    have h : ⁅D i, D j⁆ = 0 := by
      apply MvPolynomial.derivation_ext
      intro α
      simp only [Derivation.commutator_apply, hDX, Derivation.zero_apply]
      rw [add_right_comm, sub_self]
    have h2 := DFunLike.congr_fun h p
    rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h2
    exact h2
  · apply strictMono_nat_of_lt_succ
    intro n
    have hT : T n ⊆ T (n + 1) := by
      intro α hα
      rw [hTm] at hα ⊢
      obtain ⟨k, hk, h⟩ := hα
      exact ⟨k, by omega, h⟩
    have hle : I n ≤ I (n + 1) := by
      rw [hI, hI]
      exact Ideal.span_mono (Set.image_mono hT)
    have hmem : (MvPolynomial.X (Finsupp.single n 1) : A) ∈ I (n + 1) :=
      hXmem _ _ (by rw [hTm]; exact ⟨n, by omega, by rw [Finsupp.single_eq_same]; exact one_ne_zero⟩)
    have hnot : (MvPolynomial.X (Finsupp.single n 1) : A) ∉ I n := by
      rw [hker, RingHom.mem_ker, hφ, if_neg]
      · exact MvPolynomial.X_ne_zero _
      · rw [hTm]
        rintro ⟨k, hk, h⟩
        exact h (by rw [Finsupp.single_apply, if_neg (by omega)])
    exact lt_of_le_of_ne hle (fun h => hnot (h ▸ hmem))
  · intro n
    rw [hker]
    exact RingHom.ker_isPrime _
  · intro n i p hp
    rw [hI] at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      rw [hDX]
      exact Ideal.subset_span ⟨_, hTadd n i α hα, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx' hx =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')
