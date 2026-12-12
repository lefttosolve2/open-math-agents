import OMAStatements.S_mo_250205

open OMA.S_mo_250205

namespace OMA.P_mo_250205

open MvPolynomial

abbrev PA := MvPolynomial (ℕ →₀ ℕ) ℚ

def S (n : ℕ) : Set (ℕ →₀ ℕ) := {α | ∃ i < n, α i ≠ 0}

noncomputable def phi (n : ℕ) : PA →ₐ[ℚ] PA :=
  open Classical in aeval (fun α => if α ∈ S n then (0 : PA) else X α)

noncomputable def II (n : ℕ) : Ideal PA := Ideal.span (X '' S n)

noncomputable def DD (i : ℕ) : Derivation ℚ PA PA :=
  mkDerivation ℚ (fun α : ℕ →₀ ℕ => (X (α + Finsupp.single i 1) : PA))

lemma DD_X (i : ℕ) (α : ℕ →₀ ℕ) : DD i (X α) = X (α + Finsupp.single i 1) := by
  simp [DD, mkDerivation_X]

lemma sub_phi_mem (n : ℕ) (p : PA) : p - phi n p ∈ II n := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p q hp hq =>
    have := (II n).add_mem hp hq
    rw [map_add]
    convert this using 1
    ring
  | mul_X p α hp =>
    by_cases h : α ∈ S n
    · have hx : (X α : PA) ∈ II n := Ideal.subset_span ⟨α, h, rfl⟩
      have : phi n (p * X α) = 0 := by simp [phi, h]
      rw [this, sub_zero]
      exact (II n).mul_mem_left p hx
    · have : phi n (p * X α) = phi n p * X α := by simp [phi, h]
      rw [this]
      have := (II n).mul_mem_right (X α) hp
      convert this using 1
      ring

lemma II_eq_ker (n : ℕ) : II n = RingHom.ker (phi n) := by
  apply le_antisymm
  · rw [II, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    simp [phi, hα]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have := sub_phi_mem n p
    rw [hp, sub_zero] at this
    exact this

lemma II_prime (n : ℕ) : (II n).IsPrime := by
  rw [II_eq_ker]
  exact RingHom.ker_isPrime _

lemma S_mono (n : ℕ) : S n ⊆ S (n + 1) := by
  rintro α ⟨i, hi, h⟩
  exact ⟨i, by omega, h⟩

lemma II_lt (n : ℕ) : II n < II (n + 1) := by
  rw [lt_iff_le_and_ne]
  constructor
  · exact Ideal.span_mono (Set.image_mono (S_mono n))
  · intro h
    have h1 : (X (Finsupp.single n 1) : PA) ∈ II (n + 1) :=
      Ideal.subset_span ⟨Finsupp.single n 1, ⟨n, by omega, by simp⟩, rfl⟩
    rw [← h, II_eq_ker, RingHom.mem_ker] at h1
    have hn : Finsupp.single n 1 ∉ S n := by
      rintro ⟨i, hi, hne⟩
      apply hne
      rw [Finsupp.single_apply, if_neg (by omega)]
    simp [phi, hn, X_ne_zero] at h1

lemma DD_mem (n i : ℕ) (p : PA) (hp : p ∈ II n) : DD i p ∈ II n := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, ⟨j, hj, hne⟩, rfl⟩ := hx
    rw [DD_X]
    apply Ideal.subset_span
    refine ⟨α + Finsupp.single i 1, ⟨j, hj, ?_⟩, rfl⟩
    simp only [Finsupp.add_apply]
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (II n).add_mem hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (II n).add_mem ((II n).mul_mem_left a hx) ((II n).mul_mem_right _ hx')

lemma DD_comm (i j : ℕ) (p : PA) : DD i (DD j p) = DD j (DD i p) := by
  have h : ⁅DD i, DD j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro α
    rw [Derivation.commutator_apply, DD_X, DD_X, DD_X, DD_X, add_right_comm, sub_self]
    rfl
  have := congrArg (fun E : Derivation ℚ PA PA => E p) h
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

end OMA.P_mo_250205

open OMA.P_mo_250205
theorem OMA.solution : type_of% @OMA.S_mo_250205.main := by
  intro J A
  refine ⟨DD, fun i j p => DD_comm i j p, fun i α => DD_X i α, II, ?_, II_prime,
    fun n i p hp => DD_mem n i p hp⟩
  exact strictMono_nat_of_lt_succ II_lt
