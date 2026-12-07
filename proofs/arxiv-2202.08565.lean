import OMAStatements.S_arxiv_2202_08565
import Mathlib
namespace OMA.P2202

open MvPolynomial

variable {n d : ℕ}

noncomputable def phi (s : OMA.S_arxiv_2202_08565.VeroneseVariables n d →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  s.sum (fun a k => k • a.val)

theorem phi_add (s1 s2 : OMA.S_arxiv_2202_08565.VeroneseVariables n d →₀ ℕ) :
    phi (s1 + s2) = phi s1 + phi s2 := by
  unfold phi
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem phi_single (a : OMA.S_arxiv_2202_08565.VeroneseVariables n d) (k : ℕ) :
    phi (Finsupp.single a k) = k • a.val := by
  unfold phi
  exact Finsupp.sum_single_index (zero_smul _ _)

theorem phi_degree (s : OMA.S_arxiv_2202_08565.VeroneseVariables n d →₀ ℕ) :
    (phi s).degree = d * s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [phi]
  | single_add a k s _ _ IH =>
    rw [phi_add, map_add, phi_single, map_add, IH, map_nsmul, a.2, Finsupp.degree_single]
    simp only [smul_eq_mul]
    ring

theorem subst_monomial (K : Type*) [Field K] (s : OMA.S_arxiv_2202_08565.VeroneseVariables n d →₀ ℕ)
    (c : K) : OMA.S_arxiv_2202_08565.substitution K n d (monomial s c) = monomial (phi s) c := by
  induction s using Finsupp.induction generalizing c with
  | zero =>
    simp only [OMA.S_arxiv_2202_08565.substitution, phi, Finsupp.sum_zero_index]
    rw [← C_apply, aeval_C]
    rfl
  | single_add a k s _ _ IH =>
    have hsplit : monomial (Finsupp.single a k + s) c =
        monomial (Finsupp.single a k) 1 * monomial s c := by
      rw [monomial_mul, one_mul]
    rw [hsplit, map_mul, IH, phi_add, phi_single]
    simp only [OMA.S_arxiv_2202_08565.substitution, aeval_monomial, map_one, one_mul,
      monomial_pow, one_pow]
    rw [Finsupp.prod_single_index (by simp), monomial_mul, one_mul]

theorem exists_le_degree (b : Fin (n + 1) →₀ ℕ) :
    ∀ k : ℕ, k ≤ b.degree → ∃ c ≤ b, c.degree = k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, zero_le, by simp⟩
  | succ k IH =>
    intro hk
    obtain ⟨c, hcb, hck⟩ := IH (by omega)
    have hne : c ≠ b := by rintro rfl; omega
    obtain ⟨i, hi⟩ : ∃ i, c i < b i := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hcb (fun i => hall i))
    refine ⟨c + Finsupp.single i 1, ?_, by rw [map_add, hck, Finsupp.degree_single]⟩
    intro j
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using hcb j

theorem decomp (hd : 0 < d) : ∀ t : ℕ, ∀ b : Fin (n + 1) →₀ ℕ, b.degree = t * d →
    ∃ s : OMA.S_arxiv_2202_08565.VeroneseVariables n d →₀ ℕ, s.degree = t ∧ phi s = b := by
  intro t
  induction t with
  | zero =>
    intro b hb
    refine ⟨0, by simp, ?_⟩
    simp only [zero_mul] at hb
    rw [Finsupp.degree_eq_zero_iff] at hb
    rw [hb]; simp [phi]
  | succ t IH =>
    intro b hb
    obtain ⟨c, hcb, hcd⟩ := exists_le_degree b d (by rw [hb]; nlinarith)
    have hbc : (b - c).degree = t * d := by
      have : b = (b - c) + c := (tsub_add_cancel_of_le hcb).symm
      have h2 := congrArg Finsupp.degree this
      rw [map_add, hcd, hb] at h2
      nlinarith
    obtain ⟨s, hs, hphi⟩ := IH (b - c) hbc
    refine ⟨s + Finsupp.single ⟨c, hcd⟩ 1, ?_, ?_⟩
    · rw [map_add, hs, Finsupp.degree_single]
    · rw [phi_add, phi_single, hphi, one_smul]
      exact tsub_add_cancel_of_le hcb

end OMA.P2202

open MvPolynomial OMA.P2202 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ hd t
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro p hp
    rw [Submodule.mem_comap]
    rw [mem_homogeneousSubmodule] at hp ⊢
    rw [p.as_sum, map_sum]
    apply IsHomogeneous.sum
    intro s hs
    simp only [AlgHom.toLinearMap_apply, subst_monomial]
    apply isHomogeneous_monomial
    have hsd0 := hp (mem_support_iff.1 hs)
    have hsd : s.degree = t := by rw [Finsupp.degree_eq_weight_one]; exact hsd0
    rw [phi_degree, hsd, mul_comm]
  · intro q hq
    rw [mem_homogeneousSubmodule] at hq
    rw [q.as_sum]
    apply Submodule.sum_mem
    intro b hb
    have hbd0 := hq (mem_support_iff.1 hb)
    have hbd : b.degree = t * d := by rw [Finsupp.degree_eq_weight_one]; exact hbd0
    obtain ⟨s, hst, hs⟩ := decomp hd t b hbd
    refine ⟨monomial s (coeff b q), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_homogeneousSubmodule]
      apply isHomogeneous_monomial
      exact hst
    · simp only [AlgHom.toLinearMap_apply, subst_monomial, hs]
