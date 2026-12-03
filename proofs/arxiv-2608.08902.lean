import OMAStatements.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

section
open scoped BigOperators
open OMA.S_arxiv_2608_08902
end

section
open scoped BigOperators
open OMA.S_arxiv_2608_08902
end

section
open scoped BigOperators
open OMA.S_arxiv_2608_08902
end

section
open scoped BigOperators
open OMA.S_arxiv_2608_08902
end

section
open scoped BigOperators
open OMA.S_arxiv_2608_08902
lemma oma_orthog {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) (x : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ x) = if a = x then (N.totient : ℂ) else 0 := by
  obtain ⟨u, rfl⟩ := ha
  simpa only [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit x
end

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

lemma oma_parity {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (χ : DirichletCharacter ℂ N)
    (h : (Function.Even ω ∧ χ.Odd) ∨ (Function.Odd ω ∧ χ.Even)) : coefficient ω χ = 0 := by
  have H (a : ZMod N) : ω (-a) * χ⁻¹ (-a) = -(ω a * χ⁻¹ a) := by
    have hr : χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := by rw [← map_mul]; simp
    rw [hr, MulChar.inv_apply_eq_inv χ (-1)]
    rcases h with ⟨hw,hc⟩|⟨hw,hc⟩
    · rw [hw a, show χ (-1) = -1 from hc]; simp
    · rw [hw a, show χ (-1) = 1 from hc]; simp
  have e := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)
  change (∑ a, ω (-a) * χ⁻¹ (-a)) = coefficient ω χ at e
  simp only [H, Finset.sum_neg_distrib] at e
  change -(coefficient ω χ) = coefficient ω χ at e
  linear_combination -e / 2

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

namespace OMA.S_arxiv_2608_08902

end OMA.S_arxiv_2608_08902

lemma coeff_sum_mul_char {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (d : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * χ d) =
      ∑ a : ZMod N, ω a * (∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ d) := by
  classical
  simp only [OMA.S_arxiv_2608_08902.coefficient]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  ring

lemma fourier_inversion_unit_supported {N : ℕ} [NeZero N]
    (ω : ZMod N → ℂ) (hω : ∀ a, ¬ IsUnit a → ω a = 0) (d : ZMod N) :
    (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N,
          OMA.S_arxiv_2608_08902.coefficient ω χ * χ d = ω d := by
  classical
  rw [coeff_sum_mul_char]
  have e (a : ZMod N) : ω a * (∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ d) =
      if a = d then ω a * (N.totient : ℂ) else 0 := by
    by_cases hu : IsUnit a
    · rw [oma_orthog hu d]; split <;> simp_all
    · simp [hω a hu]
  simp_rw [e]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hn : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  field_simp

open OMA.S_arxiv_2608_08902 in
lemma term_fourier_expand {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (c : ℕ → ℕ → ℂ) (s : ℂ) (hω : ∀ a, ¬ IsUnit a → ω a = 0) (m : ℕ) :
    term c s ω m = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s χ m := by
  classical
  unfold term
  conv_lhs => enter [2,d]; rw [← fourier_inversion_unit_supported ω hω (d : ZMod N)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro d hd
  ring

open OMA.S_arxiv_2608_08902 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  classical
  intro N inst ω c s hω
  refine ⟨?_, oma_parity ω⟩
  intro hs
  have h : HasSum (term c s ω) ((N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * ∑' m, term c s χ m) := by
    apply HasSum.congr_fun _ (term_fourier_expand ω c s hω)
    apply HasSum.mul_left
    apply hasSum_sum
    intro χ _
    exact (hs χ).hasSum.mul_left _
  exact ⟨h.summable, h.tsum_eq⟩
