import OMAStatements.S_arxiv_2608_08902
import Mathlib

open OMA.S_arxiv_2608_08902 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main := by
  intro N _ ω c s hω
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos N)).ne'
  have E : ∀ a : ZMod N, ω a = (N.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ a := by
    intro a
    have h1 : ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ a = ω a * N.totient := by
      calc ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * χ a
          = ∑ χ : DirichletCharacter ℂ N, ∑ b : ZMod N, ω b * (χ⁻¹ b * χ a) := by
            refine Finset.sum_congr rfl (fun χ _ => ?_)
            unfold OMA.S_arxiv_2608_08902.coefficient
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            ring
        _ = ∑ b : ZMod N, ω b * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ b * χ a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.mul_sum]
        _ = ∑ b : ZMod N, if b = a then ω a * N.totient else 0 := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            by_cases hb : IsUnit b
            · have h2 : ∀ χ : DirichletCharacter ℂ N, χ⁻¹ b = χ b⁻¹ := by
                intro χ
                rw [MulChar.inv_apply_eq_inv']
                symm
                apply eq_inv_of_mul_eq_one_left
                rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]
              simp only [h2]
              rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a]
              split_ifs with hba
              · rw [hba]
              · simp
            · rw [hω b hb, zero_mul]
              split_ifs with hba
              · rw [← hba, hω b hb, zero_mul]
              · rfl
        _ = ω a * N.totient := by simp
    rw [h1]
    field_simp
  refine ⟨fun hsum => ?_, ?_⟩
  · have hterm : ∀ m, term c s ω m = (N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s (⇑χ) m := by
      intro m
      calc term c s ω m = ∑ d ∈ (m + 1).divisors, ∑ χ : DirichletCharacter ℂ N,
            (N.totient : ℂ)⁻¹ * (coefficient ω χ *
              ((((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1) * χ (d : ZMod N))) := by
            unfold OMA.S_arxiv_2608_08902.term
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [E (d : ZMod N)]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun χ _ => ?_)
            ring
        _ = _ := by
            rw [Finset.sum_comm]
            unfold OMA.S_arxiv_2608_08902.term
            simp only [Finset.mul_sum]
    have H : HasSum (term c s ω) ((N.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * ∑' m, term c s (⇑χ) m) := by
      have h1 := (hasSum_sum (s := Finset.univ) (fun (χ : DirichletCharacter ℂ N) _ =>
        ((hsum χ).hasSum.mul_left (coefficient ω χ)))).mul_left ((N.totient : ℂ)⁻¹)
      have h2 : term c s ω = fun m => (N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * term c s (⇑χ) m := funext hterm
      rw [h2]
      exact h1
    exact ⟨H.summable, H.tsum_eq⟩
  · rintro χ (⟨hω', hχ⟩ | ⟨hω', hχ⟩)
    · have hχ1 : χ (-1) = -1 := hχ
      have hχ' : DirichletCharacter.Odd χ⁻¹ := by
        show χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', hχ1]
        norm_num
      have h : coefficient ω χ = -coefficient ω χ := by
        calc coefficient ω χ = ∑ a : ZMod N, ω (-a) * χ⁻¹ (-a) :=
              (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)).symm
          _ = ∑ a : ZMod N, -(ω a * χ⁻¹ a) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hω' a, hχ'.eval_neg _ a]
              ring
          _ = -coefficient ω χ := by
              unfold OMA.S_arxiv_2608_08902.coefficient
              rw [Finset.sum_neg_distrib]
      linear_combination (1 / 2 : ℂ) * h
    · have hχ1 : χ (-1) = 1 := hχ
      have hχ' : DirichletCharacter.Even χ⁻¹ := by
        show χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', hχ1]
        norm_num
      have h : coefficient ω χ = -coefficient ω χ := by
        calc coefficient ω χ = ∑ a : ZMod N, ω (-a) * χ⁻¹ (-a) :=
              (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)).symm
          _ = ∑ a : ZMod N, -(ω a * χ⁻¹ a) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hω' a, hχ'.eval_neg _ a]
              ring
          _ = -coefficient ω χ := by
              unfold OMA.S_arxiv_2608_08902.coefficient
              rw [Finset.sum_neg_distrib]
      linear_combination (1 / 2 : ℂ) * h
