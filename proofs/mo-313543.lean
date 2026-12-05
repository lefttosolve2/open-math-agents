import OMAStatements.S_mo_313543
import Mathlib

/-!
Take g = [S, T] with S, T the standard generators of SL(2, Z); g has trace 3.
Since S g⁻¹ S⁻¹ = g, we get g ^ (2k) = [g ^ k, S], so every power of g is a product of at most
two commutators. Hence the commutator length c n is bounded by 2 and c (n+1) / (n+1) tends to 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313543.main := by
  classical
  let S : OMA.S_mo_313543.G := ModularGroup.S
  let T : OMA.S_mo_313543.G := ModularGroup.T
  let g : OMA.S_mo_313543.G := S * T * S⁻¹ * T⁻¹
  have hgm : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; -1, 2] := by
    simp only [g, S, T, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two_of]
    norm_num [Matrix.mul_fin_two]
  have hconj : S * g⁻¹ * S⁻¹ = g := by
    apply Subtype.ext
    simp only [g, S, T, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_S, ModularGroup.coe_T, Matrix.adjugate_fin_two_of]
    norm_num [Matrix.mul_fin_two, Matrix.adjugate_fin_two_of]
  have hcomm : ∀ k : ℕ, OMA.S_mo_313543.comm (g ^ k) S = g ^ (2 * k) := by
    intro k
    have h1 : S * (g ^ k)⁻¹ * S⁻¹ = g ^ k := by
      rw [← inv_pow, ← conj_pow, hconj]
    calc OMA.S_mo_313543.comm (g ^ k) S = g ^ k * (S * (g ^ k)⁻¹ * S⁻¹) := by
          simp only [OMA.S_mo_313543.comm, mul_assoc]
      _ = g ^ (2 * k) := by rw [h1, ← pow_add, two_mul]
  have hF4 : ∀ n : ℕ, ∃ l : List (OMA.S_mo_313543.G × OMA.S_mo_313543.G),
      l.length ≤ 2 ∧ OMA.S_mo_313543.product l = g ^ n := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨[(g ^ k, S)], by simp, ?_⟩
      simp only [OMA.S_mo_313543.product, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hcomm]
    · refine ⟨[(g ^ k, S), (S, T)], by simp, ?_⟩
      simp only [OMA.S_mo_313543.product, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hcomm]
      rw [pow_succ]
      rfl
  have hex : ∀ n : ℕ, ∃ m, ∃ l : List (OMA.S_mo_313543.G × OMA.S_mo_313543.G),
      l.length = m ∧ OMA.S_mo_313543.product l = g ^ n := fun n => by
    obtain ⟨l, -, hl⟩ := hF4 n
    exact ⟨l.length, l, rfl, hl⟩
  have hc2 : ∀ n, Nat.find (hex n) ≤ 2 := by
    intro n
    obtain ⟨l, hl2, hl⟩ := hF4 n
    exact (Nat.find_min' (hex n) ⟨l, rfl, hl⟩).trans hl2
  refine ⟨g, ?_, fun n => Nat.find (hex n), fun n => ⟨Nat.find_spec (hex n),
    fun l hl => Nat.find_min' (hex n) ⟨l, rfl, hl⟩⟩, ?_⟩
  · rw [hgm, Matrix.trace_fin_two_of]
    norm_num
  · have hlim : Filter.Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) Filter.atTop
        (nhds (2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    rw [mul_one_div]
    gcongr
    exact_mod_cast hc2 (n + 1)
