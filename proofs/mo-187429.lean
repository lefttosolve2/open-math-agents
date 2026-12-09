import OMAStatements.S_mo_187429

open OMA.S_mo_187429
open scoped InnerProductSpace

namespace Weyl187429

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma adj2 (a b : V →ₗ[ℂ] V) (hadj : ∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ) (u v : V) :
    ⟪a u, v⟫_ℂ = ⟪u, b v⟫_ℂ := by
  have h := hadj v u
  calc ⟪a u, v⟫_ℂ = (starRingEnd ℂ) ⟪v, a u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪b v, u⟫_ℂ := by rw [h]
    _ = ⟪u, b v⟫_ℂ := inner_conj_symm _ _

lemma it_zero (b : V →ₗ[ℂ] V) (n : ℕ) : b^[n] (0 : V) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma a_iter (a b : V →ₗ[ℂ] V) (hc : ∀ v : V, a (b v) - b (a v) = v) (n : ℕ) (w : V) :
    a (b^[n + 1] w) = ((n : ℂ) + 1) • b^[n] w + b^[n + 1] (a w) := by
  induction n with
  | zero =>
    have := sub_eq_iff_eq_add.mp (hc w)
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, zero_add,
      one_smul]
    exact this
  | succ n ih =>
    have h1 : a (b (b^[n + 1] w)) = b^[n + 1] w + b (a (b^[n + 1] w)) :=
      sub_eq_iff_eq_add.mp (hc _)
    rw [Function.iterate_succ_apply' b (n + 1) w, h1, ih, map_add, map_smul,
      ← Function.iterate_succ_apply' b n w, ← Function.iterate_succ_apply' b (n + 1) (a w)]
    push_cast
    module

lemma gram (a b : V →ₗ[ℂ] V) (hadj : ∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (hc : ∀ v : V, a (b v) - b (a v) = v) (u0 : V) (hu : a u0 = 0) (hn : ‖u0‖ = 1) :
    ∀ m n : ℕ, ⟪b^[m] u0, b^[n] u0⟫_ℂ = if m = n then ((n.factorial : ℕ) : ℂ) else 0 := by
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => simp [inner_self_eq_norm_sq_to_K, hn]
    | succ k =>
      rw [Function.iterate_zero, id_eq, Function.iterate_succ_apply', ← adj2 a b hadj, hu,
        inner_zero_left]
      simp
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply', hadj]
    cases n with
    | zero => simp [hu]
    | succ k =>
      rw [a_iter a b hc k u0, hu, it_zero, add_zero, inner_smul_right, ih k]
      by_cases h : m = k
      · subst h
        simp [Nat.factorial_succ]
      · simp [h]

lemma sqrt_inv_sq (x : ℝ) (hx : 0 < x) :
    (((Real.sqrt x : ℝ) : ℂ)⁻¹) * ((((Real.sqrt x : ℝ) : ℂ)⁻¹) * (x : ℂ)) = 1 := by
  have h : ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx.le
  have h0 : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  rw [← h]
  field_simp

lemma fact_pos (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

lemma core (a b : V →ₗ[ℂ] V) (hadj : ∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (hc : ∀ v : V, a (b v) - b (a v) = v)
    (hirr : ∀ W : Submodule ℂ V, (∀ w ∈ W, a w ∈ W) → (∀ w ∈ W, b w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hvac : ∃ v : V, v ≠ 0 ∧ a v = 0) :
    ∃ e : ℕ → V, Orthonormal ℂ e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧ a (e 0) = 0 ∧
      (∀ n : ℕ, a (e (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e n) ∧
      (∀ n : ℕ, b (e n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e (n + 1)) := by
  obtain ⟨v, hv0, hv⟩ := hvac
  set u0 : V := (((‖v‖⁻¹ : ℝ)) : ℂ) • v with hu0def
  have hu : a u0 = 0 := by rw [hu0def, map_smul, hv, smul_zero]
  have hn : ‖u0‖ = 1 := by
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    rw [hu0def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hg := gram a b hadj hc u0 hu hn
  set e : ℕ → V := fun n => (((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹) • b^[n] u0 with hedef
  have hort : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [hedef, inner_smul_left, inner_smul_right, hg, map_inv₀, Complex.conj_ofReal]
    by_cases h : i = j
    · subst h
      simp only [if_true]
      have := sqrt_inv_sq (i.factorial : ℝ) (fact_pos i)
      simpa using this
    · simp [h]
  have hs0 : ∀ n : ℕ, (((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    intro n
    exact_mod_cast (Real.sqrt_pos.mpr (fact_pos n)).ne'
  have ht0 : ∀ n : ℕ, (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) ≠ 0 := by
    intro n
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have htt : ∀ n : ℕ, (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) *
      (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) = (n : ℂ) + 1 := by
    intro n
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    exact_mod_cast this
  have hsf : ∀ n : ℕ, (((Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ)) =
      (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) * (((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) := by
    intro n
    have : Real.sqrt (((n + 1).factorial : ℕ) : ℝ) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      exact Real.sqrt_mul (by positivity) _
    rw [this]
    push_cast
    rfl
  have hA : ∀ n : ℕ, a (b^[n + 1] u0) = ((n : ℂ) + 1) • b^[n] u0 := by
    intro n
    rw [a_iter a b hc n u0, hu, it_zero, add_zero]
  have he0 : a (e 0) = 0 := by
    simp only [hedef, map_smul, Function.iterate_zero, id_eq, hu, smul_zero]
  have heA : ∀ n : ℕ, a (e (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e n := by
    intro n
    simp only [hedef, map_smul, hA, smul_smul]
    congr 1
    rw [hsf n]
    have h1 := hs0 n
    have h2 := ht0 n
    have h3 := htt n
    rw [← h3]
    field_simp
  have heB : ∀ n : ℕ, b (e n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e (n + 1) := by
    intro n
    simp only [hedef, map_smul, smul_smul]
    rw [Function.iterate_succ_apply' b n u0]
    congr 1
    rw [hsf n]
    have h1 := hs0 n
    have h2 := ht0 n
    field_simp
  refine ⟨e, hort, ?_, he0, heA, heB⟩
  set W : Submodule ℂ V := Submodule.span ℂ (Set.range e) with hW
  have hWa : ∀ w ∈ W, a w ∈ W := by
    have : W ≤ W.comap a := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp [he0]
      | succ n =>
        simp only [SetLike.mem_coe, Submodule.mem_comap, heA]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    intro w hw
    exact this hw
  have hWb : ∀ w ∈ W, b w ∈ W := by
    have : W ≤ W.comap b := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, heB]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n + 1, rfl⟩)
    intro w hw
    exact this hw
  rcases hirr W hWa hWb with h | h
  · exfalso
    have : e 0 ∈ W := Submodule.subset_span ⟨0, rfl⟩
    rw [h, Submodule.mem_bot] at this
    have h1 := hort.1 0
    rw [this] at h1
    simp at h1
  · exact h

lemma vac_of_eig (a b : V →ₗ[ℂ] V) (hadj : ∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (hc : ∀ v : V, a (b v) - b (a v) = v) (v : V) (hv : v ≠ 0) (l : ℂ)
    (hl : b (a v) = l • v) : ∃ w : V, w ≠ 0 ∧ a w = 0 := by
  by_contra H
  push Not at H
  have hne : ∀ k : ℕ, a^[k] v ≠ 0 := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact H _ ih
  have hP : ∀ k : ℕ, b (a (a^[k] v)) = (l - (k : ℂ)) • a^[k] v := by
    intro k
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hc (a (a^[k] v))
      rw [ih, map_smul] at h1
      have h2 : b (a (a (a^[k] v))) = (l - ((k + 1 : ℕ) : ℂ)) • a (a^[k] v) := by
        have h3 : b (a (a (a^[k] v))) = (l - (k : ℂ)) • a (a^[k] v) - a (a^[k] v) := by
          linear_combination (norm := module) (-1 : ℂ) • h1
        rw [h3]
        push_cast
        module
      exact h2
  have key : ∀ k : ℕ, (k : ℝ) ≤ l.re := by
    intro k
    have hx := norm_pos_iff.mpr (hne k)
    have e1 : ⟪a (a^[k] v), a (a^[k] v)⟫_ℂ = (l - (k : ℂ)) * ⟪a^[k] v, a^[k] v⟫_ℂ := by
      rw [adj2 a b hadj, hP k, inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e1
    have e2 := congrArg Complex.re e1
    simp [pow_two, Complex.mul_re] at e2
    nlinarith [mul_self_nonneg ‖a (a^[k] v)‖, mul_pos hx hx]
  obtain ⟨k, hk⟩ := exists_nat_gt l.re
  have := key k
  linarith

lemma rot_K (c d : ℂ) (hcd : ‖d‖ < ‖c‖) :
    (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ))⁻¹ * (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ))⁻¹ *
      (c * (starRingEnd ℂ) c - d * (starRingEnd ℂ) d) = 1 := by
  have hpos : 0 < ‖c‖ ^ 2 - ‖d‖ ^ 2 := by
    have := norm_nonneg d
    nlinarith
  have h1 : c * (starRingEnd ℂ) c = (((‖c‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : d * (starRingEnd ℂ) d = (((‖d‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ)) *
      (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ)) = (((‖c‖ ^ 2 - ‖d‖ ^ 2 : ℝ)) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have h0 : (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [h1, h2, ← Complex.ofReal_sub, ← h3]
  field_simp

lemma rot_adj (a b : V →ₗ[ℂ] V) (hadj : ∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ) (c d : ℂ) :
    ∀ u v : V, ⟪rotB a b c d u, v⟫_ℂ = ⟪u, rotA a b c d v⟫_ℂ := by
  intro u v
  simp only [rotA, rotB, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, map_inv₀, Complex.conj_ofReal,
    Complex.conj_conj, hadj, adj2 a b hadj]

lemma rot_comm (a b : V →ₗ[ℂ] V) (hc : ∀ v : V, a (b v) - b (a v) = v) (c d : ℂ)
    (hcd : ‖d‖ < ‖c‖) :
    ∀ v : V, rotA a b c d (rotB a b c d v) - rotB a b c d (rotA a b c d v) = v := by
  intro v
  have h1 := sub_eq_iff_eq_add.mp (hc v)
  have hK := rot_K c d hcd
  simp only [rotA, rotB, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, h1]
  linear_combination (norm := module) hK • v

lemma rot_irr (a b : V →ₗ[ℂ] V)
    (hirr : ∀ W : Submodule ℂ V, (∀ w ∈ W, a w ∈ W) → (∀ w ∈ W, b w ∈ W) → W = ⊥ ∨ W = ⊤)
    (c d : ℂ) (hcd : ‖d‖ < ‖c‖) :
    ∀ W : Submodule ℂ V, (∀ w ∈ W, rotA a b c d w ∈ W) → (∀ w ∈ W, rotB a b c d w ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  intro W hWa hWb
  apply hirr W
  · intro w hw
    have hK := rot_K c d hcd
    have : a w = (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ))⁻¹ •
        ((starRingEnd ℂ) c • rotA a b c d w - d • rotB a b c d w) := by
      simp only [rotA, rotB, LinearMap.smul_apply, LinearMap.add_apply]
      linear_combination (norm := module) (-1 : ℂ) • hK • a w
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hWa w hw))
      (Submodule.smul_mem _ _ (hWb w hw)))
  · intro w hw
    have hK := rot_K c d hcd
    have : b w = (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ))⁻¹ •
        (c • rotB a b c d w - (starRingEnd ℂ) d • rotA a b c d w) := by
      simp only [rotA, rotB, LinearMap.smul_apply, LinearMap.add_apply]
      linear_combination (norm := module) (-1 : ℂ) • hK • b w
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hWb w hw))
      (Submodule.smul_mem _ _ (hWa w hw)))

end Weyl187429

theorem OMA.solution : type_of% @OMA.S_mo_187429.main := by
  intro V _ _ a b hadj hc hirr c d hcd hvac
  obtain ⟨v, hv0, l, hl⟩ := hvac
  obtain ⟨w, hw0, hw⟩ := Weyl187429.vac_of_eig (rotA a b c d) (rotB a b c d)
    (Weyl187429.rot_adj a b hadj c d) (Weyl187429.rot_comm a b hc c d hcd) v hv0 l hl
  exact Weyl187429.core (rotA a b c d) (rotB a b c d) (Weyl187429.rot_adj a b hadj c d)
    (Weyl187429.rot_comm a b hc c d hcd) (Weyl187429.rot_irr a b hirr c d hcd) ⟨w, hw0, hw⟩
