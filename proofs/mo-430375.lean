import OMAStatements.S_mo_430375
import Mathlib

/-!
A zero sum of values 0, 1, -sqrt 2 forces a count identity a = b * sqrt 2, so by irrationality
b = 0 and a = 0: the shell is the single all-none word, the mass is 0, and the limit is 0.
The Gibbs parameter t solves t * (1 + sqrt 2) = log (sqrt 2).
-/

open OMA.S_mo_430375 in
theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  have hkey : ∀ (n : ℕ) (x : Fin (n+1) → A), (∑ i, f (x i)) = 0 → x = fun _ => none := by
    intro n x hs
    have hpt : ∀ i, f (x i) = (if x i = some true then (1:ℝ) else 0)
        - (if x i = some false then (1:ℝ) else 0) * Real.sqrt 2 := by
      intro i
      rcases x i with _ | _ | _ <;> simp [OMA.S_mo_430375.f]
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_boole, Finset.sum_boole] at hs
    have hb : (Finset.univ.filter fun i => x i = some false).card = 0 := by
      by_contra hb
      exact (irrational_sqrt_two.natCast_mul hb).ne_nat (Finset.univ.filter fun i => x i = some true).card (by linarith)
    rw [hb, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
    funext i
    have h1 := hs (Finset.mem_univ i)
    have h2 := hb (Finset.mem_univ i)
    show x i = none
    generalize x i = y at h1 h2 ⊢
    rcases y with _ | _ | _ <;> simp_all
  have h1 : ∀ n δ, 0 < δ → shell n δ = {fun _ => none} := by
    intro n δ hδ
    ext x
    simp only [OMA.S_mo_430375.shell, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Set.mem_Icc]
    have hneg : mean (fun a => -f a) x = -mean f x := by
      simp only [OMA.S_mo_430375.mean, Finset.sum_neg_distrib, neg_div]
    rw [hneg]
    constructor
    · rintro ⟨⟨h0, _⟩, h0', _⟩
      apply hkey
      have hm : mean f x = 0 := by linarith
      have hpos : (0:ℝ) < n + 1 := by positivity
      rw [OMA.S_mo_430375.mean, div_eq_zero_iff] at hm
      exact hm.resolve_right hpos.ne'
    · rintro rfl
      have hm : mean f (fun _ : Fin (n+1) => (none : A)) = 0 := by
        simp [OMA.S_mo_430375.mean, OMA.S_mo_430375.f]
      rw [hm, neg_zero]
      exact ⟨⟨le_rfl, hδ.le⟩, le_rfl, hδ.le⟩
  have h2 : ∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0 := by
    have hs : (0:ℝ) < Real.sqrt 2 := by positivity
    have hne : (1 + Real.sqrt 2) ≠ 0 := by positivity
    obtain ⟨t, hc⟩ : ∃ c : ℝ, c * (1 + Real.sqrt 2) = Real.log (Real.sqrt 2) :=
      ⟨_, div_mul_cancel₀ _ hne⟩
    have h3 : t = Real.log (Real.sqrt 2) + -(t * Real.sqrt 2) := by linear_combination hc
    have he : Real.exp t = Real.sqrt 2 * Real.exp (-(t * Real.sqrt 2)) := by
      calc Real.exp t = Real.exp (Real.log (Real.sqrt 2) + -(t * Real.sqrt 2)) :=
            congrArg Real.exp h3
        _ = Real.sqrt 2 * Real.exp (-(t * Real.sqrt 2)) := by
            rw [Real.exp_add, Real.exp_log hs]
    have key : Real.exp (t * 1) * 1 + Real.exp (t * -Real.sqrt 2) * (-Real.sqrt 2) = 0 := by
      simp only [mul_one, mul_neg]
      rw [he]
      ring
    have hsum : (∑ a : A, p t a * f a) = 0 := by
      simp only [OMA.S_mo_430375.p]
      generalize (∑ b : A, Real.exp (t * f b)) = Z
      simp only [Fintype.sum_option, Fintype.sum_bool, OMA.S_mo_430375.f]
      linear_combination Z⁻¹ * key
    refine ⟨t, hsum, ?_⟩
    simp only [mul_neg, Finset.sum_neg_distrib, hsum, neg_zero]
  have h3 : ∀ n δ, 0 < δ → mass n δ = 0 := by
    intro n δ hδ
    rw [OMA.S_mo_430375.mass, h1 n δ hδ, Finset.filter_singleton, if_neg (by simp),
      Finset.card_empty, Nat.cast_zero, zero_div]
  have h5 : ∀ t, 0 < p t (some true) := by
    intro t
    unfold OMA.S_mo_430375.p
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty)
  refine ⟨h1, h2, h3, ⟨fun _ => 0, ?_, tendsto_const_nhds⟩, h5⟩
  intro δ hδ
  have hfun : (fun n => mass n δ) = fun _ => 0 := funext fun n => h3 n δ hδ
  rw [hfun]
  exact tendsto_const_nhds
