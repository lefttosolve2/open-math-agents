import OMAStatements.S_mo_360297
import Mathlib.Tactic

-- Problem: On norms of Boolean functions (mo-360297)
-- Upstream: formal-conjectures statements/mo-360297.lean:26 (declaration OMA.S_mo_360297.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
--
-- REFUTATION of the formalized statement (the informal MO question, as a
-- statement about a constant fraction of coordinates, is unaffected).
--
-- The Lean version quantifies over EVERY real ε with 0 < ε ≤ 1 - δ. Take
-- n = 1 and any f : Fin 2 → Bool. A two-point Walsh transform gives
-- walshNumerator f = 2 for every such f (the coefficients are |a+b| and
-- |a-b| with a, b ∈ {+1, -1} in some order, so their absolute values are
-- 2 and 0), hence walshNorm f = 2 / 2 = 1 and the hypothesis forces
-- δ = 1 / sqrt 2, which is < 1. Now ε := (1 - δ) / 2 satisfies
-- 0 < ε ≤ 1 - δ, but the budget ε * 2^1 = 1 - 1/sqrt 2 < 1 admits only
-- hamming f g = 0, i.e. g = f. The required gain
-- walshNorm g ≥ walshNorm f + c * ε * sqrt 2 then reads 1 ≥ 1 + c * ε * sqrt 2,
-- impossible for any c > 0.


/-- Every two-point sign vector has Walsh numerator 2. -/
theorem hnum (f : Fin (2 ^ 1) → Bool) : OMA.S_mo_360297.walshNumerator f = 2 := by
  classical
  show ∑ x : Fin (2 ^ 1), |∑ y : Fin (2 ^ 1), OMA.S_mo_360297.character x y * OMA.S_mo_360297.sign (f y)| = 2
  revert f
  decide

theorem hW (f : Fin (2 ^ 1) → Bool) : OMA.S_mo_360297.walshNorm (n := 1) f = 1 := by
  show (OMA.S_mo_360297.walshNumerator f : ℝ) / (2 ^ 1 : ℕ) = _
  rw [hnum f]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  intro h
  obtain ⟨c, hc, hall⟩ := h
  -- the squeezed data: n = 1, any f, δ = 1 / sqrt 2, ε = (1 - δ) / 2
  have hsqrt : Real.sqrt (2 : ℝ) > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hδlt : 1 / Real.sqrt 2 < 1 := by
    have : Real.sqrt 2 > 1 := by
      have hsq : (1 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
    rw [div_lt_one hsqrt]; exact this
  set δ : ℝ := 1 / Real.sqrt 2
  have hδpos : 0 < δ := by
    show 0 < 1 / Real.sqrt 2
    exact one_div_pos.mpr hsqrt
  set ε : ℝ := (1 - δ) / 2 with hεdef
  have hδlt1 : δ < 1 := hδlt
  have hεpos : 0 < ε := by linarith [hδlt1]
  have hεle : ε ≤ 1 - δ := by linarith [hδlt1]
  have hδeq : OMA.S_mo_360297.walshNorm (n := 1) (fun _ => false) =
      δ * Real.sqrt (2 ^ 1 : ℕ) := by
    rw [hW]
    show (1 : ℝ) = δ * Real.sqrt (2 ^ 1 : ℕ)
    norm_cast
    show (1 : ℝ) = δ * Real.sqrt 2
    show (1 : ℝ) = 1 / Real.sqrt 2 * Real.sqrt 2
    field_simp [hsqrt.ne']
  have htwo : (2 ^ 1 : ℕ) = (2 : ℝ) := by norm_cast
  obtain ⟨g, hgm, hgain⟩ := hall 1 (fun _ => false) δ ε hδeq hεpos hεle
  -- the budget ε * 2 < 1 forces g = f
  have hbud : ε * (2 ^ 1 : ℕ) < 1 := by
    show ε * 2 < 1
    rw [hεdef]
    have : (1 - δ) / 2 * 2 = 1 - δ := by ring
    rw [this]; linarith [hδlt]
  have h0 : OMA.S_mo_360297.hamming (fun _ => false) g = 0 := by
    have key : (OMA.S_mo_360297.hamming (fun _ => false) g : ℝ) < 1 := by
      calc (OMA.S_mo_360297.hamming (fun _ => false) g : ℝ)
          ≤ ε * (2 ^ 1 : ℕ) := hgm
        _ < 1 := hbud
    by_contra hne
    have : (OMA.S_mo_360297.hamming (fun _ => false) g : ℝ) ≥ 1 := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  have hgf : g = fun _ => false := by
    apply funext; intro i
    by_contra hne
    have hin : i ∈ Finset.univ.filter (fun x => (fun _ => false) x ≠ g x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
    rw [OMA.S_mo_360297.hamming] at h0
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hin
    exact absurd hin (by simpa)
  -- gain demanded across g = f is impossible
  rw [hgf] at hgain
  have hp : 0 < c * ε * Real.sqrt (2 ^ 1 : ℕ) := by
    have : 0 < Real.sqrt (2 ^ 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hcon : c * ε * Real.sqrt (2 ^ 1 : ℕ) ≤ 0 := by linarith
  linarith
