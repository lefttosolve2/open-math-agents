-- Upstream: statements/mo-434664.lean (declaration OMA.S_mo_434664.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_434664
import Mathlib

open OMA.S_mo_434664

theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  refine ⟨fun G mul one inv σ ha h1 h2 h3 h4 hs hsi hss => ?_,
    fun G H mulG mulH π q d Kbar Klift barPhi hq hd hπ hK x y => ?_, ?_⟩
  · have hl : ∀ a b, mul (inv a) (mul a b) = b := fun a b => by rw [← ha, h3, h1]
    have hr : ∀ a b, mul a (mul (inv a) b) = b := fun a b => by rw [← ha, h4, h1]
    have hs1 : σ one = one := by
      have e : σ one = mul (σ one) (σ one) := by rw [← hs, h1]
      calc σ one = mul (inv (σ one)) (mul (σ one) (σ one)) := (hl _ _).symm
        _ = one := by rw [← e, h3]
    have hi1 : inv one = one := by rw [← h2 (inv one), h3]
    refine ⟨fun h => ?_, fun g => ?_, fun g h => ?_, fun g h => ?_, fun g g' h => ?_⟩ <;>
      simp only [geoSym, hs, hsi, hss, ha, hl, hr, h3, h1, h2, hs1, hi1]
  · have hc : ∀ (n : ℕ) (c : ℚ), finSumQ n (fun _ => c) = n * c := by
      intro n c
      induction n with
      | zero => simp [finSumQ]
      | succ n ih => simp only [finSumQ, ih]; push_cast; ring
    have hm : ∀ (n : ℕ) (a : ℚ) (f : Fin n → ℚ),
        finSumQ n (fun i => a * f i) = a * finSumQ n f := by
      intro n
      induction n with
      | zero => intro a f; simp [finSumQ]
      | succ n ih => intro a f; simp only [finSumQ, ih]; ring
    have inner : ∀ i, finSumQ d (fun j => barPhi (π (mulG x (mulG (Klift i j) y)))) =
        (d : ℚ) * barPhi (mulH (π x) (mulH (Kbar i) (π y))) := by
      intro i
      simp only [hπ, hK]
      exact hc d _
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [inner, hm]
    rw [Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ hd']
  · have f1 : (-1 : Fin 3) = 2 := by decide
    have f2 : (-2 : Fin 3) = 1 := by decide
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by simp [d3Psi], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨r, b⟩
      fin_cases r <;> cases b <;> simp [d3Psi, d3Mul, f1, f2]
    · rintro ⟨r, b⟩ ⟨s, c⟩
      fin_cases r <;> cases b <;> fin_cases s <;> cases c <;> simp [d3Psi, d3Mul, f1, f2] <;> norm_num
    · simp [d3Psi, d3Mul, f1, f2] <;> norm_num
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [eisMul, chi1, f1, f2] <;> norm_num
    · intro r s
      fin_cases r <;> fin_cases s <;> simp [eisMul, chi1, chi2, f1, f2] <;> norm_num
    · simp [chi1, f1, f2] <;> norm_num
    · intro r
      fin_cases r <;> simp [chi1, chi2, d3Psi, f1, f2] <;> norm_num
