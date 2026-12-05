import OMAStatements.S_mo_334676
import Mathlib

/-!
Every nonzero term of the quantum coefficient has nonzero factors; the type conditions on
the inputs, the pairing and the fundamental classes then force p c - q c = i + j.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334676.main := by
  intro I D _ n p q c1deg V W virtualCycle evImage fund fund_type pairing pairing_type
    correspondence quantumCoeff i j x y hx hy
  have hx' : ∀ a, p a - q a ≠ i → x a = 0 := hx
  have hy' : ∀ a, p a - q a ≠ j → y a = 0 := hy
  have hcorr : ∀ d a b c, correspondence d a b c ≠ 0 →
      ∃ w, fund (2*n - c1deg d) w a b c ≠ 0 := by
    intro d a b c h
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply h
    show (virtualCycle d).sum _ = 0
    apply Finset.sum_eq_zero
    intro z _
    dsimp only
    split
    · rfl
    · rw [hall, mul_zero]
  have key : ∀ d c, p c - q c ≠ i + j → quantumCoeff x y d c = 0 := by
    intro d c hc
    show ∑ u, ∑ v, ∑ a, ∑ b, _ = 0
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_contra hne
    have h5 := right_ne_zero_of_mul hne
    have h4' := left_ne_zero_of_mul hne
    have h4 := right_ne_zero_of_mul h4'
    have h3' := left_ne_zero_of_mul h4'
    have h3 := right_ne_zero_of_mul h3'
    have h2' := left_ne_zero_of_mul h3'
    have h2 := right_ne_zero_of_mul h2'
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul h2')
    have e1 : p u - q u = i := by
      by_contra h
      exact h1 (hx' u h)
    have e2 : p v - q v = j := by
      by_contra h
      exact h2 (hy' v h)
    obtain ⟨f1, f2⟩ := pairing_type u a h3
    obtain ⟨g1, g2⟩ := pairing_type v b h4
    obtain ⟨w, hw⟩ := hcorr d a b c h5
    obtain ⟨k1, k2⟩ := fund_type _ w a b c hw
    exact hc (by omega)
  refine ⟨fun d => ?_, fun S t => ?_⟩
  · intro c hc
    exact key d c hc
  · intro c hc
    exact Finset.sum_eq_zero fun d _ => mul_eq_zero_of_right _ (key d c hc)
