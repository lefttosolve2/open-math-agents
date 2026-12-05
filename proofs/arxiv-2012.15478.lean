import OMAStatements.S_arxiv_2012_15478

/-!
Proof (Doğa Özden and Claude) of Lemma 7.2 of arXiv:2012.15478 (Mellor–Smith, "N-quandles of
links").

Following the paper's proof, carried out in the permutation group of `Q`: write `A, B, C` for
the point symmetries `x ↦ x^a, x^b, x^c` (Mathlib's `Rack.act'`). The 2-relations give
`A² = B² = 1`; relation R1 `c^{ab} = c` gives, via `act' (x ◃ y) = act' x * act' y * (act' x)⁻¹`,
that `C` commutes with `P = A * B` (the operator of the word `ba`); this is the part of the
paper's Lemma 7.1 that is used. Then, exactly as in the paper:
* P1 is R3 rewritten with the inverse operation (`(ab)^{-t} = (ba)^t` since `A² = B² = 1`);
* P2 follows from P1 because `C` commutes with `P^t`;
* from R2, `a^c = b^{(ba)^{t+1}} = b^{(ab)^t a} = a^{c̄a}` (using `a^a = a`, `b^b = b` and R3),
  which gives P3: `a^{cac} = a`;
* from P2, `b^c = a^{(ba)^t}`, so `b^{cbc} = a^{(ba)^t bc} = b` by R2, which is P4.
-/

namespace OMA.P2012_15478

open OMA.S_arxiv_2012_15478

theorem main_proof : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb h1 h2 h3
  set A := Rack.act' a with hA
  set B := Rack.act' b with hB
  set C := Rack.act' c with hC
  set P := A * B with hP
  have eA : ∀ x, ex x a = A x := fun x => rfl
  have eB : ∀ x, ex x b = B x := fun x => rfl
  have eC : ∀ x, ex x c = C x := fun x => rfl
  have eCi : ∀ x, exInv x c = C⁻¹ x := fun x => rfl
  have eI : ∀ x, exIter b a t x = (P ^ t) x := by
    intro x; simp only [exIter, hP, Equiv.Perm.coe_pow]; rfl
  have eI' : ∀ x, exIter a b t x = ((B * A) ^ t) x := by
    intro x; simp only [exIter, Equiv.Perm.coe_pow]; rfl
  have hAA : A * A = 1 := Equiv.ext fun x => by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; rw [← eA, ← eA]; exact ha x
  have hBB : B * B = 1 := Equiv.ext fun x => by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; rw [← eB, ← eB]; exact hb x
  have hAi : A⁻¹ = A := inv_eq_of_mul_eq_one_left hAA
  have hBi : B⁻¹ = B := inv_eq_of_mul_eq_one_left hBB
  have hQ : B * A = P⁻¹ := by rw [hP, mul_inv_rev, hAi, hBi]
  have hconj : B * (A * C * A⁻¹) * B⁻¹ = C := by
    have := congrArg Rack.act' h1
    simp only [ex, Rack.ad_conj] at this
    exact this
  have hcP : C * P = P * C := by
    have : C * (A⁻¹ * B⁻¹) = (A⁻¹ * B⁻¹) * C := by
      calc C * (A⁻¹ * B⁻¹) = (A⁻¹ * B⁻¹) * (B * (A * C * A⁻¹) * B⁻¹) := by group
        _ = (A⁻¹ * B⁻¹) * C := by rw [hconj]
    rw [hAi, hBi] at this; exact this
  have hcPt : ∀ n : ℕ, C * P ^ n = P ^ n * C := fun n => ((Commute.pow_right hcP n) : _)
  have fa : A a = a := Quandle.fix
  have fb : B b = b := Quandle.fix
  rw [eI'] at h3
  rw [eI] at h2
  have h3' : C (((P⁻¹) ^ t) b) = a := by rw [← hQ]; exact h3
  -- P1
  have P1 : (P ^ t) (C⁻¹ a) = b := by
    rw [← h3']
    show (P ^ t * C⁻¹ * C * (P⁻¹) ^ t) b = b
    rw [show P ^ t * C⁻¹ * C * (P⁻¹) ^ t = 1 by group, Equiv.Perm.one_apply]
  have P2 : C⁻¹ ((P ^ t) a) = b := by
    have : C⁻¹ * P ^ t = P ^ t * C⁻¹ := by
      calc C⁻¹ * P ^ t = C⁻¹ * (P ^ t * C) * C⁻¹ := by group
        _ = C⁻¹ * (C * P ^ t) * C⁻¹ := by rw [hcPt]
        _ = P ^ t * C⁻¹ := by group
    rw [← P1]
    show (C⁻¹ * P ^ t) a = (P ^ t * C⁻¹) a
    rw [this]
  -- C a = A (C⁻¹ a)
  have hCa : C a = A (C⁻¹ a) := by
    have s1 : (P ^ t * A * B) b = C a := by
      have e0 : (P ^ t * A * B * C * B * P ^ t * A) a = (P ^ t * A * B) (ex (ex ((P ^ t) a) b) c) := by
        show (P ^ t * A * B) (C (B ((P ^ t) (A a)))) = _
        rw [fa]; rfl
      rw [← h2, ← e0]
      have w1 : P ^ t * A * B = P ^ (t + 1) := by rw [pow_succ, hP, mul_assoc]
      have w2 : B * P ^ t * A = (P⁻¹) ^ (t + 1) := by
        rw [← hQ, pow_succ', hP, mul_assoc B, mul_pow_mul, mul_assoc]
      have w3 : P ^ t * A * B * C * B * P ^ t * A = C := by
        calc P ^ t * A * B * C * B * P ^ t * A = (P ^ t * A * B) * C * (B * P ^ t * A) := by
              simp only [mul_assoc]
          _ = P ^ (t + 1) * C * (P⁻¹) ^ (t + 1) := by rw [w1, w2]
          _ = C * P ^ (t + 1) * (P⁻¹) ^ (t + 1) := by rw [hcPt]
          _ = C := by group
      rw [w3]
    rw [← s1]
    show (P ^ t * A) (B b) = A (C⁻¹ a)
    rw [fb, hP, mul_pow_mul, hQ, Equiv.Perm.mul_apply]
    congr 1
    rw [← h3']
    show ((P⁻¹) ^ t) b = (C⁻¹ * C * (P⁻¹) ^ t) b
    rw [show C⁻¹ * C * (P⁻¹) ^ t = (P⁻¹) ^ t by group]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eI, eCi]; exact P1
  · rw [eI, eCi]; exact P2
  · rw [eC, eA, eC, hCa]
    show (C * A * A * C⁻¹) a = a
    rw [mul_assoc C, hAA, mul_one, mul_inv_cancel, Equiv.Perm.one_apply]
  · rw [eC, eB, eC]
    have : C b = (P ^ t) a := by
      rw [← P2]; show (C * C⁻¹ * P ^ t) a = (P ^ t) a; rw [mul_inv_cancel, one_mul]
    rw [this]; exact h2

end OMA.P2012_15478

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := OMA.P2012_15478.main_proof
