import OMAStatements.S_mo_328156
import Mathlib

-- Problem: mo-328156
-- Upstream: https://mathoverflow.net/questions/328156
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  open OMA.S_mo_328156 Polynomial in
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf
    exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    simp [jet1IsRegular, jet1IsEtale, eisensteinJet, branchJet]
  · intro A _ _ f hf _ g
    refine ⟨⟨g %ₘ f, g /ₘ f⟩, ⟨(modByMonic_add_div g f).symm, degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨h, hd⟩
    obtain ⟨hq, hr⟩ := div_modByMonic_unique q r hf ⟨h.symm, hd⟩
    exact Prod.ext hr.symm hq.symm
  · intro R _ n hn p nInv pInv hN hP
    have hN' : C nInv * C (n : R) = 1 := by rw [← map_mul, hN, map_one]
    have hP' : C pInv * C p = 1 := by rw [← map_mul, hP, map_one]
    refine ⟨C pInv * C nInv * X, -C pInv, ?_⟩
    unfold eisensteinDerivPoly eisensteinPoly
    calc
      C pInv * C nInv * X * (C (n : R) * X ^ (n - 1)) + -C pInv * (X ^ n - C p) =
          C pInv * (C nInv * C (n : R)) * (X * X ^ (n - 1)) +
            -C pInv * X ^ n + C pInv * C p := by ring
      _ = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hn, hN', hP']
        ring
  · intro K _ n hn
    refine ⟨fun x => Or.inl (by simp [branchJacobian]), ?_, ?_⟩
    · simp [branchJacobian, zero_pow (show n - 1 ≠ 0 by omega)]
    · intro h x
      simp [branchJacobian, h]
