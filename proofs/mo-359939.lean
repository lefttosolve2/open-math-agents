import OMAStatements.S_mo_359939

namespace OMA.Disproof_mo_359939

open OMA.S_mo_359939

private lemma harm_const (c : ℂ) : Harm (fun _ : ℝ × ℝ => c) := by
  refine ⟨contDiff_const, fun p => ?_⟩
  simp [dx, dy, deriv_const]

private lemma exact_const (c : ℂ) : ExactForm (fun _ : ℝ × ℝ => c) := by
  refine ⟨fun p => (2 * c) * (p.1 : ℂ), ?_, ?_⟩
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  · funext p
    have hd : HasDerivAt (fun t : ℝ => (2 * c) * (t : ℂ)) (2 * c) p.1 := by
      simpa using ((hasDerivAt_id p.1).ofReal_comp).const_mul (2 * c)
    simp [db, dx, dy, hd.deriv, deriv_const]

end OMA.Disproof_mo_359939

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359939.main) := by
  intro hmain
  rcases hmain with h1 | h2
  · obtain ⟨eh, _, huniq⟩ := h1 0 (OMA.Disproof_mo_359939.harm_const 0).1
    have heq1 : ((0 : OMA.S_mo_359939.Coeff), (0 : OMA.S_mo_359939.Coeff)) = eh :=
      huniq (0, 0) ⟨OMA.Disproof_mo_359939.exact_const 0,
        OMA.Disproof_mo_359939.harm_const 0, by simp⟩
    have heq2 : ((-1 : OMA.S_mo_359939.Coeff), (1 : OMA.S_mo_359939.Coeff)) = eh :=
      huniq (-1, 1) ⟨OMA.Disproof_mo_359939.exact_const (-1),
        OMA.Disproof_mo_359939.harm_const 1, by ext p; simp⟩
    have h01 : (0 : ℂ) = 1 :=
      congrArg (fun x : OMA.S_mo_359939.Coeff × OMA.S_mo_359939.Coeff => x.2 (0, 0))
        (heq1.trans heq2.symm)
    exact zero_ne_one h01
  · obtain ⟨h, _, huniq⟩ := h2 0 (OMA.Disproof_mo_359939.harm_const 0).1
    have heq1 : (0 : OMA.S_mo_359939.Coeff) = h :=
      huniq 0 ⟨OMA.Disproof_mo_359939.harm_const 0, by
        convert OMA.Disproof_mo_359939.exact_const 0 using 1
        ext p; simp⟩
    have heq2 : (1 : OMA.S_mo_359939.Coeff) = h :=
      huniq 1 ⟨OMA.Disproof_mo_359939.harm_const 1, by
        convert OMA.Disproof_mo_359939.exact_const (-1) using 1
        ext p; simp⟩
    have h01 : (0 : ℂ) = 1 :=
      congrArg (fun x : OMA.S_mo_359939.Coeff => x (0, 0)) (heq1.trans heq2.symm)
    exact zero_ne_one h01
