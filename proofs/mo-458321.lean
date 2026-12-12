import OMAStatements.S_mo_458321
namespace OMA.Sol_mo_458321

theorem aux : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi →
    ((1 + ((lo+hi)/2-1) ≤ x) →
      (lo+hi)/2 ≤ x ∧ x ≤ hi ∧ hi-(lo+hi)/2 = (hi-lo)/2) ∧
    (¬ (1 + ((lo+hi)/2-1) ≤ x) →
      lo ≤ x ∧ x ≤ (lo+hi)/2 ∧ (lo+hi)/2-lo = (hi-lo)/2) := by
  intro x lo hi h1 h2
  refine ⟨fun h => ⟨by linarith, h2, by ring⟩, fun h => ⟨h1, ?_, by ring⟩⟩
  have := not_le.mp h
  linarith

end OMA.Sol_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := OMA.Sol_mo_458321.aux
