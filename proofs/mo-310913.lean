import OMAStatements.S_mo_310913

namespace OMA.P_mo_310913

open OMA.S_mo_310913

theorem solution : ∀ (p D : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D),
    (∀ a b c d, coupling p a b c d → D * |p - 1/2| ≤ D * (b+c)) ∧
    ∃ a b c d, coupling p a b c d ∧ D * (b+c) = D * |p - 1/2| := by
  intro p D hp hp1 hD
  constructor
  · rintro a b c d ⟨ha, hb, hc, hd, hab, hcd, hac, hbd⟩
    apply mul_le_mul_of_nonneg_left _ hD
    rw [abs_le]
    constructor <;> linarith
  · by_cases h : p ≤ 1 / 2
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ⟨hp, by linarith, le_rfl, by norm_num, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      ring
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ⟨by norm_num, le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      ring

end OMA.P_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := OMA.P_mo_310913.solution
