import OMAStatements.S_mo_65280
open OMA.S_mo_65280
namespace OMAAux_S_mo_65280

theorem main_aux : ¬ (∃ (π : DihedralGroup 0 →* Equiv.Perm (Fin 3)),
    π (DihedralGroup.sr 0) = Equiv.swap 0 1 ∧
    π (DihedralGroup.sr 1) = Equiv.swap 0 2 ∧
    ∃ s : Equiv.Perm (Fin 3) →* DihedralGroup 0, π.comp s = MonoidHom.id _) := by
  rintro ⟨π, -, -, s, hs⟩
  have hinj : Function.Injective s := by
    intro a b h
    have ha := DFunLike.congr_fun hs a
    have hb := DFunLike.congr_fun hs b
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  set c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hc
  have hc3 : c ^ 3 = 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have h3 : (s c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
  have hne : s c ≠ 1 := fun h => hc1 (hinj (h.trans (map_one s).symm))
  rcases h : s c with i | i
  · rw [h] at h3 hne
    rw [DihedralGroup.r_pow, DihedralGroup.one_def] at h3
    have h4 := DihedralGroup.r.inj h3
    have h5 : i = 0 := by
      change ℤ at i
      change i * (3 : ℤ) = 0 at h4
      have : i = 0 := by omega
      exact this
    exact hne (by rw [h5, DihedralGroup.one_def])
  · rw [h] at h3 hne
    rw [pow_succ, sq, DihedralGroup.sr_mul_self, one_mul, DihedralGroup.one_def] at h3
    cases h3
end OMAAux_S_mo_65280

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by exact @OMAAux_S_mo_65280.main_aux
