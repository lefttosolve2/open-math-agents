import OMAStatements.S_mo_161877
import Mathlib

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  have hσ : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ^4 = 1 → σ^2 = 1 := by
    decide +kernel
  have hz : ∀ a : Multiplicative (ZMod 2), a^2 = 1 := by decide +kernel
  rintro ⟨f,hf⟩
  let r : DihedralGroup 4 := DihedralGroup.r 1
  have horder : orderOf r = 4 := DihedralGroup.orderOf_r_one
  have h4 : (f r)^4 = 1 := by
    have hr4 : r^4 = 1 := by
      have hp := pow_orderOf_eq_one r
      simpa only [horder] using hp
    rw [← map_pow, hr4, map_one]
  have hA : ((f r).2 : Equiv.Perm (Fin 5))^4 = 1 :=
    congrArg (fun g => (g.2 : Equiv.Perm (Fin 5))) h4
  have h2 : (f r)^2 = 1 := Prod.ext (hz _) (Subtype.ext
    (hσ _ (Equiv.Perm.mem_alternatingGroup.mp (f r).2.property) hA))
  have hr := hf (by simpa only [map_pow, map_one] using h2 : f (r^2) = f 1)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hr
  rw [horder] at hd
  omega
