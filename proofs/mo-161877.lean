import OMAStatements.S_mo_161877
open OMA.S_mo_161877
namespace OMAAux_S_mo_161877
set_option maxRecDepth 20000 in
lemma key5 : ∀ x : Equiv.Perm (Fin 5), x ^ 4 = 1 → x ^ 2 ≠ 1 → Equiv.Perm.sign x = -1 := by decide
theorem main_aux :
    ¬ ∃ f : DihedralGroup 4 →* Multiplicative (ZMod 2) × alternatingGroup (Fin 5),
      Function.Injective f  := by
  rintro ⟨f, hf⟩
  have key : ∀ x : alternatingGroup (Fin 5), x ^ 4 = 1 → x ^ 2 = 1 := by
    intro x h
    by_contra h2
    have e : Equiv.Perm.sign (x : Equiv.Perm (Fin 5)) = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
    have o := key5 x (congrArg Subtype.val h) (fun e2 => h2 (Subtype.ext e2))
    rw [e] at o
    exact absurd o (by decide)
  have z2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := by decide
  have h4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
  have h2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 := by decide
  have a4 : (f (DihedralGroup.r 1)) ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  have : (f (DihedralGroup.r 1)) ^ 2 = 1 := by
    refine Prod.ext ?_ ?_
    · exact z2 _
    · exact key _ (congrArg Prod.snd a4)
  rw [← map_pow] at this
  exact h2 (hf (this.trans (map_one f).symm))
end OMAAux_S_mo_161877

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by exact @OMAAux_S_mo_161877.main_aux
