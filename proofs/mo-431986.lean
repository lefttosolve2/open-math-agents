import OMAStatements.S_mo_431986
open OMA.S_mo_431986
namespace OMAAux_S_mo_431986

theorem main_aux : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (U : Set E) (c : E), IsPreconnected U → IsOpen U → DifferentiableOn ℂ f U →
    c ∈ U → IsMaxOn (fun x => ‖f x‖) U c → ∀ x ∈ U, ‖f x‖ = ‖f c‖  := by
  intro E F _ _ _ _ f U c hc ho hd hcU hm x hx
  exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hc ho hd hcU hm hx
end OMAAux_S_mo_431986

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by exact @OMAAux_S_mo_431986.main_aux
