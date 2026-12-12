import OMAStatements.S_mo_441615
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Tactic.Linarith

open OMA.S_mo_441615

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma dualBound {Q : H →L[ℝ] ℝ} (hq : ‖Q‖ ≤ 1) (x : H) :
    Q x ≤ ‖x‖ := by
  calc
    Q x ≤ ‖Q x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm x
    _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hq

private lemma localLaw (w : H) (S : Submodule ℝ H) (δ : ℝ) :
    (∀ h ∈ S, ‖w‖ ≤ ‖w + h‖ + δ) ↔ WeakFlux w S δ := by
  constructor
  · intro hmin
    let x : H ⧸ S := Submodule.Quotient.mk w
    have hx : ‖w‖ ≤ ‖x‖ + δ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨y, hy, hy'⟩ := Submodule.Quotient.norm_mk_lt x hε
      have hmem : y - w ∈ S := (Submodule.Quotient.eq S).mp hy
      have ht := hmin _ hmem
      rw [add_sub_cancel] at ht
      linarith
    obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ x
    let Q : H →L[ℝ] ℝ := L.comp S.mkQL
    have hQ : ‖Q‖ ≤ 1 := by
      refine Q.opNorm_le_bound zero_le_one fun v => ?_
      rw [one_mul]
      calc
        ‖Q v‖ ≤ ‖L‖ * ‖S.mkQL v‖ := L.le_opNorm _
        _ ≤ ‖S.mkQL v‖ := mul_le_of_le_one_left (norm_nonneg _) hL
        _ ≤ ‖v‖ := Submodule.Quotient.norm_mk_le S v
    have hval : Q w = ‖x‖ := by
      change L x = ‖x‖
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using he
    have hw : ‖w‖ ≤ Q w + δ := by rw [hval]; exact hx
    refine ⟨Q, hQ, hw, ?_, ?_⟩
    · intro h hh
      change L (Submodule.Quotient.mk h) = 0
      rw [Submodule.Quotient.mk_eq_zero S |>.mpr hh, map_zero]
    · intro h ε hε hp hm
      have hu := (dualBound hQ _).trans hp
      have hl := (dualBound hQ _).trans hm
      rw [map_add, map_smul, smul_eq_mul] at hu
      rw [map_sub, map_smul, smul_eq_mul] at hl
      rw [← abs_of_pos hε, ← abs_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨Q, hn, hw, hz, _⟩ h hh
    have hi := dualBound hn (w + h)
    rw [map_add, hz h hh, add_zero] at hi
    exact hw.trans (add_le_add_left hi _)

theorem OMA.solution : type_of% @OMA.S_mo_441615.main := by
  intro X E Y ι _ _ _ _ _ μ U D V A δ
  constructor
  · intro h i
    apply (localLaw _ _ _).mp
    rintro _ ⟨ψ, hψ, rfl⟩
    simpa only [map_add] using h i ψ hψ
  · intro h i ψ hψ
    rw [map_add]
    exact (localLaw _ _ _).mpr (h i) (D i ψ) ⟨ψ, hψ, rfl⟩
