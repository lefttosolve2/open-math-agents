import OMAStatements.S_mo_392819

open Filter MeasureTheory Topology

namespace OMA.X_mo_392819

private theorem norm_adjoint_eq {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →L[𝕜] H) :
    ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ :=
  ContinuousLinearMap.adjoint.norm_map A

private theorem bound_change {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A B S : H →L[𝕜] H)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B‖ ≤
      2 * ‖S‖ * ‖B-A‖ := by
  let J := ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := H) (F := H)
  change ‖A*S*J A - B*S*J B‖ ≤ _
  have he : A*S*J A - B*S*J B = (A-B)*S*J A + B*S*(J A-J B) := by noncomm_ring
  rw [he]
  have hn : ‖A-B‖ = ‖B-A‖ := norm_sub_rev _ _
  have hnJ : ‖J A-J B‖ = ‖B-A‖ := by rw [← map_sub, norm_adjoint_eq, hn]
  have h₁ : ‖(A-B)*S*J A‖ ≤ ‖B-A‖ * ‖S‖ := by
    calc
      _ ≤ (‖A-B‖ * ‖S‖) * ‖J A‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [hn, norm_adjoint_eq]
        exact mul_le_of_le_one_right (by positivity) hA
  have h₂ : ‖B*S*(J A-J B)‖ ≤ ‖S‖ * ‖B-A‖ := by
    calc
      _ ≤ (‖B‖ * ‖S‖) * ‖J A-J B‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [hnJ]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hB) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  ring_nf
  rfl

end OMA.X_mo_392819

open OMA.X_mo_392819

theorem OMA.solution : type_of% @OMA.S_mo_392819.main := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA hAh hSt ε hε
  let r := (‖A‖+1)/2
  let D := 1-r^2
  have hr : ‖A‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg A).trans hr.le
  have hD : 0 < D := by dsimp [D]; nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1.le)]
  let δ := min (r-‖A‖) (ε*D/(4*(‖S‖+1)))
  let η := ε*D/2
  have hδ : 0 < δ := lt_min (sub_pos.mpr hr) (by positivity)
  have hη : 0 < η := by dsimp [η]; positivity
  let J := ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := H) (F := H)
  let R (T : ℕ) (w : Ω) :=
    S - St T w + A*S*J A - Ah T w * St T w * J (Ah T w)
  have hset (T : ℕ) :
      {w | ε ≤ ‖S - St T w‖} ⊆ {w | δ ≤ ‖Ah T w - A‖} ∪ {w | η ≤ ‖R T w‖} := by
    intro w hw
    by_contra! hbad
    have hb : ‖Ah T w - A‖ < δ ∧ ‖R T w‖ < η := by simpa only [Set.mem_union,
      Set.mem_setOf_eq, not_or, not_le] using hbad
    let B := Ah T w
    let Tm := St T w
    let E := A*S*J A - B*S*J B
    let Q := S - Tm
    have hBr : ‖B‖ ≤ r := by
      have he : B = (B-A)+A := by abel
      calc
        ‖B‖ ≤ ‖B-A‖+‖A‖ := by nth_rw 1 [he]; exact norm_add_le _ _
        _ ≤ r := by have hh := hb.1.le.trans (min_le_left _ _); change ‖B-A‖ ≤ r-‖A‖ at hh; linarith
    have hE : ‖E‖ ≤ η := by
      have hh : ‖B-A‖ ≤ ε*D/(4*(‖S‖+1)) := hb.1.le.trans (min_le_right _ _)
      calc
        _ ≤ 2 * ‖S‖ * ‖B-A‖ := bound_change A B S hA.le (hBr.trans hr1.le)
        _ ≤ (2 * (‖S‖+1)) * (ε*D/(4*(‖S‖+1))) := by
          gcongr
          linarith
        _ = η := by
          dsimp [η]
          field_simp [show 0 < ‖S‖+1 by positivity |>.ne']
          <;> ring
    have hBQ : ‖B*Q*J B‖ ≤ r^2 * ‖Q‖ := by
      calc
        _ ≤ (‖B‖*‖Q‖)*‖J B‖ := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ r*‖Q‖*r := by rw [norm_adjoint_eq]; gcongr
        _ = _ := by ring
    have he : Q = R T w - E - B*Q*J B := by dsimp [Q,R,E,B,Tm]; noncomm_ring
    have hnorm : ‖Q‖ ≤ ‖R T w‖+‖E‖+r^2*‖Q‖ := by
      calc
        _ = ‖R T w - E - B*Q*J B‖ := congrArg norm he
        _ ≤ ‖R T w - E‖ + ‖B*Q*J B‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) hBQ
    change ε ≤ ‖Q‖ at hw
    have hm := mul_le_mul_of_nonneg_left hw hD.le
    dsimp [η,D] at hb hE hm
    nlinarith only [hnorm, hb.2, hE, hm]
  have hhi (T : ℕ) :
      μ {w | ε ≤ ‖S-St T w‖} ≤ μ {w | δ ≤ ‖Ah T w-A‖} + μ {w | η ≤ ‖R T w‖} :=
    (measure_mono (hset T)).trans (measure_union_le _ _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => bot_le) hhi
  simpa [R,J] using (hAh δ hδ).add (hSt η hη)
