import OMAStatements.S_mo_234514

open OMA.S_mo_234514
set_option maxHeartbeats 850000 in
theorem OMA.solution : type_of% @OMA.S_mo_234514.main := by
  intro P D u v w ps _ hu hv hw qD W qX
  let C : Point := ![u*P 1*P 2*D 1*D 2,v*P 0*P 2*D 0*D 2,w*P 0*P 1*D 0*D 1]
  let f (X : Point) := C 0*X 0 + C 1*X 1 + C 2*X 2
  have hp : f P=0 := by
    dsimp [f,C]
    unfold quad at qD
    linear_combination P 0*P 1*P 2*qD
  have d0 (i : Fin 3) : D i≠0 := by
    have hd : (W i).d≠0 := fun e => by simpa [e] using (W i).ray
    intro h
    exact (mul_ne_zero hd (W i).slope_ne) (by simpa [h] using (W i).da)
  have x0 (i : Fin 3) : second P i (W i).a i≠0 := by
    intro h
    exact (mul_ne_zero (W i).l_ne (W i).slope_ne) (by simpa [h] using (W i).pa)
  have cne : C 0≠0 ∨ C 1≠0 ∨ C 2≠0 := by
    have no1 (i : Fin 3) : P i≠1 := fun h => (W i).slope_ne (by rw [h,sub_self])
    by_cases p0 : P 0=0
    · left
      have p1 : P 1≠0 := fun h => no1 2 (by linarith)
      have p2 : P 2≠0 := fun h => no1 1 (by linarith)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu p1) p2) (d0 1)) (d0 2)
    · by_cases p1 : P 1=0
      · right; left
        have p2 : P 2≠0 := fun h => no1 0 (by linarith)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv p0) p2) (d0 0)) (d0 2)
      · right; right
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw p0) p1) (d0 0)) (d0 1)
  have key (i : Fin 3) : D i*(1-(W i).a)*C i=second P i (W i).a i*f D := by
    have h := qX i
    fin_cases i
    · let a := (W 0).a
      have fact : a*((1-a)*(v*P 2+w*P 1)+a*quad 0 1 2 u v w P)=0 := by
        change u*(0+a*(P 1-0))*(0+a*(P 2-0)) + v*(1+a*(P 0-1))*(0+a*(P 2-0)) + w*(1+a*(P 0-1))*(0+a*(P 1-0))=0 at h
        unfold quad
        linear_combination h
      have hc := (mul_eq_zero.mp fact).resolve_left (W 0).a_ne
      change D 0*(1-a)*(u*P 1*P 2*D 1*D 2)=(1+a*(P 0-1))*((u*P 1*P 2*D 1*D 2)*D 0+(v*P 0*P 2*D 0*D 2)*D 1+(w*P 0*P 1*D 0*D 1)*D 2)
      unfold quad at hc
      linear_combination (-D 0*D 1*D 2*P 0)*hc
    · let a := (W 1).a
      have fact : a*((1-a)*(u*P 2+w*P 0)+a*quad 0 1 2 u v w P)=0 := by
        change u*(1+a*(P 1-1))*(0+a*(P 2-0)) + v*(0+a*(P 0-0))*(0+a*(P 2-0)) + w*(0+a*(P 0-0))*(1+a*(P 1-1))=0 at h
        unfold quad
        linear_combination h
      have hc := (mul_eq_zero.mp fact).resolve_left (W 1).a_ne
      change D 1*(1-a)*(v*P 0*P 2*D 0*D 2)=(1+a*(P 1-1))*((u*P 1*P 2*D 1*D 2)*D 0+(v*P 0*P 2*D 0*D 2)*D 1+(w*P 0*P 1*D 0*D 1)*D 2)
      unfold quad at hc
      linear_combination (-D 0*D 1*D 2*P 1)*hc
    · let a := (W 2).a
      have fact : a*((1-a)*(u*P 1+v*P 0)+a*quad 0 1 2 u v w P)=0 := by
        change u*(0+a*(P 1-0))*(1+a*(P 2-1)) + v*(0+a*(P 0-0))*(1+a*(P 2-1)) + w*(0+a*(P 0-0))*(0+a*(P 1-0))=0 at h
        unfold quad
        linear_combination h
      have hc := (mul_eq_zero.mp fact).resolve_left (W 2).a_ne
      change D 2*(1-a)*(w*P 0*P 1*D 0*D 1)=(1+a*(P 2-1))*((u*P 1*P 2*D 1*D 2)*D 0+(v*P 0*P 2*D 0*D 2)*D 1+(w*P 0*P 1*D 0*D 1)*D 2)
      unfold quad at hc
      linear_combination (-D 0*D 1*D 2*P 2)*hc

  have fvertex (i : Fin 3) : f (vertex i)=C i := by
    fin_cases i
    · change C 0*1+C 1*0+C 2*0=C 0
      ring
    · change C 0*0+C 1*1+C 2*0=C 1
      ring
    · change C 0*0+C 1*0+C 2*1=C 2
      ring
  have fsecond (i : Fin 3) : f (second P i (W i).a)=(1-(W i).a)*C i := by
    have hh := fvertex i
    dsimp [f,second] at hp hh ⊢
    linear_combination (W i).a*hp + (1-(W i).a)*hh
  have side (i : Fin 3) : f (sideIntersection D (second P i (W i).a) (W i).t)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (d0 i)
    have a0 := (W i).a0
    have hs := fsecond i
    have kk := key i
    dsimp only [sideIntersection] at a0
    dsimp only [f,sideIntersection] at hs ⊢
    dsimp only [f] at kk
    linear_combination (D i*(W i).t)*hs + (W i).t*kk + (C 0*D 0+C 1*D 1+C 2*D 2)*a0
  have shifted (i : Fin 3) : f (W i).shifted=0 := by
    have r : D i*(1-(W i).a)=(W i).e*second P i (W i).a i := by
      linear_combination (1-(W i).a)*(W i).da - (W i).e*(W i).pa - (P i-1)*(W i).ratio
    have kk := key i
    rw [r] at kk
    have z : f D=(W i).e*C i := by
      apply (mul_left_cancel₀ (x0 i))
      linear_combination -kk
    have hh := fvertex i
    dsimp only [f,SideConstruction.shifted] at hp hh z ⊢
    linear_combination z+(W i).e*hp-(W i).e*hh
  dsimp only
  intro M N hM hN
  have line (X : Point) (h : X=P ∨ ∃ i,X=sideIntersection D (second P i (W i).a) (W i).t ∨ X=(W i).shifted) : f X=0 := by
    rcases h with rfl | ⟨i,rfl | rfl⟩
    · exact hp
    · exact side i
    · exact shifted i
  have hm := line M hM
  have hn := line N hN
  dsimp only [f] at hp hm hn
  unfold det
  rcases cne with h | h | h
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (M 1*N 2-M 2*N 1)*hp-(P 1*N 2-P 2*N 1)*hm+(P 1*M 2-P 2*M 1)*hn
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (M 2*N 0-M 0*N 2)*hp-(P 2*N 0-P 0*N 2)*hm+(P 2*M 0-P 0*M 2)*hn
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (M 0*N 1-M 1*N 0)*hp-(P 0*N 1-P 1*N 0)*hm+(P 0*M 1-P 1*M 0)*hn
