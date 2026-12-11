import OMAStatements.S_mo_376563

namespace OMA.S_mo_376563

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]

private lemma sum_prod_mul_prod {m : I → ℕ}
    (A B : ∀ i : I, Matrix (Fin (m i)) (Fin (m i)) R)
    (a c : ∀ i : I, Fin (m i)) :
    ∑ b : (∀ i : I, Fin (m i)),
      (∏ i : I, A i (a i) (b i)) * (∏ i : I, B i (b i) (c i)) =
    ∏ i : I, (A i * B i) (a i) (c i) := by
  symm
  calc ∏ i : I, (A i * B i) (a i) (c i)
      = ∏ i : I, ∑ j : Fin (m i), A i (a i) j * B i j (c i) := by
          refine Finset.prod_congr rfl (fun i _ => Matrix.mul_apply)
    _ = ∑ b : (∀ i : I, Fin (m i)), ∏ i : I, (A i (a i) (b i) * B i (b i) (c i)) :=
          Fintype.prod_sum (fun i j => A i (a i) j * B i j (c i))
    _ = ∑ b : (∀ i : I, Fin (m i)),
          (∏ i : I, A i (a i) (b i)) * (∏ i : I, B i (b i) (c i)) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.prod_mul_distrib)

omit [DecidableEq I] in
private lemma prod_one_matrix {m : I → ℕ} (a c : ∀ i : I, Fin (m i)) :
    (∏ i : I, (1 : Matrix (Fin (m i)) (Fin (m i)) R) (a i) (c i)) =
    if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ i : I, a i ≠ c i := Function.ne_iff.mp h
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Helpers

section GraphEquivs

variable {V E : Type}

private def edgeInEquiv (Γ : OrientedGraph V E) (d : E → ℕ) :
    EdgeIdx d ≃ ∀ v : V, InIdx Γ d v where
  toFun β v := restrictIn v β
  invFun f e := f (Γ.tgt e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext v ⟨e, he⟩
    subst he
    rfl

private def edgeOutEquiv (Γ : OrientedGraph V E) (d : E → ℕ) :
    EdgeIdx d ≃ ∀ v : V, OutIdx Γ d v where
  toFun α v := restrictOut v α
  invFun f e := f (Γ.src e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext v ⟨e, he⟩
    subst he
    rfl

private def edgeSigmaInEquiv (Γ : OrientedGraph V E) : E ≃ Σ v : V, InEdge Γ v where
  toFun e := ⟨Γ.tgt e, ⟨e, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨v, ⟨e, he⟩⟩
    subst he
    rfl

private def edgeSigmaOutEquiv (Γ : OrientedGraph V E) : E ≃ Σ v : V, OutEdge Γ v where
  toFun e := ⟨Γ.src e, ⟨e, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨v, ⟨e, he⟩⟩
    subst he
    rfl

private lemma prod_edge_eq_prod_in [Fintype V] [Fintype E] [DecidableEq V]
    (Γ : OrientedGraph V E) {R : Type*} [CommMonoid R] (F : E → R) :
    ∏ e : E, F e = ∏ v : V, ∏ e : InEdge Γ v, F e.1 := by
  rw [Fintype.prod_equiv (edgeSigmaInEquiv Γ) F (fun p => F p.2.1) (fun _ => rfl)]
  exact Fintype.prod_sigma (fun p : Σ v : V, InEdge Γ v => F p.2.1)

private lemma prod_edge_eq_prod_out [Fintype V] [Fintype E] [DecidableEq V]
    (Γ : OrientedGraph V E) {R : Type*} [CommMonoid R] (F : E → R) :
    ∏ e : E, F e = ∏ v : V, ∏ e : OutEdge Γ v, F e.1 := by
  rw [Fintype.prod_equiv (edgeSigmaOutEquiv Γ) F (fun p => F p.2.1) (fun _ => rfl)]
  exact Fintype.prod_sigma (fun p : Σ v : V, OutEdge Γ v => F p.2.1)

end GraphEquivs

section EdgeTensor

variable {E : Type} [Fintype E] [DecidableEq E] {R : Type} [CommRing R] {d : E → ℕ}

omit [DecidableEq E] in
private def edgeTensorMatrix (M : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R) :
    Matrix (EdgeIdx d) (EdgeIdx d) R :=
  fun a b => ∏ e : E, M e (a e) (b e)

private lemma edgeTensorMatrix_mul (M N : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R) :
    edgeTensorMatrix M * edgeTensorMatrix N = edgeTensorMatrix (fun e => M e * N e) := by
  ext a c
  rw [Matrix.mul_apply]
  exact sum_prod_mul_prod M N a c

omit [DecidableEq E] in
private lemma edgeTensorMatrix_one :
    edgeTensorMatrix (d := d) (R := R) (fun _ => 1) = 1 := by
  ext a c
  simp only [edgeTensorMatrix, Matrix.one_apply]
  exact prod_one_matrix a c

end EdgeTensor

section TensorOps

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {Γ : OrientedGraph V E} {G : Type} [Group G] {R : Type} [CommRing R] {d : E → ℕ}

private lemma spinNetworkEval_eq_trace (sn : SpinNetwork Γ G R d) (A : Connection E G) :
    spinNetworkEval sn A = Matrix.trace (intertwinerMatrix sn * transportMatrix sn A) := by
  unfold spinNetworkEval Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  exact mul_comm _ _

omit [Fintype V] in
private lemma transportMatrix_eq_edgeTensor (sn : SpinNetwork Γ G R d) (A : Connection E G) :
    transportMatrix sn A = edgeTensorMatrix (fun e => sn.rep e (A e)) := rfl

private lemma edgeTensor_intertwiner_comm (sn : SpinNetwork Γ G R d) (g : GaugeTrans V G) :
    edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹) * intertwinerMatrix sn =
    intertwinerMatrix sn * edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))⁻¹) := by
  ext α β
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      (∑ α' : EdgeIdx d,
        edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹) α α' * intertwinerMatrix sn α' β) =
      ∏ v : V, ∑ αv : OutIdx Γ d v,
        (∏ e : OutEdge Γ v, sn.rep e.1 (g v)⁻¹ (restrictOut v α e) (αv e)) *
        sn.intertwiner v αv (restrictIn v β) := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (edgeOutEquiv Γ d) _ _ (fun α' => ?_)
    dsimp only [edgeTensorMatrix, intertwinerMatrix]
    rw [prod_edge_eq_prod_out Γ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun e _ => ?_)
    rw [e.2]
    rfl
  have hrhs :
      (∑ β' : EdgeIdx d,
        intertwinerMatrix sn α β' * edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))⁻¹) β' β) =
      ∏ v : V, ∑ βv : InIdx Γ d v,
        sn.intertwiner v (restrictOut v α) βv *
        (∏ e : InEdge Γ v, sn.rep e.1 (g v)⁻¹ (βv e) (restrictIn v β e)) := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (edgeInEquiv Γ d) _ _ (fun β' => ?_)
    dsimp only [edgeTensorMatrix, intertwinerMatrix]
    rw [prod_edge_eq_prod_in Γ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun e _ => ?_)
    rw [e.2]
    rfl
  rw [hlhs, hrhs]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  exact sn.intertwines v (g v)⁻¹ (restrictOut v α) (restrictIn v β)

private lemma spinNetworkEval_gaugeAct (sn : SpinNetwork Γ G R d)
    (g : GaugeTrans V G) (A : Connection E G) :
    spinNetworkEval sn (gaugeAct Γ g A) = spinNetworkEval sn A := by
  rw [spinNetworkEval_eq_trace, spinNetworkEval_eq_trace]
  have hT : transportMatrix sn (gaugeAct Γ g A) =
      edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) *
      transportMatrix sn A *
      edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹) := by
    rw [transportMatrix_eq_edgeTensor, transportMatrix_eq_edgeTensor,
      edgeTensorMatrix_mul, edgeTensorMatrix_mul]
    congr 1
    funext e
    simp [gaugeAct, map_mul]
  have hinv :
      edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))⁻¹) *
      edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) = 1 := by
    rw [edgeTensorMatrix_mul]
    have h1 : (fun e => sn.rep e (g (Γ.tgt e))⁻¹ * sn.rep e (g (Γ.tgt e))) = fun _ => 1 := by
      funext e
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [h1, edgeTensorMatrix_one]
  calc Matrix.trace (intertwinerMatrix sn * transportMatrix sn (gaugeAct Γ g A))
      = Matrix.trace ((intertwinerMatrix sn *
          (edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) * transportMatrix sn A)) *
          edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹)) := by
          rw [hT]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹) *
          (intertwinerMatrix sn *
            (edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) * transportMatrix sn A))) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((edgeTensorMatrix (fun e => sn.rep e (g (Γ.src e))⁻¹) *
          intertwinerMatrix sn) *
          (edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) * transportMatrix sn A)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace ((intertwinerMatrix sn *
          edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))⁻¹)) *
          (edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))) * transportMatrix sn A)) := by
          rw [edgeTensor_intertwiner_comm]
    _ = Matrix.trace (intertwinerMatrix sn *
          ((edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e))⁻¹) *
            edgeTensorMatrix (fun e => sn.rep e (g (Γ.tgt e)))) * transportMatrix sn A)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (intertwinerMatrix sn * transportMatrix sn A) := by
          rw [hinv, Matrix.one_mul]

private lemma spinNetworkEval_descends (sn : SpinNetwork Γ G R d) :
    ∃ f : ModuliSpace Γ G → R, ∀ A : Connection E G,
      f (Quot.mk _ A) = spinNetworkEval sn A := by
  refine ⟨Quot.lift (spinNetworkEval sn) (fun A₁ A₂ h => ?_), fun _ => rfl⟩
  rcases h with ⟨g, rfl⟩
  exact (spinNetworkEval_gaugeAct sn g A₁).symm

private def buildConjugateSpinNetwork (sn : SpinNetwork Γ G R d)
    (P Q : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R)
    (hPQ : ∀ e, P e * Q e = 1) (hQP : ∀ e, Q e * P e = 1) :
    SpinNetwork Γ G R d where
  rep := fun e =>
    { toFun := fun g => P e * sn.rep e g * Q e
      map_one' := by simp [hPQ]
      map_mul' := fun g₁ g₂ => by
        rw [map_mul]
        calc P e * (sn.rep e g₁ * sn.rep e g₂) * Q e
            = P e * sn.rep e g₁ * (1 * sn.rep e g₂) * Q e := by simp [Matrix.mul_assoc]
          _ = P e * sn.rep e g₁ * ((Q e * P e) * sn.rep e g₂) * Q e := by rw [hQP]
          _ = (P e * sn.rep e g₁ * Q e) * (P e * sn.rep e g₂ * Q e) := by simp [Matrix.mul_assoc] }
  intertwiner := fun v α β =>
    ∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
      (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) *
      sn.intertwiner v α' β' *
      (∏ e : InEdge Γ v, Q e.1 (β' e) (β e))
  intertwines := fun v h α β => by
    have hL :
        (∑ α₁ : OutIdx Γ d v,
          (∏ e : OutEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (α e) (α₁ e)) *
          (∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
            (∏ e : OutEdge Γ v, P e.1 (α₁ e) (α' e)) * sn.intertwiner v α' β' *
            (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)))) =
        ∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, (P e.1 * sn.rep e.1 h) (α e) (α' e)) *
          sn.intertwiner v α' β' *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α' _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      have hfac : ∀ α₁ : OutIdx Γ d v,
          (∏ e : OutEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (α e) (α₁ e)) *
          ((∏ e : OutEdge Γ v, P e.1 (α₁ e) (α' e)) * sn.intertwiner v α' β' *
            (∏ e : InEdge Γ v, Q e.1 (β' e) (β e))) =
          ((∏ e : OutEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (α e) (α₁ e)) *
           (∏ e : OutEdge Γ v, P e.1 (α₁ e) (α' e))) *
          (sn.intertwiner v α' β' * (∏ e : InEdge Γ v, Q e.1 (β' e) (β e))) := fun _ => by ring
      simp_rw [hfac, ← Finset.sum_mul, sum_prod_mul_prod]
      have hsimp : ∀ e : OutEdge Γ v,
          (P e.1 * sn.rep e.1 h * Q e.1) * P e.1 = P e.1 * sn.rep e.1 h := fun e => by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
      simp_rw [hsimp]
      ring
    have hR :
        (∑ β₁ : InIdx Γ d v,
          (∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
            (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) * sn.intertwiner v α' β' *
            (∏ e : InEdge Γ v, Q e.1 (β' e) (β₁ e))) *
          (∏ e : InEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (β₁ e) (β e))) =
        ∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) *
          sn.intertwiner v α' β' *
          (∏ e : InEdge Γ v, (sn.rep e.1 h * Q e.1) (β' e) (β e)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α' _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      have hfac : ∀ β₁ : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) * sn.intertwiner v α' β' *
            (∏ e : InEdge Γ v, Q e.1 (β' e) (β₁ e)) *
          (∏ e : InEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (β₁ e) (β e)) =
          ((∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) * sn.intertwiner v α' β') *
          ((∏ e : InEdge Γ v, Q e.1 (β' e) (β₁ e)) *
           (∏ e : InEdge Γ v, (P e.1 * sn.rep e.1 h * Q e.1) (β₁ e) (β e))) := fun _ => by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_prod_mul_prod]
      have hsimp : ∀ e : InEdge Γ v,
          Q e.1 * (P e.1 * sn.rep e.1 h * Q e.1) = sn.rep e.1 h * Q e.1 := fun e => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
      simp_rw [hsimp]
    have hL2 :
        (∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, (P e.1 * sn.rep e.1 h) (α e) (α' e)) *
          sn.intertwiner v α' β' *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e))) =
        ∑ γ : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (γ e)) *
          (∑ α' : OutIdx Γ d v,
            (∏ e : OutEdge Γ v, sn.rep e.1 h (γ e) (α' e)) * sn.intertwiner v α' β') *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)) := by
      simp_rw [← sum_prod_mul_prod (fun e : OutEdge Γ v => P e.1)
        (fun e : OutEdge Γ v => sn.rep e.1 h)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun α' _ => by ring)
    have hR2 :
        (∑ α' : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (α' e)) *
          sn.intertwiner v α' β' *
          (∏ e : InEdge Γ v, (sn.rep e.1 h * Q e.1) (β' e) (β e))) =
        ∑ γ : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (γ e)) *
          (∑ δ : InIdx Γ d v,
            sn.intertwiner v γ δ * (∏ e : InEdge Γ v, sn.rep e.1 h (δ e) (β' e))) *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)) := by
      simp_rw [← sum_prod_mul_prod (fun e : InEdge Γ v => sn.rep e.1 h)
        (fun e : InEdge Γ v => Q e.1)]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      refine Finset.sum_congr rfl (fun δ _ => by ring)
    have hmid :
        (∑ γ : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (γ e)) *
          (∑ α' : OutIdx Γ d v,
            (∏ e : OutEdge Γ v, sn.rep e.1 h (γ e) (α' e)) * sn.intertwiner v α' β') *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e))) =
        ∑ γ : OutIdx Γ d v, ∑ β' : InIdx Γ d v,
          (∏ e : OutEdge Γ v, P e.1 (α e) (γ e)) *
          (∑ δ : InIdx Γ d v,
            sn.intertwiner v γ δ * (∏ e : InEdge Γ v, sn.rep e.1 h (δ e) (β' e))) *
          (∏ e : InEdge Γ v, Q e.1 (β' e) (β e)) := by
      refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun β' _ => ?_))
      rw [sn.intertwines v h γ β']
    exact ((hL.trans hL2).trans hmid).trans (hR.trans hR2).symm

private lemma basisConjugate_eval_eq (sn sn' : SpinNetwork Γ G R d)
    (P Q : ∀ e : E, Matrix (Fin (d e)) (Fin (d e)) R)
    (hQP : ∀ e, Q e * P e = 1)
    (hconj : IsBasisConjugate sn sn' P Q) (A : Connection E G) :
    spinNetworkEval sn' A = spinNetworkEval sn A := by
  rw [spinNetworkEval_eq_trace, spinNetworkEval_eq_trace]
  have hT : transportMatrix sn' A =
      edgeTensorMatrix P * transportMatrix sn A * edgeTensorMatrix Q := by
    rw [transportMatrix_eq_edgeTensor, transportMatrix_eq_edgeTensor,
      edgeTensorMatrix_mul, edgeTensorMatrix_mul]
    congr 1
    funext e
    exact hconj.1 e (A e)
  have hI : intertwinerMatrix sn' =
      edgeTensorMatrix P * intertwinerMatrix sn * edgeTensorMatrix Q := by
    ext α β
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have h1 :
        (∑ β' : EdgeIdx d,
          (∑ α' : EdgeIdx d,
            edgeTensorMatrix P α α' * intertwinerMatrix sn α' β') *
          edgeTensorMatrix Q β' β) =
        ∑ α' : EdgeIdx d, ∑ β' : EdgeIdx d,
          edgeTensorMatrix P α α' * intertwinerMatrix sn α' β' * edgeTensorMatrix Q β' β := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1]
    symm
    change _ = ∏ v : V, sn'.intertwiner v (restrictOut v α) (restrictIn v β)
    simp_rw [hconj.2]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (edgeOutEquiv Γ d) _ _ (fun α' => ?_)
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (edgeInEquiv Γ d) _ _ (fun β' => ?_)
    dsimp only [edgeTensorMatrix, intertwinerMatrix, edgeOutEquiv, edgeInEquiv]
    rw [prod_edge_eq_prod_out Γ (fun e => P e (α e) (α' e)),
      prod_edge_eq_prod_in Γ (fun e => Q e (β' e) (β e)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  have hQP_mat : edgeTensorMatrix Q * edgeTensorMatrix P = 1 := by
    rw [edgeTensorMatrix_mul]
    have h1 : (fun e => Q e * P e) = fun _ => 1 := funext hQP
    rw [h1, edgeTensorMatrix_one]
  calc Matrix.trace (intertwinerMatrix sn' * transportMatrix sn' A)
      = Matrix.trace ((edgeTensorMatrix P * intertwinerMatrix sn * edgeTensorMatrix Q) *
          (edgeTensorMatrix P * transportMatrix sn A * edgeTensorMatrix Q)) := by
          rw [hI, hT]
    _ = Matrix.trace ((edgeTensorMatrix P * intertwinerMatrix sn *
          (edgeTensorMatrix Q * edgeTensorMatrix P) * transportMatrix sn A) *
          edgeTensorMatrix Q) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (edgeTensorMatrix Q *
          (edgeTensorMatrix P * intertwinerMatrix sn *
            (edgeTensorMatrix Q * edgeTensorMatrix P) * transportMatrix sn A)) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((edgeTensorMatrix Q * edgeTensorMatrix P) * intertwinerMatrix sn *
          (edgeTensorMatrix Q * edgeTensorMatrix P) * transportMatrix sn A) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (intertwinerMatrix sn * transportMatrix sn A) := by
          rw [hQP_mat, Matrix.one_mul, Matrix.mul_one]

end TensorOps

section WilsonLoop

private lemma wilsonLoop_exists (G : Type) [Group G] (R : Type) [CommRing R] (n : ℕ)
    (ρ : G →* Matrix (Fin n) (Fin n) R) :
    ∃ sn : SpinNetwork loopGraph G R (fun _ => n),
      (∀ g, sn.rep () g = ρ g) ∧
      (∀ α β, sn.intertwiner () α β = if α ⟨(), rfl⟩ = β ⟨(), rfl⟩ then 1 else 0) ∧
      (∀ A : Connection Unit G, spinNetworkEval sn A = Matrix.trace (ρ (A ()))) := by
  let sn : SpinNetwork loopGraph G R (fun _ => n) :=
    { rep := fun _ => ρ
      intertwiner := fun _ α β => if α ⟨(), rfl⟩ = β ⟨(), rfl⟩ then 1 else 0
      intertwines := fun v h α β => by
        have hv : v = () := rfl
        subst hv
        let eIn : InIdx loopGraph (fun _ => n) () ≃ Fin n :=
          { toFun := fun f => f ⟨(), rfl⟩
            invFun := fun i _ => i
            left_inv := fun f => by funext ⟨u, hu⟩; cases u; rfl
            right_inv := fun _ => rfl }
        let eOut : OutIdx loopGraph (fun _ => n) () ≃ Fin n :=
          { toFun := fun f => f ⟨(), rfl⟩
            invFun := fun i _ => i
            left_inv := fun f => by funext ⟨u, hu⟩; cases u; rfl
            right_inv := fun _ => rfl }
        have hL :
            (∑ α' : OutIdx loopGraph (fun _ => n) (),
              (∏ e : OutEdge loopGraph (), ρ h (α e) (α' e)) *
              (if α' ⟨(), rfl⟩ = β ⟨(), rfl⟩ then (1 : R) else 0)) =
            ρ h (α ⟨(), rfl⟩) (β ⟨(), rfl⟩) := by
          rw [Fintype.sum_equiv eOut _ (fun i => ρ h (α ⟨(), rfl⟩) i *
              if i = β ⟨(), rfl⟩ then (1 : R) else 0)]
          · simp
          · intro α'
            have hprod : (∏ e : OutEdge loopGraph (), ρ h (α e) (α' e)) =
                ρ h (α ⟨(), rfl⟩) (α' ⟨(), rfl⟩) := by
              have huniv : (Finset.univ : Finset (OutEdge loopGraph ())) = {⟨(), rfl⟩} := by
                ext ⟨u, hu⟩; cases u; simp
              rw [huniv, Finset.prod_singleton]
            rw [hprod]
            rfl
        have hR :
            (∑ β' : InIdx loopGraph (fun _ => n) (),
              (if α ⟨(), rfl⟩ = β' ⟨(), rfl⟩ then (1 : R) else 0) *
              (∏ e : InEdge loopGraph (), ρ h (β' e) (β e))) =
            ρ h (α ⟨(), rfl⟩) (β ⟨(), rfl⟩) := by
          rw [Fintype.sum_equiv eIn _ (fun i => (if α ⟨(), rfl⟩ = i then (1 : R) else 0) *
              ρ h i (β ⟨(), rfl⟩))]
          · simp
          · intro β'
            have hprod : (∏ e : InEdge loopGraph (), ρ h (β' e) (β e)) =
                ρ h (β' ⟨(), rfl⟩) (β ⟨(), rfl⟩) := by
              have huniv : (Finset.univ : Finset (InEdge loopGraph ())) = {⟨(), rfl⟩} := by
                ext ⟨u, hu⟩; cases u; simp
              rw [huniv, Finset.prod_singleton]
            rw [hprod]
            rfl
        exact hL.trans hR.symm }
  refine ⟨sn, fun _ => rfl, fun _ _ => rfl, fun A => ?_⟩
  let eIdx : EdgeIdx (fun _ : Unit => n) ≃ Fin n :=
    { toFun := fun f => f ()
      invFun := fun i _ => i
      left_inv := fun f => by funext u; cases u; rfl
      right_inv := fun _ => rfl }
  unfold spinNetworkEval Matrix.trace Matrix.diag
  rw [Fintype.sum_equiv eIdx _ (fun i => ∑ j : Fin n, ρ (A ()) j i * if i = j then 1 else 0)]
  · simp
  · intro α
    refine Fintype.sum_equiv eIdx _ _ (fun β => ?_)
    by_cases h : α () = β () <;> simp [sn, restrictOut, restrictIn, eIdx, h]

end WilsonLoop

end OMA.S_mo_376563

theorem OMA.solution : type_of% @OMA.S_mo_376563.main := by
  refine ⟨fun V E _ _ _ _ Γ G _ R _ d sn => ?_, OMA.S_mo_376563.wilsonLoop_exists⟩
  refine ⟨OMA.S_mo_376563.spinNetworkEval_gaugeAct sn,
    OMA.S_mo_376563.spinNetworkEval_descends sn,
    OMA.S_mo_376563.spinNetworkEval_eq_trace sn,
    fun P Q hPQ hQP => ⟨⟨OMA.S_mo_376563.buildConjugateSpinNetwork sn P Q hPQ hQP,
      fun _ _ => rfl, fun _ _ _ => rfl⟩,
      fun sn' hconj A => OMA.S_mo_376563.basisConjugate_eval_eq sn sn' P Q hQP hconj A⟩⟩
