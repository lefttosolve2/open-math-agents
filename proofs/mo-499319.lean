import OMAStatements.S_mo_499319

open OMA.S_mo_499319

namespace OMA.P_mo_499319

private theorem mul_lc (K : CommRingData) (x y z : K.Carrier) :
    K.mul x (K.mul y z) = K.mul y (K.mul x z) := by
  rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]

private theorem finSum_mul_left (K : CommRingData) {n : Nat} (s : K.Carrier)
    (g : Fin n → K.Carrier) :
    finSum K (fun i => K.mul s (g i)) = K.mul s (finSum K g) := by
  induction n with
  | zero => exact (K.mul_zero s).symm
  | succ m ih =>
    dsimp only [finSum]
    rw [ih, K.left_distrib]

private theorem finSum_zero (K : CommRingData) (n : Nat) :
    finSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSum]
    rw [ih, K.zero_add]

private theorem kDelta_self (K : CommRingData) {n : Nat} (i : Fin n) :
    kDelta K i i = K.one := by
  dsimp only [kDelta]
  have h : (i.val == i.val) = true := beq_self_eq_true i.val
  rw [h]
  rfl

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  cases h : (a == b) with
  | true => exact (beq_iff_eq.mpr (beq_iff_eq.mp h).symm).symm
  | false =>
    cases h2 : (b == a) with
    | false => rfl
    | true =>
      have hab : a = b := (beq_iff_eq.mp h2).symm
      rw [hab, beq_self_eq_true] at h
      exact Bool.noConfusion h

private theorem kDelta_symm (K : CommRingData) {n : Nat} (i j : Fin n) :
    kDelta K i j = kDelta K j i := by
  dsimp only [kDelta]
  rw [nat_beq_comm]

private theorem kDelta_ne (K : CommRingData) {n : Nat} {i j : Fin n} (h : i.val ≠ j.val) :
    kDelta K i j = K.zero := by
  dsimp only [kDelta]
  have hb : (i.val == j.val) = false := beq_false_of_ne h
  rw [hb]
  rfl

private theorem finSum_delta_left (K : CommRingData) {n : Nat} (i : Fin n)
    (g : Fin n → K.Carrier) :
    finSum K (fun j => K.mul (kDelta K i j) (g j)) = g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ i
    · dsimp only [finSum]
      have hPref : (fun j : Fin m => K.mul (kDelta K (Fin.last m) j.castSucc) (g j.castSucc)) =
                   (fun _ : Fin m => K.zero) := by
        funext j
        rw [kDelta_ne K (Nat.ne_of_gt j.isLt), K.zero_mul]
      rw [hPref, finSum_zero, K.zero_add, kDelta_self, K.one_mul]
    · intro i'
      dsimp only [finSum]
      have hLast : kDelta K i'.castSucc (Fin.last m) = K.zero :=
        kDelta_ne K (Nat.ne_of_lt i'.isLt)
      have hPref : (fun j : Fin m => K.mul (kDelta K i'.castSucc j.castSucc) (g j.castSucc)) =
                   (fun j : Fin m => K.mul (kDelta K i' j) (g j.castSucc)) := by
        funext j
        rfl
      rw [hPref, ih i' (fun j => g j.castSucc), hLast, K.zero_mul, K.add_zero]

private theorem finSum_delta_right (K : CommRingData) {n : Nat} (j : Fin n)
    (g : Fin n → K.Carrier) :
    finSum K (fun i => K.mul (g i) (kDelta K i j)) = g j := by
  have hEq : (fun i => K.mul (g i) (kDelta K i j)) =
             (fun i => K.mul (kDelta K j i) (g i)) := by
    funext i
    rw [K.mul_comm, kDelta_symm]
  rw [hEq]
  exact finSum_delta_left K j g

private theorem gaugeFactor_mul_inv (K : CommRingData) {L : Type} (θ : Gauge K L) (a b c : L) :
    K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ a b c) = K.one := by
  dsimp only [gaugeFactor, gaugeFactorInv]
  calc
    K.mul (K.mul (K.mul (θ a).val (θ b).val) (θ c).inv)
          (K.mul (K.mul (θ a).inv (θ b).inv) (θ c).val)
        = K.mul (K.mul (θ a).val (θ a).inv)
                (K.mul (K.mul (θ b).val (θ b).inv) (K.mul (θ c).inv (θ c).val)) := by
          simp only [K.mul_assoc]
          rw [mul_lc K (θ b).val (θ c).inv, mul_lc K (θ b).val (θ a).inv,
              mul_lc K (θ c).inv (θ a).inv, mul_lc K (θ c).inv (θ b).val,
              mul_lc K (θ c).inv (θ b).inv]
    _ = K.one := by
          rw [(θ a).mul_inv, (θ b).mul_inv, (θ c).inv_mul, K.one_mul, K.one_mul]

private theorem gaugeFactor_F_cancel (K : CommRingData) {L : Type} (θ : Gauge K L)
    (a b c d e f : L) :
    K.mul (gaugeFactor θ a b e)
      (K.mul (gaugeFactor θ e c d)
        (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))) = K.one := by
  dsimp only [gaugeFactor, gaugeFactorInv]
  -- Pair each label with its inverse step by step using mul_assoc and mul_lc
  have h1 : K.mul (K.mul (K.mul (θ a).val (θ b).val) (θ e).inv)
                  (K.mul (K.mul (θ e).val (θ c).val) (θ d).inv) =
            K.mul (θ a).val (K.mul (θ b).val (K.mul (θ c).val (θ d).inv)) := by
    simp only [K.mul_assoc]
    rw [← K.mul_assoc (θ e).inv (θ e).val, (θ e).inv_mul, K.one_mul]
  have h2 : K.mul (K.mul (K.mul (θ b).inv (θ c).inv) (θ f).val)
                  (K.mul (K.mul (θ a).inv (θ f).inv) (θ d).val) =
            K.mul (θ a).inv (K.mul (θ b).inv (K.mul (θ c).inv (θ d).val)) := by
    simp only [K.mul_assoc]
    rw [mul_lc K (θ f).val (θ a).inv, ← K.mul_assoc (θ f).val (θ f).inv, (θ f).mul_inv, K.one_mul]
    rw [mul_lc K (θ c).inv (θ a).inv, mul_lc K (θ b).inv (θ a).inv]
  rw [← K.mul_assoc (K.mul (K.mul (θ a).val (θ b).val) (θ e).inv), h1, h2]
  simp only [K.mul_assoc]
  rw [mul_lc K (θ d).inv (θ a).inv, mul_lc K (θ c).val (θ a).inv, mul_lc K (θ b).val (θ a).inv]
  rw [← K.mul_assoc (θ a).val (θ a).inv, (θ a).mul_inv, K.one_mul]
  rw [mul_lc K (θ d).inv (θ b).inv, mul_lc K (θ c).val (θ b).inv]
  rw [← K.mul_assoc (θ b).val (θ b).inv, (θ b).mul_inv, K.one_mul]
  rw [mul_lc K (θ d).inv (θ c).inv]
  rw [← K.mul_assoc (θ c).val (θ c).inv, (θ c).mul_inv, K.one_mul]
  exact (θ d).inv_mul

private theorem gaugeFactor_R_cancel (K : CommRingData) {L : Type} (θ : Gauge K L)
    (a b c : L) :
    K.mul (gaugeFactor θ b a c) (gaugeFactorInv θ a b c) = K.one := by
  have hComm : gaugeFactor θ b a c = gaugeFactor θ a b c := by
    dsimp only [gaugeFactor]
    rw [K.mul_comm (θ b).val (θ a).val]
  rw [hComm]
  exact gaugeFactor_mul_inv K θ a b c

private theorem gaugeAct_preservesF {K : CommRingData} {D : FusionFRData K}
    {U : VertexTrans D} (hF : PreservesF U) (θ : Gauge K D.L) :
    PreservesF (gaugeAct θ U) := by
  intro a b c d e f μ ν ρ σ
  dsimp only [gaugeAct]
  let sc := K.mul (gaugeFactor θ a b e)
              (K.mul (gaugeFactor θ e c d)
                (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d)))
  have hSc : sc = K.one := gaugeFactor_F_cancel K θ a b c d e f
  have hInner : ∀ μ' ν' ρ' σ',
      K.mul (K.mul (gaugeFactor θ a b e) (U.mat a b e μ μ'))
        (K.mul (K.mul (gaugeFactor θ e c d) (U.mat e c d ν ν'))
          (K.mul (D.F a b c d e f μ' ν' ρ' σ')
            (K.mul (K.mul (gaugeFactorInv θ b c f) (U.inv b c f ρ' ρ))
                   (K.mul (gaugeFactorInv θ a f d) (U.inv a f d σ' σ))))) =
      K.mul sc
        (K.mul (U.mat a b e μ μ')
          (K.mul (U.mat e c d ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (U.inv b c f ρ' ρ) (U.inv a f d σ' σ))))) := by
    intro μ' ν' ρ' σ'
    dsimp only [sc]
    -- Pull all four gauge factors to the left
    have h4 : K.mul (K.mul (gaugeFactorInv θ b c f) (U.inv b c f ρ' ρ))
                    (K.mul (gaugeFactorInv θ a f d) (U.inv a f d σ' σ)) =
              K.mul (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))
                    (K.mul (U.inv b c f ρ' ρ) (U.inv a f d σ' σ)) := by
      rw [K.mul_assoc, mul_lc K (U.inv b c f ρ' ρ) (gaugeFactorInv θ a f d), ← K.mul_assoc]
    rw [h4]
    rw [mul_lc K (D.F a b c d e f μ' ν' ρ' σ') (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))]
    rw [K.mul_assoc (gaugeFactor θ e c d), mul_lc K (U.mat e c d ν ν') (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d))]
    rw [← K.mul_assoc (gaugeFactor θ e c d)]
    rw [K.mul_assoc (gaugeFactor θ a b e), mul_lc K (U.mat a b e μ μ') (K.mul (gaugeFactor θ e c d) (K.mul (gaugeFactorInv θ b c f) (gaugeFactorInv θ a f d)))]
    rw [← K.mul_assoc (gaugeFactor θ a b e)]
  have hEq :
      (fun μ' => finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
        K.mul (K.mul (gaugeFactor θ a b e) (U.mat a b e μ μ'))
          (K.mul (K.mul (gaugeFactor θ e c d) (U.mat e c d ν ν'))
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (K.mul (gaugeFactorInv θ b c f) (U.inv b c f ρ' ρ))
                     (K.mul (gaugeFactorInv θ a f d) (U.inv a f d σ' σ))))))))) =
      (fun μ' => K.mul sc (finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
        K.mul (U.mat a b e μ μ')
          (K.mul (U.mat e c d ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (U.inv b c f ρ' ρ) (U.inv a f d σ' σ))))))))) := by
    funext μ'
    rw [← finSum_mul_left K sc]
    apply congrArg (finSum K); funext ν'
    rw [← finSum_mul_left K sc]
    apply congrArg (finSum K); funext ρ'
    rw [← finSum_mul_left K sc]
    apply congrArg (finSum K); funext σ'
    exact hInner μ' ν' ρ' σ'
  rw [hEq, finSum_mul_left, hSc, K.one_mul]
  exact hF a b c d e f μ ν ρ σ

private theorem gaugeAct_preservesR {K : CommRingData} {D : FusionFRData K}
    {U : VertexTrans D} (hR : PreservesR U) (θ : Gauge K D.L) :
    PreservesR (gaugeAct θ U) := by
  intro a b c μ ν
  dsimp only [gaugeAct]
  let sc := K.mul (gaugeFactor θ b a c) (gaugeFactorInv θ a b c)
  have hSc : sc = K.one := gaugeFactor_R_cancel K θ a b c
  have hEq :
      (fun μ' => finSum K (fun ν' =>
        K.mul (K.mul (gaugeFactor θ b a c) (U.mat b a c μ μ'))
          (K.mul (D.R a b c μ' ν') (K.mul (gaugeFactorInv θ a b c) (U.inv a b c ν' ν))))) =
      (fun μ' => K.mul sc (finSum K (fun ν' =>
        K.mul (U.mat b a c μ μ') (K.mul (D.R a b c μ' ν') (U.inv a b c ν' ν))))) := by
    funext μ'
    rw [← finSum_mul_left K sc]
    apply congrArg (finSum K); funext ν'
    dsimp only [sc]
    rw [mul_lc K (D.R a b c μ' ν') (gaugeFactorInv θ a b c)]
    rw [K.mul_assoc (gaugeFactor θ b a c), mul_lc K (U.mat b a c μ μ') (gaugeFactorInv θ a b c)]
    rw [← K.mul_assoc (gaugeFactor θ b a c)]
  rw [hEq, finSum_mul_left, hSc, K.one_mul]
  exact hR a b c μ ν

private def idVertexTrans {K : CommRingData} (D : FusionFRData K) : VertexTrans D where
  mat _ _ _ μ ν := kDelta K μ ν
  inv _ _ _ μ ν := kDelta K μ ν
  mul_inv _ _ _ μ ν := finSum_delta_left K μ (fun κ => kDelta K κ ν)
  inv_mul _ _ _ μ ν := finSum_delta_left K μ (fun κ => kDelta K κ ν)

private theorem idVertexTrans_preservesF {K : CommRingData} (D : FusionFRData K) :
    PreservesF (idVertexTrans D) := by
  intro a b c d e f μ ν ρ σ
  dsimp only [idVertexTrans]
  have h1 : ∀ μ' ν' ρ',
      finSum K (fun σ' =>
        K.mul (kDelta K μ μ')
          (K.mul (kDelta K ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ))))) =
      K.mul (kDelta K μ μ')
        (K.mul (kDelta K ν ν')
          (K.mul (D.F a b c d e f μ' ν' ρ' σ) (kDelta K ρ' ρ))) := by
    intro μ' ν' ρ'
    rw [finSum_mul_left, finSum_mul_left]
    apply congrArg (K.mul _); apply congrArg (K.mul _)
    have hSub : (fun σ' => K.mul (D.F a b c d e f μ' ν' ρ' σ') (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ))) =
                (fun σ' => K.mul (kDelta K ρ' ρ) (K.mul (D.F a b c d e f μ' ν' ρ' σ') (kDelta K σ' σ))) := by
      funext σ'; exact mul_lc K _ _ _
    rw [hSub, finSum_mul_left, finSum_delta_right, K.mul_comm]
  have h2 : ∀ μ' ν',
      finSum K (fun ρ' =>
        finSum K (fun σ' =>
          K.mul (kDelta K μ μ')
            (K.mul (kDelta K ν ν')
              (K.mul (D.F a b c d e f μ' ν' ρ' σ')
                (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ)))))) =
      K.mul (kDelta K μ μ') (K.mul (kDelta K ν ν') (D.F a b c d e f μ' ν' ρ σ)) := by
    intro μ' ν'
    have hEq : (fun ρ' => finSum K (fun σ' =>
        K.mul (kDelta K μ μ')
          (K.mul (kDelta K ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ)))))) =
      (fun ρ' => K.mul (kDelta K μ μ')
        (K.mul (kDelta K ν ν')
          (K.mul (D.F a b c d e f μ' ν' ρ' σ) (kDelta K ρ' ρ)))) := funext (h1 μ' ν')
    rw [hEq, finSum_mul_left, finSum_mul_left, finSum_delta_right]
  have h3 : ∀ μ',
      finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
        K.mul (kDelta K μ μ')
          (K.mul (kDelta K ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ))))))) =
      K.mul (kDelta K μ μ') (D.F a b c d e f μ' ν ρ σ) := by
    intro μ'
    have hEq : (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
        K.mul (kDelta K μ μ')
          (K.mul (kDelta K ν ν')
            (K.mul (D.F a b c d e f μ' ν' ρ' σ')
              (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ))))))) =
      (fun ν' => K.mul (kDelta K μ μ')
        (K.mul (kDelta K ν ν') (D.F a b c d e f μ' ν' ρ σ))) := funext (h2 μ')
    rw [hEq, finSum_mul_left, finSum_delta_left]
  have h4 : (fun μ' => finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
      K.mul (kDelta K μ μ')
        (K.mul (kDelta K ν ν')
          (K.mul (D.F a b c d e f μ' ν' ρ' σ')
            (K.mul (kDelta K ρ' ρ) (kDelta K σ' σ)))))))) =
    (fun μ' => K.mul (kDelta K μ μ') (D.F a b c d e f μ' ν ρ σ)) := funext h3
  rw [h4, finSum_delta_left]

private theorem idVertexTrans_preservesR {K : CommRingData} (D : FusionFRData K) :
    PreservesR (idVertexTrans D) := by
  intro a b c μ ν
  dsimp only [idVertexTrans]
  have h1 : (fun μ' => finSum K (fun ν' =>
      K.mul (kDelta K μ μ') (K.mul (D.R a b c μ' ν') (kDelta K ν' ν)))) =
    (fun μ' => K.mul (kDelta K μ μ') (D.R a b c μ' ν)) := by
    funext μ'
    rw [finSum_mul_left, finSum_delta_right]
  rw [h1, finSum_delta_left]

private theorem trivialGauge_preserves {K : CommRingData} {D : FusionFRData K}
    {U : VertexTrans D} (hTriv : IsTrivialGauge U) :
    PreservesF U ∧ PreservesR U := by
  obtain ⟨θ, hθ⟩ := hTriv
  have hInv : ∀ a b c (μ ν : Fin (D.N a b c)),
      U.inv a b c μ ν = K.mul (gaugeFactorInv θ a b c) (kDelta K μ ν) := by
    intro a b c μ ν
    have hMul := U.mul_inv a b c μ ν
    have hSub : (fun κ => K.mul (U.mat a b c μ κ) (U.inv a b c κ ν)) =
                (fun κ => K.mul (gaugeFactor θ a b c) (K.mul (kDelta K μ κ) (U.inv a b c κ ν))) := by
      funext κ
      rw [hθ a b c μ κ, K.mul_assoc]
    rw [hSub, finSum_mul_left, finSum_delta_left] at hMul
    calc
      U.inv a b c μ ν = K.mul K.one (U.inv a b c μ ν) := (K.one_mul _).symm
      _ = K.mul (K.mul (gaugeFactorInv θ a b c) (gaugeFactor θ a b c)) (U.inv a b c μ ν) := by
            rw [K.mul_comm (gaugeFactorInv θ a b c), gaugeFactor_mul_inv]
      _ = K.mul (gaugeFactorInv θ a b c) (K.mul (gaugeFactor θ a b c) (U.inv a b c μ ν)) :=
            K.mul_assoc _ _ _
      _ = K.mul (gaugeFactorInv θ a b c) (kDelta K μ ν) := by rw [hMul]
  have hG := gaugeAct_preservesF (idVertexTrans_preservesF D) θ
  have hGR := gaugeAct_preservesR (idVertexTrans_preservesR D) θ
  constructor
  · intro a b c d e f μ ν ρ σ
    have hEq :
        (fun μ' => finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
          K.mul (U.mat a b e μ μ')
            (K.mul (U.mat e c d ν ν')
              (K.mul (D.F a b c d e f μ' ν' ρ' σ')
                (K.mul (U.inv b c f ρ' ρ) (U.inv a f d σ' σ)))))))) =
        (fun μ' => finSum K (fun ν' => finSum K (fun ρ' => finSum K (fun σ' =>
          K.mul ((gaugeAct θ (idVertexTrans D)).mat a b e μ μ')
            (K.mul ((gaugeAct θ (idVertexTrans D)).mat e c d ν ν')
              (K.mul (D.F a b c d e f μ' ν' ρ' σ')
                (K.mul ((gaugeAct θ (idVertexTrans D)).inv b c f ρ' ρ)
                       ((gaugeAct θ (idVertexTrans D)).inv a f d σ' σ)))))))) := by
      funext μ'; apply congrArg (finSum K); funext ν'; apply congrArg (finSum K); funext ρ'; apply congrArg (finSum K); funext σ'
      dsimp only [gaugeAct, idVertexTrans]
      rw [hθ, hθ, hInv, hInv]
    rw [hEq]
    exact hG a b c d e f μ ν ρ σ
  · intro a b c μ ν
    have hEq :
        (fun μ' => finSum K (fun ν' =>
          K.mul (U.mat b a c μ μ') (K.mul (D.R a b c μ' ν') (U.inv a b c ν' ν)))) =
        (fun μ' => finSum K (fun ν' =>
          K.mul ((gaugeAct θ (idVertexTrans D)).mat b a c μ μ')
            (K.mul (D.R a b c μ' ν') ((gaugeAct θ (idVertexTrans D)).inv a b c ν' ν)))) := by
      funext μ'; apply congrArg (finSum K); funext ν'
      dsimp only [gaugeAct, idVertexTrans]
      rw [hθ, hInv]
    rw [hEq]
    exact hGR a b c μ ν

/-- Part 1: Gauge invariance & trivial pure-gauge solutions. -/
private theorem part1_gauge_invariance (K : CommRingData) (D : FusionFRData K)
    (U : VertexTrans D) :
    (PreservesF U ∧ PreservesR U →
      ∀ θ : Gauge K D.L, PreservesF (gaugeAct θ U) ∧ PreservesR (gaugeAct θ U)) ∧
    (IsTrivialGauge U → PreservesF U ∧ PreservesR U) :=
  ⟨fun ⟨hF, hR⟩ θ => ⟨gaugeAct_preservesF hF θ, gaugeAct_preservesR hR θ⟩,
   trivialGauge_preserves⟩

private theorem ab_add_right_cancel (G : AbGroupData) {x y z : G.Carrier}
    (h : G.add x z = G.add y z) : x = y := by
  calc
    x = G.add x G.zero := (G.add_zero x).symm
    _ = G.add x (G.add z (G.neg z)) := by rw [G.add_comm z, G.add_left_neg]
    _ = G.add (G.add x z) (G.neg z) := (G.add_assoc x z (G.neg z)).symm
    _ = G.add (G.add y z) (G.neg z) := by rw [h]
    _ = G.add y (G.add z (G.neg z)) := G.add_assoc y z (G.neg z)
    _ = G.add y G.zero := by rw [G.add_comm z, G.add_left_neg]
    _ = y := G.add_zero y

/-- Part 2: Every symmetric 2-cocycle on `ℤ₂` into a 2-divisible abelian group is a coboundary. -/
private theorem part2_pointed_z2_coboundary (G : AbGroupData)
    (hdiv : ∀ g : G.Carrier, ∃ h : G.Carrier, G.add h h = g)
    (u : Bool → Bool → G.Carrier) (hcoc : IsSym2CocycleZ2 G u) :
    Is2CoboundaryZ2 G u := by
  have h01 : u false true = u false false :=
    (ab_add_right_cancel G (hcoc.1 false false true)).symm
  have h10 : u true false = u false false := by
    rw [hcoc.2 false true]
    exact h01
  obtain ⟨h, hh⟩ := hdiv (G.add (u true true) (u false false))
  refine ⟨fun b => cond b h (u false false), ?_⟩
  intro a b
  have hCancel : ∀ x y : G.Carrier, G.add (G.add x y) (G.neg y) = x := fun x y => by
    rw [G.add_assoc, G.add_comm y (G.neg y), G.add_left_neg, G.add_zero]
  cases a <;> cases b <;> dsimp only [xor, cond]
  · exact (hCancel (u false false) (u false false)).symm
  · exact h01.trans (hCancel (u false false) h).symm
  · rw [G.add_comm h (u false false)]
    exact h10.trans (hCancel (u false false) h).symm
  · rw [hh]
    exact (hCancel (u true true) (u false false)).symm

/-- Part 3: Non-scalar obstruction to gauge-triviality. -/
private theorem part3_non_scalar_obstruction (K : CommRingData) (D : FusionFRData K)
    (U : VertexTrans D) (a b c : D.L) (μ1 μ2 : Fin (D.N a b c))
    (hneq : U.mat a b c μ1 μ1 ≠ U.mat a b c μ2 μ2) :
    ¬ IsTrivialGauge U := by
  intro ⟨θ, hθ⟩
  have h1 : U.mat a b c μ1 μ1 = gaugeFactor θ a b c := by
    rw [hθ a b c μ1 μ1, kDelta_self, K.mul_one]
  have h2 : U.mat a b c μ2 μ2 = gaugeFactor θ a b c := by
    rw [hθ a b c μ2 μ2, kDelta_self, K.mul_one]
  exact hneq (h1.trans h2.symm)

/-- Pure case-splitters on `Fin 1`, `Fin 2`, `Fin 3` (zero `Classical.choice`). -/
private theorem fin1_forall {P : Fin 1 → Prop} (h0 : P ⟨0, by decide⟩) : ∀ x : Fin 1, P x := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0

private theorem fin2_forall {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ x : Fin 2, P x := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Diagonal entry of `U(a, b; c)`: `diag(1, -1)` on `(true, true; false)` and `1` elsewhere. -/
private def diagEntry (a b c : Bool) {n : Nat} (μ ν : Fin n) : Int :=
  if μ.val == ν.val then
    if a && b && !c && (μ.val == 1) then -1 else 1
  else 0

private def nontrivialUnitaryU : VertexTrans z2Mult2Data where
  mat a b c μ ν := diagEntry a b c μ ν
  inv a b c μ ν := diagEntry a b c μ ν
  mul_inv a b c μ ν := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact Fin.elim0 μ
      | (revert μ ν; exact fin1_forall (fin1_forall rfl))
      | (revert μ ν; exact fin2_forall (fin2_forall rfl rfl) (fin2_forall rfl rfl))
  inv_mul a b c μ ν := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact Fin.elim0 μ
      | (revert μ ν; exact fin1_forall (fin1_forall rfl))
      | (revert μ ν; exact fin2_forall (fin2_forall rfl rfl) (fin2_forall rfl rfl))

/-- Concrete non-trivial 2-divisible abelian group `ℤ/3ℤ` (modeling $\mu_3 \subset U(1)$). -/
private def z3AbGroup : AbGroupData where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  add x y := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg x := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc := fin3_forall
    (fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl))
    (fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl))
    (fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl))
  zero_add := fin3_forall rfl rfl rfl
  add_zero := fin3_forall rfl rfl rfl
  add_comm := fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl)
  add_left_neg := fin3_forall rfl rfl rfl

/-- Part 4: Concrete positive (nontrivial orthogonal solution) & negative (2-divisible `ℤ/3ℤ`)
    witnesses. -/
private theorem part4_witnesses :
    (∃ U : VertexTrans z2Mult2Data,
      U.IsOrthogonal ∧ PreservesF U ∧ PreservesR U ∧ ¬ IsTrivialGauge U) ∧
    (∃ (G : AbGroupData) (g1 g2 : G.Carrier),
      g1 ≠ g2 ∧
      (∀ g : G.Carrier, ∃ h : G.Carrier, G.add h h = g) ∧
      (∀ u : Bool → Bool → G.Carrier, IsSym2CocycleZ2 G u → Is2CoboundaryZ2 G u)) := by
  constructor
  · refine ⟨nontrivialUnitaryU, ?_, ?_, ?_, ?_⟩
    · intro a b c μ ν
      dsimp only [nontrivialUnitaryU, diagEntry]
      rw [nat_beq_comm]
      cases h : (ν.val == μ.val) with
      | true =>
        have heq : ν.val = μ.val := beq_iff_eq.mp h
        rw [heq]
      | false => rfl
    · intro a b c d e f μ ν ρ σ
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
        first
        | exact Fin.elim0 μ
        | exact Fin.elim0 ν
        | exact Fin.elim0 ρ
        | exact Fin.elim0 σ
        | (revert μ ν ρ σ; exact fin1_forall (fin1_forall (fin1_forall (fin1_forall rfl))))
        | (revert μ ν ρ σ; exact fin2_forall (fin1_forall (fin2_forall (fin1_forall rfl) (fin1_forall rfl))) (fin1_forall (fin2_forall (fin1_forall rfl) (fin1_forall rfl))))
        | (revert μ ν ρ σ; exact fin2_forall (fin1_forall (fin1_forall (fin2_forall rfl rfl))) (fin1_forall (fin1_forall (fin2_forall rfl rfl))))
        | (revert μ ν ρ σ; exact fin1_forall (fin2_forall (fin2_forall (fin1_forall rfl) (fin1_forall rfl)) (fin2_forall (fin1_forall rfl) (fin1_forall rfl))))
        | (revert μ ν ρ σ; exact fin1_forall (fin2_forall (fin1_forall (fin2_forall rfl rfl)) (fin1_forall (fin2_forall rfl rfl))))
    · intro a b c μ ν
      cases a <;> cases b <;> cases c <;>
        first
        | exact Fin.elim0 μ
        | exact Fin.elim0 ν
        | (revert μ ν; exact fin1_forall (fin1_forall rfl))
        | (revert μ ν; exact fin2_forall (fin2_forall rfl rfl) (fin2_forall rfl rfl))
    · exact part3_non_scalar_obstruction intRing z2Mult2Data nontrivialUnitaryU
        true true false ⟨0, by decide⟩ ⟨1, by decide⟩ (fun h => Int.noConfusion h)
  · have hDiv : ∀ g : z3AbGroup.Carrier, ∃ h : z3AbGroup.Carrier, z3AbGroup.add h h = g :=
      fin3_forall ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩
    exact ⟨z3AbGroup, ⟨0, by decide⟩, ⟨1, by decide⟩,
      fun h => Nat.noConfusion (congrArg Fin.val h), hDiv,
      part2_pointed_z2_coboundary z3AbGroup hDiv⟩

end OMA.P_mo_499319

theorem OMA.solution : type_of% @OMA.S_mo_499319.main :=
  ⟨OMA.P_mo_499319.part1_gauge_invariance,
   OMA.P_mo_499319.part2_pointed_z2_coboundary,
   OMA.P_mo_499319.part3_non_scalar_obstruction,
   OMA.P_mo_499319.part4_witnesses⟩
