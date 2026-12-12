import OMAStatements.S_mo_220812

/-!
# Proof of MO 220812: Dwork's theorem via Neukirch's map

Purely constructive proof (zero `Classical.choice`, zero extra imports) deriving Dwork's
theorem `r_{L|K}(sigma) = N_{L_ur|K_ur}(y)` directly from Neukirch's definition of `r_{L|K}`,
without using the norm residue symbol.
-/

namespace OMA.S_mo_220812

/-! ### 1. Abelian group and homomorphism helpers -/

private theorem ab_mul_one (M : AbGrp) (a : M.G) : M.mul a M.one = a := by
  rw [M.mul_comm, M.one_mul]

private theorem ab_inv_mul (M : AbGrp) (a : M.G) : M.mul (M.inv a) a = M.one := by
  rw [M.mul_comm, M.mul_inv]

private theorem ab_eq_of_mul_inv_one (M : AbGrp) {a b : M.G}
    (h : M.mul a (M.inv b) = M.one) : a = b := by
  calc
    a = M.mul a M.one := (ab_mul_one M a).symm
    _ = M.mul a (M.mul (M.inv b) b) := by rw [ab_inv_mul]
    _ = M.mul (M.mul a (M.inv b)) b := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one b := by rw [h]
    _ = b := M.one_mul b

private theorem ab_inv_eq_of_mul_one (M : AbGrp) {a b : M.G}
    (h : M.mul a b = M.one) : M.inv a = b := by
  calc
    M.inv a = M.mul (M.inv a) M.one := (ab_mul_one M _).symm
    _ = M.mul (M.inv a) (M.mul a b) := by rw [h]
    _ = M.mul (M.mul (M.inv a) a) b := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one b := by rw [ab_inv_mul]
    _ = b := M.one_mul b

private theorem ab_inv_inv (M : AbGrp) (a : M.G) : M.inv (M.inv a) = a :=
  ab_inv_eq_of_mul_one M (ab_inv_mul M a)

private theorem ab_inv_mul_distrib (M : AbGrp) (a b : M.G) :
    M.inv (M.mul a b) = M.mul (M.inv a) (M.inv b) := by
  apply ab_inv_eq_of_mul_one
  calc
    M.mul (M.mul a b) (M.mul (M.inv a) (M.inv b))
      = M.mul a (M.mul b (M.mul (M.inv a) (M.inv b))) := M.mul_assoc _ _ _
    _ = M.mul a (M.mul (M.inv a) (M.mul b (M.inv b))) := by
        rw [← M.mul_assoc b (M.inv a) (M.inv b), M.mul_comm b (M.inv a), M.mul_assoc]
    _ = M.mul (M.mul a (M.inv a)) (M.mul b (M.inv b)) := (M.mul_assoc _ _ _).symm
    _ = M.mul M.one M.one := by rw [M.mul_inv, M.mul_inv]
    _ = M.one := M.one_mul _

private theorem ab_hom_inv (M : AbGrp) (f : M.G → M.G)
    (hmul : ∀ x y, f (M.mul x y) = M.mul (f x) (f y))
    (hone : f M.one = M.one) (x : M.G) :
    f (M.inv x) = M.inv (f x) := by
  have h : M.mul (f x) (f (M.inv x)) = M.one := by
    rw [← hmul, M.mul_inv, hone]
  exact (ab_inv_eq_of_mul_one M h).symm

private theorem ab_mul_four_rearrange (M : AbGrp) (a b c d : M.G) :
    M.mul (M.mul a b) (M.mul c d) = M.mul (M.mul a c) (M.mul b d) := by
  rw [M.mul_assoc, ← M.mul_assoc b c d, M.mul_comm b c, M.mul_assoc c b d, ← M.mul_assoc]

private theorem ab_cancel_mid (M : AbGrp) (a b c : M.G) :
    M.mul (M.mul a (M.inv b)) (M.mul b (M.inv c)) = M.mul a (M.inv c) := by
  calc
    M.mul (M.mul a (M.inv b)) (M.mul b (M.inv c))
      = M.mul a (M.mul (M.inv b) (M.mul b (M.inv c))) := M.mul_assoc _ _ _
    _ = M.mul a (M.mul (M.mul (M.inv b) b) (M.inv c)) := by rw [M.mul_assoc]
    _ = M.mul a (M.mul M.one (M.inv c)) := by rw [ab_inv_mul]
    _ = M.mul a (M.inv c) := by rw [M.one_mul]

private theorem F_inv (D : DworkExtData) (x : D.M.G) :
    D.F (D.M.inv x) = D.M.inv (D.F x) :=
  ab_hom_inv D.M D.F D.F_mul D.F_one x

private theorem act_inv (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    D.act σ (D.M.inv x) = D.M.inv (D.act σ x) :=
  ab_hom_inv D.M (D.act σ) (D.act_mul σ) (D.act_one σ) x

private theorem norm_inv (D : DworkExtData) (x : D.M.G) :
    D.norm (D.M.inv x) = D.M.inv (D.norm x) :=
  ab_hom_inv D.M D.norm D.norm_mul D.norm_one x

private theorem val_inv (D : DworkExtData) (x : D.M.G) :
    D.val (D.M.inv x) = - D.val x := by
  have h0 : D.val x + D.val (D.M.inv x) = 0 := by
    rw [← D.val_mul, D.M.mul_inv, D.val_one]
  calc
    D.val (D.M.inv x) = 0 + D.val (D.M.inv x) := (Int.zero_add _).symm
    _ = (- D.val x + D.val x) + D.val (D.M.inv x) := by rw [Int.add_left_neg]
    _ = - D.val x + (D.val x + D.val (D.M.inv x)) := Int.add_assoc _ _ _
    _ = - D.val x + 0 := by rw [h0]
    _ = - D.val x := Int.add_zero _

private theorem val_div_zero (D : DworkExtData) {x y : D.M.G}
    (hx : D.val x = 1) (hy : D.val y = 1) :
    D.val (D.M.mul x (D.M.inv y)) = 0 := by
  rw [D.val_mul, val_inv, hx, hy]
  rfl

private theorem norm_act_div_one (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    D.norm (D.M.mul (D.act σ x) (D.M.inv x)) = D.M.one := by
  rw [D.norm_mul, norm_inv, D.norm_act, D.M.mul_inv]

/-- Difference operator `x |-> F(x) * x^{-1}`. -/
private def dF (D : DworkExtData) (x : D.M.G) : D.M.G :=
  D.M.mul (D.F x) (D.M.inv x)

private theorem dF_mul (D : DworkExtData) (x y : D.M.G) :
    dF D (D.M.mul x y) = D.M.mul (dF D x) (dF D y) := by
  dsimp [dF]
  rw [D.F_mul, ab_inv_mul_distrib, ab_mul_four_rearrange]

private theorem dF_inv (D : DworkExtData) (x : D.M.G) :
    dF D (D.M.inv x) = D.M.inv (dF D x) := by
  dsimp [dF]
  rw [F_inv, ab_inv_mul_distrib]

private theorem dF_act (D : DworkExtData) (σ : D.G) (x : D.M.G) :
    dF D (D.act σ x) = D.act σ (dF D x) := by
  dsimp [dF]
  rw [D.act_comm_F, D.act_mul, act_inv]

private theorem inL_of_dF_one (D : DworkExtData) {x : D.M.G} (h : dF D x = D.M.one) :
    inL D x :=
  ab_eq_of_mul_inv_one D.M h

/-! ### 2. Part 1: Dwork's theorem directly from Neukirch's map -/

private theorem part1_dwork (D : DworkExtData) (σ : D.G) (piL y : D.M.G)
    (hpiL_L : inL D piL) (hpiL_val : D.val piL = 1) (hy : IsDworkUnit D σ piL y) :
    (∀ piSigma : D.M.G, D.val piSigma = 1 → D.F piSigma = D.act σ piSigma →
      ModNorm D (D.norm piSigma) (D.norm y)) ∧
    (∀ piSigma' : D.M.G, D.val piSigma' = 1 → D.act σ (D.F piSigma') = piSigma' →
      ModNorm D (D.norm piSigma') (D.M.inv (D.norm y))) := by
  refine ⟨?_, ?_⟩
  · intro piSigma hpiS_val hpiS_eq
    let u : D.M.G := D.M.mul piSigma (D.M.inv piL)
    have hu_val : D.val u = 0 := val_div_zero D hpiS_val hpiL_val
    rcases D.frob_unit_surj u hu_val with ⟨c, _, hc⟩
    let l : D.M.G := D.M.mul (D.M.mul u (D.M.inv y)) (D.M.mul c (D.M.inv (D.act σ c)))
    have hFu : D.F u = D.M.mul (D.act σ u) (D.M.mul (D.act σ piL) (D.M.inv piL)) := by
      dsimp [u]
      rw [D.F_mul, F_inv, hpiS_eq, hpiL_L, D.act_mul, act_inv, ab_cancel_mid]
    have hdFu : dF D u =
        D.M.mul (D.M.mul (D.act σ u) (D.M.inv u)) (D.M.mul (D.act σ piL) (D.M.inv piL)) := by
      dsimp [dF]
      rw [hFu, D.M.mul_assoc, D.M.mul_comm (D.M.mul (D.act σ piL) (D.M.inv piL)) (D.M.inv u),
          ← D.M.mul_assoc]
    have hdFl : dF D l = D.M.one := by
      dsimp [l]
      rw [dF_mul D (D.M.mul u (D.M.inv y)), dF_mul D u, dF_inv D y, dF_mul D c, dF_inv D (D.act σ c), dF_act]
      have hc' : dF D c = u := hc
      have hy' : dF D y = D.M.mul (D.act σ piL) (D.M.inv piL) := hy.2
      rw [hdFu, hy', hc']
      calc
        D.M.mul
          (D.M.mul
            (D.M.mul (D.M.mul (D.act σ u) (D.M.inv u)) (D.M.mul (D.act σ piL) (D.M.inv piL)))
            (D.M.inv (D.M.mul (D.act σ piL) (D.M.inv piL))))
          (D.M.mul u (D.M.inv (D.act σ u)))
          = D.M.mul
              (D.M.mul (D.act σ u) (D.M.inv u))
              (D.M.mul u (D.M.inv (D.act σ u))) := by
              rw [D.M.mul_assoc (D.M.mul (D.act σ u) (D.M.inv u)), D.M.mul_inv, ab_mul_one]
        _ = D.M.mul (D.act σ u) (D.M.inv (D.act σ u)) := by
              rw [ab_cancel_mid]
        _ = D.M.one := D.M.mul_inv _
    have hl_L : inL D l := inL_of_dF_one D hdFl
    let l' : D.M.G := D.M.mul piL l
    have hl'_L : inL D l' := by
      dsimp [inL, l']
      rw [D.F_mul, hpiL_L, hl_L]
    refine ⟨l', hl'_L, ?_⟩
    have hnorm_c : D.norm (D.M.mul c (D.M.inv (D.act σ c))) = D.M.one := by
      rw [D.norm_mul, norm_inv, D.norm_act, D.M.mul_inv]
    have hnorm_l' : D.norm l' = D.M.mul (D.norm piSigma) (D.M.inv (D.norm y)) := by
      dsimp [l', l, u]
      rw [D.norm_mul, D.norm_mul, D.norm_mul, D.norm_mul, norm_inv, norm_inv, hnorm_c, ab_mul_one]
      rw [← D.M.mul_assoc (D.norm piL), D.M.mul_comm (D.norm piL) (D.M.mul (D.norm piSigma) _)]
      rw [D.M.mul_assoc (D.norm piSigma), ab_inv_mul, ab_mul_one]
    rw [hnorm_l', D.M.mul_comm (D.norm piSigma), ← D.M.mul_assoc, D.M.mul_inv, D.M.one_mul]
  · intro piSigma' hpiS_val hpiS_eq
    let u : D.M.G := D.M.mul piSigma' (D.M.inv piL)
    have hu_val : D.val u = 0 := val_div_zero D hpiS_val hpiL_val
    have hFu_val : D.val (D.F u) = 0 := by rw [D.F_val, hu_val]
    rcases D.frob_unit_surj (D.F u) hFu_val with ⟨c, _, hc⟩
    let l : D.M.G := D.M.mul (D.M.mul u y) (D.M.mul (D.act σ c) (D.M.inv c))
    have hactFu : D.act σ (D.F u) =
        D.M.mul u (D.M.inv (D.M.mul (D.act σ piL) (D.M.inv piL))) := by
      dsimp [u]
      rw [D.F_mul, F_inv, hpiL_L, D.act_mul, act_inv, hpiS_eq]
      rw [ab_inv_mul_distrib, ab_inv_inv]
      rw [D.M.mul_assoc piSigma' (D.M.inv piL), D.M.mul_comm (D.M.inv (D.act σ piL)) piL]
      rw [← D.M.mul_assoc (D.M.inv piL), ab_inv_mul, D.M.one_mul]
    have hdFl : dF D l = D.M.one := by
      dsimp [l]
      rw [dF_mul D (D.M.mul u y), dF_mul D u, dF_mul D (D.act σ c), dF_inv D c, dF_act]
      have hc' : dF D c = D.F u := hc
      have hy' : dF D y = D.M.mul (D.act σ piL) (D.M.inv piL) := hy.2
      rw [hy', hc', hactFu]
      dsimp [dF]
      calc
        D.M.mul
          (D.M.mul (D.M.mul (D.F u) (D.M.inv u)) (D.M.mul (D.act σ piL) (D.M.inv piL)))
          (D.M.mul (D.M.mul u (D.M.inv (D.M.mul (D.act σ piL) (D.M.inv piL))))
            (D.M.inv (D.F u)))
          = D.M.mul
              (D.M.mul (D.F u) (D.M.inv (D.F u)))
              (D.M.mul
                (D.M.mul (D.M.inv u) (D.M.mul (D.act σ piL) (D.M.inv piL)))
                (D.M.mul u (D.M.inv (D.M.mul (D.act σ piL) (D.M.inv piL))))) := by
              rw [D.M.mul_assoc (D.F u) (D.M.inv u),
                  D.M.mul_comm (D.M.mul u _) (D.M.inv (D.F u)),
                  ab_mul_four_rearrange]
        _ = D.M.mul
              (D.M.mul (D.M.inv u) u)
              (D.M.mul (D.M.mul (D.act σ piL) (D.M.inv piL))
                (D.M.inv (D.M.mul (D.act σ piL) (D.M.inv piL)))) := by
              rw [D.M.mul_inv, D.M.one_mul, ab_mul_four_rearrange]
        _ = D.M.one := by
              rw [ab_inv_mul, D.M.mul_inv, D.M.one_mul]
    have hl_L : inL D l := inL_of_dF_one D hdFl
    let l' : D.M.G := D.M.mul piL l
    have hl'_L : inL D l' := by
      dsimp [inL, l']
      rw [D.F_mul, hpiL_L, hl_L]
    refine ⟨l', hl'_L, ?_⟩
    have hnorm_l' : D.norm l' = D.M.mul (D.norm piSigma') (D.norm y) := by
      dsimp [l', l, u]
      rw [D.norm_mul, D.norm_mul, D.norm_mul, D.norm_mul, norm_inv, norm_act_div_one, ab_mul_one]
      rw [← D.M.mul_assoc (D.norm piL), D.M.mul_comm (D.norm piL) (D.M.mul (D.norm piSigma') _)]
      rw [D.M.mul_assoc (D.norm piSigma'), ab_inv_mul, ab_mul_one]
    rw [hnorm_l', D.M.mul_comm (D.norm piSigma'), ← D.M.mul_assoc, ab_inv_mul, D.M.one_mul]

/-! ### 3. Part 2: Well-definedness (lands in `K^*`, independent of `y` and `pi_L`) -/

private theorem part2_welldefined (D : DworkExtData) (σ : D.G) (piL y1 : D.M.G)
    (_hpiL_L : inL D piL) (hpiL_val : D.val piL = 1) (hy1 : IsDworkUnit D σ piL y1) :
    inK D (D.norm y1) ∧
    (∀ y2 : D.M.G, IsDworkUnit D σ piL y2 → ModNorm D (D.norm y1) (D.norm y2)) ∧
    (∀ piL2 : D.M.G, inL D piL2 → D.val piL2 = 1 →
      ∃ y2 : D.M.G, IsDworkUnit D σ piL2 y2 ∧ D.norm y2 = D.norm y1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, fun τ => D.act_norm τ y1⟩
    have hdFnorm : dF D (D.norm y1) = D.M.one := by
      dsimp [dF]
      rw [D.norm_comm_F, ← norm_inv, ← D.norm_mul, hy1.2, norm_act_div_one]
    exact inL_of_dF_one D hdFnorm
  · intro y2 hy2
    let l : D.M.G := D.M.mul y1 (D.M.inv y2)
    have hl_L : inL D l := by
      apply inL_of_dF_one
      dsimp [l]
      rw [dF_mul, dF_inv]
      have h1 : dF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
      have h2 : dF D y2 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy2.2
      rw [h1, h2, D.M.mul_inv]
    refine ⟨l, hl_L, ?_⟩
    dsimp [l]
    rw [D.norm_mul, norm_inv, D.M.mul_comm (D.norm y1), ← D.M.mul_assoc, D.M.mul_inv, D.M.one_mul]
  · intro piL2 _hpiL2_L hpiL2_val
    let v : D.M.G := D.M.mul piL2 (D.M.inv piL)
    have hv_val : D.val v = 0 := val_div_zero D hpiL2_val hpiL_val
    rcases D.frob_unit_surj v hv_val with ⟨a, ha_val, ha⟩
    let y2 : D.M.G := D.M.mul y1 (D.M.mul (D.act σ a) (D.M.inv a))
    refine ⟨y2, ⟨?_, ?_⟩, ?_⟩
    · dsimp [y2]
      rw [D.val_mul, hy1.1, D.val_mul, D.act_val, val_inv, ha_val]
      rfl
    · change dF D y2 = D.M.mul (D.act σ piL2) (D.M.inv piL2)
      dsimp [y2]
      rw [dF_mul, dF_mul, dF_inv, dF_act]
      have h1 : dF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
      have ha' : dF D a = v := ha
      rw [h1, ha']
      dsimp [v]
      rw [D.act_mul, act_inv, ab_inv_mul_distrib, ab_inv_inv]
      rw [ab_mul_four_rearrange (D.M) (D.act σ piL) (D.M.inv piL)
            (D.M.mul (D.act σ piL2) (D.M.inv (D.act σ piL)))
            (D.M.mul (D.M.inv piL2) piL)]
      have hL : D.M.mul (D.act σ piL) (D.M.mul (D.act σ piL2) (D.M.inv (D.act σ piL))) =
          D.act σ piL2 := by
        rw [D.M.mul_comm (D.act σ piL2), ← D.M.mul_assoc, D.M.mul_inv, D.M.one_mul]
      have hR : D.M.mul (D.M.inv piL) (D.M.mul (D.M.inv piL2) piL) = D.M.inv piL2 := by
        rw [D.M.mul_comm (D.M.inv piL2), ← D.M.mul_assoc, ab_inv_mul, D.M.one_mul]
      rw [hL, hR]
    · dsimp [y2]
      rw [D.norm_mul, norm_act_div_one, ab_mul_one]

/-! ### 4. Part 3: Homomorphism property of Dwork's map -/

private theorem part3_homomorphism (D : DworkExtData) (σ τ : D.G) (piL y1 y2 : D.M.G)
    (hy1 : IsDworkUnit D σ piL y1) (hy2 : IsDworkUnit D τ piL y2) :
    IsDworkUnit D (D.gmul σ τ) piL (D.M.mul (D.act σ y2) y1) ∧
    D.norm (D.M.mul (D.act σ y2) y1) = D.M.mul (D.norm y1) (D.norm y2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [D.val_mul, D.act_val, hy2.1, hy1.1]
    rfl
  · change dF D (D.M.mul (D.act σ y2) y1) = D.M.mul (D.act (D.gmul σ τ) piL) (D.M.inv piL)
    rw [dF_mul, dF_act]
    have h1 : dF D y1 = D.M.mul (D.act σ piL) (D.M.inv piL) := hy1.2
    have h2 : dF D y2 = D.M.mul (D.act τ piL) (D.M.inv piL) := hy2.2
    rw [h1, h2, D.act_mul, act_inv, D.act_comp, ab_cancel_mid]
  · rw [D.norm_mul, D.norm_act, D.M.mul_comm]

/-! ### 5. Part 4: Congruence properties of `ModNorm` -/

private theorem part4_modnorm_congruence (D : DworkExtData) :
    (∀ a, ModNorm D a a) ∧
    (∀ a b, ModNorm D a b → ModNorm D b a) ∧
    (∀ a b c, ModNorm D a b → ModNorm D b c → ModNorm D a c) ∧
    (∀ a1 b1 a2 b2, ModNorm D a1 b1 → ModNorm D a2 b2 →
      ModNorm D (D.M.mul a1 a2) (D.M.mul b1 b2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨D.M.one, D.F_one, ?_⟩
    rw [D.norm_one, ab_mul_one]
  · intro a b ⟨l, hl, hab⟩
    refine ⟨D.M.inv l, ?_, ?_⟩
    · dsimp [inL]
      rw [F_inv, hl]
    · rw [hab, norm_inv, D.M.mul_assoc, D.M.mul_inv, ab_mul_one]
  · intro a b c ⟨l1, hl1, hab⟩ ⟨l2, hl2, hbc⟩
    refine ⟨D.M.mul l2 l1, ?_, ?_⟩
    · dsimp [inL]
      rw [D.F_mul, hl2, hl1]
    · rw [hab, hbc, D.norm_mul, D.M.mul_assoc]
  · intro a1 b1 a2 b2 ⟨l1, hl1, h1⟩ ⟨l2, hl2, h2⟩
    refine ⟨D.M.mul l1 l2, ?_, ?_⟩
    · dsimp [inL]
      rw [D.F_mul, hl1, hl2]
    · rw [h1, h2, D.norm_mul, ab_mul_four_rearrange]

end OMA.S_mo_220812

/-! ### 6. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_220812.main :=
  ⟨OMA.S_mo_220812.part1_dwork,
   OMA.S_mo_220812.part2_welldefined,
   OMA.S_mo_220812.part3_homomorphism,
   OMA.S_mo_220812.part4_modnorm_congruence⟩
