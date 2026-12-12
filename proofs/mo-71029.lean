import OMAStatements.S_mo_71029
import Mathlib

/-!
`dX`, `dY` are additive and act on monomials by `x^a y^b ↦ a x^(a-1) y^b`; Leibniz, commutation
and the vanishing of the `(-1,-1)` coefficient of a derivative follow by induction on monomials.
The divergence identity then gives the residue obstruction; for powers of `F - c` use
`Q = (n+1)⁻¹ (F - c)^(n+1)`. For a monomial `F = c x^p y^q` the `(0,0)` coefficient of
`jac F G` is `c (p - q) G_(1-p,1-q)`, and `G = (c (p - q))⁻¹ x^(1-p) y^(1-q)` works when `p ≠ q`.
-/

open OMA.S_mo_71029 in
theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ F G c
    have hmul : ∀ (a b a' b' : ℚ) (r r' : K),
        AddMonoidAlgebra.single (a, b) r * AddMonoidAlgebra.single (a', b') r' =
          AddMonoidAlgebra.single (a + a', b + b') (r * r') :=
      fun a b a' b' r r' => AddMonoidAlgebra.single_mul_single (a, b) (a', b') r r'
    have hdXs : ∀ (a b : ℚ) (r : K), dX (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a - 1, b) ((a : K) * r) := by
      intro a b r
      unfold dX
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdYs : ∀ (a b : ℚ) (r : K), dY (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a, b - 1) ((b : K) * r) := by
      intro a b r
      unfold dY
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdXz : dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dX
      simp
    have hdYz : dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dY
      simp
    have hdXa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F + G) = dX F + dX G := by
      intro F G
      unfold dX
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdYa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F + G) = dY F + dY G := by
      intro F G
      unfold dY
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdXsub : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F - G) = dX F - dX G :=
      fun F G => eq_sub_of_add_eq (by rw [← hdXa, sub_add_cancel])
    have hdYsub : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F - G) = dY F - dY G :=
      fun F G => eq_sub_of_add_eq (by rw [← hdYa, sub_add_cancel])
    have hLX : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F * G) = dX F * G + F * dX G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdXa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdXz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdXa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdXs, hdXs, hdXs, hmul, hmul, show a - 1 + a' = a + a' - 1 by ring,
            show a + (a' - 1) = a + a' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hLY : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F * G) = dY F * G + F * dY G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdYa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdYz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdYa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdYs, hdYs, hdYs, hmul, hmul, show b - 1 + b' = b + b' - 1 by ring,
            show b + (b' - 1) = b + b' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hcomm : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), dX (dY F) = dY (dX F) := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp only [hdXz, hdYz]
      | add F1 F2 h1 h2 => simp only [hdXa, hdYa, h1, h2]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rw [hdYs, hdXs, hdXs, hdYs]
        congr 1
        ring
    have hresX : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dX F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        rw [hdXa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne a 0 with ha | ha
        · simp [hdXs, ha]
        · rw [hdXs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : a - 1 = -1 := congrArg Prod.fst h
          exact ha (by linarith)
    have hresY : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dY F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        rw [hdYa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne b 0 with hb | hb
        · simp [hdYs, hb]
        · rw [hdYs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : b - 1 = -1 := congrArg Prod.snd h
          exact hb (by linarith)
    have hjac : jac F G = dX (F * dY G) - dY (F * dX G) := by
      rw [hLX, hLY, hcomm]
      unfold jac
      abel
    refine ⟨hLX F G, hLY F G, hcomm F, hresX F, hresY F, hjac, ?_, ?_, ?_⟩
    · rw [hjac, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hresX, hresY, sub_zero]
    · unfold jac
      ring
    · unfold jac
      rw [hdXsub, hdYsub, hdXs, hdYs, Rat.cast_zero, zero_mul, AddMonoidAlgebra.single_zero,
        AddMonoidAlgebra.single_zero, sub_zero, sub_zero]
  · intro K _ _ F G P Q hJ hQx hQy
    have hmul : ∀ (a b a' b' : ℚ) (r r' : K),
        AddMonoidAlgebra.single (a, b) r * AddMonoidAlgebra.single (a', b') r' =
          AddMonoidAlgebra.single (a + a', b + b') (r * r') :=
      fun a b a' b' r r' => AddMonoidAlgebra.single_mul_single (a, b) (a', b') r r'
    have hdXs : ∀ (a b : ℚ) (r : K), dX (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a - 1, b) ((a : K) * r) := by
      intro a b r
      unfold dX
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdYs : ∀ (a b : ℚ) (r : K), dY (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a, b - 1) ((b : K) * r) := by
      intro a b r
      unfold dY
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdXz : dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dX
      simp
    have hdYz : dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dY
      simp
    have hdXa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F + G) = dX F + dX G := by
      intro F G
      unfold dX
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdYa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F + G) = dY F + dY G := by
      intro F G
      unfold dY
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hLX : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F * G) = dX F * G + F * dX G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdXa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdXz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdXa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdXs, hdXs, hdXs, hmul, hmul, show a - 1 + a' = a + a' - 1 by ring,
            show a + (a' - 1) = a + a' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hLY : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F * G) = dY F * G + F * dY G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdYa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdYz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdYa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdYs, hdYs, hdYs, hmul, hmul, show b - 1 + b' = b + b' - 1 by ring,
            show b + (b' - 1) = b + b' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hcomm : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), dX (dY F) = dY (dX F) := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp only [hdXz, hdYz]
      | add F1 F2 h1 h2 => simp only [hdXa, hdYa, h1, h2]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rw [hdYs, hdXs, hdXs, hdYs]
        congr 1
        ring
    have hresX : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dX F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        rw [hdXa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne a 0 with ha | ha
        · simp [hdXs, ha]
        · rw [hdXs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : a - 1 = -1 := congrArg Prod.fst h
          exact ha (by linarith)
    have hresY : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dY F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        rw [hdYa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne b 0 with hb | hb
        · simp [hdYs, hb]
        · rw [hdYs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : b - 1 = -1 := congrArg Prod.snd h
          exact hb (by linarith)
    have h1 : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
      rw [hLX, hLY, hQx, hQy, hcomm]
      unfold jac
      ring
    refine ⟨h1, ?_⟩
    calc P.coeff (-1, -1) = (P * jac F G).coeff (-1, -1) := by rw [hJ, mul_one]
      _ = 0 := by
        rw [h1, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hresX, hresY, sub_zero]
  · intro K _ _ F G hJ c n
    have hmul : ∀ (a b a' b' : ℚ) (r r' : K),
        AddMonoidAlgebra.single (a, b) r * AddMonoidAlgebra.single (a', b') r' =
          AddMonoidAlgebra.single (a + a', b + b') (r * r') :=
      fun a b a' b' r r' => AddMonoidAlgebra.single_mul_single (a, b) (a', b') r r'
    have hdXs : ∀ (a b : ℚ) (r : K), dX (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a - 1, b) ((a : K) * r) := by
      intro a b r
      unfold dX
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdYs : ∀ (a b : ℚ) (r : K), dY (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a, b - 1) ((b : K) * r) := by
      intro a b r
      unfold dY
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdXz : dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dX
      simp
    have hdYz : dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dY
      simp
    have hdXa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F + G) = dX F + dX G := by
      intro F G
      unfold dX
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdYa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F + G) = dY F + dY G := by
      intro F G
      unfold dY
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdXsub : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F - G) = dX F - dX G :=
      fun F G => eq_sub_of_add_eq (by rw [← hdXa, sub_add_cancel])
    have hdYsub : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F - G) = dY F - dY G :=
      fun F G => eq_sub_of_add_eq (by rw [← hdYa, sub_add_cancel])
    have hLX : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F * G) = dX F * G + F * dX G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdXa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdXz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdXa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdXs, hdXs, hdXs, hmul, hmul, show a - 1 + a' = a + a' - 1 by ring,
            show a + (a' - 1) = a + a' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hLY : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F * G) = dY F * G + F * dY G := by
      intro F G
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        simp only [add_mul, hdYa, h1, h2]
        abel
      | single m r =>
        induction G using AddMonoidAlgebra.induction_linear with
        | zero => simp [hdYz]
        | add G1 G2 h1 h2 =>
          simp only [mul_add, hdYa, h1, h2]
          abel
        | single m' r' =>
          obtain ⟨a, b⟩ := m
          obtain ⟨a', b'⟩ := m'
          rw [hmul, hdYs, hdYs, hdYs, hmul, hmul, show b - 1 + b' = b + b' - 1 by ring,
            show b + (b' - 1) = b + b' - 1 by ring, ← AddMonoidAlgebra.single_add]
          congr 1
          push_cast
          ring
    have hcomm : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), dX (dY F) = dY (dX F) := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp only [hdXz, hdYz]
      | add F1 F2 h1 h2 => simp only [hdXa, hdYa, h1, h2]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rw [hdYs, hdXs, hdXs, hdYs]
        congr 1
        ring
    have hresX : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dX F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add F1 F2 h1 h2 =>
        rw [hdXa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne a 0 with ha | ha
        · simp [hdXs, ha]
        · rw [hdXs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : a - 1 = -1 := congrArg Prod.fst h
          exact ha (by linarith)
    have hresY : ∀ F : AddMonoidAlgebra K (ℚ × ℚ), (dY F).coeff (-1, -1) = 0 := by
      intro F
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add F1 F2 h1 h2 =>
        rw [hdYa, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      | single m r =>
        obtain ⟨a, b⟩ := m
        rcases eq_or_ne b 0 with hb | hb
        · simp [hdYs, hb]
        · rw [hdYs, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
          intro h
          have h1 : b - 1 = -1 := congrArg Prod.snd h
          exact hb (by linarith)
    have hres2 : ∀ P Q : AddMonoidAlgebra K (ℚ × ℚ), dX Q = P * dX F → dY Q = P * dY F →
        P.coeff (-1, -1) = 0 := by
      intro P Q hQx hQy
      have h1 : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
        rw [hLX, hLY, hQx, hQy, hcomm]
        unfold jac
        ring
      calc P.coeff (-1, -1) = (P * jac F G).coeff (-1, -1) := by rw [hJ, mul_one]
        _ = 0 := by
          rw [h1, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hresX, hresY, sub_zero]
    have hone : AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) (1 : K) = 1 := rfl
    have hconstX : ∀ x : K, dX (AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) x) = 0 := by
      intro x
      rw [hdXs, Rat.cast_zero, zero_mul, AddMonoidAlgebra.single_zero]
    have hconstY : ∀ x : K, dY (AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) x) = 0 := by
      intro x
      rw [hdYs, Rat.cast_zero, zero_mul, AddMonoidAlgebra.single_zero]
    obtain ⟨H, hH⟩ : ∃ H, H = F - AddMonoidAlgebra.single (0, 0) c := ⟨_, rfl⟩
    rw [← hH]
    have hdXH : dX H = dX F := by rw [hH, hdXsub, hconstX, sub_zero]
    have hdYH : dY H = dY F := by rw [hH, hdYsub, hconstY, sub_zero]
    have hpowX : ∀ k : ℕ, dX (H ^ (k + 1)) =
        AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) ((k : K) + 1) * H ^ k * dX H := by
      intro k
      induction k with
      | zero =>
        show dX (H ^ 1) = _
        rw [pow_one, pow_zero, Nat.cast_zero, zero_add, mul_one, hone, one_mul]
      | succ k ih =>
        rw [pow_succ H (k + 1), hLX, ih, Nat.cast_succ,
          AddMonoidAlgebra.single_add ((0 : ℚ), (0 : ℚ)) ((k : K) + 1) 1, hone, pow_succ H k]
        ring
    have hpowY : ∀ k : ℕ, dY (H ^ (k + 1)) =
        AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) ((k : K) + 1) * H ^ k * dY H := by
      intro k
      induction k with
      | zero =>
        show dY (H ^ 1) = _
        rw [pow_one, pow_zero, Nat.cast_zero, zero_add, mul_one, hone, one_mul]
      | succ k ih =>
        rw [pow_succ H (k + 1), hLY, ih, Nat.cast_succ,
          AddMonoidAlgebra.single_add ((0 : ℚ), (0 : ℚ)) ((k : K) + 1) 1, hone, pow_succ H k]
        ring
    have hn : ((n : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hsi : AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) ((n : K) + 1)⁻¹ *
        AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) ((n : K) + 1) = 1 := by
      rw [hmul, inv_mul_cancel₀ hn, add_zero]
      exact hone
    apply hres2 (H ^ n) (AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) ((n : K) + 1)⁻¹ * H ^ (n + 1))
    · rw [hLX, hconstX, zero_mul, zero_add, hpowX, ← mul_assoc, ← mul_assoc, hsi, one_mul, hdXH]
    · rw [hLY, hconstY, zero_mul, zero_add, hpowY, ← mul_assoc, ← mul_assoc, hsi, one_mul, hdYH]
  · intro K _ _ p q c hc hpq
    have hmul : ∀ (a b a' b' : ℚ) (r r' : K),
        AddMonoidAlgebra.single (a, b) r * AddMonoidAlgebra.single (a', b') r' =
          AddMonoidAlgebra.single (a + a', b + b') (r * r') :=
      fun a b a' b' r r' => AddMonoidAlgebra.single_mul_single (a, b) (a', b') r r'
    have hdXs : ∀ (a b : ℚ) (r : K), dX (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a - 1, b) ((a : K) * r) := by
      intro a b r
      unfold dX
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdYs : ∀ (a b : ℚ) (r : K), dY (AddMonoidAlgebra.single (a, b) r) =
        AddMonoidAlgebra.single (a, b - 1) ((b : K) * r) := by
      intro a b r
      unfold dY
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      all_goals simp
    have hdXz : dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dX
      simp
    have hdYz : dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
      unfold dY
      simp
    have hdXa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dX (F + G) = dX F + dX G := by
      intro F G
      unfold dX
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hdYa : ∀ F G : AddMonoidAlgebra K (ℚ × ℚ), dY (F + G) = dY F + dY G := by
      intro F G
      unfold dY
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro _
        simp
      · intro _ _ _
        rw [mul_add, AddMonoidAlgebra.single_add]
    have hcX : ∀ (G : AddMonoidAlgebra K (ℚ × ℚ)) (x y : ℚ),
        (dX G).coeff (x, y) = ((x : K) + 1) * G.coeff (x + 1, y) := by
      intro G x y
      induction G using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdXz]
      | add G1 G2 h1 h2 =>
        rw [hdXa, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, h1, h2, mul_add]
      | single m r =>
        obtain ⟨a, b⟩ := m
        by_cases h : a = x + 1 ∧ b = y
        · obtain ⟨rfl, rfl⟩ := h
          simp [hdXs]
        · have h1 : ¬ ((a - 1, b) = (x, y)) := fun e =>
            h ⟨by have : a - 1 = x := congrArg Prod.fst e; linarith, congrArg Prod.snd e⟩
          have h2 : ¬ ((a, b) = (x + 1, y)) := fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
          rw [hdXs, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply, if_neg h1, if_neg h2, mul_zero]
    have hcY : ∀ (G : AddMonoidAlgebra K (ℚ × ℚ)) (x y : ℚ),
        (dY G).coeff (x, y) = ((y : K) + 1) * G.coeff (x, y + 1) := by
      intro G x y
      induction G using AddMonoidAlgebra.induction_linear with
      | zero => simp [hdYz]
      | add G1 G2 h1 h2 =>
        rw [hdYa, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, h1, h2, mul_add]
      | single m r =>
        obtain ⟨a, b⟩ := m
        by_cases h : a = x ∧ b = y + 1
        · obtain ⟨rfl, rfl⟩ := h
          simp [hdYs]
        · have h1 : ¬ ((a, b - 1) = (x, y)) := fun e =>
            h ⟨congrArg Prod.fst e, by have : b - 1 = y := congrArg Prod.snd e; linarith⟩
          have h2 : ¬ ((a, b) = (x, y + 1)) := fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
          rw [hdYs, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply, if_neg h1, if_neg h2, mul_zero]
    have hcoefmul : ∀ (a b : ℚ) (r : K) (G : AddMonoidAlgebra K (ℚ × ℚ)) (x y : ℚ),
        (AddMonoidAlgebra.single (a, b) r * G).coeff (x, y) = r * G.coeff (x - a, y - b) := by
      intro a b r G x y
      rw [AddMonoidAlgebra.coeff_single_mul_apply]
      show r * G.coeff (-a + x, -b + y) = _
      rw [neg_add_eq_sub, neg_add_eq_sub]
    have hone : AddMonoidAlgebra.single ((0 : ℚ), (0 : ℚ)) (1 : K) = 1 := rfl
    have hsubs : ∀ (a1 b1 a2 b2 : ℚ) (x y : K), a1 = a2 → b1 = b2 →
        AddMonoidAlgebra.single (a1, b1) x - AddMonoidAlgebra.single (a2, b2) y =
          AddMonoidAlgebra.single (a1, b1) (x - y) := by
      rintro a1 b1 a2 b2 x y rfl rfl
      rw [sub_eq_iff_eq_add, ← AddMonoidAlgebra.single_add, sub_add_cancel]
    have hsingle : ∀ (a b a' b' : ℚ) (x y : K), a = a' → b = b' → x = y →
        AddMonoidAlgebra.single (a, b) x = AddMonoidAlgebra.single (a', b') y := by
      rintro a b a' b' x y rfl rfl rfl
      rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨G, hG⟩ hpq'
      subst hpq'
      have h0 : (jac (AddMonoidAlgebra.single (p, p) c) G).coeff (0, 0) = 1 := by
        rw [hG]
        exact AddMonoidAlgebra.coeff_one_zero
      unfold jac at h0
      rw [hdXs, hdYs, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoefmul, hcoefmul, hcY,
        hcX, show ((0 : ℚ) - (p - 1), (0 : ℚ) - p + 1) = ((0 : ℚ) - p + 1, (0 : ℚ) - (p - 1)) from
          congrArg₂ Prod.mk (by ring) (by ring), sub_self] at h0
      exact zero_ne_one h0
    · intro hpq'
      have hne : c * ((p : K) - q) ≠ 0 :=
        mul_ne_zero hc (sub_ne_zero.2 (Rat.cast_injective.ne hpq'))
      refine ⟨AddMonoidAlgebra.single (1 - p, 1 - q) (c * ((p : K) - q))⁻¹, ?_⟩
      unfold jac
      rw [hdXs, hdYs, hdXs, hdYs, hmul, hmul]
      refine (hsubs _ _ _ _ _ _ ?_ ?_).trans ?_
      · ring
      · ring
      refine (hsingle _ _ 0 0 _ 1 ?_ ?_ ?_).trans hone
      · ring
      · ring
      push_cast
      linear_combination mul_inv_cancel₀ hne
    · intro h a e
      have e1 : a * p = -1 := congrArg Prod.fst e
      have e2 : a * q = -1 := congrArg Prod.snd e
      have ha : a ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at e1
        norm_num at e1
      exact h (mul_left_cancel₀ ha (e1.trans e2.symm))
    · intro h hpq'
      subst hpq'
      have hp0 : p ≠ 0 := fun h0 => hpq (by rw [h0])
      have h3 : -1 / p * p = -1 := div_mul_cancel₀ _ hp0
      exact h (-1 / p) (by rw [h3])
