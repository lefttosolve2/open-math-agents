import OMAStatements.S_mo_203436

open OMA.S_mo_203436

/-! ### Section 1: Formal power series helpers and proof of Part 1 -/

private lemma finSum_congr {R : Type*} [AddCommMonoid R] {f g : Nat → R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma finSum_succ_first {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    finSum f (n + 1) = f 0 + finSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, finSum, add_assoc]

private lemma finSum_rev {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    finSum (fun i => f (n - 1 - i)) n = finSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_first]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0, add_comm]
    simp only [finSum]
    congr 1
    have hcongr : finSum (fun i => f (n + 1 - 1 - (i + 1))) n =
        finSum (fun i => f (n - 1 - i)) n := by
      refine finSum_congr (fun i hi => ?_)
      have : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [this]
    rw [hcongr, ih]

private lemma fpsMul_comm {R : Type*} [CommRing R] (f g : Fps R) :
    fpsMul f g = fpsMul g f := by
  funext n
  unfold fpsMul
  rw [← finSum_rev (fun i => f i * g (n - i)) (n + 1)]
  refine finSum_congr (fun i hi => ?_)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

private def finSumLt {R : Type*} [AddCommMonoid R] :
    (m : Nat) → ((i : Nat) → i < m → R) → R
  | 0, _ => 0
  | m + 1, f => finSumLt m (fun i hi => f i (Nat.lt_succ_of_lt hi)) + f m (Nat.lt_succ_self m)

private lemma finSumLt_eq_finSum {R : Type*} [AddCommMonoid R] (m : Nat)
    (f : (i : Nat) → i < m → R) (g : Nat → R)
    (h : ∀ (i : Nat) (hi : i < m), f i hi = g i) :
    finSumLt m f = finSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSumLt, finSum]
    rw [ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h m (Nat.lt_succ_self m)]

private def fpsInv {R : Type*} [CommRing R] (u : Fps R) : Nat → R
  | 0 => 1
  | m + 1 => - finSumLt (m + 1) (fun i _hi => u (i + 1) * fpsInv u (m - i))

private lemma fpsInv_zero {R : Type*} [CommRing R] (u : Fps R) :
    fpsInv u 0 = 1 := by
  rw [fpsInv]

private lemma fpsInv_succ {R : Type*} [CommRing R] (u : Fps R) (m : Nat) :
    fpsInv u (m + 1) = - finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by
  rw [fpsInv]
  congr 1
  exact finSumLt_eq_finSum (m + 1) _ _ (fun _ _ => rfl)

private theorem part1_proof : Part1 := by
  intro R _ u hu0
  refine ⟨fpsInv u, fpsInv_zero u, ?_, ?_, ?_⟩
  · funext n
    cases n with
    | zero =>
      simp only [fpsMul, finSum, fpsOne, Nat.sub_zero, zero_add, hu0, fpsInv_zero, mul_one]
    | succ m =>
      simp only [fpsMul, fpsOne]
      rw [finSum_succ_first]
      simp only [Nat.sub_zero, hu0, one_mul, fpsInv_succ]
      have hcongr : finSum (fun i => u (i + 1) * fpsInv u (m + 1 - (i + 1))) (m + 1) =
          finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by
        refine finSum_congr (fun i _ => ?_)
        have : m + 1 - (i + 1) = m - i := by omega
        rw [this]
      rw [hcongr]
      ring
  · rw [fpsMul_comm]
    funext n
    cases n with
    | zero =>
      simp only [fpsMul, finSum, fpsOne, Nat.sub_zero, zero_add, hu0, fpsInv_zero, mul_one]
    | succ m =>
      simp only [fpsMul, fpsOne]
      rw [finSum_succ_first]
      simp only [Nat.sub_zero, hu0, one_mul, fpsInv_succ]
      have hcongr : finSum (fun i => u (i + 1) * fpsInv u (m + 1 - (i + 1))) (m + 1) =
          finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by
        refine finSum_congr (fun i _ => ?_)
        have : m + 1 - (i + 1) = m - i := by omega
        rw [this]
      rw [hcongr]
      ring
  · intro w hw
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hwn : fpsMul u w n = fpsOne n := congrFun hw n
      cases n with
      | zero =>
        simp only [fpsMul, finSum, fpsOne, Nat.sub_zero, zero_add, hu0, one_mul] at hwn
        rw [hwn, fpsInv_zero]
      | succ m =>
        simp only [fpsMul, fpsOne] at hwn
        rw [finSum_succ_first] at hwn
        simp only [Nat.sub_zero, hu0, one_mul] at hwn
        have hcongr : finSum (fun i => u (i + 1) * w (m + 1 - (i + 1))) (m + 1) =
            finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by
          refine finSum_congr (fun i hi => ?_)
          have hsub : m + 1 - (i + 1) = m - i := by omega
          rw [hsub, ih (m - i) (by omega)]
        rw [hcongr] at hwn
        rw [fpsInv_succ]
        calc
          w (m + 1) = (w (m + 1) + finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1)) -
              finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by ring
          _ = 0 - finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by rw [hwn]
          _ = -finSum (fun i => u (i + 1) * fpsInv u (m - i)) (m + 1) := by ring

/-! ### Section 2: Proof of Part 2 (GRR-1 vs. GRR-2 equivalence criterion) -/

private lemma push_zero {AX AY : Type*} [CommRing AX] [CommRing AY]
    (D : PushPullData AX AY) : D.push 0 = 0 := by
  calc
    D.push 0 = D.push (0 * D.pull 0) := by rw [zero_mul]
    _ = D.push 0 * 0 := D.proj_formula 0 0
    _ = 0 := mul_zero _

private theorem part2_proof : Part2 := by
  intro AX AY _ _ D TdX tdf TdY hmult
  have h2to1 : ∀ (a : AX) (b : AY), GRR2 D tdf a b → GRR1 D TdX TdY a b := by
    intro a b h2
    unfold GRR1
    unfold GRR2 at h2
    rw [h2, ← D.proj_formula, mul_assoc, hmult]
  refine ⟨h2to1, ?_, ?_⟩
  · intro hunit a b
    rcases hunit with ⟨TdY_inv, hinv⟩
    constructor
    · intro h1
      unfold GRR2
      unfold GRR1 at h1
      calc
        b = b * (TdY * TdY_inv) := by rw [hinv, mul_one]
        _ = (b * TdY) * TdY_inv := by ring
        _ = D.push (a * TdX) * TdY_inv := by rw [h1]
        _ = D.push ((a * TdX) * D.pull TdY_inv) := (D.proj_formula _ _).symm
        _ = D.push (a * (tdf * D.pull TdY) * D.pull TdY_inv) := by rw [← hmult]
        _ = D.push (a * tdf * (D.pull TdY * D.pull TdY_inv)) := by rw [mul_assoc, mul_assoc, mul_assoc]
        _ = D.push (a * tdf * D.pull (TdY * TdY_inv)) := by rw [← D.pull_mul]
        _ = D.push (a * tdf) := by rw [hinv, D.pull_one, mul_one]
    · exact h2to1 a b
  · constructor
    · intro h1to2 z hz
      have h1 : GRR1 D TdX TdY 0 z := by
        unfold GRR1
        rw [zero_mul, push_zero, hz]
      have h2 := h1to2 0 z h1
      unfold GRR2 at h2
      rw [zero_mul, push_zero] at h2
      exact h2
    · intro hnzd a b h1
      unfold GRR2
      have h2 := h2to1 a (D.push (a * tdf)) rfl
      unfold GRR1 at h1 h2
      have hzero : (b - D.push (a * tdf)) * TdY = 0 := by
        calc
          (b - D.push (a * tdf)) * TdY = b * TdY - D.push (a * tdf) * TdY := by ring
          _ = D.push (a * TdX) - D.push (a * TdX) := by rw [h1, h2]
          _ = 0 := by ring
      have hsub := hnzd (b - D.push (a * tdf)) hzero
      calc
        b = (b - D.push (a * tdf)) + D.push (a * tdf) := by ring
        _ = 0 + D.push (a * tdf) := by rw [hsub]
        _ = D.push (a * tdf) := by ring

/-! ### Section 3: Proof of Part 3 (Functoriality of relative GRR-2) -/

private theorem part3_proof : Part3 := by
  constructor
  · intro AX AY AZ _ _ _ D₁ D₂ tdf tdg a bY bZ h1 h2
    unfold GRR2 at h1 h2 ⊢
    simp only [PushPullData.comp]
    rw [h2, h1, ← D₁.proj_formula, mul_assoc]
  · intro A _ a
    unfold GRR2
    simp only [PushPullData.id, mul_one]

/-! ### Section 4: Proof of Part 4 (Zero-divisor obstruction counterexample) -/

private structure IntPair where
  fst : Int
  snd : Int

private lemma IntPair.ext {x y : IntPair} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private local instance : Zero IntPair := ⟨⟨0, 0⟩⟩
private local instance : One IntPair := ⟨⟨1, 1⟩⟩
private local instance : Add IntPair := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private local instance : Neg IntPair := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private local instance : Sub IntPair := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private local instance : Mul IntPair := ⟨fun x y => ⟨x.fst * y.fst, x.snd * y.snd⟩⟩

private local instance : CommRing IntPair where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := IntPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := IntPair.ext (zero_add _) (zero_add _)
  add_zero a := IntPair.ext (add_zero _) (add_zero _)
  add_comm a b := IntPair.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := IntPair.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := IntPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib a b c := IntPair.ext (mul_add _ _ _) (mul_add _ _ _)
  right_distrib a b c := IntPair.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_mul a := IntPair.ext (zero_mul _) (zero_mul _)
  mul_zero a := IntPair.ext (mul_zero _) (mul_zero _)
  mul_assoc a b c := IntPair.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := IntPair.ext (one_mul _) (one_mul _)
  mul_one a := IntPair.ext (mul_one _) (mul_one _)
  mul_comm a b := IntPair.ext (mul_comm _ _) (mul_comm _ _)

private theorem part4_proof : Part4 := by
  refine ⟨IntPair, inferInstance, PushPullData.id IntPair,
    ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg IntPair.fst h
    exact (by decide : (1 : Int) ≠ 0) this
  · rfl
  · rfl
  · intro h
    have := congrArg IntPair.snd h
    exact (by decide : (1 : Int) ≠ 0) this

theorem OMA.solution : type_of% @OMA.S_mo_203436.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
