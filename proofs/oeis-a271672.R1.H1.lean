import OMAReductions.R_oeis_a271672_R1

-- Credit: @DoyeonKim3604

-- Adapted general moment equations from https://github.com/lefttosolve2/open-math-agents/pull/239292 by shubhamphal
namespace FCCNine
/-!
## Part I. All-dimension face-centered cubic excursions and formal Hubbard-Stratonovich reduction
-/

/-- Unordered pairs of distinct coordinates in `Fin d`, represented by `p.1 < p.2`. -/
private abbrev CoordinatePairD (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Allowed nearest-neighbor steps on the `d`-dimensional face-centered cubic lattice. -/
private abbrev StepD (d : ℕ) := CoordinatePairD d × Bool × Bool

/-- Displacement of a `d`-dimensional face-centered cubic step along coordinate `i`. -/
private noncomputable def stepVectorD (d : ℕ) (s : StepD d) (i : Fin d) : ℤ :=
  if i = s.1.val.1 then (if s.2.1 then 1 else -1)
  else if i = s.1.val.2 then (if s.2.2 then 1 else -1)
  else 0

/-- Number of `n`-step excursions returning to the origin on the `d`-dimensional f.c.c. lattice. -/
private noncomputable def excursions (d n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → StepD d //
    ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (w t) i = 0}

/-- Coordination number `2 d (d - 1)` of the `d`-dimensional face-centered cubic lattice. -/
private noncomputable def stepCount (d : ℕ) : ℕ := 2 * d * (d - 1)

/-- Formal return-probability (lattice Green) generating series `P_d(X)` over `ℚ`. -/
private noncomputable def greenSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (stepCount d : ℚ) ^ n

/-- Formal exponential generating series `F_d(t) = sum_n a_d(n) t^n / n!` over `ℚ`. -/
private noncomputable def egfSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (Nat.factorial n : ℚ)

/-- Number of times coordinate `i` occurs in a sequence `p` of `n` coordinate pairs. -/
private noncomputable def pairIncidence (d n : ℕ) (p : Fin n → CoordinatePairD d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin n => i = (p t).val.1 ∨ i = (p t).val.2).card

/-- One-dimensional Laurent constant-term moment `[x^0] (x + x^{-1})^m`. -/
private noncomputable def centralMoment (m : ℕ) : ℚ :=
  if m % 2 = 0 then (Nat.choose m (m / 2) : ℚ) else 0

/-- Formal bivariate power series `sum_{a, b >= 0} f a b y^a t^b` over `ℚ`. -/
private abbrev BivSeries := ℕ → ℕ → ℚ

/-- Cauchy product of two formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivMul (f g : BivSeries) : BivSeries :=
  fun a b => ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j)

/-- Multiplicative `d`-th power of a formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivPow (f : BivSeries) : ℕ → BivSeries
  | 0 => fun a b => if a = 0 ∧ b = 0 then 1 else 0
  | d + 1 => bivMul (bivPow f d) f

/-- Formal partial derivative with respect to `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivY (f : BivSeries) : BivSeries :=
  fun a b => ((a + 1 : ℕ) : ℚ) * f (a + 1) b

/-- Formal partial derivative with respect to `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivT (f : BivSeries) : BivSeries :=
  fun a b => ((b + 1 : ℕ) : ℚ) * f a (b + 1)

/-- Multiplication by `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulY (f : BivSeries) : BivSeries
  | 0, _ => 0
  | a' + 1, b => f a' b

/-- Multiplication by `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulT (f : BivSeries) : BivSeries
  | _, 0 => 0
  | a, b' + 1 => f a b'

/-- Backward-heat operator `(d/dt + (1/2) d^2/dy^2)` on `ℚ[[y, t]]`. -/
private noncomputable def bivHeat (f : BivSeries) : BivSeries :=
  fun a b => bivDerivT f a b + (1 / 2 : ℚ) * bivDerivY (bivDerivY f) a b

/-- One-dimensional Hubbard-Stratonovich factor `u(y, t) = [x^0] exp(y s - t s^2 / 2)`. -/
private noncomputable def uFactor : BivSeries :=
  fun a b => (-1 : ℚ) ^ b * centralMoment (a + 2 * b) /
    ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b)

/-- First `y`-derivative factor `v(y, t) = u_y(y, t)`. -/
private noncomputable def vFactor : BivSeries := bivDerivY uFactor

/-- Shifted second `y`-derivative factor `w(y, t) = u_{yy}(y, t) - 4 u(y, t)`. -/
private noncomputable def wFactor : BivSeries :=
  fun a b => bivDerivY vFactor a b - 4 * uFactor a b

/-- Standard Gaussian even moment `(2 k - 1)!! = (2 k)! / (2^k k!)`. -/
private noncomputable def gaussMoment : ℕ → ℚ
  | 0 => 1
  | k + 1 => (2 * (k : ℚ) + 1) * gaussMoment k

/-- Coefficient of `t^n` in the formal centered-variance-`t` Gaussian expectation `E_t[f]`. -/
private noncomputable def gaussExpect (f : BivSeries) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), gaussMoment k * f (2 * k) (n - k)

private lemma bool_sign_zero_card {α : Type*} [Fintype α] [DecidableEq α] :
    ((Fintype.card {σ : α → Bool //
      ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} : ℕ) : ℚ) =
      centralMoment (Fintype.card α) := by
  let m := Fintype.card α
  have hsum : ∀ σ : α → Bool,
      (∑ x : α, (if σ x then (1 : ℤ) else -1)) =
        2 * ((Finset.univ.filter fun x : α => σ x = true).card : ℤ) - (m : ℤ) := by
    intro σ
    let T := Finset.univ.filter fun x : α => σ x = true
    let F := Finset.univ.filter fun x : α => σ x = false
    have hsplit : (Finset.univ : Finset α) = T ∪ F := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, T, F]
      cases σ x <;> simp only [Bool.false_eq_true, or_true, Bool.true_eq_false, or_false]
    have hdisj : Disjoint T F :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hcard : (T.card : ℤ) + (F.card : ℤ) = (m : ℤ) := by
      have hm : m = T.card + F.card := by
        change (Finset.univ : Finset α).card = T.card + F.card
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hm.symm
    have hT : ∑ x ∈ T, (if σ x then (1 : ℤ) else -1) = (T.card : ℤ) := by
      have : ∀ x ∈ T, (if σ x then (1 : ℤ) else -1) = 1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have hF : ∑ x ∈ F, (if σ x then (1 : ℤ) else -1) = -(F.card : ℤ) := by
      have : ∀ x ∈ F, (if σ x then (1 : ℤ) else -1) = -1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Int.reduceNeg, Finset.sum_neg_distrib,
        Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have htot : (∑ x : α, (if σ x then (1 : ℤ) else -1)) = (T.card : ℤ) - (F.card : ℤ) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj, hT, hF]; ring1
    rw [htot]; change (T.card : ℤ) - (F.card : ℤ) = 2 * (T.card : ℤ) - (m : ℤ); omega
  change _ = centralMoment m
  by_cases he : m % 2 = 0
  · rw [centralMoment, if_pos he]
    refine congrArg Nat.cast ?_
    have hiff : ∀ σ : α → Bool,
        (∑ x : α, (if σ x then (1 : ℤ) else -1) = 0) ↔
          (Finset.univ.filter fun x : α => σ x = true).card = m / 2 := by
      intro σ; rw [hsum σ]; omega
    let e : {σ : α → Bool // ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} ≃
        {S : Finset α // S.card = m / 2} :=
      { toFun := fun σ => ⟨Finset.univ.filter fun x => σ.1 x = true, (hiff σ.1).1 σ.2⟩
        invFun := fun S => ⟨fun x => if x ∈ S.1 then true else false, (hiff _).2 (by
          have : (Finset.univ.filter fun x : α => (if x ∈ S.1 then true else false) = true) =
              S.1 := by ext x; simp only [Bool.if_false_right, Bool.and_true, decide_eq_true_eq,
                Finset.subset_univ, Finset.filter_mem_eq_of_subset]
          rw [this]; exact S.2)⟩
        left_inv := fun σ => Subtype.ext (funext fun x => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases σ.1 x <;> rfl)
        right_inv := fun S => Subtype.ext (by ext x; simp only [Bool.if_false_right, Bool.and_true,
          decide_eq_true_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset]) }
    rw [Fintype.card_congr e]
    have hps : Fintype.card {S : Finset α // S.card = m / 2} =
        ((Finset.univ : Finset α).powersetCard (m / 2)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.1 S.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hps, Finset.card_powersetCard]; rfl
  · rw [centralMoment, if_neg he]
    suffices h0 : Fintype.card {σ : α → Bool //
        ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} = 0 by simp only [Int.reduceNeg, h0,
          CharP.cast_eq_zero]
    refine Fintype.card_eq_zero_iff.2 ⟨fun σ => ?_⟩
    have h1 := σ.2; rw [hsum σ.1] at h1; omega

/-- Combinatorial constant-term expansion of `excursions d n` into one-dimensional moments. -/
private theorem excursions_eq_pair_moment_sum (d n : ℕ) :
    (excursions d n : ℚ) =
      ∑ p : Fin n → CoordinatePairD d,
        ∏ i : Fin d, centralMoment (pairIncidence d n p i) := by
  classical
  have hfib : excursions d n =
      ∑ p : Fin n → CoordinatePairD d,
        Fintype.card {s : Fin n → Bool × Bool //
          ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} := by
    unfold excursions
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun w => ⟨fun t => (w.1 t).1, ⟨fun t => (w.1 t).2, w.2⟩⟩
        invFun := fun ps => ⟨fun t => (ps.1 t, ps.2.1 t), ps.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let Inc (i : Fin d) := {t : Fin n // i = (p t).val.1 ∨ i = (p t).val.2}
  let bij : (Fin n → Bool × Bool) ≃ (∀ i : Fin d, Inc i → Bool) :=
    { toFun := fun s i x => if i = (p x.1).val.1 then (s x.1).1 else (s x.1).2
      invFun := fun f t =>
        (f (p t).val.1 ⟨t, Or.inl rfl⟩, f (p t).val.2 ⟨t, Or.inr rfl⟩)
      left_inv := fun s => funext fun t => by
        have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        simp only [↓reduceIte, hne, Prod.mk.eta]
      right_inv := fun f => funext fun i => funext fun x => by
        rcases x with ⟨t, h1 | h2⟩
        · cases h1; simp only [↓reduceIte]
        · cases h2
          have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
          simp only [hne, ↓reduceIte] }
  have hcond : ∀ s : Fin n → Bool × Bool,
      (∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0) ↔
        ∀ i : Fin d, ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) = 0 := by
    intro s
    refine forall_congr' fun i => ?_
    let S : Finset (Fin n) := Finset.univ.filter fun t => i = (p t).val.1 ∨ i = (p t).val.2
    have hs1 : ∑ t : Fin n, stepVectorD d (p t, s t) i =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, S] at ht
      simp only [stepVectorD, ht.1, ↓reduceIte, ht.2]
    have hs2 : ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      refine Finset.sum_bij (fun (x : Inc i) _ => x.1)
        (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, (Finset.mem_filter.1 ht).2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      rcases x with ⟨t, h1 | h2⟩
      · simp only [Equiv.coe_fn_mk, h1, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
      · have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        subst h2; simp only [Equiv.coe_fn_mk, hne, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
    rw [hs1, hs2]
  have hcard : Fintype.card {s : Fin n → Bool × Bool //
      ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} =
      ∏ i : Fin d, Fintype.card {σ : Inc i → Bool //
        ∑ x : Inc i, (if σ x then (1 : ℤ) else -1) = 0} := by
    rw [← Fintype.card_pi]
    refine Fintype.card_congr
      { toFun := fun s i => ⟨bij s.1 i, (hcond s.1).1 s.2 i⟩
        invFun := fun g => ⟨bij.symm (fun i => (g i).1),
          (hcond _).2 fun i => by
            have he : bij (bij.symm (fun j => (g j).1)) i = (g i).1 :=
              congrFun (bij.apply_symm_apply (fun j => (g j).1)) i
            rw [he]; exact (g i).2⟩
        left_inv := fun s => Subtype.ext (bij.symm_apply_apply s.1)
        right_inv := fun g => funext fun i => Subtype.ext
          (congrFun (bij.apply_symm_apply (fun j => (g j).1)) i) }
  rw [hcard, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bool_sign_zero_card]
  exact congrArg centralMoment (Fintype.card_subtype _)

private lemma gaussMoment_formula (k : ℕ) :
    gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k =
      (Nat.factorial (2 * k) : ℚ) := by
  induction k with
  | zero => simp only [gaussMoment, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring1
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, gaussMoment]
    push_cast
    calc (2 * (k : ℚ) + 1) * gaussMoment k * (((k : ℚ) + 1) * (Nat.factorial k : ℚ)) *
            ((2 : ℚ) ^ k * 2)
        = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
            (gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k) := by ring1
      _ = ((2 * (k : ℚ) + 1) + 1) * ((2 * (k : ℚ) + 1) * (Nat.factorial (2 * k) : ℚ)) := by
            rw [ih]; ring1

private lemma centralMoment_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) =
      4 * ((m + 1 : ℕ) : ℚ) * centralMoment m := by
  by_cases he : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have he1 : (2 * k) % 2 = 0 := by omega
    have he2 : (2 * k + 2) % 2 = 0 := by omega
    have hd1 : 2 * k / 2 = k := by omega
    have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [centralMoment, if_pos he2, centralMoment, if_pos he1, hd1, hd2]
    have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        (2 * k + 2) * Nat.choose (2 * k + 1) k := by
      have h0 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      calc (k + 1) * Nat.choose (2 * k + 2) (k + 1)
          = Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) := mul_comm _ _
        _ = (2 * k + 2) * Nat.choose (2 * k + 1) k := h0.symm
    have h2 : (k + 1) * Nat.choose (2 * k + 1) k =
        (2 * k + 1) * Nat.choose (2 * k) k := by
      have hA := Nat.add_one_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
        (Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)).symm
      calc (k + 1) * Nat.choose (2 * k + 1) k
          = Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by rw [hsym, mul_comm]
        _ = (2 * k + 1) * Nat.choose (2 * k) k := hA.symm
    have hch : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h3 : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
        calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
            = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [h1]; ring1
          _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]; ring1
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3
    have hchQ : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
        2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by exact_mod_cast hch
    calc ((2 * k + 2 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)
        = 2 * (((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)) := by push_cast; ring1
      _ = 2 * (2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by rw [hchQ]
      _ = 4 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by ring1
  · have h2 : (m + 2) % 2 ≠ 0 := by omega
    rw [centralMoment, if_neg h2, centralMoment, if_neg he]; ring1

private noncomputable def compFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α => ∑ i, α i = N

private lemma mem_compFinset {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ compFinset d N ↔ ∑ i, α i = N := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hs i
  have : α i ≤ N := by
    rw [← hs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma compFinset_split (d N : ℕ) (F : (Fin (d + 1) → ℕ) → ℚ) :
    (∑ i ∈ Finset.range (N + 1), ∑ γ0 ∈ compFinset d i, F (Fin.snoc γ0 (N - i))) =
      ∑ γ ∈ compFinset (d + 1) N, F γ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => Fin.snoc x.2 (N - x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rcases Finset.mem_sigma.1 hx with ⟨hi, hγ⟩
    have hiN : x.1 ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hs : ∑ r, x.2 r = x.1 := mem_compFinset.1 hγ
    refine mem_compFinset.2 ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]; omega
  · intro x1 hx1 x2 hx2 heq
    have hγ : x1.2 = x2.2 := funext fun r => by
      simpa only [Fin.snoc_castSucc] using congrFun heq r.castSucc
    have hs1 : ∑ r, x1.2 r = x1.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx1).2
    have hs2 : ∑ r, x2.2 r = x2.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx2).2
    exact Sigma.ext (hs1.symm.trans ((congrArg _ hγ).trans hs2)) (heq_of_eq hγ)
  · intro γ hγ
    have hs : ∑ r, γ r = N := mem_compFinset.1 hγ
    let γ0 : Fin d → ℕ := fun r => γ r.castSucc
    let i : ℕ := ∑ r, γ0 r
    rw [Fin.sum_univ_castSucc] at hs
    change i + γ (Fin.last d) = N at hs
    have hlast : γ (Fin.last d) = N - i := by omega
    have hi1 : i < N + 1 := by omega
    refine ⟨⟨i, γ0⟩, Finset.mem_sigma.2
      ⟨Finset.mem_range.2 hi1, mem_compFinset.2 rfl⟩, ?_⟩
    ext r
    refine Fin.lastCases ?_ (fun r0 => by simp only [Fin.snoc_castSucc, γ0]) r
    simp only [Fin.snoc_last, hlast]

private lemma bivPow_uFactor (d a b : ℕ) :
    bivPow uFactor d a b =
      ((-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))) *
        ∑ α ∈ compFinset d a, ∑ β ∈ compFinset d b,
          (((Nat.factorial a : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial b : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i, centralMoment (α i + 2 * β i) := by
  induction d generalizing a b with
  | zero =>
    simp only [bivPow]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hc0 : compFinset 0 0 = {fun i => Fin.elim0 i} := by
        ext α; simp only [Subsingleton.elim α (fun i => Fin.elim0 i), mem_compFinset,
          Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton]
      simp only [and_self, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, ne_eq,
        one_ne_zero, not_false_eq_true, div_self, hc0, Finset.univ_eq_empty, Finset.prod_empty,
        Finset.sum_const, Finset.card_singleton, one_smul]
    · rw [if_neg hab]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
        have hcb : compFinset 0 b = ∅ := by
          ext β; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm hb,
            Finset.notMem_empty]
        simp only [hcb, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
      · have hca : compFinset 0 a = ∅ := by
          ext α; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm ha,
            Finset.notMem_empty]
        simp only [hca, Finset.sum_empty, mul_zero]
  | succ d ih =>
    simp only [bivPow, bivMul]
    let K : ℚ := (-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))
    let term (i j : ℕ) (α0 β0 : Fin d → ℕ) : ℚ :=
      (((Nat.factorial a : ℚ) /
          ((∏ r, (Nat.factorial (α0 r) : ℚ)) * (Nat.factorial (a - i) : ℚ))) *
        ((Nat.factorial b : ℚ) /
          ((∏ r, (Nat.factorial (β0 r) : ℚ)) * (Nat.factorial (b - j) : ℚ)))) *
        ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
          centralMoment (a - i + 2 * (b - j)))
    have hterm : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
        bivPow uFactor d i j * uFactor (a - i) (b - j) =
          K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
      intro i hi j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ih i j, uFactor]
      set Sij : ℚ := ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j,
        (((Nat.factorial i : ℚ) / ∏ r, (Nat.factorial (α0 r) : ℚ)) *
          ((Nat.factorial j : ℚ) / ∏ r, (Nat.factorial (β0 r) : ℚ))) *
          ∏ r, centralMoment (α0 r + 2 * β0 r)
      have hpow1 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) = (-1 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hpow2 : (2 : ℚ) ^ j * (2 : ℚ) ^ (b - j) = (2 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfa : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfai : (Nat.factorial (a - i) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfbj : (Nat.factorial (b - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num1)
      have h2bj : (2 : ℚ) ^ (b - j) ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hsc : ((-1 : ℚ) ^ j / ((2 : ℚ) ^ j * (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)) *
            Sij) *
          ((-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) /
            ((Nat.factorial (a - i) : ℚ) * (Nat.factorial (b - j) : ℚ) * (2 : ℚ) ^ (b - j))) =
          K * ((((Nat.factorial a : ℚ) /
                ((Nat.factorial i : ℚ) * (Nat.factorial (a - i) : ℚ))) *
              ((Nat.factorial b : ℚ) /
                ((Nat.factorial j : ℚ) * (Nat.factorial (b - j) : ℚ))) *
              centralMoment (a - i + 2 * (b - j))) * Sij) := by
        simp only [K]
        simp only [div_eq_mul_inv, mul_inv]
        trans (((Nat.factorial a : ℚ))⁻¹ * (Nat.factorial a : ℚ)) *
            (((Nat.factorial b : ℚ))⁻¹ * (Nat.factorial b : ℚ)) *
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) * Sij *
              ((2 : ℚ) ^ j)⁻¹ * ((2 : ℚ) ^ (b - j))⁻¹ *
              ((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹ * ((Nat.factorial (b - j) : ℚ))⁻¹)
        · rw [inv_mul_cancel₀ hfa, inv_mul_cancel₀ hfb]; ring1
        · have hi2 : (2 : ℚ)⁻¹ ^ b = (2 : ℚ)⁻¹ ^ j * (2 : ℚ)⁻¹ ^ (b - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjb]
          simp only [inv_pow] at hi2 ⊢; rw [← hpow1, hi2]; ring1
      rw [hsc]
      congr 1
      simp only [Sij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α0 _ => Finset.sum_congr rfl fun β0 _ => ?_
      simp only [term, div_eq_mul_inv, mul_inv]
      have ei := inv_mul_cancel₀ hfi
      have ej := inv_mul_cancel₀ hfj
      calc ((Nat.factorial a : ℚ) * (((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial (a - i) : ℚ))⁻¹) *
            ((Nat.factorial b : ℚ) * (((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (b - j) : ℚ))⁻¹)) *
            centralMoment (a - i + 2 * (b - j))) *
            (((Nat.factorial i : ℚ) * (∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial j : ℚ) * (∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹)) *
              ∏ r, centralMoment (α0 r + 2 * β0 r))
          = (((Nat.factorial i : ℚ))⁻¹ * (Nat.factorial i : ℚ)) *
            (((Nat.factorial j : ℚ))⁻¹ * (Nat.factorial j : ℚ)) *
            (((Nat.factorial a : ℚ) * (((∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹)) *
              ((Nat.factorial b : ℚ) * (((∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹ *
                ((Nat.factorial (b - j) : ℚ))⁻¹)))) *
              ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
                centralMoment (a - i + 2 * (b - j)))) := by ring1
        _ = _ := by rw [ei, ej]; ring1
    calc ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            bivPow uFactor d i j * uFactor (a - i) (b - j)
        = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = K * ∑ i ∈ Finset.range (a + 1), ∑ α0 ∈ compFinset d i,
            ∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
          simp_rw [← Finset.mul_sum]
          exact congrArg (K * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      _ = _ := by
          refine congrArg (K * ·) ?_
          have hin : ∀ (i : ℕ) (α0 : Fin d → ℕ),
              (∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0) =
                ∑ β ∈ compFinset (d + 1) b,
                  (((Nat.factorial a : ℚ) /
                      ∏ r : Fin (d + 1),
                        (Nat.factorial (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r) : ℚ)) *
                    ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                    ∏ r : Fin (d + 1),
                      centralMoment (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r + 2 * β r) := by
            intro i α0
            rw [← compFinset_split d b]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β0 _ => ?_
            simp only [term, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hin]
          exact compFinset_split d a fun (α : Fin (d + 1) → ℕ) =>
            ∑ β ∈ compFinset (d + 1) b,
              (((Nat.factorial a : ℚ) / ∏ r, (Nat.factorial (α r) : ℚ)) *
                ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                ∏ r, centralMoment (α r + 2 * β r)

private lemma multinomial_card_aux (d m : ℕ) (α : Fin d → ℕ) (hαm : ∑ i : Fin d, α i = m) :
    ((Finset.univ.filter fun f : Fin m → Fin d =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card *
      ∏ i : Fin d, Nat.factorial (α i)) = Nat.factorial m := by
  induction d generalizing m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hαm
    cases hαm
    have hcard1 : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
        (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card = 1 := by
      have : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
          (fun i => (Finset.univ.filter fun t => f t = i).card) = α) = Finset.univ := by
        ext f; simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
          Subsingleton.elim _ α, Finset.filter_true, Finset.univ_unique, Finset.mem_singleton]
      rw [this]; simp only [Finset.univ_unique, Finset.card_singleton]
    rw [hcard1]; simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero]
  | succ d ih =>
    let α0 : Fin d → ℕ := fun i => α i.castSucc
    let k : ℕ := α (Fin.last d)
    let m0 : ℕ := ∑ i : Fin d, α0 i
    have hmk : m0 + k = m := by rw [Fin.sum_univ_castSucc] at hαm; exact hαm
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    have hsub : m - k = m0 := by omega
    rw [hsub] at hchoose
    let G0 := Finset.univ.filter fun g : Fin m0 → Fin d =>
      (fun i => (Finset.univ.filter fun t => g t = i).card) = α0
    let F1 := Finset.univ.filter fun f : Fin m → Fin (d + 1) =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α
    have hbij : F1.card = ((Finset.univ : Finset (Fin m)).powersetCard k).card * G0.card := by
      rw [← Finset.card_product]
      have hcomp : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Fintype.card {t : Fin m // t ∉ T} = m0 := by
        intro T hT
        have hc : T.card = k := (Finset.mem_powersetCard.1 hT).2
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hc]; omega
      let eT : ∀ T : Finset (Fin m), T ∈ (Finset.univ : Finset (Fin m)).powersetCard k →
          ({t : Fin m // t ∉ T} ≃ Fin m0) :=
        fun T hT => Fintype.equivFinOfCardEq (hcomp T hT)
      symm
      refine Finset.card_bij
        (fun (p : Finset (Fin m) × (Fin m0 → Fin d)) hp =>
          fun t => if ht : t ∈ p.1 then Fin.last d
            else (p.2 (eT p.1 (Finset.mem_product.1 hp).1 ⟨t, ht⟩)).castSucc)
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hT, hg⟩
        have hTc : p.1.card = k := (Finset.mem_powersetCard.1 hT).2
        have hgα := (Finset.mem_filter.1 hg).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have heqT : (Finset.univ.filter fun t : Fin m =>
              (if ht : t ∈ p.1 then Fin.last d
                else (p.2 (eT p.1 hT ⟨t, ht⟩)).castSucc) = Fin.last d) = p.1 := by
            ext t
            by_cases ht : t ∈ p.1
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
          rw [heqT, hTc]
        · change _ = α0 i0; rw [← congrFun hgα i0]
          refine Finset.card_bij
            (fun (t : Fin m) ht =>
              eT p.1 hT ⟨t, fun hmem => by
                have h := (Finset.mem_filter.1 ht).2
                simp only [dif_pos hmem] at h
                exact Fin.castSucc_ne_last i0 h.symm⟩)
            ?_ (fun t1 _ t2 _ he => congrArg Subtype.val ((eT p.1 hT).injective he)) ?_
          · intro t ht
            have h := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ p.1 := fun hmem => by
              simp only [dif_pos hmem] at h
              exact Fin.castSucc_ne_last i0 h.symm
            simp only [dif_neg hnot, Fin.castSucc_inj] at h
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          · intro u hu
            let tv := (eT p.1 hT).symm u
            refine ⟨tv.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              (eT p.1 hT).apply_symm_apply u⟩
            simp only [dif_neg tv.2, Fin.castSucc_inj, Subtype.coe_eta, tv,
              Equiv.apply_symm_apply]
            exact (Finset.mem_filter.1 hu).2
      · intro p1 hp1 p2 _ heq
        rcases p1 with ⟨T1, g1⟩
        rcases p2 with ⟨T2, g2⟩
        have hT1 := (Finset.mem_product.1 hp1).1
        have hTeq : T1 = T2 := by
          ext t
          have ht := congrFun heq t
          by_cases h1 : t ∈ T1 <;> by_cases h2 : t ∈ T2
          · simp only [h1, h2]
          · simp only [dif_pos h1, dif_neg h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht.symm)
          · simp only [dif_neg h1, dif_pos h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht)
          · simp only [h1, h2]
        cases hTeq
        refine Prod.ext rfl (funext fun u => ?_)
        let tv := (eT T1 hT1).symm u
        have ht := congrFun heq tv.1
        simp only [dif_neg tv.2, Fin.castSucc_inj] at ht
        have hev : eT T1 hT1 tv = u := (eT T1 hT1).apply_symm_apply u
        rwa [hev] at ht
      · intro f hf
        have hfα := (Finset.mem_filter.1 hf).2
        let T : Finset (Fin m) := Finset.univ.filter fun t => f t = Fin.last d
        have hT : T ∈ (Finset.univ : Finset (Fin m)).powersetCard k :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, congrFun hfα (Fin.last d)⟩
        let g : Fin m0 → Fin d := fun u =>
          let tv := (eT T hT).symm u
          (f tv.1).castPred (by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, T] using tv.2)
        have hg : g ∈ G0 := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i0 => ?_⟩
          have hfi0 : (Finset.univ.filter fun t : Fin m => f t = i0.castSucc).card =
              α0 i0 := congrFun hfα i0.castSucc
          rw [← hfi0]
          refine Finset.card_bij (fun u _ => ((eT T hT).symm u).1) ?_
            (fun u1 _ u2 _ h => (eT T hT).symm.injective (Subtype.ext h)) ?_
          · intro u hu
            have hgu : g u = i0 := (Finset.mem_filter.1 hu).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hgu]; exact Fin.castSucc_castPred (f ((eT T hT).symm u).1)
              (fun h => ((eT T hT).symm u).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          · intro t ht
            have hft : f t = i0.castSucc := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ T := by simp only [Finset.mem_filter, Finset.mem_univ, hft,
              Fin.castSucc_ne_last, and_false, not_false_eq_true, T]
            refine ⟨eT T hT ⟨t, hnot⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              by simp only [Equiv.symm_apply_apply]⟩
            apply Fin.castSucc_injective d
            simp only [g, Equiv.symm_apply_apply, Fin.castSucc_castPred, hft]
        refine ⟨(T, g), Finset.mem_product.2 ⟨hT, hg⟩, funext fun t => ?_⟩
        by_cases ht : t ∈ T
        · simp only [dif_pos ht]; exact ((Finset.mem_filter.1 ht).2).symm
        · simp only [dif_neg ht, g, Equiv.symm_apply_apply, Fin.castSucc_castPred]
    change F1.card * ∏ i : Fin (d + 1), Nat.factorial (α i) = Nat.factorial m
    rw [hbij, Finset.card_powersetCard, Finset.card_fin, Fin.prod_univ_castSucc]
    have hih : G0.card * ∏ i : Fin d, Nat.factorial (α0 i) = Nat.factorial m0 := ih m0 α0 rfl
    calc Nat.choose m k * G0.card *
          ((∏ i : Fin d, Nat.factorial (α0 i)) * Nat.factorial k)
        = Nat.choose m k * Nat.factorial k *
            (G0.card * ∏ i : Fin d, Nat.factorial (α0 i)) := by ring1
      _ = Nat.choose m k * Nat.factorial k * Nat.factorial m0 := by rw [hih]
      _ = Nat.choose m k * Nat.factorial m0 * Nat.factorial k := by ring1
      _ = Nat.factorial m := by rw [← hchoose]; ring1

private lemma multinomial_sum_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : Fin d → R) :
    (∑ i : Fin d, x i) ^ m =
      ∑ α ∈ compFinset d m,
        algebraMap ℚ R ((Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
          ∏ i, x i ^ α i := by
  rw [Fintype.sum_pow]
  let deg (f : Fin m → Fin d) (i : Fin d) : ℕ := (Finset.univ.filter fun t => f t = i).card
  have hprod : ∀ f : Fin m → Fin d, ∏ t : Fin m, x (f t) = ∏ i : Fin d, x i ^ deg f i := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ t ∈ Finset.univ.filter (fun t : Fin m => f t = i), x (f t) = x i :=
      fun t ht => congrArg x (Finset.mem_filter.1 ht).2
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have hdeg_sum : ∀ f : Fin m → Fin d, deg f ∈ compFinset d m := fun f =>
    mem_compFinset.2 <| by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, deg] using this.symm
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := compFinset d m) (fun f _ => hdeg_sum f)]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin d => deg f = α),
      (∏ i : Fin d, x i ^ deg f i) = ∏ i : Fin d, x i ^ α i :=
    fun f hf => by rw [(Finset.mem_filter.1 hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hq : (((Finset.univ.filter fun f : Fin m → Fin d => deg f = α).card : ℕ) : ℚ) =
      (Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ) := by
    have hne : (∏ i : Fin d, (Nat.factorial (α i) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne]
    exact_mod_cast multinomial_card_aux d m α (mem_compFinset.1 hα)
  rw [← hq, map_natCast]

private lemma pair_quad_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : Fin d → R) :
    (∑ p : CoordinatePairD d, x p.1.1 * x p.1.2) =
      algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
  have hsq : (∑ i : Fin d, x i) ^ 2 =
      (∑ i : Fin d, x i ^ 2) + 2 * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    let sDiag : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
    let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
    let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj1 : Disjoint sDiag sLt :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => (ne_of_lt h2) h1
    have hdisj2 : Disjoint (sDiag ∪ sLt) sGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hgt : p.2 < p.1 := (Finset.mem_filter.1 hp2).2
      rcases Finset.mem_union.1 hp1 with hd | hl
      · exact (ne_of_lt hgt) (Finset.mem_filter.1 hd).2.symm
      · exact lt_asymm (Finset.mem_filter.1 hl).2 hgt
    have hcov : (Finset.univ : Finset (Fin d × Fin d)) = (sDiag ∪ sLt) ∪ sGt := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        sDiag, sLt, sGt]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    change ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), x p.1 * x p.2 = _
    rw [hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hD : ∑ p ∈ sDiag, x p.1 * x p.2 = ∑ i : Fin d, x i ^ 2 := by
      symm
      exact Finset.sum_bij (fun (i : Fin d) _ => (i, i))
        (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h)
        (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.1 hp).2⟩)
        (fun i _ => sq (x i))
    have hL : ∑ p ∈ sLt, x p.1 * x p.2 = ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
      symm
      exact Finset.sum_bij (fun (p : CoordinatePairD d) _ => p.1)
        (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hG : ∑ p ∈ sGt, x p.1 * x p.2 = ∑ p ∈ sLt, x p.1 * x p.2 :=
      Finset.sum_bij (fun (p : Fin d × Fin d) _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩)
        (fun p _ => mul_comm (x p.1) (x p.2))
    rw [hD, hG, hL, add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring1
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    have ht : (2 : R) = algebraMap ℚ R 2 := by rw [map_ofNat]
    rw [ht, ← map_mul]; norm_num1; exact map_one _
  calc ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2
      = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
          rw [h2, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
          rw [hsq, mul_assoc]; congr 1; ring1

/-- Formal Hubbard-Stratonovich representation of the `d`-dimensional f.c.c. excursion EGF:
for every `d` and `n`, `a_d(n) / n! = E_t[u(y, t)^d]_n`. -/
private theorem hubbard_stratonovich_egf (d n : ℕ) :
    (excursions d n : ℚ) / (Nat.factorial n : ℚ) =
      gaussExpect (bivPow uFactor d) n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hq : (excursions d 0 : ℚ) = 1 := by
      rw [excursions_eq_pair_moment_sum]
      have hpi : ∀ (p : Fin 0 → CoordinatePairD d) (i : Fin d), pairIncidence d 0 p i = 0 :=
        fun _ _ => by simp only [pairIncidence, Finset.univ_eq_empty, Finset.filter_empty,
          Finset.card_empty]
      simp only [Finset.univ_unique, centralMoment, hpi, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
        Nat.choose_self, Nat.cast_one, Finset.prod_const_one, Finset.sum_const,
        Finset.card_singleton, one_smul]
    have hbp : ∀ d0 : ℕ, bivPow uFactor d0 0 0 = 1 := by
      intro d0; induction d0 with
      | zero => simp only [bivPow, and_self, ↓reduceIte]
      | succ d0 ih =>
        rw [bivPow, bivMul]; simp only [zero_add, Finset.range_one, uFactor, zero_tsub, pow_zero,
          centralMoment, mul_zero, add_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
          Nat.choose_self, Nat.cast_one, mul_one, Nat.factorial_zero, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, Finset.sum_singleton, ih]
    rw [hq]; simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self, gaussExpect, zero_add, Finset.range_one, zero_tsub, Finset.sum_singleton,
      gaussMoment, mul_zero, hbp d, mul_one]
  let B : ℕ := 4 * n + 1
  let wt (i : Fin d) : ℕ := B ^ i.val
  let sP (i : Fin d) : Polynomial ℚ := Polynomial.X ^ (2 * wt i) + 1
  have hwt_sum : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 4 * n) →
      ∑ i : Fin d, γ i * wt i = ∑ i : Fin d, 2 * n * wt i → ∀ i, γ i = 2 * n := by
    intro γ hγ hsum
    have hgen : ∀ (r : ℕ) (α β : Fin r → ℕ),
        (∀ i, α i < B) → (∀ i, β i < B) →
        ∑ i : Fin r, α i * B ^ i.val = ∑ i : Fin r, β i * B ^ i.val → α = β := by
      intro r
      induction r with
      | zero => intro α β _ _ _; ext i; exact Fin.elim0 i
      | succ r ih =>
        intro α β hα hβ hs
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hs
        simp_rw [← mul_assoc, mul_comm _ B, mul_assoc, ← Finset.mul_sum] at hs
        have h0 : α 0 = β 0 := by
          have ha := hα 0; have hb := hβ 0
          have hm := congrArg (· % B) hs
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
          exact hm
        have hrest : ∑ x : Fin r, α x.succ * B ^ x.val =
            ∑ x : Fin r, β x.succ * B ^ x.val :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (by omega)
        have htl := ih (fun x => α x.succ) (fun x => β x.succ)
          (fun x => hα x.succ) (fun x => hβ x.succ) hrest
        exact funext fun i => Fin.cases h0 (fun x => congrFun htl x) i
    exact fun i => congrFun (hgen d γ (fun _ => 2 * n)
      (fun j => by have := hγ j; omega) (fun _ => by omega) hsum) i
  have h1d_poly : ∀ (w m : ℕ),
      (Polynomial.X ^ (2 * w) + (1 : Polynomial ℚ)) ^ m =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (Nat.choose m r : ℚ) * Polynomial.X ^ (2 * r * w) := by
    intro w m
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ _) _, map_natCast]
    congr 2; ring1
  let W : ℕ := ∑ i : Fin d, 2 * n * wt i
  have hprod_coeff : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 2 * n) →
      (∏ i : Fin d, (sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i))).coeff W =
        ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγ
    have hfac : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r ∈ Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r : ℚ) *
              Polynomial.X ^ ((2 * r + (2 * n - γ i)) * wt i) := by
      intro i
      rw [h1d_poly (wt i) (γ i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring1
    have hfac' : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r : Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r.1 : ℚ) *
              Polynomial.X ^ ((2 * r.1 + (2 * n - γ i)) * wt i) :=
      fun i => (hfac i).trans (Finset.sum_attach _ _).symm
    simp_rw [hfac']; rw [Fintype.prod_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ r : ∀ i : Fin d, Finset.range (γ i + 1),
        (∏ i : Fin d, Polynomial.C (Nat.choose (γ i) (r i).1 : ℚ) *
            Polynomial.X ^ ((2 * (r i).1 + (2 * n - γ i)) * wt i)).coeff W =
        if ∀ i : Fin d, 2 * (r i).1 = γ i then
          ∏ i : Fin d, (Nat.choose (γ i) (r i).1 : ℚ)
        else 0 := by
      intro r
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hall : ∀ i : Fin d, 2 * (r i).1 = γ i
      · have hse : W = ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i :=
          Finset.sum_congr rfl fun i _ => by
            have := hall i; have := hγ i; congr 1; omega
        rw [if_pos hall, if_pos hse, mul_one]
      · rw [if_neg hall]
        have hne : W ≠ ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i := by
          intro heq; apply hall
          have h2eq := hwt_sum (fun i => 2 * (r i).1 + (2 * n - γ i)) (fun i => by
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 (r i).2)
            have := hγ i; omega) heq.symm
          intro i; have := h2eq i; have := hγ i; omega
        rw [if_neg hne, mul_zero]
    by_cases heven : ∀ i : Fin d, γ i % 2 = 0
    · let r0 : ∀ i : Fin d, Finset.range (γ i + 1) := fun i =>
        ⟨γ i / 2, Finset.mem_range.2 (by omega)⟩
      rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_univ _)]
      · rw [hterm r0, if_pos (fun i => show 2 * (γ i / 2) = γ i by have := heven i; omega)]
        exact Finset.prod_congr rfl fun i _ => by simp only [centralMoment, heven i, ↓reduceIte, r0]
      · intro r _ hr
        rw [hterm r, if_neg]
        intro hall; apply hr; ext i
        change (r i).1 = γ i / 2; have := hall i; omega
    · push Not at heven
      rcases heven with ⟨i0, hi0⟩
      rw [Finset.sum_eq_zero, Finset.prod_eq_zero (Finset.mem_univ i0)]
      · simp only [centralMoment, hi0, ↓reduceIte]
      · intro r _; rw [hterm r, if_neg]; intro hall; have := hall i0; omega
  have hwtW : ∀ i : Fin d, wt i ≤ W := fun i =>
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * n))
      (Finset.single_le_sum (f := fun j : Fin d => 2 * n * wt j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let xP (i : Fin d) : Polynomial ℚ := sP i * Polynomial.X ^ (W - wt i)
  have hx_mom : ∀ γ : Fin d → ℕ, ∑ i, γ i = 2 * n →
      (∏ i : Fin d, xP i ^ γ i).coeff (2 * n * W) = ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγs
    have hγ : ∀ i, γ i ≤ 2 * n := fun i => by
      rw [← hγs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hEW : ∑ i, γ i * wt i ≤ W :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hγ i)
    have hL : (∏ i : Fin d, sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i)) =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (W - ∑ i : Fin d, γ i * wt i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hss : ∑ i : Fin d, (2 * n - γ i) * wt i + ∑ i : Fin d, γ i * wt i = W := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, Nat.sub_add_cancel (hγ i)]
      omega
    have hm2 : (∏ i : Fin d, sP i ^ γ i).coeff (∑ i, γ i * wt i) =
        ∏ i : Fin d, centralMoment (γ i) := by
      have hc := hprod_coeff γ hγ
      rw [hL, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hEW] at hc
      exact hc
    have hrew : ∏ i : Fin d, xP i ^ γ i =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (2 * n * W - ∑ i, γ i * wt i) := by
      simp_rw [xP, mul_pow]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hadd : ∑ i : Fin d, (W - wt i) * γ i + ∑ i : Fin d, γ i * wt i = 2 * n * W := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin d, ((W - wt i) * γ i + γ i * wt i)
            = ∑ i : Fin d, γ i * W := Finset.sum_congr rfl fun i _ => by
                rw [mul_comm (W - wt i), ← mul_add, Nat.sub_add_cancel (hwtW i)]
          _ = (∑ i : Fin d, γ i) * W := (Finset.sum_mul _ _ _).symm
          _ = 2 * n * W := by rw [hγs]
      omega
    have hEW2 : ∑ i, γ i * wt i ≤ 2 * n * W :=
      le_trans hEW (Nat.le_mul_of_pos_left W (by omega : 0 < 2 * n))
    rw [hrew, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self hEW2, hm2]
  have hL_eq : ((∑ p : CoordinatePairD d, xP p.1.1 * xP p.1.2) ^ n).coeff (2 * n * W) =
      (excursions d n : ℚ) := by
    rw [Fintype.sum_pow, Polynomial.finsetSum_coeff, excursions_eq_pair_moment_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hprod_p : (∏ t : Fin n, xP (p t).1.1 * xP (p t).1.2) =
        ∏ i : Fin d, xP i ^ pairIncidence d n p i := by
      have hstep : ∀ t : Fin n, xP (p t).1.1 * xP (p t).1.2 =
          ∏ i : Fin d, (if i = (p t).1.1 ∨ i = (p t).1.2 then xP i else 1) := by
        intro t
        have hne : (p t).1.1 ≠ (p t).1.2 := ne_of_lt (p t).2
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← Finset.prod_filter, hpair, Finset.prod_pair hne]
      simp_rw [hstep]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]; rfl
    have hinc_sum : ∑ i : Fin d, pairIncidence d n p i = 2 * n := by
      simp only [pairIncidence]
      have hswap : (∑ i : Fin d,
          (Finset.univ.filter fun t : Fin n => i = (p t).1.1 ∨ i = (p t).1.2).card) =
          ∑ t : Fin n,
            (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      have h2 : ∀ t : Fin n,
          (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card = 2 := by
        intro t
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hpair, Finset.card_pair (ne_of_lt (p t).2)]
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hprod_p, hx_mom _ hinc_sum]
  have hR_eq : ((algebraMap ℚ (Polynomial ℚ) (1 / 2 : ℚ) *
      ((∑ i : Fin d, xP i) ^ 2 - ∑ i : Fin d, xP i ^ 2)) ^ n).coeff (2 * n * W) =
      (Nat.factorial n : ℚ) * gaussExpect (bivPow uFactor d) n := by
    rw [mul_pow, ← map_pow, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff, gaussExpect]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hterm_c : (((∑ i : Fin d, xP i) ^ 2) ^ k *
        (-(∑ i : Fin d, xP i ^ 2)) ^ (n - k) * (Nat.choose n k : Polynomial ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) *
          ((∑ i : Fin d, xP i) ^ (2 * k) * (∑ i : Fin d, xP i ^ 2) ^ (n - k)) := by
      rw [← pow_mul, neg_pow, map_mul, map_natCast,
        show Polynomial.C ((-1 : ℚ) ^ (n - k)) =
          (-1 : Polynomial ℚ) ^ (n - k) by simp only [map_pow, map_neg, map_one]]
      ring1
    rw [hterm_c, Polynomial.coeff_C_mul, multinomial_sum_ring d (2 * k) xP,
      multinomial_sum_ring d (n - k) (fun i => xP i ^ 2), Finset.sum_mul]
    simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq,
      mul_mul_mul_comm (Polynomial.C _) _ (Polynomial.C _) _, ← map_mul,
      Polynomial.coeff_C_mul, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    have hsum_ab :
        (∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            (∏ i : Fin d, xP i ^ (α i + 2 * β i)).coeff (2 * n * W)) =
        ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i : Fin d, centralMoment (α i + 2 * β i) :=
      Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => by
        rw [hx_mom]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          mem_compFinset.1 hα, mem_compFinset.1 hβ]; omega
    rw [hsum_ab, bivPow_uFactor d (2 * k) (n - k)]
    set S : ℚ := ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
      (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
        ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
        ∏ i : Fin d, centralMoment (α i + 2 * β i)
    have hch : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hgm := gaussMoment_formula k
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2n : (1 / 2 : ℚ) ^ n = ((2 : ℚ) ^ k * (2 : ℚ) ^ (n - k))⁻¹ := by
      rw [one_div, inv_pow, ← pow_add, Nat.add_sub_of_le hkn]
    have h1 : (1 / 2 : ℚ) ^ n * (((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) * S) =
        (Nat.factorial n : ℚ) * (gaussMoment k *
          ((-1 : ℚ) ^ (n - k) /
            ((2 : ℚ) ^ (n - k) * (Nat.factorial (2 * k) : ℚ) *
              (Nat.factorial (n - k) : ℚ)) * S)) := by
      have hgm0 : gaussMoment k ≠ 0 := fun h =>
        hf2k (by rw [h, zero_mul, zero_mul] at hgm; exact hgm.symm)
      rw [h2n, ← hch, ← hgm]; simp only [div_eq_mul_inv, mul_inv]
      have e1 := inv_mul_cancel₀ h2k; have e2 := inv_mul_cancel₀ hfk
      have e3 := inv_mul_cancel₀ hfnk; have e4 := inv_mul_cancel₀ hgm0
      calc (((2 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ (n - k))⁻¹) *
            ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S)
          = (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) *
            (gaussMoment k * ((-1 : ℚ) ^ (n - k) *
              (((Nat.factorial (n - k) : ℚ))⁻¹ *
                (((gaussMoment k)⁻¹ * (((Nat.factorial k : ℚ))⁻¹ * ((2 : ℚ) ^ k)⁻¹)) *
                  ((2 : ℚ) ^ (n - k))⁻¹)) * S)) +
            (((2 : ℚ) ^ (n - k))⁻¹ * (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S) *
              (((2 : ℚ) ^ k)⁻¹ * (1 - (((Nat.factorial k : ℚ))⁻¹ * (Nat.factorial k : ℚ)) *
                (((Nat.factorial (n - k) : ℚ))⁻¹ * (Nat.factorial (n - k) : ℚ)) *
                ((gaussMoment k)⁻¹ * gaussMoment k))) := by ring1
        _ = _ := by rw [e2, e3, e4]; ring1
    exact h1
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_eq_iff hfn, mul_comm, ← hL_eq, ← hR_eq, pair_quad_ring d xP]

/-- Closed `y`-differential system and backward-heat annihilation of `(u, v, w)` in `ℚ[[y, t]]`. -/
private theorem factor_differential_closure :
    bivDerivY uFactor = vFactor ∧
    (∀ a b, bivDerivY vFactor a b = wFactor a b + 4 * uFactor a b) ∧
    (∀ a b, bivMulT (bivDerivY wFactor) a b = bivMulY wFactor a b + vFactor a b) ∧
    (∀ a b, bivHeat uFactor a b = 0) ∧
    (∀ a b, bivHeat vFactor a b = 0) ∧
    (∀ a b, bivHeat wFactor a b = 0) := by
  have hheat_u : ∀ a b, bivHeat uFactor a b = 0 := by
    intro a b
    simp only [bivHeat, bivDerivT, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 2) : ℚ) =
        ((a + 2 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring1
    have hfb : (Nat.factorial (b + 1) : ℚ) = ((b + 1 : ℕ) : ℚ) * (Nat.factorial b : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hidx : a + 2 * (b + 1) = a + 2 + 2 * b := by omega
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have ha2 : ((a + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hidx, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]
    simp only [div_eq_mul_inv, mul_inv]
    have ea1 := inv_mul_cancel₀ ha1; have ea2 := inv_mul_cancel₀ ha2
    have eb1 := inv_mul_cancel₀ hb1; norm_num1
    trans ((((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ) -
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) * (((a + 2 : ℕ) : ℚ)⁻¹ * ((a + 2 : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ b * (-1) * centralMoment (a + 2 + 2 * b) *
          ((2 : ℚ) ^ b)⁻¹ * ((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹ * (1 / 2)))
    · ring1
    · rw [ea1, ea2, eb1]; ring1
  have hheat_dy : ∀ f : BivSeries, (∀ a b, bivHeat f a b = 0) →
      ∀ a b, bivHeat (bivDerivY f) a b = 0 := by
    intro f hf a b
    have h := hf (a + 1) b
    simp only [bivHeat, bivDerivT, bivDerivY] at h ⊢
    calc ((b + 1 : ℕ) : ℚ) * (((a + 1 : ℕ) : ℚ) * f (a + 1) (b + 1)) +
          1 / 2 * (((a + 1 : ℕ) : ℚ) * (((a + 1 + 1 : ℕ) : ℚ) *
            (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b)))
        = ((a + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ) * f (a + 1) (b + 1) +
            1 / 2 * (((a + 1 + 1 : ℕ) : ℚ) *
              (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b))) := by ring1
      _ = 0 := by rw [h, mul_zero]
  have hheat_v : ∀ a b, bivHeat vFactor a b = 0 := hheat_dy uFactor hheat_u
  have hheat_w : ∀ a b, bivHeat wFactor a b = 0 := by
    intro a b
    have h1 := hheat_dy vFactor hheat_v a b
    have h2 := hheat_u a b
    simp only [bivHeat, bivDerivT, bivDerivY, wFactor] at h1 h2 ⊢
    have hlin : ∀ p q r s : ℚ, p + q = 0 → r + s = 0 →
        (p - 4 * r) + (q - 4 * s) = 0 := fun p q r s hp hr => by
      calc (p - 4 * r) + (q - 4 * s) = (p + q) - 4 * (r + s) := by ring1
        _ = 0 := by rw [hp, hr]; ring1
    convert hlin _ _ _ _ h1 h2 using 1; ring1
  have hvf : ∀ a b, vFactor a b =
      (-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [vFactor, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hfa, mul_div_assoc', div_eq_mul_inv, mul_inv, mul_inv]
    trans ((((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
        ((-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) *
          (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))))
    · ring1
    · rw [inv_mul_cancel₀ ha1, one_mul]; simp only [div_eq_mul_inv, mul_inv]; ring1
  have hwf : ∀ a b, wFactor a b =
      (-1 : ℚ) ^ b * (centralMoment (a + 2 + 2 * b) - 4 * centralMoment (a + 2 * b)) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [wFactor, bivDerivY]
    rw [hvf (a + 1) b, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have hidx : a + 1 + 1 + 2 * b = a + 2 + 2 * b := by omega
    rw [hidx, hfa]; simp only [div_eq_mul_inv, mul_inv]
    rw [show ((a + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((Nat.factorial a : ℚ))⁻¹ *
          ((Nat.factorial b : ℚ))⁻¹ * ((2 : ℚ) ^ b)⁻¹)) =
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
            (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))) by ring1,
      inv_mul_cancel₀ ha1, one_mul]; ring1
  refine ⟨rfl, fun a b => by simp only [wFactor, sub_add_cancel], ?_, hheat_u, hheat_v, hheat_w⟩
  intro a b
  have hcr_gen : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
        4 * ((m + 1 : ℕ) : ℚ) * centralMoment m = 0 :=
    fun m => sub_eq_zero.2 (centralMoment_rec m)
  cases b with
  | zero =>
    cases a with
    | zero => simp only [bivMulT, bivMulY, hvf, pow_zero, centralMoment, zero_add, mul_zero,
      add_zero, Nat.mod_succ, one_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
    | succ a' =>
      simp only [bivMulT, bivMulY, hwf, hvf, pow_zero, one_mul, mul_zero, add_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one]
      have hfa : (Nat.factorial (a' + 1) : ℚ) =
          ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hcr := hcr_gen a'
      have hidx : a' + 1 + 1 = a' + 2 := by omega
      rw [hidx, hfa]; symm
      apply mul_right_cancel₀ (mul_ne_zero ha1 hfa0)
      rw [zero_mul, add_mul, div_mul_cancel₀ _ (mul_ne_zero ha1 hfa0),
        div_mul_eq_mul_div, mul_div_assoc, mul_comm ((a' + 1 : ℕ) : ℚ),
        mul_div_cancel_left₀ _ hfa0]
      push_cast at hcr ⊢
      calc (centralMoment (a' + 2) - 4 * centralMoment a') * ((a' : ℚ) + 1) +
            centralMoment (a' + 2)
          = ((a' : ℚ) + 2) * centralMoment (a' + 2) -
              4 * ((a' : ℚ) + 1) * centralMoment a' := by ring1
        _ = 0 := hcr
  | succ b' =>
    let D : ℚ := (Nat.factorial a : ℚ) * (Nat.factorial (b' + 1) : ℚ) * (2 : ℚ) ^ (b' + 1)
    let m : ℕ := a + 1 + 2 * b'
    have hm2 : m + 2 = a + 1 + 2 * (b' + 1) := by omega
    have hL : bivMulT (bivDerivY wFactor) a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      simp only [bivMulT, bivDerivY, D]
      rw [hwf (a + 1) b']
      have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have hfb : (Nat.factorial (b' + 1) : ℚ) = ((b' + 1 : ℕ) : ℚ) * (Nat.factorial b' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hb1 : ((b' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb0 : (Nat.factorial b' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2b : (2 : ℚ) ^ b' ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hi1 : a + 1 + 2 + 2 * b' = m + 2 := by omega
      have hi2 : a + 1 + 2 * b' = m := rfl
      rw [hi1, hi2, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ), mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hfa0) hfb0) h2b)
          (mul_ne_zero (mul_ne_zero hfa0 (mul_ne_zero hb1 hfb0)) (mul_ne_zero h2b two_ne_zero))]
      ring1
    have hR1 : bivMulY wFactor a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (a : ℚ) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      cases a with
      | zero => simp only [bivMulY, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
      | succ a' =>
        simp only [bivMulY, D]
        rw [hwf a' (b' + 1)]
        have hfa : (Nat.factorial (a' + 1) : ℚ) =
            ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring1
        have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        have hi1 : a' + 2 + 2 * (b' + 1) = m + 2 := by omega
        have hi2 : a' + 2 * (b' + 1) = m := by omega
        rw [hi1, hi2, hfa]; simp only [div_eq_mul_inv, mul_inv]
        trans ((((a' + 1 : ℕ) : ℚ)⁻¹ * ((a' + 1 : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ (b' + 1) * (centralMoment (m + 2) - 4 * centralMoment m) *
              (((Nat.factorial a' : ℚ))⁻¹ * ((Nat.factorial (b' + 1) : ℚ))⁻¹ *
                ((2 : ℚ) ^ (b' + 1))⁻¹)))
        · rw [inv_mul_cancel₀ ha1, one_mul]
        · ring1
    have hR2 : vFactor a (b' + 1) = (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) / D := by
      rw [hvf a (b' + 1), ← hm2]
    rw [hL, hR1, hR2, ← add_div]
    refine congrArg (· / D) ?_
    have hcr := centralMoment_rec m
    have hm_cast : (m : ℚ) = (a : ℚ) + 1 + 2 * (b' : ℚ) := by push_cast [m]; ring1
    have hkey : (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) =
        (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2) := by
      apply eq_of_sub_eq_zero
      calc (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) -
            ((a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2))
          = -(((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
              4 * ((m + 1 : ℕ) : ℚ) * centralMoment m) := by push_cast; rw [hm_cast]; ring1
        _ = 0 := by rw [hcr]; ring1
    calc (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m)
        = (-1 : ℚ) ^ (b' + 1) * ((-2 * ((b' + 1 : ℕ) : ℚ)) *
            (centralMoment (m + 2) - 4 * centralMoment m)) := by ring1
      _ = (-1 : ℚ) ^ (b' + 1) * (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) +
            (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) := by rw [hkey]; ring1

/-- Formal Gaussian integration by parts `E_t[y f] = t E_t[f_y]` and formal Ito rule
`d/dt E_t[f] = E_t[f_t + (1/2) f_{yy}]` on `ℚ[[y, t]]`. -/
private theorem gaussExpect_ibp_and_ito (f : BivSeries) :
    gaussExpect (bivMulY f) 0 = 0 ∧
    (∀ n : ℕ, gaussExpect (bivMulY f) (n + 1) = gaussExpect (bivDerivY f) n) ∧
    (∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * gaussExpect f (n + 1) = gaussExpect (bivHeat f) n) := by
  refine ⟨by simp only [gaussExpect, zero_add, Finset.range_one, bivMulY, zero_tsub,
    Finset.sum_singleton, mul_zero], ?_, ?_⟩
  · intro n
    rw [gaussExpect, Finset.sum_range_succ']
    simp only [bivMulY, mul_zero, add_zero, gaussExpect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsub, hmul, gaussMoment]
    change (2 * (k : ℚ) + 1) * gaussMoment k * f (2 * k + 1) (n - k) = _
    rw [bivDerivY]; push_cast; ring1
  · intro n
    have hsplit : gaussExpect (bivHeat f) n =
        (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) +
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) := by
      simp only [gaussExpect, bivHeat, bivDerivT, bivDerivY]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hs : n - k + 1 = n + 1 - k := by omega
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [gaussMoment, h2k]
      have hf1 : f (2 * k) (n - k + 1) = f (2 * k) (n + 1 - k) := congrArg (f (2 * k)) hs
      rw [hf1]; push_cast; ring1
    rw [hsplit]
    have hshift : (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (k : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [hs]
    have hext : (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [sub_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hq : ((n - k + 1 : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show n - k + 1 + k = n + 1 by omega)
      rw [eq_sub_of_add_eq hq]
    rw [hshift, hext, ← Finset.sum_add_distrib, gaussExpect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring1

/-!
## Part II. All-dimension Birkhoff-Okubo differential system, matrix recurrence, and Fuchsian bound
-/
/-- Product-rule basis monomial `M_{d; a, b} = u^{d - a - b} v^a w^b` in `Q[[y, t]]`. -/
private noncomputable def boMonomial (d a b : ℕ) : BivSeries :=
  bivMul (bivMul (bivPow uFactor (d - a - b)) (bivPow vFactor a)) (bivPow wFactor b)
/-- Ordered list of Birkhoff-Okubo state pairs `(a, b)` for dimension `d`:
`(0, 0)` followed by all `(2 r, b)` with `b >= 1` and `2 r + b <= d`, ordered by `(b, 2 r)`. -/
private noncomputable def boStates (d : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: ((List.range d).flatMap fun b0 =>
    let b := b0 + 1
    (List.range ((d - b) / 2 + 1)).map fun r => (2 * r, b))
/-- Rank `m(d) = |B_d|` of the `d`-dimensional Birkhoff-Okubo differential system. -/
private noncomputable def boRank (d : ℕ) : ℕ := (boStates d).length
/-- Lookup of a pair `(a, b)` inside a state list, returning `none` if absent. -/
private noncomputable def boFindAux : List (ℕ × ℕ) → ℕ × ℕ → Option ℕ
  | [], _ => none
  | p :: ps, q =>
    if p.1 = q.1 ∧ p.2 = q.2 then some 0
    else Option.map Nat.succ (boFindAux ps q)
/-- Basis vector in `Fin (boRank d) -> Q` attached to state `(a, b)`, or `0` if absent. -/
private noncomputable def boBasisVec (d a b : ℕ) : Fin (boRank d) → ℚ :=
  match boFindAux (boStates d) (a, b) with
  | some k => fun j => if j.val = k then 1 else 0
  | none => fun _ => 0
/-- Linear pencil `c_0 + t c_1` of Birkhoff-Okubo state coordinates for dimension `d`. -/
private abbrev BoPencil (d : ℕ) := (Fin (boRank d) → ℚ) × (Fin (boRank d) → ℚ)
/-- Zero Birkhoff-Okubo pencil. -/
private noncomputable def boPZero (d : ℕ) : BoPencil d := (fun _ => 0, fun _ => 0)
/-- Sum of two Birkhoff-Okubo pencils. -/
private noncomputable def boPAdd (d : ℕ) (u v : BoPencil d) : BoPencil d :=
  (fun j => u.1 j + v.1 j, fun j => u.2 j + v.2 j)
/-- Rational scalar multiple of a Birkhoff-Okubo pencil. -/
private noncomputable def boPScale (d : ℕ) (s : ℚ) (u : BoPencil d) : BoPencil d :=
  (fun j => s * u.1 j, fun j => s * u.2 j)
/-- Degree-zero pencil attached to a single state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle0 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun j => s * boBasisVec d a b j, fun _ => 0)
/-- Degree-one pencil `t * (s * e_{a, b})` attached to state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle1 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun _ => 0, fun j => s * boBasisVec d a b j)
/-- Closed-form elimination of `E_t[M_{d; a, 0}]` (even `a <= d`) into the `Z_d` basis. -/
private noncomputable def boElimB0 (d a : ℕ) : Fin (boRank d) → ℚ :=
  if a = 0 then boBasisVec d 0 0
  else fun j =>
    -(((d - a : ℕ) : ℚ) * boBasisVec d a 1 j) -
      (((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 2 j) -
      (4 * ((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 1 j)
/-- Closed-form pencil representing `t E_t[M_{d; a, b}]` for even `a` and `a + b <= d`. -/
private noncomputable def boElimTM (d a b : ℕ) : BoPencil d :=
  if b = 0 then (fun _ => 0, boElimB0 d a) else boPSingle0 d a b 1
/-- Pole-free part `E_t[y M_{d; a, b}] - (b / (1 - b)) E_t[M_{d; a + 1, b - 1}]` for `b >= 2`. -/
private noncomputable def boElimYNoPole (d a b : ℕ) : Fin (boRank d) → ℚ :=
  let inv : ℚ := (1 - (b : ℚ))⁻¹
  fun j =>
    inv * (((d - a - b : ℕ) : ℚ) * boBasisVec d (a + 1) b j +
      (a : ℚ) * boBasisVec d (a - 1) (b + 1) j +
      4 * (a : ℚ) * boBasisVec d (a - 1) b j)
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for `b >= 2` and odd `a`. -/
private noncomputable def boElimTYGe2 (d a b : ℕ) : BoPencil d :=
  boPAdd d (boPScale d ((b : ℚ) / (1 - (b : ℚ))) (boElimTM d (a + 1) (b - 1)))
    (fun _ => 0, boElimYNoPole d a b)
/-- Ascending recursion representing `t E_t[y M_{d; 2 r + 1, 1}]` for `2 r + 1 < d`. -/
private noncomputable def boElimTY1 (d : ℕ) : ℕ → BoPencil d
  | 0 =>
    boPScale d (-(((d - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d (boPAdd d (boPSingle0 d 0 1 2)
        (boPScale d ((d - 1 : ℕ) : ℚ) (boElimTM d 2 0)))
        (boPScale d 4 (boElimTM d 0 0)))
  | r + 1 =>
    let c : ℕ := 2 * (r + 1)
    boPScale d (-(((d - c - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d
        (boPAdd d
          (boPAdd d (boPSingle0 d c 1 ((c + 2 : ℕ) : ℚ))
            (boPScale d ((d - c - 1 : ℕ) : ℚ) (boElimTM d (c + 2) 0)))
          (boPScale d (4 * ((c + 1 : ℕ) : ℚ)) (boElimTM d c 0)))
        (boPAdd d
          (boPScale d (c : ℚ) (boElimTYGe2 d (2 * r + 1) 2))
          (boPScale d (4 * (c : ℚ)) (boElimTY1 d r))))
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for odd `a` and `b >= 1`. -/
private noncomputable def boElimTY (d a b : ℕ) : BoPencil d :=
  if b = 1 then boElimTY1 d (a / 2) else boElimTYGe2 d a b
/-- Closed-form Birkhoff-Okubo row pencil `(A_0^{(d)} + t A_1^{(d)})_{(a, b), *}` for `(a, b)`. -/
private noncomputable def boRowPencil (d a b : ℕ) : BoPencil d :=
  if a = 0 ∧ b = 0 then
    boPScale d ((d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2) (boElimTM d 2 0)
  else
    let c : ℕ := d - a - b
    let base : BoPencil d := boPSingle0 d a b 1
    let part1 : BoPencil d :=
      if 2 ≤ b then
        let cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
        let inv : ℚ := (1 - (b : ℚ))⁻¹
        let head : Fin (boRank d) → ℚ :=
          if b = 2 then boElimB0 d (a + 2)
          else fun j => ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j
        boPAdd d
          (boPAdd d (fun j => cb2 * head j, fun _ => 0) (boPSingle0 d a b (cb2 * inv)))
          (boPAdd d
            (if 0 < c then boPScale d (cb2 * inv * (c : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d)
            (if 0 < a then
              boPAdd d (boPScale d (cb2 * inv * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
                (boPScale d (cb2 * inv * 4 * (a : ℚ)) (boElimTY d (a - 1) b))
              else boPZero d))
      else boPZero d
    let part2 : BoPencil d :=
      if 0 < c then
        boPAdd d (boPScale d ((c * b : ℕ) : ℚ) (boElimTY d (a + 1) b))
          (boPScale d ((c * b : ℕ) : ℚ) (boElimTM d (a + 2) (b - 1)))
      else boPZero d
    let part3 : BoPencil d :=
      if 0 < a then
        boPAdd d
          (boPAdd d (boPScale d ((a * b : ℕ) : ℚ) (boElimTY d (a - 1) (b + 1)))
            (boPSingle0 d a b ((a * b : ℕ) : ℚ)))
          (boPAdd d (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTY d (a - 1) b))
            (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTM d a (b - 1))))
      else boPZero d
    let part4 : BoPencil d :=
      boPAdd d
        (boPAdd d
          (if 2 ≤ c then boPSingle1 d (a + 2) b ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2)
            else boPZero d)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            boPAdd d (boPAdd d (boPSingle1 d (a - 2) (b + 2) ca2)
              (boPSingle1 d (a - 2) (b + 1) (8 * ca2)))
              (boPSingle1 d (a - 2) b (16 * ca2))
            else boPZero d))
        (if 0 < c ∧ 0 < a then
          boPAdd d (boPSingle1 d a (b + 1) ((c * a : ℕ) : ℚ))
            (boPSingle1 d a b (4 * ((c * a : ℕ) : ℚ)))
          else boPZero d)
    boPAdd d (boPAdd d (boPAdd d (boPAdd d base part1) part2) part3) part4
/-- State pair `(a, b)` indexed by `i : Fin (boRank d)`. -/
private noncomputable def boStateAt (d : ℕ) (i : Fin (boRank d)) : ℕ × ℕ :=
  ((boStates d).drop i.val).headD (0, 0)
/-- Residue matrix `A_0^{(d)}` at `t = 0` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boA0 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).1 j
/-- Exponential-type matrix `A_1^{(d)}` at `t = infinity` of the `d`-dimensional system. -/
private noncomputable def boA1 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).2 j
/-- Coefficient of `t^n` in the `i`-th Birkhoff-Okubo state series `Z_{d, i}(t)`. -/
private noncomputable def boZCoeff (d : ℕ) (i : Fin (boRank d)) (n : ℕ) : ℚ :=
  let p := boStateAt d i
  if p.1 = 0 ∧ p.2 = 0 then gaussExpect (boMonomial d 0 0) n
  else match n with
    | 0 => 0
    | n' + 1 => gaussExpect (boMonomial d p.1 p.2) n'
/-- Formal power-series state vector `Z_d(t)` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boZ (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk (boZCoeff d i)
/-- Factorial-rescaled state vector `w_d(n) = n! [t^n] Z_d(t)` with `w_{d, 0}(n) = a_d(n)`. -/
private noncomputable def boVec (d n : ℕ) (i : Fin (boRank d)) : ℚ :=
  (Nat.factorial n : ℚ) * boZCoeff d i n
/-- Formal Laplace-transformed state vector `W_d(X) = sum_n w_d(n) (X / S_d)^n`. -/
private noncomputable def boW (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => boVec d n i / (stepCount d : ℚ) ^ n
private lemma mem_boStates_iff (d a b : ℕ) :
    (a, b) ∈ boStates d ↔ (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) := by
  simp only [boStates, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range,
    List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨b0, hb0, r, hr, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨he, hb1, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b - 1, by omega, a / 2, by omega, by omega, by omega⟩
private lemma boStates_nodup (d : ℕ) : (boStates d).Nodup := by
  rw [boStates, List.nodup_cons]
  refine ⟨?_, List.nodup_flatMap.2 ⟨?_, ?_⟩⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, not_exists, not_and]
    intro b0 _ r _ _; omega
  · intro b0 _
    exact List.Nodup.map (fun r1 r2 h => by have := congrArg Prod.fst h; omega) List.nodup_range
  · refine List.nodup_range.pairwise_of_forall_ne fun b1 _ b2 _ hne => ?_
    intro p hp1 hp2
    rcases List.mem_map.1 hp1 with ⟨_, _, e1⟩
    rcases List.mem_map.1 hp2 with ⟨_, _, e2⟩
    have := congrArg Prod.snd (e1.trans e2.symm); omega
private lemma headD_drop_eq_getElem :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length), (L.drop k).headD (0, 0) = L[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => headD_drop_eq_getElem xs k (Nat.lt_of_succ_lt_succ hk)
private lemma boStateAt_zero (d : ℕ) :
    boStateAt d ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ = (0, 0) := rfl
private lemma boStateAt_mem (d : ℕ) (i : Fin (boRank d)) : boStateAt d i ∈ boStates d := by
  rw [boStateAt, headD_drop_eq_getElem (boStates d) i.val i.isLt]; exact List.getElem_mem _
private lemma boStateAt_inj (d : ℕ) : Function.Injective (boStateAt d) := by
  intro i j hij
  simp only [boStateAt, headD_drop_eq_getElem (boStates d) _ i.isLt,
    headD_drop_eq_getElem (boStates d) _ j.isLt] at hij
  exact Fin.ext ((boStates_nodup d).getElem_inj_iff.1 hij)
private lemma boFindAux_spec :
    ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ (q : ℕ × ℕ),
      (∀ k (hk : k < L.length), L[k] = q → boFindAux L q = some k) ∧
      (q ∉ L → boFindAux L q = none)
  | [], _, _ => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | p :: ps, hnd, q => by
    rcases List.nodup_cons.1 hnd with ⟨hp, hps⟩
    rcases boFindAux_spec ps hps q with ⟨hs, hn⟩
    refine ⟨fun k hk he => ?_, fun hnm => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at he
        simp only [boFindAux, he.symm, and_self, ↓reduceIte]
      | succ k' =>
        simp only [List.getElem_cons_succ] at he
        have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
          hp (by rw [Prod.ext e1 e2, ← he]; exact List.getElem_mem _)
        simp only [boFindAux, hne, ↓reduceIte, hs k' (Nat.lt_of_succ_lt_succ hk) he,
          Option.map_some, Nat.succ_eq_add_one]
    · have hne' : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
        hnm (by rw [← Prod.ext e1 e2]; exact List.mem_cons_self)
      simp only [boFindAux, hne', ↓reduceIte, hn (fun hm => hnm (List.mem_cons_of_mem _ hm)),
        Option.map_none]
private lemma boBasisVec_eval (d a b : ℕ) (j : Fin (boRank d)) :
    boBasisVec d a b j = if boStateAt d j = (a, b) then 1 else 0 := by
  rcases boFindAux_spec (boStates d) (boStates_nodup d) (a, b) with ⟨hs, hn⟩
  by_cases h : (a, b) ∈ boStates d
  · rcases List.mem_iff_getElem.1 h with ⟨k, hk, he⟩
    have hst : boStateAt d ⟨k, hk⟩ = (a, b) := by
      rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
    simp only [boBasisVec, hs k hk he]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [if_pos hjk, hj, if_pos hst]
    · rw [if_neg hjk, if_neg (fun heq => hjk (congrArg Fin.val
        (boStateAt_inj d (heq.trans hst.symm))))]
  · simp only [boBasisVec, hn h]
    rw [if_neg (fun heq => h (by rw [← heq]; exact boStateAt_mem d j))]
private noncomputable def bivAdd (f g : BivSeries) : BivSeries := fun a b => f a b + g a b
private noncomputable def bivScale (s : ℚ) (f : BivSeries) : BivSeries := fun a b => s * f a b
private noncomputable def bivZero : BivSeries := fun _ _ => 0
private lemma bivMul_comm (f g : BivSeries) : bivMul f g = bivMul g f := by
  ext a b; simp only [bivMul]
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.sum_range_reflect (fun j => f _ j * g _ (b - j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Nat.add_sub_cancel, show a - (a - i) = i by omega,
    show b - (b - j) = j by omega, mul_comm]
private lemma sum_range_assoc {R : Type*} [CommSemiring R] (n : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (i + 1), F u (i - u) (n - i)) =
    (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n - u + 1), F u v (n - u - v)) := by
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ (fun x _ => ?_)
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x1 _ x2 _ h
    have e1 : x1.1 + x1.2 = x2.1 + x2.2 := congrArg Sigma.fst h
    have e2 : x1.1 = x2.1 := congrArg Sigma.snd h
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    change a1 + b1 = a2 + b2 at e1; change a1 = a2 at e2
    subst e2; exact Sigma.ext rfl (heq_of_eq (show b1 = b2 by omega))
  · intro y hy; rcases y with ⟨y1, y2⟩
    rcases Finset.mem_sigma.1 hy with ⟨hy1, hy2⟩
    have h1 : y1 < n + 1 := Finset.mem_range.1 hy1
    have h2 : y2 < y1 + 1 := Finset.mem_range.1 hy2
    exact ⟨⟨y2, y1 - y2⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show y2 < n + 1 by omega),
      Finset.mem_range.2 (show y1 - y2 < n - y2 + 1 by omega)⟩,
      Sigma.ext (show y2 + (y1 - y2) = y1 by omega) (heq_of_eq rfl)⟩
  · rcases x with ⟨x1, x2⟩
    change F x1 x2 (n - x1 - x2) = F x1 (x1 + x2 - x1) (n - (x1 + x2))
    rw [show x1 + x2 - x1 = x2 by omega, show n - (x1 + x2) = n - x1 - x2 by omega]
private lemma bivMul_assoc (f g h : BivSeries) :
    bivMul (bivMul f g) h = bivMul f (bivMul g h) := by
  ext a b; simp only [bivMul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_assoc]
  have hsw : ∀ i : ℕ, (∑ j ∈ Finset.range (b + 1), ∑ u ∈ Finset.range (i + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j))) =
      ∑ u ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (b + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j)) :=
    fun _ => Finset.sum_comm
  simp_rw [hsw]
  rw [sum_range_assoc a (fun u v w => ∑ j ∈ Finset.range (b + 1),
    ∑ k ∈ Finset.range (j + 1), f u k * (g v (j - k) * h w (b - j)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ i ∈ Finset.range (a - u + 1), ∑ x ∈ Finset.range (b + 1),
        ∑ x_1 ∈ Finset.range (x + 1), f u x_1 * (g i (x - x_1) * h (a - u - i) (b - x))
      = ∑ i ∈ Finset.range (a - u + 1), ∑ p ∈ Finset.range (b + 1),
          ∑ q ∈ Finset.range (b - p + 1), f u p * (g i q * h (a - u - i) (b - p - q)) :=
        Finset.sum_congr rfl fun i _ =>
          sum_range_assoc b (fun p q r => f u p * (g i q * h (a - u - i) r))
    _ = _ := Finset.sum_comm
private lemma bivMul_add_left (f g h : BivSeries) :
    bivMul (bivAdd f g) h = bivAdd (bivMul f h) (bivMul g h) := by
  ext a b; simp only [bivMul, bivAdd, add_mul, Finset.sum_add_distrib]
private lemma bivMul_add_right (f g h : BivSeries) :
    bivMul f (bivAdd g h) = bivAdd (bivMul f g) (bivMul f h) := by
  rw [bivMul_comm, bivMul_add_left, bivMul_comm g, bivMul_comm h]
private lemma bivMul_scale_left (s : ℚ) (f g : BivSeries) :
    bivMul (bivScale s f) g = bivScale s (bivMul f g) := by
  ext a b; simp only [bivMul, bivScale, mul_assoc, Finset.mul_sum]
private lemma bivMul_scale_right (s : ℚ) (f g : BivSeries) :
    bivMul f (bivScale s g) = bivScale s (bivMul f g) := by
  rw [bivMul_comm, bivMul_scale_left, bivMul_comm]
private lemma bivMul_zero_left (f : BivSeries) : bivMul bivZero f = bivZero := by
  ext a b; simp only [bivMul, bivZero, zero_mul, Finset.sum_const_zero]
private lemma bivMul_zero_right (f : BivSeries) : bivMul f bivZero = bivZero := by
  rw [bivMul_comm, bivMul_zero_left]
private lemma bivMul_one_right (f g : BivSeries) : bivMul f (bivPow g 0) = f := by
  ext a b; simp only [bivMul, bivPow]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 (Nat.lt_succ_self a))]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.2 (Nat.lt_succ_self b))]
    · simp only [tsub_self, and_self, ↓reduceIte, mul_one]
    · intro j hj hjb; have := Finset.mem_range.1 hj; simp only [tsub_self, show b - j ≠ 0 by omega,
      and_false, ↓reduceIte, mul_zero]
  · intro i hi hia; have := Finset.mem_range.1 hi
    exact Finset.sum_eq_zero fun j _ => by simp only [show a - i ≠ 0 by omega, false_and,
      ↓reduceIte, mul_zero]
private lemma bivMul_one_left (f g : BivSeries) : bivMul (bivPow g 0) f = f := by
  rw [bivMul_comm, bivMul_one_right]
private lemma bivPow_succ_r (f : BivSeries) (k : ℕ) :
    bivMul (bivPow f k) f = bivPow f (k + 1) := rfl

private lemma bivPow_succ_l (f : BivSeries) (k : ℕ) :
    bivMul f (bivPow f k) = bivPow f (k + 1) := bivMul_comm f (bivPow f k)

private lemma bivPow_split (f : BivSeries) {k : ℕ} (hk : 1 ≤ k) :
    bivPow f k = bivMul (bivPow f (k - 1)) f := by
  cases k with | zero => omega | succ _ => rfl
private lemma bivMulY_add (f g : BivSeries) :
    bivMulY (bivAdd f g) = bivAdd (bivMulY f) (bivMulY g) := by
  ext a b; cases a <;> simp only [bivMulY, bivAdd, add_zero]
private lemma bivMulY_scale (s : ℚ) (f : BivSeries) :
    bivMulY (bivScale s f) = bivScale s (bivMulY f) := by
  ext a b; cases a <;> simp only [bivMulY, bivScale, mul_zero]
private lemma bivMulT_add (f g : BivSeries) :
    bivMulT (bivAdd f g) = bivAdd (bivMulT f) (bivMulT g) := by
  ext a b; cases b <;> simp only [bivMulT, bivAdd, add_zero]
private lemma bivMulT_scale (s : ℚ) (f : BivSeries) :
    bivMulT (bivScale s f) = bivScale s (bivMulT f) := by
  ext a b; cases b <;> simp only [bivMulT, bivScale, mul_zero]
private lemma bivMulT_zero : bivMulT bivZero = bivZero := by ext a b; cases b <;> rfl
private lemma bivMul_mulY_right (f g : BivSeries) :
    bivMul f (bivMulY g) = bivMulY (bivMul f g) := by
  ext a b; cases a with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulY, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ a' =>
    simp only [bivMul, bivMulY]
    rw [Finset.sum_range_succ, show a' + 1 - (a' + 1) = 0 from Nat.sub_self _, add_comm]
    have hz : ∑ j ∈ Finset.range (b + 1), f (a' + 1) j *
        (match (0 : ℕ), b - j with | 0, _ => 0 | k + 1, l => g k l) = 0 := by simp only [mul_zero,
          Finset.sum_const_zero]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hlt : i ≤ a' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show a' + 1 - i = (a' - i) + 1 by omega]
private lemma bivMul_mulY_left (f g : BivSeries) :
    bivMul (bivMulY f) g = bivMulY (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulY_right, bivMul_comm]
private lemma bivMul_mulT_right (f g : BivSeries) :
    bivMul f (bivMulT g) = bivMulT (bivMul f g) := by
  ext a b; cases b with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ b' =>
    simp only [bivMul, bivMulT]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hz : f i (b' + 1) * (match a - i, (0 : ℕ) with | _, 0 => 0 | k, l + 1 => g k l) = 0 :=
      mul_zero _
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j ≤ b' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show b' + 1 - j = (b' - j) + 1 by omega]
private lemma bivMul_mulT_left (f g : BivSeries) :
    bivMul (bivMulT f) g = bivMulT (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulT_right, bivMul_comm]
private lemma bivMulT_mulY (f : BivSeries) : bivMulT (bivMulY f) = bivMulY (bivMulT f) := by
  ext a b; cases a <;> cases b <;> rfl
private lemma leibniz_range (n : ℕ) (A B : ℕ → ℚ) :
    ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), A i * B (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i) +
          A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i)) =
      ∑ i ∈ Finset.range (n + 2), (i : ℚ) * A i * B (n + 1 - i) := by
    rw [Finset.sum_range_succ' (fun i => (i : ℚ) * A i * B (n + 1 - i))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun i _ => by rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : (∑ i ∈ Finset.range (n + 1), A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) =
      ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℚ) - (i : ℚ)) * A i * B (n + 1 - i) := by
    symm; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_mul,
      add_zero]
    symm
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - i = n - i + 1 by omega, show ((n - i + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) - (i : ℚ) by rw [show n - i + 1 = n + 1 - i by omega,
        Nat.cast_sub (by omega)]]; push_cast; ring1
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring1
private lemma bivDerivY_mul (f g : BivSeries) :
    bivDerivY (bivMul f g) = bivAdd (bivMul (bivDerivY f) g) (bivMul f (bivDerivY g)) := by
  ext a b; simp only [bivDerivY, bivMul, bivAdd]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hl : ∀ j, ((a + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (a + 2), f i j * g (a + 1 - i) (b - j) =
      ∑ i ∈ Finset.range (a + 1), (((i + 1 : ℕ) : ℚ) * f (i + 1) j * g (a - i) (b - j) +
        f i j * (((a - i + 1 : ℕ) : ℚ) * g (a - i + 1) (b - j))) :=
    fun j => leibniz_range a (fun i => f i j) (fun k => g k (b - j))
  simp_rw [hl, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (b + 1))]
private lemma bivDerivT_mul (f g : BivSeries) :
    bivDerivT (bivMul f g) = bivAdd (bivMul (bivDerivT f) g) (bivMul f (bivDerivT g)) := by
  ext a b; simp only [bivDerivT, bivMul, bivAdd, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; exact leibniz_range b (f i) (g (a - i))
private lemma bivDerivY_add (f g : BivSeries) :
    bivDerivY (bivAdd f g) = bivAdd (bivDerivY f) (bivDerivY g) := by
  ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivAdd, mul_add]
private lemma bivDerivY_pow (f : BivSeries) (k : ℕ) :
    bivDerivY (bivPow f k) = bivScale (k : ℚ) (bivMul (bivPow f (k - 1)) (bivDerivY f)) := by
  induction k with
  | zero => ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivPow, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, bivScale, CharP.cast_eq_zero,
    zero_tsub, zero_mul]
  | succ k ih =>
    simp only [bivPow, bivDerivY_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero =>
      rw [bivMul_scale_left, bivMul_one_left]
      ext a b; simp only [bivAdd, bivScale, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one,
        one_mul]
    | succ k' =>
      rw [bivMul_scale_left, bivMul_assoc (bivPow f (k' + 1 - 1)) (bivDerivY f) f,
        bivMul_comm (bivDerivY f) f, ← bivMul_assoc _ f (bivDerivY f), bivPow_succ_r]
      ext a b; simp only [bivAdd, bivScale]; push_cast; ring1
private lemma bivHeat_prod (f g : BivSeries) :
    bivHeat (bivMul f g) = bivAdd (bivAdd (bivMul (bivHeat f) g) (bivMul f (bivHeat g)))
      (bivMul (bivDerivY f) (bivDerivY g)) := by
  have hd2 : bivDerivY (bivDerivY (bivMul f g)) =
      bivAdd (bivAdd (bivMul (bivDerivY (bivDerivY f)) g) (bivMul f (bivDerivY (bivDerivY g))))
        (bivScale 2 (bivMul (bivDerivY f) (bivDerivY g))) := by
    rw [bivDerivY_mul, bivDerivY_add, bivDerivY_mul, bivDerivY_mul]
    ext a b; simp only [bivAdd, bivScale]; ring1
  ext a b
  have h1 := congrFun (congrFun (bivDerivT_mul f g) a) b
  have h2 := congrFun (congrFun hd2 a) b
  simp only [bivHeat] at *; rw [h1, h2]
  simp only [bivAdd, bivScale, bivMul, bivHeat, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring1

private lemma bivHeat_pow_zero {f : BivSeries} (hf : bivHeat f = bivZero) (k : ℕ) :
    bivHeat (bivPow f k) = bivScale ((k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2)
      (bivMul (bivPow f (k - 2)) (bivMul (bivDerivY f) (bivDerivY f))) := by
  induction k with
  | zero => ext a b; simp only [bivHeat, bivDerivT, Nat.cast_add, Nat.cast_one, bivPow,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, one_div, bivDerivY, and_self,
    false_and, add_zero, bivScale, CharP.cast_eq_zero, zero_tsub, zero_div, zero_mul]
  | succ k ih =>
    cases k with
    | zero =>
      rw [show bivPow f 1 = f from bivMul_one_left f f, hf]; ext a b; simp only [bivZero, bivScale,
        zero_add, Nat.cast_one, tsub_self, CharP.cast_eq_zero, mul_zero, zero_div, Nat.one_le_ofNat,
        Nat.sub_eq_zero_of_le, zero_mul]
    | succ k' =>
      change bivHeat (bivMul (bivPow f (k' + 1)) f) = _
      rw [bivHeat_prod, hf, bivMul_zero_right, ih, bivDerivY_pow, bivMul_scale_left,
        bivMul_scale_left, Nat.add_sub_cancel, bivMul_assoc (bivPow f k') (bivDerivY f)]
      cases k' with
      | zero => ext a b; simp only [bivAdd, bivScale, zero_add, Nat.cast_one, CharP.cast_eq_zero,
        mul_zero, zero_div, Nat.one_le_ofNat, Nat.sub_eq_zero_of_le, zero_mul, bivZero, add_zero,
        one_mul, Nat.reduceAdd, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, div_self, tsub_self]
      | succ k'' =>
        rw [show k'' + 1 + 1 - 2 = k'' from rfl, show k'' + 1 + 1 + 1 - 2 = k'' + 1 from rfl,
          bivMul_assoc (bivPow f k''), bivMul_comm _ f, ← bivMul_assoc (bivPow f k''),
          bivPow_succ_r]
        ext a b; simp only [bivAdd, bivScale, bivZero]; push_cast; ring1

private lemma gaussExpect_add (f g : BivSeries) (n : ℕ) :
    gaussExpect (bivAdd f g) n = gaussExpect f n + gaussExpect g n := by
  simp only [gaussExpect, bivAdd, mul_add, Finset.sum_add_distrib]
private lemma gaussExpect_scale (s : ℚ) (f : BivSeries) (n : ℕ) :
    gaussExpect (bivScale s f) n = s * gaussExpect f n := by
  simp only [gaussExpect, bivScale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring1
private lemma gaussExpect_zero (n : ℕ) : gaussExpect bivZero n = 0 := by
  simp only [gaussExpect, bivZero, mul_zero, Finset.sum_const_zero]
private lemma gaussExpect_mulT_succ (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulT f) (n + 1) = gaussExpect f n := by
  rw [gaussExpect, Finset.sum_range_succ, Nat.sub_self]
  have hz : gaussMoment (n + 1) * bivMulT f (2 * (n + 1)) 0 = 0 := mul_zero _
  rw [hz, add_zero, gaussExpect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show n + 1 - k = (n - k) + 1 by omega]; rfl
private lemma gaussExpect_mulT_zero (f : BivSeries) : gaussExpect (bivMulT f) 0 = 0 := by
  simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
private lemma gaussExpect_mulY_sq (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulY (bivMulY f)) (n + 1) =
      gaussExpect f n + gaussExpect (bivMulY (bivMulT (bivDerivY f))) (n + 1) := by
  rw [(gaussExpect_ibp_and_ito (bivMulY f)).2.1]
  have hdy : bivDerivY (bivMulY f) = bivAdd f (bivMulY (bivDerivY f)) := by
    ext a b; cases a <;> (simp only [bivDerivY, zero_add, Nat.cast_one, bivMulY, one_mul, bivAdd,
      add_zero, Nat.cast_add]; try ring1)
  rw [hdy, gaussExpect_add]; congr 1
  rw [← bivMulT_mulY, gaussExpect_mulT_succ]
private lemma boMonomial_derivY_mulT (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivDerivY (boMonomial d a b)) =
      bivAdd (bivAdd
        (if 0 < d - a - b then
          bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)
        (if 0 < a then bivAdd
          (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
          (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero))
        (if 0 < b then bivAdd
          (bivScale (b : ℚ) (bivMulY (boMonomial d a b)))
          (bivScale (b : ℚ) (boMonomial d (a + 1) (b - 1))) else bivZero) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, _, _, _⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  unfold boMonomial
  rw [bivDerivY_mul, bivDerivY_mul, bivMul_add_left, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_
  · rw [bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left, bivMulT_scale]
    by_cases hc : 0 < c
    · rw [if_pos hc]; congr 2
      rw [bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_l,
        show d - (a + 1) - b = c - 1 by omega]
    · rw [if_neg hc, show d - a - b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
    by_cases ha : 0 < a
    · rw [if_pos ha, bivMul_add_right, bivMul_add_right, bivMul_add_left,
        bivMulT_add, bivMul_scale_right, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
      have e1 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - (b + 1)))
            (bivPow vFactor (a - 1))) (bivPow wFactor (b + 1)) := by
        rw [show d - (a - 1) - (b + 1) = c by omega,
          bivMul_assoc (bivPow uFactor c), bivMul_assoc (bivPow vFactor (a - 1)),
          bivPow_succ_l, ← bivMul_assoc (bivPow uFactor c)]
      have e2 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - b))
            (bivPow vFactor (a - 1))) (bivPow wFactor b) := by
        rw [show d - (a - 1) - b = c + 1 by omega, ← bivMul_assoc (bivPow uFactor c),
          bivMul_assoc (bivPow uFactor c), bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc (bivPow uFactor c) uFactor, bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd, bivMulT]; ring1
    · rw [if_neg ha, show a = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivMul_scale_right, bivMulT_scale]
    by_cases hb : 0 < b
    · rw [if_pos hb, ← bivMul_mulT_right, ← bivMul_mulT_right, hdw, bivMul_add_right,
        bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) wFactor) =
          bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a)) (bivPow wFactor b) := by
        rw [← bivPow_split wFactor hb]
      have e2 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) vFactor) =
          bivMul (bivMul (bivPow uFactor (d - (a + 1) - (b - 1))) (bivPow vFactor (a + 1)))
            (bivPow wFactor (b - 1)) := by
        rw [show d - (a + 1) - (b - 1) = c by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc, bivMul_assoc (bivPow uFactor c) (bivPow vFactor a) vFactor,
          bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd]; ring1
    · rw [if_neg hb, show b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
private lemma gaussExpect_ibp_monomial (d a b : ℕ) (hab : a + b ≤ d) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (boMonomial d a b)) n =
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) +
      (if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0) +
      (if 0 < b then (b : ℚ) * gaussExpect (boMonomial d (a + 1) (b - 1)) n else 0) := by
  have hlhs : gaussExpect (bivMulY (boMonomial d a b)) n =
      gaussExpect (bivMulT (bivDerivY (boMonomial d a b))) n := by
    cases n with
    | zero => rw [(gaussExpect_ibp_and_ito _).1, gaussExpect_mulT_zero]
    | succ n' => rw [(gaussExpect_ibp_and_ito _).2.1, gaussExpect_mulT_succ]
  have h := congrArg (fun f => gaussExpect f n) (boMonomial_derivY_mulT d a b hab)
  rw [← hlhs, gaussExpect_add, gaussExpect_add] at h
  have h1 : gaussExpect (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero) n =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_scale, gaussExpect_zero]
  have h2 : gaussExpect (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero) n =
      if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_add, gaussExpect_scale, gaussExpect_zero]
  rw [h1, h2] at h
  by_cases hb : 0 < b
  · simp only [if_pos hb, gaussExpect_add, gaussExpect_scale] at h ⊢; linarith
  · rw [if_neg hb, gaussExpect_zero, add_zero] at h
    rw [if_neg hb, add_zero,
      show (1 - (b : ℚ)) = 1 from by rw [show b = 0 by omega]; simp only [CharP.cast_eq_zero,
      sub_zero],
      one_mul, h]
private lemma gaussExpect_mulY2_monomial (d a b : ℕ) (hab : a + b ≤ d) (hb1 : 1 ≤ b) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n + 1) =
      gaussExpect (boMonomial d a b) n +
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0) +
      (if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0) +
      (b : ℚ) * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n + 1) := by
  have hsq := gaussExpect_mulY_sq (boMonomial d a b) n
  have hd := congrArg (fun f => gaussExpect (bivMulY f) (n + 1)) (boMonomial_derivY_mulT d a b hab)
  have h0 : gaussExpect (bivMulY bivZero) (n + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    cases h : 2 * k <;> simp only [bivMulY, mul_zero, bivZero]
  rw [bivMulY_add, bivMulY_add, gaussExpect_add, gaussExpect_add, if_pos (by omega : 0 < b),
    bivMulY_add, gaussExpect_add, bivMulY_scale, bivMulY_scale, gaussExpect_scale,
    gaussExpect_scale] at hd
  have h1 : gaussExpect (bivMulY (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)) (n + 1) =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_scale, ← bivMulT_mulY, gaussExpect_scale, h0]
  have h2 : gaussExpect (bivMulY (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero)) (n + 1) =
      if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_add, bivMulY_scale, ← bivMulT_mulY, gaussExpect_add,
      gaussExpect_scale, h0]
  rw [h1, h2] at hd; linarith
private noncomputable def boEvalVec (d n : ℕ) (v : Fin (boRank d) → ℚ) : ℚ :=
  ∑ j : Fin (boRank d), v j * boZCoeff d j n
private noncomputable def boEvalPencil (d n : ℕ) (u : BoPencil d) : ℚ :=
  boEvalVec d n u.1 + match n with | 0 => 0 | n' + 1 => boEvalVec d n' u.2
private lemma boEvalPencil_zero (d n : ℕ) : boEvalPencil d n (boPZero d) = 0 := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPZero, zero_mul, Finset.sum_const_zero,
    add_zero]
private lemma boEvalPencil_add (d n : ℕ) (u v : BoPencil d) :
    boEvalPencil d n (boPAdd d u v) = boEvalPencil d n u + boEvalPencil d n v := by
  cases n <;> (simp only [boEvalPencil, boEvalVec, boPAdd, add_mul, Finset.sum_add_distrib]; ring1)
private lemma boEvalPencil_scale (d n : ℕ) (s : ℚ) (u : BoPencil d) :
    boEvalPencil d n (boPScale d s u) = s * boEvalPencil d n u := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPScale, mul_assoc, ← Finset.mul_sum, add_zero,
    mul_add]
private lemma boEvalVec_bv_zero (d n : ℕ) :
    boEvalVec d n (boBasisVec d 0 0) = gaussExpect (boMonomial d 0 0) n := by
  let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
    List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
  · simp only [boStateAt_zero, ↓reduceIte, boZCoeff, and_self, one_mul, i0]
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      zero_mul]
private lemma boEvalVec_bv_pos {d a b : ℕ} (ha : a % 2 = 0) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : boEvalVec d n (boBasisVec d a b) = gaussExpect (bivMulT (boMonomial d a b)) n := by
  rcases List.mem_iff_getElem.1 ((mem_boStates_iff d a b).2 (Or.inr ⟨ha, hb, hab⟩)) with
    ⟨k, hk, he⟩
  let ik : Fin (boRank d) := ⟨k, hk⟩
  have hst : boStateAt d ik = (a, b) := by rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem ik (Finset.mem_univ _)]
  · rw [if_pos hst, one_mul]; unfold boZCoeff; rw [hst, if_neg (by omega)]
    cases n with
    | zero => exact (gaussExpect_mulT_zero _).symm
    | succ n' => exact (gaussExpect_mulT_succ _ n').symm
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans hst.symm))), zero_mul]
private lemma boEvalPencil_s0_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d n (boPSingle0 d a b s) = s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  have hs : ∀ k, boEvalVec d k (boPSingle0 d a b s).1 =
      s * boEvalVec d k (boBasisVec d a b) := fun k => by
    simp only [boPSingle0, boEvalVec, mul_assoc, ← Finset.mul_sum]
  cases n with
  | zero => rw [boEvalPencil, add_zero, hs, h]
  | succ n' => rw [boEvalPencil, hs, h]; simp only [boEvalVec, boPSingle0, zero_mul,
    Finset.sum_const_zero, add_zero]
private lemma boEvalPencil_s1_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d (n + 1) (boPSingle1 d a b s) =
      s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  simp only [boEvalPencil, boPSingle1, boEvalVec, zero_mul, Finset.sum_const_zero, zero_add,
    mul_assoc, ← Finset.mul_sum]
  exact congrArg (s * ·) h
private lemma boElimB0_sound {d a : ℕ} (ha : a % 2 = 0) (had : a ≤ d) (n : ℕ) :
    gaussExpect (boMonomial d a 0) n = boEvalVec d n (boElimB0 d a) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [boElimB0, ↓reduceIte, boEvalVec_bv_zero]
  · have hkey := gaussExpect_ibp_monomial d (a - 1) 1 (by omega) n
    simp only [Nat.cast_one, sub_self, zero_mul, show d - (a - 1) - 1 = d - a by omega,
      show a - 1 + 1 = a by omega, show 0 < a - 1 by omega, Nat.one_pos,
      Nat.sub_self, ↓reduceIte, one_mul, show a - 1 - 1 = a - 2 by omega] at hkey
    have ht1 : (if 0 < d - a then ((d - a : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d a 1)) n else 0) =
        ((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1) := by
      by_cases hc : 0 < d - a
      · rw [if_pos hc, boEvalVec_bv_pos ha (by omega) (by omega)]
      · rw [if_neg hc, show d - a = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
    rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 2) (by omega) (by omega) (by omega),
      ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 1) (by omega) (by omega) (by omega)] at hkey
    have hrhs : boEvalVec d n (boElimB0 d a) =
        -(((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1)) -
        ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 2) -
        4 * ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 1) := by
      simp only [boElimB0, if_neg ha0, boEvalVec, sub_mul, Finset.sum_sub_distrib, neg_mul,
        Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hrhs]; linarith
private lemma boElimTM_sound {d a b : ℕ} (ha : a % 2 = 0) (hab : a + b ≤ d) (n : ℕ) :
    gaussExpect (bivMulT (boMonomial d a b)) n = boEvalPencil d n (boElimTM d a b) := by
  unfold boElimTM; by_cases hb : b = 0
  · subst hb; rw [if_pos rfl]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, boEvalPencil, boEvalVec, zero_mul,
      Finset.sum_const_zero, add_zero]
    | succ n' =>
      simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
        zero_add]
      exact boElimB0_sound ha (by omega) n'
  · rw [if_neg hb, boEvalPencil_s0_pos 1 ha (by omega) hab, one_mul]
private lemma boElimYNoPole_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulY (boMonomial d a b)) n -
      ((b : ℚ) / (1 - (b : ℚ))) * gaussExpect (boMonomial d (a + 1) (b - 1)) n =
      boEvalVec d n (boElimYNoPole d a b) := by
  have hne : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  have hkey := gaussExpect_ibp_monomial d a b hab n
  rw [if_pos (by omega : 0 < a), if_pos (by omega : 0 < b)] at hkey
  have ht1 : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
      gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) =
      ((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) := by
    by_cases hc : 0 < d - a - b
    · rw [if_pos hc, boEvalVec_bv_pos (by omega) (by omega) (by omega)]
    · rw [if_neg hc, show d - a - b = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
  rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega),
    ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b) (by omega) (by omega) (by omega)] at hkey
  have hrhs : boEvalVec d n (boElimYNoPole d a b) = (1 - (b : ℚ))⁻¹ *
      (((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) +
        (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) (b + 1)) +
        4 * (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) b)) := by
    simp only [boElimYNoPole, boEvalVec, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  apply mul_left_cancel₀ hbm1
  rw [hrhs, ← mul_assoc, mul_inv_cancel₀ hbm1, one_mul, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hbm1]
  linarith
private lemma boElimTYGe2_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n =
      boEvalPencil d n (boElimTYGe2 d a b) := by
  rw [boElimTYGe2, boEvalPencil_add, boEvalPencil_scale, ← boElimTM_sound (by omega) (by omega) n]
  cases n with
  | zero => simp only [gaussExpect_mulT_zero, mul_zero, boEvalPencil, boEvalVec, zero_mul,
    Finset.sum_const_zero, add_zero]
  | succ n' =>
    simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
      zero_add]
    have h := boElimYNoPole_sound (d := d) ha hb hab n'
    change _ = _ + boEvalVec d n' (boElimYNoPole d a b); linarith
private lemma boElimTY1_sound (d r : ℕ) (hr : 2 * r + 1 < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d (2 * r + 1) 1))) n =
      boEvalPencil d n (boElimTY1 d r) := by
  induction r with
  | zero =>
    have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1, boEvalPencil_scale, boEvalPencil_add, boEvalPencil_add,
      boEvalPencil_scale, boEvalPencil_scale,
      boEvalPencil_s0_pos 2 (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n]
    cases n with
    | zero => simp only [mul_zero, zero_add, gaussExpect_mulT_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d 0 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d 1 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_neg (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.sub_zero, Nat.zero_add, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]; linarith
  | succ r' ih =>
    set c := 2 * (r' + 1)
    have hne : ((d - c - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1]
    simp only [boEvalPencil_scale, boEvalPencil_add]
    rw [boEvalPencil_s0_pos _ (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n,
      ← boElimTYGe2_sound (by omega) (by omega) (by omega) n, ← ih (by omega)]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, mul_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d c 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d (c + 1) 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_pos (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      rw [show d - (c + 1) - 0 = d - c - 1 by omega, show c + 1 - 1 = c from rfl,
        show c + 1 + 1 = c + 2 from rfl] at h2
      rw [show c - 1 = 2 * r' + 1 by omega] at h1
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.zero_add, Nat.sub_self, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) * _ + _ + _) + _)
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) *
        gaussExpect (boMonomial d c 1) n' +
        ((d - c - 1 : ℕ) : ℚ) * gaussExpect (boMonomial d (c + 2) 0) n' +
        4 * ((c + 1 : ℕ) : ℚ) * gaussExpect (boMonomial d c 0) n') +
        ((c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 2)) n' +
        4 * (c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 1)) n'))
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]
      push_cast at h2 ⊢; linarith

private lemma boElimTY_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (h1d : b = 1 → a < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n = boEvalPencil d n (boElimTY d a b) := by
  unfold boElimTY; split_ifs with h1
  · subst h1
    have h := boElimTY1_sound d (a / 2) (by have := h1d rfl; omega) n
    rwa [show 2 * (a / 2) + 1 = a by omega] at h
  · exact boElimTYGe2_sound ha (by omega) hab n
private lemma bivHeat_monomial_mulT2 (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivMulT (bivHeat (boMonomial d a b))) =
      bivAdd (bivAdd (bivAdd
        (if 2 ≤ b then bivScale ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2)
          (bivAdd (bivAdd (bivMulY (bivMulY (boMonomial d a b)))
            (bivScale 2 (bivMulY (boMonomial d (a + 1) (b - 1)))))
            (boMonomial d (a + 2) (b - 2))) else bivZero)
        (if 0 < d - a - b ∧ 0 < b then bivScale (((d - a - b) * b : ℕ) : ℚ)
          (bivAdd (bivMulT (bivMulY (boMonomial d (a + 1) b)))
            (bivMulT (boMonomial d (a + 2) (b - 1)))) else bivZero))
        (if 0 < a ∧ 0 < b then bivAdd
          (bivScale ((a * b : ℕ) : ℚ) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1))))
            (bivMulT (boMonomial d a b))))
          (bivScale (4 * ((a * b : ℕ) : ℚ)) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) b)))
            (bivMulT (boMonomial d a (b - 1))))) else bivZero))
        (bivMulT (bivMulT (bivAdd (bivAdd
          (if 2 ≤ d - a - b then
            bivScale (((d - a - b : ℕ) : ℚ) * ((d - a - b - 1 : ℕ) : ℚ) / 2)
              (boMonomial d (a + 2) b) else bivZero)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            bivAdd (bivAdd (bivScale ca2 (boMonomial d (a - 2) (b + 2)))
              (bivScale (8 * ca2) (boMonomial d (a - 2) (b + 1))))
              (bivScale (16 * ca2) (boMonomial d (a - 2) b)) else bivZero))
          (if 0 < d - a - b ∧ 0 < a then bivAdd
            (bivScale (((d - a - b) * a : ℕ) : ℚ) (boMonomial d a (b + 1)))
            (bivScale (4 * (((d - a - b) * a : ℕ) : ℚ)) (boMonomial d a b))
            else bivZero)))) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, hhu, hhv, hhw⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  let U := bivPow uFactor c; let V := bivPow vFactor a; let W := bivPow wFactor b
  have hU0 : bivHeat uFactor = bivZero := funext₂ hhu
  have hV0 : bivHeat vFactor = bivZero := funext₂ hhv
  have hW0 : bivHeat wFactor = bivZero := funext₂ hhw
  have hm : ∀ (c' a' b' : ℕ), c' = d - a' - b' →
      bivMul (bivMul (bivPow uFactor c') (bivPow vFactor a')) (bivPow wFactor b') =
      boMonomial d a' b' := fun _ _ _ h => by rw [h]; rfl
  have h6 : bivHeat (boMonomial d a b) = bivAdd (bivAdd (bivAdd
      (bivMul (bivMul U V) (bivHeat W))
      (bivMul (bivMul (bivDerivY U) V) (bivDerivY W)))
      (bivMul (bivMul U (bivDerivY V)) (bivDerivY W)))
      (bivAdd (bivAdd (bivMul (bivMul (bivHeat U) V) W) (bivMul (bivMul U (bivHeat V)) W))
        (bivMul (bivMul (bivDerivY U) (bivDerivY V)) W)) := by
    change bivHeat (bivMul (bivMul U V) W) = _
    rw [bivHeat_prod, bivHeat_prod, bivDerivY_mul, bivMul_add_left, bivMul_add_left,
      bivMul_add_left]
    ext x y; simp only [bivAdd]; ring1
  rw [h6, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_)
    (congrArg (fun f => bivMulT (bivMulT f)) (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_))
  · rw [bivHeat_pow_zero hW0, bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hb2 : 2 ≤ b
    · rw [if_pos hb2]; congr 1
      have hww : bivMulT (bivMulT (bivMul (bivDerivY wFactor) (bivDerivY wFactor))) =
          bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) := by
        rw [← bivMul_mulT_left, hdw, ← bivMul_mulT_right, hdw]
      have hww2 : bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) =
          bivAdd (bivAdd (bivMulY (bivMulY (bivMul wFactor wFactor)))
            (bivScale 2 (bivMulY (bivMul wFactor vFactor)))) (bivMul vFactor vFactor) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_mulY_left,
          bivMul_mulY_left, bivMul_mulY_right, bivMul_mulY_right, bivMul_comm vFactor wFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      rw [← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right,
        hww, hww2]
      simp only [bivMul_add_right, bivMul_scale_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor wFactor)) =
          boMonomial d a b := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivPow_succ_r, show b - 1 + 1 = b by omega]; rfl
      have e2 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor vFactor)) =
          boMonomial d (a + 1) (b - 1) := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc (bivMul U V), bivMul_assoc U V vFactor, bivPow_succ_r]
        exact hm c (a + 1) (b - 1) (by omega)
      have e4 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul vFactor vFactor)) =
          boMonomial d (a + 2) (b - 2) := by
        rw [bivMul_comm (bivPow wFactor (b - 2)), ← bivMul_assoc (bivMul U V),
          bivMul_assoc U V, ← bivMul_assoc V vFactor vFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm c (a + 2) (b - 2) (by omega)
      rw [e1, e2, e4]
    · rw [if_neg hb2, show ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp only [CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left,
      bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hcb : 0 < c ∧ 0 < b
    · rw [if_pos hcb]
      have hUV : bivMul (bivMul (bivPow uFactor (c - 1)) vFactor) V =
          bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)) := by
        rw [bivMul_assoc, bivPow_succ_l]
      rw [bivMulT_scale, bivMulT_scale, show ∀ s1 s2 f, bivScale s1 (bivScale s2 f) =
        bivScale (s1 * s2) f from fun _ _ _ => by ext x y; simp only [bivScale, mul_assoc],
        ← Nat.cast_mul]; congr 1
      rw [hUV, ← bivMul_mulT_right (bivMul _ _), ← bivMul_mulT_right (bivPow wFactor (b - 1)),
        hdw, bivMul_add_right, bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right,
        bivMulT_add]
      have e1 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a + 1) b := by
        rw [← bivPow_split wFactor hcb.2]; exact hm (c - 1) (a + 1) b (by omega)
      have e2 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d (a + 2) (b - 1) := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_r]
        exact hm (c - 1) (a + 2) (b - 1) (by omega)
      rw [e1, e2, bivMulT_mulY]
    · rw [if_neg hcb]
      by_cases hc0 : c = 0
      · have h0 : (c : ℚ) = 0 := by simp only [hc0, CharP.cast_eq_zero]
        rw [h0]; ext x y
        simp only [bivScale, zero_mul, bivZero]
      · have h0 : (b : ℚ) = 0 := by simp only [show b = 0 by omega, CharP.cast_eq_zero]
        have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
          bivZero]
        have hmz : bivMulT bivZero = bivZero := by ext _ y; cases y <;> rfl
        rw [h0, htz, hmz, hmz]; ext; simp only [bivScale, bivZero, mul_zero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_right,
      bivMul_scale_left, bivMulT_scale, bivMulT_scale, bivMulT_scale, bivMulT_scale]
    by_cases hab0 : 0 < a ∧ 0 < b
    · rw [if_pos hab0]
      rw [← bivMul_mulT_right (bivMul U _), ← bivMul_mulT_right (bivPow wFactor (b - 1)), hdw,
        bivMul_add_right (bivPow vFactor (a - 1)), bivMul_add_right U, bivMul_add_left,
        bivMul_add_right (bivPow wFactor (b - 1)), bivMul_add_right, bivMul_add_right,
        bivMul_scale_right (4 : ℚ), bivMul_scale_right (4 : ℚ), bivMul_scale_left (4 : ℚ),
        bivMul_scale_left (4 : ℚ), bivMul_mulY_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) (b + 1) := by
        rw [← bivPow_split wFactor hab0.2, bivMul_assoc U, bivMul_assoc, bivPow_succ_l,
          ← bivMul_assoc U]
        exact hm c (a - 1) (b + 1) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a b := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, bivMul_assoc U, bivMul_assoc,
          ← bivMul_assoc wFactor vFactor, bivMul_comm wFactor vFactor, bivMul_assoc vFactor,
          bivMul_comm wFactor, ← bivPow_split wFactor hab0.2,
          ← bivMul_assoc (bivPow vFactor (a - 1)) vFactor,
          ← bivPow_split vFactor hab0.1, ← bivMul_assoc U]
        exact hm c a b rfl
      have e3 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) b := by
        rw [← bivPow_split wFactor hab0.2, bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc U uFactor, bivPow_succ_r]
        exact hm (c + 1) (a - 1) b (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a (b - 1) := by
        rw [bivMul_comm (bivPow vFactor (a - 1)) uFactor, ← bivMul_assoc U uFactor,
          bivPow_succ_r, bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c + 1)), ← bivPow_split vFactor hab0.1]
        exact hm (c + 1) a (b - 1) (by omega)
      rw [e1, e2, e3, e4]; simp only [bivMulT_add, bivMulT_scale, bivMulT_mulY]
      ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hab0]
      by_cases ha0 : a = 0
      · have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
        bivZero]
        rw [show (a : ℚ) = 0 by simp only [ha0, CharP.cast_eq_zero],
          htz]; ext _ y; cases y <;> simp only [bivScale, bivZero, mul_zero]
      · rw [show (b : ℚ) = 0 by
        simp only [show b = 0 by omega,
        CharP.cast_eq_zero]]; ext; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hU0, hdu, bivMul_scale_left, bivMul_scale_left]
    by_cases hc2 : 2 ≤ c
    · rw [if_pos hc2]; congr 1
      rw [bivMul_assoc (bivPow uFactor (c - 2)), bivMul_assoc vFactor vFactor V,
        bivPow_succ_l, bivPow_succ_l]
      exact hm (c - 2) (a + 2) b (by omega)
    · rw [if_neg hc2, show ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show c = 0 ∨ c = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hV0, hdv, bivMul_scale_right, bivMul_scale_left]
    by_cases ha2 : 2 ≤ a
    · rw [if_pos ha2]
      have hsq : bivMul (bivAdd wFactor (bivScale 4 uFactor))
          (bivAdd wFactor (bivScale 4 uFactor)) =
          bivAdd (bivAdd (bivMul wFactor wFactor)
            (bivScale 8 (bivMul uFactor wFactor)))
            (bivScale 16 (bivMul uFactor uFactor)) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_scale_left,
          bivMul_scale_right, bivMul_scale_left, bivMul_scale_right,
          bivMul_comm wFactor uFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      have hlin : ∀ X Y Z : BivSeries,
          bivMul (bivMul U (bivMul (bivPow vFactor (a - 2))
            (bivAdd (bivAdd X (bivScale 8 Y)) (bivScale 16 Z)))) W =
          bivAdd (bivAdd (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) X)) W)
            (bivScale 8 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Y)) W)))
            (bivScale 16 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Z)) W)) := by
        intros; simp only [bivMul_add_right, bivMul_add_left, bivMul_scale_right,
          bivMul_scale_left]
      rw [hsq, hlin]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul wFactor wFactor))) W =
          boMonomial d (a - 2) (b + 2) := by
        rw [bivMul_assoc U, bivMul_assoc, ← bivMul_assoc U, bivMul_assoc wFactor wFactor W,
          bivPow_succ_l, bivPow_succ_l]
        exact hm c (a - 2) (b + 2) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor wFactor))) W =
          boMonomial d (a - 2) (b + 1) := by
        rw [← bivMul_assoc (bivPow vFactor (a - 2)) uFactor,
          bivMul_comm (bivPow vFactor (a - 2)) uFactor, ← bivMul_assoc U,
          ← bivMul_assoc U uFactor, bivPow_succ_r,
          bivMul_assoc (bivMul (bivPow uFactor (c + 1)) (bivPow vFactor (a - 2))),
          bivPow_succ_l]
        exact hm (c + 1) (a - 2) (b + 1) (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor uFactor))) W =
          boMonomial d (a - 2) b := by
        rw [bivMul_comm (bivPow vFactor (a - 2)), ← bivMul_assoc U,
          ← bivMul_assoc U uFactor uFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm (c + 2) (a - 2) b (by omega)
      rw [e1, e2, e4]; ext x y; simp only [bivAdd, bivScale]; ring1
    · rw [if_neg ha2, show ((a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show a = 0 ∨ a = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, hdv, bivMul_scale_left, bivMul_scale_right,
      bivMul_scale_left, bivMul_scale_left]
    by_cases hca : 0 < c ∧ 0 < a
    · rw [if_pos hca, bivMul_add_right (bivPow vFactor (a - 1)),
        bivMul_add_right (bivMul (bivPow uFactor (c - 1)) vFactor), bivMul_add_left,
        bivMul_scale_right, bivMul_scale_right, bivMul_scale_left]
      have e1 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) W = boMonomial d a (b + 1) := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          ← bivMul_assoc (bivPow uFactor (c - 1)),
          bivMul_assoc (bivMul (bivPow uFactor (c - 1)) _), bivPow_succ_l]
        exact hm (c - 1) a (b + 1) (by omega)
      have e2 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) W = boMonomial d a b := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          bivMul_comm (bivPow vFactor a) uFactor, ← bivMul_assoc (bivPow uFactor (c - 1)) uFactor,
          ← bivPow_split uFactor hca.1]
        exact hm c a b rfl
      rw [e1, e2]; ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hca]
      by_cases hc0 : c = 0
      · ext x y; simp only [bivScale, hc0, CharP.cast_eq_zero, zero_tsub, zero_mul, bivZero]
      · have ha0 : a = 0 := by omega
        ext x y; simp only [bivScale, ha0, CharP.cast_eq_zero, zero_tsub, zero_mul, mul_zero,
          bivZero]
private lemma boZCoeff_zero_pos {d : ℕ} {j : Fin (boRank d)} (h : boStateAt d j ≠ (0, 0)) :
    boZCoeff d j 0 = 0 := by
  simp only [boZCoeff]
  rw [if_neg (fun ⟨e1, e2⟩ => h (Prod.ext e1 e2))]
private lemma boEvalVec_zero_of_bv0 {d : ℕ} {v : Fin (boRank d) → ℚ}
    (hv : v ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
      zero_le]⟩ = 0) : boEvalVec d 0 v = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
    List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  · subst hj; rw [hv, zero_mul]
  · rw [boZCoeff_zero_pos (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      mul_zero]
private lemma boZCoeff_recurrence (d : ℕ) (hd : 2 ≤ d) (i : Fin (boRank d)) (n : ℕ) :
    (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boA0 d i, boA1 d i) := by
  set a := (boStateAt d i).1; set b := (boStateAt d i).2
  have hmem : (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) :=
    (mem_boStates_iff d a b).1 (boStateAt_mem d i)
  have hhi : boStateAt d i = (a, b) := Prod.mk.eta.symm
  change (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boRowPencil d a b)
  rcases hmem with ⟨ha0, hb0⟩ | ⟨hev, hb1, hab⟩
  · rw [boRowPencil, if_pos ⟨ha0, hb0⟩, boEvalPencil_scale, ← boElimTM_sound (by omega) hd n]
    cases n with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, gaussExpect_mulT_zero, mul_zero]
    | succ n' =>
      rw [gaussExpect_mulT_succ]; unfold boZCoeff; rw [hhi, if_pos ⟨ha0, hb0⟩,
        (gaussExpect_ibp_and_ito _).2.2]
      rcases factor_differential_closure with ⟨hdu, _, _, hhu, _, _⟩
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hm2 : bivMul (bivPow uFactor (d - 2)) (bivMul vFactor vFactor) = boMonomial d 2 0 := by
        unfold boMonomial; rw [Nat.sub_zero, bivMul_one_right]; congr 1
        rw [← bivPow_succ_l, ← bivPow_succ_l, bivMul_one_right]
      rw [hm0, bivHeat_pow_zero (funext₂ hhu), hdu, hm2, gaussExpect_scale]
  · have hn0 : ¬(a = 0 ∧ b = 0) := fun ⟨_, h⟩ => by omega
    have hb0 : 0 < b := by omega
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      rw [boEvalPencil, add_zero]; symm; refine boEvalVec_zero_of_bv0 ?_
      let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
        List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
        List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
        zero_le]⟩
      have hlt0 : ∀ a' b', 1 ≤ b' → boBasisVec d a' b' i0 = 0 := fun a' b' h1 => by
        rw [boBasisVec_eval, boStateAt_zero,
          if_neg (by intro e; have := congrArg Prod.snd e; omega)]
      have hty0 : ∀ a' b', a' % 2 = 1 → 1 ≤ b' → a' + b' ≤ d → (b' = 1 → a' < d) →
          (boElimTY d a' b').1 i0 = 0 := by
        intro a' b' ho h1 hle h1d
        have hs := boElimTY_sound (d := d) ho h1 hle h1d 0
        simp only [gaussExpect_mulT_zero, boEvalPencil, add_zero] at hs
        have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
          unfold boElimTM; split_ifs with hy; · rfl
          · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
        unfold boElimTY; split_ifs with he1
        · generalize a' / 2 = r; clear * - hlt0 htm0
          induction r with
          | zero => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, zero_add, neg_mul,
            Std.le_refl, hlt0, mul_zero, htm0, add_zero, neg_zero]
          | succ r ih => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zero_add, boElimTYGe2, Nat.add_one_sub_one,
            add_zero, neg_mul, Std.le_refl, hlt0, mul_zero, htm0, ih, neg_zero]
        · simp only [boElimTYGe2, boPAdd, boPScale, add_zero, htm0, mul_zero]
      have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
        unfold boElimTM; split_ifs with hy; · rfl
        · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
      unfold boRowPencil; rw [if_neg hn0]
      have hhd0 : 2 ≤ b → (if b = 2 then boElimB0 d (a + 2) else fun j =>
          ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j) i0 = 0 := by
        intro hb2; split_ifs with he2
        · dsimp only [boElimB0]; rw [if_neg (by omega), hlt0 _ _ (by omega),
            hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
        · dsimp only [boElimYNoPole]
          rw [hlt0 _ _ (by omega), hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
      repeat first
        | rw [show ∀ u v, (boPAdd d u v).1 i0 = u.1 i0 + v.1 i0 from fun _ _ => rfl]
        | rw [show ∀ s u, (boPScale d s u).1 i0 = s * u.1 i0 from fun _ _ => rfl]
      dsimp only
      have hz : ∀ x y : ℚ, x = 0 → y = 0 → x + y = 0 := fun _ _ hx hy => by rw [hx, hy, add_zero]
      refine hz _ _ (hz _ _ (hz _ _ (hz _ _ (by simp only [boPSingle0, one_mul,
        hlt0 a b hb1]) ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2]; dsimp only [boPAdd]; rw [hhd0 hb2, mul_zero]
          have q1 : (if 0 < d - a - b then boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d).1 i0 = 0 := by
            by_cases hc : 0 < d - a - b
            · rw [if_pos hc]; simp only [boPScale,
              hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero]
            · rw [if_neg hc]; rfl
          have q2 : (if 0 < a then boPAdd d (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
              (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 * (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ))
              (boElimTY d (a - 1) b)) else boPZero d).1 i0 = 0 := by
            by_cases ha : 0 < a
            · rw [if_pos ha]; simp only [boPAdd, boPScale,
              hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero,
              hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), add_zero]
            · rw [if_neg ha]; rfl
          dsimp only [boPAdd] at q2; rw [q1, q2]; simp only [boPSingle0, hlt0 a b hb1, mul_zero,
            add_zero]
        · rw [if_neg hb2]; rfl
      · by_cases hc : 0 < d - a - b
        · rw [if_pos hc]
          simp only [boPAdd, boPScale, Nat.cast_mul,
            hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero, htm0, add_zero]
        · rw [if_neg hc]; rfl
      · by_cases ha : 0 < a
        · rw [if_pos ha]; simp only [boPAdd, boPScale, Nat.cast_mul, boPSingle0, add_zero,
          hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero, hlt0 a b hb1,
          hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), htm0]
        · rw [if_neg ha]; rfl
      · have hz1 : ∀ x y z : ℚ, x = 0 → y = 0 → z = 0 → x + y + z = 0 :=
          fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3, add_zero, add_zero]
        refine hz1 _ _ _ ?_ ?_ ?_ <;> (split_ifs <;> simp only [boPSingle1, boPZero, boPAdd,
          add_zero, Nat.cast_mul])
    | succ n' =>
      have hlhs : ((n' + 1 : ℕ) : ℚ) * boZCoeff d i (n' + 1) =
          boEvalPencil d (n' + 1) (boPSingle0 d a b 1) +
            gaussExpect (bivMulT (bivMulT (bivHeat (boMonomial d a b)))) (n' + 1) := by
        rw [boEvalPencil_s0_pos 1 hev hb1 hab, one_mul, gaussExpect_mulT_succ]
        unfold boZCoeff; rw [hhi, if_neg hn0]
        cases n' with
        | zero =>
          dsimp only; rw [gaussExpect_mulT_succ]
          have hz0 : gaussExpect (bivMulT (bivHeat (boMonomial d a b))) 0 = 0 := by
            simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
              Finset.sum_const_zero]
          rw [hz0, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
        | succ n'' =>
          dsimp only; rw [gaussExpect_mulT_succ, gaussExpect_mulT_succ]
          have h := (gaussExpect_ibp_and_ito (boMonomial d a b)).2.2 n''
          push_cast at h ⊢; linarith
      rw [hlhs, bivHeat_monomial_mulT2 d a b hab, gaussExpect_add, gaussExpect_add,
        gaussExpect_add]
      unfold boRowPencil; rw [if_neg hn0]
      dsimp only; rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
      simp only [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2, if_pos hb2, gaussExpect_scale, gaussExpect_add, gaussExpect_add,
            gaussExpect_scale]
          rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
          have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
            have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
            linarith
          have hsq := gaussExpect_mulY2_monomial d a b hab hb1 n'
          have hsc : ∀ q, q = (1 - (b : ℚ))⁻¹ * ((1 - (b : ℚ)) * q) :=
            fun q => by rw [← mul_assoc, inv_mul_cancel₀ hbm1, one_mul]
          have heq1 : gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1) +
              2 * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
              gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
              ((if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) +
                (1 - (b : ℚ))⁻¹ * gaussExpect (bivMulT (boMonomial d a b)) (n' + 1)) +
              ((if 0 < d - a - b then (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0) +
               (if 0 < a then (1 - (b : ℚ))⁻¹ * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                  (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0)) := by
            have hhead : ((b : ℚ) / (1 - (b : ℚ)) + 2) *
                gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
                gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
                if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1)) := by
              have hcoef : (b : ℚ) / (1 - (b : ℚ)) + 2 = (2 - (b : ℚ)) / (1 - (b : ℚ)) := by
                rw [div_add' _ _ _ hbm1, div_eq_div_iff hbm1 hbm1]; ring1
              rw [hcoef]; split_ifs with he2
              · rw [he2]; norm_num1; simp only [zero_mul, zero_add]
                exact boElimB0_sound (by omega) (by omega) (n' + 1)
              · rw [← boElimYNoPole_sound (by omega) (by omega) (by omega) (n' + 1),
                  show b - 1 - 1 = b - 2 by omega, show a + 1 + 1 = a + 2 by omega]
                have h2b : (1 : ℚ) - ((b - 1 : ℕ) : ℚ) = 2 - (b : ℚ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; ring1
                have h2b0 : (2 : ℚ) - (b : ℚ) ≠ 0 := by
                  have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (show 3 ≤ b by omega)
                  linarith
                have hbc : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
                  rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one]
                rw [h2b, hbc]; apply mul_left_cancel₀ hbm1
                simp only [div_eq_mul_inv, mul_add, mul_sub]
                have e1 := mul_inv_cancel₀ hbm1; have e2 := mul_inv_cancel₀ h2b0
                set X1 := gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1)
                set X2 := gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1)
                calc (1 - (b : ℚ)) * ((2 - (b : ℚ)) * (1 - (b : ℚ))⁻¹ * X1) + (1 - (b : ℚ)) * X2
                    = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1) +
                      (1 - (b : ℚ)) * X2 := by ring1
                  _ = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1 -
                      ((2 - (b : ℚ)) * (2 - (b : ℚ))⁻¹) * ((b : ℚ) - 1) * X2) := by
                      rw [e1, e2]; ring1
                  _ = _ := by ring1
            have hc_eq : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n' + 1) else 0) =
                if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0 := by
              split_ifs with hc; · rw [boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            have ha_eq : (if 0 < a then (a : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n' + 1) +
                4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n' + 1)
                else 0) = if 0 < a then (a : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                4 * (a : ℚ) * boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0 := by
              split_ifs with ha
              · rw [boElimTY_sound (by omega) (by omega) (by omega) (by omega),
                  boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            rw [hc_eq, ha_eq] at hsq
            rw [gaussExpect_mulT_succ, ← hhead,
              hsc (gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1)), hsq]
            split_ifs <;> (simp only [div_eq_mul_inv]; ring1)
          rw [heq1, boEvalPencil_s0_pos _ hev hb1 hab]
          set cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
          have hhd_ev : boEvalPencil d (n' + 1) (fun j => cb2 *
              (if b = 2 then boElimB0 d (a + 2) else fun k => ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                boElimYNoPole d (a + 1) (b - 1) k) j, fun _ => 0) =
              cb2 * (if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) := by
            split_ifs <;> simp only [boEvalPencil, boEvalVec, mul_assoc, ← Finset.mul_sum, zero_mul,
              Finset.sum_const_zero, add_zero]
          rw [hhd_ev]
          by_cases hc : 0 < d - a - b <;> by_cases ha : 0 < a <;>
            simp only [hc, ha, ↓reduceIte, boEvalPencil_add, boEvalPencil_scale,
              boEvalPencil_zero] <;> ring1
        · rw [if_neg hb2, if_neg hb2, gaussExpect_zero, boEvalPencil_zero]
      · by_cases hc : 0 < d - a - b
        · simp only [hc, hb0, and_self, ↓reduceIte, gaussExpect_scale, gaussExpect_add,
            boEvalPencil_add, boEvalPencil_scale,
            boElimTY_sound (d := d) (a := a + 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a + 2) (b := b - 1) (by omega) (by omega)]; ring1
        · simp only [hc, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · by_cases ha : 0 < a
        · simp only [ha, hb0, and_self, ↓reduceIte, gaussExpect_add, gaussExpect_scale,
            boEvalPencil_add, boEvalPencil_scale, boEvalPencil_s0_pos _ hev hb1 hab,
            boElimTY_sound (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega)
              (by omega),
            boElimTY_sound (d := d) (a := a - 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a) (b := b - 1) hev (by omega)]; ring1
        · simp only [ha, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · rw [gaussExpect_mulT_succ, bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
          boEvalPencil_add, boEvalPencil_add]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · by_cases hc2 : 2 ≤ d - a - b
          · rw [if_pos hc2, if_pos hc2, bivMulT_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg hc2, if_neg hc2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases ha2 : 2 ≤ a
          · rw [if_pos ha2, if_pos ha2]
            rw [bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
              boEvalPencil_add, boEvalPencil_add]
            simp only [bivMulT_scale, gaussExpect_scale]
            rw [boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg ha2, if_neg ha2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases hca : 0 < d - a - b ∧ 0 < a
          · rw [if_pos hca, if_pos hca, bivMulT_add, gaussExpect_add, boEvalPencil_add,
              bivMulT_scale, bivMulT_scale, gaussExpect_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ hev (by omega) (by omega),
              boEvalPencil_s1_pos _ hev hb1 hab]
          · rw [if_neg hca, if_neg hca, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
/-- All-dimension Birkhoff-Okubo differential system `t Z_d'(t) = (A_0^{(d)} + t A_1^{(d)}) Z_d(t)`
in `Q[[t]]^{m(d)}`, with initial vector `Z_d(0) = e_0` and first component `egfSeries d`. -/
private theorem boZ_birkhoff_okubo (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boZ d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boZ d i = egfSeries d) ∧
    (∀ i : Fin (boRank d),
      PowerSeries.X * PowerSeries.derivative ℚ (boZ d i) =
        ∑ j : Fin (boRank d),
          (PowerSeries.C (boA0 d i j) + PowerSeries.C (boA1 d i j) * PowerSeries.X) *
            boZ d j) := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [boZ, PowerSeries.constantCoeff_mk]
    by_cases h0 : i.val = 0
    · have hie : i = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ := Fin.ext h0
      rw [if_pos h0, hie, boZCoeff, boStateAt_zero, if_pos ⟨rfl, rfl⟩]
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hs := hubbard_stratonovich_egf d 0
      rw [hm0, ← hs]
      have he0 : excursions d 0 = 1 := by
        rw [excursions, Fintype.card_eq_one_iff]
        exact ⟨⟨fun x => x.elim0, fun _ => rfl⟩,
          fun ⟨w, _⟩ => Subtype.ext (funext fun x => x.elim0)⟩
      simp only [he0, Nat.cast_one, Nat.factorial_zero, ne_eq, one_ne_zero, not_false_eq_true,
        div_self]
    · have hne : boStateAt d i ≠ (0, 0) := fun he =>
        h0 (congrArg Fin.val (boStateAt_inj d (he.trans (boStateAt_zero d).symm)))
      rw [if_neg h0, boZCoeff_zero_pos hne]
  · ext n; rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    unfold boZCoeff; rw [hi,
      if_pos ⟨rfl, rfl⟩, hubbard_stratonovich_egf]
    unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
  · ext n
    have hrec := boZCoeff_recurrence d hd i n
    have hlhs : (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boZ d i)) =
        (n : ℚ) * boZCoeff d i n := by
      cases n with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, CharP.cast_eq_zero, zero_mul]
      | succ n' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, boZ, PowerSeries.coeff_mk]
        push_cast; ring1
    rw [hlhs, hrec, map_sum]
    cases n with
    | zero =>
      simp only [boEvalPencil, boEvalVec, add_zero, boZ, add_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    | succ n' =>
      simp only [boEvalPencil, boEvalVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, boZ, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
/-- All-dimension invertible first-order sparse matrix recurrence
`(n I - A_0^{(d)}) w_d(n) = n A_1^{(d)} w_d(n - 1)` with `w_d(0) = e_0` and
`w_{d, 0}(n) = a_d(n)`. -/
private theorem boVec_matrix_recurrence (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d), boVec d 0 i = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d), ∀ n : ℕ,
      boStateAt d i = (0, 0) → boVec d n i = (excursions d n : ℚ)) ∧
    (∀ n : ℕ, ∀ i : Fin (boRank d),
      ((n + 1 : ℕ) : ℚ) * boVec d (n + 1) i -
        ∑ j : Fin (boRank d), boA0 d i j * boVec d (n + 1) j =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin (boRank d), boA1 d i j * boVec d n j) := by
  rcases boZ_birkhoff_okubo d hd with ⟨h0, hegf, _⟩
  refine ⟨fun i => ?_, fun i n hi => ?_, fun n i => ?_⟩
  · have := h0 i; rw [boZ, PowerSeries.constantCoeff_mk] at this
    simp only [boVec, Nat.factorial_zero, Nat.cast_one, this, mul_ite, mul_one, mul_zero]
  · have hc := congrArg (PowerSeries.coeff n) (hegf i hi)
    rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [boVec, hc, mul_div_cancel₀ _ hfn]
  · have hrec := boZCoeff_recurrence d hd i (n + 1)
    simp only [boEvalPencil, boEvalVec] at hrec
    have hf : (Nat.factorial (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hmul := congrArg ((Nat.factorial (n + 1) : ℚ) * ·) hrec
    simp only [boVec, Finset.mul_sum] at hmul ⊢
    have hs0 : (∑ j : Fin (boRank d), boA0 d i j *
        ((Nat.factorial (n + 1) : ℚ) * boZCoeff d j (n + 1))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA0 d i j * boZCoeff d j (n + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    have hs1 : (∑ j : Fin (boRank d), ((n + 1 : ℕ) : ℚ) *
        (boA1 d i j * ((Nat.factorial n : ℚ) * boZCoeff d j n))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA1 d i j * boZCoeff d j n := by
      rw [hf, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    rw [hs0, hs1]; linarith
private theorem steps_nine_iff (v : Fin 9 → ℤ) :
    v ∈ OMA.S_oeis_a271672.steps ↔
      (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      (Finset.univ.filter (fun i => v i ≠ 0)).card = 2 := by
  simp only [OMA.S_oeis_a271672.steps, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_insert, Finset.mem_singleton]
  apply and_congr_right
  intro h
  have hs : (∑ i, v i ^ 2) = ∑ i, if v i ≠ 0 then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with h | h | h <;> norm_num [h]
  rw [hs, Finset.sum_boole]
  omega

private theorem step_support_nine (s : StepD 9) :
    (Finset.univ.filter (fun i => stepVectorD 9 s i ≠ 0)) =
    {s.1.val.1, s.1.val.2} := by
  ext i
  by_cases hi : i = s.1.val.1 <;> by_cases hj : i = s.1.val.2 <;>
    simp [stepVectorD, hi, hj] <;> split_ifs <;> simp_all

private theorem step_mem_nine (s : StepD 9) :
    stepVectorD 9 s ∈ OMA.S_oeis_a271672.steps := by
  rw [steps_nine_iff, step_support_nine]
  constructor
  · intro i
    unfold stepVectorD
    split_ifs <;> simp
  · exact Finset.card_eq_two.mpr ⟨_, _, s.1.property.ne, rfl⟩

private theorem step_inj_nine : Function.Injective (stepVectorD 9) := by
  intro s t h
  have hs := step_support_nine s
  rw [h, step_support_nine] at hs
  rcases s with ⟨⟨⟨i, j⟩, hij⟩, a, b⟩
  rcases t with ⟨⟨⟨k, l⟩, hkl⟩, c, d⟩
  change ({k, l} : Finset (Fin 9)) = {i, j} at hs
  change i < j at hij
  change k < l at hkl
  have hk : k = i ∨ k = j := by
    have hm : k ∈ ({i, j} : Finset (Fin 9)) := by rw [← hs]; simp
    simpa using hm
  have hl : l = i ∨ l = j := by
    have hm : l ∈ ({i, j} : Finset (Fin 9)) := by rw [← hs]; simp
    simpa using hm
  obtain rfl : k = i := by omega
  obtain rfl : l = j := by omega
  have ha := congrFun h k
  have hb := congrFun h l
  simp only [stepVectorD, if_true, if_neg hkl.ne'] at ha hb
  have h₁ : a = c := by cases a <;> cases c <;> simp_all
  have h₂ : b = d := by cases b <;> cases d <;> simp_all
  cases h₁
  cases h₂
  rfl

private theorem step_surj_nine (v : Fin 9 → ℤ) (hv : v ∈ OMA.S_oeis_a271672.steps) :
    ∃ s : StepD 9, stepVectorD 9 s = v := by
  obtain ⟨h, hs⟩ := (steps_nine_iff v).mp hv
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hs
  obtain ⟨k,l,hkl,hkl'⟩ : ∃ k l : Fin 9, k < l ∧
      (Finset.univ.filter (fun i => v i ≠ 0)) = {k,l} := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact ⟨i,j,hij,he⟩
    · exact ⟨j,i,hij,he.trans (Finset.pair_comm i j)⟩
  have hx (x : Fin 9) : v x ≠ 0 ↔ x = k ∨ x = l := by
    simpa using (Finset.ext_iff.mp hkl' x)
  have hsign (x : Fin 9) (hn : v x ≠ 0) :
      (if decide (v x = 1) then (1 : ℤ) else -1) = v x := by
    rcases h x with h | h | h <;> simp_all
  refine ⟨⟨⟨(k,l),hkl⟩,decide (v k = 1),decide (v l = 1)⟩, ?_⟩
  funext x
  by_cases xk : x = k
  · subst x
    simpa only [stepVectorD, if_true] using hsign k ((hx k).mpr (.inl rfl))
  by_cases xl : x = l
  · subst x
    simpa only [stepVectorD, if_neg xk, if_true] using hsign l ((hx l).mpr (.inr rfl))
  have hz : v x = 0 := by by_contra hn; exact (hx x).mp hn |>.elim xk xl
  simp [stepVectorD, xk, xl, hz]

private theorem excursions_nine_eq (n : ℕ) : excursions 9 n = OMA.S_oeis_a271672.a n := by
  unfold excursions OMA.S_oeis_a271672.a
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun w _ t => stepVectorD 9 (w t)) ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => step_mem_nine _), ?_⟩
    funext i
    rw [Finset.sum_apply]
    exact (Finset.mem_filter.mp hw).2 i
  · intro u _ v _ h
    exact funext (fun t => step_inj_nine (congrFun h t))
  · intro v hv
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hv
    choose w hw using fun t => step_surj_nine (v t) (Fintype.mem_piFinset.mp hm t)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hw⟩
    intro i
    simpa only [Finset.sum_apply, hw, Pi.zero_apply] using congrFun hz i

private def rows9 : List (ℕ × List ℤ) :=
  [(1,[-9189,-16100,-2272]),
     (1,[-63,-230,1820]),
     (1,[-62,2075,4892,989,800,801,100]),
     (1,[-61,9244,5405,414,3873,1058,421]),
     (1,[-60,20509,3870,95,8994,803,998]),
     (1,[32769,-12285,4100,-443,65562,262171,163868,-40931,40990,196640,-171999,45090,12323,32804,-73691,30758,-1753]),
     (1,[-255,-446,-58,-1760,-1311,-412]),
     (1,[-766,-317,-121,-992,-4319,-606,-220,-603]),
     (1,[-1277,-188,-184,-6111,-4830,-157,-1499,-538]),
     (1,[-1788,-59,-247,-15326,-3293,-3802,-217]),
     (2,[-762,-569,-246,-2268,-923,-536]),
     (1,[-761,-184,-181,-476,-2139,-154,-88,-279]),
     (2,[-2296,-183,-500,-6107,-4314,-25,-1495,-406]),
     (1,[-1527,-307,-7642,-1113,-1878]),
     (3,[-1526,-629,-562,-2520,-599,-597]),
     (3,[-2549,-372,-753,-984,-4055,-150,-213,-532]),
     (3,[-3572,-115,-944,-6103,-3542,-1492,-211]),
     (2,[-1266,-305,-495,-1237,-148,-274]),
     (4,[-3825,-304,-1262,-981,-3540,-19,-210,-401]),
     (1,[-1264,-365,-1492,-595,-337]),
     (5,[-3823,-558,-1580,-2258,-145,-528]),
     (5,[-5358,-173,-1899,-978,-2769,-208,-207]),
     (6,[-5356,-427,-2282,-1744,-15,-398]),
     (3,[-3563,-1321,-464,-847,-78]),
     (7,[-7146,-233,-3112,-974,-205]),
     (1,[-1128,-487])]
private def cf9 (s : List ℤ) (j : ℕ) : ℤ :=
  (s.map fun a => if (a%64).toNat = j then a/64 else 0).sum
private def row9 (i : ℕ) := rows9[i]?.getD (0,[])
private def ix9 (j : Fin 26) : Fin (boRank 9) := ⟨j.val, j.isLt⟩
private def cond9 (i j : Fin 26) : Prop :=
  ((row9 i.val).1 : ℚ) * boA0 9 (ix9 i) (ix9 j) = (cf9 (row9 i.val).2 j.val : ℚ) ∧
  ((row9 i.val).1 : ℚ) * boA1 9 (ix9 i) (ix9 j) = (cf9 (row9 i.val).2 (26+j.val) : ℚ)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem coeff9 : ∀ i j : Fin 26, cond9 i j := by unfold cond9; decide +kernel
private theorem bound9 : ∀ i : Fin 26, ∀ a ∈ (row9 i.val).2, (a%64).toNat < 52 := by decide +kernel

private theorem split9 (s : List ℤ) (hs : ∀ a ∈ s, (a%64).toNat < 52)
    (u v : ℕ → ℚ) :
    (s.map fun a =>
        let j := (a%64).toNat
        ((a/64 : ℤ) : ℚ) * (if j < 26 then u j else v (j-26))).sum =
      (∑ j : Fin 26, (cf9 s j.val : ℚ) * u j.val) +
      ∑ j : Fin 26, (cf9 s (26+j.val) : ℚ) * v j.val := by
  induction s with
  | nil => simp [cf9]
  | cons a s ih =>
    have ha := hs a (List.mem_cons_self ..)
    specialize ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    have cons9 (k : ℕ) : (cf9 (a :: s) k : ℚ) =
        (if (a%64).toNat = k then ((a/64 : ℤ) : ℚ) else 0) + (cf9 s k : ℚ) := by
      simp [cf9, apply_ite Int.cast]
    rw [List.map_cons, List.sum_cons, ih]
    simp only [cons9, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    by_cases h : (a%64).toNat < 26
    · let r : Fin 26 := ⟨(a%64).toNat,h⟩
      have p (j : Fin 26) : ((a%64).toNat = j.val) ↔ r = j := by rw [Fin.ext_iff]
      have q (j : Fin 26) : (a%64).toNat ≠ 26+j.val := by omega
      simp only [p, if_neg (q _), h, if_true, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const_zero, zero_add]
      simp [r, add_assoc]
    · let r : Fin 26 := ⟨(a%64).toNat-26,by omega⟩
      have p (j : Fin 26) : (a%64).toNat ≠ j.val := by omega
      have q (j : Fin 26) : ((a%64).toNat = 26+j.val) ↔ r = j := by
        rw [Fin.ext_iff]
        change _ ↔ (a%64).toNat-26 = _
        omega
      simp only [q, if_neg (p _), if_neg h, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const_zero, zero_add]
      dsimp [r]
      ac_rfl

private noncomputable def walkVec9 (n i : ℕ) : ℚ :=
  if hi : i < 26 then boVec 9 n (ix9 ⟨i,hi⟩) else 0

private theorem walkVec_fin (n : ℕ) (j : Fin 26) : walkVec9 n j.val = boVec 9 n (ix9 j) := by
  simp only [walkVec9, dif_pos j.isLt]

private theorem sum9 (f : Fin (boRank 9) → ℚ) :
    (∑ j, f j) = ∑ j : Fin 26, f (ix9 j) := by
  let e : Fin 26 ≃ Fin (boRank 9) := ⟨ix9, fun x => ⟨x.val, x.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.sum_equiv e (fun j => f (ix9 j)) f (fun _ => rfl)).symm

private theorem h1_nine : OMA.R_oeis_a271672_R1.H1 := by
  obtain ⟨h0,hw,hm⟩ := boVec_matrix_recurrence 9 (by decide)
  refine ⟨walkVec9, ?_, ?_, ?_⟩
  · intro n
    exact (walkVec_fin n 0).trans ((hw (ix9 0) n rfl).trans (congrArg Nat.cast (excursions_nine_eq n)))
  · intro i
    by_cases hi : i < 26
    · rw [walkVec9, dif_pos hi, h0]
      by_cases hz : i = 0 <;> simp [ix9, hz]
    · have hne : i ≠ 0 := by omega
      simp only [walkVec9, dif_neg hi, if_neg hne]
  · intro n i hi
    let r : Fin 26 := ⟨i,hi⟩
    let t := (n : ℚ)+1
    change ((row9 r.val).1 : ℚ) * t * walkVec9 (n+1) r.val =
        ((row9 r.val).2.map fun a =>
          let j := (a%64).toNat
          ((a/64 : ℤ) : ℚ) * (if j < 26 then walkVec9 (n+1) j else t*walkVec9 n (j-26))).sum
    rw [split9 _ (bound9 r) (walkVec9 (n+1)) (fun j => t*walkVec9 n j), walkVec_fin]
    have h := hm n (ix9 r)
    rw [Nat.cast_add, Nat.cast_one, sum9, sum9 (fun j => boA1 9 (ix9 r) j * boVec 9 n j),
      sub_eq_iff_eq_add] at h
    rw [mul_assoc, show t * boVec 9 (n+1) (ix9 r) = _ from h, add_comm, mul_add,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [← (coeff9 r j).1, walkVec_fin, mul_assoc]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← (coeff9 r j).2, walkVec_fin]
      dsimp [t]
      ring
end FCCNine

theorem OMA.solution : OMA.R_oeis_a271672_R1.H1 := FCCNine.h1_nine

