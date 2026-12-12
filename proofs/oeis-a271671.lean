import OMAStatements.S_oeis_a271671

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/239292
-- Specialize the general moment pencil of shubhamphal to dimension eight.
-- Each row has been cleared of denominators. State zero counts unscaled walks.
-- The second task is a local annihilator of arbitrary twenty-step trajectories.
-- Its certificate uses http://www.koutschan.de/data/fcc1/fcc8_rec.txt

namespace FCC8Interface

def H1 : Prop :=
  ∃ w : ℕ → Fin 21 → ℚ, (∀ n, w n 0 = (OMA.S_oeis_a271671.a n : ℚ)) ∧
    ∀ n : ℕ,
      let u := w n
      let v := w (n+1)
      let t : ℚ := ↑(n+1 : ℕ)
      t*v 0=t*(-112*u 1-168*u 2-28*u 5) ∧
      t*v 1=-v 1+t*(-4*u 0+21*u 2) ∧
      t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) ∧
      t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) ∧
      t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) ∧
      t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) ∧
      t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) ∧
      t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) ∧
      t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) ∧
      4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) ∧
      4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) ∧
      4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) ∧
      3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) ∧
      3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) ∧
      3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) ∧
      8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) ∧
      8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) ∧
      5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) ∧
      5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) ∧
      12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) ∧
      t*v 20=-16*v 19-7*v 20

def H2 : Prop :=
  ∃ p : Fin 21 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 109) ∧ p 20 ≠ 0 ∧
    ∀ (n : ℕ) (z : ℕ → Fin 21 → ℚ), (∀ k : ℕ, k < 20 →
      let u := z k
      let v := z (k+1)
      let t : ℚ := ↑(n+k+1 : ℕ)
      t*v 0=t*(-112*u 1-168*u 2-28*u 5) ∧
      t*v 1=-v 1+t*(-4*u 0+21*u 2) ∧
      t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) ∧
      t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) ∧
      t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) ∧
      t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) ∧
      t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) ∧
      t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) ∧
      t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) ∧
      4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) ∧
      4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) ∧
      4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) ∧
      3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) ∧
      3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) ∧
      3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) ∧
      8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) ∧
      8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) ∧
      5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) ∧
      5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) ∧
      12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) ∧
      t*v 20=-16*v 19-7*v 20) →
      ∑ i : Fin 21, (p i).eval (n : ℚ) * z i.val 0 = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271671.main := by
  rintro ⟨w, hw, hstep⟩ ⟨p, hp, htop, hkill⟩
  refine ⟨p, hp, htop, ?_⟩
  intro n
  have h := hkill n (fun j => w (n+j)) (by
    intro k _
    exact hstep (n+k))
  simpa only [hw] using h

end FCC8Interface



-- Credit: @DoyeonKim3604

-- Adapted general moment equations from https://github.com/lefttosolve2/open-math-agents/pull/239292 by shubhamphal
namespace FCCEight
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
private theorem steps_eight_iff (v : Fin 8 → ℤ) :
    v ∈ OMA.S_oeis_a271671.steps ↔
      (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      (Finset.univ.filter (fun i => v i ≠ 0)).card = 2 := by
  have hr : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  simp only [OMA.S_oeis_a271671.steps, hr, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_insert, Finset.mem_singleton]
  apply and_congr_right
  intro h
  have hs : (∑ i, v i ^ 2) = ∑ i, if v i ≠ 0 then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with h | h | h <;> norm_num [h]
  rw [hs, Finset.sum_boole]
  omega

private theorem step_support_eight (s : StepD 8) :
    (Finset.univ.filter (fun i => stepVectorD 8 s i ≠ 0)) =
    {s.1.val.1, s.1.val.2} := by
  ext i
  by_cases hi : i = s.1.val.1 <;> by_cases hj : i = s.1.val.2 <;>
    simp [stepVectorD, hi, hj] <;> split_ifs <;> simp_all

private theorem step_mem_eight (s : StepD 8) :
    stepVectorD 8 s ∈ OMA.S_oeis_a271671.steps := by
  rw [steps_eight_iff, step_support_eight]
  constructor
  · intro i
    unfold stepVectorD
    split_ifs <;> simp
  · exact Finset.card_eq_two.mpr ⟨_, _, s.1.property.ne, rfl⟩

private theorem step_inj_eight : Function.Injective (stepVectorD 8) := by
  intro s t h
  have hs := step_support_eight s
  rw [h, step_support_eight] at hs
  rcases s with ⟨⟨⟨i, j⟩, hij⟩, a, b⟩
  rcases t with ⟨⟨⟨k, l⟩, hkl⟩, c, d⟩
  change ({k, l} : Finset (Fin 8)) = {i, j} at hs
  change i < j at hij
  change k < l at hkl
  have hk : k = i ∨ k = j := by
    have hm : k ∈ ({i, j} : Finset (Fin 8)) := by rw [← hs]; simp
    simpa using hm
  have hl : l = i ∨ l = j := by
    have hm : l ∈ ({i, j} : Finset (Fin 8)) := by rw [← hs]; simp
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

private theorem step_surj_eight (v : Fin 8 → ℤ) (hv : v ∈ OMA.S_oeis_a271671.steps) :
    ∃ s : StepD 8, stepVectorD 8 s = v := by
  obtain ⟨h, hs⟩ := (steps_eight_iff v).mp hv
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hs
  obtain ⟨k,l,hkl,hkl'⟩ : ∃ k l : Fin 8, k < l ∧
      (Finset.univ.filter (fun i => v i ≠ 0)) = {k,l} := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact ⟨i,j,hij,he⟩
    · exact ⟨j,i,hij,he.trans (Finset.pair_comm i j)⟩
  have hx (x : Fin 8) : v x ≠ 0 ↔ x = k ∨ x = l := by
    simpa using (Finset.ext_iff.mp hkl' x)
  have hsign (x : Fin 8) (hn : v x ≠ 0) :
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

private theorem excursions_eight_eq (n : ℕ) : excursions 8 n = OMA.S_oeis_a271671.a n := by
  unfold excursions OMA.S_oeis_a271671.a
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun w _ t => stepVectorD 8 (w t)) ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => step_mem_eight _), ?_⟩
    funext i
    rw [Finset.sum_apply]
    exact (Finset.mem_filter.mp hw).2 i
  · intro u _ v _ h
    exact funext (fun t => step_inj_eight (congrFun h t))
  · intro v hv
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hv
    choose w hw using fun t => step_surj_eight (v t) (Fintype.mem_piFinset.mp hm t)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hw⟩
    intro i
    simpa only [Finset.sum_apply, hw, Pi.zero_apply] using congrFun hz i


private def ix8 (j : Fin 21) : Fin (boRank 8) := ⟨j.val, j.isLt⟩
private theorem sum8 (f : Fin (boRank 8) → ℚ) :
    (∑ j, f j) = ∑ j : Fin 21, f (ix8 j) := by
  let e : Fin 21 ≃ Fin (boRank 8) := ⟨ix8, fun x => ⟨x.val, x.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.sum_equiv e (fun j => f (ix8 j)) f (fun _ => rfl)).symm

private noncomputable def w8 (n : ℕ) (i : Fin 21) := boVec 8 n (ix8 i)

private theorem aux8 (n : ℕ) (i : Fin 21) (u v : Fin 21 → ℚ)
    (hu : ∀ j, boA0 8 (ix8 i) (ix8 j) = u j)
    (hv : ∀ j, boA1 8 (ix8 i) (ix8 j) = v j) :
    ((n + 1 : ℕ) : ℚ) * w8 (n + 1) i =
    (∑ j, u j * w8 (n + 1) j) + ((n + 1 : ℕ) : ℚ) * (∑ j, v j * w8 n j) := by
  have h := (boVec_matrix_recurrence 8 (by decide)).2.2 n (ix8 i)
  rw [sub_eq_iff_eq_add, add_comm (_ : ℚ), sum8, sum8 (fun j => boA1 8 (ix8 i) j * boVec 8 n j)] at h
  simp only [hu, hv] at h
  exact h

set_option maxHeartbeats 2000000 in
private theorem recurrence8_0 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 0=t*(-112*u 1-168*u 2-28*u 5) := by
  have h := aux8 n 0
    (fun j => 0)
    (fun j => (if j = 1 then (-112 : ℚ) else 0) + (if j = 2 then (-168 : ℚ) else 0) + (if j = 5 then (-28 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_1 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 1=-v 1+t*(-4*u 0+21*u 2) := by
  have h := aux8 n 1
    (fun j => (if j = 1 then (-1 : ℚ) else 0))
    (fun j => (if j = 0 then (-4 : ℚ) else 0) + (if j = 2 then (21 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_2 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) := by
  have h := aux8 n 2
    (fun j => (if j = 2 then (-1 : ℚ) else 0))
    (fun j => (if j = 1 then (32 : ℚ) else 0) + (if j = 2 then (64 : ℚ) else 0) + (if j = 3 then (10 : ℚ) else 0) + (if j = 5 then (12 : ℚ) else 0) + (if j = 6 then (10 : ℚ) else 0) + (if j = 9 then (1 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_3 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) := by
  have h := aux8 n 3
    (fun j => (if j = 3 then (-1 : ℚ) else 0))
    (fun j => (if j = 2 then (144 : ℚ) else 0) + (if j = 3 then (64 : ℚ) else 0) + (if j = 4 then (3 : ℚ) else 0) + (if j = 6 then (60 : ℚ) else 0) + (if j = 7 then (12 : ℚ) else 0) + (if j = 10 then (6 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_4 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) := by
  have h := aux8 n 4
    (fun j => (if j = 4 then (-1 : ℚ) else 0))
    (fun j => (if j = 3 then (320 : ℚ) else 0) + (if j = 4 then (32 : ℚ) else 0) + (if j = 7 then (140 : ℚ) else 0) + (if j = 8 then (6 : ℚ) else 0) + (if j = 11 then (15 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_5 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) := by
  have h := aux8 n 5
    (fun j => (if j = 1 then (-4 : ℚ) else 0) + (if j = 2 then (-6 : ℚ) else 0) + (if j = 5 then (-1 : ℚ) else 0))
    (fun j => (if j = 5 then (-24 : ℚ) else 0) + (if j = 6 then (-15 : ℚ) else 0) + (if j = 9 then (-6 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_6 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) := by
  have h := aux8 n 6
    (fun j => (if j = 2 then (-12 : ℚ) else 0) + (if j = 3 then (-4 : ℚ) else 0) + (if j = 6 then (-2 : ℚ) else 0))
    (fun j => (if j = 5 then (-16 : ℚ) else 0) + (if j = 6 then (-56 : ℚ) else 0) + (if j = 7 then (-6 : ℚ) else 0) + (if j = 9 then (-4 : ℚ) else 0) + (if j = 10 then (-8 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_7 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) := by
  have h := aux8 n 7
    (fun j => (if j = 3 then (-20 : ℚ) else 0) + (if j = 4 then (-2 : ℚ) else 0) + (if j = 7 then (-3 : ℚ) else 0))
    (fun j => (if j = 6 then (-96 : ℚ) else 0) + (if j = 7 then (-56 : ℚ) else 0) + (if j = 8 then (-1 : ℚ) else 0) + (if j = 10 then (-24 : ℚ) else 0) + (if j = 11 then (-6 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_8 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) := by
  have h := aux8 n 8
    (fun j => (if j = 4 then (-28 : ℚ) else 0) + (if j = 8 then (-4 : ℚ) else 0))
    (fun j => (if j = 7 then (-240 : ℚ) else 0) + (if j = 8 then (-24 : ℚ) else 0) + (if j = 11 then (-60 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_9 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) := by
  have h := aux8 n 9
    (fun j => (if j = 5 then (-6 : ℚ) else 0) + (if j = 6 then (-15/4 : ℚ) else 0) + (if j = 9 then (-2 : ℚ) else 0))
    (fun j => (if j = 9 then (-15 : ℚ) else 0) + (if j = 10 then (-5 : ℚ) else 0) + (if j = 12 then (-15/4 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_10 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) := by
  have h := aux8 n 10
    (fun j => (if j = 6 then (-12 : ℚ) else 0) + (if j = 7 then (-9/4 : ℚ) else 0) + (if j = 10 then (-3 : ℚ) else 0))
    (fun j => (if j = 9 then (-8 : ℚ) else 0) + (if j = 10 then (-27 : ℚ) else 0) + (if j = 11 then (-3/2 : ℚ) else 0) + (if j = 12 then (-2 : ℚ) else 0) + (if j = 13 then (-15/4 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_11 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) := by
  have h := aux8 n 11
    (fun j => (if j = 7 then (-18 : ℚ) else 0) + (if j = 8 then (-3/4 : ℚ) else 0) + (if j = 11 then (-4 : ℚ) else 0))
    (fun j => (if j = 10 then (-48 : ℚ) else 0) + (if j = 11 then (-23 : ℚ) else 0) + (if j = 13 then (-12 : ℚ) else 0) + (if j = 14 then (-7/4 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_12 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) := by
  have h := aux8 n 12
    (fun j => (if j = 9 then (-8 : ℚ) else 0) + (if j = 10 then (-8/3 : ℚ) else 0) + (if j = 12 then (-3 : ℚ) else 0))
    (fun j => (if j = 12 then (-32/3 : ℚ) else 0) + (if j = 13 then (-2 : ℚ) else 0) + (if j = 15 then (-8/3 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_13 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) := by
  have h := aux8 n 13
    (fun j => (if j = 10 then (-40/3 : ℚ) else 0) + (if j = 11 then (-4/3 : ℚ) else 0) + (if j = 13 then (-4 : ℚ) else 0))
    (fun j => (if j = 12 then (-16/3 : ℚ) else 0) + (if j = 13 then (-16 : ℚ) else 0) + (if j = 14 then (-1/3 : ℚ) else 0) + (if j = 15 then (-4/3 : ℚ) else 0) + (if j = 16 then (-2 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_14 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) := by
  have h := aux8 n 14
    (fun j => (if j = 11 then (-56/3 : ℚ) else 0) + (if j = 14 then (-5 : ℚ) else 0))
    (fun j => (if j = 13 then (-32 : ℚ) else 0) + (if j = 14 then (-32/3 : ℚ) else 0) + (if j = 16 then (-8 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_15 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) := by
  have h := aux8 n 15
    (fun j => (if j = 12 then (-10 : ℚ) else 0) + (if j = 13 then (-15/8 : ℚ) else 0) + (if j = 15 then (-4 : ℚ) else 0))
    (fun j => (if j = 15 then (-15/2 : ℚ) else 0) + (if j = 16 then (-3/4 : ℚ) else 0) + (if j = 17 then (-15/8 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_16 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) := by
  have h := aux8 n 16
    (fun j => (if j = 13 then (-15 : ℚ) else 0) + (if j = 14 then (-5/8 : ℚ) else 0) + (if j = 16 then (-5 : ℚ) else 0))
    (fun j => (if j = 15 then (-4 : ℚ) else 0) + (if j = 16 then (-19/2 : ℚ) else 0) + (if j = 17 then (-1 : ℚ) else 0) + (if j = 18 then (-7/8 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_17 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) := by
  have h := aux8 n 17
    (fun j => (if j = 15 then (-12 : ℚ) else 0) + (if j = 16 then (-6/5 : ℚ) else 0) + (if j = 17 then (-5 : ℚ) else 0))
    (fun j => (if j = 17 then (-24/5 : ℚ) else 0) + (if j = 18 then (-1/5 : ℚ) else 0) + (if j = 19 then (-6/5 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_18 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) := by
  have h := aux8 n 18
    (fun j => (if j = 16 then (-84/5 : ℚ) else 0) + (if j = 18 then (-6 : ℚ) else 0))
    (fun j => (if j = 17 then (-16/5 : ℚ) else 0) + (if j = 18 then (-24/5 : ℚ) else 0) + (if j = 19 then (-4/5 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_19 (n : ℕ) :
    let u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) := by
  have h := aux8 n 19
    (fun j => (if j = 17 then (-14 : ℚ) else 0) + (if j = 18 then (-7/12 : ℚ) else 0) + (if j = 19 then (-6 : ℚ) else 0))
    (fun j => (if j = 19 then (-7/3 : ℚ) else 0) + (if j = 20 then (-7/12 : ℚ) else 0))
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [mul_assoc, h]
  ring

set_option maxHeartbeats 2000000 in
private theorem recurrence8_20 (n : ℕ) :
    let _u := w8 n
    let v := w8 (n+1)
    let t : ℚ := ↑(n+1 : ℕ)
    t*v 20=-16*v 19-7*v 20 := by
  have h := aux8 n 20
    (fun j => (if j = 19 then (-16 : ℚ) else 0) + (if j = 20 then (-7 : ℚ) else 0))
    (fun j => 0)
    (by decide +kernel) (by decide +kernel)
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  dsimp only
  simp only [h]
  ring

private theorem h1_eight : FCC8Interface.H1 := by
  refine ⟨w8, ?_, ?_⟩
  · intro n
    have h := (boVec_matrix_recurrence 8 (by decide)).2.1 (ix8 0) n rfl
    rw [excursions_eight_eq] at h
    exact h
  · intro n
    exact ⟨recurrence8_0 n,
      recurrence8_1 n,
      recurrence8_2 n,
      recurrence8_3 n,
      recurrence8_4 n,
      recurrence8_5 n,
      recurrence8_6 n,
      recurrence8_7 n,
      recurrence8_8 n,
      recurrence8_9 n,
      recurrence8_10 n,
      recurrence8_11 n,
      recurrence8_12 n,
      recurrence8_13 n,
      recurrence8_14 n,
      recurrence8_15 n,
      recurrence8_16 n,
      recurrence8_17 n,
      recurrence8_18 n,
      recurrence8_19 n,
      recurrence8_20 n⟩
end FCCEight






/-!
# An integer certificate for the order-20 recurrence of 8-dimensional FCC walks

Source for the recurrence: http://www.koutschan.de/data/fcc1/fcc8_rec.txt
The 21 input integers are p_j(B-15), where B=2^704. They determine signed
polynomials of degree at most 109. We compute integral multipliers backwards
for the twenty blocks of linear equations. A digit test and a coefficient
bound justify Kronecker substitution for every row identity.
-/

namespace FCC8Certificate

open Polynomial

private def B : ℕ := 2^704
private def H : ℕ := 2^672

private def spread (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => x + B * spread x d

private def good (x : ℤ) : Bool :=
  let y := x + (spread H 110 : ℤ)
  decide (0 ≤ y) && ((y.toNat &&& spread (2*H-1) 110) == y.toNat)

private lemma bp : 0 < B := by decide +kernel
private lemma hp : 0 < H := by decide +kernel
private lemma gap : 2*H-1 < B := by decide +kernel

private noncomputable def digits : ℕ → ℕ → ℤ[X]
  | 0, _ => 0
  | d+1, y => C (((y % B : ℕ):ℤ) - H) + X * digits d (y / B)

private lemma bit_mask (a b n : ℕ) (h : a &&& b = a) :
    a % (2^n) &&& (b % (2^n)) = a % (2^n) := by rw [← Nat.and_mod_two_pow, h]

private lemma split_mask (y d : ℕ) (hy : y &&& spread (2*H-1) (d+1) = y) :
    y % B ≤ 2*H-1 ∧ y/B &&& spread (2*H-1) d = y/B := by
  let h := 2*H-1
  have hm : spread h (d+1) % B = h := by
    rw [spread, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt gap]
  have hd : spread h (d+1) / B = spread h d := by
    rw [spread, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt gap, zero_add]
  have h3 : y%B &&& (spread h (d+1)%B) = y%B := bit_mask y _ 704 hy
  rw [hm] at h3
  have h2 := congrArg (fun z => z >>> 704) hy
  change (y &&& spread h (d+1)) >>> 704 = y >>> 704 at h2
  rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h2
  change y/B &&& (spread h (d+1)/B) = y/B at h2
  rw [hd] at h2
  exact ⟨h3 ▸ Nat.and_le_right, h2⟩

private lemma digits_ok (d y : ℕ) (hy : y &&& spread (2*H-1) d = y) :
    (digits d y).eval (B:ℤ) = (y:ℤ)-spread H d ∧
    (∀ i, |(digits d y).coeff i| ≤ (H:ℤ)) ∧
    (∀ i, d ≤ i → (digits d y).coeff i = 0) := by
  induction d generalizing y with
  | zero =>
    have he : y = 0 := by simpa [spread] using hy.symm
    rw [digits, spread, he]
    simp only [eval_zero, Nat.cast_zero, sub_zero, coeff_zero, abs_zero]
    exact ⟨trivial,fun _ => Int.natCast_nonneg _,fun _ _ => trivial⟩
  | succ d ih =>
    obtain ⟨hm,hd⟩ := split_mask y d hy
    obtain ⟨hv,hc,hz⟩ := ih _ hd
    rw [digits]
    refine ⟨?_,?_,?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, hv, spread]
      have e := congrArg (fun z : ℕ => (z:ℤ)) (Nat.mod_add_div y B)
      push_cast at e ⊢
      linarith only [e]
    · intro i
      cases i with
      | zero =>
        rw [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        have := hp
        rw [abs_le]
        omega
      | succ i => simpa only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add] using hc i
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rw [coeff_add, coeff_C_succ, coeff_X_mul, zero_add, hz i (by omega)]

private noncomputable def poly (x : ℤ) : ℤ[X] :=
  digits 110 (x + (spread H 110:ℤ)).toNat

private lemma unpack (x : ℤ) (h : good x = true) :
    (poly x).eval (B:ℤ) = x ∧ (∀ i, |(poly x).coeff i| ≤ (H:ℤ)) ∧ (poly x).natDegree ≤ 109 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hv,hc,hz⟩ := digits_ok _ _ h.2
  refine ⟨?_,hc,?_⟩
  · rw [poly, hv, Int.toNat_of_nonneg h.1, add_sub_cancel_right]
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hz i hi)

private lemma vanishing (p : ℤ[X]) (he : p.eval (B:ℤ) = 0) (hb : ∀ i, |p.coeff i| < (B:ℤ)) :
    p = 0 := by
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | _ =>
    have e := congrArg (fun t : ℤ[X] => t.eval (B:ℤ)) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C, he] at e
    have h0 : p.coeff 0 = 0 := by
      by_contra h
      have dv : (B:ℤ) ∣ |p.coeff 0| := by
        rw [dvd_abs]
        exact ⟨-(divX p).eval (B:ℤ), by linarith only [e]⟩
      exact (hb 0).not_ge (Int.le_of_dvd (abs_pos.mpr h) dv)
    first
    | exact h0
    | rename_i i ih
      rw [← coeff_divX]
      have b : (B:ℤ) ≠ 0 := by exact_mod_cast bp.ne'
      apply ih
      · rw [h0,add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right b
      · intro j
        simpa only [coeff_divX] using hb (j+1)

private def Small (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ i, |p.coeff i| ≤ c * H

private lemma plus {p q : ℤ[X]} {u v : ℤ} (h : Small p u) (g : Small q v) :
    Small (p+q) (u+v) := by
  intro i
  rw [coeff_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i) (g i))

private lemma minus {p q : ℤ[X]} {u v : ℤ} (h : Small p u) (g : Small q v) :
    Small (p-q) (u+v) := by
  intro i
  rw [coeff_sub, sub_eq_add_neg, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
  rw [abs_neg]
  exact g i

private lemma scaled (c : ℤ) {p : ℤ[X]} {u : ℤ} (h : Small p u) :
    Small ((c:ℤ[X])*p) (|c| * u) := by
  intro i
  rw [coeff_intCast_mul, Int.cast_id, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

private lemma shifted (c : ℤ) (hc : |c| ≤ 16) {p : ℤ[X]} {u : ℤ} (h : Small p u) :
    Small ((X+C c)*p) (17*u) := by
  intro i
  rw [add_mul, coeff_add, coeff_C_mul]
  have e : |(X*p).coeff i| ≤ u*H := by
    cases i with
    | zero => rw [coeff_X_mul_zero, abs_zero]; exact (abs_nonneg _).trans (h 0)
    | succ i => rw [coeff_X_mul]; exact h i
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have b := mul_le_mul hc (h i) (abs_nonneg _) (by norm_num)
  linarith only [b,e]

private lemma bound_ok {p : ℤ[X]} {c : ℤ} (h : Small p c) (hc : c < 65536) :
    ∀ i, |p.coeff i| < (B:ℤ) := by
  have hgap : (65536:ℤ)*H ≤ B := by decide +kernel
  intro i
  exact (h i).trans_lt ((mul_lt_mul_of_pos_right hc (by exact_mod_cast hp : (0:ℤ)<H)).trans_le hgap)



/-- Expand signed integer coefficients stored in short blocks and evaluate at B.
    This is only a compact representation of the input. All further checks
    are on the resulting integers, including the coefficient bounds. -/
private def block (w : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | t+1, u => ((u % 2^w : ℕ) : ℤ) - (2:ℤ)^(w-1) + (B:ℤ) * block w t (u / 2^w)

private def pk0 : ℤ :=
    ((B:ℤ)-14) * ((B:ℤ)-13) * ((B:ℤ)-12) * ((B:ℤ)-11) * ((B:ℤ)-11) * ((B:ℤ)-10) * ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x4f5437d4cd85c00000000000000 * block 523 20 0x5515badbedd5864b3da3ac70936642c5b8d1beb2db33e75936b6e0557991708e87095fab29de2230bf5f5514805906691460092aeb4a6068a4ad40636d5b06ac20a31969887d9cfdd636a05f86d36065ec0f1aa6d33200202e53cdc57d3cd44719e0018b919c43f9718044ea206bab22cbca4cb12c5338ccbb8f115faf0553689126f603ec732970588c0d3eb0f5a4e0d14b15f63c854635a65a00c9c0db02f87af5451a1d0ed3987bce64a2c81adff7b17d93e0eba0a116e07ffc9877735ce119eb2882f7a90c644ac9b7dcab903053b834aaf3ebacf89030883a429f8247321d708350cd4a771a1870bb29167181637d6ed1f62ec65f1b5942a696534468524bdfcc0fb82aab2249ad88d679703f40fbd6e2245920331a669ccc6184be0623c87fc4d810c44afb25c216859533457a33c636d7cf8420d5c0f7b73d6d6faceda539fba403fd0842495b767e8c3ebda31a066c9feb8136ccfe5a34ad273cbbf95d90b872fdb048f6211fb0e9848daa90f923913f7eb9d49a8afa3d370a045cb6a55ca9724783e78e0e40bb84f9c05a8c5a4207cf4b8c574ada0204eb27e28a213bd5c5e0eacd20ee1988140d9d92127c924991aba5c96c3a6b15b2b1f7eed4e21643b23d516b01cc4305ed233eadfb011178bb0c3a734a455ac257a78201a4be573074b21ba3d39fc5352240e6efa074a51d314788af0e379243b40dc7144d507b3aa8e62af6265875b400c9c64172cd8a9f0d98b5f9734b04dec876ed9b3a0150fd0dc04c5196cbffdb7946a6c7b7246d1487b0f6f0ad132638a6257f25dbbbecaeb3867ecf62360fbebac00d668dd6cf17156c7a140799709b8a80f6a3a114c5bb9dbfeb3db64128aa541f6eb6834a6614e8644de7942e8ba28051173b2321e318a0b33750c2f8e93f7894c0014908618b902f269f1b67652b16b7fe7d300d63053df0f3f0d6c69ff47071f73e9a8ce51e4c560e0785310bd1eb5875eb9b3667f2b6fea4f9147580f05951d070003f650124c3e13f0ef35211b5297a959778f59bc8ca20fc349cbcbb987ad4bcfe7a9e0157981c3afc0ed56d58183e4206917968b7b4896e6d1804d556693cc3d00008e45478d12caf3b1492077b58d58292e7af408d0da53ad3051ed01de01056ac1de52f356cb54e23478c026eb508c01e5c4aa2ebb83c8c3112a099499ae6eabc000102aeb6dcb4db08706c46b1b27b617d63dde9f0cdcaa738c288a429d9ae040973718ef08fea6604e6f700b2bb4540be01c76d3b1eb35530ade2c12e46e28f4e00001f5aebd04ce449aaa040bdc00d18e4cff6a1d8ec44c436c9e702365e9fca3ab1843dfa4a9ea8fbce4884597c06e745253a955d86567016dfc174f76f3e11ce000004025c7dfc3b3c18bf9d998004a18bc203806bad663005c28a675a44b9a23822b18ea26982643a3a3ede0bd23ed42e1f89114a05c27acd730b575b1455776700000080c42eef935ba66251c8048f21662221748e8d9cef569db27c73f04fdd5c591c664174c52ecf940c068b949a802e0dcd2a89a572d1e07910c18b8fd18e3500000010056c4d7b5869d688d7cc6d6be738c65fcb9994b694569823b92107ec44c5ab65da9a84c9f62016b4fe224da1d59d9ff1b25b5c25816239c48ecd50cd53000000020006b29d3bdac662d72a375b278e8a733b9723fba79a64c412b5a2b91021d09c939ceff76039f288d7ecf2ac5d4e0c2716d146c75a1cb81ffedddfc5d90000000040004d060865b59223f9270ccd67f2338729e96c3d89a951172b892f516f5c1179fb6d74412a845f378bdd2fd37cfc15b2a022e90d94e47e3b0b760aa0000000000 + (B:ℤ)^20 * (
    0x1a7167f199d740000000000 * block 540 17 0x7fff3f6c674d0a6fa75648575f5df3769d1bed434e62d4d726a086aa6e69e4289e68a43b6be6bec446c78f76ef2929115679c97287865b2fcf77188c8b8cfe87b3427578000601819b2242e4062e0bbeb5148a90eb02cdc48af4350af4e6d83fd17bc01e94821ecf72fcb11780054f3220938f0f219f565d812f186cfe8bc5b2397ea6f4911c4380079a092063c1f28ce37d85c0fc27660d587151edc649574dcc8787a02e7d99579eacf8afb6873da69b1c6ce8e799556aed331695955a813708e1be2ca48ab10488d6c7ffebba1cabab169f73fcdae75ee62ca1566172461afb0222b508725fd6208954e5f176188f80087498f128c28425f051e838c1c3c539ccf9b1dc542d7bc58c108f1ab57fc66d05916fcc4c6dcaf125b42cb55e4e219c31504a75e2ca74c8e4200f2024e7557831481d0b7183b60c79b0fd33ab89fb8a7a66ffc5481712358030ae4daebe3434e7fe0e7c0497714de1f91a1e055bbc0a064bc3772319f30313deb997c951d8758cc7f2472acad01dbed1250d0c02973df8ad4d00ace27d8ec4f0c80b6703cf7c12d6859c81267b642abec6d2699ea43dd3363da49e3156c7857eb8fa12d44b8ec6927f83c54b617a3a73e88d4e2c00d8e366f8633e5fe20ccdeca5055ae68052375d695fe400e58816c76791b79253122944340fb558de8863159a855b0fa37e22f33294fda8b83f664aa84ea643ff2ab0801b897f448f4db72b070be65abc708ea657a0ed7737b96eca407c3459c058847ba7e982a54d24d60be5e41d563390d425b01d6d860a8260738703f6138986fca9bf9b024142bd7b59655279e04d762e9b0cc58256c936af2e777faa200781491d9803e8d11c97ebee803470869246ae902e80f8a52804d07d6256b22f1e86ac57c65f66ff12815acdfaf2e24dc27b02f6786a525fbe58842316cec77f82817e0086e35ec36ba7caf5318ebae8e3db5ce6a3a7527b35277c5778bdfb296268bc4276eb6c708a522dfde2690f5f9b8e5c3e80ca50a8bff57f6ce45415d822dedc43025b5009b20af9372edf7f7d373ad4d33d24d4b03ab845d6cb4eacea3653a465a6ce8ae94a47032992c09c45b65d8ff46e83767ee78e42ba062890c4458824bf9687fbfd3adc007fe0dcb793b9338032460d541940cc45a3e14787b87050628264074977284c26529b9a94140e3452a3725ffe966794320719ab4142fe86f65e810574fbd6b23adf77c0043df7dc03fada1f867c1680033d0ae2daf680f2e1bc7d18449ff492c13a730f12dfa5a15f6eb6eef4ab1568bbf545c3a098ca472d495526cd47875a89b74770339138005d1bb7ba3c0d2467b7b5dbf52f821d7187268aae9bf9b450ec86859e735556f560713823071595f49dd7c0749c001a87fef1b62fa7a511b064c45815580b3297d800000d4358f21ade1abfb7edc10acb9d5c5757a647d1c50ebe21b9b6a0698372bb594596716800f56e7d16f2dd23a9a48a2e6f8d9bcebdd7fef44727ff041e345475ccfda000e2e8b922ecdba2282119e4097159b3baaededa46e6e0c9c1c123210a07145fab02880d537bcd5c22113772f000f786b78084e9dfab0fc26eca65e337a2e23e6ab760000 + (B:ℤ)^17 * (
    0xd38b3f8cceba0000000000 * block 523 17 0x3ffffff481fb149ee30060ae610fe69b6fbb83a2bcfa2ec6bfbeeddcf54d5d3811ff9395aecec63740d0c2440f8bf2b879b0d3e839a18f346965ada2c85b7836a8c7fffffb64a0c86c1fd77aceedf3ff9cc629272196faf1cecf09238cebc13bbda7f72f660188d61d06a90a6dcd19db83c99fad77651f4576f5ef6e7651de21aea959000003256aef6dfa3bcbe03acae9572648982102de58705b6868caff4223133f80e40acb6b3d516819ea34c3aa5c8ea055b42012d4e61d8a78fe0ae305c87183ca2000021c15795aa690f5dd8031673c84f11f66ec9df2bb2f823e269a4f4488bbd75bc061b351b571a5e0ef81110e10af7959ca29cd7e0c5d7705a0b05c9942d980e3ffff6e8a962a27fc39d02c1eff2f7324d3bc8310dac0c91b6efa425febf902d71144458fc44f8280b45a92066968c1104abf5655fc99b2826fead77dea074c32807fff5e2f7b0eaa0b8c87cb584efa97740dd2962cb6a4c71e61652c5dd75553ab1db77669784afb479d322df84507ad7422cce5c3ca14e31809be677636a7586b1e10000c790309bdc075b976561d27bb2776e19931dfc616cf57dcf300bc8d739553a34073e11493a1ae69a505b2c5508cd72726b028a019178817951ede89c286864a0023fbcac570c8d0d3ef78bd70d18c0b9935ffd59c3c879686c08c3f7b265876dffc5912ec0c4e8612d1a40fa25afd0c0fb5fd5376b0a2bafa87bd6b156df6b0cf4001f6f41d992f74aceb0970ba8d184771ede996bc7fce3eb2dfc2c893f4b637b7223e669846bafca800fd9a7877b660aa5dcf1167998d46151ff6a287a8a89b7fe7fa01b5141261012ab1109ee92b2e899c8f64d89ce069595ebe26269ded84bf49755281f13b7ca9b609e8dd4c64091970a35ab4cafe7fcc2cac03e6402bb5aa5d34ff0cab08d0bc48fabd7126b0ab62659fa044eea1b265688e3945138eed98ccee28534ccda0dfcb85d57972d238d536b40eb61de7e7207d6f7385b48cf0e9d4e20c60ba9ce62882070f8539d6cff0695e294a16d3506571cc9d245bd21c6f5f6ca29565c6578179787c26ee9f2e2ef8823dbd5747ee81f00e44715d3f617c55e45023bc2caa1048c146563c31a1d58e45c95c71ef36947e263b1b7c7f99512c195234820384dfa3c18f40f4ed611f1adffa2be52561790b5aa779ec5cc4bf7e5e7430b3fc6f54d97c9fc728ce0a2a9143546be2813de22d9eb298a7a7a64c82b131e5860b0e38fbfbc0be180e61bfd1302c8b5b3c562377e2f1925e6c2be4ed3e0147966b64cb9f63f57f14314a7c5925af39e2930fc37604c4a1c2405a69daa64eb0f344557a5e8d829fd4c65078bf59d21f588a667f8ba85e186758da98c3994fc9e78a75a4e767d9dc749232bd2d15352ddb63d669c5cc3ac4e52b5feb025b39a19c2e9b8b23b19c85e3d0bc245a69363716dda659e6bb92d34fe99956c061378c2a9bdb87ff38e7741e47ad91c101d673d620866883235223d96c13fc55af808d78ff644ca4ebd09a835525bda8cbf2f5367b5e1917ff415e02b786399be9f019a18e78ece71c9e6 + (B:ℤ)^17 * (
    0x4f5437d4cd85c0000000000 * block 490 16 0x7fffffff9feaaf78157a72452ce2c3989732f971c9ee95b2056f7fb8e98d8fae27a5eafe8c8a804712b17d271a021ed1b8775919d0e7e711ec5a1288af5fffffffb973e3f53d9edf9036c9b2134ae99f94bf171b2411a6e2aca8bddf899de86179fe28e2e2a0581b838704c045f8eed7650a031af4da7783962c18000000b24c28dd84ce3e7aa6bda728587252a1b51162e6da42d86a15ba4c34630c7650d49ae05e9990b3a51edfc3dcf5b8c85b534b7a4565a36f2991fe000000c0e28d2eab7385d4318d2fa26969b835d59177077562a7a42f6be996e61a6362f11e172479416dd8b5e51b03a8626d9d542a3a3286551b414d4e7fffff316437f73ac13b10d745596c8858b46cbb961e5cbc9f5436ec53ea9d666b3047d5d6e310eae88226f81e64e2bb262e26f476800204cac232535adffffec7e0586210feeeaca745c4764e8b0c2707b0ddc543c911d11a2eca00ca29805d37c895247081f783870db5b974016f3ed512bac3be95e9eac375e800004b785253d260a0a5126987d983f0e3479a66949119786d1527542721ee7fe4e7a987c3544990163e96a6c30f14bcd4b59e5447157587331d648b620001049ad59af6aed25f099a84460522dca5dcaa10d23c673679381da22de994a77b88fb1055217df5e83e88284046e859f689acd11c2fcb8da02c79188000b4e1bc1c1b8da72c2681d2f25c7cf58f555f4bd6789c7383d1f8047eccca0f4f6359a26e4f8a560097fa3d2257a3fa476ba94b890b6a078564a614a000581a346f7fabfa7f3a79cb37816e6308cb2735ac8903a05257171e05f934d1f943b0c32479a575aa8b61a3bacabb19e92aa77746f7ccd77d8db585e7fefa5515f5ea9f7f2caaa60e828e30176284f5d166ec0e75f06717367d2422f50d7ce6565e6e53ee9f702b723323be5876a2a5d8421f32568155ba4be5fddb744622f4e71f48a65892819135e38a91ee25267b3399193151c68bd72b225b2c783e941fd840ca6e6a5974723e02947f93018aaf9de2494a296b7b7f4538b2b5c52c1f36927a0e1d01fdec7d73092bf940cee619594761c38e709291653a4b5d8a370f8582308e07f0a10c810256d77ed110250907f911162253061a1fa32c69ebeca8632daf3e9118f06b7f36563841281dee29dd847883c2f677ad291622ad97c296a5830707d39a28b26e3486fe677b2bb7c2476c59e37149b049447dd22d18bf45fee4e25db177ca22750b548db1c0fb4ed0974282ebee74b13db06ee311b3e2e740b49367b088d57d42df693ec58a2086b4149d7b3539e95a570c3f901b308520e3f907e2bfbf139ab4c44f001a9f9b8fafa0232718493cc52b7777e802da813a42c2b421330cc4ee246b243521 + (B:ℤ)^16 * (
    0x113c2448dd326e9a1e0000000000 * block 435 10 0x20000015a925e8a8b69a0fd010697f350a75c1ce1df0b08f9998851b1258164803e739472d3ffc709a123a57d08356335f99bc8112ea53ffffbd49fe90f7dcdff91e76ee19909a39708fdc8f9e914ca8e815a2d84532a6a1c5b26b2fd0d4ef1040d8ec771cf0f3561e1db55a9e7fffead1f5c11bcf7ca2275d3d34698d897a73d759fb19165a9d11dffa825da9675297f3bd8ed02f437bf5d8bcc43a7b3ecd1c04b3ec5000357b51afccc86ec5c8f3713021fb66c0bab711fa349ab471ab2a63b9c7c72741bdd4b4557949c0af4758bc1ce2eb4d578ad4c8bf5a0016ab1f11b2db5ed9d7baf999a0030248f47a7e095872319b533ec5f71a51eecb46e482e1c0a5119f38b7e8ae028981eada77ed3f81bfe2214f428a9108554ddbe5341fc7b0706ae7f96fa5ad2e8d85cedb78ef3c126ce28ac78fe816c5f583d8e22b121eb18263244f8be8d7e8043b861ac78debfc4ebc503a5592b11862c7e7931b52a21585cb7e7b9a3ad036081ec955b9061fcb85d53bd3f8425963b8e9afb45908e7f42e25058115531f3244b865b4c45d8c0f6880e7e3ae58afac92abe8fdd8ebba71085ce593a5a86915d7ba119c9f70e55496d814b50209ee19a28a7e5734fdc8fa1fcb764a0038ec99250660f90e87f5b6542a3ac44b27ffa0b9bcee24318c879f3fdc3a80ab2d940703de73839010ed45ddb9f1c5e1c815aa49c26ba1a52c146b09cd356df752286d3a0402c450164116c18b4a87fc2ff646415eda03e31dd4b3 + (B:ℤ)^10 * (
    0x17c35f4c24d51caedf8a1825ab35680000000000 * block 361 10 0x1ffffffffa22f6a3d982ba8da09e991697790c51878f98e31bda65456d2c0558f4dbaff84df832dc4911fe31c21000000066bbc717658c398a681b7795b5af1be6f3a3cb30887d90d4638b36bb6b3a674a8c2997a5acc71a782008000001b76408e1acbec53f9498260f53b01b81248a2d23460ce8033757b5bf7c9401a53b4b543ffbf31b032443ffffed00573b333f5be0b9005032d5c91a3a25c49a7de44b06bdb060b4108f04911da3920cb9cdd60233afed21ffffa2c6aadde8b3318d73d822ae8bd06563f28778d6f3bb892ed85ebb681968a89b6805a6c746caa880f324f100037213aa4a0d62a9f1052b6743ae68ee46a156531f79e0c9d93b740a13c6ff40e85bbcea15dbd67c82dbb4d0800b71332aca373c5d9c7796b36a715bf5381966c5e300d9b3c99caefcc51098ec09b6c2c24f9c519232f546883f8b4d7e85f5f498958232e3e8f325bfb9b162cf86e5a6431593577514345aae060df0ffb431f1afc3c5a6c54c1f0cd882d01796ebcbeddeca3359bcc3bdf7835264eed3d594edcada354d61e8f39df49031fd8cf3e283b2bd333b02b9cc833d1e15807cf3f496e9d1486ab4c97d0ba82e4cf29adebed14b92d2ac015dde74acbfcc9a64144c34c + (B:ℤ)^10 * (
    0xe0fcfb763477fe436147f820613b464871a66dd6334de8f58ac124f932d2a90000000000000 * block 182 6 0x7fffff6b44972b86e843336bf938d6482f274c177fb2020000bbab494c66de15e007a69dc3a7e4bb66a3d4e4ac07ffa9d3b321c6ef13a67dd15b87607cbbfb904193bc55200b51296a38b5b9e3db4c7d8821721b7b7b065b7bf4c0839cbebc534603ee985eb1591764c12027f5dec153fbb8e33a5ae64cd2e3e7f266197fe3c8b1d3379832b67d2db)))))))

private def pk1 : ℤ :=
    ((B:ℤ)-13) * ((B:ℤ)-12) * ((B:ℤ)-11) * ((B:ℤ)-10) * ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x1115a68f9400000000000000000 * block 530 9 0x19de0ab01268f59949fdb063c3bfab17d8bfa50472924900bd2abfa2e2733a6a6a53260116664b696b9673ed778f36cbbcb79139e774195e265c5caa562207714762fd19b1848e930b46e8a7fc8aa0193d03463547b4ad426f54b4a18c1ff1cd36e319ecff8f087d2977380065586a8f2d3cf56990a6069d94129a66d971ba2bffd3c697ba2bf098da88ad9239a05d7fc11d4a7180b51ea2480ed839b5e76374fa8c950f4cfbc75822a955249f8b446d2dc196ab6d636623492900000bd1d41af2e32de02befe8709525ffdef5b8829e559c4c3b1ebf5f64649a3a5204f8ee0defb96a8bcd55c9b750576e3997b9e0b3c914786b37bf0baaaf71171c362edc9f6deb5a2163b972f9a02036b51be9138e930a9732f833f58882d9a443cb5e89683a78f00ed1417cc704a4054686210cdde97a6e2ef0de2255a8b3efc6875681b36fd5253b6a0db26039cc400844b9c2a5fd9d4bb2800906f991e6fa8f2a667f2abd484a53d73fc1e286493a04ac1e5f67c8ca37c86cbb41721cd71410a9eda70eeed0d5e49bf92f656debbc66800203e993b3374c33d14d951ecf4f7e8c1606901060e6fbef76c5d90abeac44d6f21feb2e8d71b7652db16b934f86379d88251e18f64cf063a798b8f89ef13175f48000800919e546d525508b8b41239c635a41042a1bb4c97166ab5669d4dd2e2e2ed8b064ac80b150b7282f5a3d40f7bd221eee3dfc8a1a28947f2b3780b20b305db600002000e1567aa8055d8788365d405fd43fde1d522e12c041de0077501e5868d690de879097c920961e4812270b5e123621ccaa76b59e275b7a9732d70e3b75358000000 + (B:ℤ)^9 * (
    0x30989b320000000000 * block 567 24 0x7fde7ea4b89da33bdef309f0b80869af8253404d938beaf6a9e1a87a8bffa015f0883ff498bab4c574b7d9a4a0761666849eb150da09209940d997044867626550c75f834c7630ff800e4c28cac3cc96d6a5ed8e591de0bae912a8def4171f2554b18fa90e6108e30fc9638815c517f83af45bb0281982d90d9f9252e4a3fe743d11b5455476c23a1f0896b3a6ee024901400fd6fd9f3a0d3768a371b34879949e81754710af20e990e9956c0e3f0f6ac3a1d1168c51d47f74a7e5e43cd2ad7ebf2de7283e76a4b87d6b4a5cb28b8f770c92911d2c0c283aa535b49af87de7b963698ed52cdace4119c062b0949a000c121598f84282c24719b387fdf9e478a6e805d8dee5d7e900b18f4b1d5d82ec26f198a8b165055b8f2036de87e88835f369815f5eed5acc23ac11b64cf6fd6909d3db15ab5265b89fa401e137a02570dc42ba74ee59b691c1a420eaaa9520ed6787ef422e274f8bf8d98bd4201be1c3f1a73a0f31d0247d70bba02ae769a4c06bf45a78871c9a28cdacb67a436f89dc62ee32f840e48d33c52f4b236d8e77e839dafbd92996557d3e73eb3e839632eef9f01467743c2df01e8c203b8213e6e2bee94450bf8017a6f3c234c78cd3c0ee8542477e0b39e5e80bd587c9edbc7f5e4772d35b56024c9fe08eaf210b59daea79d8f97c31a70178bf537eaae09a88e3b0496b242fbd00fb57a6ce055b4d734a3984399b7559c4faf26ffb8529de068e8d9c88176d1e6305cb8fb4de89b8404b98f7b9d2b695f0cc68145a8992a3d5e1c168206f13b5ce40883a103a04ac22119cb07683d672777bee780f564e171a44382984b2b7e741addd50ddc9096de575be04f0000b7f39b9feb9112e7a1eb2f94e9dd1a22cc7e7324236ef12a5f600b5f434c4445c13ae3a2f241ab159bc8eb82307f13797d21712c022e0bfc0f9901efa6eb2e35fd110c3744ac4ff8759926edd7b7c32354f3373f9315eb3b8ed7522bf2c6b64cc0172311cb48c19c0dbe74db0204d8f3d23fd4e1595f0ca7f2e2e9755c4c35ea578511b6329147ba23f7183d35fd1ce2f04a0a9cc89e140b7fdf20f268f2893e7f4a449b334b970056abd52a0c5803e11b7cb9c565aa645d03595dc89a501c4a2f8642c8f40f499154178a4ccb9444f17e4f9b075642ab49061c7c750a85bfc184ea83e5056bd3dc91d8ece88e1c00cc566a605d29cd60543a0fbf01cd5a69c715d69797eaa17e761f727768bf9f58facafb795913c285238a71e32d598ccc5c45d9bb633bd276de02f4c4886e978c989a7e6e96c000ce670691162b46fa8c01aca9de967e31d5bf8e3d45abbd64ba9705b97ebf92f62f8631704d1e6443738fe0c4bd23289d5f0caf6bcc46b400107aa4586dff395c5bfbe2c63180005a0582b17f1ff213ed3a197d58fafb2f670a7088c32eb0f91e26cfb609f532c2878e7b5e76f12ebb154104c7dd5e3c3f124076121356a645f72d5ef899163c18c7b05b1e24800365a0de3ac4d81c8ac2c24212b64941a84770d1a3ac4afab4386eb3fe39728bdb8f74e6f31d68ec5b1cebcde2f4754dbffb8c4806a858a71a70bec8f4196b2d0f8fca63caf8000e872d86f9077601dfd5d44ddc124eeb2d4e4f290bdb2be4a43b44298dac1cb1c9b917b56ad8bee80c97b5d38c3a32e7e6c6ff54759adb771ba78a1b3e3bc52f7a890d9d42a00017932abf3f7d9e6d0ad6ef8172be70e870b91f8addff3902af6a1102f23edc2443b835b9986173372c3f64f8f43e5068917a7f632da41859a911c1bcc56bb5602ebcc76cf580000b8909bb2b0ca0d01292c4078054b4417f63b72c72829503ff6136facf45225c2c5a81594dc2cc7e3cc6ddfc591244961d2028a285e4ce7bb466f0babc0be66df03a1bbbce8000163b811378a88aac9ca8712669be9aaa7539365d83ec887a36032c5fa9863f38be9369a676b09f895a023aa743b33983984a5250620cff0beb64577d1341fc9ca830e169cc0000af9663c2619a40c196a8d28c3a6b00f0d13f6bfdfc842c1fecd8cb8d4375f0873ef12cba9440e618c8e1b443a96bec137556d8874d3370326b0912dc873f05e157fd8e0ec000019e3bd7934cfe471176a0663fbc3810a1fd49aa513c5f824270f19daf9d527c0d7da53a993f8458e160f0873d92727f3104b3c5506b3677873c0f4f579847a41a9780b8c5000001d15955df584134c2554a2f44d4f692a2db891caaf5cf0ea59416e9e2c9d3a234a60a3a685f2ea16fb062f48bcc1863a64d904412ee41cbdf17585c5fae1b989075f87eb00000028c0a4e9e9fda22740f4b9c938de6f968bffd8f22e236bdf1755db1ff213feb9bdde4e4f307e6833560158423eaf045ae10115c4e16da6adcae54d919d622e9630db6cc4000000 + (B:ℤ)^24 * (
    0x184c4d99000000000 * block 560 20 0x7ffffffe6ed69e9291eeade926900db7c6aeec9836340bc063fdbac259ba95d7e9c261cc42085c2198430fceef7386d9cf1661c06650413ab91152cbdfe43a972794676981bc7ffffffed9d180de5c399d983a703693ec3f8b00894b77105d79e0f229e8bada635eb4f88c8f79bd6eb8657e6dabfe3d844abd25bbf9912ed86d6d5f35c0db50c98b0ec1b9448000001f50db901c731a75f83891b8813996db367119a693127c6673ee6a79d7a869c7586b6e007023f6cf78687738fe1b11dd8828df31ab7b1a4eafa080aec5285ec0d22b888000003144a8ace17c8f9ba468552e082ea9162f960b427ba1955002e9c6a0f3e38975c306d0187b74d2f924f2baad88b0c4b2ba515294b186f6539daa7fcf9f52b5653725c27ffffe279e147a8a0fd19778e026d1caf9c178f6bb6d6f2df0610d2f2c50300770d2f96069ada09cdf4fb45209e74e2ea2bca9ca85b320bbeaf88a96c8234c75a5954e6946147ffffbb80fe253da93528351170dbdb747e327f69cae90a542b8e83720d1a4b924cdad8cdbeb6fd6dc8c64cd50aa5828bb6f67ce887c7b5c4aa3f09ad7372d53e58fcf53eb6c80001578af1d5c434a674bfd178e16bf1a170521cbd476dd6b567e2c9e5ee5bcba8d8e37437f337a7a294446cf96b7bdd1218184059f283363a65f55ca00a049411f403128588000435ac637f819a6576ba456f43127ac1cf748093a4de16b1ef7dd33f252a8668f8bbaa02d74359e2344f5fe4a24ec2600c07849250f90ede01c81356429ed6697341646237fff42eff5bff2d34a4ace6edbf5a534f215c9b15f60db06251b678febc2b16c79c0c8a9c6d87ff9e08f2e086aeb34a5bbe6c92ca78e07af3994cdc9fbdba97510faeeaf234e7ffcedd77e97e920f761eec46a371adfd7796ddec90c30f95661b20e05f12428b583775a5e6ba2df93251dcda468a5b45127c97d51e56b4024a336828624eb76d040af18982b8004cbacf9b4842f03edcea78bc288cec815f1d086f8ceaaed7a9adae5d02d08521c09dec92545811f3f14a2bae252850232e47498f0e2abbf3e09fffb8e30e30056fbcc602c801a694a23408fd5b60ef4dbb3dbdd9ce8723f561875eb8cfca231673e85b5ad4bf48c82b16b6f888c7aecd8e069212f78c5e0f38f35607f32b8bc954e88276d392703ec506b7fe69d08e74162c9089aea96f4fd5214a2588d713ad3e857aaf1df82a56386f492162a51191f17368e36a8045b30e9635d6d9589b30fdb1943ce835195baa262e07318b671307f5b1a247fbb2737bfb4efe7e46f3f2a82024b9c278e95f3d39f1d61aaa608e2ae3113d3a97313561e78fb97887aa8096e87234ab5604a03eb34dbe59530bce4f09e21feab8b80ba701b41aa41f001a9b0c36321c54c88a8969c58f9a4fca692068de6fcb6118c7ac9abc58910db7e433775515c248ae0325dd44b2c484f44581be722103c402ef4e88bc07e8311b260b83ef5eff42d7e7eeac59e105018bdf08217638c2f2391a7f01bbeb8e7f4d788d02384e443d60a90f388e3bbbae05568f4203eb20ea416b6b5d93048cf1f853993bc77ad9816057ae330afd7a4c2b191627fd2f74b9a42fb8dbe4f2ad8a9cc7b08bfd3d828029abde8a3c1a2eeedf9d8d888dc56efe0a184dc104e35ec446734ca7b9cb696c75e9e704f57837e8f06d2c013be057b3157f998e11a7b5b4c243eae6c031325f9201ce4c505727c807191bf7cfac30b07a7cebda2c8da3c885f674520b8961942001b9bc9e80bceced09f1d0d494a2dff372db296dff000239ddedaeb5b4395faa2d9e91fe4265a67c2a35029f341ce37c41ca782151203a29ad80a67a93d3206fa738c11343c0a3d0734f1dd4002fcbf4ddb2481b9719d204061fc091c42264699869c4013eb3c76b16d7ff65c0047a1a9f6a380d92b3536f028c4be926bc6be14adc48e04bb74d05f3cdb1c629e8221aa8be368 + (B:ℤ)^20 * (
    0x30989b32000000000 * block 524 14 0x80000016d818d480a5876da9077a3d759ce312804a014102b30b9fbf4c708a3615460c5097c5f0964492964c0bf723062d07ce6cfbdb314ce03050ecadbb4d1a7358000000c45437358901981e65e1aeca991930fa1f18b6fee2df6787dd1efdf47d5d69b61681cc2d30227ca8afb8ece174e1020c281e93e3d91a32bdd3047e112bfc7ffffe6bd85355b5e29558f04f6d18b89250a63710ebea239dba8f0de5f52cbadb87e9272606f35e434ceeb327ff00910302927111f10d975291c2d40d818997a9c7ffffe749fc74facdcd224ecdca17fa01148617001032fcd7b804257f16798d88f5293d29ac05b98adcb194697ce7695e28cb905e02b31345979701dbb0701ce15e80000bfa384dd73dfa8058ebe124af51f3b8d5a02c114efd5c1c65480ea0282316ad97f7fcbdd57b70181a591fcd092c1b75a97414ebfdad1e20c8de8a7c487bdcc80000eed3c48c591c4debb648b2f86e5a4db01f89a3facc43678aa1a4a77cbd645cadb155bd3306c2d3e08035862bb49322a940e4d7f653901aa67303476d15edfd8000b22a0ef2eba9fec381acbab1714bf56cdbea5031d44bfbec52f02fa6b902f47514bbed485ba2cda47a21710eb1df1b926a38a88dbdd53ddb3dccb191ec370c680029e633e0a152a4a851ccb5164a383507792fa64caf32c1b6f53f08b273425ab381ade35bd5f4c43121d2ae65cba9744807a9d288c2cc600c5c8f74b04636ca697feed88ad155c59ba75b54bdfb195160cdfa7e825d595ce4c277fe6ff5d4411193c22e9db5d2165444b70400861f0210b5ebf631efe0bc333491710f3019c67ad487f7ff776abf64dcfaf0ae38227922314c76f0a07854b22735c6292650821e4021e2085ebe00611428b67ca5ca7ae65f9140b992a6c1fca3f3e53ddae3cb1a5e18a17e8ea52f4373518788b0a13e60864a2b9bdf11e3e660026787a22c75e57766e7b06b045bc924389573a85cbd1560e3a51ed7ad5a1a7f52f1fa8a4a2ff1701e721c88a49d6c169aed2a5868c8b5d3b5ef8abde349f4fd8df6817cc6b09ca263546bc196264ed66014ab195c30ee4649f090b5c257520a447986268651dbc3a6c2158e75ecb2ebb9ff3e740bcac40df00d0095529af3cfe94bed4120505007871fa89460fbcf4bb63d9eaccdc2c6bc1ca2c626337795e11d499a7f914188c4dd222852f0dc23871e8c35f7483e2bf0ecccddd9d2b8abbc67bd9d48b4dd04dbea1085b21bee1fd23c01b4ead33e28f69cf0faed8db8709f415cccb061af511252fcc83a7f22ea12 + (B:ℤ)^14 * (
    0xc03391cf41000000000 * block 483 11 0xffffff3e3c08b0bcbac8a338c1b07a17d9e82405001ebbe23be93b986590a51cd015100bc0173352fa19c456e3c1e7d7820978ba810ea7e27845e128e00000023dae98503035a4a62c23c6d80b955546ebb03a6d9330fdffc3171109a73a47d51dff65b5438dccdd2b31efe1d4509aa9427c2984d556df1bb4000074206ef846cb211c93de6e517f4b34a0d1030015efdafe2554693f80c4f86ec0419438b16c2cd2f9882bf9d920e2521e0b6870d827222ec764d38000195b4c745ec5167d48174caca58de1e29713f8f697d0c7c17e29528b46353f08cdcb991c7e56de16e6c13eed3aa1c6e6aad1a03d5fb7d78e93128fffcb2b146098765e0fb291bde5c1361c81ae9365129318e28f6fbab6c4e84b41307aab41442a289e501ca1d22064f05150785a8e04359cc562d8b58dffd2348d82f2313d3af493ceb1332d6429fbd25cdd999eb8a69e5ec207f9bfab74fc25af1bd12e64af81b2263d80a088e29687fe48eb75e28ba7fb90401234d3673e5a560f655f21d9efff9be1de9c99452b3ae6513006b9b223973b5403ada22c2511d890a579e73e2aef4b2810057a6ff71dde1e054c1eb82b4ddc104215901ef83681aa830cd8b900d524dd69a583642a03fa112bb43ad9220e2d46e328eb11725283c3c5bec13a1a56ec4e6b1f7e4d3cec2f3cfbe02b1098d27d080fef21396b22143328182b365960dbe9ab674ec21a13fd76522ab767aba374ba2498ac0b46e023b386fe3cafb568782319ef8b6a0505ed4f11ac61052881860c75bbfb1f9c4310bfe0805a1a7350a516de3ffb50afa7cc64790a92faa18d5f1653f1306f0bb424e440590ba4a48b8b9fb3d399227375896da18a521da098835b4b6856e48cfefc8b044f504d4313b26e33451d769ae96040f2d46477b6bb5b7c95e34cba5ae5aa39433a71d452 + (B:ℤ)^11 * (
    0x60d980f6cc282f1cfe000000000 * block 422 8 0x7ffff880f175d27d66c1f33ea26dd9af0edd14024b581074c713956193f3e2647398f54e5ddfd5fdb4e4f740a3c65d06d8d40d0281ffff02dde9fccb5464a30eb010d1f645289e5752386ee81d8186bcf55bd2852b1d3dcbae6e072a718e16fe35581ff8925057c504080046149590b80bf361b4c454544b4ccd840ae56cd6b83a8e6e06bc6f8142152ff3cebad717ae653b8d7c46cb6506aa294c8a71b3a003d4a5400bf436bd782a31e8b667a6d2157de38ffe79fcc79243c9317cd19c71d05a773fb33faaac0265e738359632a14e1a1ac27e4c095c834320608750aa304029624c705ccef72b871aa9b8b35514e8a91b910056601ef5369316cf5006ae28a73c2f0e1566f4f5f92ee9c12adc5d80d3272cd0ec96862900c2f4209c9692fb661ca391f93a43de14bb301159a3f88527b78de584c6843863a51cc66f7bf30e8ae158fbc7befc2ac2b7ac44d68496b50be0ccae304489190bb61f656b2338c6004b72e1358d23def235193ec3f8e9914c1b7b595ce22006e0d11e4df3b50d8a43159131e2c6d6c7dd68658f61ef4d55cd6ca2b1fb9b1cffeb688b25336d95eb33ddefa18300 + (B:ℤ)^8 * (
    0x1bbd1ab98dee93df5107de77d87df34a20000000000 * block 337 6 0x200002cd2fd3d329383ce6f50ce70197c2e09eed62c835b675568609310a4aafd77b691541958a1650a0500008df5b31ac4d3c7c208ecc3be307d6b3434a854d24b5f59d4d3fed14960a6843b7091911030a486367ffb3d68e354e6f4f0053a00c5fb8f60175a78269c3e0f7d1cdffd2898b94b9cb90a442ea614563dbdd2bfd80b9044843bfde9f8bd9dc06f6000efd17b77d7d5283ac9064f4bb79067f104d23a184e28f700c4bb20e68368bef1e2b25ef759d150ddb3a5364c88d0af28924c4d8c25723459fa716e47674e39144e2fe282981201d7ca7ca6e9ef29caf5bc25be75a95590a2aaf48a87bb705393fc4cd631800dcef5bdad2c6bc431d + (B:ℤ)^6 * (
    0x19d79f67b09029e1ef1c2f538992b2633d0d5b9c417ea5ce36ed5d087a800000000000 * block 206 6 0x7fffff6cf633d6b2b15786a94a1ae4f56ffb5b8d685be6e682020000e9767118a210d26461ddc3528093934938194352c4162407ff6a71bf2869517f6ea84e59ec28df4fcc5eb7c61443923f2d202bdf52d2980d459238079519b05c2063033fdfa20668473efc7da8522cad9f47975e5c46b410e920439791e268a13691f10b9809f514d6eca6fdf91cff7f8d539c0ab342a3099cfc285a3aa55))))))))

private def pk2 : ℤ :=
    ((B:ℤ)-12) * ((B:ℤ)-11) * ((B:ℤ)-10) * ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x26572753800000000000000000 * block 533 7 0x1fdf529ba835ba4787c6349e8c5d7199620debf572d06c8abd72a8380b76147bb191d650de83c7af8d7ba1ce386e8626a6dc2f6fae43a26ca6c0a5189a699d4210d3d733d5a83b354a181bd01cebc946878878b8d9d954900b52f6b66fe26aec7db75951e8db5143625c42927fbfd38c9f3852352cc8f6523cbbfc0fef35e8c2ae7a1ffa5a6fc9023f4afeff87762586e76049af26099f5c034c3dc20685f3a5c5186efaa39f1641a5e82f95f32c9b3fa0e50847b4eb3a9c764054fc9b8219b82f74de9cb1166e0c6b4881c863d9128a621aabe0931eb2fdefb766cf93a635a1cce2cbd641314a351b1c781c4872fe618835e84b93be33657fc0ee2be2dabaa45ab4a6ffc003dfb936fd03d9cba9540315a69b30a16d7bdfd08f8e2d4175b75922029890d7543596b75d5806550e8b6b687095a26953bd73ff979fb53b1ae32e392caedb9ccfac7288abb221401ff543760face68c7b637634772e819b6de8177273aa98789dc34d7b9a3dc2287bf241afccf9c322c6aed69093cc637e0ed1f4d1d22f8ee1764353e3a89362c1e45000ffdd2cd62d93213f0326c667627802f22f0a9716e666caaac9f79ce389811c2e6ca568b2dacf071eef8da3d9873633e25682f73e0e0f5538199356f96c14bf8080000 + (B:ℤ)^7 * (
    0xac5660000000000 * block 580 23 0x7e9701a018c193d1fa18019b26d52174d53c863f62f7b4e40791ac8884476f4f45ec0e130e4014f51211033202ee4634f4e86318dd607b3f3fcff6741f6074afbc0e3d5ce90a8e4a6807d738c5a841a2dacc2ff8cfe64c577d085219a4060b60a70af6fb536c22a57e62e5861392ae54a71f176daf8ef7aab0d5dd2c1587f0451222484ee8af02ee3cd633ada38b7fd3fb8562f2389653dbf4e72c0821ab2c469b81d9962014e4a8d2bc5e2a6dadaeda9271afc6af53865d98a4277238982cd91c907951ce0f2000201cac670145a60d1a90be3b9eede53aa33813e3ca78f27d0e4e1af1f0765f90fda1ee2a3213b937438520278e03d19def2d179c84be4b9f564195931bf8642824b7bb2560a679f4e3f131945d79ce319eb12a2ece2691aacc22716dc5dc971a5adf3bc3a5d491327223c62d06892d78aa25f35b92713d5c1aa590bef11047b388f59fae0aa35d1be448e22741a672a3bc6e912359e5f02e7572b3de221a2915294dc7589c9b4688be20b123082127eccc09a03a3cfcd75f7eb834a36371f7871ca38feb6eaca930ffc805fc6bcbda13f1b977beb9a555f83061de911f6eb6bde1a7074194772d64ff8b409ab49093051d42058739daa05a3c2640b5cf9d9597f76f020d456a8d35334a844e3594ad2b0c07243760512e27fbbb81fa8e782acfcb784553485aa11acedf8265e1c909ab4accdd0a0fc7d9a494985d4b59c934dd7e03384c14e43ca825ff8ec398a30968f918359aabca5966e35706a73f922fae63063abd5b33000d6df5151b63f445607575cd7a219e37ab890f8d2062368de9da736c44082c052d26ee0900fea1c2dc04d0127b77e4289eff3e10a3a59d7af6fbe1180ad71eed9b3eba06bcab639fc0412cea70e2a41b2a7a662ef7a2e0ecd15eca5d2c040db2c99f9c58e302c3c4bb93e0300994d688ddfdc3646cadaed817597a4447072eb9b0fff2929eb9f3709b5e692ead10eb9aa92d6c0577a229ebb6282acc46a0f9a2b9de3b0395008b56f7b13d8da32eda66a87def6c9f78f6d995cdafcde93b4cbf0628cd28ce543156d68920298c3752e6c468a80a6343f9388a057d13940e72e569e59bb3c2781943eb295a1289300d14b825a4523ae7f69fc6c57d0e76cd5983f5cb442e4b496d097850d3e3d1deb6b9c82f2c340c8b5205146a1bac40e4d8395ae63643517cab6999bfd4f51136dd4f544dd4db5e330096aa7b3a0a122fb3cc5647d73044ef3da96344dc3f29071768d607e0c99651d8cb60b95f56f2455bc5db19eeb12f8012dddd978fa1d0bdab258dc0b7720e884fe73b1247d15f9c400341072c20b2a429be958dea5a328189c0632de9d384abfe23400f892e9ba3dbf976b60e7b9e1af3bf3e5afd6f972ce80d3a236a1d5bca5f92db5bb4c96e494c654bc8660dc745f8004b29c23973c8d6cbe89ba3be46c60a9de3fab393dd292aa4d88d56804f0a530fe911fea7d875e1bdf5db4050115b9f45a40b4e74807ca9f540197de1bf6b6729a13c1345627e74000b7d045a366d4ee21901e0828f697df9d2029ab61ad6929a35a39c9e6e989d25b0b9eafc0b6b20c56c2b7693f3da5f4370511092ce55e130e5cd5ade62e6783b2ab147e54aac053000c444f797a454c70d2c415ce60acba1390d2c0c7643275cb0485707f56bde5f2e6725134b4dcc594e27a8ac743c0fff2918b269846ae6bee6ef186b37579e8596f9bcf14f686d9400062a2bfdc6cef5daddca1ce1cdb2ff67ce8d10623552db9d9e47a06af1b6a90cada70eaf8d155f180a2ca224a04d2fb9306929719200d9e7a6dd61674079e482114338e848803a000041aeab9174ec4c28492b670fb790163c5593337fb2d22b764bdf4422cbe692ff7fa15f719cfe28cf396ead5eb2a0a58179cedacf89b4319b7c4cf0c5a0369225303634e9459800000846673478c517afd1325f236d2ac850153ef577cb3a40c75b10b5fcabdedb922d942139652307b836ecb838b8af9d1ca6dc802108243507eede3236fb580c85ac533af80350100000a3c4eb3d06cecf10806d742cda78905dcb1aa873f94ca2ba756eb56449110c20abedf4ec6e38cab47f4aac06c7c7161d0c99bd8cdb19fce99d43ddaa72b7b85eb58a167bb2100000084e05e9a383312600f0dd7bdd6355be640cb61ce2a43d5b7105dc050a5e9e6fb14d26a1360b23c2050e5695f41307beb96742f6240ed362e5c5f94ee21bf1196d398acbc5cb00000074feb547fc8a470d8066f46b06f96abb10d13802110d23e322a46cf483a6bdd2bf1558b99650e87fba27f281c8196631e771dfbb7133af080f14aca43a0913ee098c71af2d8000000 + (B:ℤ)^23 * (
    0x562b300000000 * block 581 17 0xfffffe9dd99e0e3161f56c3d9f15f0765350c05f87a13ffdcab5d6e167da1f4db4e5a010cbbbee95ce74dd3634e59d8bf40f54ce01544138750e8d25d7f3adcd62e54f6328d048e897ffffaf715bbb97af22adeb41b6088999e5879f9ee6cc97b0c9e9f99c27896a982b0538aeb6d27fddf05073318c5357dcb3dd4d46ed07d8ff294588b27cfd08e8de62d62bea1439a0c000025ef42df74012ecf63f750877798040dece7f9e79ae87d41714bb6c99bf4ceb38ed05bcf4f6f13201bd2f10e2ad93066672c9ca06b2a04a98a5cea2eb5c527acd3a41d04a71860000d060534b8ca9706e367f117621fa557322ab21fa80963f3bb24b3c9e0256ddc9d834ca960d4065887ff9ecc023084e074ff290c72c7a00166044a3bd9ea6455346244b09f8d42ffffda864bf3f2dfc58390811df734116727889dce78e9e0f2b3a0d4574ae87eb245a7f1ecdd09c7b5a81a25635704b72ac41a81a7a950df4254cd61fbf7c079cfa95482a397e8e517ffe584022de4a939ca05ea952cc73e0e38ec8b9c1252e1dfb6f0416a35bdc9564c9df809d39011c0bc3b161d6f9171523bf52994fd8854072bff0044b0b21c99192c6d63f7831ad3c0001430ca87564af024da7a90806c2d1d38d8474d8e94cc093229255b27bae6225fe802bb569da8ddc564551253974f29e01580c6c81cfedfd5b6897d98e9257ee74acf347cb7a4ae002ad94d4f86fa858e260ee39c9353fd376b89c1864ceed4b8e1be5b412dde2fcdb0caa2c9d674d024224e9dd8f94ebc3bc3887c88ba71a25457c2911d099e9869e034807059fdf36fff9150d00b2a764f67d7c16aee4562db87878141924c6dbe0eb4566ff4670f237d43c5f1c6171e222937aa75b2fb043d8449b22c64656a3648329fc0b38240da226b5082c8cc308e7fc33ba712f421110f6b1449ef81c295ba400470460dfc9739a99e80ff84a442369f681268b9aaee0a7301126dbda5d81cc0f866da2767e362f1d6791ba79e9807226de12f081d049402516b8e873873528d763f5328b778acc0cfd482819ed596e5bf9c0e142bc5963785a1088df8b8f5eaba707e171ece79490a4388d9373f97ef080e0b45611148ba253696e2872345205d85251b4d6cbc759347a7bf5dff6054be0f1152ac9ac9dbea9dd79cec3be8d7ea2edfb0b7a14be5440e0b807584bdce5d032faaa469e540cf07a082ede5993d02b4771bce275118f9d1ce78fdf5f46e5140daa14e5e0118e0ddebe21b04edf9c4ad0d5953e3fb336ed795f19e3a151a91b9259046b3fed17fff873dc4d70816a9b8f726f18d1a55839eff4052e9e7bf67596c19ef0292c199a5bbe67e09e23ac64cd2abe0e4be388c1c5bf4d491e01aee0bb1b78928a6bde9ec30f88423db39c8bf2d02efd84eb73cd602b028a9c5717085e5685b2f077d3049d4ab50e45dd6cc5ff830aa9676fd93c84a56f5b81d7c224215e89499307b20541c811d8c0efd8af829f4421b8cd2be39eb6138a91d09dcece27c2cae2e6e0a74e2736e2a49f9184314f65d15763c1354a10be50a22634688d727c409a9f0acc61ced60f5b302626342dd883e1b92156d154500d60bf715ac5c3458c7b99b0ec8fb9a055111b4c67d684aae53d21a872c069b637da64ddee1d51237235e35a2984224a9145379a46af0ec9af634280450df9aa1989febb898ab0ccf2b475ca130447b63adf6838fddee73344605fbaf9f363cccf1ee93a52160 + (B:ℤ)^17 * (
    0xac56600000000 * block 556 13 0x7ffffff8c0ecd017cfaaad144572162d4479463cbf57771d36ea09279412eede522859b7c6ac37afb8c35601860302b9a8d4deee99b8d7a8ed77d00ddae427a991eb7561e9f7ffffffb1015ab69ff1b3ccfe0a8d6b850e62b47823a009117c7535c789f6f81958c29e416e9ffaa32617f2e4794217fc3be9b47332a7f44ad28bb37456b617fcdfd9dec01f8000006d49b388372912abf551ac51613b757f887cc512c648b5d82b375b01038239cf1da3d0fa747e34eae460717ecfb9c20c1b84926b1a41a537e9d91638a1f52d9e0c92d800004ff75b7f15e0cef6a88ab02ffbca0208993fbb668da201774f0c2208b6bbdc66dd39dffd68f7d6cc8982731e7e11d33be6e8fa49d08d1c9ed3e3faa056f977a6c2dda5800008d87f864c59388b64c01a7f4598d16a824ea2e1b811263e20c299f065c80c34c260b0de78e7e2e4faadaaa14bb6777f993c9aa29798da037115a64e81d846ba9b5a80d7fff32e2590a3231471846d3233873e70e13adf581cb23d89d3c11a38097088287d23b6d99919d7f0743d966edb6e7391fe91c42eb0d95e8cc26bd1465bc24e5b344f4bca5c7ffd878b472a63124ec961efa7a01d7ec5de24d3692f7e96c7f562061f82380e17425bc78e7d3a0c849f603dd762059df91ddb5783c0d104628c23b8b7cc2b683422bc05ae88013a2d1bd96228e484c01db99f54fe0473df083bacb6cd19e0c71110e8e2e4b2a466ac69a3eb01821ed80fbcba8f8534e39e805c8ab0ceb671e503ec57fff84e2eb63c7374804a10c8efe2ec6f943644a59398198914e70a66334fc500bd666addca62f0eb6977c5d71b1a53eecf221342700bdcd55b5e9492c60fedba03d15d733891c5e984edeab42627ea6c7d3001eb3a8af91caeff4858c4708e5e104dd2549f59c27298ccfae4f8b71c838fcbf901a69ab99ce69db725cf7819b8db7ea16d0655573eb2fbfbf7179e0aebd8d43379ed70d42e5c5696f8d9cc54c78d335c53e89d13272fe430d06a761821fc9c1df70e78baa57819fd6ebb389c844e5da6d3b8100caaff03496339de4f566ead536b20f1f72e791e459cb8c767e0bbd1fd40908d1b848ef38bfcd1dfaa60e0d4e8ee3063f1b80a538ca12f89a1c676f056100c2b97e02a7f977413e0edcaeb11384ec7afd8e99bc04c01d282e307d0e5aff4add185f743cbf06137a6644ec043bd00f5b34a1effe13bd3876be20bd0a89e7089fc94be690892110bce9a7b8d9073982d9408ef8339c4aeb68884434254eac + (B:ℤ)^13 * (
    0x10281900000000 * block 522 13 0x20000025c8df54a1fbe631a5f66eeca3082c82ac83c8666f9074957118dfd7fe9609da2eacb772edbfcb04c7575dd18c9a68b2dfd8978ed7ca05bf5015f82572ca1800001ad404218a460365b1e4944fc3ad7379e7d657735678b4c619b5bdba93f36fc7606500953428ebaf28ce72befbeb1dd9a4841c04ae84a2ba9115eac0123d85ffff8d2ab9feab947a4b622a33fdd2e506e53f4582b8647e86abcdd44b87a3f532a5ccd8a6e5bf3dd7e69c2d25ad289a82bf761c3f2611e8d621c99102a84df9967fff98c3e77b5b081f7e633f4c755d70e397be6f5cc470e8da80d2a7c2bf0ef11133ac9b515c076142b9e3bcc076dff3a466e4778dcade1f027fd74d080fe1e268a00108ad777f99f098c27dc68846a2aa36d185f37c10d8565485a16c5f725505a6f0b9d4b3fe2160294cb0bf6481e3a909be9d9f65e34541b9b2cac8ea4da777080800d62641f3fa31a903f7091e5ff95170353bd148ce63963d59ca9f24fbb4191cefc65126891445929559c4d686d0dcf032b4c661b480a507d6cf74467bf7365f81fe4bc30ebc3e413a01ce6364a6fb0560da743b4a47dd897ef762dfa825795b1c84692cc93db99d58bf6d1d7a52801cea9cf4a3e9d7e295c832485e631902c64b4a7edd1e8ff882a81e9c0366f07386d850514e8e71bad9426e74e5a275e83d6eb6f0986ac339f8079fd0220916a05ad063444b52b0f75a2b00588f15c2058205232621de7d28456e292d76c43e8592b9a41e4e6f463256034e5fe76a3a4d03f8722037079dd3fc455d333e5c24ed6cd2914907898082da7057e8fed509d5f8ab13526548e48000daaa8cf81bf0916a764f3716d9eed742f886de731588f4153513b3f2a77f8444e8a386a6f66614f8e4e098759a76fa71af3864ca457d9dd6707e2c3ff930ed91a46da04ff76446e00c3980baf304437eba215da2cede82b6a085712028543bca37c48ba4018e83d725ec043a51ed1e15ac7102653abbc4de839308af09a6a292c429afd8d3d5f2acf4594ef248d4cf3fff45774bb5b5c2493165dd7b0b6faaaa3e0867d5d50880b11c515f070f9a573e488e6af3e4cdfe2b4cbaa02897349da88ca067f782b820f148b1074bc3366f10101df30968e1ccd2b3a75485e42e833df9fe0ef2067af51c537595b189f774fb143eb8030cecd2f9d645c646ee272d23e3a + (B:ℤ)^13 * (
    0x70535536a100000000 * block 475 12 0x800000023ac7851b411c10c0e8da4f1493e6b3f7783b62962ac72f975dfd4b6281fc16aa8b38d57a6b3f3d676e2182bffc739b6397d8f6c986b87e8fffffff069f59a37d7b1d50341d3b2079d367cb4d6d05904ce08555f85c298f4ede17582c265768e472ff7b01831982d26369c34450e6b3cabaf6e1fffffcf8278e0b0f1752839a6d55193ca71d1dac62599824efcd3c475af50b5398bbd561f9ad2b30d6da71e5053a0760be643f1b8a3e7765b10b1d4000023daa6b179053b9fdf2d25abaa6f830653c4e31aa4ab3e3d439bc33002da1bd38f84aee1392c65355d89e516198d9ce709519b4240772ca9c680002daa9e812743e82f5d1b8b5f4cc3f7b79a7050b4d2867551d200940b0973604074ea96b510eb12a82def2536926f3db71cc571f10a354255e10fffd2b8f001b75fef25cec4926082b261eab94700f5c77a94b4281646704d6d9e7ba661456bd6f41dfb8ef79e62f9a6e66c57e89a5ab89ad8ca2611ffe08194b416762b8693436e6819b731f25ff66dd549cb71c82f156af4d5629ed3d6d8d39585e1fcb2f1500a2b52ed14cd67bef2762691346e8835c02425c3ecbafeca7cf2f6bcc87941805b2f4546c54fdef572b0e2fc0057584bcd07417f47f5db2f79eb442fd57692d4ecf022e208b594d011f62c38129513cfe210be42375e2c568714edb13ddb8d9f65b5a58c2d1d251e74db1f7284a55ceb1604f33cad5e6e7584b2a157e909572e837782fc220e76eeca03e89e7330662b6aedb570953f2ad2314a636c1bc17d655aa8c40ab85d511c0a5881fc775137b8c0e49b51c4c8eb869b83f503b02931d5c08ad321ab753e5541885d40d86aa74c1be23d46cc50fba976346b668c7fc78338332c768d3231841bdb95d0830cf8fb0aa05547ef4ae0c48febfe4cd9de1b4a7c82b7bd3469b53021a4bb6a198618867ca2b024f889c02601ebc5e0125e3fe759b6419614f4f7c7568617920439c2a5f125874d9a23f4e445 + (B:ℤ)^12 * (
    0x3edc2f9b285423a091ad523ae000000000 * block 375 8 0x800001b430f464c67a2db11ed02bd72bc087e044da74e58415427d2245c98ed0fb1d1f2cd989aac519d5f2de579a0cfffffac4f5d0a044db36b0aad19388b58d5711d02a6b0b56cf493f8a0d65a15fb648d3fcda5646dde1215e41e75071fffd7b9f639aa1f6ffabf8f03e8c2f3d05b94a407a51c0219d6fa25578ef1dd490ac69867921e992e2f968571ee64bffe5e4116a4e1aaae577cab7cd34bdedcf1bb95c02b6dba23acf0fc4c08eb270e75e1b8a271687fcc699534d672b5808d0231fa44ad9e155f6d890f03319352cc67d0116dd678364394a59dc56944cb9ddd0ac93846ee4773f57eeee3fd05cbc14775710219ee7a6a79e5ee77175a303a2dacdecea25cea4fc378d11e9f5860d0c77b286cee49b72d850059c416e2d5636f3713178a02bca5c2ee19c8c63c609ce6d9b53ea993996fdb7210385245e127d7490e7bfa09b8b2f09e2c9833c3fcd261b3043096fe4fe12cc84fb1b88bf887b254d5530d408442ac07466329142915309ff05b37c10f6721a + (B:ℤ)^8 * (
    0x28183d233412df3c681f512f61154036ac4c945748232362140e870880000000000 * block 217 6 0x1fffffd9f5c9d4c348f829429453fb235737e69a6f4211de72669010000835089b756f73d5f91272c1ee8933a3369433789b799c1d1c07ff43d44707769a63390be69eb0558ec1abc39a1c5a5a05fe1670a4085a425df24afd0a99fea0a4f5ab1cbfaf76560f6dcfe2dd292121dd16be6c62e179b98f8c938333f0c4922690243a1d71b64a73460428c86f002bff9cbf8ae638c7b6de1b0f02a3117154825074595c43))))))))

private def pk3 : ℤ :=
    ((B:ℤ)-11) * ((B:ℤ)-10) * ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x229f110000000000000000 * block 553 9 0xa6e67f8d776fc83ae98900e69387f3cf5c50e87ef319a4f13fa0f79e20659230f818fb8b982096a38603a11aa63403e0c8737e5e312672a4cb5fe9beb5c1acaf438af5d1d7c8f7c9fb717ad37635e239deee7b651df571a9885ab37e6c7a28ae0cb2e821e573645ea1530bbd1a398883c728ce4d629d4ef51b91d521011235f2722c06757163f617287e4729a5894561d94abfc8c3ab8a48585eadb13a8f7da96d1bb1994be14beb40b375a3bd649ad89e8c59d461b271feb73b07d2bc99498cb366b70954b35940605623cb19f01a1c543cdbb66342cb3e92af96f6b7e2188dc2c3a9c8be5d5312270e4f21a90cf7a8b4a99bce8e7486982a9165759a662cdc14ccc08edb41e53e3c4305de17203ce927f3d7b40ff9a12afc24f5702728c534ad2bbb18fd4394a3348fdad97723de13f91d6315fdd149e115eebce428ad072b1268edfd7125a32ffeaa0c11abdcb11233208dc2944b8b92a0083d10d3ecfb56f67257d22ea7c4336951e19c648a44c6d10454b496c0be8002483bf846bddbb375d2407dbf7dc3e25aba3538efbb5ff586248ecab63860fdb630ce628e0004071e703309ef874d4bd795f127ca883e0f2dbe908a8d37ea5a799d11e8f80094e0eac4d0147c38769634d6c6b958bbbca089f68db14d823f58f4b712d95fc7a463ff9c0002001ecb7d29243fe842a9e0c8f6eaa5233b68d99aef3731e6baca39302465f90ba6954a96af47a0fe7f8147edb70aeb89e64f0f758223d9a3b9ae6f1c40ae99669c830c0001000698bfb73447d6db1be38e0b01682379f4687c3b70cc133e10e01795ad489dcfec6fad4a6981eaaa60dbca4434daab169c075feb4b446af932b47bb131c5ab9b8e000000 + (B:ℤ)^9 * (
    0x834e000000000 * block 590 22 0x800fb556a6b121082a642cd5fdfb618044db5adc83bbdc3c2aa369db99a9aa97c40b3458376bd8fef487d91485412b957676e0634071f571a4433547466c933caa89874033a3aed3470a05ab712190eb48357d3083fe1d362924399abf68231f02ec5d23702af2e44e4667eb518802302757e6f606600d2be1afb7797d6672a35c5812b1922ad864dc434c7f3c893d03b0e1269805522869126cf32bbc2954763a2b41f3225d5ce2264cd86868123034e304864e650b3fce3f305cd5d0250295fbe954ed4ba83c8bb7c1fae2ee6bfa1eb9e4058c3147b6f572a8dd7b035ec28f7ae05454b0d7f43d9be6b923cb7ff31b7207c7142e8b384170d1097992e8d23d354b11d331883959335c76fc77d8c697f20ccc46f79c61c3bb9f88e4f583e20fcc2b7b4268994e7cbe0cc97edeaf1c7b1d77df8a00a7cd9190aa4e897d0ff8e7bb1c06ebe8fca2c36f3625804dcc8aff0f1d6b3cc0d108f6d5d591bb2d908b236a8c17321b3b532e92c4072df36d830e5231c478fdfb1b5ca20210b2609b99d146375a85c0dac84c60c90eae63ad5fda48ff3538fefdbbbe78d9a25832e76d8d3b817812cff33daaa3936b561273b39bbb57a1d7f871e68552ae08d8622d48e8b1b82aad7360b8f6424d75ffd60271214575cdbb59b8a7d30defc12c1c6b5410c1a2416e732ba143f0373a2ab3ceb4a487ba264a6e5c81b432a21db2e8646cf9b52beb8c1abadaf23259ece7374817508e2c22f49c8384deca0220c1d11679e11ac03a05b053d5363c6b4a682fd815fb5a5e1823022e8c3c635e05f7d7325ff2fdf182824b8c94b57d8d02e234e05d421ca7085e0d5a94065486ae3b26d5c45d59632239b26d9cd9b3959d3ec0f411068bfa1a8ea71fa4301cf5c951aded28c221e5c3189bd843f38612630685d994575b62f97ee2a77d0252bb8e23c9ef89fd05aa137183155c9acbeafda115815e762c1544e398fb527cac70e3e9bbf381fb484bcceb8e4c83e677abd8d011aa4ca14dcf0253819cb46a0f27a451602e88a0900bbc5826de87d208644b2b65865a256640f443ac1eab8b885cdc9255f603fb25fe73078f38563fe4835e4399b1aaecc0dd4336deca22632f73a7bb7618d72ec4764a0af174e265a5af401f60455da25c6406061b4088453a923ab24067a2c6a8097f8680d9921393aff8c8341ef7004eb46c0e9df3784cb582f680bc68059d072fdc3714e917079049c632ac17b919ea84683d00389a16e99bd54496323d9467783afcf40c9c8f9a4c324434914fa11fbba220c6d5cba7b9500e959f49c7e0b6ef85396edc2c336351f2521c83cab6b2f0ff216ebca963269d3ffe26100195120b720bf46a85c15fcc5669b0a12a52194f8079df96c030bc39de342ccf412160b508ef38e7cd7e4a598259dd39b39fc3d73307bdfd1d55d72937887a9d58a8b9fbbab224236e800be277ff1d111bb0e0584408841397417e13bc880f4fa0d3abce8ebab3f63961a968b406e6e3313b2383865072efa5aeb96ac2d06ca98240166f812274de570e5393d201961f9f8c40002cd18c3231549cdab5d63920d8173fee1b802dce18c111b1b9b505ac24378c4cfac1b8b38a8429860ba4b2b8eda705ba4486fdb307276639928263548e6c2933e70de4927e24d538d000563f7216585da04b5823870ad55e2a276e9bacee80c9ad9e98e40ef1ebb0b47b76c12d9674401ae9ef31988b1c3c21f1a5cc43d5296502a6b759d9d10e3099492ca0a0c6be2efb63000104d41f3a9ade5947a14782690eccbdb4e774ec6950b6ee69e731840567c0ef78839d4306f1d8e3707075515733fcfe5226e38b682a4dc7ec9b186549cb20237cfe2130b733e1f0c0000927f70e3fc5cc8e7aa85dcc9a628408fb4de9098c766bb8d0c63c30b153104f0f347db6aaca5b2cff7b577e31e4310348a590af7fc55fa59925c2ba340d99b92050013577f1746600002de36fec990d3c2b5fa0236748ddb030ffa6d67c2d29dfc2ac0a4bd3ce5f91a85d59e3bda5a68d659d8039251e079a17988f88d9e2c337b267f24243051aabc7bd2c114c72edca90000080b92de7d9334d25b16100c55cc820f2ba6ae1bb3ebcb22483de1db90ffdb4ba6ca451ac472dae01d1e5e94c18f9f86303f2f63b3e7e18ac3f5008c46ba4759aad88b457d69d9e00000183066bc566f9a7e607c744c62a52a90eee85ab99e88a6756ce6b8106b4d6125c4b352d112e6770cd045f0858fd3fbd9e13fa19bcc50baf381b574c8a86577617b247a9bd7c929000000 + (B:ℤ)^22 * (
    0x41a70000000 * block 591 17 0x3fffffbf7fde9602d9127706519e6d3d98e4480cb3f496d95fcd87bfd9696bb502b8db721edf6d4b1723cc6ce23cce2d64c812bb0a19de6a19b871d51d1debdf6241aa2b82104416ad3f7ffffff0af5543b767d97c63fa7ae399d71e466621537de2e7d7c973b10a1bb9b90b2faf2776ab0a7e5bea9b16986d50aa534e7170897a1d9c126cbb56e7dc14d9f9a7c4aa3559dcfcff00000bd8b842d84b9dec96f4feedbbb2d5581f157981e86da2cd74dfe102d9f5e3c01c7302f6f4a85ba03ab41b3ed75a583be834414529085c0966afadd77f5f4ed01542fbda260d93fe00000c7a1e68eee33134d5c07a69233daa90dc1e771578fb137b35614121fd374fc0b7b2d59521537a88c3381c1f3ee8b19f7604dd82ec70c0a81ef958b76d1ddac223453dc164d5dcbbfffe3805d6dfa22593373475b3424fe2385266abf8d0f9e766763c3d775fc145da796eb8018a922d68c8282c8cd627e5d6969cdca3859f92dc95dc81d5a3e768dfd4135f9c693c871cf7fffd11184a81e46116b2dd1218f83d4b860ec6564e28974c76341ad1b9bbbdd6c3dece3888a8ba7fb434bb85cdbc950f38048a22e7eebd92b27cc3b2f56d5b106f354c9a9f196290913000384dbccd7935b282aebb6439e7ea602e72fd035ed2e72b93286b7d15fc5cd79ac0ea9e4a0c8c8a82a8a3325908f12ecafbf7cd5eef5b9c59c05640ccab968ea5bb2e091fe9ab660d600066888602b55301f0a14724343ba48421dc848fcd830b05af862fc9dc5002c6e84761526a84cd13faa4b53e71307ec1f7aeac816ecebeb9a89e35cfc0da47da930377fd927825857ebffa144459728e13d8e6d5cad2124ddd2bc3e03e2ccda9143701d889652c3b6bf432241ce6d18784ddd5901750fcd6a9f7d8b5e0f25debf3cffc32a3128dec356bb7beb0f56bf7dda95a7ff8760a2ca5e9621fbdf7e3d058741bf45d0776b202a0b20e2dc0735e7ff771d7c4c6225fc6bacc38e314442fbb2811f07302b7e358567360733e60a0188444e1ead12aade4a2f985fd0095f652cbe2553558150c0b0e67262f61aa8e317baf2204d415a55a15fb599ce889e1ab6a817c75ed3ab124ca8cdabb0e2a9f095626963d110baf7ef089b16b8ec8f8a879805b29e271fffa234e81378adb6e1deba95c51d2752b394b1f8df13c8ccf4858636b59fc7bba246df448f6e1d46d22a80fb77fd32fba702f95826c6a5a39fe90111a489109b3d3b3329d5ded2c8f23f070f4dd3f7df3f045c84ad2c6155db7aa84441aa4ef3c2db0697fd0c430e16504a48f2f7898d7c1f845060adff92a60a103c36d5982a01c5daa732570178e4efa467fb62088c26ad4a811d18d8706cd3e7169da713b34ac785b316f838eefa973e925622dd7ededaf3177e277fbacdceecc4d93879886af6743314934991e1a40062fc05ee2baecb91ec9366f09325dceec5611a2ce2d4802cad2a7ebf7b17be178d805e241021a2d9ce073f38ebae702726cae1843dfa446de6b355f97ef088ff0fe89d47c77ce3da58df4681b40287f62b1a4e37c1cff3d57da7ffc1e263aa54cdfbe627a926ee344e40471b56a643fb64b9ad3aa8249ec2de92c2f44f8d7a84d2acec88978cd5dac63165ff7fa5b6e287f8cacc56b037bd96ce5148572083a00c7e6ecd5101940ddc0f18335f2f84ab15627feef24093cbecf0e71cfd8304913765004efc2f74b52e019786bbeefd3bdb1e3944fb635ebe69bb3c4bc828e8da06b9e68061713b786c9ac4b34a2f2a0 + (B:ℤ)^17 * (
    0x834e0000000 * block 563 13 0x3ffffff9ebbd169ac2e68908f45298c564cc02a8ddf4e4debf65d1886d1246a415029a00d2828330169bedcfde5e75effabd3ee6037e2b81ba9eb9be63e4cd522b95d7af395098000002160ff56555ce880271657d33cd0325e75580aabaed3434d374cb90338d5e135e20f3ef1a7299733d4e183e16204280a128e4c643d34baaf48f71acf57c34a8ee4843c3000001961de5829580915de827fbed7bbe5e12e497538d0016497e2db8f55b435acec3b3a6132910b9f6e78f7d40c8dddca454456a7ee459da18b3a99c899247685808996380e00000fe2fe0e66b0788ca5ae86836bc02d81b3bcfd604ad10bbba888264b9f7113105b89d660f3ae677194d97fcf3229612e6d050e7022b6fb54add632f71586843b4f65ed8dbffff14abe950267652910151fc7b31b6656d95dcb4f8da6d02cec93c31d76aaad6cee66ea91910e559546e35597ae69949b9919f5cebc385172942867205dd041aff738d4cfb7ffea8f3bdf472ac4439cab4cc9441b970ad3383aa88f9ef197fa1bd4c71963a1cd0adc397c7263ec15d433a99dfcc5d506a1c80e6d830d4d941583627446339ce0d640d15d990006d2a95eef25bbf7eea48ed75ec31c51f225b203932ed005c6475d572403ec3d872448e0331ec2b3360a92ccc3c41501a3d11b4b090073664545331b8fb314df3bbbe7b192200b4aafdb7b3b329e43c46cf9791253d9012470bca11847b120533788cfc27d43449f64e681c472389369fd366abb006b864935aee9702a05cbd1d90e5cca2719c3409c782863fdde08dce334dc142faa83f0847b22b7cced54a46a9bbe29ba2300a754eb6854d360fc74466009b3273f8a3b20436d57bb88ca7ae5aadc21cbd3b0a0bccef9e816fc7e2ee0ee7bf241b29fc7021cdd23d1e13c51cb3a27517d34555b03096c60741d7caac13b24087fa571766f581a21275bd238a635bae4c7b0777cc25b3cbdf5b11259145026c0ef2cf8a4b071a1d4f3758c7564bccc34e598cd1db5dfac3f17cd50596d675c6755efada9f608eb89481fbf84aac9eb98b1ff42750298bb52ab15baa3821441d1e4983597611841dff643671fbe6019586558c4fc4fe139a2c4b1c8c5d812bf2ec191c9117b779ab1fd694272e3a74d36bb57059fdc8af867a4c84df8eec0ff4b816a802c03159801fa4332c35fc06dd1e3335bc6861943e9f82f7756c534f2949a5257a2ae425e6cc0fdcb894460a2133c992f6f54f938de1b8a18caed5197ec8609239e30d53725ff0726ea2b758d9727b878be1db753c + (B:ℤ)^13 * (
    0x189ea0000000 * block 531 11 0xfffff404971bbfee902c5ab3f9816df280e61ecd229e0ea8d986e971669d272d525184652a588d75b854e0d63447a5ded80b129d0886080adbbf2eb3b25eae63cbe06000041eac41af3e380af024549a635b6785e4bcc9f05497c80c20a697b6eed377b490c7fea185a1ddce98dd6a5de65d21ee2fae5ad69a9b7b1c3893af42f2d55c2e3c000877e31153ce24c43d389934eb1337dbf3db889ed4f603c32f216851b33e7ac34a957c4475591549b190b96cb97b8086799a47a4d53b0eed058ef626fb93c46b687ffd51da2e82dd2cde9501fb326beac277d4b8e32ebcc06d13f574e2414a5c50479f3922e5b2de9495f7f85293808f40e0726015b1c85579a645670c36be1d900f2d0ffc15b5acc0e5e94bcc8576fa836264a7776073bb8bead20d7c0987d78ead83eaf2034530aee796ded01b3af832648608dcc0f3baffee1a4655e23e1d12c1a692d2ae014d109ffa245f2f8d0385cdf6618dc31cc4be589c8db666214f5e942e750212db01ebece485b767cef9b62957812c419210843584d9b3ee47dffe3f92bdd8188a464137f686dccfe10e45de72bf51ac7d7f5b4ab8f93e86b464626ab8f75d5feb80636783a59dcf00a9f06bd243873d2eec8bd6f88fe56a3387f54c40dca6f35dd4ddee678fd424cd474ae62cb6b29f4aa29077fe4afc583226e2da60410cdb075c4207ca27f8b1e8cca93fdbc4244b45ce677b2b5153563f941d9d68a022e46ebba2c340eab4c69bb095ada8ddcc483fda10d520e67bfae1d1edc9b012ce92978ca0d6cfbdd4b71257ba5974c647b8f3ca3b0a216d662a45e6aed660041002d1c271b7abc15d0a19f94dac8a85feea200296643e41ed068b80edff81f0e35412ccb2175a048ff7b4b4e616b2ab95c93bc67d6835f5d5873dd835fcc79f6a7aba5fb0ce6057d74c0e27fa7da59160ee76e3b8ab78529019e4815aa8b52a908bd2ba20f0a91b09966d799b33192edb86ae461dfbe56cef774adeb9a9004094f473302757ac9ce4ce58f5c73b09e3 + (B:ℤ)^11 * (
    0x5b4969d30000000 * block 493 9 0xfffff3535874a319d18d319c9d9a3779437f00361d506254260c1ef9ba1727d1b8c42a0d4ba898fb9d6212a9f874522fa9af7118820d86482e5a2ae45f480000757f804035bf3c439a13096022826630735277417a1f2a8e115ee2ad2736670351a023edc27fe84768883774153475e4dcfedac5941c8ffeef0f81c00096574e1c323067e8775298c4aceff3024e3bd518768c1d07eedc2e2acf3094e77af5a6ce11c04de7d433149cb09be05de8717c2c3d9a4e903cc8a24dfff62d7088846801946b54e0204b58e1d90168f746715ef503daab296aeecd01167e6abb99d2d143fd0249d6c3af096d6160f81ebcd079f5057f04bd456ffb187d1c0af47d2fb5963c4d86d1736cd249695df6f8220411590b3e0345a5d77112b81ccf9e037c4d2e030f59f8c65f7c05bd5da82a445b4cb6b5fb53802bc04107ac543ca646ac1c3e9f47c6fefe05c8095a3d71f1267cb5312f324498732ed9f82b3a8880ed7791494abd349cd71acd34ecbceb3f6b2e2c635c1f6ac6a91ee640df0bcd071223cd051feb32caef5ef07316cffcfa9d42d8a4fbcc007492c793e48fba289c23f510d3642ed32c46971389e43ffb53d2e9647fd65cae633256f830068d76f839e71fa2cba97355b2f876ca08bc25eccbeada780db8736cca635a023a0c4f46ee37ac4fe71553e7e1522fb71f6f055224459c428b19a0484704e342ae0a15ed94e97c6a4fe10319ecfd9c5267399fe9ed3c2c45b046c3ff9681a37896a9c1ee6d42dbfce81e334f4b975325281 + (B:ℤ)^9 * (
    0x21bb8f7c9ee110c20000000 * block 437 7 0x3ffff066c205c94761184668e933dd3cd97eb4cdfd15a2a44c6366595af0524df2fffa22f04fbfcd665a1e06dc28896c906886262a324200033dc43be7ac13fbd38e55ce6cc6aafcea48a1aa244a12971a0b721eacac9037c483bc2531b6a9e602b4e99c856eede2512af682941001b3ee05d242438552a7843fd5927dc364d5ab9ed5225af34c03a67fe77979d465d016986790bd501b42f73c9d10df27cef3bc4a28fe7f65d5b254f62a6061fef8964fd40f652d0ef602c6e313d4d81cc4aa69280609d544e61b1f88a62b31ec8859572b55178a563f5a04f223e658d4cc5697dae454e18ecc3e0a4aca61c437c90943eaacd47c8301ca4897d4252ad06d1d36fbc5cd902aa8b41407f86aca4cde650fefe6dac21bb816b4f0f741c6355e6f1cfcbaea2d1c67062eaa877cad7631e4dfab9dcc4a9fe8dfc65944e065712b478011d511d0b0daf38347fb3a3c6528a2f522a225b2281133fe3f7be1006069995d60299afb0c8539f6a0fb580eef9a23fbd67546a913292c7ba136b42d384 + (B:ℤ)^7 * (
    0x20ca437f829dc1585e038a0c14f91200000000 * block 353 6 0x20002017196865cbe760b5340ec53388ffb5f18baae43e523634c70de30cfb86389372df79f87ab30359541fcfff8b857fc521e3b638a10c5b0463a8a1cadfe4b64aa623d9ad7187c82d2dc80c46f2328ba059b137faade5c7fe1396b390ba1d9134a400bb26835d0664fbf8b6ace34d978d72343a387b735e9c96ea1ee3d3e2be436d60ec030c68ed51e7e2466869f4f50bb85507a10f60b23e9e345cebfcfe9141af27fa013f6736577ac3feddf1ed06925183aaceb678d9be5e9511e1e12b87bc031ba2d41be8c859aa37a1fc836b45e5f1aba19edcd509545a2bdc686087f11987ecabcfa0d5533951994d4ddc7979df7da8f3a6c92e07bdb26afbeac2c7bcb1cfa4e5e6e9477d + (B:ℤ)^6 * (
    0x45d32311c4eae11061bca2480fd16a9a6c7e6599be0fea071a38a58000000000 * block 226 6 0x7ffffeb65bfaa87f18f56fd9080f97517919b0cf3ba1796f94786f20200026153f89c3ef367e8b0405ede01b67529383b7a1a1c4fb5f0d1c07fe229e7bb260101ba9c2eadd6a252156124441b7654feee6378465520c2cdbc69b54f82ace95c19e7fcab4ba67287a7932d5a787b109dea85b40083d0bae0f11a9a3149dbde570e783079920d97f698e11eb22e88b9c058645ed4fa7662525b82d27285c331fb6f64b4611c2f43ed1c23)))))))))

private def pk4 : ℤ :=
    ((B:ℤ)-10) * ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x13c89c000000000000000 * block 558 9 0x32407a442f9f5249c386e2769748bbfb3a4c69a073e4845be1cee05d3885de39eaca20df7062c9d1aaddef96e2bf5f95bc78c46d69ba7896175b8fc57c6697212f6bfe74ecef262a03ee75fd1c3507f725596b56e6bc689d2b85f2e233a6f35cc4a30df5461e2d392c70b380cd66139159192ad48723330c784aa53d6838123b0aef841944c2039482d0ed31a9f55ae8d5876fa5f08e780ac771ecd02e0cffca8be1b874d8c085bd51322da2d3bf73da2a4eb035d4c2de2dd1600cdda9d48f5f8de130c495a27877bca4cf8d174e56ff74692dcf289bb4ac52bbc45bb03fd11a0852f6e95f9ec1e6601347a3360ffe2a6458d5cf17ae148a93cd5afb669ddc1d8e032d3f2d53cb71e33e3866a4d24dc446d2a698257e5a204082efa81235694c3fef1b70cf53d969332364596bbae7dab2fca7785ca6ba9b6337d38dab8c0c56e366111d084d7193a99bb096dc3992adcf79075bdde0a184e25bb7aec07b44fc5763e667f10d30107137c9a5e5896efd2fefff0b49a36d9099fea69552b74f42ab19b7c9c2259c2fcbc403a734fdd4d3a40db1b3e973a7cb658602d08a779e98235801fb8c749a3afe322c471e047c38fc7d77f0624227e1c2f9393404ec0bc81cc7854f8ce4a649e516a9d697e19922f2360772cd79edef91e7a61665f11541a20e7f987346670007ff6c9189e1e552a94d6071b6e8560ed5ffd52bad9dc547289c660568e25e9a57bfe4bbe203dd4018ccfbe03f6f41b539578e446471d7b2fcd0cf70b3e4632cd045260e00001ffef220bd8ff36192868124e4fbcfbc999b790527630b05c3a053f7a1f0ceced27cacb7fa88d0aaa97e8d98e2d237f8085ac99b888f7688c77d122a67bfac3a34beb8000000 + (B:ℤ)^9 * (
    0x12c200000000 * block 597 21 0xfc42c6837731624736f5d74d5ec09f0202be3639c5f4035889ef13e22b3f39b0382fc3afdeb746aafb098aaab31213d4a7180e879ced8920857ba2daa633ede46d73f0889de19d1e9becc7e47829869aaf80083ffac451973d3aca1a229f0b2fc15fc5806391239b7f18ddd3c02aea75a967d36160f92ae306b6ae1f9364d8e82a63710da7dfa647e51c6e1df8946a3599bd21596dc3073be665db1b687a0d3868e9e89cac8244ba80c9b29b4e22778fd38ac3ecdb6bf79f44cba0c5fd0a7198658c71edae0384d7e35a65a7b50d9769258ddea1f2508b5a588da1769a3001ea1e161ab9ce7ee0d4c9227bae4acae1071fd461ae76535bf0177a05330019d61e03825d12394dcacb81fc5a326c2ab2fbae7bf69cdb8e7add7c16530ac6a2d121542fcf40dbee392a7fe48e3ea67d79361301c51dea788ba9d8cadbc1682677bf8358cc1ee79920789dba07c90d469119a01e0631e1a66b15ce367f09f86e1839cfa6c5fa7e77240985c73b2602fa4d8f1b6c1c76b0688e5f91dee91d867cadc6b77729ced203f8ba4e776c77a4774e09bc9213d52b50b2fe3322decaff71bd3c17263df40ecb64a733cde1fceb4cc132908369f42e42f1fe0e443f3a39122484ac427becbdc01e3a37e2a6fc6a711360ed2cb55d74c66353d69c050151f685ee439f0a7627de447a76de6d4210631b43f3c57e4cfe4af1e6d2e770ce275ac20a31f91ab211561f3fc2a82cf0d0f98b0167d571471674dbc040ba22073579a9fdf0f05a8511b6e1f3d23857c508451fc084a954743bd756402488c4bfa37f5bdec7d240dc6a4a0d40e58f7749d096330641c62ab680de268310a6f0f26c3d5d297979ad868dc7e6bfb55fef3ae5d5ab8e77102701df1b83ef1d7b5238dbec894fe0d4652d4f969894ec4d1c04935841897af84ce29fdf715006fba49ab7d8c002f4c128225d1c177ef4397a6b26225b77a7d4a8f212ec2f49c46e481f878734698051fef14f5591aadb682776215fcac2b7bfdb0ee285cd293bdd9acd4488096a5144dfe7e1ab495905003c555e7a6251178f2b8017596259ae4e3b5e20f17377ce9234fe74db79ffebabc23c69a629ea2341ef163e09de182edcf3338f53b1649651af6b810334aaad765b6d343c464160030b84036449ebdf112f549c345929e9da97f37fefa8297c789a126f864c236e497fbd7a88b1b81e728f2a4b8cf462dadec0e6df6cd42c88c0de669f62a960c99d7a73008af4faaa47310c1ede80152b133a33392b835e4c5f755f1431bce4cad277d7904808ef012a818a8c531d87b0513ae24bd62995851c3bc7fbb91aff7f77e3e9a74f49689990c9bb3def262db03e459461e39a28480038daf391fe4d2b3a978764a2b8199ce2d097d6bc4dc377661302499506dd26bb9552bd0b91b840855caad85c4ea65c1eade40ac5a99a10f8a606d878a73da9fea68aaee0435a06ce348001dda4ed62f04f62e94e5c71362637ea6337f62edb64fe166481b1360c303e3bcd090eebc96307ea4879491019bef4387223b3f178b94bb93c101e26dd4dbb39168b5f9f55bbdb3b52c4002a6fc47b98731044074d747e11fe0ae941d7fbe7a5e381a02f4afb61e4867098af25c546ea55689196d5e3793d472ff52cd19cdf87cf99268c45877d40e54c73c5e1822ad05d30009680019fe633247d6a94f00979229067805b5d612a94829ebd73e8f997613667e39854717a9390c8f330ae16acfd6b3fdf6a362b7705bcde6c0b9e1b6bfb8356ec808404a4f2ad2354fcc40000073565847db43ba3529891a6de6ffba02aaf3ae44952719496febe1bed64293d41337ef3f20b05e16c36268ffab36d5f3119a6e6aa9e2f2386c7e038a80f793ded8f5dcac86804ac7400001d7e8bee4097bd97aff6579acd06b5bfd38123996333c1c7ff74717203677295bca9a6b69cbbe2b7d1b0f2c7766f803719931bb55b454687336713f9805e9ac8ffdb08d2303a9e5dc00001e22e79fde080064ddb578c3383e57ca53ce161bfd58b3f449ff553ded744c9428e2056b62cb185e7412f12e1e9ca79d630d0de97d0b16b8e5d6ef12bfe5c39f56cc7b9d6a897d530000014c6d669e5ecc6ee04d62400234c1a84e0255766dfdf07834062f36cdbcff2dccbdbdb99be0932af2a08b9659fa47ffda40f40de98c2489bbd07689f793b397d6bd97d93837939a9000000 + (B:ℤ)^21 * (
    0x961000000 * block 598 16 0x7ffff7d031460c5c5e7a45de63caf5eb5106f555b3b709eea210b40e55ffa9bf952f445bbdd31c5cb8bae7473da99d2899ff42942ef7a0f36bfba544be587ef4b5b722d374b4f9dd35d799ffffb0ebc3b64e59a44e8da6e6177b9d58a1ac736e4ba924e02d5504fbb5d8e4e46af5ccdd6cb3b1433c06fb3398676e310d1ae0542149eb793c9806205b647a3f9b46d442a462557b36e80004abd7077e903251dc3f4966dd3792a90322ba48eab9066e5e1bc2ad6d5dc37b5a07a6a2ca6cd9e1fe1947de397d743e10e2273fa2a3c1013c3c125b5ba53ab577d87125c47cc871562000304d35f490e6212187329b026dbdc16177cdaab5c325eb11fa147c2686493fcc848c6047d09e7a25235522fac95f910d03c007aab92ba0160f54fe7e69a84c3f52ca5e5af22699e6267ffdb9f08652ab2e70a9973e09fc57a5b9207683a0315cd120a4d9831bf8fa9e13a631e936dfcb240d3935d74928f15aeffd72ec7fa90afb2e73d86fe22f4fde70aff0785ff3e0f6c14149ffe8b87e0d9ebd25e335ea4f0cffa399c409422f1f90b86b243af791eb42467538dd023275fb0e9e0ae404a3f85176116ecd300c38e2a73667abc37185658b58e795c3964b884869c4cf7801004ee05559f70a5abc6c2aff842a85103ea82a549e45f99313e0f5c7e49fc725aec4136361a13a21ee081ebae47fd08c09e3143300e7a9bfc19335bf60dcc4ce21ada84595f2fb2a402008a13cf278a0d9f9022f1e8d416d6093211ae5c9ef12e944a4084ed3503930d3f5484c0c22038604ffc53c2e15acb61172ef588a4edfbffb24d541d9cb1f71bb40c1005657c0ed7ae56a7f90c1ffce0c4eccf9d886252b3ce2183c08dff53c81d521a60a977e0d31bfccd955a955c90308e53b2081d54356033f4cea5e8326c53e9460c421b6a1fed7f87aab8f63362907cdd85e01fd8be8ae203910cd9d45b9a2157d367f7cb7bcc874bd080383820637d76248dae195e46aca1dec486162b306b9d46848ebd304716481d04131f387dc812f74ccb0bc1f0803a1188d1354e830de9bbafc91d993ddcfd924e7921d4d4088a941f48a5e8ac7daa65ba5627f49def909c2533a8ec275b1a861ad015044532a4ba494fc84dd4771cb1f2842ea9e5930baade13e43006e42a09979e1b1f6ed87a826184bef0779d3c7b1f21bef9a8627946af36a4d7c7c079da5cfa5c9dc865c7ebe1d857ee8655158fd31be74eabe0e84141b8eee0afd2790e4dc45c7e061e0b959306bf3797bb9d104d8ac9b57b67aacb4749e280719b6c2a7f637e9f3b2babc7da40c235eed05d2d9df017ec5f764ec1e0a33cebd4e8bed8b10ac8e59ed2a34e38f48edecfdfdd514bc8fdc41d1cbfdf05ba6bbb17316d49de973406edc66930b772e3904a4a23a3c9a7086d3c8e8a020ab948a5b4d73c606514ce16ab43b65ea2a8a92a979315f57401061116f945c0ce8ff86232c440eea6bd2b3e705e1b2e7330f1e73f5ac1c38ace859c7270622c979a3898a444fe1c4661143843f5c63faa748eb87029ac58699674190760dae332e14541a28f469794b9502553ac6be96a832b34ee0a0b7a8401bf822a0657e69b6545bf06539a7e0329e5c2b953a3f384a79c3678a08bf505ead2d955a6e14f42d03ad3a1398720439c9782ca495edaf6780b57a8ff0521d4b12e300 + (B:ℤ)^16 * (
    0x961000000 * block 576 12 0x7fffff7e840943e135b238e52a85e46acd25a9cb200b9c9a11d7d9453b22ffe8d3478ae1afc7b6748d7b0eb9cd35c91b90383005eca81cd7cd5116a31b4e0fecc1b66561ecf63d2c7ffffe6a41b98adedf19a48cd78c266057b23a2ad004daf3a3792274d3807c8452ffe19418053ce73a911a3ec5e6f7ef02998a8653cf0e61c1842265d0f28f3380a1d990b3a6c26e8000182df8de3839ec263ca1f30f088fe357c605004d3d004dc732990cb425bd0789e4fcabbd6999ef85166b415ea65741c558ea0fd5d225f3e3bd7d2952e3e03e17fdde803d1c38800038cfc1163acd71c754b5aad027c13b54e0db779ed190c1fa48bd4395bcfdad5d5cf1b81deb1cb1a61bb7e999a661507174708d50b29c1cb3d223fbf80d80a68b336cbaec4e487ffd47d2f6dc52a15fad05b280fd0c3efd6b80404b64c6c4ff09ff07d7cf66915941c1bfbb4029a1b3f6a561cb3cb611a9d1fce5e98c16e14ec7a0c6de675ad12da77cf682959bb47ffa913cf2789b5925cae4a38d5f93e20a44c8a1d2b60a16c13e9d7b28c7618cc4ebef7a89488fc8e7fa3ec57a1b65751df3505890c8188e5dcc6f76e0e5c28acdb77561b7690ef680389f1843a131d54a20a8ef56ccdc1600074fbf11354f11a423b137a031a9f8237efec87f0e95ce6533309dd36a805e47f5b7f70b71e661da65c04e3a2109d31ad3198b7eca4e2c806cebf5eadde83fa0f75823afa30a63cf09fbdb7dd7a46137b3a0391caf6157a8e46df61f6ea230df9b7c5dd699cd4e77d08c8e3eb1ddefc48a73497b2c28b0568cc9d31e45e5be7c64381ea453af1c5219d289702db51f34a4ff932a5d5b23932d2e591de26a8c36d496cc59a783873c04fcd6ff12b186325f028d08400bc7baed4f7f44a810897ad3e765e72bc39478bde947cd2be51ad86c4b7edd0f070298d0a4d93a38590777047a9a105294990eb55e74374053a1370aef40846975513a86756efdeee86e26c6e2acc5630caf8cfab00e0f3c73dfafda1f734df1f449b79b13926ce2e1e003629c9185d0be4196477399a2a1fbd85f14dc4d9658c79d953a64cf56e99edb96aff5b2932ef5d407eb7e0c6f9af81a1bb6733a8a863796e909cbcd0882b5766097a44b6b7025dbe2ba6ab046bc85bc4909c1bbb90b8ad93d6a5824699c152840130663e883446b2cc08e5683535d303f628120001e57894807c251de7c3df6 + (B:ℤ)^12 * (
    0x3846000000 * block 544 12 0x7ffff62543a21f6f794aa5dadbe5ab3c8282369f644c34be584edbdf0044464831c8a47b602589b7da875237b120b55416bfcfa01ada20d0cdcd20002f292691f1e0fd307ffff1fb80a6f6545b803ad9eeaf4e58b8e29bc70a0ff0df60b5cb944f2aef018c911c7acffacc68f79cf14914f8b7ab67e8e0bdf571fb735dc33bfbd9b018bbd688cee380012eca0ccfdbaaf6cf54a800d74543c65d2f0b1337e20ea8ee005f8bc0cbbbd238001b278b7d88a901a8982da83b97f00a7ca53f7fdaca09e536a98b5f06bc69497d1f80003d9a951fa9758f9d8d93417c0de4fc8415ded416083255971a01c4a9851fb011e300ab854719c8800aa11e19eb19943f4e6018b5c1bc912271a2afd240575e76dd7a7fe704b2201a0ded5e6e6761883ea2e04c7e7c44d832efeacede5cd16b84de87f68b66e2ac019730c6f9fdce4455cd096a82c821105a2e51ae34d58df83c354efdd54a508014faa79ce8e1e4af3011a6f5b505498b2ae78cb66d328d916a8f6441fcf904caa0ffa5a177d781e389ebf106a3a24c476f9367b76215cb35590ec8d05fe130d43211c9815745231d5d1fd264a70a6cc82704f241a5844845152727ba88d3009f474d6cb910cc233551efb1dd3c5d355e3a08a0946bad610440701ec63a3765a364f6d178baafbe7d3de086de4ea6e4c8428eccc484a5ee503f080296b1d83274c27836f79cb5a785ca4f54ff82fd0c09d064ff505e9ffb0f97b5b0c7fcb616ea7b5ef0c72749802bd62baa76104e4ee94905428c46f83c18344e0efe030999c8669c9570964f9569e77e66868a63d3d260a4a0875d41b9db0d2fb910d8adcf92a6120e83316ac132aaaf79bf312176a9dcb4b1885953c46b33d403c0c096c4b68fe265f65e68a07d4e917ca965690e1a620ac808377ea39ab0d3d47375f9ccf9b1ec28a8d3b94a80dc0f96c5d4d7e4ba09a7d6c625ae04470bdf1ac859984d982ee757633543d1821bb5382757e95afe6419463d3fba490a55919ed9274867776a56eb1daa32ddad6bed70a911c18ff0395eb84fb6558c5ac73c70460612cee6a66caa2a06f0efc568bcf3d0a2c67a7ece757d8a42fd8460ab9cdb140c9f5e7372dfd2d4e94856e7a86a6a53c488bc44c7b612c7f662f229c0e332 + (B:ℤ)^12 * (
    0xde90db000000 * block 511 11 0x100000031def0d16429151966459d383cf56aa26323173183adb778d624975a5e34a39de34a1923cf445fc960b88c21fe2defe479ebff8329f8b70471010cdcc6000001e43dd7467f7ba05276a64946cc451137ce262a66ab554867ea8fe71cdc6d1bcaa53458d624c0a36bafcf3467524b04b7fe31b0cf99a4a186eae19e8d93ffffd69651df55eb4d262b8e4a43c1fc1a6ce12a5c12a2a6f9125828331e23577d7c215ceb8e823d81ad2486ff9bc3cd6dd56622fa5ae0327bdfe7eeca09f8a7ffff5d6b4a929963c09df5b765fe117b329e840e3f4c74531e95a86dc92897cce707a5d03aa677781e4adc3a8d501dff98c6f808f3edd90940d76beb49ac5a5000135fbd9388103a02d2c05196f05418fa7000cc114f72eb291056879e3bdf6778096d4417a4c751e0425802a8096a42dca09d77de6e8e7df60b82cf19228ea00045e92cee14915c1e267abf0a71d80f25ee358bde8589ef9ad9585a5284cb7f6d4086cdcd741c8a8ec3a7ecd91aeeffbcb829c7dd6aed8e265032850da7b83ffdb5d62f681614a08ff8516afb5b9df3ca7e59ae1ba64d9712a52b79672580fb9c4ec8b9c9fb986784206893b3901a0737ca9193b5b14b68aff25a00c9754a7f9c8543b248cf3754536d0b776b2a9f70a2496dec2dcbc1b27e936e3268e74e10bb7c0f15c7c35274ecc8386d15929d661dece26c137a6dd6b8b19a11e2b92cfc89621dfa58b3eb0323c0f98b99bdbf03b666524a373867c61fab246b7d7d52d53c6a8c2e6ae8011547782d4321675a26dda01dae3e807036d5cc1a8a027c067018b807f94384927ec4b51929e435817a9444134024e08ba980329a11f365361bdae1e24eb68fe2ba7723a74195954f4c5c785ca1a4012e635afd04d87f8f46a90c7e6c70de8d6f3315442bb5f29eea7e0a0af066d2451a81c81f5de048e2f97acb355f03c4137f250dcf1965aef36ecb784c7d4fd3ff9819d41df37211efe + (B:ℤ)^11 * (
    0x70266f552e24ca000000 * block 451 8 0x7fffff557944a2c7e2d0771a771a92cd8ac72884749d9d52d170ee88399596356a952b79dc82a2be33e487a728a23acc349b6171bc9148e41000012f32f02b88783d610357edec28a93fe3eefdb8a22a24bb804aa592452efbdda638d0f5fdab9b067d49683742c4a2c6503ea2629340420000be3fb08c32a4fd5bc225458ac7f68d68acec0a38a610adfd2b526a2f4697056f7e8a9814edd165d1d446d00753be2b6bb778204991fd3ffd3538edab4ccba80798095b18984fe3b87fa2f7f8de9b611f350b268f37309b9149b84e9c9dc0b67baa0cf7c1c223ab8c345a6d7e8e41680050d22c4c6a8f530b525385e3cabb77bc28f3c424e05d3ec02c3c16817eff4b5bc21dd3a504a2d5f1df59a84683a8962a3f2d821f1ae2f303dba0a3d03b9764eda792b8389415f348ffdf0d624c7c2f9a42c1953f73062ce95b9474de3de91ef2c80a186620839f337025172f71943c1dece8604b61ed8c5cfbadbdc1cbff802da0c5666ccd138fbf406bc93049d8cc3295d830cec030e5c3548e9cee9fa1a252afddd3b8a15d06f89a731f041b97f5dc530edb1b8c1ee0a17d01fd692b8f98de79a0b8bb849f112ca1602eca19e7c481fcb9c037bf98e6c57a7938404bb8c52e + (B:ℤ)^8 * (
    0xe0d8aa45c8cc0939601844e52219a0000000 * block 358 6 0x800031363090020bf8a5c0ff1cf3aef05f59f229b37dd0bc9866d2e962598abd8c0fbe8deaeb5c931242827a69fff5c440e9d2411d3e18cdb1604f45e2943d5e33432098efe017880a420f696289b923d769bcec7bd566ca91e7ffe6e644942333d8cd5983ed51d9b62c69d65d983b6e912650ab6bf4e4cd52e7e4affb7af8b7e79754070646e01b1b62a5ea7bcdb0de5b80312409f2f402a6683499934adb07a30992e8ab695a9bf8fb44c61b30c63b1f5db28bcafc4caaca06d42eb446dc87cfad7f14d5243d884df51f74a11e6c56fc00de8795c294b1b11119d24d1159d4403cd662f51289312818cd08580ee2b8499f23f2f3616746dbadf69b90206f17374e74cbe0c9fec3958154969 + (B:ℤ)^6 * (
    0x59c651a921c045f07da962eeefc41b58d4a282a118efe3bffd2442800000000 * block 229 6 0x1fffffd85301642e330eec179eaf5b682a63e4ded0d4548430f748a90100009b250a1b9d0519a81aff07a6fefababf9fb05d2f48de252b40e407fefad21879e1fd98ab102fc1394ac0536cd057e9f8fc688d3733a66a40ecd2bf696718f146dabb6b424b5f1f0f670cf566d803acef3eef107190d38353ab7158ad04ac8fff595d15139f0a2cdc93823762ab262c0d5a8c96ec520d9282090856cbd193c07fc3528683a1c12ced0119608575)))))))))

private def pk5 : ℤ :=
    ((B:ℤ)-9) * ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0xb4e100000000000000 * block 566 9 0x120188a882d1448fc47f2332684efa30ea537ff5b97d3b196c92e3736322687809739bddf03f03338fcd843c020a70601b57c11d2e038a99c9c4dc09a167b8cb0e8117b5b41c7f38a1ba5745b3e4349e6afebd1fc13980273a35f57a9e12a1a9c504f8481d7559c2a7b61e47d2d99ed2f573652ecfdb4cbb0f0e650b8ab987fb3965896067b6f81adc9f045965289abac72f4059b922e033eaef58d5a9794af4b3c217de21611dcae8c0ed035dace64d20f4e998a91d1b1fe2ce320a103467e043074f47f57627e520f07f7c7758025abf3fff10664e797b53e1a1fc92af9ad97b19cd08ff700b6619d9303e1f9b5619d5b98e122ce758dc024afa59f637a6e69b502ecb3de1121b47ccd46505cc8c292df2ad6af02a853d434901f5c2f25ebe5c31f71953a474382abae204e7bbd78c68c9a1eb26a0c7f3e2814e643a3453a69496d22916a785ccfdfcc316b5de5ecd98770537b407b97f5f147a2d346ab5ce4008635b2e3a4df3a54785f843606c22a2929b50fb4bdcbfcf3fe1007e41ba9c133c997ec97f453245c374f7af35467f64e49464f7e44a9cb4b167a827cbc14495b0d46fd790f000205da6f2700c28ed4747dcd7a6f39ccb685314b3d68e90f4420dccf70a646915bd1026ee3520f5e6303e3aaa253ab7c8f551ce1a23f7db4646dd7e106053ddbb9b81e128f20000800b8bc5cfc08820a2a2d0713911213e3ecf2c9f85c7db8b496ccec1e0de1629102ff51d7279b73e05b6475d985994df6aa70c5b027670cd90a7f2c231d63d68a70dadbc7000020016ea55d545e39dabe8b2904965881f88884707d3bda4fa86eb144030b5b16583e9cf377130865632f1ae0974500a0c76634b292d7b6b5a0f9a450be56fe541fa2c3ec000000 + (B:ℤ)^9 * (
    0x157000000000 * block 596 17 0x8dfc8f57e845247578213c4ec1263b063534bff9036e10afe081763ead46cecf9761b1f421f68b500156155ded51d9066bda8a79c4eb5ae73e44375fd78a5c87c2323672b10c6df9b1f26aa09492d6c8e28f86bb7355dd243ff38dbaa1007a116782d88b210c38245b26e2f96c8df0ee619c45961b69780ec93d5ef2c2ff3ff8e8075b62ea4495e5f86ae0549b9a133b4fb1b45f196e20e87aec7f378bc54262257c06d228f262c75c80c5b4f818922628ce7d9a5af185b3f1eac651616019c843bf0bb5bfe035715f2c68be4320e38befa3535790e12be9a5f9aab75cd632c2d9592d025c91868870c227953d3a10c3bc258cf2abd9b4884ab7658c708da9230d3b3a0c508f034db1ecfbebc3d26b4da1d5a59e164a9670fd07083cff5b8feb0f9000b6777b7cd9500a85fc2736053e2ab4d0ac517032dd0978a4eefb2f6e43b9b80820883df7f85d11552c0f29cd909ed52c7c8903a77242c3fd0a05385d56096107734d3538eb3a185070a04536dcc8999d36cf57b088d6e9c4e5fa7011dac12dc73a7c0a432bd785f6f46978eda3f9b6a1e39c7839f5e844897c998f7345a1042213a942853e2926591727182f8ce984642ddf4cff3402e3918c0ac0ec99eb46eb41a377e4c63a1f880b9eb131404f50dca13659c338a856a90890ee96ca44647488ad402e036a94ba18f39fb050231363476bf9689333aa8c0ef61b15a373c364e7da6a02362e008385385a7bc2de88b8c47417e087ffacef4aa032606ec8afcc93e2ea09d88d62f3ce4e8bbded8ade268509ce83c4d372f960fec88b978e7159fa05ca21274d6ee44e9c38a9a6907f92404036f25d3ec6cb0e87a61e9570f61015889dacc70a5f246a786521eb6a645e9c6e44b396ff46a146d945463269d113e3a4da75d5c55956cd703c2fe7e7293b58dc490caaf5e19fcb61b00d68d08e8edcc921b1e94c0334b9a1eda84e67f7191408b6a8911c96c1c9a63474fd1e6961a23a8ea4a5b6d50bc9600aed4b2561b899a7b8f64b72d61037d5e580c2f49d0f4f2a4a75ce80dbbfda2257d52d8995440dfccbb62102ade9e83355edbd33e59c2a9c9152be11646f7b3f8f14c55d4c3fda177ebd0ce41f696846efe78cca5196b58d74c6921742076f4ad22de29cefe8056f32c4440ceb0527c1cb6dd24d52e364e00098e6b582599bbb5b6507eaea8d6c065c8c70949e76bad2c60555b2f23f9650f10407d605bde7c9caab6f7933c8e51c27058d6bad117cc80018b96dae0b53317a07628208c7adabff40f978c090fbd125e24550b83c5987d38b1d0b9d51bdeb76bb6cc415ec9dcec3b71e9515c65225f29ef2de40bd6b5e4235c787df42762a1a3f00081998f134530242dd31bbb42f9abe4d0d95b24bba7222b419937d3e77af322676995c5eb395e51f34930cc0bb740fd2fda67235bff40b5f903d18933218da4bd2fd1b0cae0b65a451b000d7d2628eed3c95abd2a1afd95586c9c13366b1f28f925e7c7a4586952919f7695427cd2c166b150f7cf2a35ae020ba8d67599fea871b8de9dc3a2767e6e7b7ce6b38994626254c07ec00093ad5f24bd78b812ccec94b4636e83b1a98223637854f5a3ac593730bc55eef9176b0ba45e120b14d1cc14409e29091aefa8dab1f54bb615fc65225ed5b190cf5b7ba21e28197b61100004fb5d9abc5c1382e820a8c8a62a511d6436366836c268553d2f61134421ba848aa5a3c9a2c870c167e1a2ade70b6eea63369900ecd9e5033cbdff67d2d5358e590b7949877ecb31b40000 + (B:ℤ)^17 * (
    0x2ae00000 * block 608 19 0x800001e112aeecd65dafc9e2d99ab2a87d411f493d40d8d49b6b206404142b19155b109dd13fb924445ad4f9dc1a19a344f5ba4b22187c72d01b184c607e29aac7a2480bc889d441682111d47ffffe251ec4ccd6c43d5b1e9d342065697dd38518101e928a630942cbf316299529e1cc9fe49d0d5cf2ca7ca7730a4430345c035292accb4a8a422901f7099b0947d88128e2cd0e6ce137857fffef0d5ad0e1503f468d04fa44d2c574fba25b2f5fe1ebf79a6caad570cfff1f7c59b84732a7571365a133bd23c15523061d86aa9bb12f5c5be426860dd7eee3873b3b690726330341548c80000e40e29c4c1526431cc158e3e3f0b6234def7ea449468814e776144e8924107240366e08f92ba67cafa45e9fc0c005aecda13a3b8af76cfaa05957795bd7f6fd83ebf16125804f3912e1800080cf7ed1c516b22489feb2aa918e500c42a32ce5232937bfce150e45be4358edd63574193029a8eb33200f0727f7003ad76766e5e15188d4d7c1aa733e6909f534ec007aebf529ea682a7fff8fd7a3e946cd292a97bcbbdd02e1bdae1c3880281cf3c05c12db26b0f1bc1870c6eb21d71297056c752a0d7aa8f0a6a8083d07e94d4e90c3602e962cb376fb98d4ef1e3e0d81956014c47ffcc26e012cbbefee547ea3fc7c026c2c09fbf5372a40fcf4ad2b962019b23ed244f75bcca55aaf5a15455052639d64b1b8837b066a9acfb789a32d73032b612010fb2fa63d1e756ad0e62a8003b0ae421cf5ca9d27d8acd6e6061bbadcff8e258d3c36e9b93a8e82969154987619346ed9af1a40a46fee98e4b20755e3c789165360b97ad9097be1d63901ef64a637cb59ab5565484c52801237b4bca36c9bf35d974e34308f5cb8b232ec27266a55b1ca0476e1f282b9225b5658ae748a7173266c73d7d530fdacaef546c5cbc390dbc42fc027f0740446e550bbf5eef392b34c03767fe21a9dd2ced66c5b3ad0ac1d6eed9650a17789690de600faa953770ce4b2cbd6896304463d1c3b9160dbaaa394e5d8bd6795a23bb848206640c4be2b57c50e5bd39691da182930947192287fa158df76371b00e54d0abcef4aff62fcc5150578decd7d8fc6cc9a50162968d36d7bd7f82e25548f9dbe33a9d4a012fe6347082474970609b7a8b9c37b8e928175e250dbbed7b9a0294e1080cd0755ddf668d60a6eb1a3066557822da7daafe9738b982e336613a486ff1432b27d5730faebf4d97ac51614662b7415d9e0e2c37ad7e8835d627b5f511eae062612bd5668c591540a030081dccab52e3f200cd228c60161635997db938166a1499932ddabd9ac7098d5168ec41906b5d3645dc41f05db98028248a9987392c085d8e5ea67bd75daab945c5a6c7a67c43edf4b91ec46407bac1868331db49e45516213ccb72ad65e634040f5c187ed4653e5b0a2cb209c59882906ae8e87d597b4761bc471ec30f3a69d2416aabeaca3adc7e8efad56c804babd2c0437481035f5c8c07716916175ede11b04c2c70f91c75ab0abc7ba13e89621891cee53193962a3fca3de0373ee84d9c1da305f1ba65c2ed91bcc13a87c5758f98d70a99e1837828597cee2c64eb957891857550091becf85fd0d556208c2cbd9e705e85b4bd9100cb18fb95614d45776f0a7c66e38522564e43d7de24926a3af8eef0f473ae62f62ef0501b05e036be5c170b796014020724583746d40325800a5708b33a838f3d53fdbda0272271c50a6180020d5e2ec53a46d868aaddfc4570fc6df13ccba1c38349a2ce63b728fd29a9d7ff17168cdcf85b0e1bd097794ac6b94264a0aec7418e312fc004a971352cac08831e3c840e14a37629aef531dbcc47dc3a1f6dffcecbfd3dbcd9f1fbfdf13e55af49af727b8a60feafd898e7329fbae67773901cdfdab57c46ef9dab51b8b0f648c6fbae8000034e2878cb234fdb0c683ba9ac3ff2f805f99eec2c916f0f380077a10864a7ab2ec8644a09cfc37e0be6c83f486b4675a4c038d20765ded08546a72538a6446461fef53a005336c2cd3d000 + (B:ℤ)^19 * (
    0x2ae00000 * block 583 15 0xfffffffc60b1f4ed0520b2e5fd67de91da36ef2681298c641b0e4d6b20227b9e90d948026f03a0fde2fefd56293fff65f60007480b57653b59fb20b49cf708c727941bc9bd1a97b2f9ffffffce55560865489612ddf08bdc27b667d94509914da059ac17ba0119be82adc231c47651b3bd1dfb3c771e19c122c791a4c21d7813cbc17ceb10a7eade60d121ec8e4debd33fc4000000e4a55613aef0f50793fceb8adffb536d887ef6696e158e6a571d63e7fcd0566f2affde375f513a32c627b41b8f02fd3db3158c618be9eaa89933aa00a55c09d322b616da2ce800002ecd3b0b83d0380f1d29f75155fbf3bf16005db44faa88b17fc603b2e79365f732331eaf8c863281b223e0426f6113be53a7417fc33fb0bff2bd24f8872d15e156b48bae694f8fffff50e744cc62b0dc01c5956b1e7a34697020e0e04b0cf964395b4a2a2aea42c96cebf714705d1845a624150b8fb4b9ecd76c84a02b40f97cfedeb5e65f7e5d2059a5d883c76a7b1fffea31d9458d8f56e223f3618799c14ba63c4ebb75ad88df318ee205c68b129d03e116e27761f84116627dc84a963f7fb0ea3ee2df0f0e2f318a3a423f881b4d4e07cb70ba25ea2a400056a895453c2bf5cc176796db3ccf693afc045281760980aaafeb0647851bbe5666c249d85817e1ddaceb4ad73993d9fc085fc10253fa333452df2168e167758a06fcd35896f904800759a3e6f5743d108fd835968f42de39a35d728772a2fa41a02361dc26f8c03bddc1dbf00009e13315b4baafd2816f0a31a79000c9398d6f5ecd9f6560b5423bd43d4aaeae1493c0ffe328a7b2824f199734f9a7844fee5c770a3e0114742bc8ddd9d893d8b5677e6dc325cf61b464202025d83dc56f954baa87cdd1f0d85cacd18b98bd97b7660c49fef4c812f71bc6d9fe01cb39a5d4cf23a68637c0fcf8912b69ed71d2b9b7ce67ef2fd060963a9d87768bf53b2097c84b34b4fdc1ab7479bd4c4ef0ff756f81b26b7dc4686d5803a8e09fb3e5d4f3512d2407263fa3bad6dba8f00263572faef0f10055fc92f23755cf2a0fe670aa48e31c51738da7648fb9880417612fd16892576aaee7f4ea70b6e096afa789bd0e0fa8abbe6a761eb1768f88743f163a4bedcd455f14e00eae1a395ef06c7e3e865b3969478e46f72d103203042621d6125937d40e628d25fba8c5d9e45df533f2d0cf6f096ec4b9c6db1d28a20bfe9f332136928e9bdf2332eb9ef6e9656ff3164c58f9526f849b4ec83cd13698f13fd320ee5e2a71faacdf0db22193e0c63bb70cc75fbd11154543fa03232b7d35716dd36ecc56d2004d2fbcb6dde349623cb219b3166b3405649489911ba817fa1562f1857b13093214b606de7444c13ad163941cefa180d639f06801469b452ded9b39516172a6fba0a51c86cbca417d8e5ee01fb9eeed78182f489fa6149739b26e769bb8933f09b745d4ff8f3a2c46d395affcf7986b4935e35b1e8bed3f2d9d99b70dd092da38dc1eec8f661bcb3ded7dd826700d19fb14c80bec1da457ad + (B:ℤ)^15 * (
    0x101400000 * block 548 13 0x800000323891465e37eec7bd569f6b25af4b56024f83b9ef717d4decac793247f221b7c0a40c8436ab74eb9f73cb9e05a502349531d4ea68eeff8711febab9d448b6195477fffffaa00b4c3c275a6a7f56a9ed6bd14e72d6ff976f1bca922a69a849eb29afcab36dbb22ac43a0e863acbafb18ba4e3d3df59a56d5f731ad9d15933dd85180dbef9d547ffff68d04161539a6eb556e31caa2de9dd495329b275de4d9a9679241db2df7027895c60217c4bf1fe072baa89cc34835fafa2a824adce95867ad7aef02471a92590d8fb80001c579bde051daf12bd5c559ce5e732e279094cd693bb322b6c100b3775dad03da410cd8323f31c4cffcfa526bf334aefdcbcf932bd17ea68b9a5f57e6e7d12e5ac04d80010f37749c59028a8b3547ab90ea3150a0f82dee0da2467254990b0b0e3f735bf253d021a032f1c0fac6c3411ebf986d91c66ffcb54faced1a258502aa97f5e795209157ffb6448bb6933606ef7c6d2e4a824d90ff00e96fa7c7e9c427ae95101ea4f62c0947205efda6f7981c635dfe56a900716623e791dbb1eed4935d703fcdecc655ce06f1fc7fecd0fe5e83d5ad9538bc6d6b9a874575ccaf9d5f20fb207baaf4216a7721362041b7e6090a52491ca25a8ecbc06b8d851dad9c71f2dd3d4bab4c7f1d1846c41085bfb0480793b6eb65b2f10bc55c03930488745fbdbe0b686df42bdbf60d34c975d24b08e315a622ad76ed9a3dd4696885bae6350bb9a9a1ed6c2f3ee81146831925396760bb7fd280b33b2ca6de8652ebe8d235a0ec6aeafd15461c59a8f1c30fb82dbda323a617dbc150809783c078616881491e5fa749fc4e402d763570eae8fe86690f43d34cc1ca888a877b7f70610effd31402f8235826c506a09dae340df0990a0339f5a7de42e1ef889b82b6517c25235bc3e2eb63d87ad9f84cdb5ef5bb3b2e6e65bfa564af2a82f49c8ed29181fdd43aa33b018ecfff88f11bab9c94c16b5780a5d8984b1487364908afa5ae8a1711e8d4883a6f03661fdd397ae2b6d356ddc01d0f297a7627a37ff83d7d46586c5a726dc062911fa6fdc53d23e012e31961b701418e63954b9ffb12369ff2ee8338e18985769651beb174042e1f1ec5886d40bdb1261cafcd4819f9d7c8cb36c18a0bc5c0f36f253084838792dbb3db1ce9b7e33269d9c530cd3fbb3c0001fbf78fe6520f2fac37310c89a0e8c50721dbc68acbeecc8d9e3b9b219d73a106b60811951f9320a6bcd07514bd8 + (B:ℤ)^13 * (
    0x15325e00000 * block 507 9 0x400030759932becf9ec1590ee82d388696bf0efccfb3c79ec00f5340812c81279fc55b3c8142685dc91f11e74e444556a37d0b16b1e201a7414e6b2a0c03f147fffc3a77607c1bca401d64f80ca35ce4595c4e48d40d1661ef0a388ae92d21758c3447d7aeea8a91e709cbf67bcad8366802c91c9906a095823b37e68a93d8ffdde34462bec740c22121db9372522e1ba8cb3c7d8d04aeeb2b1aad98fc7cbc49f4d418aeb3edaf47ceb15df4bfb39a68b291d1f289209209939de478d2c3600b8c315ef4d0a2ed7aa122b9d7b094cd838dbb6d55afabbc229bf112b524f004019a4e49cabe1d25847139700867f70bf00324a119d2b339aede2483d285940e2217ebc50e521ffaecd58f816dae89792273fc4a8aa2893a47172d83499e33f959b8648a6578717f42f2657b03d18a7f60b96de3f8ea07fe05b86bdb39e579ecd6dcda9749c5909ed53341df50425ca257c13429da4ba6494150e8f703c68d16687ced25ce5b22b49a65682df8941ebfa30fff952e032a778a7ae548798d7eab36818e3cd7c7ade87a8784657982ec427abde7a5b6188cacd382b7948a65a34ece0f3d205d87cab10e6e87fd90e6e78fcd83cb281642f44c1c571a53b43331ae43e95063dd803be964f0fd0d108af689b4d6bb0002190b050b11ccfd2ef625c726f3a35548a1286aac764dc534540780ba03d83fa68357bd6a20872e63180f09cf43ab91b38e159f9df35e0f3c28b7bf39a01297da8b040df9466620451d088524217c61e26cbed194a3536de364e1665a95e65704c7139a66f5e51 + (B:ℤ)^9 * (
    0xaae53bef8344400000 * block 456 8 0x7fffff70808118550b0d2504c523b0ecafe6438bc1987a7b0da30663dd0c1a16aec30b4b5a8cbf2f44b28f6cf11688c3018ec8fd4b52a7c3c080000e7cac075f01e46d4911e6714b761d69c4bc3c3e6397856ddf0097db513a64f464c81e3be056d733ac17b16dd3866e0cc9885e9a148af07ffff8ca4d9db923a0e8ef30cf8ea8a715efcab6fb7094e3708c8cc12bf9266ada899452701b5400ca55684dade71040b244bbe27736d3a5587ff8c17e3c8a308d7cedd4182c9a46c4b15a93d485d816098e73f167bc0611c2d62775b4ca6eb9137d5635ae6e211627ddc83bf718c415369080288f968870b8da680de2c194a102e32041cd85e0652ebc66a4470f19a240caeb264607c3b509f05c01162d5ffa0d939fc5783a693a2178fe81f6d7c827074c9737c5e519d7cd26ac3ce9fb101994b7fa3e96e53db29fd27bd81d8d5f3a80c1c7a18bb43da8f38a0480bae7ad839965a9c26adfd7f82930273504b6b90abcda50176d9c1876695e01c2c77249c69193581c9841e5f38b625107d20fc8674e2989bf9d0eb2534ffa1479373f94aa449b6141130047893627f9940e30319ccb75cfbc32a6527132a435ee1f9374cf06ffb2b3e613ff2ea4a33fbb11898e1dd9c23accd256 + (B:ℤ)^8 * (
    0x1569f7d5e25c932a0926e1fd70f64000000 * block 364 6 0x800017af462543aab6cb9ecbccb80188d9a5f8ffb3f34f33573cff6979dd66b606bc148b5a8215c4b3f68117f287ffdefe44d41bec9212762bd2d39561e3313905b1ad913cea7db3b1e25d8d9fb75f78d126729df8ee719c0163708007ebfc3578e5847169c38f9a49131046877f4579ecefe7509fb3f29dffdf129992fd63a7bd9d998da9cf4178e803dab4307dddf3e7634de4134142fcd407d6e46eedf7b604fec8597365d2d660e4aae9161ecd08d20b1f96200a84f7ee0a5bb1637c89938f923f0f112cc44d1819e4ead86b8b7c4412fdf45bac5a223adfa590f4c7df796d696f120191a0e1cb4be72edef4ac1a7cd55ee03824e79c610df387b074fb480bd07ac09608fd805ccd39b0c26a520934 + (B:ℤ)^6 * (
    0x5b331e21a861cd2511f1278d2455711d49c9a94631b6bebae8c7600000000 * block 236 6 0x7fffffbd24cb8c2cf3327945afec5ac66440ab881c2bcda4332ad73ff0080002232eaf9116326e28e2f4cf8ca5aefe1e8fb95bef0b9e40ab8e2e007ff860dfb2e8695355478ed1c5a56ce09345e11b1f41eb92371ae3bb93880efd20c503d140d1e3c6e98dfd41450468685de9150d4bb09c913504c06fb1a67dda0de2cd812dedba80073758eab6e14b52071651f5a78889a82e9a4e38c488208097500d432395064c5e421b825b525a824e4626742201)))))))))

private def pk6 : ℤ :=
    ((B:ℤ)-8) * ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x675c0000000000000 * block 570 9 0x383f395af1d40f98d8457cf24cbbf6f44e1faf532fc3a01a5c155d0f5a0f72bc6c71bf9bfed2ed24ec7e44ca3a226bec155f16f016557aae0d267f6ecbee489783318bde979a4c33c5e9d01b5e1a12208a74901bb5640ad558e4b32b521478020642a1cc238e1a47b3ca9905f2cdbc8660ef14552a41cb9254c6321379ecaa890b1e43a8fa8171bcdd3a06cdb02b39966a75a06618165620cc74921944e0518b7ee5211a1934449d65167fd2acdd72041b6c95bbd41f5f9af080261f27fb8817076579e9aed9ab7e9ba873bc1da3cf0a7088dd9937789086a086987e223dfe468ea0374b136b87b92ceb72da238c0a48e0551956079370b3569cbd4aed00c72a3645c114d6499a6a28104b0739eaa23762c4124fc9acc1f869d0dde74020a75ea0c377d88f33ee61078ed1c3d7ddc3f79beab58bdc01fb396dfbcf10df48544435e6aed83d796d4aad6474289f89168c78740e513ab3eaff6f1679287dda577bccd53e8007c2ae2b55e856933eb1a27309533d5839c0f8c24b211829d35318a637f3053666506341e974990b7789174bf8f06a545fcf4c80c2fe794e9e068957bc60d010d761356209830001fc7b9076eb07d657d46fb955a397aec641a773659e8221fab483321e2c980f927d5cee5ea8688ac9c9fc91eebffdfbb48ec3a189947efb3a2f3fea3cbe6b24149997950c9280007ff95677db8436f0656b3d908ba8145a4f15a2a727af336050edb1b109751729aacc7fe4415d53c5933af3b6a6b4e1b027bd9c08035bcb1d36cfeb8aed5427f047ea1812da00001fff155335e033eef637ddae6502ece33822cf9ed43ca5a8ded174e1a26a2b6b945371acb4da3d76cd25b7eda2a4ae3759dca609107e68678654e2569cacb98ceec1a9328000000 + (B:ℤ)^9 * (
    0x3100000000 * block 602 18 0x8f6ffc1b255a905fc16e85870a7df5459a61cb4102b3fb8c7b53cef78b4be4583c2867f66a996009cf8a92bba5448c1802c0486b50209ce556de6f85c0b50684bf6d8b486b676761698ef75f87158cfb81974b47f18e238b0fb67b699ca748aaf953180ec2bd006c718b0c60109d3ad025cc95cd580ff83c10cb01935e88c4b70de2e8004efdf6894e864fd4b8393357abcbed1f5033e5bd476ebf523921920934561f586088608498abc40fdf3b8b945a77e079edebac11c61b7d7571cfb210b923709e2877749dd91ce1f2a8ff9eb9b398b38cb46db2fce7da61606a9fd4472c39f8bdb80991c6ffcab746070e4c0587df86ed97d082ff776edee4975cb0cc67c1794b420fefbc2d6b5b103ac63ccf2fe11841d0a62d7572f7833c2825b2704b5eeed9901e7af728250e9a0ac092ae8b85003a5cce34603bbff48fb5074184ce94686154f3b77352747e54f0338a0ef440ca36de75ca18c1a2717a01660f75dcbdefdccd0fe2cf2426eb4d5c3c33c54bb21244984dcb5f2356649acb0277170e6df46679c80f1fc64f6ab8b9dac1f54adb71a37b81023915252ca2ab0ce80d2a7e9345f34f6c2bef1b4192dedef8c7c2bac5c986eaba6ca9be064e305e2e1cded93a02a74f5c00c385d2d10ca1c62e29f950e79f20c696440c738648540887ed07f62d6855f5c40a611643b602b5ba55d7bbd3437b01f3095ef3af019883cdd880650582852c570d3be6a1d2bc218823554b95ed7f86c817ca940ab885d774378f5fc9028a6e7214271acdafd61661f8ad1bacf7d070b48953438c92aa173e6f29a0d4958a9f6c3143f1f68fe91427204010747c48ee12e890d20c0152a71304cff51b25c6ae6dfbb8c1718143dbccf4e8fc391e485e1e532d974a4f22066f3461dec9332b5108f4dc988e3d24d1d6b9a6992c43fd95f862f2f9089b911608dd34aaac702ae36648c354a5934ec573dfc6a48eed867048c165c130ac1727deb51ce47124e93c9fe4b8d7b1e1e45467ec7c54e217482e29cc0ccb8656283e25929f68298c216583d4cbc8a0ffee7728049557303e549c0712625b2b5eef7d061efc9d67ee691da7711d41a32ae0f26296ef2e6a9b2c8bcff3b4b205815ea7e6a875efbfe24f1375d8f0bb209d0953c16f5649145d6ee9500d1bc8012fdcc2a2e1a1d6db866eb34132f5fb46f2297f80c2b212345aefc79f954c0abd730d3f677e986b7af8a9b44ccac1256cb2beb37960ad4c6f1ab18ea1a8b2e5c0645b5f28a1831d6169eb0093d0dddd3d36287ff85ab938de9c43640f2fd3fc94f777800e73218511ea3506f3a57e3617fccadc5ff173a860b45ecb6b74b6721110f9392572df904897d1cf379a9a19757bf9fe88a0802e159a351151d6c583635db4fa6c801c0a705dca040d0c4534c268ca4d942f607c66111b2f2011e60366c522d5aafdf3f9558b047c31aec43467e1453490bc0e1b70e7352cb0716cccef80087f20de2b070b91fb581882f163289bec47b5f01da22e70342c0625313f404ecbc751c0c14bba29369f4f95b0644d9dfc171e294f37591ce1f42e4f0d1db35ca03b39d3466a56a7dc9500013ec7373d828c26b603f9ad5849b0472cfcbce5fb6407c8e7df6a81268828644d1db7d0a0d473c1e4b561627f20832db484341976f7c8b4417d4d5dfc03d51ebbc806f25c314db8a15880006d0f4de3ae53a369d5cf121a56543fee5fb75813d19beb2407a20c43da14f23969e5cd048c751e7df2d4307ecf95721a1dd975ced26e987530037a92561e4397fd8df484af9104ef29000026be819b9b20fea8b869ecf10b5d6615bcdef073af7c1cc3b57c6c3f996411c65bbf780b6f3220a7f841f2caea5c619effb0e81c9c8d5dfcd50cf5e820beae5268734cd462db4cb59080000 + (B:ℤ)^18 * (
    0xc40000 * block 612 18 0x7ffffbb49e294dad4c2fbde3ddd916baac176d7906cb488da9a5f672cde6b6a58140cc9ccb3c275aba84d4d95b94c16142720f476e662a5845085e19ebebbfc88e30f3423428839a248547be77ffffb3c6f6d62c8ca4d79e53a0772ad96a0e3b7e83c355bb95377e519dce3e1b17cae3762d486930a38561fc67eb1e456c36db7c04716117b64f32c8b4915d66915e9ce1113e3e44db95e6c3800025ebcaa8be912c77fac613ba122afaacfabe18a2ff1d9ff6853ba158d46abc8092dc114d8404d1117f2c2838fa4e6968f2e20f4d9c770adb7b2d0c39227f0a217fd0214e33c33d6ba6669800025f308b15229097255b57189f574bca9e12ad8061c849e87e00348dc5b2aea0477a4d81edf4b236bf63e327ccc385c0f9821ade3ac8126679a5c643ed409fe26458702ea930bd5633e3d37ffedb1331b994ad5193a923ffe81eb313b1ed1b192fb3becd2f699b771aef94e1deab2896047b6a4d8fb983f145cbacd19c9589330c427e940946859417581d661b1d831ec3b09863dc6ff987fff17af3803a15ab792826143be6ba61da74b3799dbe0a6159666c7bbfd18d72ce2f9b3077d857511572cd39159f0004928bb2907150bf7d2b0b88b30e3421822a84b0af48b64846b046989e8007d11245ba4019b629966b7bf8cf82941e9192de39bd07a50dfd570b03ea6a52b0a6d782d1b2ffd257f80bd0b4c2233ba3951a4e67adb831dcead6e6387353354080d122446d445031f1f548003bd8b89abd644b245931d9b09e75b0e37eab867fd3c73592c734191df13f9f96e47d5e7e0285c37e21dd2f19e73cb84c2d741b1c89dee5fda8ad95c239e51efaca9a2a0ec8e33c446213807fd01c21a52b7fbccedef7ac9281e14443ff6d998e912ab8e88bae869f18a6444bcd2b5556279ac31009b250c40898bc568107ac59099a0795af941c5bb742956dee9a0c196897236b7cb90627ffada391f0edb9e003aab61fdfb1ba130447d04b0883b4fd2ab1988ee2565ff009384f07f966b985a5442413c1c47a6334a13475882b1413850579d422a4e495438aae34d4e66746fd389ae48109818a90c5370847d053cd6886a87e5c9542c8756b4188c3817f2f9add500ad3941a74087554cafc30d71b1f0d04bea32188607f3725c91ee3c4d412419765a3c95cd7eb4be1d70063aed107fc6ea28004bef849cd52fefce47a43d30fb89dacdfb33702f238af23cd672238aeb6c334ab660ef78b5129b00e4d114e10be77ffcead4c4fbae5442bdc5760487874cd8d215b67812b175ce07ad593e27c560d19294ed33ac902299d2be7ab162f0b9a8b30be2c5537b192187af1a9ce66df87e3155bf8b48713cfd429c6225c559395a8ede510a7b8ed5d2fe5722a8fadc54cba7d5c3c50082058f216d3ddbf0d87b05c374bb4a2556157546e21647871908737b9e2290e36c3541877b8f1a5d64cbbd0534764902876ef353e3cdce3d7a450981b8a6415e0c9a481d565c5f786674390c09683e72d535af5273c8484769d8fda0b787929847292d911cbcf67c25d97b1b759fb136cbf2161e5ec61395b950dbb4432126c798b76de0355022018f45ca429741458c9f085e662bb8a44080770060ce739e8bb49c60518446d8f678d7f606ac30946b629ac80d9a8a65ffc473163feab52c745cf245d1016b5a4156feb9b98302a623824adfd47fc631959eff5bf54dcb2248a2b11e87a002d3ebeaab241ff108f6bfc68d98d616332097a77e0d6f858cce2be530709bb5633480a3a81b0c7fda604de3def0426bb722e675f4d4d2efad2569564e9265ae3c6788dabccf3c5a37b573bc0097d94d49e77c99cd9108239c8a8b8870003879b3c72f2e7019341e0a70e178ad8dedf50a5996d5cf83617ba3ab312efe4ece053a7bb8e31d89a51ad8d5c5c7ac658ebc06a6278167702171800 + (B:ℤ)^18 * (
    0xc40000 * block 588 14 0x80000015c0af722809fa52546b75f7039571a3a4a745981ea20d473bf8299bcbeb0472c9080c3663773bc6248ff9eaf922ffb56a6d88648c2d7e0c04eb4a398659196e0d398705262268000008b96e60919a6a35886b4f8edbcbebbe7297c7ad68f9ec6c0e4524b8007a10610548b93a25180780ca418ac9f7dd029a4d107f02b71b3fca7f9d5b2cd50eabbbf78d367d7e47327ffffbe2a385ebe7b35dfffb2028c43f476b50c846d45502af5b7d45e06a5cc890673bdd518be39f5f7dece910879bf0ebd0076e6b0dff18a9b4ec605ef110c2b897b2944f5e7d5852c7ffff05c9c0c462e4b3eb4797b6824c0805e771273fb0432cd959fd800ec3040c6c75cf9638f9f176dbbbcd93df01c657a22f1a2e1455013aca50d827f8ab5366969e0332728a7172e8800079d44902049163268bf943aa7ae5684b3c52e4296cc133e24ec8e067101e931f6713fec1f81a38bafe67b5d6c4e73ac9f7766ece5c46eb182874dd46c4feb1c9439b4ff39095cd480012308de7ca5780e4faf67fe2d7bc81fd66756ca85ad12e091f942aeced272f091d37dc904f920e6ee9eaddbe41a56bea4e7d5b69de8ce54d817fcbc0f5c6c2fb4a507f0b499e64807ff5e2eb63d625aa85a90efdb56dda90e891980d568abd270da8c738e9454ab260f4d5b328a321c610122446e0ac37df190636cda881782eea2f819e0fe58ad1f5b1680177e832d0b3a7feecf6d6e139736d254d8a5119c745e0da508f78387cbe56962739c5084c70f09c252bc845472e99a4a520ec0b62f08cf7e57869ada120bee45f0380735f21c695c8582eea6d2b3b3280a95eb6e45ef00ae981d7c502f2e8e4b3d78e6c6fea0bd4c38e7f514d30bd4db3df8dfc856a6b2dbda6ce4bfd58db0175cfdaea18c37e6c844a8b4ea96802676d4bc0530d5073540fa80e7954fcc805900c5c2624bd9d731d0aaa634cbc7313495d3e428dd839174a241d69c83b846b5327e8072cb2390e745d7a61a2e55743ed38ab37969352130de6b1354eaf95dbfc912276d3b89ea3320366a99174696ad5c212ba9d1db7f5a609e455c88fa8abdedf08d8c48ea048afcd025e4acd285ca94c9e0fd551aa5ba3c6c339e7397bc37ad1e7e26aec56fe6f74be20174c99982934f2ea61a7553c8393a97a2c9de60f1f20d9dc4f18d16a8b8ba4ba683cdf12e657c34b785a256cc0c23bf473611ff4b94ffbaceafd588acc05a07723ec9e0179e8d2dfc7e1ec264af224a16a623d806c23357818b49c781f2973a54c578fa7c4225bab9d2b03e90ca47101260fdbf126230cfd1e21ff91aa8b37fcb9731249ad0f5440ad0f761c36b76e5edb4fb71fdb29a576e3b76d5c2acc5d456755ae95845f64ab8b37757e166fed98091050c1d4482b8c69087bedfcf73157b7609bf61b5bfaffdb8d225d6e7c1ea4e6857dcf9a989c19b394e56117 + (B:ℤ)^14 * (
    0xc40000 * block 557 16 0x8000000005ee08da98f2ca485663fb8999b2b80920c8404d4438fcc6fe11180f36f6965c625b8c31528b14a7f96da608d62dda33e86885c54853a465bb8772d63e2d3616144c00000024577336482325ec7a61a905c0d7d316cc1992029dae463c1177dbd2c61cc52d6f639071f1882cd5c0f4754671c719c38c1bbd5aaf78f2f126d2110f6ef63d162290dffffff98e87807f0d2db7d4fce1620d179bf3dda163de36a894f31a350e499afe526bb3ee31b7c5fa6c6d9dbc9236ec886f084f2ccf8670b390bc703f670dec4e94c0bb9a98fffffe7ff2fa723770638a22617f90c01be1ce1f410b27b333bd89cd2bef81e689ef68285da7d8e3f31be1732ae4bb80adb99b41aafb0b36e190853683d167a1602025dd3728000066862b674faa75bfb6c00c82c6eeb7dffee5172788914c087fb1835c7f07403bf8abf50df6cbe635024cb2cfe28a73d60ddc8e65cd14edf06b929bf6389c136afba464400006dcfed8a74b22f0b4e6d2cc43474808cbfe08d8dc3812f4111cc6ac5a58c8330b447d0d9fa6c26e0dafd3dea08c26ce80bea7f7e5bdcbb1de08006da97f61a5eb06c251fffc78fd5ed85e69b75e09ca94db6609b73acba8b261e374772beb746fa27c0c2e7616bfc04c7246a78be664e3802b44b0c16e77153881feca38567eeed4c8cf84c3dcc18b50000528b710e4cbd6496fad286bce759e41cd87f281b4d581b8b3561161ca5e09516f882853d7afcb8a8f13d048b51ea3aae963b97f40b1d72de5bc6e611a814d1abdff03e480144e66b312fd7502895881f2283eaf7215cf4b81c4796fe7208f9ebfe52f906fa366d984edde5393ceb02249f7642be0cca4ecb862bb72ca3bf3ea2d219087f94b418799c3fedaa946fe5dd47996fd1f9e9b6f2ad4795c8bf118c2739c72f09a6b46a13944b73fcc887c19cb3412ac3964b42bb771418e16052b04a11e1b8ca0a18fbb1fa98a6afff8641fb308e79f08f37bee1321734298863dec335463d73d5e3a852468c1a757266c304232ccca10a489cd1e0aa26db6fc0d5ee28435f3eb75e2ff426f7931263742a65d9257049d0821691466357003c1db7c8bc65e5684517d0dd0291924ff0567efba041e658b92df6779c2359f61d80ec969d711f144f8c49bb837d01fd31faf1fcb74e86ccaad22b1d40368aeb1a9b13bab3bf73e9c097d71794dae342cf4e962467b08e3f678528b8fe3ed6c4e6681e8457a8a5979e708a9ef4b6308cd93afbe01857e042a83857aa25c68bdc49b7f0f23c72166f78810ffa00052f55ed57a9ceb5080f71ce6e9ce106dc0f2884fe81b170bb8bf22fb6cdbd9c24796d50e57b6251f6a8a3081aa0562eef38ba72d29aa1b172a3321c8e82e5202965ff5fc0262ec6ed794f8f06b91c81845937f5b50d07566a0126b953d5b7886e41da4d9633e5e7d14b090f4e329057a52cf25d1813d5987fa05126765253fb78a55bcde95a3960a8d590836517127de6cbdf37e4add9913be776c5803230aa16eb691fd362c96bbce22c4503bb7515caa8558605256d8870ea22356e3e80538b911ef9b5baa82 + (B:ℤ)^16 * (
    0x11087940000 * block 502 8 0x800297695e925f6ad0fe59c967c43dfb7cc8f72b82d51af47426321aa1c4813c7f61424ffd728f77075794efd56900edc319ba2933888f7cd4bb11c5e05739ffcfef2a89f74b26c369a529207f9e93f4c671b5e89788ac50d92d7c1dbbc67dc615a53610b18a7feff6c2070014ba21bfe4aa6a7864406e167a34f22f32e7fa6e9f5541f6268535df2909644412906bf5534a598af4d19ecebeee8ba480fbde41b9d7825fb4a1065252be27440fed32d128d84b158cb9f2ea2d5688dd60bc143eeae21715377c2179c547220c546caec9318ff3a8b76fd21b97562fa4ea8401a7ebba6007f9674228a4dfce6ec4fe837b644ed01769146eb635c49d845f25f232b06d7dd281e733904312f7825db9c7116359e1f661fd57f56433c4f0c218c8d8c809628d7550f5fa666dfe44e4a7c87700dc055984329dc6c554a23d1203bf035c20f972c04e2d8d08295554e355826adb9ff65626be25c0a9f7549eb44bff4985a71e4914c39569c4ff22e137f4e26aed170fa8636081273ec327c6d88e8913c987ec09e5e89c642db562ff650dd55b357dc6b865a22f8ff294f2d0a8a495da22da5d09bbedd2656c9f3a81e12e216b3fe088ed0e3458eb244551b91765169c93c67d351cd0a26dbb087f93c9b58a324b603922edfe5cd278528ff2a9683a41f54aadfae5acdbc18b9960c106c5e13dd93164491437 + (B:ℤ)^8 * (
    0x30d3c7fb4a1380000 * block 458 8 0x7fffff47fda2f0d66b19f9b31361f83bc2d9de54d9a0f97420aaa757887f9ce00aa7773fe0eaf270e6030c74b082c12929097f6a1fb6b19470200008b9dfc5b74ca814a11998a08067d85f1178dfe9bb1350399fc14c0dfaa68ff0491e1294271efd9a0cbf16ff937c32f02a52b770a5b5df07fff66e4a19c39c725dadaa93adc88e46fd6ca11450228bd2ddc8ea2343a05c7928319f40d83da20f1e834c137aa53d385dfb415a454f567e31ffc63036629caa2bfee61a412e62cc43b5a02de69715cd3f5f23be2b950eac1bd44123b1f06b160844951ed0efd9c6209d604ad4adf1f7f948809845d4d5556d8d03392e125fc523749a82999a85c76b06f26aca7d62b798d160d49496ecd98501493573f83306cbab726b648d8c23d7ec53209b160f4a3f636c42f09a8ae191af4ed5ed20d60e8766ec253d0deff288afd83ace46c4fe0471189640d2bc8de6db216a429a9adfabe85104642617d15b93b2c9f31c100524a7a9101eb928fb80ee55736f9c9d8e89c4bea289a22014c4133ca74b9ea18dbc9cdb33b1b106ce3e30b879e23f37a824013c64963e3931fc7e943b90c0904eb50e436d7247dca0a1586e551292d1f42e268333768a7cb4436f41a5b3d90bc560b5c70227c019 + (B:ℤ)^8 * (
    0x61e46cf653f0579b978d2dab28f800000 * block 367 6 0x200003c94ac4b02d6c7e7203357b3175623e66ce10b56da53f0d2dd1879bbc293ffd76451253c522c182e88bbdce3ffeaf5ebec0a8ecc2265c8a845fc0926ff31360bcd2f4b2d54814423b14b078e8980d6bff0ae543cb994eccd658801366688902e3e4f8e083c25d5562fc8f13f12ce96a3cb8d709bd2701c05cc6f56ea15388719ee43a186ee079f1002011c22472e9d7c8451443daba68a95be0494716d0dbd10caa13bebbad9727dcab183f74211ffe0c284ab8d4ba0f3aea3bedb17cecc7dd075b2d8586df7cd1913fdfab6d3a91de7d9f0d2a6ae37b85582253480bf7ee610ab9340850b068dfd2da079662b046e244ac6876a809ee74559cc7c3d41e0af5b9369aa01cfea9630887d4d46200174a35f + (B:ℤ)^6 * (
    0x341d35ca171350a777f78450a70c40a30597ce7140fab621a99680000000 * block 239 6 0x1ffffff72d14f9fcf38050da8ec19ed4cfaeada0ed8962f0ff16319ecf204000095beb9dd93deea199ea88a4cd063736a26e34cb4edd6a873c7af0a07ffba2b8111b02c5b765a840e2460e49309f168f12521d531d1b53a53f75012451e4ebd86910b26f1183f186585fdc7bdc188a196fc2fefc8f1329d1d3dd10b0e413d1cd5f41008ca5f275028ee7ce7d919180d813591ff3c65715fb4111e4e078c3b794d004dfbe67762cf3a4a6af417f4c5393303b557)))))))))

private def pk7 : ℤ :=
    ((B:ℤ)-7) * ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x1d88000000000000 * block 572 9 0x13e75c4ebad3e3fb8b43922adc5f585ab1e82f2aee3b5c6c6319d5eab9f6840122511af6d8df98f8ae88be34042c1fc71021a4437440b79c30003e298985cc5f9684630ef55a6bac53b854c8a7fca39567254980cac3db565bed9e8a6747ee5d4fa578fb282e3628524517ca675ffcc02e176984ab9ecae40f4a22fffc0c826689639916935f25e76511e7c3a6fd0a6375f8573e3892c60edf73469ac20c0bd23e9f45103c23466a56242a194ac1d5aa15c5b7bc81529d864f7130426d49cefdff2401200f80916d0d5db9f4f55351a216fbba6654606dff480f2abd6c2a54de528a8c6192665e5e8d9fecca88c03df7880efa59e48bb6ad08c8afeec72767f2ecf11b5b972e55467ed7b800a972c591453cde294bb4bf11868029f11c07aadec7afbc129c7d2eec82897e75362ddca644552fd01047f2e25796fc18f37774b9e6c402de767cc7b321b4808098a378d40a64ccf038a71edf4b73b21ae939bba48f7c886c0083b3d4dc53cf37c8389047a9d251fbdaf24455085f0e9bc76bea96b215933e91263acf5acb6f3b6fbd9e7feac04bf7e12e5c23590c30b70b351bd98d065b6b47f1e2e62c82340008078c54424c2c0749e55b51400aab7825e91ce495faf7c709d028f3e81e5bad91a0b29f6ced1cb8a7ade3e58fc7daf539721d51883360f09148ec22ea2be9c85a463c1da3bb0000800560e1f10ea95024d13609d480d3085d262f4155d160c5ee4b222785ab57dd9e324254c776f93b8d044c3ce162d5b6438e2a7a90a4febeb91fd8f2dff6297b290846f689400008003858b73e8fb37a5fa7b3bacdd8608b0fd194eb63ec21d9edf4e2d5c059291f4462b9931a50a86d290cfc86b5ce84441f2cbe9d110a1e4923a9b3de9041a3ddbc37a644000000 + (B:ℤ)^9 * (
    0xe0000000 * block 605 20 0x86b206dabcfc9a47ea93eff97a629bc48c4d4ba4747edcb6c1a6010ebc2191e3d6cb53ab15d94b11c6e0bc408a2358dd1e1cd83faffc0a7ac825502029289faf9af95a1a7f24296c489aa9cc42f80f5c880ff2f392527c7b029c7af32ec63e41c2aaeaf8078d4c3dcfe0b4e901ad5964ab273090963403251560d827b40934f991b9a8ece2ec816360f726fe6916d8c909e2ecfe74e3de5b77a769173b7dd423ee03a2dd940a0f3c9fae5406af366a3ffc7f3d2560780ecb89ad6499c47ae8de8b9a701c099929f78407059ed5f1f8afe54609ce5989f9f0a30a85a189ef386811ff88d97e21be805c9774cb7d6c3e0fcd62589dac0a1a67ee637e788ce3654680cce8101a4088b59e10c171d43b21ecaa331fca04d7bef54ff5016754abf36e1ea2b9c059084159c92520b23d44aa6cd94068b1985e8af1e6b172e06737099ab10d003dac078be54f1a235adac64403c78ca77338f6fbba289700cc263f064529e084437f91920afd9d26e56cecb7079526b841e5a37e019cbf51545af32117a94eb3730844525a1b428ce1a6902f693c2d5a69815cfd2621e01d70cc0895ddddd253a5d5100ab5c4f3a27277a5c73ad56e2af586ca1d7f81511c32019f129464a8cae2aa20fba0888a067306d799552c7ae7ccdc992eb35a88a318e713526739283d56d5afe24b7fb58e541c8d3f53f857348e09adf8fd3d37f39d19c7bcc0c38b4c304c3aede0e2d05ae0c1694034510a486e27918634da40d7e773b3fb7606d74463e20085daa2ad942095da9bb2f7c59b0ba37646a07640900b42348f16d24692bf5318e19eb5cd3fa17df20b0d259e7937fe2e917578ad546af8d572d6bf8653bf38e015ebd7ddd88b504cdc4d9a6e16ffd1fa9cf30bcca86271fc1e99fc7d4bb6227a7959bcbf37dba241509ff6e23bcd3bf8ec5c65c1fed17b2da95bf0b203731a854655053d25f6b6a1075e279bfc62a0ed3cc508b7b555eb1c4d2ec317c3a5393b5c850a008457337750370b66e449e3ae0aae78df6f802ff64c8f60f8cff09dc3de84abca8f1aa8983de4b39bffc80a0496eabfdb3a66ad70e6be9aefbc10c66a33867e743f4ba5113b45b88118a638ea64ad2686b69bf1914c918d2ddeb17c01f5509b2e55801cf7d28505da4af86ba8b613f11566c2975db700de2cc3a3f136f3b5511db522c9476d2ba42393623161849200fb1d2dec7771e5122d11b5a4c552d7ee7b298f81c24b825b03c58d9d3d05c6799333fea9eda4cf6327f324852180bcff83e80c535685f5123885044d69c80d6cf698a582aa026ab1a2733e59b27c7e50e71405ae5d162b8bed7a7e831d5b87d599a1b43d43f3a8bec85230e8e344d19ec574315256657fa3cd8d0101d7803eebb593b45a87da324f32ba446b824d9d3f0a0d41357aedf6acdb978dd5169c91fa773aea125127eb0a313e9c3285b3af4983aa3fa9e31ccd1fb15cc5c91928a62966ef24b100c0da76f80170d3ab8f8a4abbd76c919cbcb8dd0456a10a6402b55ba3754c0e7c10b6e78155e636a1b5a691336f09a55200bcb2e6bc58fed1479a3568e0dc1adf222c8c9427cf8906091d41da7c310880106eba1239d7929a24698e2796898ad6a994fcf679d29c1f8812551189f10ebe1361241cb3ca28dcdc830fd007c94d11f5b768ce88ef249df48b63ac64eccdb61199921195778ca3f5fd70008373ea50594c5301c57ef6fd93b15c9d1a7fc4d2579f15f37b4f3618872af72a6bb1c30fe900ce53e0cdff6e1e3c2208029c083c502f8aeba1cb2c6f5e3a591e5471b4896e0c235c460e000417d210a67ba3951459dc6f3a2fab4f50ab2632f3e96267ca2d314c0f813d7ffb56774610352325f0de92f143b885ec2b3d0c592e04bb9c9f9f37e706920c6cd4ad5e9803ac29ef324d800022c506d835b99446d0820a0132780844840804427e372607b8a46b4c7fe68f9b4c45478641fb7c331bb501969136381fd1101776b971b4c9ef21badcd604ceaf92dadc9dcb50b28d0d880000f67b4cbf9e8849f8c1b843a7b0c7a1d2fc02e1a38fc4fff6a8de9509bd869eef47424ae12559293d23a76f4f098d6f3e947d844ab7c8c7b4892365b8b460ae33db5b47436a355dcbb000000 + (B:ℤ)^20 * (
    0x38000 * block 614 15 0x20000fb5d5aab4bcfc24cff82e0dff4bc59f467040eda66c8cf3c60d8fa6ecc505ceb7a79261322f94876b9a8dba27e54cda9a2086881bd883e28f894b20f3e40fd70faa72e37ea3bf2aa45a7d7fffb9d8adb702b0b78b43cb04dc49cbec142b2876361e0c53cd9bbbf0c78b9bdecc5cc0c841b72cf19e61277040a3cc0e687724b2cdcacf52c3568846607745f4805f9d10ba4e9a1951d54875fff81da6ef64193cad40859712be7e5c8ed16f5aae7705bb2f7a0465dbf1ff892da050664ef0847183d9c5d278d2c565d6c17943bc52b6e61c8ddef80e73d5257a28cb4d808d5bc461d57ac1680025db11d83679a9eeb93aabc6058eef8d292e36573dab92efdfb67ada2f1ddea72934b444202cbc2d366682db5a41ac569be75e0afcb36bf2e1ecc6824315a02667de83f62d71af0f385584a0036e20c0f3dbd4bc961f51f9a987cf56631b5cc54a59a4d76cd5346afec08d084fa4d3a08bbc75318f48ed962b85fd8da7cae72052facfbb0c51951034a7c841a4995b8af1e72de463a6a79c7fed76a95dd071a3dff223f1dff62d586cf004dc33c1e54f10ece55901d7b4d3f663eae27c32988c87d45ecde63f2146c0c90f2ff0641a697312522b72e4fe091ed5bf1d7df9fb3559c45ca851feb65d4a963d6e6f47cddd868022570b1c696ee239efe7f5a005887a585427d8e019f2611038007ce91fcf7df27c95d47cedd6905b8d351f351c80e0831af3efc3e590b9da8f10716c1ce63da8080b75afb1feac61b09810182d692e71500e2de1fee7dc6261394361ae59654834f0f3ea2432d9ceccbf63741a3c149c400c8ccbb2218922e43e90d4bb6cddd159c3c584625ca627fc1a2142206aa4f190830cb48341fcbe20b961a35fdf43a1857b20070cb6c76448097bc15e5ac11461bdc7e30ebf3e5ad139aea13645b078f9f0e2dbbe6a1c9cfe25b7989c6bd3cfe35f77563e3e54e9b87cfcf44a4fa1e33d89af97d8d20735a209b934f602afa46a108d7d36cf8cf1e3ad5825599667835bc82fc45358d7dfff9f7b29f48bd7cb3c6ef315708465235006be6bba861310f49c54834681e237746ce3aa6bfd63e13c254bad96462445d575892af0cddf5d4df636935ec192638a219ecf4816d225168a6a0dc6e3b0a3fe290a138ec3ed401225ba0ae1443390ba5ae906dabb9380516e08f324b49b2d90b2e7cd1d0bb96fdfc337d1745186f73728cfa6217b68f850daa848bba569ced923ea1a0fb85217c3bbf9558d02d240b12f52d33ccb8b58f8623cc5670ca33ac3b9dc489ddf3027300dd7020eb9d9980698bcdacd742b1d8acd791cb944f6928a6428df147528e62956eceac6ecccb2ae78b0603198ff5998bc3de0aec0b9da25406cb4f00a1bd5d3f86308fb20b69d3455ae8040ae960e0fcfdd2ec198bf0ef4c2313bf0afae51d822faa936eca940d7ed664bd579605c885c347516c5fa56b05c28d258c565d504c7fe221493391b548d59474635f4baa30bdd66ac636d040082385f2a3e5827b7df767f20464890dfb73e9ca9bb0486088ac42776a4aaceb86033ef5d9c0dd22661747977a524b8414562048cd3ce11e3c5fe3e6b9f8118daee9ec63c7496b11da91381c00 + (B:ℤ)^15 * (
    0x38000 * block 594 14 0x7fffff9b3f40de16095d63334361a61a468a06bec612aa16c88797d78aab46f186ea965ecc2103264d6bd6cad0d4a7f84e1d095011d6ea92d99bf7da0f94a29cddf5804eb6c9e13455861fffffec4e6ae5e7feee80572c301686b95db28307176feea1e8eb102bcbb2ea9c3ca533751fd43dc0d8a8b1af8dbc81f0d11f20ea30bb7e668a1bd490a0a42c0c22253f9a3b84cb34ab880000c4e759a00dde1435f90788df33e5bfe8e01c2afb6b5787aef86eb9237847ae9d04626f0a037b5c29214c37f3e527656e6b33bdf56955a13cef9d5763a516e78d223bafef844ed971fffff82e972daa7744d2bc6f5e024b9273ac714be214842db2ba23ea58e3b7f59a874603bbc133a9c5ca16c5cc22ff9a8a400f3927cd9aaaabc2318c5fef3892b2dddcffceea7c0580407ffeffa021bc678aa307f6680cd6bfa7bd29e12e4ff2802ade07a0d94185555bd8c5291ba31217aa3b4c716c8b73b8970e487a41f9ca6be7f8f217e6f4afcb98fc01e1627d3db3aa948fa0002aa8d097a89a1ea3d63d00180cc9cea12a688fe865247df12be523ef8acfd42e1a3e21145b0e23654432db35104d824124d26b0ef2f62af73340ddab34bc66b6444b844d74e35249680105f5031e37dd5bfeb454107a054ba27cdb0eb75ebc8ab91d9011094beb179843985d59f2957a57b206468d7aa3682de1fe41cdf745b466f50c690b13ca1dd640092166f04d02f3cdd9ffc2ccbd342d3c68ab4e44ddffdba864ae481396298625d8e7cdb88a7f880dfad77a746a48641c9d8e3010d6c31bed5266bc2874091654436e20e666190cfa1618ea587d78e99e673d8a7f1f4e0478ea1423edfac46eaf23b1f39f2e28d52deb550ae3b21945e88236f3bbfe5abc1d3c3ac240611b1f79e70e52b18728b8f931624e4940af695e0f3dde32929db975d79d622226e03b10570f50325c10604d12473a790354d5b51f4e74e31e080b07dd39f735051e1d5e09cd6eb9d0f1506bcc1b5b9adf2f34ab3599516357e42e0f09dbdf842cd81028863ff28e4e2e7178a735536e43b31011e3f891da6b4696c1652f4a045b8e0aef2634e9ee76897924d7dbdac48dba3dff6d1921e036850aed8584733cd98795ef44fda16286e0def85d3a374aace9fcbd2245d2c402baba0a6784cf18c7c3fbe6afef30eca2f57095760b0e5416fe554319e49e37208fa3beacb0901c44647d09a62e1feb8c512cceeb9194f0e5fe852f463fe6a1c2b1a716989e682912a72709cf6f3ff63e35d343ee0da37d8df04819ea11dcbc0431b4ca5dddfd4103fe79813bbb0c0817424d874741b85ba399e85fab51323c26cb987603b7afa3584a7557d4a75fdf06c4fdb8e615c8e61ace244b9842397a2149e42f3c97926ee867a3218f7cabe49b277d03281c87809598bd422fcc3970ae06902ad0c54dceef2abc4344e6870785bab0ed4803d22a40b9494c1 + (B:ℤ)^14 * (
    0x70000 * block 564 12 0x7ffffa22234d12b7e9c354d293cb1f38b9a398fecd0a86604c5fdf13cc6e24d9698b459118afcd73a8b0f559836df9265d6c61551210eddccaf8b461435eca856a4428018ca4d8000114be1ad8ac873c70dfe6e4bd6c3e8b3c4687e703288fa39bca483e70e5e1de75a61cbab566b306ad5178c912670e4bb8a2562979aa93df543365fe8ffe463e7d22b5ea6c800071027b99e29627ffabb06fa79fae390e94d4367e679158f41b6794b0ee9463a9ebc570d87d29ddcaaca67f886872384f55b79d8fa800906b8a7df1395a48c7c8ee05f89dc7ffd9891e05eb99c9226a687187818dcfab239a297566618892d202529dbc2549fdc3a28d2a3d8cc65efabba0515683cdde61fd8a9bcf89ff686f473537fee2542e984b94e00c7ffb8ddc7b49b1e12abfc7f63a0bacb6bb0bbb96fdfccdf56b9b47b557594ddd75a1c5e9702d9f9cae9de65a7070e24b8717d401dc3f1d2bbd4382cc98f6cddab0f62e5d36ab18032d711f85a4762fda4d02fbe4bd0fbdbb64d070523f05c3e2becbdcd3d9752110881aa77900cf57773a1a7a7fc6b2d21182edd5417d50711aa9941a33a80f76d5f094cc4d0d7ff64a03140451456935b14537872d042be63744068858e9b23ba7822f2a7c72092b88ce7f05496ff06bbdc0b7e1aae1b908dee8b60bd0d6629c6ed4acb2cef682162f37c850f7d60b7bb60f998dd829f313517f98e5436093f2329263b206ae311550782087c3b9cfa1dd12821bb3b95fc204e2b80c433950fec8182a738458bb73e59a06805fa480617585af8308fd59ec75daef9a9b33ebcb96ae4d98a036c1d6479b8d24bad72464137ffacaee1f08520fa0d20890e72fb06b0e90bcc6db62c3508765f63fbcd531f3a9d02edfe1d57f6c590713bc64d1f7662443d8e0e628ca018ebcabaef0ce4d171692fe5bf518628b9d7714fedf65fafd15debcfe5973237b3aee3990b530f775577be4ad2e47d2a2b956f159e9d183996597f47fd70a275b67631a07629adb02523b2dba9402430388f2cf1878156700c0ed040363a7434b8f6d5d8f15bb4ed9e8609085782c8200a098aff5175ea567e5478d4fd07e22a7ef87fb19f1d335c6c1ec0d87b4cb246181beb0fa8a6d90862545db629e9da0bf3df51bd60b65a66b3907487623afc33b61d544ecc4491fc97a46fcd065face03a9f23faf + (B:ℤ)^12 * (
    0x5898000 * block 531 9 0x3ffff81793addaaf0297a53dd7d660534ee4739eefcf7b73f4b151317b97ba62b3409277b287f5777197687e232e8bc9d162c4fac115f8f8d96b85daa4f2a475e28bd800050609d45d9e4cfa33b37863ded21081b3043239e8edcf3f8151361c7c770957386ce910f32eb241be0afe9a2e45e8ca9dc84d354dd29d78261d9b7ffb8c3ac0deffff696888bcab8d1267d31b311a49956fe1fbb30bde140273360cccd8b43ef42699326932fa8f0788eeb87003cd7db80ad15e0333c085b33253e8418b40fbddb1435fff608fb8d1a757f8ae2b6e5a7f5b3e495e37390163d2d78d59e9e0c29f5d8c435715789c60dbf4cda323951ad9ac28a61b18751623f1a447433155c3e541660002cc0232f203f2d697f16f2306a86eacda3eff113c74530db658d0051b1a3b32bc1baa87bf24d6d186616f335d4aecc6d38ab5a521a22439e7f5a16b5abe494cec02c3297e09e7e43dc2121c0781e56e897d3e84bff062d080eb403957fb1daf7b7a8ff22db91b5c98ea0cbeb57658ed0f64ff82e47cd4b406a65faa6fdb8a6b29b0b11f7e574f2249a67bdf8215794d7030356b5712172da935172ec7a2e162be8c24d7e125f44ff04af667806bd097ca2b41fe1e5267707bbd5fb95db05d87b546f15bd57fad599be0e76978555e6551f89d283054870e93663d20a6945dea5808cd18be466cd3a8cc5a4a8eee97da85c37c8c74079b1495a7f894242a9de3e8629681b397f875da7fd015aed3fd148faa9078a5cb461b8cb6eec58eef0eaf78ae84db0426716df61c571571f6cd0019dba4daeb985605e6a9535696f463c1d75e671c64c0cb4662a49e01150 + (B:ℤ)^9 * (
    0xcd4f47c8000 * block 492 7 0x7fff95991b1a326d28b82d39b1fd9145a476832ce71cfe8bc7242c4e885039b82f74e592bb6e7e44b5c57741e0d9712ec50ba055de545e38b23547a5e8a8001d854a8b9eb4e4f54995763ec65d2ee4565e0949f8a6f02b7d367f8ccc97d6a1993261bff1a73a98439c0f4a0c3fdeac2bc84dee3e09e0ffa1154c2e8013bc95c8bb87ce1b5dc226f8440ee954e3e6c7c9b2b1a99124eb2e17201eb84cdb097fd9d51254df6e84b429f8d50d97e27008e5a9ed8d8ee98260efe7f478e407cb16c9c22e7918698ed855ee3254f60c4080012cc4cbd4b8ca6de4e6f858838b8d9971818c6acbdf1e38dfe44f61ade49f8952867d150551fa7eb41fef2eabc8546bd990427914496f3716158f51bf0578bcc3b4188b63e612c4d3076da8977300e25d43ff2cb5288aef57560830503485732b73f6df5a3f0158e8e819cb1f164384180da20b0a7622a67e045969af6bc71fe95fed4d223db91ff90b270bbd332b122add19e608037bc1da2422dfd15665a6bcc93c16af0c851e93a7b4023ecbb430fef8a5f729f0a2f1a0e9e11f4ba3124c0b5eed7a2b963ef0ac84ce28a17a6533b5a0a1b1dd583fa0772c6ad8beec247 + (B:ℤ)^7 * (
    0xb42f0e89c701f2320000 * block 434 6 0x7fffd850fb111171cb94e55279a9f9d95c9baddd520affde5a47122701d21d8398bc03e820438f2238a59720052a00df85fecefa6fc420041975fff891b4701c7116722c9e2bb4bc9ab3e395ccb303e729a27f0a8d464e9fe5adcd19411cbf18bbbb11cc2ab5b39fd7acdcae87f866745ea518ea53ab018323d6709322e5302780ebc37ed662a4bc21da0a2cf58704ea2079b5b6c264a7a6dcf90041430327fafeb6d9eab86118805030f7e421fd93c51a7e226bf10a687885d7667e477a7f680bf81d491648b6b0c2783db7c768277cb4194ac890eff5ae14d9152988149bbb843881afefe36fd5f29222ed237ad884c6de96612e40096c872ce9983837fd9cd76515fe81671af93fb2f98e5904f824cb2aeea26669a415a01cb3b6fce546ff54f0bc09385b854e502a1d61ab62592933ec5b491c435f013c34661c311fca885ba0750264b + (B:ℤ)^6 * (
    0x472bf3ca99c2fbc6ac3994cb75f300000 * block 365 6 0x2000002b39ed91ba7e155f66056883607f56a2a3af2b7aa45517d43d3da9c9339bae198c0a1c04f35a275ebbeba8fffcc0d9f4a86072e75790e4816301b2a29ef04ca23804cb053a97126ce62d45bfd2ea9c650e83930c798a405e8801150ccf7e319640c59476a8211de9d033dca563b7e10833c0904b25661bee62a18078d42e0861d3ac93b3c8fa3feb3a3b4aa7deb73934ea9f175425c33917e50e561632f0050660a0258fab63ce7bba1be496e640ac64d5004c6a08200f0ff030622df42d1699ccbf3c5b3b75206115a5b6c8b93496432b417d3745cf272e753edce47249317484274643d9b4e4872ed12b760c9623631cdc571288b6dc7ceeae9cd5ac7fc011ee36285162d326d50e503ab643876f + (B:ℤ)^6 * (
    0x5956a55a70b365b15ff1751c8c150117774d61e6b8893839b5020000000 * block 240 6 0x7fffffeeb1d474e15754b3e6f9794f77918bfe2623defa2c7e67adf65e608000096f0c7e0d4a98e533fc3c09e1dd97b10dc098cb509f37fa63ac14307ffdb92db7bd4d7182ef307fbbab0956d44664141f776b505871c2aa924f804fe6e607914289ab902e7b4e897967d0dc109436215b5c58b34cc86336797f3a9c5c614c256fc5f0dc5961a5f0ab30b60c2304aa0e58c61bc07e94c60dd2e3a99bdd407084165b3a6bf6304961c6168bcee780efc4f0984296))))))))))

private def pk8 : ℤ :=
    ((B:ℤ)-6) * ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x43800000000000 * block 579 10 0xf9bc460326951398f9822732e2fbb08526b6d8dabed7ac35d71b569428266ae7683ce64173c3475d89b9d764abf463111178979d62a4f3d87c6e08739e99d6a8a109e0f7307fdea980bc205580b6c7dd1380f5baf380ca454817cf42125fde828815b9f3a1aeeab65d37b9a655e992cddd00de26ac81e85a391630801301f0c4878791e10dab1a499f8882c8e9c92908a6c06dc23ab13b6426f8f1d90f2655c83460801a7e3f2b7040d4a223e7a7c04c47e3a7c6725c46b7ab246074997945326e8935706378b69e806fb38510a5af386fb8849688c0eed21274f863da79e4e9ab2d1f9c307a211337be09ad3c707c5b5179cd7f5579644809fdedd2b6c905bdbaeea4e2c9d339264b1a7c7a3f559b2a18789f9b15b37e974c727c38c7c5f3b101db501aa92af998b007232897c147018bb3e48d376ad5988e12e799dc92eb83ceff22ddb423b5145a675ccc1c92259bd8a6d549e25ccc8fe104cc42ef33d910f1a21ad4513a5777803edcd17d70c5219fce91a8d3d18cbf6fcb9804f8e97609af2a353845c9d2beef60a478786c8f1683e7d03dee43267fa9c29a4566c3d20bb08455afa35b9405ce8650cd0b29d1b1800822a803cb71a565f31317bdc3c6ceabb7b202681a7ac48c5be497ee9ef6ab2e1adf06fb71c1db0759dfbe59642f6f90fc27f5541efedb17c33fd7d343a0a14c1caad201a29f3d8001014fa97296b31f9f5856e815d00760448725616ee99771ab0fe093f3d476a4631e6d1805338701e27d5cb22cddf823d7faf444cfff6be384297dd0f98f50c63e4aea0469c61980002000cf57eafc93b7a8f8e338610de753bb0b04055e33e7581dd041639101c177221edc6aa70b3f61a4fb04c2625378f4ba90138c2e1d95fcbd10938e06a8b72a2176863d108d000004001309c627dc58898c29c5687f10ce9dca128d396842808029a032515212c66d4f95ad61e89491d2f860ce406ee612b9909eb358c38e059b56fef40eb02c6e561d7ba0aa20000000 + (B:ℤ)^10 * (
    0x400000 * block 613 22 0x1fdd731739d07e590c9f2ae2b69837db585025f1216fda5a17b03b2ee205dc91edc70bd12743b5e391d59c432eddad06dcc562197b26112f6f80dae2207b753851d4f12a53d5ada9dad048314cfcfe7504fccb108fcf64509f08da9ea9a23e621875b7be481ee42c72a0d552e281429b18fafc4aa26126deca94d9ec59d2e23b7b999c4c56279a139c30d78267a073829812d8cbe3f8162fde581b7d9a03054021ee25b6a90fad64557c4a6889cb9a65f7ceb88155c8213b9ac8dd9eac6a49ab795a6aebab69207d2bc60b51158f0fc0f36bfba4c2d163762d2a1f93525c3c11d0c2e42471b3c28c727f5f130fe0ad226b86f4c3348cb81db4cf934347431a10834aff4f729477d4ba04fdbc0e5fc42d3a680513a4204e98d3633840f87c647ecf0e0bb08e0d45d5a0593bdd01ce6b6b0dc231f02871fd4cd45c8d88426bc200c6862165cf5df6b3479f8e11d185ab5635d29f132943270b3a54de2d6bba20d012044ae07a1bfb6e6d174e94c25be9ae6c47c492975b77470f53cf3427a2958e40bf3a2bf6ce29daac455ad42ee8ca5fc79cd5e3d1edd81a01b178e4587deaf817271ed7f6b49fc42056701068fa56d495f1d0090cdb282a2110e190f0916a7388068e95c473ba6fe6ed5db885a92ea4c369edbf8cde8ac9d8a89061246dbccdee32dc6f4a10ab0558a7938ceb585b07ffa682247065b7c14dbccfb846cf25003d9e754e81977861f03e274698cb81851de9044dd0f5aa3c84edc9b2511e09bcc3e1a68a87788fbd4b6d6aa8483e522b387ac22fe67b203504df043b09f24d088e00317b0b2a32f5b4a5f7fe35a325984d574e3c2a4ae329a873be44d74a85d1f022ac71181fac9aee9b5fbdf75d56fb816031bd10414ccf40af3449e57ef062b08b94008c40cccadab5b0435c8364fa595228133dc314fefc955482e6a014c67304c3bb030e29e2da283af0408e73e5c700a31e2eb4079c5247d6c7d08b390cb4bd96a99948e9a186b13576ab4564080b8d87011dc76812d52481996a2b653ae4b8fb84fdaa84167bbf4b08cb6e07f329f220aecd792d6148c2f1fff0880703d5cf0ccc7a513e69748ad0a8d39d71ec6b4d961656fd1e5c6fd1af413034527fa41a683fae921a74da01b9a5433b808900487787568523714ae4b03430548643e05416f77ababee59a67805824be8c9aa2f083bc58098b37f64fe2b4fc624b243e870722de2e886cae757577d5f8e647669beef64c3748df408af71b56872996ae83526dc8fbe958d1fd8a90cd93779b60c995ad31286802b04bf06f0fc1eb64764b729999ff99a9d92922fc70be3bcfdaa5decf1fd79b930e9387451fe4ed5aebdb4c587ee3e8f2f95b288e458c286c5e3a60dc5a38fd8683b72c7aed69c123547eea400d189683eb1db43209d091ca5c049251f66c21c2bd9d96125cb1d53f2b6fabf50064a7f4f07d260ebdbd51e0ccae886f20ef319e530a7780219b435d4d0621291f4883b85e472b5fe50013d80038be9bcfe77abc10af24061656e2527a91895dd380c9910b18d47d45428ae5335480196172a76e52cf7c0d11feb9ac03afb1c92f191d3b3ec6777498e261341b1d4885030741f32e1571c980037163a579ed68a2acbf38d288b0cf84c481232e53d01337310e01720410ff6ff0b868da75bd2db3a6cee30ff3b1bbc28d8d04caaad08d1c9944363e2038208a851b462cea8a0d9bc0e38d7400358161ebe6c2ee91e8f8ce5b4b9250372187356fcb7f2819cbf85a37c63119eb7c42c35e68886eff3bc579e3a24ddebe4d0d49db64aaf69a5ccc9fdf9610612b56a0e92ab1839846664fb00001622823e3744ae896bf10127e26db5e00f5da9b563bb8930bf216830ca0bf630cc3039700ffbbe3933b162c4fb142421011647d638b5884f16298c23c5d30718af9af6d81a26a5517e8df880002b91f27b5221e80ddfa30e304fb555f484321975cfa952a4772c1ded3eec0eadb043ecc36e4f54f0c8dc9bdf05e09cf9ee184cd899a0055d29509161eb7c54f66915501e7f874e0594db40000239bd3a99639215ef9b56ee80f75eec828521432c63d4f0f40ba9f365f8415b09c418404b13a845a61e98e95f4d97e634a82f4544ef719f8bff0430c67a17f1702f2272a9738b71a885d400003000bc3bc7dd0c4169e1ce1175bee5a5f65f5155b34c5a4cfe32fea9ce468797ce220bffb447d3ef70df7ba15307450d3081b01608dcdad5c28d768408711e6a8b6f92e769ee58c79a954000015729661b358f0091e56f8a6730b34e70bbb11ca4839270ebaba68375a27a4100b02362b313f225c356f8e6ced76e2f66436a22967d41120a6423cb08aa8898a6908857be66ed4a6cfe2000000 + (B:ℤ)^22 * (
    0x1000 * block 615 15 0xffffeae3d401f320bc56184aedf73c8d008d2381faf24aba4af6376f2de2ef74cbb40f1bb6c03c9b0bd10b0101dbee7880b20ca843b419f916ad04f46d08e69fef250db2c7d30b89eed9c7aa9a000027f073377355a580463f7d8e445e47ded715236eb9ade16d81a01eaee6dcddd2895bb18d2a4513bd81c4d3bf31215071b64d19078ccdccd6fb1b16d88c6c9f272e60dbc1feea270fed4dc4000329f4ac2db1c6d8ee422ff760c4fe3fae8d65303bd975ab58e8ddb24a604b5a1c78f3b685f6cf5ec923630b254d8e940a52945511c16b983cb55383b5379a5ed6e315706501b4924f4f8877fff9a4b3ac6e30ad9066925f4f7dadb0ab7930b32d8ea63f3ec20a1ef11b1f46c0b17a8ab3c5ab504137a41fb8aa05d4c5569fa2181817b6f6d485d0c0381bca8be22fe502bb66b85efee7ce8fff948fda7d4337d1334a2e6647a79f71e73e26da317f7a6e3da22280bc3c0fd604cf4655d4983698d50e4c36ddc645abe958bc879b64b8a00f5b07bba204d3ef85abc85ed4a985ca9dd25206a000f56230fbc9f5f70ba1daf47cf3993b5596f2d7e75078ecb341cb13063622997abebc39e5f73a7984738e92003b5c71cd95205751013d568b00a0fd3dd0def4773e758c49bb26300f478442400c95de35644c4268b08b9edd2528d11acffad13a060a91d0d7e1a5ab0b838f9370e0e1685d54d186047d755825bd170799fdb353d261a673601265b42c3dc98e0322dde01d311e50e7df4ea67fde55f2a32e0b118902c77e59d306725391314511a8b4dc04047391b60efb57fdb573a5ff0517a57666549512c72b42be27a44b281099ae942fa633a58fcb7f893fe4651e7faab6aebabdf034feb1c0c255852eeab3a64701369724d39504c1e7efc5527f9ea289b9e142b31d08c3dc3bfe3d0eb589d527a8ea70809a3b0424cfc0ea79dbafec6e9f896310b771c8959a928d7dffd974836de20402bef9fe18daeb695c4592524063a24cce1a2788c702ce25b22bf94867cf5581f8a7a51600fb8ce84795327324bbee32cc47f4d1a9397dfda9a3eab12683ee7734e45e50a750f0456afdf9441ee2ba6d661190f125021dad7f39605a0b888338150bbfb3aa164d11bf857b759641c50f314a111afca4db1a47c2f52c6c149862f9791716ffc6901afac5040dd5c17e6c2349167236cbe73e8799822e62a8f5f71165d9783b52b7a3b2e0448d5a9cad4b90bca1f293fa34a2cba2fc850335d0a24d4f7b88379f875e766a26e8d20f5ea9765488e0a64d780981437cf985446d2977191b78310d73e81823dd04742128166c4c3cdb51b2fda52f78a2f7de90393df31c80eb2049df4a67d114374d1bc5d533b0af0c851e2378d74ed734431a71e3bd0c36b400cff26150dab62f74c7c81eecb02857eb012f401daa546395ff992b7368ad7df5251d8717632ff5f95913d7691ad00151cf68fe3fb61c1726f824e404d9f590dc07c126929f2a5332aecc673ae79dedc12d41941614659717ff806f95b73add3e99e4d67e5cdab59601f1dc85935272d63c6ef7975269043c11686433a7df2cbea0d407270443726b5601f9a81fa34d99c543c51e86ff8949d15c9852ed5c908cfb01f9d5f25540 + (B:ℤ)^15 * (
    0x1000 * block 592 12 0x7ffffe29fdd49c016c63d1bfbc69f2a8fb1e0031dbb6bf39b4958c11fe573ab9843a36bac59078d6bfbfaaa0a1fac1ecb02f4ec1bb05504720eb92090b8bdf7f04ea0401e9666e25af587ffff9b5c09f2e5ddc8e0d780d4e405f58793154dc74288e3f04a752798f928c97977bb4610f4bffcdaba45525d4c6f686dfef9a4d26352d6e4ba8c71cf8f9004121b152d30b276160fc8000789e56417a756a4f793beba292b5f5b899491fac8052b815cbd98ea458b0b43c2674da8ac90a37111b10e5f051f95df1fca56c7fa73c7a3c636611142ed847c83d922f2de7dc25b68000094b993b5fe70b309db3cf0a12196ae26ce7a8cee168e7b3c86cdffe2ca79d0e13bfb3aa28266f65ea4af72bf4cf41bef76f6a30873396e3dec32fceddd7dd1f312b3327f391f1507ff4e6a0285bec27afcbbf0ab2dcc291c2aef14056f70e41010ca29b410208ab656699616d62eb280cb12310ea4fdc0f36bc1fc0a14ff1765aa92b8d48f322f23e632511e5259ad5cc068006ad69958fa3ca310f1c52f36c2d9b6179a31f723089435476ed4c8fa3caf303cddb62061a22501fbb4c9d12ca956e9de38f5b05408c7a5b2da3e7512fdbd5ba35a459c686f976a4fc80bc4718afd031da1ad0894195a308000d0859a556544bfdb8fa649eb34c2132e0d0060496dc0edb32641d33b12e3afd265988b75ffc09439de0d6ecc01c0383437190dceb546ab208f37f5b4d92afd782d25cd0294b6d16110f7390f6fc3508249308f45be390eaa9452ed3a6b053412134ec950b8844cdc87be878ad2d611ace969f4d8c76b3fd52d2cd6d0737d32b2b29135c75b64a1967eaefb751026063bb944916cc325fc6963a54eafb68952c0c8398f537ef30122d136acbf2fc9df0b7de3e223c04dd86ca062bfa34ab7706f1e08205ba634ce6a7424ae056c689d0fd59dcf4d599905dfba424ffaa1e3acab005a0836b17b6721e513ed60b49f38de1c39e104dd863d33cf95e32ac07d48b5cee45c966725844846b214ea8a7507ffeb1e80577e169ccfd2d9ecf33f49712ad7103975bf6ee71669b351d4c560f5d4997fe099f9b0deda931a4a61644ba37cc82ecc4c62d02e5c8b2e8224163f1f0fc8393301c3818c787ad31e1971f911adc6a0944d92de0cfa961330fcff1f562646add826505e30a28269e8507ab92470e6a1bc9c28af66c4433150a048a616d96cbc568ede13572142d247edffcdb4b82c055eb181b637f7381e15a + (B:ℤ)^12 * (
    0x2000 * block 566 15 0x1fffffff6f7c4c4a321c00adb9ab9f34ed34738d3cf9b35e1ea72690cced623d5facf15d7da03c0cf9729b489135c596ed62e02a40cfa444596b8903ae5fe7a4eea9ce08b404968000002e3381870b55a6e87491fb7c3d8f5072eae7adc3564f877da76d7ed08ef75b470fedb4aa7c1ba11733c62f4b837f7bfb346caaf43d581aa254f565c6ce7a0011c1c97a35fffffea6e1bfceb535249db0b0fe6c858114a13b52b5523a20e7b560995b545a36c0d0cdede3556271b57983ed583eeeb0d64f220e584055ece035aba866692908eeca6f6d99d7ffffae5e0c899bc1a16d479a07548f4619f05d42f09416aec55a21c9ca59e9a827ebccf2f94d27ad38dbe584f4932754c3124d9c4cba99699a6130f9bfecfc1d32acda00a6b6a000062e49f00d861c77803743ec5da41846cf76a0985bd3ac419dde9a1f1058e3432944d86152d041a3c036abb45c3be7253aaa6ede59a6adb382936767ffc7abf8f5e1b0a85880004ad2cd247acd615a1b9ccecb9dd380c7a319b32841f1158fcaa6570ae6435a0745f233477ac8ab13a0a90d6712d5b906d06ddccda0c4926508213feec9997218a5f1e700adfff3c3b79c3815666ad0bae45929984f939b44a023835f67de4a1685857a6211507d7aec32dc0192887482cec2d61ed38153ef99f34c4e785ca3d501dec08c3755b7de7bd598080003e0c72f78ee2f83c3659b7e80b04263ffc26a7f23d038b081f18b2b5a7319aea77597ac88212c211a6166d09892dbaf97e4b7f84333e7ae2f2af1d8f4658f66896551b293a00f3b2e805aa1fbc7f64edb27fe422e1600578f96046b21f4c3b4435f3f80722999ebe1851e036dbe01634077b379d72725d529e6b6769cf92f6685905628197b43b1dac6fdf47f8982113874dc144f39daa0a8b01af9187332d873f5575dd21ba04c6e57b60ca37d70ebccf60a8b4bb3c125f9523d437f1ab0cb401bf5e95f1eaedbfc7da1b7ddb62623c83ed9f3e76f5f8e51bd5ea4667a418bff348cae236be6643a0525301713453a4fc849eb6fc1294357f7bfdbfc6c980430160d3e6282f1e3a21d852d1c0ede2b0783c46c4045007a7fa8b0dd7fa1ab08c50428ce2b38917f941ba164b2884759837567538a1d092eb9edb807a8644e6b315110a17f76db3fe7a450776aa3b2184b1de162d3c6447cb992cd4066c7bcbda4a2c97b0c0a47cd6fa6b12d705935fb7f423cfc19d0db5a350770f2f3dc813b7d3353308c3bd443e54bb794e90dafc95e29f4dcf7b2116e215a241e3642e828e285f3af38d700115c20b7e0cc99a40f19e1f991b79fc24536acdce9908711469443c36fc8e7ba338c2158b7ec48504f5740c24e60cd366785b45a94e1bb2dbb5163f3a80b8b3b7b769a196ba27fbd90663d4858222c9f91e9dfb2786e07cebaedbdfe04725800f693e5a96043d4c55ea93875f188da19426af3197a94ace8224e7e34fdf6ce59f661cf23c6223d30c8b04484b74 + (B:ℤ)^15 * (
    0x7e9000 * block 525 11 0x40000005ccce89d887b4535bf3cf692ffb1bb8a92e72ca86f1671324d093ee3d634cb3065512dc946028a24659b46bb48f98640453f4d20a5a12408eb705c9ea71ddfffffd085f7a8b832a37da8c7879343d0c29418dfdf875a85e7945eebf2507a56161f3187a3da9737ac3544fb2ce4534a533edb0a2fac2c914d30beda5fdb27477900000149b3419b8bc2055673abe10498f8d2d3281166315f0d7b82bddcbac4553ec3cc212c3c3f05c10a3ecfdb32214d06488995d6dbb271c070ff7bffd4730176e80001f4a98c4f463bb1cdf0a4a9b27f547829214abc695cfb63db05b1262686d736f424824e8dd6f8f3c659c94ac56b0c8d6d48c26b8a838596d41294efcd2d42a63fffb805f740c994dd544f1520021da6adb06ccc793c464e8e55938e311d100b89fe8a38a4b1653e782f116d5c1bb34bd7801bb3bb19908a7a78ebd3fcaf3bf32f29fff7fa85e79baa4162bf57c759542a1ed398a41374b532a93143d519e2752f2e28ac42e975352ff6f37ccb0bca4d2af7418c7d4987c66697b78d524c92fe47911850031233315674641fc19525bb14d4967808dd03cae6b109d4edf20fc4b056950b7128392c5e0547e3a6fff0af9239bc167726669430c438ffea0d1c53c745ed299e7fbd02afa5ec52da290cc64f91eabcf1fdefc4a3ff08864adc037f75c068f31050de2a2dd9cd4a3347a41b41f375db941d9eab73094eb9bd8bd0fc958e0ea6112043f8a279c4e5556bb6e79220ec49ea39f5abb4cbd2a32198692e9612bb7fd3ddc458ab347b909823fbfe94d3885d00ff28164a3d210f491035ec32090d9c4cff5460e47c1edbb683e25b5f1bcbf103c250a7da33d9880539e1c6020f542e0f7dc2bf02da2d41b67b77a1ba05b3ef8fbe94c0b6afd5931e93e4b537f46206e18de06b26c8359b84606935bf3f542fec05dbb0155e8303953792d487e5608bddaf32a72077d48370f79f48ba8d2abf9d5ea8f48717e72d491d5abbdf6941970bdae4df8fc500a + (B:ℤ)^11 * (
    0x2bd84b15e47a000 * block 461 7 0x400004725a9e9935bd8436a7615291f6253d8e868c05d84c75b1fa68bf7670d284d80cee9a0cdfc9fcfc629a73b3fce8e5d4086fdb691bbcf641fffeafb080c50755d891ab83239dbdac6c96d7ddd0cc62f88ea1e2b2a8963c476a52a32ddb933cf2fef3ecd77c8737ac37cf62e373f4d478004fffbaa292126d6181138e03ebd095fb9ffcefa36569a09d2214a0bde867a76bbc7dbc4ae3a703541172852270ef3b6297ec1ea6449a498fca228035173972971979b1f16e69e90c68f1d240076de6c6700e78f00d7c1600971537d4b1ba309e655d7bc46a04375abbba3544eda12406ada3010bfc954477722ab1383f679739612e3ea0e235577f3e7281559f78fbff6529406cdaad1fef593a5bbe644128a1d709e5f3e41825fb77c0bc20159c1d6e61041c1f54dfb75220448b070178fab090422ad99ee74d9435d37d9376be87cc1b0eea0dee2a58186fed70adfb8561af9c468a39f80667db5cc31063aa0fc03801c8ed91786a44ec75bdff84b227b2f28ccd0c71f1f1bc9c9804d6a96a37d389f9da0e4dd96235bffda60d1e6eeb03afe + (B:ℤ)^7 * (
    0x61cc7418ded7b83b2f0b65a0000 * block 385 7 0x3ffffcb745e4aeec81446e5897cd8edff7d3e3558cfef07267a06bb4ddef5b7e5d2f644a9a3a1885c90b0316befe64249fffb03db8e9287768c2e0dde6954ba05e82d0f94b114f72af46bf67a952f0100f735ebca4f6b2db858989aeba8a5aab50022ee766d3639411f0f848ac5c680376b1e59760b8712eb78eeaabcf497b88dee5109cdcb47faa108c91287e374cef37faf360926f3e8499ed2b4488b9fe4ca07fe28335a0287aab7e1b3848850d743c109469b5fceca09dc178339003d18124106fb2778dbe9e03f16b48a6fdc62f8086b486b09bb73ebadca8e28f092811a8691a13e4dfe691372e83b482286c49352fd2952a6b9b92e0a8f22632c63fc9f98d82229287a3a57a417c58cfc730cb7ded56e9838777686a285730e0f80800ba69a973e6595b71c5bf7bbd2fd0e7248e4ef35cddb9fc9f63330cd24584e25c47635b5d7aa33c60240314f647227072f4 + (B:ℤ)^7 * (
    0xbb2f72d5dff1c8e15b4f3e84f4be4b6e1e89c0ef9b072078e8f800000 * block 243 6 0x1ffffffb81d24e5776ae7d3734aa7704d8ff303321dd4da410b7e3b42d1c0400004fe87127d7290e8a52837b597581cdd390d9b5b259c61ca3726903c07ffd87b20ec2e74398983aafeadda8c5c13d1358437469bcfaf7e11b1ca5900b33aac99389cd363ae4fbd57ff8a9399113ffe31be35d52122dbcbc7071e1417348f3fbfd7c98b13846c71b7c047061d0ca6526ac374a53dce4c65f6e7e6026b85c6989a3d28f10d56959070f90384edf2c35cd65701c371857d)))))))))

private def pk9 : ℤ :=
    ((B:ℤ)-5) * ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x3d51b4800000000000000 * block 544 5 0xf50d379d7938a73434e94ebccb5ad5a7e1e70b0dbc460f831c5fc6ecfc02a422f48a662c676ac7788e73ea2c870f59c84704f34390515873cb23a0255564d27a5b3dc5de3a4a4dc8d5fe91362e2c6fdc702a9f751267df3cd0f1183b7e5613801a51a6d4896517246ac49fb31aeecc196e77c9cf0ba56f006b8df0cc8485de42cbf04b1d3a6b2f3b6c64dc26e5a0eb624a6b55b7537e23ac2f65e980089e8167b9b369121dc74e16f5c9edbfae6a8bb8572f34fda8dbde80130041469643a1e227606a7e80ef44fd8ca54e187fad27199987f56a270223fcb114f0d2620fbe78807dabb94a4ff6e971d316dc170884ae1afa505d7bf3029c80d74b3d2c1296a2ba8912154cee4c767dceb29a28c096207faeca2ad30936a09864756093f14ffe29f0127908771bbb6dd42602da6481b9e2da6d9f5adc54a36eceef9b85e56e8deecec759784e81d477b1b780d6ab8ded56ffa000 + (B:ℤ)^5 * (
    0x4000000 * block 607 21 0x4ceb76c8e4625262ea4a29b987119267223dc512ecd1f05331514df8c96c892ef159ddff1acfe8d28db560acbe3bf2f717ce21889ea31632fbb82617b3413559224ca8664d1d8955991b0ae1604929afa20ddf81933ccf4efdd4a827e5504b42955c12e1f31b875b8a790a24bf4ca2d671c0098d6e6c11fc03ce3c2de22fc3d9b566c6107df2f405161bc9918908446fd7dbcbf0a1dc699a9b457fd4fad26adb6b570c4a11dfbcc2dba95c9efc20cf905b2d9760b9acbac8971e9c28d8c072447910f8474c685a3305e669204ebf2619c4deae00fe868b8914f4d09478214bc961442606cff98ec757cbcaadf166becbf8de9a426160f0783a894f10d88f565d429365d42935da6d5d7ff7b2cc87dd596e7e3082fc3fe7510b3420322e2105686d5c63dec97e24c83ef6502febca458665d90e03f330b6ebc2e7091f91049d2a08eb67c5ef8bcbacd61c3f1a56d8cffea032665d0d6fa13bbef26302c2fa5152863966797b0edfd22e2f0429d41bc48970ce52e530fa2fcc42d1cf04230dccbf7f69a01639aeb7285be85045d89574c10d3eb66fe90648ae7434510f9100a512c45e7a2efb1671c06669d1c1f75b416c13d0493220ff796f20e6f275b13945e575b95a14ccade084d664228b30c11bd173b899fb3fca22413cda24d61ab0bb59aa7894a14c2f993a205400d9952f55d8d62061c8a4b5e6219a4b77050c7e22b8176d6af37899c5acf60ffafcf8f8e3c981d5462bdece43e54ba2e3d6ec5cada76946ba1bd6dba4254a4902c74b66a38fa7e90480c941b6b638a2eeec4346d5532a613396ba2ad0aeca6205630813a5c26a6b77a8e0f7d844d85fdd7e11a5a867fcac5ca3e2e19ce074a1579237183fdedcc3e56f8f17c4f9d5a30229eb69fa05441688ec3790d6e12172c168f613f8fab4c89b97e2c26d88ca6a6ec967cad0045a8790064ba453471b8a6075d35e013e1f5f8118b3f4a17f932fbb22f7ee3e7dfc4f47fa4a9ab37101b8b7a560f2b4d7c50c903dbbc64772da116725d5304f5d4d4e9ac2fe2bd259f03193f5fd701b2597e34dc6bba30086acd57ffbb6276533507fd2d205d52fe545edc89babc88fb9763e884c30a6d9686fc5c99a8c19c710c5e7584c475accdbccfcf8b89498718145ddca0d35c6c70c642b0101d94c44d2cd580181989f7be6cfa41b798618d12908cb49cc7bf87c68ce6dbe8fdf50c630088f78c157d3f95b43c3bc4cd65c0ad70f5acc7be8ebec8d04dad491b757fd16ce5adfbe995a18112418cefe6da00571ca32d1a526260647606cd4dce81f52d60595f8a167c2994f39657c0ffbe46f717d3176e719c6d5290532fc908516bf89cd116fe46874b4c3d4ba9eee82307a4fd258651a98c747c772000b6876f30955f7a50daab39ffc02db42ea90c4d2c525d6f9b40f345eb3b01a1c1827723adc27d0d7f91e5846177082e0faa76efe89bd31c9f251d95f4166dc91f9ea0e2130e9724f07e312000bbf24292a910b8ead13f46a3ede35dfc38ea3e684e95910e2f426b8cc831e7b8ce3058ff1391b3aac695700f2ab505a77f84bf279413b7a3494e7d1bcb65197940daa691097468159bcd00014175021e3abf1f5d387514f5aa4463d2ca5d5e1fddc1fe189eda225eb11d65d6c882296e02a83395fb4fb6822ff6abb8fd8a75b8bbebae3403870d58344686ca5480137d4c60294b32d80004972376a7aab771cfb0b6c38ba796bdc99ab1358496028d53cfe49aeff3936aa557a1249f77b8818c89f4f31dd90476e903930fc3f02492d3b0ca1e52cf60a80741ee7494acc03cc9eac000097f3df4503df1aaea06df47a4d18e8e3b4483fd2864439e7b578215b41030e38d21fc8d2f4bd97a926d392ea28c594765850dac75c105d8062d14744a5b788f0a63f18b19847fff862e00000f1b28130c0959c07e45142029b69615e661ecf3af7ea431f9ebd44a9764ccd0ce32aeb498a2534ff2145b53c180856652db78da1a5e998264de4704f9c7629ff3bc2549a4fd15e5ec3000001e6a094723ea054aa1538360a13adb015556e0daa2a15f8809317ba39f4ad6aafba89b742894c91dacb6851eb82f8c8f9e301d4f16a872f5de8af1024d1156646ace1f9ec5282f0b9c800000411dec95c25a1806beb778953aeaa0d1461c3ca00e79ad90f0074bcfd437f3c54f1bd35f3c55f0cb3ff30e3dd43ee4bdbf23e0c4b1c9a32453b216979a441a7014650a0a773dda4a14000000 + (B:ℤ)^21 * (
    0x800 * block 619 16 0x800072f34de4817208c9ed1750d27bb3d1a4c88a797c24464bd773ca1f1b159340b74e0897c2bf042366efb7468e1099d03363ae4fedf041753811c9f98a0cf35b564df86af57863ce4460f774f0000538c64bb56e85227ae6cfd63098d4ff870ee586219da431b15ad908a324247b87fcee412b0b6c1dd8ea4a119352b01098d8cd1f0d105376f15b97aee7803d601374402fb7366470549b94d9fff31079b1fe5c11860e2e399237413e4a8e9e9820ea1b339ab3cdb6d5dbe77d102f85dd61674f65b48f9ce7240f96ad98231269ecf12697034315f846ad53a469b7a4dbb62ded9a2fdd8a9fd8400021f891f38f929a47fd51bbfbd4caaca868cbbb45b9ca43d286e80bd09c8c9440050e94135c4480742c7642c923b67a91141de63cd0d0b25d83b03d66fb06f24d631fe8f0683fb0664a1f28080144cb955769b26cc3fc9d0e472e77ba01bbf4c80da5e9f3c16e00aaaa1c67200d24ca82b57f6685fd1426c796ba825c021e2a7cd85eea61539a9171b49624452f49c6d4d05ad7b52bf1bb258cffeb535e1b327883745932548f614f1b87c480b88936412e8a4d17f201f822301626758e3715b3cef134d00e4b623dfa2b10c9fedc75574b1893e8e92baec0a5ed9497298aa26f116f1a0688f29fe4513f2ea0ab58f15d818c494930ce5edca190e85dd4ad00e5328b36584642e057518342cba7c4d9909e70731a629ff50c1218e7ad8936a8f87e44898fe8f1374cab44d9846fff0ee1e8b6d8a403126a25dc91d6882e9d2cd527ea3e41479ec61bd96eadaa0ff812edb7360ea28c3b4fac2c0adc8d66c023fef06459776febb0ffffa920d7777d971f495a97d98187b594d13bf003a970681908820b5cc69cffdd7890e7b1503a80e0dc225a64fafbbebc068d2b560be2b09bf763253a3f3bb5000c71f130a7b0bd984abee5b2d766611450c1ed7575b38e18349ea5d43a8f3163d126ab4a5e6a0fb2929b684147b3c0fbda6c794b2566cad60d1c4abb011b554d10733eae2daa0249709dd3bd67ebf13da1ec755ae7b756e8af37138b38a27d34f583e1ab337f8207e6daf1a16d26c653de000f01deaa8e87ea02b8aca8c828c564dd5db407ecda2d6f0d4a864bc8da0eaf616f863ad4b4cc8392d1520cdcb4761bc8bae2d9d53dcac0c80d5ffedf412b75fdf9bc94335c02e24073fb948472d44045b284f870bd0812b90a162ad1a34995b717739cf6f60d89a3b11cb88830be3323e4a3bd0a64af381596d6cd5af4037bb242b8efc56557d482f6958fe8f5c8dff55f6d25a941ca7d9cf05152a009d0acb1aaca033194a2a2f937279e258ff729e84438bfd831b5a9520c0a7551abc7b22d57e5cad0842008e2608d9b8a06666ee9fcd7c56c22f0ad0712998f230ac864f21bd77d72b4a07fd7a400ad29ce8988d0f240066fc112a98301aa6b96780fa75e844df911ff4c95159dabd6e556c7e0d604cee2e31fa03e357b9fab09925589a58defe0f60470ca46e6f392163a2600993b9a157d7397000aada10ac676e32d3ce64fd8e0d0fb7e097874c1eab6636ab4174048a592fe647873e512dda93d3e33c369f0ddb89f792f7df410e5fcc4ab761d9bd4c6ecc61cb48d25e51dd4023003b8e8a40007a6a994a025737e52f556b2f52a81a81b149b64df92c8fed7ac3f364ec058ddd256e4b9adbf49daa6573eacf99319936853480837bb7ad2cc1140713c93214150959b9ef8ee2262d61fb6701000 + (B:ℤ)^16 * (
    0x800 * block 600 15 0x8000006ceea6f2c03953d17c150fdcc812edde51f0ed2361b9e20ffb376b1272a4b6d3a68ef073da9533817b9c856ab58424dcc05b9fa7964d8203b4b0b6dc95b030312667c18f0957baf07fffff119d8320918800196de2ab60038a353f91f4c1e2d65b564ae6783c4ee528cc4cb6b9c4a5042149928908f83d86212578f78180f46381f7ecd2130534f5fc2d35fe2d7348e27da8027ffff8edf7171fa9907124ff2bd0825fcade0a8e6e710603805f80485168b9369973be97d1003fe343c1b3d51fbc161848647fd7716327ad40d8feec6f8cc82378027e54e6a5d5db38ffbe80001797a09fc62149789bbc83f18b66ee6acb16a6281baab94cd184a722d92fef5750393b17956a15ac09cdbeebb0457ee0343d5972a3aad5584383c9eb343b521ce54620722083586cde8000629891bc69e174e7b0fff7407b8f03e48a4e0b5f8914cbeddd5ab6603249a65419068ab3df17d6a951a8aecc53166ac8f707fafaf27bbb6a9b4ea46dbfaf86875189fdfda4b0a28eb87ffe5e2ed7bc7bdc610d2422ed3ee5dc92d118e1fafed5d1ed0805e5485ec2ebe71a914cc7e2b8d6f3ae4243ea29d6ffa9c13767e40f2e9315b7d32ab995b90de4b9de2262798efc6d6bcb7ffb4d49165ca8cc930eb90284d04938aa166aced6a0e32db66d275b0c840017f86acdb90ee9745341d0ea5699f2a3b3cd597dec4f6ac3ea78ff04bce0c82817ecf55ba40a824f699d927d80176253bc5229558b3e452d2a9e8fbdb09bfc924937a021646000648112bfc6ff295914772da7e3b9933c4848315ebcac092190d8c2ae2c97e4e4f379c83d592fdc24ce531a19bd6f320c8032b7ba1842e53c8bed59d52043dd72fcdc797692c19124aecc170487cfc3e09fdcb74fa2e977efbf4a58b6c969412aa40c96bb38027b12c598297c2556c23ba3b1d9d9d1f87d24d08c297ee219501f736cc82b8ee634e39f9893572cbaeded238be344d321bbdff4c6fea19797f95f6d4e052dd12d79178dade0150ccf4ea81188ecfd80de5169538f436e2525623d7d281416fa857e22726d974029483d42c3fc6219d873193366e332c7dfaf66bf9ac0dd8c181c037485d70341b66d35f8226ecf187b9490e3cb3890a376dd2e4e2db3f7e5fc33d03ce1963a862188d0f4fb8bea3c340ae8941045475cd289eb80c68873d3d493c1dc3dc5c269c06251644e5e7e6b2fbadd2080ac81b9e2a0c32dcbf65e8c997c2e99739cbb1d06f41ecd635aeb815d74ca9493be86758eb9b7d6f40c8128f12cfd3dc858b9175c03ce4ad6af2759e5d7c9c88e79d37d5f75ce442e00ea32d8a5e38cc506a5762c0038075008b42d29ef69bea926b55de487d9f09cfc8915fe8693104b053fe6d3b9c7d601e3c9251b01c010e407e5511f2993f54fb0f49cf258f3ed049828def6d37dfd8be8534f71eacf0e054dafc5623cb7e8d20b2c5671c1f579ccfabb699e073d4dea722605ebc3a157e8e1480b29aa21862bbae501866d2ab530605f1b3ec623549208caad5774ffffd11d06e18609ad823af7d7d581cf7155e06cee3c3a34fe9d902536884cb0a11450e67f8dca + (B:ℤ)^15 * (
    0x1000 * block 571 13 0x4000002263dbd0d2176d1565d14a399b3dce977ab4c5c1ac45f3110d49edecd1955ddae399dbd5ee466d7366693e4edb00501a65f67f214ededa539eafa3ce43adeed609852f9af7ffffea469b6c7f85b767af51762499d60603f1808c634b648d3343ae2c44672cbc5e846672dac7e50a8f6b5c54557f24651e258753eef64863c202b951d302484dbc17c6dd8c36fffffb4e0c29f13795d2d9841d6fd63a2d73a8b5c4ef74174d5effe1ce77650e4140a3cbd80527bdee018eee852a44202146e3693e4e074fca101baeb93a88e04c92fb292d4c06e000096dc3284ae466e8f6bde4e7bba5d0edf9e7bec43bec31b9b1b079d722a479fa2dd5ed2a720562f971b34c513d658d0e7e3ef809888ba00a2519e199d31030421f07a157845bfffe4295a2f74c4e1cfcf378b164c1e8dd581737f101fce5a21c5e64e42a373d7414652caa7e146c5d57d5d38c8eeba957112d9bd490712d81a9e71a50e5f9a16e7b27672f3e867ffda0975127e66b288feab0f8a28afecfb5afcbafa3e59a8e66cafa05e25811ac58017a0ae39972c9cbc54012f5b46869266483d3481552646baf312f751b502c83838d1d976a70015007a0a1846f0a4bc4d45bae0cfc2891b990630b4fecac272b2d60c021922811b42d27c24222e11805b24bdc5a453e1ae83cf68d7cd4d78c01f37f4b40e4f8301366a182301e0030b4c987eb132612be241276e502d251ce14902e03d583869d5d23652b948ff155fe82a98dff2b12b3dc506a57621aef08d75d144fe8d8a358f840c91e0e24d5f95e5e2b348cbf93e4a1df1623ec8bc475676241be3851ed7edddf0724f3893cc8a809d5be74d702e7a527df03b2b24de4f4a03afccff1d6c43ec234e7d7a88cd065cdd775ba20278a7208d9db3821bf2c057b79abebe15e2da23e3316b32480bcedfc4b568c537eb73fd7c69fbd5912b4508fd2a04c3aea752d359e4ff5392f2037d3d59a5b2c2759d2631ede1e95ed936e89420311b590413b7268c6a2bd91bac94cf2b672b97f0452b4e70b2bf638d87a9c707ef149557f35bbedd4ddb69bc44050f97fc61ebcd6d517376ed639be3c590a767886336de25b4bb60be9665ca6682c989fb0353e62518570bf4dcf59c5c272e919558cd2da66ad76e6415e61b0627b989a0cce7738edc04a0642fea4ba0a883f7f34cedef47437ee18757e387c53fba529ee02356066edfad0f8e092c184c0c25ae32d176ab5e1f57a32bf1a59ef5a45ab96ec540c40111cd75352f19977611255b5b79f870d961879116d16a66c65b3ca2a36b2974513 + (B:ℤ)^13 * (
    0xca800 * block 535 10 0x20000081d349e9f7edca06f9b13b66228a225aea37596e9d2ef9b9cc2840aa802ad39b8221c9b2be027cab621b4bc49ae9e24f0924a499177ffcac2f45a4602b36d418bffffb8992b998a6661ab77f5308abe0840564f0edc1c29204589936cff8f549918f45c4f0821e3e1ca2f0b5ef45ba7bf1a4346bf8b73d87cd7f006f22ab322c13bc8f7fffd9ec2eb1847b66319aeca702647f35e2a82d64806d49fa1818c89ccd226abec8450d24876836ecf8c4a92fac4cf508a1837d98714fae4407777c46a371cca048730004a9b33601f9042f222026dfb652af84ad6e5e03dcb86f79e03ea8d0bd666bd88c273d3988226529a6bc56105b13a404a75cfe211616efa73d6c74c5d0177ffd5e5dffed11997fe42a17e19cdfbef62051b5fd64b933aaa3c1fe52328c20c017b74ca4e8a86efdb07664a76bc03af5ecda57753800e9f52528a0b87423f5ca121c35adc7b3fdb92b4a788048afc588bd38289551603c2b875fb3e46ffca365b13df91e73764e47a2f7ce8996e7ab0d4c5ab34d3cab680c0d2c3a2a5c47b3537c79633fb0a4799c681c0c0c5d0e3e0021c0970215c411af6f3f717caa54764f44091fd55093034bbc8ad89888105daa3d0059f8ebf0de4947645e323cd6314737bdc4d6b029a170a08da3706d3089143834b66b2dd336f963f654fdda5ff990f7e10c94281da37432db4bd64e8ffebbc756c3ec873cc8d20b18a0daa9717f67db08d5e3b84623cbb4d268103b548fb7ab48981ed12492639c732a4de53dc9ba1c70a4ea12967f34c667384ea7650083bf64d72b49b30260cb84ec4681cdbd971e1563cedee7c2bb3da75e79f7a317b44c77086423ea6606be49dfb7772111e3194cd05f408f965b8b8e3e5dd6895e4e2e619d3db37bdc85dca5f9311647ad1c342e7e9b19ebd725cbbcf2207024e5f500e03518 + (B:ℤ)^10 * (
    0x1f4908800 * block 495 10 0x2000001d049b4dc00371f1790bbb0c34787bce276f02c62a17ac67a21b893ed519ea0732df63a3a285591f945cc2ba0fd8390b10b888f2045639fd49098a3fffff8a33dd45266615ae1bb0f3bd41d9baadc621c64252cd8ea96cac7d6486a796a4c578663fd8d1d55244720d78473990df816a5361493ca781106fc87fffdfb1de7da392a0249eb5f51227540173630390d6f72b77142cbd106091b59e46fc5c3a95a74b7fe38825b8588b69ed09d33d169d36d1a8d73212817d0001cd0e1868fde367ec2748ac851d676726261c267773e64764429286f3d9e4cf36cb720308ade191548f852ce0487e9f7ae68f358d65c6efc053df0d8a000f9e8dec91e2c15a1dca2f434c98b172300e1470ad66a86d35930fa87cc14a7c7135e8964ffb6ee653b47d3e9d95187e2e2f4fed8b5f856cc2d1a01ab3fdd249d1bac8146fae44a0c7167146ec25a2be725cbd1d49772de1b88f37cb2651d72ef2abe8e8f804e14543183cf312f5bb1a1c63d38059ad0b288a5c0806ad9f6a716f3111a7bbc996809ed6b3199ab89dc1a8851f39669b54f64889008f110fa2980554a0602514a464742412611f9f45ba72ca5389c25cb364715d9b76a3a0d633afe9daabfa0be35982cd75fec80719fc054e239eb600523b493c377f2f60d6befe0cf33d82f170eaa723497187b42f077fe0541b00eb4ec0e9b9018d660b7371877035986bd6b342d6ef447136c9c0d9434b3d0370ed7538ffc5a63610f6a8703daa7707d3fcb36b49579b85927540f197c89c200c134699ba7e4a520a13c553a1fc9d2c3c66e7833c56ae5a7ffafc307ee6f8003b9d06d3dd6145d7fb3083dcfe1304d8045668cade3d137c29527aecb339 + (B:ℤ)^10 * (
    0x5645633f1c24131acc000 * block 417 6 0x2000065cba0c2317a9f09a109b2ebae113b0408d555f5f8ce57c7692dbcf2576fc9ae34fd86fb2d8aa8d7a5342469ff0cf37fec78fffda68c7cd6684a77aa0626ba4550e06bf044f361915bf95a1f7b07b7d4a5f2082fe61ed85baa0179afd24606364c307e437ef47ff737a78a223f554464d63f12bda2d7100d9e2c98b3be8c9be0df6cf3d20b605bf48b95269541ad2b7b4a8fe159c451b711129c40f98c100619d30b733f419d4b61936d13d21fd602155fbbea182c5abcea647d69bf8e0a4dcb25587e30fedcc8a15ef67bfae5bd9be4033f4fdfee9492d9cae857b5bfad500b46319cabe03b7dd1f9ce644ce4202a24e79663a96b9499a485aaee368e1f9c722676610847de515f05e8829693400e13038bc3156e696be0cb9be6946306cc326c6348d15fc4e4c6198d6ff2693e6bcbaa09184a5a675 + (B:ℤ)^6 * (
    0x9e672e83f6e01ae558e7d7ce24ef690c0000 * block 336 6 0x7fffda26e8a283f1c88a150e3b69ec3c8e36bce2a01ecedb99788342e0ea9307bdd6b5b35e4adbb437408001ec91fe99061378fdcf24021933f192acb622b4e81666655b7351070bf4968f3d850cd1322079e1f07ff80d66637136286d44c98a3654e03cca66973df303a90d39c0b2eb7e90769fca6fd1cf6659268853a47f5b46e7879348b209606e3dfb2f64296e44fb57f9428f22b73a323aaf0a591f763fdc945df604362a2f8b968e930135825281f6d5d923c0c4e716c653c6611b21372b842adfcf9419706e66e7732b5432169d5b3213578e4e8e888a6e8f621bfd0f9f0f8dfe3e3fa4612113e78e714efad008cca880def27dddfb692e77 + (B:ℤ)^6 * (
    0x10dabf5c4ae6d8185f33268d85bb99fe64f5bddbacc24b90031674103366649e7cc000000 * block 169 4 0x7fffe7c914f3dc7d4aa9ee558f8defd47fa7f337804006ca4d8058b31e2fd27ac74f4c942a4eb8e5e6c41f26727cb8a5e9836f52cdcba00a1a17b8e0424d699fb2d775d4e334ec97c2f325db122053556e1b55c0f))))))))))

private def pk10 : ℤ :=
    ((B:ℤ)-4) * ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x10e00000000000 * block 575 9 0x9668f30de0c0d54cde2324229b7bdc3f2dced62d1985fb77a77d88362cf62428e5acaf4820cd152843376d89f57bf3987baf5de0649655b14b21aaca462d067e8b84bdf39bb62108de41a75337901332c5938de2d2abf2b6bcd39877299d4939a31c84079f892f67f4f5cb2f13ddbe94c78104dc63d4bc98c53629e45e4557d6df66e99a7023b13ccf8298c7cc07f8b40b7a4028f0ed7b689fdd3051620d9ab97eeeb9ff041ee23f2332485d5a5dc2ff0e9c149efe4885399e385008f0144709c6d5a6a23d5bdd74d2ba1b1db3baf775ca8f488d2c00f31e0befab43442addfeb4e4ed9fc648be9702880e7540e2d025450dccb2b4b791a165c12370caba08319d14212c37092319e5fefcda4feb52c461435545ee7c70f1e323e3f431e5903d765a740c8b2cacb210b0134ed8f12d9f2b3edcd59b008a60ac9fec02f655d7f914b7aa940ec2a6f8f605c30641f00ae2daf5c8b25bb2958943d5ff530aed7fac2386af11ccca0081fdddc24c552b4558f7fa89cce36be5c4d79a30381681e7751eed851189fd9beeee79903508c53beb4c6d2eb0c9365876f29f07f52af2c09f105bcd58fc1d47fed14a958b850001010a8a16ff4abb23baa750e144d7c53dae2670f0e4f5d681e5159e51733e110a178968e685a1963df661e71b757e13812ae29d7896d6688432bc86dadce42929be5d33ee451300020005f55507a10e5f58c93d75b69ed58eda2edaaad227fea4f6af49937b44f526cb10862e88c6cf9a6913987f77e423f0100b843a03152aaf2daa829ed5eccfd1fd12a9505250000400140cfa60d2e7e7e6af49c0801e628b129268d141387653e0e0becb49ff100815ec79a0b74d9fdc3d4085410afe0031475e57c5db83dc3230b61366d94bd214ac055dfb2000000 + (B:ℤ)^9 * (
    0x40000 * block 612 21 0x7b579977afe8df2ca142e95e0749614b7d1d6ee1d6d373fe8858eaa64b6a31430b2e3ad3b10291005a37dd9ec0274b771e08ace998a5b41f6614343acabc4dcbc062d91301c84a0e73c9ba8517c5d8ce00d683b2d880bf005fe1db60da72ce9ad169e10719dea3b85aec98eba6fdde16e360880e2448f08c9c2bb7d6ec2c7e39e2ec45eaa08b48c62829298bf5cd1c783d56da385c8e6cde9a8dfb9b5f3b59f162e9a2983bc925202bed2f954ae6f6b28bd9f935276b9b5130af7fdafdb0c76a95058e38a6685e13bd23bff948537de76a973ce360fcd0188715b2378e824a4ceb70322b48686190e6d87f412ae4041a2d63f4be739acee99ad2eef1adc10c38d6473df850a291230c47df037c4402c4d7d4b650dcc6ab806b9212e4e0f56d1df340ab69cbf87ae1ed00bb47b5952c53ca545ead81e541c3423d5d5e3a7b6ea16d89ea83b608b607ca5fcf4def56e9b4e35607e9deccc5b06eaa16732d22f8868cdc8ca4b6210d52a5427d685631d80da74d52dadbabb7cc7c95e19f6ccc879856b177fdd62d401b51a325c50b4cb756ed510bac7be8e0dc422bdcef092a30d2b3e00fc5cc873086912385e01e3b24b46c285e69301eaa36d3f12930817ed38e2591868074735583b9eb40be4c25852ac4c2b4ff3820e7a980f21d1d0dc4a9f78e44f5c09d9f6b0691ff419a310d7d28126996c206f1acc325150bced28444850189373579ebbb60fa6ad522ef7c5b5ff4144f608e1102080ed24de6862a47678e77c631b8f3b2272f76d44ab89e973b3df8a139b15b2f548cb940f5adc9bdd5424c317a52749bfc88c5bcc4ddb200c892e783d107e5b84f303380937579cf6e242d4940266915db93ba72f9ff014dc53e24eaacc99e814b1c798d91a23c41c62105866b7f977a4f9a0b3079d0a6ad7abfa5c4fe07b47cc817e23d3f2cf50e981ccdf0efbf62fc49ce03118cdd09446808b36544bf9f7406f69e17c591992d38dea5b45b30eb5c7c414d30cfc26c97804dae212c401caf55369ba7e7e8df0e8b1a1ebe5e62c443b05c06074931ce67d48e6103d3e16dc3322e9d872200e03d25a4100d202269b0d45b4640029ae2460355b80b6ec0fbb243919fdf8e94fef1ec157be213ca71286ec2fb81155b1fcc8988c9a7d9032bccc128a83c9933249fc049dc16aa003520bf0006a014bcecfb669f8ac787884f29aa93c5583f8ed0393bddb85c2e4c8cf1260a6d35c51ae867a4d53874dfd8245f62655c539360287dfcf79456e3515294b0797eff368744d5c6d04872a61e003604f87a0d2c198e16a97b9b257fcc449e0188bee1f38fea45a23a59a26892a22773106e11c1f2363894b0315d187dfc32f3316624bf0a928f980a8452b04d65991800cb52cf49f79e5453800925d45f9ed6d9cbce3c1ac61143d97939c7e63bd4f93e3d9c4570b0371b3b55daf4ef45d14cf5bd0dc3746e58f36c8b86c3de13d0acd8e44e6a728c05778da9726fd0566cbbe7d9da01839000a63f8e64343d86d8d6bda8578c32c806a26c6a279b1f5ab22b4a304a7dab1e45d266281dcdb6bc370bebc1427bb47159fd4ce4581f28375b67aa306460c1331de4b7f6631b8dd91649d27a0008232bc5d67d5ab46d5b214b87eebb5bb11e874a3b62612df761a84fad4b5e056c2ec174f8dffca0271314f79d29b760785056360f05a5b385e91f781ad25aabcee5c063028563ea8091036000738e3f7258c7f6ed43a6f3d31db3455cca188d0ff0891933392df781c84e4baa47c726692dfb4387c44e633268460316a659d1cef4ea318e346b402c7566c2f53faaaff8b79395d53eff6800069211b2ec528c5631a00b0bf9921b40739374b8c9c7dc8baa3cd1ef40117be6e8c1549e72f0aa7d1420683bee991c419e0b1a55a3d1e01f71b2c2ae098d7993653ebbbc6ea303c03027280000833ba50cc25d07170eb3b10f2878b82913ec7963618c0a8088746d115d9302c82e04fc7c77a9be6d5537d82e4d63fb9c4f173ff306b86002f147a8c8d86964c6451420e42ce7e3e570ac8000099bcb6afcd039b01cf4772a7e86914d140bbbded1e505fda612e681e06b81a1c821df413fe9acd58585d70c29880da22d8d3fef2057094890ccbadb2917c2e8a35758780497d14021498000007de96dfac2360f5d267912fafaa8cfdb2c6b42d006f6228382f330d3c094fa0f3521defba87ef2ed1828195448c321f770144384b9118d3b6a7d1bbd512b56c23f6d4c89560b101adda800000 + (B:ℤ)^21 * (
    0x200 * block 615 17 0x4000040f80aefd8e42859895446e561bc6ff49df172f70a1cbe5acd45cce94a8f8a3b8b7646a559d8f337d7ef9804737533ea8671852f51a75b215a62b84f15be04a2b5178206c23e4ff3e2b3c800009ef3130626d3a5d085586f8c798a105c605b6cbee07624e7aa958604fe220f6afde4ece91e521e30fda72ad9b21249f4cd7c3cedbd642fb39eff5d1ed87d59595e5030c0107245c53aef4ffff6549bbd41ec280b68f554480ad7781e578dede42509788b4f69c48359574ec0faa4e9739860b8865a7dd0fb81fda5cfdc808240a068c252ea76c1dc31aced988bc529782fc0692e398ec9dffff23b34b91918bcb42e24635faaca1ced7938b521407bd1bf9cc59e8c2a3c9ae8fa47e0a26957225b7b27bf5fdddb5434cf7609977280a9ee122284153228eac4845503dd3d9ccccd44e3bcc0014315a2eda2792dcf7baa332fd0861e89bcdeed201f73c4e91759feaa6fa1a2dc87aeac4750e04c22296fa884bae003d02ada76177241c4aebd13031a1d5eb1639ed891201cd0f6d06dd8ab800091382c8c0b25a9d8dc849f8411832b88c424de68cdd8b0dd2e5ec1e0c6ecf7481d369ccb2f5418b47a0fbe9398173ce57c39f8dc6855a4d99ed374c9bded477f934dd795991753d27e1becffdb77ddda8a1673c691ae275ca763e798645adb4921b9c55a813859940a6de201d11cc5e63b1c82de8ca65cb968c391859f4e55a99dfdd2125effa327cc43579016ab1a5c6a6fa84632ea6bd200120bd00ef9f875bdcf008509f8c2ffbcda0878f218ad4bbd7edbda025c641b884a3a5d9261f0c5d5f5f0884ae561944983cba2e0ec4419d51f2b598cbb0f49b532b811e9bd7805ad73e5fc7403879c7a17fcb67bf66c06ba47ef2a746bd519dfd2d7def8f51ac86ccfcd620fee84668826ade794306ffa77bb9424671d6549180fce54a9e935a1cc43ff2c4286cd227ab855961bb6aeae8027fafea2a9ed3da694c041500a69baaacb7622e2c3cb9a039cfd76e6c9846e13426455369a5c2fe781722760ff7be040e4ce51fde0b23835a674784bb92f30c752b5dd77f208b74a14b8c9be130fb65b83bcac5a1aff4edf2f60083bf60291cd9756a0ed5d75da2561bf446a5883944b1675d6536625e6352cd291ea6f196e00f71ee9040be9e7148c1b575fca418a8610079e67b3f212cb6fd220ace70c3efc6c901946a9c5319465d47af449191cac2f28f90795977b804585203b01bb8bf2ce8d84383b107b48d31ccbd445cf350a98c8676e05f9832629a6cf8029f319bc38cfd606f5914a44ffde331d75175c5579e1b99adb0e7ed2b74cf411c092240862aef412d37d6d4777a41ecb172a71b3fcb3f791b357ab0b6705228067f329a291fbf073939ce076eeeb4636d91af8ffd59ded9c6f5bfbc40ff3b6ac89a7e482dafd2e92b61283fbb238f87f00ca1133c0914f96fcf9a1e745eed382fc6b329d8782628412375127adef5e6f2e6a1fcb063d7c68d3a0fbe04361ec787c5a85ab80b89a9f282f7463a39f861a833a0e0d575c36729312e56b59f9460b6279345fe3ac1f78416533525718c067e431dcfe518ace3ec042b56e4d57841d77a3cfbaa3ea1b1a99c8055285d1676e15833c9101ab9006f64f82094c604b7e3ab2ef7cb4cbffbe36920b429b417a16d4fdadbbd2e9b5d1332359b64d00c2c97d7f6639772b95e2c5137141aeb290309888119f1ffe88195d85d4a0d98c0736f6f6ebd0f59e249db2de44c9582d6c4efa1e0650bcaf1c13fea039b999992693d39e16bc4c4e55b4742cb42ebb58a123f94fec6e084ce7b7f02536b48b16557657be805c20ad24907b9fcc0 + (B:ℤ)^17 * (
    0x100 * block 594 17 0x20000000110e89c02d760f10dca14f5c32b550cc993bdca4ae1b18464ee01d84b425d97558dc1231e8aa298ebfb1906dc84e2cd6ee12e61553715c7386ec1a490a7ee9cf44e06a089c0367ffffffeb0416f94f1c9adfb9f02b99c00bfb29d796090ec2aa7571e2b2da96db6927e2bfc4c008261b8e12c32454a6825f4127825126b4dfe8a226292f029d60cbb542fbd842162c8f720000000d9591a32521e2f9d2351c4df4b513fe55c3326c87d5faa4e33067a89ed7f389062af451e75e94ae36bc8b38fe2580ac04b8ef16922aa6958fec49ed25a49763f0cd6028025ee48000001d7cbb1f2796fccf3d51c0be2f0df3ee1245de8b2fd8dca6d85ad681e2147a47388ae825a8ad20a1923269f2feb0faad573680b8a08fd28e6998b925d8ab96234bcaff310e646b1fffffc5cba9f2e0cfeac8d7594d859f1b924323fbafff85f1c1b5ff304ceeb32b5124b50a19f0e0ba419ee3229e766f2811bf0ca518a263e8a0344b1182c376389f0549b3a479a2517187fffff5afd0d85481c54989860d44141e4bb2d436dc5f202d40a43565aa7794d3412d2d036c93c93463a039d96b29a812236da0fec27bf294a55c04a08786bc27eb9ca846aa8077b9972a00005bf18f6a09bd28fd9849587691bc2dcb83420c5be6b1cb37a7bed0b07d9c659ac330fa848b06786e25ba8ca116d195c694686fcec58d07514b7f708aa0ace1f0132e2963869322127fffe751e8f95e95088cbd8f1df1ef2556e6d67e4cd107a9ec4b941e3da156a8a992a087618f303bc2f3709d7ca6b2251c84c7c3ec3c9e46e246b8b52ba99546d6e42d00bf4634da77421fff9bd7e8240fd3575c075cec1f750ae65b286fdd597ad88b1171680f84b506f527f0d59e8c093d5f968269155b2de71ecb9ad04f2b2fc9a3deb394b2fbbd33993eff963226d27977bfc80036882766c3f77f0f9ca7b569a4575c9813db980397e9336e4e19de66cc891f1e2e6466f6df1c9ffd41490971f42b7be0f95ca8715cc44899a11265ed57c2bcd89195c12a53c0205d6e005621616709406f4fea52b4d87e421b686891f6981eb77942c80200f7ca44abdb80779f38444aaf5e00b6c37da451c03287c86dfc1ba2e5285a9978eb46036a10bba7f70134a27f22cf7fbd555268dcde14eb5044f30ee606a26c95a06d4f73655d3e2290d6249eaaa29df97ac4cfba81ac2c9b8e6c22ecb6b7cb66d47e159053922608a2bdf7047fc7b3b2dc51a36eddd08d725fc1a6729b2b41d2e6520abd1a5cfc266c852f07bf3bd5150f423b8e99f57b995a14183028227b72126a1afd10c946469d58bbbc0f14470f67e43f8515b744e64bda573a2decbfcae957183deb47d9f39a8c4f05d26c5cca7f6056acf3500adfdacff7038ef594fb3424e79d3aae6353e435fbdc81f18585ce9b0515088d94f3f7bb6cbd072741c9ae3f8b1c66b247940c97a5521627471a8b0f8c70d120633013bbf79e663a4a9f4d235e780ca804cd5a76095ac411314c543039aa9300828b95ba4fbe0052fa4114e7ac20196aa37f2b645fffa0c55191233eda24f34a6f4fed81da56a28d8e1fb8ffb79a6dec310a7f250ec3fa6aed8aa53cc5a4c0f6c349678b60b71bb20d7e850ee6963faa2bb594530c12e59ed5c1ba9b39acb7c0928b4afe586ab75c80a4294a6e2f9c4a93a9faa9736f95153c695ee43e783eb1195bee347f6ac91e4b046d72ff68a11c936e7f3025111f7ba5c3a3e45e8e46e3b8891a2a2976b105a727528dbc5676b4331269e156d + (B:ℤ)^17 * (
    0x600 * block 555 13 0x400000124019540878a9efeb7c9022f29ea609f8ecfd5814aaf87b4f2d6f2371f28dba785231d0a509cc621f7a6f8384b8465833955e290c783adf631278cb4a5e5fae5ae0f7fffff1dd57f51eba9c6a2af609becadc516e003a0a07cdeccc55c3c852daaf001df6801b435068d7fa017a4d802ad863af5d54212c81456a12df83c238b4fdad37984849d2fffffa3a423d8be02d5d79dcc75c73efa0a01bb109ead41f06d915bb7311b6d7b6283a073246cfbfaadc47b4a5c0f6b18da6266996939da1d125c3bf2646db9bb26ffc2f3460000bb804e5a3e0b48f6586dc43bfee4dcb5f23e3bf66d031f9cc48fccd4c1b4aae3f5fd4dbaa249a188186916a3b7f23041801f9570eb0c6304626b70f39881c9e0dd9d453fffe40845037d885eb60452c31090461ab8dcedfe1a678039875f5b60a5da8b5c116991c042c7b19781fec49f4a4f0744bc6c42f896380c38d6add91280ae585a0c41528267ffb1f281482084cf4576e6f61c3670865491d26c7faf2771a355b852bbc33ca2cf6efb4b43e7883c066072c82178fa0d44782af682b6ee196d065410dcd83dd8afa36b6061002748fd74cb21d3a03dad3f4d9d419120fa0bb30a0dc98338367226d251a1f8135733b170221090baec97069843e1013f5b79c1be657c333906310b39c6a1a4f19e71b25f600fab18ea544be1d048844b281c245fcc5e87c0aff7fbbb98d42194f098a5a46e09b87cbf3c1d242be674e72aee856237eb8ea15df8fa607d0f37a4806c991bc54383d84e1bedf420ad9eb0c1c384f5692a0c536e16a25098fc0d931c2ab8c6a8df75ccc26aba03d19c17b86846ef7924a14bb6e0c19736e3a4a3c4239f2fe7c2241eb485d075517227518126fcd56ff7aebf2233af3a6f0b7e17f8e569f4864b42ebf98e9b3ae4b2018bda69bcaa7866d6f6af9d1018dde35866ca9f7580ec88f670cf903e6ebe300c3ac91e62a12db44a40ca3cc5d4a62749d07744dea5175e5163f27e51a117575e3436a402ba564a6220945c87b037efaa7e7ac2516b07ed6edd16e082e2105e2a66045aaebb0c88706a134b145a021c7a6690a8181e9db9c87d4e50471c39a1acff1c09717b1cc4a8f454af09ac328c4e542c2b7ae3ec22a9eacf5b13d101e106a7e8c2066d9bb62f185e12392275aff53389536b07d1046ec124055b625855b494b44d5ebf0f81bd5347db9bf0db2abec21a574ea8c727e7aabb7e7daf4ba74cd40fc19dca468b2a65c97acc743dd94d03fc15b185421 + (B:ℤ)^13 * (
    0x473100 * block 512 10 0x8000005d24eeb2b285a1c48058e53afd712dcddc5842cedea34aed33b8c76b5637825fa52a49de7af1bda5ae1a67199078f45181538009e6ab40979a5b687edb80001d0df0fd860faaa6a730f61f59a1ddce24f01dadf12bb021056a6456f4aa1715c9cc4cc3f19ff92be6e56fcb3014679a20c0480c05c7c795cb1be68850b77fff6cf53ed03b8e3f32f9595e343288cd9906d24050056d16117e915c9136a32ce7ae3d62e1e1b2e2c32283ae5a5426cc1d918aa2e8aa5c029257b9132712897ffd23dafaf1fe2a3d129467894596be3801ff7259be72e9211c52fbd69e57c43ab203625412bc0d1701e6bd6280c2d62f17995fe5d8d33a75fdbe6654c81c218021f13edc5127b96b74e9ec0598a2f64ab357ae3fb684540bcf7dcdbce1aefdff19f19d47625c722af1590f4bed202308942dc255b30c66c8a0ab5826c937bd7fd754cad3cc45fbd546bbf13bd79dc8f9303131ad109bf3d55c99f7678e6dda9016f2428e65ffa28787db8e3494a5df04125eb7390db07af03b18c58d05ed1f7d4187a8643eff399fd97aa1945a5062ec3c89d2829668bbcca450c5f75180cc1fc911b63d79c2996dc2f5b19fb1071bb328aedd1839cb0221014102f63bc56d910157726434b7f9922bb83d7490085bfaa0dfdfb5914dc984ccfc008e771fcce2c4861d5937d9f4d452fcd96d9088ca8ba577d82b06a30879da1ed9226d549532ecf6efdc28096d7a858da55e0ab16acfa7f5b815980fa5a9cb5e8efce7a86892684cb2a66ea75ec8f57f7fcf10b2cd0e9474244da9b150cb9961cd633ca6b47050be34a2fe0de46182aa8a8b80342d9092c08832ca2ed25dd791df6572a9fa6639a64ad17da91fa22ed933ba95099411db86bc3862fc17629d068adf3c5030 + (B:ℤ)^10 * (
    0x23df8340751e00 * block 457 7 0x3ffffd64a3c38f4e0c58b6db075da62cc7958cea5b0ef80f2fdd729840ba488ef25c6ac223ace19f4a81b124ea871a08cb0f028cc71eb24dd4200015cd64af375ed4c2f95140aad6cdd46a614bbe6b65382431ba9d1d8796bffb8b5850de089f9e57e9443dd010fd90650ad4c2fa8a627b4ccffffe760b5963ddf0e284f66db1eff912b81ce88575a08462ce953bd3c902d22977b4fe30810d156c6fa31bfc76f8e1fc4f65179e0a4f5ebfc7fd76fa201acc8f2344ee9558b633a0073fe6ba02d1830664aa334bbf83d6da68a87ea4f67f28dfea9bddca4628df48cc9689d7f53e4bb77b3c088c0ea90f769d50b00f30ac6ae53e923785b7b9a703cc6d3efc620568ff80bd30fe64b095885eee68f84668e8791900d6f1f1c249ae861e061f97eea9cc172f97c93ef82f86ef87d70926bf4524a9717dc797143ed11ab79cc54740dd60f1165fcf21b1929e295ef9b4ae12cea7d0d631dc00b4bf458a5e422dbedfc165c59f55c55722f9136a502cbd58b931bc34ce100098f30f8b946ae580938351f31332c41076e3454b9773092ee0 + (B:ℤ)^7 * (
    0xcb1ec9bd800ecd673a52bf6000 * block 381 7 0x4000019ccd8ca477a18fdbda97e65c10d9377d3cabc6d9b118aa2cfe798f2918fc1131277df4668df899f367286d8f3a0001078b8a76838063dc1e76e55806b016b85fa5866a09658ef2f456ee4866124ae5c9a98393a88f9987f527e00f4c8fff6d794c877591c944f89a156ffdb4d3ac00ae572801e6c900c0d060243bef449d7ebbdc6d9e3c620953ebc66c6441801a3b64a8b2f5d25ab0f3c78def1b321c6fe61e831b9a66008b355a20bdf107db1c9ee27cfc40066249bd0eabf8110bfa97ac4850d1d685c8dfb0e552aade39d294bf21191c83a859676109311fc992f64ff0e6c1eeacf86f614579f9ef61a4d12f77267edc8ff35d054166e5db881fdef96b7c8c26d1a0029fbb616f69bad23d76ff8640b481872fec4fc23f9272127d937ab1a31328e1e3181f98cedf01bbdfe61d26bfc951b4b7ddcfffb3f57a2b8de59ddefec42a54d4ab55c62fd34 + (B:ℤ)^7 * (
    0x9926d251e5c5d2e6ed9ded55826d26715ecdcc66f3346062ed280000 * block 238 6 0x80000012bc13c083c7e586afa175b6b557fb3f7f22298091c05054e2ba01ffffd52902501e0a13c882e588315178eeaf360a4311b55e733f12971c08002bd6ab2a80822e93e3d255b09a0e2c46e024637eac03a7296c2ecfb91fe60e81dad640743095c7a22d6a9442f9aaf4fb029ee635a0122c3f5f8889721153ef8779da13c5049c467af3a5eb8fc9c1d54fa24a1933b820156804a84da33c5421819d4dd62e0ab18427836a47aa8e027120f8dcbff84a7)))))))))

private def pk11 : ℤ :=
    ((B:ℤ)-3) * ((B:ℤ)-2) * (
    0x21c0000000000 * block 572 10 0x42f22f66efcf89f77ee1f76aeca393b974f6b4c08dca8c55f1b924aae46d19ce9aee258a8559e0724afa55a13c7d0700b461019f641578525034d8fe74dd9254bc5a328fc6d78a8ca7777fefe7d127a81a78d519fe631cb19bb504607be52e010db4a3b29701c92e133108e49c01b7c3d0c355abea0572916f5e68911b5e8f8cf5b0a4b2d73c495384a99ec05f2fa18fb0ce3707e383b1d292fe9851217b53d67efec14ea432fe46c9f1ffbfab43373f7f263747827d00d56999ee393ea8ed68211feb7cf029e04886ba2dd326ae2ca2bdc5508ae142c5e82f24253122e8397d8bd3c6fc5173cfe02e728e51069e27ca4cec87b5c2ce131f4497814210ef24cc0762e1f58d2b2b5f418a970b0ccb8fb169d7a529996b8db0c465f195554082cdb8057d222c0b40b7ee6f294458ca38e6ec2d87dd97a167f1a6d4cbe9d42912a89d84ae26034bcaae7e047f78e8603e2a7aeba51f71d3376573a4a63b1b45c5781dcd795db00866282390e5c2a0ad6fa8d80369aa14ddfbb5430c42a608fae2c252ecc7cf1d9c71acf234e2aa7aab7f5a1a669943140048b2c21af1019df2d19fce5184ae6a358865bacb4ff0007e8cc84829f3c5bcb38ebfcb4a7f6e8bac7c228eb9e06de04338da0da7db3d4f1bb1fe3cc99226351a9b4e3014ac306ed6d6012b3e522ae5e7024ef0acc6d7af9f46d4dc33040007fdc654e8314da81489e9835e43d27181ea89f2b25ad228766529faf596dbcf01830550a6d7cffaa21b7a8a59dd7cd5d552d400161367fca7a4ebcbec5451759d5a4c19d05c00007ffffb4496c19d1ad837a67f5f3e827f2ea5f2a84fba6fe82134c80315d1c10ab72d35c73fd3733fd19728c1126debddcf1b80bec2032121acd3a607b9e3666458d3232739000007ffe32b125a94e5e2fa22a0e5b5f14a0650eea7e0c98fbbe5b5897496da3138f3d91741a27345ca395d80a920155b0596229ebd1b39b7704cc07afc2b52703f807a3671d0000000 + (B:ℤ)^10 * (
    0x8000 * block 610 21 0x1eb4d3cb1ad3740892ae6e755bb918244316dde271d385e85bb0d338e3b276d4222bb4c38c81e78a47186abdeaf22a6db4ddfbb75f36399a85a3069278d47225b40e9b4695ae5f26b3b6971117c9fc3558ab50fcad31cc9cb6a5c5db3f9786b89fa8801b9b8daf5ed9e9c6ee2b0566a096b880b380b6b1f40e812ed6ae32ab059d83df8f4dddb0caf14cd115a38dfe2aaa2bd145d5973b37f63d9b3f8934a407a1252782627ee2e868b5e422a8efdee7888f9a5cef71a82cd0e0aaafc3a993992c2b89fbd8a304ea74c0d769f4aae1101b54657e296e8381da93958572a45af68de62d80ee8314a4100e8f6af3d7e0bb65b8ac3d86ed213a60ff188ff925b2ea68b2bbddd84daf7c80661c8740cb5cdc9ff7b076fb192f01aef3209e15b8033773fcfd5754a83b068513767af5e8d95a271701a9a5346733042ee8e3f1a56e20598ee7a7819e36bb4fb2a0aea4eab12eb61709ef1dc368518370759aef51ee440bf478dd6f5287bb0984e642d8d4c3c55706580cf701ee017df20ebdb08852bf0140f4f6f6dad3a251fd5a5a670fef86c66c75f27c38bfb44d2943e1ed4b0c076c9389b1f36ef73704d113153b5cdba09abf7ba90350e55333571a46ace89b3fab97719964d16fbc5b83044305462a88f3b1814ec6d3814b164afdbb3857a7c959fe6685226dbf25987c632378c2ce169415a1d2208b6cd2885dd1da7b6ae2b1803016cccef38ee5c3c7d3cb1cc019a45fe21e64a020638ec59597fd9eebbe4a77844b45b9f31b3ebb1c74d5b6d68fff730d66c16a91ca655b9a714e229342b3a1f488146794d0c0f695ec8626de1a71c27d9e2eb5abb731b00df03fbdf9f1c150e009deeec9f1f9f46ee1fed7a84bdc5dc60bbb05f147ecd742e2181c8c3cecd1918868997f9c6f387c8b24684d9c101c916f669159cd2a65bb0b73ecc77d5d8b9225eda605092cccd84041ed480c0d0da4a9719e65c8752ed49b57730dd24d48a5b62206ff0a07b95b3ec44d3627ba139f98a08b073a00b69afc3af2d3b5a49720a853894b9c95805618a1b72ddebf4c781957f26562bf3e240355795f6d2985b38197f64e08c4447d424640f9e05599ef5711dc3265d03bd07248ea5561811d90a2c810437c31e39ff683727dfc70982e1db9f30d835cc39d2d7b6382721959940861f2620020a8caa2019ee4192db19005928fefed4d4af97cee32996d46be8f7eaa50e3982b71b4c65b6d226e0d0dfbc1e7eb2b98b6c1ac1ef5bb4524bbcc43224d251bbb794e086964706b4a62631100136e885407e06f32bfd6eb8019d17cfb2da9c75476424ea9d2f7a01dcb224d2185d77670e87d5960902628c42f294f0c68ab358eb688b90fcc877f66c342ad742c37062f62d686f43d5c6e800df752656c7387aab8b804f8e0be051621cf784fa139e873fe1cc67352e18d497e9e6a96d825b3361e562fb4c96b107330a9d84a5aa1d3cf831a01a832b84d6b036e055fe63ad038838843e0021e139e1d39f5db85da64ac18d7f18d64023cb60fcae80fd252298f07c602205c320d76195a2f3f53e44b77d248fc29d527f1003e5181d1a9fdd26413df46d829fa8f8788e7b9fe19652bc00041dde1cb2d467127f88c0fd807d50ce002eac15922939e684f80e511af0d2fbb5903c7ff0a1474ed957f2ee5653e071432b0224620b78689d85335d98693def7c1ef1fe4bec62e8acf7f68002308fa85ec3c8238e5f71c641b3edc433af36546e682d1567fd799d4e0ec220d8ddc9e6704e2dbf1929d44dd7aeeb4f1b5ccca337a6351981dece5bd7f4c664fcf66b875d991eee955f2e8000952dddbfe34dc073dd0711658715c1764ccff559a2de61782e74dcae423ab34095a3f6fd16ea666201fe9fade7b7ad9311fd799a0937a6d23744a580f74c5a8d3a7bf38bbcf6651822d400001e6228be754a1af58984d3b24028279c210fd90a444e43c01757aae616128d2ba69826a55e06a4d99984a0d881e09db22f766e2c99b21bee5caac9b90137f5774e1651469ce2afe33d768000081376513d573b6a378c64aba64e423388e68ab4a3340f59ee35bf4aecca4f7444ba38afe5a7ea143153a6b704e9f436ed6c7cb8f08bb5bf783434990ff85867462cb0cef993634210ff000001f2aa0c207b64b4e3e8e2a159c0dda262f1518ed33856d36a30ad1aeaceeff051a499e5b48e5a6d29aeeea7df848384849732f7d7bbce6ce7e07b54ff87bbfe7c39a33cc42072081a95800000 + (B:ℤ)^21 * (
    0x80 * block 612 19 0x7fffff33e64d3ea33711b108df0094fbf142f9a9e24f4c987ccc1ebb0dc89182ba1a2b72fa89c9020d509aa97608bacdae7633155bb6cd318f64fe326556c93c6bb781afe9c42d819ec652ce17ffffdbfbcb137904a6b56be7b8dfef4cd259a30ebed001c50209332de63e089cff861a31ada3cf08dc15951b9c0af580172acbab3fe04cbf9fa3d70484a3e86b2617ea6aa82c43c720450906800008d3fc01debf8b2100ccb617866f55294a843d64c909b93fbbea65bafb4f1e1be33d8ba17b8c2345dff3f13e67553c7686ac5f7dbc71e0f7be46d3781f5985e1258c96e11da72e95f3d14800011a7d4f14aac89210d09a7a9fb4c7ff2b1432188527f3a7ad49fcc776ce3a4141cad03593f0926bb301e739b1289817028cda655e06b348880a63e2975a8c14a0cf68409240989d15a6577fffa95abfa14d955b88aa386fb289ce2c62e904848d728cadf9c03d76324717a8c156718656e8d09d948a3221f82885a778af04f8e2b7a691a639ce4df57a16af70aabc5c6f795eafe9af7e07fff8f74ed2bdd61bd2227f253844400e4095620171bd4843ce52ddcfc848548ffd540671e23fc0c48226bca71ab2ee058612c7963e11882b34ae47b2be4804f4acc3737ab2b833385c7f76418002ed1b64b41f8ce3d58b6fbd52a245412a875c9b6a6d74a68061a089a564127bb0c51752e41ff89cfef0e477e4dbc77ccf43056d987917ccd385f9162cb904bad787ee0b7df9367953ac74e8001f2053c8b1dc5178857613a9c921f1770cc676455a870da78ae7391d12c415421c0afb53a25b0f48025bcbb1a4c64c227e5909f2b1be8370a5325ecdd8f1e74bcb949118aa4abc306014bf7fea1fc807746d97f8d8820838ca824291dd574cc4251a3112fc718d4394eef6efe76701bdbcbb7336caa4e89902c227576a6901fd20d440bbfe284496d85e780292b3cb1bc320cf5993d9a287ffe03842be031c6b88889710b98cceecda376c47c7591755933934683706c5a143133bb923de5a21f13bcf3069159e9b4c15419524ac27b0525425ae2c52f2cd0a039b9c29ea0b43463448f2808aaf7b65092f503da27466ea0bd09eeb52959bb4e5411f3181abe2d395a25c27b6e0ee3b41b1f9b0b20b0b9103394b98102993427c65d0ba7408f75479a9c9edd85276bebe1946d21960c167fc407bca6b60ee953ef4dec5b645a9ded5a3fa1c63251e08149db0e66d9a342f162c1c0f9400cae6fcf4edbe0f4fd442237f20f2a7f530e86d5baca059b6e025b2e20868ab8c3d7325214e827d233e035db486ad7ff9f9b6ec9071ea7593e5520e3b32a1dc36e5dc8b4e86737953135f45dca5a58b833528ee3957c07081b6ce39ecc6f1008bd586e4ef058f2766c989f26811b6a64e3890282a8448bae951164df1e64741a63a1418d57689ba3f49dc96c2d190b6cb8f817394abe4d98714da7623f73c5e985b0224660601350366248393a6eea515fb2243fad31f99fadafa87faeb3c908c634535a0dd00260cb57073b601138eea6b1650a54a51fd1eda780e3fed01fc580c1f5fc8ea5d154f1a43e12c998864ba486242e35fe927cd4a38e4c6d3e1e4cb06944292a11fd5e109aedc06e2fa5d1e1fdc124deacb4bccb7bf34cde44db416cb10c85a63d461e449c456a1ff120cf1fe38753101f0742e337eaa97a07f706d3d7858dbd30545da4cd804541f0ba853bb361d46362e2230550ecc15c7c178280409338eb26350b95dbe1c4d6e0c08957f943fef05b4c38777400aee7774227f2a09e40499deeebfdb6c7e7c59b357e159c341a912d4e2ee48cfb1cff18ed5b5b5d44c6a8d760d54b7cf6737ab5d5da28230ec31db5bb3c120717f8affdd930840696e57e9401ba6d14a46913b7889b176aa8d6fa0aebd31b314d21c7cceeb5fae3429ff8900b9c69af23f2b7dfc707da0f2bdd07ed65c72d8fd9e3166852d5e5e7171b9febe7c22fa7860172d9b86f42af74221ee9543d63ccf7288ff9825b6e9b040afd42f4f04f56a679714085aa524098ba4c33e3d14f36a77632e0 + (B:ℤ)^19 * (
    0x80 * block 587 13 0x3fffffece9e5e1961fa139f7f97a07202e627043ec0f95603bc29f1a0837d0ce32ff0e49b4b09a256934b48ce1c43c7f4ec4bcf8d52ea9382d7e33607fba800808256b9bbb0c23aa74a800001b9cb4773f696a6210f1363131bed5a8edd05595c1251d2a790b6914036eca1160289752806b99406c96c6062d70dc7d7687672fdd89f425342496c8bc0ce6d03a7382af04cea8fffff146bfcde47a342c2c129889d00b30cbf6a46343195c2092aae6b6552750a0d24e60e62e8ea5dd57870dce2dfaf27aaa348f4bebb3c195a633fc539459acd63d7eb7aa47f73b0e9ffff9a43122b451555a546b092ff722d592917f151e678117dab9586a7cb4db95d6e5ae6754c9f3b568deceeb7cb1f3ca3b5d7ba095b3e8a5f97b4931e17aa30431bbfa60a67964a2640007fec90ebfc34f8db9b1b8acb55aa523484c5f42d16f1f529ea61de54a4fb797a62340e50de7382904908bca4f4f8a513b5c07658467c913435413b383d844807eac18389d3c9c1e800039dbb48887a1780daf44119298a0aaddbfecf18489d9f16c716dbd4a31e5f9f278a5977ac0e9658f5a6d865547019c55f6a2a0db7f0414d5e88f22a20eccb86a7b614d1120b287cffd9b653dc25db3b04992482e02413c3c4ae2d726ecc4c52c05d4cbdab779365fc03990eb1d70d13d959aa528be45ec253d3a08b5ce62f5f047b8e3d78a3123432f2758fb96c95c621a004e903ca4feca6b207a4bbaa0ad566fcb7e5b0d60a7c4051f86741341eddcf0dc61cfc38b7fbf9bcb418518be4ee76692eacd87a67d122a0acb35e79e64431deafe088c4a286b3dd640884da4fd0f39c5df1f36e8ba3381239e46c5f6d965bd4d3713e35a42de1221b3730b0070747e03a9eebefc138486ca7d7aec7e22963cfdc12cb6c970bf86fbb696f38aeea59785ea07e043c4112e7c4ef25d2e18b152aafbb96e2fde09d42fce59defc03f68496d6e284899fc64d3f0c69945cd71e8caf0e417f101deb6ff8324319de5a3a9c05bd6855f63251ae5510149ae7045467e8d95def949e54429edc4bd0493dabc0d9793d82c99769dcbb6f53d5ece374f247c9b2acdc8b1d83511f5272601e21223e1110548f0eefd3dcbe644363425376bdbaf8c2bee7f8383fa70d9de927af1a4d77d0b2a3cf52ce9fbc2eb454bc4885829fb9d1577cac648bb5304f20ba01d085c7ffc2f901c2f4030878d307e1f18cd4cf52e60cefe6a3f797aa385a4257fbb251dec3ac80b99ba71635a1a17815ab25b088297eb9d6eab4ed2d8af48f61ea984637119a49258e34c5174684b5221d63e6f91bcdf07a14a32ab7be405663fcaab3af1a132d420e + (B:ℤ)^13 * (
    0x180 * block 558 13 0x1ffffff0a2e5fad0c589ba38de5903e9985fe28e0d6b3e3e19cc854bb4669b4c16a54a97a37b8a93901532290b3ec85f13dd948cd0c72d37e2bba6a613190ec7a9ada24c3792800001da0e0a39bc06f78be23513386e22be5713cafb7593d6d01bee7d88d4fcc77e86c8a486044fd7f4f388bea85336b57ec23d375d5465ac92f8ede2c70482e740d1d45bb600000577c660372b8f183d01badc12d2a7ece58523fe93adf50bc4940bd319ab6b89722f14d47feb632c2efeeec4e7d9417904adcf115c1e432dd307df989148b2316d43bc87fffc352b3336987ea29ea22680a87de1e293f9dda1e4fe4eca680d6f8fd64beb5554a7e64983c016bd2f31a5628d2d8e1b78d699d56497a7dc54ed4f2ba974ca0f744575bca0002463d9109432f1e9e20fb35f05ea564d6f935afb2045750351c6c148b7a9fce36923ce72e86b781eabf36ca93c6e7b7d5741a7019f1ac6ae7038a920e839f65409516a72800431f4ee90a92a0a1ec0fc1cdca7e3bcbe03164ca8aa9bd1a18e7f107cb60cae95521697d88705e8a8b2872e2da244187f65581ae03bb43a9d5a2dc4698790861942595769ffa1de387e37a6e0fee436120faf666e96c328b63dbe4e157a6646e16d8bf722dbc4b9a6e1a8a5bbf20e381d8731a1882d6f23ae32a29cd2c9ef92d5afdeefa3fefd673fbd07fe75fd209207604a0622d320fadb7a775fe55c2f169597bf3570fc3b578c259233c82ab3b00d96335f341c3033e6a921e54e02f1850399402c6d9bdf2f53b41a915c746d3ca076ed878719036b45168398823f074cfc3bbd94687cbccf4beb3224be4fc892420357e794097bab29266b2408f7020b3707a0b72951bd4dbf646abfd7e0b3dc2cdc4e0d86cc7d43dfa947f846b1c765e36adeb3346fde1b6f81590cb5c9e918a5bbaeeb013fabdfa8af091268a561340d21d1b8eb211b4761001181823cfc89ffedae1e22d2deb7e98d28a1b470e86938f83eb1e2ad52d47af6ab0fdefef7f70f936e2fe30af9c73a24419c33c987309e04b5d14ee028bfac12a55467079087eeed5232aaefc616a50a108af2184f68b4aca88ff737b20e872e7e7d73da3defbb8fe4db437377edff27e2de81cf48bb496fbaf7f92cdcc9d04ebc213704e385c08a7eade0ec3a52ae5b379ba698593e2a55b849a2dccf14ddf47588be8f420bcc437d67f8f4af13e3b1edd1f55c6c4b9dbec8d60ca0173b81aaa53199a683058aa844ca6dbee38cd8e6d016bc1f3ff396bde16e63c06cf422c755c250 + (B:ℤ)^13 * (
    0x3f480 * block 521 11 0x4000000ebcd01976384dd0cd37916a8b1d99a0c30dc5f52ad2d3c0fd9300d4ff813ec5e1035f29f0dc3608dddf2e44db361999e99ed8869104c2755a59d2afb6ca1fffffdd5cf2270fef85b56b5a860bec166a901d27e5d6280b802e61e0d2b51ac9778e860a55c5ecc3b2974630f9812057e70db20b4705bcbb04d68458c50bcca62fffff9fe6b2710998e95f47c775eb7eb687240b617f6ac7b3a0b1925b49cc872fb63ac1f999e695d9bb63215d9205bb01f584a89f21a90c2b1aff138243d304437800022ea94cdd486e66e71e8f6ec318e8b2f05e6d8e04eea84f66369f7118a67617f85fe7ea894b99ffd331cbe793521d01951677e44117ce980cb6efbac2c98313fffe990a7f00fc5be89153feac737239ad68a60ef94fd7528f8e455e93a5a8aba9db3447187bc8cfeebb4d85967d7331117053eba437916f1821c6a45f486fbcc9fff259cf69279593dfdeec31609f2c531b96792bdccb545fb72d0d8d522e6e2933d690e2471eaaf30ee9d1461fcf69f54e258cf2e9025fd455c81ba69f3e728393002dca06904c8538086d3ba074ec57af2f5657d8272a12e623070d284c7a9aa3bb1584c0e47f9df3390b2d3d8e7dfe58b7a5aff7721b5367b169d76efdb58598e67fd00b522084cea7b7f13e990236a452ece0460a944a9fd9fd5153294353e1665c08ca42d08644148e31a80d6efd82b2e861158f83433460f2f54980905fab83463f05c779ad6dbaa520d169e9be130146876648fb2761491b3cdf9825aaeee4e4e6d93e3a711b4ebb555c15b65783d0e2bf265589c588e5ddba3824aaa7a16f9cf3e62a3ca215b4c087cb62f4c2004e4dcced291ab29401aecf5d6067684a96d988439c7cfbf83206745f8676559cc221e6663694269fb7c0a4fa78288586079b56ff87bfeb00fdff6ff19250a5d78901bf9a71404df5119e008248bb0588e1f878d1500d300cff651a6d7c7a057e62387b00606769bd551c4ea524ea421f611daf901cd + (B:ℤ)^11 * (
    0x101c86669b00 * block 463 8 0x7ffff97888bee24d61ea774f17a8e8cbb6c4a21a17fe3227db3d001ab0f14d57730e2a525fddf5282694293478d4ae9462a1ab20028f48e388a10000b3c3509bc75dc145ff1e216129abeb639402e20bab2787c71fe1586358ed7062fb6ca0b61de77fdebc3df8ea7907dbcc18c579c4aca998920001a88adfd0371a1ac96ad634fb7ff9d07a905ab74650c644079f97a56c23a8e2cefdf8d1bbe5ae36b7bc060b8a7f5267f161261c5c3d896a03fe9fddea71ef49119f62fa17d95e67ef3db097c20a0d4a7b061549f7a283997bdf76287e364693bf53983ea21ce4740ca99a9e5b011b0fe5a1880fc6ce3becd3f065035d03adc71ebfbf44116ed1c13b0a59eca904b440f34d3cf3776de3574629118c8e00fb947f093b3f51b72ccdab07ad46d121cc07f04a3531c35a86fff05dbe4c37fb4205c691fb00222cb8558293b805b42555ec55f9ace7f897b9079c149d472e50d8163fab34ac95c7c0ad68192133665ee49fa0a74c6e5a9d034837c85780668eee476300ba830a94f2033ca5c799dc99df28014e74d98f173af62f178bc3530afaa1cb953e4b8cab86bcd38f46da199efafd0c1fe8e221ab9fcf0d3aeb49f7a95b7a57472088ea0828e78aca42e1c14fb68125829d0866fc0bf41034 + (B:ℤ)^8 * (
    0x11a1c89f8f8f81d4842c842b000 * block 377 7 0x4000033d9a989b009f3120c0f6d4d397dc1fb8c04f834d7d550be6e6436919eade2c94c237a2bd3c791e24e7f788bb200019ebda2700b10830ef006dba8a19b283e4f61101c4598f40e5449b44e9186cddbbbfccae9163fa48dfcf4515b10fff0189d061c5ca6f4c64fda087f5cb007531baae975809cd48edd77af3b09fd6a42e2c5a79348ae418bf3a6068df080363bddf60363ec11741a0ed7f68f4969a1b981ca1e64b36c6b338874ad6ec44dffd432fabbe10e702cf9c07eba553f4ef87a30a8745d53d0e3105cfe71cfa516e3a5284c81e3f735d23d5a5456a801349782cea637b545f1e8e7baba6666569036343a1fcb4bf76f6247590ed9b72839df8928c7bd29043cf8d49d4aeda7974a2f6b7337172438002111ba3fa69c9d783ddb2f3fa5b3164092df90ab4685e43583ba658408391a0c7cc436a3809df9322c2a6396501ab2f4d695a1f + (B:ℤ)^7 * (
    0x330cf0c5f741f0f7a489f9c72b79b77b1f99eeccfbbc2020f9b80000 * block 237 6 0x2000000471025b1a00cd54f71ffda5947cefd8dfc13407de9879a70bdb00ffffebce4ca2390a24e96731d87a24b321e6be9d848e0ef0f73d5643fc08002918054ccc77449b660200ce159001f418b1222e6bfc9527be55f42e3fcf984611a39b27de6303dfeed208d5e00c892a32ce1696c117c4a16dc22330f1395ef406d309930adebd89f005770c31909156db672695896e360115fd592452a40b2d48075dbc890861606fa660aaa9ef5905aae17e5c13)))))))))

private def pk12 : ℤ :=
    ((B:ℤ)-2) * (
    0x71e8000000000 * block 565 9 0x19d328b9d0c7f9a0b41731fa9a915316ccd537bb980198501c7df07401d81491f59416720421d9043d6aaf30b84e2802518639e5bfb99bd8494e839f121c66627c8cff5cccb34395555e798f221304e558850f4bef863afb7d4de0349e90a8a929f3c258ab9e07459149681fb7caf296da7ea109361d96b426778e161b9f8032d73d7c53b49d58c7071943edece3306803b3d4f5370f99e9eab468a46efd8e7f203f1bb4d44d187b1b65804ea773e4ff307ec967953b753ac0e0eff9fd4536e708f92c85720927d9dd156d422711b2227b6c925c202b9d7af1ba9494fb96acae7b4ae374ea515509a71b263da2010f192e1034166ab64b6ae75a88fa3434470f4e67eaca6edfe088eb7b868ee9f67ebdf08070519b265beef89301090adf07d19b1e97d8fcbf20445cd263f667f24417a9b7fc57988a8f8c3c7eda48508379b6df46e1948402fa4e81f1cb20940d6de0f48c35464abcccc5be1ad482c2fabf8e8007f395ef2f83d2ac774db21c2cb37f6a9e9108c9994784406c07d0549be9f8cef91d21eeb5496abe3c6669300d002302e81113d4fe02acf7b7fec75d7b8594fa1d22279de4c0003fc0a79a5d597cafce75277ed3323d7a13abc20f4f94a109778a00f2ca492b882e16d158c33284a2e2c571f5721df3b30bd003814decaf52748697f1a2a1bf3a2bdb7cb34c0002000613b1635e62bc5c7d7f279441a88e7334a89adcd62bbad283f0e6876ddc4cf26d850fca557ef9d6b03e0b56727aa63375c28766f8421dffb7cdc055aab0920e1e437b00000fffc571c577846c5ec412b5ec0b8978dee93c7a91219ab4d0766803637752a3f6dd9a2a071bd7060046f273b8229de181703d9e03e277c297a7e218c72b1970ef5ce378000000 + (B:ℤ)^9 * (
    0x4000 * block 606 21 0x212986d72d715800437e1e9712a0a30aa8c521e010773be7c8353322b2e5a42745df876e9cb0481211377f6d4438f7479fa82bd1545775f6a2bc8232c3bddccf940bf603cae22131959bfe2589ed9b4b8042b88609ab316171f6d4eaf2cb76408cd792d4658de4381221d493e7081a95293ef34920595feefe91f964733969a2be79567b76102b8359ed3dcd46e3bea0edf5206389ab679dc867fcea5aae1416e4fec8286072367958ede8e5c19dc26dbde189645e77cbd69805d0cddeec8f3119c79fb64293f8bc722ccb1c8da1c1bda4fa8b2d9620ceb35d23349aa25b7db764f4b99701ff75e58aea5a5dd93a963409b1fe8c2e461952efd81dae269b2cfbfd4d9188b44681ad7ad24268df9641add6d45967898618645d0f9770f0e905309466a00f0bc9d883695cb6a3c2ef32a7bead9540d6cf2c2768a29ba9e058b29bfe08a2665f2b936970be2b6daa6a15ac4189f398e57117462879a3c0a5360d6df470e8e423ce02f6cae9ee966259c1d7a0725946cd1bd0d9274ccc912e7fd5186d5991a947c76b6a3523b8ab12bb3c31871cd64418d89dea1a2522cbbcece242d46687996373ee9372cfaf3da9e945969575005443701b37273048624f638cfa7bcfc9ec5441612ea3f4aa9e6ed83a248b143a8a137e34e0c3af29351cf753110c0bf364b1702ee3123ac737ebcc53d98076864bd19566a41c967e5a1113e694a6a8d227440817daec415c907023e02a71bb078addcc1243f7dc8ff100f96119d218bf620b3ca39b37ca31530a45e8be5e51b48cee6178eea888cb6f1c3f174064917abc6c3b8bd99853aba8516cace951927d399ef52ff4f6634ffb85c8308416bd0ff69b1c9c02c1919192e74285b25d9205c7e931062298e0c65c0a0c398cacf946d4ca792463c47462911a710fbb2208a35f6d1f55dccf76b6f8ea25285fb29709975a04a47415007279d4942abd4e4d2bc33cf9c7867700acd247b6ee17758c464ed86edea240ee9adc80e6742ec1e8db42d02200d811ff34832fe70ff2b9bd927491b61f7e516268834229de24cb3c2727c80113f5584fc719d893739353bdd18ef98ac0b90c41501eb7685bd3fe1e7e364b56607d37819be6c729c975109d54bc21c84431cdc6a46e2aa1d2ff7618e1e53952c4f244e4d84fedc305d7100a147f3db6aef16c1844f1f195011d38366f42c3981cecb2b1a047a8d3bdb55f59fb48c3686f31748030088b06397bc55107186ba8668905578d46375173af0000c4dd494f2a700c3b15bc8027cb9526805360c04312dda2c08238f9ab48ebac38b3dde046dec62db900db7597f612487aab3fb3508b1443738c061d42629a922829ee8fef4700d700689b85e2b0bdf81cf8907778b59e005b74202d5741fed9087a25e817c2dbe17fbb87069501421a7769dd96d534db5f5ab060d194b64d2c6869dac3e710a2a2965728c37ede8a0aaae6052d8359efa35d7e7403077111bd4adcb002006878067a9d010e704c512effb1322332c2cf19e103b753d8c3a7bc4cf9ed9d0116845bedd6aaf2a97e40781df7249c3da7593545b6578c42620de89517a8051f1f50ef06f4ac43e7fd0009579e05eb171537d92c60f21397089a40b3e87afe066436009510a6b9fd123f19f6f8e3db3e1bb520ab327e7fc458b0da49e9e94c2e8ac5727c5c0dcda98ade7215e397ed0c3b6aee0b00001bfdd5c9362e3969ac2a7488e4fe435e20b0e68709fb1e3abec9544a8b3364c47ce596d2c1ac198029ecb2dd791a8eec97abebbdee6a1098b501bee10aa4a43b4f9c26a36c3c924192b780007d31f875156f43e953120c59302349976919c854acd9f9e5bce1802c047040679b39b898d453be978b47b3afb1831dba2c486923b275345bcb1b6de55b1eb5cd9b743898c3b28b81c318000238ec389fb19f2d7dd634939f9dee0793ad4018ffb3df3befb34967ff08d8aeaeadd4dc3dc7db09e1ff831c6eae7db9696f8bf5b974d41d2c85b959142b2d8292223a541dde8ac939a5800007a696a5f44a088a99cae1381ef5b2d107923235b1e3b4308ee16cce269debc94db92cb80ce12cadd6a3c52ab53f9f7076791a5f75b04c2122ca30b9d7b330b10605ff222a50a37f936800001e759a393f24985f712c73b9fb696f974f78a72e58ac0134f04e46720b6072dd2ae39273ea725b434ef2ac54845fb306d2a5f4892c1a4ce95585dfe924dbf00654f3851e3864213fcb800000 + (B:ℤ)^21 * (
    0x10 * block 612 16 0x7fffd529def655a7d8fa6e5b58202af5b8864b61225f96a100af3ca26e99f9b69eb4bedbe043a12494131ff2457ccf5a363fad03376bfef071962892d6f42615983845c08b1ceae3001f8d5e88000325918ecdb35fe904aaf2e8bf40753f39529635d08e4c877ff15af23ce380c6a0433d3ce3273e558e1ece9879f361b23ef82abfe6264772b23550ddb48d2f69bf3dcb4ad5e69299ccd1a78001243532ac71b5f9c53434d9690e8e1f79c7f8dcc236d930755b6cf4b023584c595b10f12b415780899874e99212634ca908fd1846b88213fc998a6e85aecfe9044ba8a72423cbe2fa870807ffe08553964f2c101fd42d73bd745fe789909541f267242a04cb04dce2bf645dc38f820ce1e4bfa973a2ac694aec19d24f3385bb57c13c1579ceb50bdd836029b76c7cf857d94b63d2fe79357ff996602cfa0debb0ac49aef9c957d6342ffd10791d0a0ad294193fa27b492b59bc873f6a78f56bbff37452be29fa97b0d8aa39a09508324dd8e209a75d37136c8729350c2137caa909a1744800f8979bbf0fad4e650a9144326a34c2f69d7afc43386c0f32fd89c5049dfad45f66ca4348a6bffe99f461ae3f626c3f3f06a6bdfbcebdcf1d0ab1673c86e8aae922b9b759a1d1086cad2d14801c5a303e5bc2bfa421eddd4c7c95f822e69be1bcac209d03129b846db3bf41ba241234418b5119caf20b3a7b448cd9d38b46582f7dfd44cb6bf556f711d5bc3a5c138c22b614d86a52836967f9d754c406d71bbe6ffc6594197ecca50cb88cc3044bb3a8528baea787d801163996549399b2944623aa5730e6696edd0eaa5062037bc63b856b4f8afc8fbf28c17fae4cda9e0e9b05ace42e7fa620e6354b4e0d8baf14ce7522cc0b87d390882a133a932f51a461ea48a5a7e8444c9f12c81e62e4b2e5619b2c522073d1f0be26eaa9f2dc7bdd36784bc6b9054bee023e23ae7f7b97e53aa81f9f16436b3e28069d93427f65006e59633a0552fb0e7fc089ee23a7110d4597d5989daa3b5b49584f46c2b26ebe6df47ce444efd4c6eb0af81cbbbf2df6ecced53c668d43adb9cd10f1ce84808a78a4b84b9e8e56b7e4dd9aafc87b60c57f1b94b83e90ed4fce2f5f18cbfb824db350335335c988f475700c04e4c9e66cb94d69c6a13856655fe4539951dfc5c9648d279134540f76d673877c48233b905c8cb5a554ebe1ae79e0ff145b51dc4c887162b0f061cc308ced485d85c4b7534bba2a53aa1b06388e6a32aa9f1d28dc361fb03d5fc53987c71e986fb629bcb8bfa4ad3cb0f65081bf947f93d1cfac135ffb1c45efad63abe0261708d588615c5d8505c1f1f62c15b2546632d2d9dc0206a71bf63cc588e3b714914612c21aa063fedd9c41c7540acc3d66cb1ecc102df4b1f589bbcc0fa7eb79f376d0415bf43554abecd6b5c1082846a5dc3893a5361a740c8f88c5c7a3a03321f640a565315482d236bed0a3e2857a7cb170d4ea8401467ec9d3e120356b38a9eef6cc49f06ee1c570f47efa92852bab6e08b1125b78725bd429d360d6c917150a3cb3d65252be7507740adb5c57d675523543e2f11f406b71d4cd4415f8df57aaf3e76d1415d8d3e432833e39387c50800351d5790a0c022bcd8bdfb95521e80373783f0c7caccd74a847b68412a49afd62c1bc6445f5eefd17cfc3eef34a33e2cbd4324214ca1926344bf2ae9de066b94b35b53b0f03014445e6906980 + (B:ℤ)^16 * (
    0x10 * block 592 15 0x7fffffa0d4af2ee4042fa325c863ac3c5f159ca6383f5f6ec233e6d6f1fd464fa17c6ada1c10d662d638e6d9489e3e29272e735c2aeebfd2acb07f33eaf7fd402802aa0a0491eeb9e770800000bf5c63a4ceae6761be4c1a163e515dc84281f3a446ce26bbdb83fdc59e8be4b04083b07e5e80ebe1d88ff3770b6f7e7d1e6bfc22ce6cb237c014fb7dbcaf3ddf441cc0bb2e9b0c800005cdcdef3d24f707e62c1950d1806a30758a5314061cf5af802816a4fe9cbfa2736bb6b14ca97ad786ce25a2d78885e97b4006495076dce73501aee9f07977d3df29b70a84bc0f0e7fffe8659c4b07b20b4f3a1104336a4b9863abffb8e67bd9287cc2d3845a310ef76b53324d68b6370c955756baf2ca1b67a6f8a88e7b3052161c75bad481ee25ddd9ec219807fdc173947fffc20b5394ecb10be24f9bb4cd0c97261f05ae8125d95d46abbb727224502313974eacc4701afa65faeb7c85087b35a845a9f31b0581c2289b7b8401f283237515a7258100313c489d8001988ffb8eadce1b0a0634f2ca4c0d0b3fdbe6856e470eab87e96884a70982207904c55fc941ee50b66b36fefe94b8d961455fed92893d8dbb8401af1da8a2bb786c0ef1cfa3190bb28001e9d96aa9268f3287ef01ba93ead34eabd9977db2ed1612c08955c8ee9852841b51e30634a48983f679dcfe0b9d2a7fe3c76a2d6f86ecac368d5624580149c8a0f11c0292680c2e637feadd626bf9934faaebfa888d9d9386f477ea89ed6bbbc8a5a478519265351658dee2587cd4159dbfa2a62a63095e4a6d55bec87bd1ca9507f5cf81f236675b0c2e542647024a5d7dae7ff537251dccbabe0f023638b2517c3fb34abc64676f63e12d477ff596f1cdf054c1faeaa0efbadf5e6ae67fe8e23c0d3bb78b0021bcff27896ffd304b6c266736f864b8b781150a59ff80eec6b26883385119b16d57617bf25369778ba0b41be9ad06d19550ba21c5da64359af0993484f224c625627e736c8e545c460bcf8afc5f7cf274a111f697d46097e81a94966424a5e480116579d5ca7804a7d4ece59b0c4a9acb9937c6b0ca3bfcc1f5425ae49904ee933808bd87198ff4b87a22fd974209a98859bb47413318a5f82aef111502ad205a5b14c1961c989d7b4376930be7d01ee7dd4f6215e862d317656fe632dca52b0b69617b75fd8c2b05266da50a3ea10a44a55c0ee2541196e74658661c503556fa9dcc6436c79ac5380b01209d010e791129181882dea40b0030bce36f6a6dacc9fc1a424918a1210a1112c6f45fdfda67a155e426d2a20c967cc3a16ef415921d31eff19560d474e3cf1894bb60303621c33c1094acbbdd4a4be7d014fbd5abc2753d47d7480984f1c8503a6384d125ad686c45308b371fce6d3e313fcbb42edf16d912db4ff91c533ba5dd0183b9d0e314ed5f98ad87c3c02636a94d0c4838f104d1dabde8878c43295c7e74a552d630f764d5297857653189074b4bbd570f70c062aa7a98e0c00c47119737d2e6da611e42aacfcebaac60ab15eef81bf71888ae20d812ca1d6f3b283a17916ecbe1f75b + (B:ℤ)^15 * (
    0x20 * block 563 11 0x100002d8bd78f2c82722b7a41aea04397a3e0bce7fc1fab02c3bc5a645c55eeea1fbe53f9f9fe3c207cc76ccee58b39de7d02ed5d171d0f3a0f4d3ba68c1c57def0117ebbd65f5fffed33cdcde091af341e123ca0906ac7d38f6c3bce2c30e3df4fb028901cbe93be30b1e6c6cd9a3c699ba189b0e7d0f61b39a537a3674b53070fd853c7845309ac12ab403693fff76c345c6598e40032d607edeeae6cd262a43bd5ad12bd423f67a460837fdae975db383bc9711f2c33efb50445e09061a981fe46f8b6538c77fa45d2df297f6dead7c05b638007f56caf4eb910d79dda6aeea02cc19bc23f151eaa940f865edfb7482e594994f6fd51a75bdeeff795ca64e5f04906ad6c12f5ad918a9cc7dd338288549e0ca5094d20cc742ffff768df9d3d832ba2d3f8653c9d2f9b3ad788d522e5fe2394b15ae7bddc92354b7f020a522b4279f31fed6c16176c9e9f29584c12f56528358e9402cb2f55cdd7468db7e501fe28054e06616e2b8cc40962b0b193e43ac265a549aee8eb70b976b95ca2adbdb7eaf4107ee2aef1357534d251d7839cd7c28fe0ccbcd0db8a86efd17e717c86577891935051c08730a309c5fa27d8652396b50f02e13a7f3ce1a63d8afccb17c2d213f3623127ae6c2ee4d0cd6f20c66f5587e7ac84fb20d8b8d4896131e324eaf0e8a9f2797de72667df4c482bfacef93587aac7d72c8b8757f788544383b808cf1c256f8cc5fc97c87f2e3f487984e498d2acbf838523641fd0c084906ddd1eab17787eb52bee0e92e47adcd80ec9765feed97cd91d1ec61ae4a1a1f33a0d19adaf4ff421c28a9571b6dcdbcdba48de419977a8028053ae70c9ea507ad856f47eebb11f72bcf374a378aa5251c20e1e9b62a5e42d37c0712b4545554655161fc6918ea6545e34e2628ee143003139c7899d7b87d682cc16b0b3ec8326612143cf0f88c1fd2caa41dbcbe9ecdff82d0ed54615970fb9599e87ec96432dd46f094dea08fc65bd85a57945eefd29e99f1a8d91af90eb22f35c5aebee0c838081034c9882d44e9aea4e997190e824bcbb3b060d361e925a9006ff6635070ed0947102af2ac38a + (B:ℤ)^11 * (
    0x90 * block 538 11 0x1fffffd4e9d21d835f6b03407fd1fff63072028631a890d9d0cfaf61f39510540abed65d2d8d67d17275b12d8e87700357a638f34943693fd804ad205239a197ff2ca5f80000405e47ea8fada3818a776f90f0b67c655ae50a5294b9eb493e948b0323049fa5d0cf4101e44adccb8dda553d7d3412b5cca75276802c93f7c9e54bd51d3e6900a1fffff3fbc7c31884470b0bc863e2a5b762254c48ad7fd3c3b3c8f08f40b50d03e7fc91539e1ee9b0457e3353fdacf3b467c9f59fb797bf97716a5d15c813dc51aa4adf7fff7abe3b2ef47a540e7647b1a1953203a23fa5015525cb447406f9cf7a487210fbef0f2e712ca282ac98b549e888a13a1894dfd9bc1d53dcdbdd06cffab3867cd3e32001025afc45e64d5d2dc992b8b51431591b6759b6ab3b9ad46e7633085115ab52e5c90d5b8f10f3334c636b0f10e297325fcf86d610b5052500ac7c624619db4834d477ffee0a52021a8374ebc18515d3917623af9847b06fe8fa597f273cc7b994cce80bf7f2147cfef8cdc29bb6bc5301a8a66cff924ea99f7cad8db42caa99cef4eb4e1a81fd891dd451997e5d8c26f6d08cb61abb9e437f7f3478f1347c9ada7ba17956a7adf77f37daa818421480a5d8a270e8f477b5d713ee245c13b56b83b1e869194def0def82bf352cc4567e70d8a3e1ebee6de37345777f0d706762a354587132e4c368328db3f90aedc1254a1494042da451b32b80199e47635a6890b124f1ccd796692048561e2288c90f716a9c78505988b0100f40f62baf8914e7261cd5402a94f3ea9fc1a7c7b657f62efacee87756c3700d6dff2496dc5812c42aebeeb3d957d20ee19d3636597c90d0b3a13666374e465f04835e994a9158f7b95bfaa1b455d71888707590bd5debc51a9f1cc203e6ca2e71a6f51f7cd6618a31f3c82ed9c12f8f1f14da379102858ee93332a400695e8354b536eb05df0c744265e9a6878edea34c2207ceb293055b55a54c533df5a2eea6c2bd1d61327707371edaaf42c18bb745dbfab50f41c5b14d99d591ee + (B:ℤ)^11 * (
    0x14db5b0 * block 493 8 0x80001a8df7adc1d30f04672901abaa6747e7da365ad8336ba058dc668f92c1004511d190776c89ed1520ccaae638eed4073ba41850f55d49c26c85a0f3a3fff6d635a44cf0ac90da18e9ca745b4b96a5c4e50be49c4831e13a0512d3ed68018ada49d3808b43713d2f4ca3dfac619ddb5544cde7b1081fea1fa9ed1fffb5bfb35d613d3047ad47d202f6a6b424b45a0a70d0df6e7d295a89b1cfa321d74dda8c850337224b7d6e71201e63be2e3918fbc50d7f005fbbe482a70091a2151c528b8f41e66645365e0866bb8036de24de245179d033ccde70ca204a4ef0187588599428142ed7a8860850f7d66fade7b947c349c8565181a7ef4ae624faa3caa4fb3b326adbb6308e426c995ad87d13a6b16e8698ee085fcc5f76b83ad2322b7f1603c6fe9cb0e5dce1f8b010391871807e531516a0bbb9bf088f4f6bad14fe13c29ea15d2d3cc3f44b6f6a97bbb7d6389416066371232fa2289d31f7506727317b4b893ac16aca98e58d7cfd87f57a6d62151b3eff05ad1f6babe8ebc87b19b90d1492b607cea8f1ece6ead34a7715721906a44e4eea2994c674a8b16975a4e610181708b0d1624f3a68e1ecacf726622a32429b4e31e08b0f6dd9ec032dfbde0ee9a8fff3917fc6686e92fac909134c177efcb716f85d1b4a0e47cddc347a7b4ee0d86b278dec35e633a52ad56c + (B:ℤ)^8 * (
    0x1d497a279f9d7e0 * block 439 6 0x1fffffb143871cd202dd62e39e6ad40ed28d2a66700b3ccebb0aacc30b814172d28326efbae0073f448268ffa7fd4f63ef194692a9f2503ffe54756ef1ae7643646aeb12628c5f7ffa6a425dccc2a72a3312df43a950353cec586b00cfa67c9945d1ea1be1ba7637888fbd0e51c08026ee52bbd9da3ebed903a2cb2a68bbef7aa54c17b00c3bd044046c92b91c5d464739b76015ae68cc94e3600c4992f6a15fd73eca3f8500e132925da159818135f5ba769f8b0184df568a4f9305ec78df83cea9a692494b46cb300cafbefd19f1c910b68076db7e2b725eb6adb9adb150c77581982c6b534910da6f038188c8a2dba66ef1dd63819f62aa0fdfe2a752f320ee6165be0a56a4d29b854d93cf9f73676bd6bedd967e2c3725798388da9dce3fa6ece6cb499a1df06a8e444b49c7e247d72ac47ca8ed7e7a6a056827049fd24c70e68d97259d18b3c22 + (B:ℤ)^6 * (
    0x15b0bf53b01469fd284c1016ff600 * block 363 6 0x200004752b95040dbc7350031e8f2b3c0156ca716ae694de5a720c2f1acfdab0fa183c75da31c9969fefc76409540009ff169ab65c6ca5ffa9da6a13fdcfe85bd684208839ceeb7a906497c7db2cbadf16e09f1dcfc221afeeeeae7fe8a5d59a0707a6714c5f79f5379b42cefd29aa9c37e21c4dfa14ca8f5143c6d379e2d096c3cb0febc700d8c2b013b6c1d5a316e51c622cb985dbcd3a50b4addafc323d6fcf8531d586d33cb27fa1a659de02404a17b85eefb031ef94f8a00c6fce5378dadd9e1e1d9ca70e9b45dcc05340ea1b75c522d9489b62a5d6fd8c12bb951b9bc032786b61769ef27737b71faad3515160b4ab4f1dfd1385d7fbbb0a7a678af001fbfdcc64ef3eca0a1b965b1cc9a3f066b + (B:ℤ)^6 * (
    0x11045041fd15fafd36d8a897b928927e5fddfa4453e9600afde8000 * block 239 6 0x200000033cfc66a0ebd03f5fdb45171a74e4654271042819adbf132ee7c03ffffc59e784422125450d046eef9ac9781ee6faa9248f67a4bb9a594ac08001d674183f52681bb8e70223017473c587149acd85369d3a8a8bb19a18ff771a6c75b33bf8cd835b56cdfd4e25c28c5b3b9fb2763b1840be6aee921882c9507c37fd049e5e4cad27bcd5abd3339db5888a9bea82a99acb081175b8d308bc472bdee859c0fa04aefd4be843fd0c2caa1cfda42b05bd0b1))))))))))

private def pk13 : ℤ :=
    0x6540000000000 * block 558 9 0x1f1fab9a9d7b9674c2fbdf0247d95c1b9cbd1129c35a4a0e7cc56b9301a0f5e0f7b134fba870f2e0252f3e3b1cf0fb2a53a0665f81e99109d4eaca5c70a281ca48898f59781d3cb6fcd75a49b81376420d584391a13f0876455660874491dac5c2f428d38010c3de64ebeb1ce2d633b5325aa81acba7e98a2775db36cff43492baf8469f4ed7d27864a9d11e588987e5995ff75bb842ad4c13130249656db35fb8423465a43a2d55e73643d0681722a7dfbf3594a12b4e624f3c6836dc14bbef1c24aace79100d9519d52c09d53699df4f889a04e737d966a35f6cd2fc8168299572e0086a3637aac1870c44b292deb435915b485ff545cbcdfaa4b882c7deaa8f9f9320d984d3491dad8ccc2b0fdab4e80b103aa4c7801e663dc1b85c0c41378bd5df4d76092c56ceb6129493fe7e6dde0cee34e60b0f3f8a86e18f8a14cec2c587b2206461f13135ce6209161307f969a193b8b2ecd88d69f1f5fc008063f87f8ea6e3d685e4e0c78af89a22640db4451fedc84666c8b6016fd0a5498cbadaa02bf23702b4f3022bfca1ec1fddc004fb48a7d99d50504cf38bf62232421ce243c002012c30f4de7e37235a41510d118f1a634d4d043716eea25deb2cbc89527c57a5ca7218f444e486b42fea30197500c491418d774ebfd55c999b8a1229f6925a5d6cd5b0180007ffc35dee07eee76c11ca503b01a7a3e428676894f680f17fe1e6359c2d667c15633eec5dff574137803fdfd394b846127fc8c7c1bdc1c01ffb473dbeea6cc112d755c200002000673490657499fe07f7494c59b6f78efa2a5cccec904e5150a06b0b7acc31ca62f6a883a8f73904085af8134d5f9be054b137f427877979f6c31a4c781a3dd3cb48000000 + (B:ℤ)^9 * (
    0x40000 * block 595 19 0xaa709b9856f368491e3a76d9b41dab3d59031fef98402091d6519c323ac8af1dcb64cfc8749dc5daffe66492bb749ad4c85859bc9c437b9c262242f3747bfc8bd917537074a1e05b75b3dc08e2d704f63f837a7a3808029a3388c39613556c8c3409e20e17c018e3bf3a5654612b63e4fa3a88917610f05a3675810335edf16d616f7b8829c2b81fd6a74b79dfc64bf120be39946e8730bb368a6ce3881d147715c75729b43a959258e5864edaca0d77197a8eb196334f5abdffbb9a0d67f97fc129d9bb011016366402dfcd418d0fd894e8e9d3debf7e896ac2d0c680323876ddea796865d923df5c4e04f605378500b1344c3dad368bf5eb94593663479653c97f82768f5a786d42c5d1242b884c8f44e1dcee0a2ead25e06d9584b49a366b42697400f80bb2f17c82063505ed503b2232b9a75c3930a446635b36660feaba385ad398d3fbbc598d6d108007effc393fd24029c9f51dbc34dc2a2e8c4fc6dc7513c66f9cc3eca9b7b5303d5fed0d07f48b38c2ea1a4e3494e5634f0f2620589aece85863c4bfb3d73dc5852f8a28a02c3e9c57a261aa8f232a75608f1e61fa8e5539f0add3fcd856ab24f05d41d4293e93852fce27bb4f25090d85973474daf2e672fd9540055bb1e4c12503cc8423c2b481054be983d5f823c2578b1762c1ad6bfea8c485bdaa954038d4f6de4304e7c09c4bf3f49a7c8463f718e2e1044866e022062c65fbad01735e744759fab000b2fa1b5bf85c0ab5a125e477222caa6a14a25ca46b8705acc1223caceb55ca47d9aabf9cfb694a1341ba0bd9519a20f1de54f9cb7fd0d1d4e2cb53e7fa843c7650a092aec89bb1addb513f5e82371b0c37217031d781fbac8ba28811b4f651ade7769a6ebbc97c5de492a6abcf15afae6c3019dc04d3693ac18fba4bb224610e707a72c308e8b526270523703affe62ad46f910f82909548b447b07825430fd985963786be668440b31d554c9996a4d6764bba873caa1b16a1a7162d3ba8ecd4f400e19dc18ee423621310293dad32acecf99fb3b5bc03d2f6ee5262f4dcbf77a5b76fc313d719c0fddc23020f8a98161483913a7b146ae7e6142e33db6d1e6c3436949436d4c6eca9e7f734fe3d37293e8b60ad7b0e29edd88045a4d37a8883004151f3f216a2c92b5b16d3e35479c237e39f41851ef892d8e3ea90622eaee67e345188e7d0191f26b4c54160ccb180ef0ed173e0c4fee6c828450ec98c06ca57567fb150922835a0798013a485c46e6b15f31d388b32a66bc397bae7b25e344035838bbc6303f7422a0b2912ed771a6d103ee5d938b4a4e54262e36c5ddd481a462c28613ac8549db22ef250d39fe1eda651b8500229d4db5fd2730ee414f76d73b09c617d307633f1cf396bdae2aacbd576053d3906e381b18adda66da5d9237215e478c5399adfb108f35b44288ee2042e102ea2227029660af735c3f20039229c50b65fe6487552a07b442ce5f103c9177453c363b0780c48148a036cfd936247e8f8cea3fb0446070400786e564af3f6f49429c91f036e9c43329b9d0a1c77ddb6d231ac0e2e0008aaf0f7e1eef443880d6d8a00c3c798007c71b6e6fd05598dde41aedd771ed7bb54fe08b503948186206fec0808501541d3400e1c525d127469c085720732dc505f657361ed46d5c30000f54a953df078c6aba7189ed4e8e899350d741fb2b2f83fa7093684afbfe27c6c6ce3f722bfdaf1277efad732a4eaa56159a1b1905949b2c283711aa356a7bd729509e50f489986a0c0001e6eed7481c27de18d4acab159192041c76d8e2493f349e06ebe646c59e08974d2b9e41313266de83f5553eb531d6ecf813246301aa36e927b03b01ee9f106e1477e3c2e814b8be0e000044195b0bb850c20b9448d1f664d5a583950da6a6252db3f863b2509320aeec447dff4737529cf245743ee1e64c0e5bc37bd3037f17c9a14f0109e7b2a79cb7f749f20a58d94cce6800000 + (B:ℤ)^19 * (
    0x8 * block 608 20 0x800009a2a04a466a946117394bd941ac824665d6ff06e678ecc970b8e01b41c18aff76f2ec4361ad1ecfb033e2c167106343e1da137b1081d3d9130ef52092ce276e5809f02b12e4ef67fd637ffff9513970c9f3cf746302f458085c6472afa42d2c8efaba7023c773d78d02b51c309c720bc10891bd6be83c0ce6f08bfea09f719252a6b14e716b02b3032ce7606f815eb4657e76ea75417fffbbde1e7f066a31cb6950ce1f5d18b900c065a82783054985bb11023df51c7c2bc937ca07f630cf084149f7cfdd510edc6ec97ae9776e199a9216d646f4e2b8f9d7935251ef0eceb3157d80004cad1499919db6f13f917afc2b5763a3a98ebf63e5787512da11dbe828904cc1bbfcc3526f323251f9d196a4a9b0a1546dafd4be7059a8dbf38edbada7b2fa870ba1e6a435d184ca3812800196a53453323d73cf52657d403adaf7de48e47e43724611631e7b703020277909b0a4a027daca054fb6c9b1dcf567a63f44573e66c29014fd019821cbc77c787b7548618d3db203b59dec7ffd5fed9919879a51659fa6dd164a5cfa6a153b550366e9a31019674ae829bd76bfa23018edb4f300c9c98ab75610e4bf6de542cf69b1e744b99daaf68cef73e6718c371b4f682dfff617547ff844b225987cc1f43a07031c2df4e0853f48aa80c21ea66942f2fe20aaf184bb05e25752a4c262794e83884f936dd04de38a09a287f0db3962d61fcb6c4589f90d2aee3f224642934a74b480124d726b73a3393f3c8a65645f8eddc64cdbb2492fce3ac57eee5184c568eb8269a1e426caff4088bc41fde0c5b9cdac396558d4e318dfc25ec8814951366abaa9085337ae21823c09a86a801cf64675dd06b20e232824a305f89a17f3cfc66ea8892fbf77c3c7faac990652f00abdb27edb9d506de05d173962e7a6a471dd318bb9371ce0ddce7e531826997f52de51ad79d1ddf887c07f98f4c7b17e8a6f833dc5f386fa4a5d7eb9925d4a201bc23013bac7c72a0b8c2a6ea5aef9566515cdb61b53b682de5f2c52efd3c6b0cbfedd66794e6367a48faafd4f1038c2592a593961e07fb8a65e74ce340f50e5b5ab9a8bee1a82cc394568519b97e2d8cc48ad1abbe531aed31bb9211b9fb4a9680def9431649fd5b06e08f8e2718392205f537ac74b7fca4af8e536c9e45ad93ad881d6476f7ad4e805adf6d6190cd171d5110ad693e5e344ee1ffe930425ae609be2c9658dd54adcdc969659ea96a1ff5a9b83b9cc92755a9ce8db06925a8f65951557df9bd2ba6c30603eea4880169e654a30b0f8abb2a1e37d17eb3e8ae50578a6c1abe3ab134b3ca23559e58abdf9f2e69253e6fba28b5db66fc8458fea4520b20726071190cd8bccbd4beca1a6dbfb6c4f606ea5b6e920793c5ff1b8aa3e1cfd35e68434c941e993b423a6948fcc97dc754be4108b07fc40f885e787194ca7abc30e4dde053249a028f3525a95971c74c87e9aec70fd7f6c317d359b90bf483142eac083308c4493f4f1773d144b948778e72b44db63ac7a4c216aa70fcf78be72258ad100ef56ec0f871a42df69afdd0a89dfd560d0a88105c0dc214eb37ab998c2fc69243ac0518705bad653e28093cd339a70874c341ab5432610c63ae94c1cd157476c4bb4cb0a02b9cf264794b12eec9b21c5d6ac8e4ed0c01bc7ec1e40009cdda01273ce878a7a34ac00422bb3f92f4713bbbb7c5107d2006d1ea5bdaead8bdaacc924f04f5c588e0eef6ff46f79942a68648adc4f3bf786e90995eb17255faffc9d59ddaa41d205043d74f6ab6d5561fadac8aea807757f3fa321d6f735fec699684e00535aee20d00d457e2f3e97883fb4da603f296fdb8915b15b70d4fa98f32fa6e1b15d8b4dafd4943fc29352bd05b585e925e75fa5a1e097e72866947ea75ac508404258a7de200925995b0a00c31e98b8ab9c6fa5d8c481f899fb95559c66ded7d209e99d46d17faf2687482980706e4d7ee09a8941c26f4c901b377cc3d30332365311c8d662ffbeefc92777a6e57d0e13210c78ec8a1000c7ee251caddfa7e839e01e9cbe779c5a906ffe80753d0170e492890e2382a17b535c9ded454081ed6035684ad71519b0e3cfa8ac569208d97610f038a69d87e5c9cfd9dab4daeb2985459000 + (B:ℤ)^20 * (
    0x8 * block 586 15 0x20000017b0a567277c4321faa5e095dc00004149b96a82c279e3b51e9bfe1c997087a1927ad557b300e0adba9c53bc2d9fbcb4f9a54439d86b14dbe092fa17e34727fc88327761cf6927fffff7de7e4b4df30eb65c0889def92aa245a566f0a775f51d1d87ed19838cad6cbd7a0247a9308e8166dd38ab63173be9405d8e3a0f9e759db9e236abd88c4603998a9a85f96fa6b9ffffead7b7b435fa81f2bf38c53dfa4a6a49e2c95fe88170da7d3ecae71647cca09a0fdb9c0b68cb3160aaf8ccde3c03b7fd6d6e161068306bde18beb3d5940e4eb6cbd4026e5c79dc800012c537c9dac7d289e12787778b009b5baad2d8b3d3cd7dd4dba7217ab9cb44784de3a9f02e81c48e0c2c3a92c46e2f1691382f76f60ac6130fe393dc6f5039cdb2649ba42c7a41a0000e0391edf5f63d5256901e7e0689672fdbf6bc128b51db5db8d90c6075bbbdf832c9fdc30a6479a72e77561c0cd80adf28a53c6ea31e434befca93e34e03215812f773374d594de7ffeade33b261d925990e6461585d687f3003951c8362d8c15141b4fa8239a46b98d28962ff8de6773f209182c24d8b6de5c57ab8fbcf95df860d9c9f692579a7e37be275ad217b3df1fff8a82eaff40d11c4d0d1e6619b5d5af2567ccbee41b4a93712cf9c34aeed4e9d22dbdef604549583a1649bffc7eddd8c3f5f77defa0750048cba15af067656241146c3e81165f6a28011f612178491637e3469fbebdc53b7d640bfda525e55645fc041911d930b48b497143f0c647b5401c7f846cafa9d4e905aca05af35126c3f18b4a7dc1766aa8e2d4ca4ba45e103bc60031e6676c21c489217d5104dabc1c7eeea850ce665753d6a43813d6a85a81aabf751618cb43b628f72b9e1165cc50bece51a62c6c13da2e9d5bcb169e6324786a67e1769790f20bab7f3151fa6b7d10ecedef3dbaaee9addce4e18066071455555179a2971a427e249324d123f96d606d24465907bbca5a20dd10a10d60f60b19a0f6d1054770db536d017a800bc8d9f144dff098c7c204a7d3d728684e6986cc627e43b6b171f709a839a391340d7b0bcf0cbfdc378751be2b3535ab80a3a0566f2bf36c4798889fd8561bbac91fd843b1fa62988ffff88fc8af8883f1d9cfc97b8fe9314b25da202aa3d7b242039a08463246ea98d75f9a6cf9304103fc19163fc8812b06e36ccd9b77f17744d9eac46e10c946ff8a8771b4b34d9c42f49fd02dba5d99ffb228f15146ad9079193b8df6a67e5a534d1b52e35c75c512c0f14981e030f93b87d6bb89a8d7c81a145557e38aaa2e6a03d6a372bbb0fc569ee2019f1d657e34871f90f21ef2514e345398dba9e49409632437f2bdb51be9edb5162608f89111ee5fa49dc3adeefe6c6870b44c38eba61dc4a2d03821eca8a8072a8236152d522350901fa69c3194e5033aced0cb4e47fc262e660c128885a9985417cacccfba5ea8b86c5978fddd9222de2588b8d10eb51c5ea3d7b4df1246be2c18c8a02cf133dfc39de0770b2ceaafc4ad3a5cd36c06d23191545d2b5de2f36 + (B:ℤ)^15 * (
    0x10 * block 558 13 0x20000011c43ff6aa848c5043b3eed5d7eec61bba5cecd8d8d339406f5fc886520bcdd3a7b8b8b386fe5ccd625055b4d4e85f42c9d1193f9cb2035f9188ac30d5fa329b3be5147ffffec838ca6c4899d702c34aec573f9651bf417372e182453eedcaac0adecf9c32c1df0e64c51884b3cd6a8566dfef77f9814fbcc17a5e7a3bfc0fceaf9a0b010e2d699c81fffff0eaab5e34e857adb07cab4c954e1878446b5914da8f51f9633468a5533d4ca5a3c049c58f8f0fabd3c37d6c4acfd1f3760244d944f19a7f0e46be7e4a3a6e4d7e0679e800027faf0c7fd403262af5e98ccfd7be5867835fa8639b1747453708709ae31c09ffc1851a16ec9d20294ffc88266e52bbc586dc171d514f4501ad240bea34fac9db21c2eedffffb2af8e67c6c85303a398510165089beecfce203bbb3ce4e5b7a6637c70cbeb4d8f91ba13c13a2aa994bfffd910decbc61fc1c5a133a6c3aef212aea8eb4e7c9a2e310017ffcf6ee0ccd22c596295846ab2767ba8dc9bc3a10f931197b0bfe8c4c9dcd13ed7c8653938c4316507d1b9fdb798f5947d4dd2598414a476467f1d11e363b4cba45bb02132e002275310ffa2edd4629efc84a3e4d4196aea624522a6554a72ea2b57880f3254a6cffa00c14e3b4f516eca568fd428c81c99cb5eb07016a3c3bb66b846900d55ea1480fe4f802132fd4f79960280842f7b2ac9bc4d63a9a6828720108e15004ce636fcf04c9a1bf9f29d605248cbe40caa1afe4338dad6a4723d51fa15a018f7f5f26e6b30b79e346092e1fca6788280c004fd82cb2e31964549e720a75924beb1830423b17e9f9b4df6b9e6212fac191535ff5362390a2e158c069222ebe127c2c351c96b3a8603ab79b4ddbf6bd5b468009eee3b87b8efb02d211df05e97cd86702b3b4960edba9917c743399819ea01057f6cb545e8d579f1f387cf212c1cd79635742abc90eb423d9b9eec4f7c2307fc7c4b34efa2eb3612471f9e5efbd52d5d92c7c26344261e4d53390ec3f41fa3ab4d5de9a647792113ef591a645f444e6966756dd5a16c4afa909371df4fcd9c11ea5049be142f69c119b85ef450e728d4ec31fbc262ace36411732e403a84eb74a06fcfdbc5276f2c726291641944186b1789cc29bb2b4703b0a2d64f12becc1a2f5a1e509b30eaeb5a2fbbb76ffa94e8eaddcad76e47d11fdc088fa51e0c3db2f694f93f283fa0b2a965a0dbb9f843d5838fb21dc415eedc0a5da0603635af5765380b4186a3268eb2eee53024c9601955dd97e04db + (B:ℤ)^13 * (
    0xca8 * block 521 12 0x7ffffffaa7c6eb054550db7758c96ca767330d84d04bd00b4da0e99632c58dc39812ec355a1dacadd608f66542c1c0212ba0c1ac2ee885191f4b812c937ef67a94bfffffc09dca048cea9665f321d7fcdf97809b07a762b069067912284f45b95d361946b6458e7f278b41411ed17c5401390e128ba931c58b2c156bb5c10f0b9444e00000bcfdcd2ea96ef2bb85467075c67574eaa44397a1e859b326619cb33c5591ce6751b46c0ab5061f2b7d1e1ab91fd83bc2da6290b58736f2be75ca1ce3a0497000009916df98066034bd014ae68e39ab1a013e7abc0ed5a11e33cea3f1086834e9cb51317fbd6ddb6a6bbb64aa9ad9c58b81a79acf2432ac6c5a55f8fd66653807fff8647d52e3bd257f78dc04bc2799d19fef92b03a2c9368ca2e1d15d6b795d96dc8d40d4138b17c823cbddbafd85e99ff56b3440db862b91383e9ebc7b0fb59b4000fb127cae0abd24371e3f30f22327ec03f03ad5dccc8fcb49378c01aa169e4f5f61ff4bfcc59b91a3ffbc4e4d64d8603476af3bfac93beeb4f1a5f4c329b967a001328685513afb725fd941440b8762e3b15d41026b45c91274f7a79d471b597a0b75e28778672025fd6309f83886f096eb127bfb53e1e25571e71e3ec7748ab80ff27fa3bb5885446dfefe973cefa8b8c3d7f461948bc4dd700f67c385fa3a83f7d61c13dca93bbe8027593679b92e537d1cf9c7d22efc58ba9c3de1ca650fe5afe81c163165ae5250a2bbe7e4a24d5639ba3e45560451a5621a614720043e78fd755ae6b08d10148855450f975ea665cefe2dc20037b646c46a163a9702154a12081c413e841eabef83cac874b5c0e3807fb85f627fc3d8f1293d09d00b0bcb8dcebe9d357c2e46165bc847cef47cee35d688adee689f6d5a1fb9d45a9591fee362238460acd98a0d18f511f119cf21ade2ebe18f4d08176f770228ec0167f9f87f6e198ed42f40082a3a9f364471389af9bbbae57489b3acecbd056502fd3f9a55179bcbf1863dd305e87eecf7cb88f4199365fe27e383ed902e3cf4d3d0270c7d85acafabf65487a0eb9f7e4f214133b68e2e8eb259ede2215c5cc82c1257eacd5636343a + (B:ℤ)^12 * (
    0x101c86669b0 * block 464 9 0x7fffffe6ca8f6338b7897fbcb57aef0a604be7efbcc0d235329c593fee41fac867f535db989303f46622123d73405cedeb4c4364ebcfb5073108800000e0169c6b696fc5cf18e92f458a92a17537b2be504dbf46051be58f73e2f2e4f7d806722e0f11a81ad0bdaf8fe419e57702646d34050524800005ceb240e42fd446422a3b86d1d810dacb4e9b88d7341809301c31ed09c6f463576e44c672840edc396bb9e2e8724c31de6f7d4c492a4c0c7fff75614e49d045b418f39fdee8ffcb25f1be867c9792cf2e0216ea17ffd1bbafd0ad90259fb2b912cd29f847cb65deea3cd92a1cd232dc162a80013585a368cb7d1a58336c2fe7bb789a358ab4b7a03f08e5617c4569161c481de769ee8421b54b2778490841ce86e599e828a51b46aff436708026260123390d4462f56dc386022456d286cee5e2e7ac4682c797d04d4a9e79ed8e76013f9b30efd3d8c28b937f7c09b23b8c41346d2f7773b97ee56b0a55f87fdfa61c2b065e21536b2776317c17d9add8e63257e7841cc3c9b7564b359a0a1be753da1e700a158ce04a6fd3586166b9cb3a957b995ab169f29108daf4bc5043696425f189dd979eb86d09811a0414d0a9fa54bafd6aa267d636f8b24d6224b221b32382c04028cc4dec0a297ed30fdcce1623d0cfee6b7dad04b85648d354b5e378efaff9179aa9012cb00d274d1000a772aeb86d006f1f496c3c0beda8c1c675aecd3b313765 + (B:ℤ)^9 * (
    0xe537301a4a4997cab642b62f00 * block 368 7 0x800004d63046b1649edd5515c9c30158b857324abd4054b01a17b27e9a109eee34fab0d8443d5cac362b12d967a8800088ac8e8b881c699671cd276cdbadf18885c171f39ed25cfeba48c6be4eaa04ada0674df78c505ca07ff517d47ff77a75df4e81b0bf4fcb7ce13fea9964a9cffa332af9d8573c2957ec22045c8bcc281b93bc03079b0e84a94d148032fa847ad84aed5fc37a8d4ab80c10a933cddd79fa774aabf8e6d03cd95b7225f27a16ac145c83f2a3d3b533dc7ea4316a1195f61d9bac0625af9890f670b8b23095f72ea29d16bb721a9cb2d04bc86374737d7c0cef3327ffe7a595a5a7ae47b88b186e27597c553a9dae9751d265d2e792908119b8486bc439b4eec4a0eb0c813d30087c1562327bd1445dd9a94a938a45884560d2abc4073460732d021001dfb4dd821e970018b351750e58d1ff7c70b3e15a602e15 + (B:ℤ)^7 * (
    0x4c936928f2e2e97376cef6aac1369338af66e633799a30317694000 * block 232 6 0x8000000ca9b2c51fb12e2e72c21595fc5c5d355087ffeec5381d8c6a007ffff8f983eb88aaa2b36dccc7c9cd08a656362b9eec4ee66016eeee008001bc9a9d6740f5231d7d233da9495d66a7a1f69a67eca63813d84d507fc0cfbd0209d464ce7f30261577ffee0172fec37f28b7883320730f0085796b23aa8ff9e6fa1988af6b89fbab142e105c28d4a90d6d698dfadc3b795117a2cd987096417a3643a04ce5c4ea7c5e0537813ef5f8c6ab21))))))))

private def pk14 : ℤ :=
    0xe3d0000000000 * block 548 9 0xc0371a3635fdc2b266d7d68bd14410c60b2bbb4487702f021d8b9d589490e256fc20bc6591f49d60b2739b6b54cb9753efa86068338cd7fcc2ff3712b221ed4e248fd24fe65254c184ec2a9878c864ebb7255e72e6150a24921b6a12b11189211c0246998e400096b3d368ba977c89baf7399300bfa939cf800a359d415d3eef0ed3c7b2e17958fa576a34b6b2db695be788e3fff75e101a97496d0a6605bb0563b1096dca79bce87d45e0c1407a991edc2c7363003c9f4db2feb04b849e50373529c42bf4638c1ef19013e92487e7010594a82e2eb4a76b20e4098d680cd1d6eb5979bac6ffb4aa819c9056ef10f987bb769756c4252e28b62f952bfb642972770836ed7ebc42adf4f0187e644c678539808180f1942fe0cca719fa08510964856469135919d327af35956dad5cfa072afa1342cafd18c774d35aa6b8a069fc2576f1168400e373735158cdccf544e86df8ea552740080b30c3051be62010ef2cfdcca522b9fe4cb2ab1c9d050f9d0b2e433702609f200664268b65ab3a9124eabca8d2fbe074f0adddec1352ac9d8f88b12552b2498f82bcb00080075504bbbe83f305dcd6b8d537fb14ae2cf04dbe14a77a7d4c21bac35a2a3ebf31f1695e28c32f81875d88f9e8ed451eec439d638e921439b1cca1f8d7cbc98688a80007ffeedb92e75ce5931bfb2f0f7c3ed14144c5dd19e0d332eeccf584ccfc71248dd0d9350c8999d0f3e70fc75a96c98165392a1d7f0bcde975c6ec6d4c68b5f872216000007ffffe74eadcbca3e527afcaa334ad4b0ccd9b9ad596277e5c4f6aa6ef9e403e1b4881b7c2581d878cec04f534cfcab577249cfc7d206454e5b9f397c2f4f7d6620000000 + (B:ℤ)^9 * (
    0x800 * block 595 23 0x10a5175838b708c5822177b70b862629c0d1c049f64ce959c3b889b135b8a043c5d26d245d5486c14ea54ed9ca500934cd8e64dfdd028c0640dd34354f231a1cbffe1b825eac5f8947114e009eaf654a68b65610a2a2cb09d829b0ea17b3b9aee95c988d8cc4314f58466f94578aba86c1ad6879d7a827c283372ea4b755ce5afdbfedba9b8b1cd96f97d92f52cfbc139b39178ad0b7ea28a702545ebd4c342569bf64e48ad983a001ea0381d81dbe0f2169a721747bfcbc3814058925c6cddee66820461e4356aae2ffc50a248cfad46093fc04b68c1b867923aa8914572c7831d125c61c3698cb81dfda7530882ac2b007770b707c85ccf0823bde18ee435eff9c1f7931a47b7848288ca528da3afbb676a715b3637ea42990338322b950751571b6364e354591660d47f75e932276c51159e420a7b0755e0133a2ecc5be626e5b53f70daf3c926e578c497e0bcc1099d23d11a7e1811dd3221a1f40bf1916d7b1be97e1a9f0e49c9a5f592fbcb7fb230134411d6e3369a48ef44541985d087bc03dbe04a8a7d8c2f50495bf3ea9bcd9e025451c03f2cab804b14c39e31d39794e12d7f44984fa9272a1e124f7811018c37b78da7d7fcb83303956fd1fc22135a2a617a8b8e461050012350349ac597ec8dd838b6af500ce9b90f6f43ab05460d99ad9044ffe5f7b19e0536dfaacc27760d749cb14fa7b9dae16dd223e63b26f3c70f98d2c0a19f094fd9760236611e2572bcef28531d6f7e1b4b06d5274b1a728d57937ea304a01d485947fe96f2c8dfa50b58e2a5473f8bd19b544bdef38329882ef4d9d6fd3fe3d000827d6a4279fee9819ab29c83dea18c60bbe252dd489b698329c71068f26a411937b5a080434d46a76b9ba06fd21c2a08683170cb35357094d446fa8897357f3fa279a27cdff29e833437774e13afe586720018aa8e00b3764a95cd9ca3680e97df8ea54fe7b8503aacc8427dc691a3612b71d6931c03e939294caf0412712599f67a7251854a92790b91ea6ce9957df2a3bb82acc5621ed7ffbe0124017578177aa62305aa38f805046e5c5aef07bff64e7b27e91e8f8069d636fef5f1e392a678e46a2801439360619a232c34e70d663894f8f00cea52bc43bed9a7cd37b816522815380b87009685bb6a202177e179922060b47fb3bd326cf469a960d8d22b041b3a07beebddc18e0e8109a7cfdf51ab33c26b71d9a604f187a22eb4e72a8ddddb7fb45003002fa1d226a09c377c792018c87980dd7fd2839e78ccfcae6d7c408c88e42cf2591171bbe7c65786748a1052c21901c54cc7355d3a20137dedb05699f4b248b7cad4f8dfc321f75c251c0292c763b38b2f374ee568021252e6953a36bf6601698ab97dd405dc554c428918c776fa4d79e27c931eeec4ef1b91e0dddd4dcf849ccf08177e6346a17bba407417f8c0450409cf5813dd0d26836e8eb317583924002a2f703c3be9ea3782d40c8de423ff8b86158c0cbf3c98dbd11e3c09af200ede8fa7d413d4785785d9f74fe62b3b1caad12d3632a09517ccb1da58d5867f0d15aa879aec8e956eae7200060b0517d88930829a7e16f73343fa568da2879cc78d7099550a2f52bcbe52d4190c35bfc4ad0627d8327d3cd78270bfb1baad5d00946d7b45efcaf5e5a16d855bfbb1d3aee2f7ea9e80011406655dd9bf75a3092bbfcc332393166f9b0f482437b7509c8585cc8902d6192c0a7c8afa98efdfeaf06980772dc9107ee09b39ad7a1ed57a825def5951ac512d309a04d035c8fbe00027fc37e5a23cd2c36034688cb9513a5bdc8909b66aaa4d09ab7a704b8cafb71dac4fd71cce7edaf77e9821c2f3c36e7abe94c8bcc42970011387030334aab59c42cccd2d0e02f1835400044effcba3ade9253cf44d815736822fcbeb384b3a199e1731f66cde07207eafbaecb195cc88f1b7e79cd323a7f7406751eb9c657116defb8ff4af8b4e87dbaac404ea0e11840d7e8400007233187680f29df1ace7d1ac1ce968ef2a5b0e17d6d6cc0e84cbb6ee78c0e3af9b0a910d827aaaa533787f494210d26f14d1cefc6d9c5b9e8d4f03d903dfa89b5786e369fa72700200000ed33ae218e48d909c39c9a4fbd2f7ebff84a06af5a1cfe19195a8865e671c895114d39e500be06238477d3b1efed59f3e3d4e3d3c687565af81863017feda980e7673c69b2a35a5800002050e49b7167a3d7c0bda830fc915e1d54f28873c533d8e609457838a277319408a3aaee11bfed2a57a18b20bd8a2544d619d83ac1fb22923c63f7ccf8038edb69e80aeb4ccd83fc00000418261eff144decd64aa9a2d295b9e03b1361a125deb2e2c2b4aca484a3374f89eb3ef053e2b1680c3a89d21cb6df6b31455ed695cf90d1cf300403d516a5bfdcc14909108e3c68000000 + (B:ℤ)^23 * (
    block 599 21 0x3ffffe72a2d7fd6d1fc49d827fba4f83595410c6873ee6717ae1981cf2231679de10132b0969a71590f46d23e55b002afdfb2f323c7a5132af3aab64193783124529aed4f3204c13df05cc7ffff9010d49f0b542316a531db5e431028bd76e535cba9490191036aaee9bfa88f154662d2bf190c0991cb598e7c316c73344ce0ffe1df71da352f42268c7a0993e19706b9156984887e100003850785efb250690e33d317100d1404758472025b13fabb9e5206eaa8d71f6bd519004b0d141d4c9331e958e0c025d08a3812fe412a42ef1b6fb406998283c4c70cea36811e282c9e20000fb8cfca21ae5100f6760e564a307996fc1732138528d62a170557903740d1fcbdf16d8d5d9d3f19dd5eecbe966a12dfa101ae68a3377e252d1c2ce031138aca15afe0221e0e1c0ba9bfff8dd1926c62425125b1d0a3f9dbdc51493f9404de1f68155c6b3102a14edc3690c68626d1237ceab8bf9d948e54179fef4ee5e2a81a770051c50aa9abed568e57dba89cc0b5a5d461fe7ffe0c8c97190aa43fdcf0d4630218bbc0a39e12a3106ec6ada4bfa611855ddca18f338102bb820c2c8a1811a90615531f9db788b34887a9905682df70a489e87c1df9fde316c2cc2cf599000ce20ad1ae31a1c4054a9445619e050c39589777dddae6d212ff36e9c5241d335688acc4024eabf4b329e43869831b2a9e8f42adb8be020afd68d09b23b4c339bca97996dffd74181afa0035563074254d828d22e873ff6c9458ee9c4a2a55a9f6bfaa22f67df5c2d023e95fedb3e6dc19a48eaa63c5da99d87e93606d5845292e874cc3257233555c613422dae674b64c321eafcbfeba365a4589caa652cac1b5b79185409a017807bd2bb73bff9ddf0ff4814cc2f60b582e3f205749a48d03fb1cfb6eb6dbfe5a2539f02228fb62ec0082ac3169d581054ceaaea8775e2a47fb38bb9b0beb9e47332d464ebef36dbf47150a9e5fb8cc84c306b6ec40657b4511b83a9cef38354cfcd7547220d335439eb6f3b788ab406aaeaffdc2ea96c8efe84dc3a3a2bc58b1bf91501b88653f12970d33710ce9aeed693ec4a7aee98db6b1127973a0836d60766e38eeffd99f0f88d1e0e948732d2fd32888a55545d2a8618d896e1843befa3e4b0484241120d76af83592642058ed0c8592f2485418681751b400cb60294bf5e7df7fbc6e9af436cec224d7a586ffef8ef4b3df1fcfff8fe4feecacb2671d337ad4ccf2c26ca256fc10794de7676aaa513ff92a5080793e0efe5ab18906ebdf18d982f2d53ddf506ac7a052a847635f0dd31a6b5710ea1e710f0f2be3ec72737ef58f9a31a079a49b7d3f6d7360808aa4f49d512e0ddd0b70a4c606e9d72eb99ea67b10f33fbc68c032a69bbd7ad58d7c0abc0bc86be8515a30133487bf576fdb6af5c4100a6344b86946f52978f61c65e8798b93223751ce077fa69a8d3279d250a4c5fbded4046893c4c2791c766a1ee8bcf16f5083681ee505aff9330340b7df17f1f0f838f8e0f6e21a489e1ca3764502e1a49d1a518849172de65731403708823b7449e750e65f8bc05f65409b5b7d7e7daf9880822cf7b3379c4921cd5da6834519de949c5428d33f313db788cae7fa8915b2bdd182c20239277fdd9ba8388797aa2ca6bd13e6251b77f087f8fb1edc617386761a1e24fed91509a6c0fd0382b869ded1345fe653deeddb0f188dbe579d81eff8b35c95014ef80a5b14698d536dc346bdfb3e8b6da1087b8826b0323352c971865288c8aa2fe8041e8b44a3a30b6d3cdc7c84785f9cd087ef4fd51bfde369e704133a3fd682824692a0c0b8c128b7d91ed1741bca2c42692942161a47f86f906bce0e6211137848fbc128e9dc2eb2f26c4c13403ef3832d270df79fd3f56182f4621aeb6e2d6f89eb96266076764f629433f89a466333881741314faa7de48dc66e53ccdfbcd7dd5cac48b057046e29883eb9399f15901217e5a83931831039bfd2c06ff78e4e507127a8a800004f2d9b5b8f4d806620b144503389e9322790fac9b5d99a4d345d9175b3a4b20cbd4cb29dedd592020b1d9b93c97001eb06410110a0714a2691de45bae93c96bc386a3efbd0d34d79bac004bbddef252486021b7d2fa13ed107cb4e2dda5d5addb0c16e6ddf1a5f1106b8a5ad4b48481982b3cfeeb583b3465232882a180ac855510b9e96848ff37ac70493f719d4ee77adbb335a00 + (B:ℤ)^21 * (
    block 576 14 0x7fffffd01b052bdbdc9e06780baeb57d4f67a1820c5101f4b71113542f0e1f0e70be53510db7cce1043ef1d6a0c3120c7d20944fd861763d7f9bcb43d6bd22b94eff47fb9d499020800000a1f7ffa1d301c06a6a698d144dd0a7d784fa111a8aa9c4cd9cdcc6af52d1ff1d4b3db882b9153fbb1e277f14d616a722a5b6f9a284541e3861ee2cd76d035e94f9e6ff390e8000016dcde9ea90dfd915b2ac7cb5d98a7b7fee810c8b338b549c96876e8c135fd50242d0fb52a9d67c85ad29f8daea9c27b6dd2243b8bda65b403e682a921e1b11231eb614cbac7fffef9748d3c964bbcf01fa752fc65e894742dcbd525d8324ae261dcea4a7b9def0dfb8ed447cd493ca398adce55cdd003bd8a0e3801bd4ae3dda7ebc47b05779e0454b2e1c42c480000db5a6b7818cc1e3aec67a3f34ad4853938d0e908a33bbff5a6ba5220a62ad87b54c15b43ec92f1f577426dd4fa746fa0fed942441f8f34ff99b8e24b3ea9d79a1c8ef8b3fa880012127f55c933cda0a14abf3e4fc70814726f600b2c27285ed0cf272db132b244d21c82c59662d9cfed5bd0372f97420b36c4ba3b1fac90bef2122133327e4face2832178617b07ffd45d35f652e25d094206d6d4f59224e136e8ab259a24ce6cc6d1e8fed61f545a8d246a62790a82ec2b5dd1279278b658d6880861caa9cb9ee503bed05676f43ca94f80e5fd4747ff00d1f0aa678d8aba1d8198fa58205c4f28f60826e721b91b7e3d9972269fdc6b65623caf7d5558571eca48ed0f262a7a508e192b87c59c94b35709b658d1db39049afafb93d4a8037f5258924f542c252b12d794e3b06d854fd63dc1bddc418a20b526ec843c264517b6df92573115cc827f553a9e06736037baa428a7e65f568078360453b5357d308043347455480c38a7cc1f828fc24a438db948e989b5e0ad471fa0344b99cba05a94b565dd19c0140a7f8da69c4032f8c964764c9e668c6ca9ed7018ee0eab6e89cfdd2a82fcc51500b9b78e1777cc59e85eea7748ffa4927b896bcc3f85fea763e74b0d8930ed8f011b7abe5d71c51e59fd74c572eb0906207164a3a3bea69323a39514350457e31500325367be12fb5bd8dd6255c776b0b1ad59d9415e2415ddae99afbacf6f21b3966883261323a92b50d302f7e05ce70984b851aa28f80102ea0d917c991b7d8b312c3d4ae5dffc7249ac156de87e5374707289c64a6b0ec23713610db8f3d7fcc7f554dd2cf033c39f75d60fcaee1d4e1619a1b4f8b3e7e63fdc64e15d5819637923e308dca58b83d90abdc078f327e0a773649a5fa75aa8881b9c882daad57b370a96d9d3f1a8f4d0cd954ae29b24e5dcabb75240e99098631302a85a72b6ebf2609da173645f2f6d9b69317b6a18a3646342f7209711a7e781683a7baa0069b08736af1 + (B:ℤ)^14 * (
    block 547 12 0x800000c23cfa5375dc97e6f5a3c7606b4aedede8f071c87ce56f0641769d504d6847d8588eefc79058754595eea59e203d07ba6b0f2a8ae871d8662420646707a908dddbcfffffcb7c99146ebb505330c2cb8da8541ce19063f6514f250be5987df0f2ca882221ac7a4fbaaa7ec92f7e0848d5918d9f40300b33b5cc1db7e951aea345ae1e387b4425ffffafb71c4f5908139445996b1e0a6c694ab26c07d0b57d82ac069ccac292c172910f9e72e4298940bb671439fd5d23169f9c363c65d1fabfcb104dac4ec673c4cc45ce400037edec3a97b071df9a6cde570c605019d5e70fa82bb0ce851de7e07d125907c33a19f14add1ea32e6bbbd60350a48cda3c9c1c332e3ca636f56de3da9fb1b486bdd7e8000f465b03b3f3669e506102d7b4d7dd2ca2a73af35d5b3696012fb9e9dc7afa8b62b2549f73f5413ba9d735a9a8e7a6f161320ec4e5be5e8e3a353975901d3d80687cd0ffe4133d71bcd7cef54be4a00978b111bf9d6288b3fb409093e920f76d84bccbede8cdbb6fa4d8f37214e5da58beb88be6cbec53cca363d2ec882a9a00f06c55311a32b8200361df5edd17783a09bbbc2c1a8023a4f2a9a8671753bc2d215abad8a6444d31b05c5e39d0d89c06e652dcd9bacf755509742656c6a4dd2849766d21e9d12b2f8d9efe7408b99ddba35ccb34c32ed2f1f5d9eb15bf9e8ad54bcbc9653161a3d3f1251a89c21cc7ea26cc579ac9612cc7d23a0dc66c17d4df47656be9149f1d84799e10b14eb08d647c367d1e2fbe6115882d014c6b08099ed27a044e11e8838235e19fbd6771454300e19d55ce5ca67fd0e8b18355caa92b05ee8caa4e3d7da8b4f692db42b43509b9ecf7ae8e7da8b934c4043a99c461b57cd276ba026ca2a8af9df3ccbf442876e629a41310ac56bb25b5644c72f205c6331c2879a607e08bcb9cc1b4fd060c448bd963e3fb9b1fae0b8960740426cab8a2826ed0ddbdf595ad149e09d1edbd524a88bd8e15532423af641c7b312b7c77803433c2c0dfa1c91bb6c952a24071ccf7e93796a0ecc1b69cd4c618882b98ae0c27618c4565bc817a7a5146c91382c4fc215adfa26bff898f233910fd9bfe8a0a74a6bd0d8a0671d7470369cf8ad46cd23e266cd4fc5da4f9881597064b16b3660 + (B:ℤ)^12 * (
    0x7e9 * block 509 11 0x3ffffff06408f32f5c45cb087a13d77b36f007d4dd030eb137db2a3b516b155318621e337f57d0f283787e30819867ea64ab7214d0c81f84c2f0953bac707d3e00000313054bd76291fe11d8e8cc41c37c29d24d06c74b7179ab5f24be3e00c9f9305c2507460c2a7ee732f583782280c958120c91575d9be2fef8f7129f761000006126b01491a4bcfdc791567cafb14ba89060110c5e491190d7c87d8dacebe7c855b68e7859c4a218610b0ba958d4a8ddb8cc447ac027d09eeae29fb05c7fffd2865bb7b850e704b2a9d3e19abd48e1e5037d0b2d381e48f621a89a6d206e1a36e3ac1038d144845ff0ef0871606ce9f9fa9dff594cb40414e074b534d40002003a5ae1d033785b4174329fd3b35c57efe732765e9216de74c626cd82806e1b138eb37c45525e17745f303a787bc3565872a5afc968e1ddedaaf7be496001529dd5129f6847f9cfbc5ceaf7badabc0d8eb3ea6ff6028cb56a0da45abc3203ab164cb42f7c00e0e08f99cec813f3f35f87f67399543be6c3108fd623b8ffbab96c91e1391e58ba1360ff5784ae94f90f5531faaf7593c109b290c292d7aa480412ad35816173c8f33c6786b7f18cd5755161e69e471120fd638c13d4080035f71fb3bcc1eb2bdba1b89e9ecebc75c52b4d100e255610d5192687950405c3d205a2b23c66a888091a9c387f5ab33779e56ed4ddc1260b5c91b199f73442a804ad41882f53fcfcbd010a08e8199d2ea4d1adc14c135f1abfd9d75b6241290b79522270044b0be150ba29c918c98723b64aa7199420d5702e20bab1555d81ff10f283a26d6387fbba1c001e1d270628c6680f20359b7cd36d72ff2c2b34dc0ea2244a1f3ebd97aa34f9f9c0fb86843166e61d7fd80e22ba3765998ea8c7874f1e6868fdcada7f3b4b7007880a38a68e6966a3d9f7d745e644bd89f5daf8a001e0f82c1d3d1b60290b97f4da0b035bc493f8bcdc0326ac4e90b2020794 + (B:ℤ)^11 * (
    0x3fc63eab7ae * block 448 8 0x800000c3e27aa76c904d55ccc886b53f4f612665f4ff01704e7915ed76965e6ca29b0f915308ae3cbe5b1138d468c3cef518cb781b9d09207fffe84edf6363d608fb577022cc0679a6cacb1bc89b634817e10bbbaa85bc0cdd7fa8b1a2958da03b667225c02894d22a5a8a226f10593080006191ae372e685f3e33cd9027ead3aa28991cda1e3a4267608571e62b93dc95d833e53bbec6241ced3c9e26b3b2888f7e8cf8315a0e1280093d6dd87f347a3c7505140b91c8ab8d6035da3f06cbdc4a7df003ac1f4908b050892df5fd853cb9c6bd609b638e7ccdc8217d1b3421527f9c1e5f1e9aa588e7956786ec07bdfe2f0a62787f30477279d259cee0f44b0ac5c988136e088e5edd6c30b7cf9c818b343064b1ca82d9097ed0ed3a10c9c501e25e8e131947fc3d7c8aa4da89fecaa69f3670645822c35ac043bae67a0f3a28af78353150c518cf196ecb67aac5eb9aa5372c4e84df6d298361fa1fc50c083670e71669d4824adf9ac7fbbc0cf286a7fe84a4f238b3764fa70e140c0bf9a9636183a52dfb01f6412cd2df3237046efa3d974d2a7ed1bdf30150b4ffa029fe4b2493dc2766e7242a0ee502020c3598c5ab27940f8ca7f9bc482749a03c52f0c6 + (B:ℤ)^8 * (
    0x1243ff6ee51eaa188db950eaf20 * block 359 6 0x200000a7540c35df5ec6c9d02ac50f3dc2b8c1fc078d339412b3f1d8a857e6ddf2d23740cf70f51679e1314d974001e1d5a13205896535150346472db5e5d2e5654b22f8f271fc47cbd89f1c94be3a2e8abbc1cd9017e6e373d67fd48a22e76a506c2b25b8bd5f55b9bc06223253c2426529acee72c8ad5b77d5932ec6720251c49803d1c79d2b015c041f69e3fb620e74a60aebcdc0dd0de6e25ea7d065d00496aad2091197da33cf8f2e5c182c7c60ec15e171ea22b91c23229d85f2ba5415477eaeb1997c1556a0841043c819fb1e486887b8159106f3ca47e956e61ff4c8feb71cd0ee2b60d5e10df2a278885de8bc5504fa06c66e7d57a0ddcd2562a19e47b0a30fa1027d9d7f45ebeee2f + (B:ℤ)^6 * (
    0x11045041fd15fafd36d8a897b928927e5fddfa4453e9600afde800 * block 231 6 0x20000007db244c953dcfc5ecd69735c0f5d06dae9e87061e14b3bf7dc03ffff78b5023070af13d920e255af80f89be7f09abd27c8b304572a1c0800406d7c50dbd6f8d992ac97afff9ebb57b69a41f01f0409b2e442bd8fee91f6f96b4880b36be344571918c4c496d7bc929c833205ab1f772322ce4572b275064af9a24415e989e38e25d6d509529d6ac5c7c3bdb33b0366a3ec686bbcd95670419530da423d61db95773fca4b56b36f9df6bb))))))))

private def pk15 : ℤ :=
    0xa02e400000000000 * block 534 8 0xdc643eb5a03b77480cf63901df1d8f14a7484095e5f4e93d7e21f8fe805c1bb98b084d88984f984a69aedff25bc74c82d69454e5728f7b935eed82a43b418bdefb550d7eab8009031dc92de76de85d32bf86091bf4b76c950750f9663e82ae3b4869d5d3bd996ee1607581c5480708a430a709fac8de3fa2382f5d7d051325c593a6357b6d4652b032df8df6f10aaf911b96032fdc98b25557f9370838982fe4a26ca970c6d7a67cf69164a0cc5cffec48546aae27b9028eac44e833128e44cee37eddd6137cc5501f2e759a710ebdc87bd2845682b75e20b9e48950333bdda3c0dc7e11037db282475994aacf3ccb59332efd4bb98c7f0e7a819afd5e91ede447a5348623f8c710539b008216ebf9762d93300c2d8d7ec454d1f9b3858fdab878e92d19bb2fc7b2a91c474d5a9d4a174c395622e7a82c2b11c1317739f6a858a322670db6945806f0d044b34002030db7efb27a4e2724e37e6c32e50f6af5878faea9b499bfd3ec89c01bba492fc2c2f6dcc350ea261fd94aad4f14a217de7a010774f64fb8302080c07dcbe4879c000800f3d66b3361418637ec06cb9b80727c2665e96359f3db3a1acc0d797ba4034e2a9e17ab90d2319c6678b3455d870f73323f6bde204554e34b067213897c1e1f00001fff9e021ec3eb68b98c345ae2ffe4b380a30782e2739f2a70ae85721bb5b1f8f0e111ce800e34a50d4dd13e5c3839eda1a6ead7faa4cc482588820a988b8ed6000000 + (B:ℤ)^8 * (
    0x8000 * block 588 21 0x7698e36ad368813324f4fae441bc51f9979e8fb13c1f6d918e84a9fa303a327745a0f3239dc8b4a796f67dcc01562be478ddbaadbfe365b91e739744bb0c34fd78dd26434ae4a075ab18b1b1d73c5c296f88722a3c7343c2e42b432fd5aca61a51d43255d4109172fe56721a39ad9d0e6157589f1151300fc45c6f98b1fa632b9ecceebf56860ecc8aef730870f0c398cb0bad96d2d3c949baf01030fafc828a8c28c93886c57cbe19b509459884db8a85e4576ec2d3e8a4dc87b935b732b96bf0711f02d9671484dbb4ad8e2e1edbf3ce9da34e4885c338dce5132c574dadb0ed52500b50886a8a41115828c0083475adb17ebbd4f00dd052a8ce9e4fe6679b8731d2c0a88bbab4b317fb71408c2cd3ed4e459e54c604ebba840717af5e7a0ae5cc4e370176561a1c69a8801330277c0b8e14d457ab3e9b438fd99a4ad028ef7494fbec5602ee9e483f69efe3ee01e6dcef5500c708afa9cb7f89972b9dfe90f5e64db83a761e43838e141afcee51885130a067c8214aa330c1884a0580ca44a9377f906e8b7aefb82297aabf65545f449e5f10f83e4ee73dff329dfd0bfe27f8491584f5402c41dc894ab98db7cadc2a8f1b6bf9832cb8a0bf86d484de6bafb607146e912ed239aff40f972a4fab8001bcf4cb1a7eaeb066723ac20df47cac51560bfc3675d53ac5140c4919cae0683ee80c010eda26898b4b5f751b87531fa87f088bd39a39d2d670a8f9c75a032f2e7e4cded019607235f0cfbc2717d56c2b98ff32953686d369e345e971b8e4f3daaf4969d816d6bcf2e42348281ea6629046f64a4e2b72103cf862202cfaf654e359691387b6f09b795d61ace4f820cfdd3cf6e0e0325476c1ac3373648262fa397e0b81d55fd15129ce803c5ddb4a5bc39ccb0a7a5d0d19e541e81e820bcc667b3894814805dfc1d7942cca8ef893f677a55bbad35a03f93d6c7a9570b5991d1144595c55c3a33c7df9d9d499086eec305bf95a388be771bb62761fbc1560c4172306b60e89391edd523a8585e400d7a3ae21e9772af4af42d481471a96a751e3dcc1fc4c9d6be72c019a3accb208ee22bcaef4f3c4a0e47df124907cf895c2f88e531a3294395d9875341fd6b3e93bd32058cd1bb17a200c34bde95558963bd71c2a97c2edeadfb6083d120c351742b5005d092d200c51b3445b87962cbc1ca91d0dea489701f7fc49215eca16f8323d0f08524962e6b47944dfce618faf37a800436f9b19ef8ddfac9376039b8ae5e51a0e286096bc1917ad35e6b9f4d534fb4f65ac23fbf400f003ec1aa7fd898a802ce1d2ee00917990ac6ab0741353722cb8eadedb3bb2893f450002c60c299ce6e64b384865cfbd51c90ca42d20a2b9cedcddb0847475a1213eea32032a6600efc35e8f14d923ea028229d2f155343b785d900292392642efefc07f1cc9756c600cdda0008b60b23fd291288e925f5261174e581778c99ad5579dc476db71b9787ca0004a0030d40c25c440bcedac88a72c9ca7369ba1d30179b0174e328f23448fd1b3cc5cf55fd151591a00000bd6fbd3fd952251c191f7bdf1b8398749a7a28a05526e8f11bda303f05ede312595f7d0908ec211bea809138a0a57b6119892035e4f95a4db599fade68a84cd0ff3cce00731650400009419db3a5442621831c2e24789e82492c0bf03086e23a4ad6384a009fc75fb1f116b63579f5f1ee5221ab8af78431425960dc77194883546f9a4138f07dde6618bd11769c5335d8000069ce126867a0c932b718ef9055968529a88b3da409441d4370286ba7833dbec6db1fc6577ea7b758209cbd395e6c769ceb638e49c869591f6cf200e61af9e0cb9536cd0bb74f72000006e1cbb328f0801c1c80b29c1f615c113a534c7d38d6320106f398e7192f0b465598746c619a58e24d0c62b4e73b22997fe4511da01946b879163d6ad40a618c902ed12f4856ad00000080d19cef3e3c962d0e475ad8067adfef771ad9c42953fa1c53b12e6b848921cb486364029836022d7f993b0017bf6ec3da6413147964856ccee92eda3f19b39f6e1620294a43000000085b7b8102394a6a09f2c7b911e2e069b21647ab9e1e6270397e09ae3d01ef2fbf28199f20be3aace36d0f698f0638810df579a26f1a836c56d846850e4c43d22d0200efb46248000000 + (B:ℤ)^21 * (
    block 599 20 0x800006781c80068b7aed5af047acefd44c39213d0606bbde0896ba472f85efcebf05d444ac0b2c745ea3b7125254ba1eee079ce34419ff7822cc2bd0a85d945bf1605ca4f23bc71349ae3cfffffe9f3512f161eabb6576ac2dfd445bf54b77a27c5deece185a2e55d6a69dcc5793cf7836eaffe7826c0fd0044d699116f5350198315e2631f534820e54a6861b26af31a1e28f8b9b45ffff305d3ed8a65d4c421015ed9a0ca3107d1df32de38b83b1a0d83b1a190b4597e313b036be5d41448b84674dc50352dd82abb328cad9c98cca64c6ac14d67a602b8463edb21ccc233af3ffff8c232e97c845a6fe4d249bfaf4b192527e3338f2c3ca0eb941f19e79c2d7a19f29417bbd377f24c381eb679a5dd7f4aa818bea795cacc42a5fc2c245ceaf6ecadb871c19d06d696b380016c05a4bdc190c8af10c102fc4bc600de3f3550e453bf5ef7c9972d2799e131bf270c66d72f28801528ac563bf2738d29185d0a2fe8095d9263be9711a463a5c79735f1916605a600d90001daf5b772473b295a8f7087fd5b6f8abdd49435c34fec6188a06845a322bb86073fe963f8c8da5559733c56d0e5a50bbb511c28b8b91e84a931e58511099903d866380ba8e6ef6048b1ffdddea400fc5caa4243ea3eb08a34a0241cc43dd7bf225c00103968eae97271607c49f845ec259c3239dd835151dd7d59a7cadee4d4399ba97e7c67e76c7bfd950cc4e1b78cfc66a4cc63ffb849cc1a7679cbd34ec2c10adb4d49360a7486516dc7ae3e39f164e0b0c1a1da38dd31cc1da8e93ff03c4ae17114f675641f66d71eb8332d2d0f44048e33a20bcd6ee50df5ef13190fc802a8468d553322e2f133fdb77dd8cf800809b4d3c30dadcee65d44904e8806b19e789a1f924f953c1f56ee972ee257695947c9d3dc07f5d5d51f9eb1df27dca4d19a52691d73089798721008160b8d8b34e4db4f5513b802c2fba8f168b619c163733cc1ad34a93a8ea1866731daf468dad6973cbbadc059feda1369363ddec039322ad800439797f26460b5255956e7e26f0016d41fd5ea742b30b1b6b16d55b3542401c92ae249efb5065b7bcc5a60560895b59cd3d05fb7653df001096ab79f31a38b1c393d40ac5f52095c4ca5e9d3ab7a2c82277db85f70943b49d0dff03f49951214cfe51c731eadf6d0e421775e24d85f5a992fb8c8d546e313f33a6be72626d06084d3d3c47e8277b52d0a46b0ee9a428d319dced7af029780f9e175edb2aeb638bf1b05fa2e8081e7b55b2a80cd1bad60e8c6c0e28cff0ca258d29e4651a77c1a2835d9bf5837acecc37650f6fea1f6fd84dc99386b35e072cdbf75024d01ca703d85bea2e9e7c13a457ec197d281ad35810ca7c4fa57f492e8cadafad804f51a2ffb28bf6a9beddff7a3ddd520f8725ccb0a136623134f22a29c22f53a3c4aab2c2ef6f976eb31c7e8554fb96b15fbc784147d95fcd3ab3d56cb4201f3993e2d6872973a94ecca57f988403e117a55b9600c106271f7b651b5c0835c48162b5cbab4d39988aaa33b58486878f3761640418b537069f22590c4b8eaf43ac93ee12e02044bcea40350098e06d012d8702dc0bde2945b8138319c791599b8a40e3f478f4a0cbe3a7804fab654a0d9f3203d8d3b7c31b4b36f60d28c69cdd98f9df95b8b67c6e66be4e60bec0869cdcee93d5007cda698a3b1052e48124af6353f1477f521cba581e8aff20f9f41d991144a183126d85d96a9326dc00a6a8fed0a58be1d063baa49821bcf3c6c1add788f5607d727547225bef9c54d648017621f3502d6617b169a49c04f030d08da4fa12fd7fd3122563cbb197f65290fd36c8f1df299725a4ef9d1ed0dadb87331d479d55f2fa120caf522923f05f9f51e01381567741f5f95b0002a2073329b4a6eb01945e1a600e0cc93b94bbb2c86a3cba45a799494eb112d41537e67d1e874f062880d803db23a3d23fd22b93bdfa4a3147c818ede2a83b2df2fca3d5291e2e1ede8f400040abfbf3d7f19787148ed15644332c53b55237c50895bf60dbf6c97d0bb59949ecfba73dc302314a44d39917fdd6cb14bb6cf5e798f29ec57272df114ba41745d66e1274b99ce01c77000 + (B:ℤ)^20 * (
    block 576 16 0x80000009b49a2d08eb89c9a7d9cf89780cb8fdbb87dd4c456956c421f653c803c85c546639c7d13e8b8365fd73331faf1c2bad4dd5523e4fb31c67779c5c40b9ff7fd5bcdba7ce1c7ffffff163d06ccb0f68c7207690841f14bc09384e5e0b5fc13ddfd523e581a24212a140d50ff1c2d533e9daff94e02f06624a92c9075bbb3f647755cfb1a4d87c4df2cda3d6b2ea7fffff04a1205f0837185a76d6d0fee4e21b6f4febc5a0902f8db9b51fc3b3d68f2b01169ad63bee5fe3b866652f519ce6465d54eefdf3306816898023a31e63923d069ab27976f480000240d260f1aaf73ef8c345cd86a334c26fcba6ea86953279491a614026238f72b5900e8e76f54843b3372ab8d92819e4790e6dbc750e9cffddc413044c8b55c0a1de5978ff56800012c22207e54b80a2cb976773ba16db7093ca56a68532779293ecf709da7f2a5a47d8e813fd70c43734ae7cb458bd000a91defaf89adf3b0ec98c3db9b0b7f36e1bd86bd447787fffcfaabdcad07a13505eae2fe33d733a03c86c3805adfc748b4bc6dac924638e69668189b960b8082c715a9da4275004ba1cb0523fa790280438d0ffcfb3a4d763c7369185db667ffed532a8004f4d15da08474edea89f21c30947fb012bb43550fda05746b9cf7f01aadb282efbec178d57cb45bde257673bce8a7eb748dbfe6c7626ce9ec87d85acdbc22468aa848002e7ff41bad5aef3ec0ed5c5516c5f5cd1fe758d7167218364a1683af22382cfb761935b8dad71f4637a2e2c187f3620d434d895feadd19e59add10a46bd29fb12cff9f7f5f60e8010521cb5d1f606ad85716ad34174bf686d644220df2ac35ec0f111812fbe2c651d3250a456a97a5e23e9c42d8975f6e84d7d4c9e6185d3f447208d29548498a7dfcc3ec03e727e7fdd65c0f54df25e9486963361f1ffa5d0eb9069534d75b62ab8697735e9b25542cddbef1b51ab9cd284c5191a15a03a616e22b5657712bed985a6b848ddd08d3fb20ab02e881d6d7f336c192cf99ea2f5300c4eca2c2efc56aec22ff55c22e2340b01175e02c1ad843406651ef0a540038401b35d1971ac4f61eecb1390153fa73027091fd83bd1c4f46ca8ab13d40e814626253aeb180f40c5226f7382a0df86c73f33f05bea6387c60a0c641d803769422f236b55fc20fd53590eafef792322116b7b7dbe6a5d176fc4313e00aeeb236bdf0a9041d07f89052848dd899148c781bdac8c39191af9af1f53454e986f90d59d8734215eb4cfdd39936f31cf8efefb5e9fdbe1c6f141432e07122f10e404d91f98504daefaf1f9c72827016560769bd5e3b0a803e3b81cbe0212d6f1cb32ccea2b8dcaddd0566a19c8ff59796f5a7caf22aca38d1a2b3da93ac1c7ec1b1c419b2d656eba2699aefdaa887059c3ce74c91d35af363424900facdd4ff72d8dbfe24c21444a2246615232a107b384a3f56d96dd687c2ddfe06d69dcae302d26858c4961b08a6adc026efe0fa9bcece534739fc8d9360dc42cb9e952b5ecccb1515660c39c517e4558c6f434d437d12dae2f3fb247b784db5a53ea29f1ebec17536bd8360d207f8130ce5eace2768ac3f64fc642064ff052bbcc2e2d7d4ddea40caac60d102628 + (B:ℤ)^16 * (
    block 543 14 0x1ffffffcdc92add42bb9e7a40516d9a236cab563758ba000ae51a184bf24c25b9650122a6fb75ee6b73292ee86de9d7649eee8ce16b6651d6d49f1c6cf6c26f571d6515b4000005cb25e1558f3a18734cd1885a97978e3b3b435367e280d7e250f369ce87cd53e32355962becb2b28cceffc1bff26cbe51e4fe3cac11302250419c0ac34969e4f777ffffffda0b625b2a2d212bfbf870a4ee196abda7d5e9e9150d0a142f9edd1ba167f0062d9e1d6ee0ec4166415480db653c7eae3c71360bbc14cc8218d8889f65d66f098ffffd3a53a1a3b4b726229faad035aa0fee4cde25a4a66a36e9a87723af38c0d259ca516783f7797c7abe0daf7a33035f2f7eb45dea420c9c4453a33d139a40fcaef7f420000bef5eecb0b0b15a63cfc1f9e16d58780492944e6c3ba7a6cfcf99da1a0eb9bcd2723bdf94bf51bfd15531390e907811a1ca49d6aba2a0b395f2541e483f00803af24000d846ebc36540fa6371ee8f5cbfd510d47d1a506d8a98705f58500a40d897f55f767f74db4d6674f7116e5c5ef2b987934fd6c38e442a04ddc5e94f06984f698847207ff89f352e38fd1679b4b085706ebcb27fb328150582dc161bf2df6c4afcd1fdc53d8bcc4924273af9e7bf4bc1917bdb96e64c10df7a644367847b33efcc33acd8476078ffdd15d05b5b186b28c99d080984b47df5a5d4d72791ace42f3b5a167587b4b59094dac387003f88077c2a0ae19c54d765ae002fed8ca3bfe947959fa60d1737a121d48a026bf13ec120320c9a7fbeb1151ad519dc7b336097e964c86b49cf259b0f77c5a0cb45e9ad0e3e48699c99232e6cb5c19652efc46928bf6cca484294ea0fdfd7e7ed4263fe2f930526fe47db4d432210776ffff32c0a42365ab51f391c3d7622f4273434f68bdccc1fc78c5842a36f3d416bee49bf953243e6298f524afcdcbe142dd536150fa667a313d6604eb0450fb4ba0fcf259ff3333577a763464e689c45bf6ae0f61ae96c3e9b3916329660b48e95e5bb5fc96795e757348f0485e2546174aced02a16e3c77bcae124949795e7f3124281045ed8696fa0c673d7b498d208ac653aa0f09dd32b5c454e0853ed0a341aeb44939e25244c866c42a67b40034e0b07784c56d66a8f8f3bb590c340b770f2b98887c1af6eef9b144ce2bfcac8e790dc3a237d8fdff24096e787c2b01fc2f15eb6a221c1dfaf13491258b9ce7a6347f880c2e5cabb44a41c43960aaffb0bfc40305a74c66b9b037c58ca6a571bd11361e5c784023e4c8181688e36d5b925650d3c1835e31bd853ad4ef54b4d60855a102849f8063ee58d6e2078e234212f9284b079ec8 + (B:ℤ)^14 * (
    0x7e9 * block 503 11 0x1000000184fae146a33b53b882221ed777f3ca1498ecb7983b6fb5c3c8889dca5a34fcf8c6f9002b658dbe381057445d969f61986b1432041f06939e3e3cdd9fffffea2ce32f099f8a2534f62a929a80616003de54b563dd4aade30c8a56cf74ab379532e28a9ab5b9ac81e46f468e78a28b81ebeb7790698db8819f1ec33fffff6a33683e95ed8ae1b10211892501d4d5e6ea331b3c70fd6b6405e193020a27eeb6f1e8db0da41498215b24e9a9acb4e767c37154c2006f9f397160b98000110f1589b8a9e47e92775cc212f1d48a6645bfc0cc9dd54f8050bf6cf7b417cb5adbf60756afb639dc1c813352fdc298b2c4df05b0f693b19acd8977acffffe89d665a4de9b2480e56f446009ece1b389578b954ea259a8f3a097d0ed571f590d6e539662d8bc8288a29aab0a6269e7a4e76e0073cf01145648d6c8dfffb0cac6f75b8034c574fd827020c2aae27882189fc9ace7a8729ea9d7c16e76a1be1ce94b70baccec728fd9059cf3856d7ccc5e6c66514bcaae9efd214840022568a41119e2b968f0c33db920985dc9b3350ccb04bbe04248c2231213fa68d5f115700415d034fe3c729e3a55f3db272fa1017f6bd48c77f2f4b4df0c7fd054e8834f264b081e1ecb19d1909e6fcf1e30ac7fb7b3c7f8f35784bec8d255907beab8f347a3e1d6e271cfb91c9cda445afbe0193ca9914482e35ea5d901b653f4af65c671953875e07c51c5f60dac66503f7a2d93e5bae3296dc26dd6fcdd7f04fc5ce7bf13ebc631500a7190bfd7a616f72e3ada64cf8ba7081c023c9ce72e1480c3ea29136e7b2da3bf0b279483732af53b9bfdfb5900038a5bb4c4a3c0576483831cc90ff836954bf5a6f745e4089b0a11bd257b75ea9547b04c5ee73c52faf067d7ea82e2841d1e3f03758fddb00cbe3fac086040d321f5325153e104a9c832dad5ca32f74812f8e5758c6d41cd4e49ca63aa1a0ea4165 + (B:ℤ)^11 * (
    0x2bd84b15e47a * block 438 8 0x8000000249100037293eefd3ec1772e1326426f784dafedffd3d4a190d21a7012fa5f412bcab6930e330c55bf11362cfbebfb89bc9a90200002b8e1aa144aa5e9610dcdace19f3e428238a3ecf5d9b1dbe29cec90ce9fdac3bb7b1fc35cdc3d9635c6573ea57d6e376e13ce2d107fffae4c84de8a3a45bc12a3b6db750215afb5f44aa0b30083fbdc99a0318e5db30d415337f84a3b8be5c463efb09bd3cc5bc1804a1ef1fff12d1fa223a99ab3fd32293469337ca470f230093dfb3efff348393867cc524579379b09de64e62837282a9c24f18241e54c77adc6c803a703de84d36b5792d671bcfd47bea188158c9aa2b252a992be9aa620c91a79457dbe95e333b34d32f22ab46c4b38b8ea2047b540582010ec96b2f737ec442f61b991b6aba0118361209832963f82e84c24ded15f013a16534d7306b6c7592eab16154ed8103db53dcf8537386ace96dde4eacd0b156bfb612cbe9eb17d67111f98a4566ffde5be14ac138cecfec2280f10c20d72853eb3a6ec68212ac6b09d9f59504f1ba5b9dbd2a391f6489a1e36129d3dd11b6851dc316d2148d7e9603ec81be48c315a663f9d1ab28b59290fa4b23e493587e9ff2e5a76e + (B:ℤ)^8 * (
    0xc8ebf9c3d8514f0e16f67a18660 * block 349 6 0x200002289b52c3649af9c5d02ff576cdabf6ab9ef3b6f2140b0bb24fd5648d5b2058653e890064f9396c3f68fffe1430f298f75fbff6ee6a6b5c332b8f72d4ffd1611ef7de866af8937d69a0a54afd3d7f8a88e6005863480046dd45b1beb8d1d2ce19451c793e2aa5bd41b67ef01b71627fd466dffbc95d405a3e6097c52bca2d81ea4015efc8a27a43ea2f545c1dcc168b2f65f676adc911bcfe1c8125c6c6ec84d651029163f2ab8fa1138e23b209a53a0322124db447147fef3e3558204dff2c5b505f09806b8ca70dcc98af8296df90097fda5a03dc9d41646689a1878fc4e85283b894cbfc9c4068df54a318adc37db41754095763430baa79a2be5da7768c79a90df0 + (B:ℤ)^6 * (
    0x1765ee5abbfe391c2b69e7d09e97c96dc3d1381df360e40f1d1f000 * block 217 6 0x1ffffff3bffb5d22da8a3f1caeae319255c0cff77f5436c45022d010000345f92cbd0f8a79cc7c0791c9c99209223d625505f843431407ff9db20b621be652176b175345cb3b62033b974028014d9afa1124066ebf87481670819637015e338dc0a40e9eb18364fac431cf5fd1c314e3b0e2d16abd20c4d4efce252a1770e4522cd9005c81e27bc1ed7a7ef9fc659b7f2c42113d6771ab95f6139d258069d9d643ada5))))))))

private def pk16 : ℤ :=
    0x2009400000000000 * block 530 7 0x23d5ca89ee94fee0bedde5a124f747ac7c1cbdd9fda2af215d55d84e039dcaccc8468a093ddd25467fdbb4687f9850dbffef201f515bd44f6d14638efaa07139e64231e23939e928086b21fea09feb712d30324fa88e91a771dcd6d2a4c51dde3dc55942b06f65d57e037d06f938b1006e4c4b7c853eeb197aef9dd44154075ec081463a35ad743b63abc2c91ce0e251c8dbec0efc36128dd046e4f8fe14bd2c20e5fc2a410b27fa9dd2bf95fd9b22971a7f57f7429b51c027f13b37fc3f54c1a0eb58e7cd57608342a715f815f24c2cd7c503c0c24a0509f00684ef34248c33594c7ff3c38ad60135fb35a7f5b97b3148c8ddc6e84544594531ea3b6fe53f3b27e527a13256544db020701d997783f41f77523d84b5d27d536340995a647c2f80c1281e13e8f221ccc9712ec0bc681f84c0fbe8875de7653e0230f00f854342f1e6fd1ae65db0c07818000804e2ff15287bf986d4a90fd4f0575c81ffe4d1334792630d90c34441fd3e5cd5f072bf7edc9f95dd1aa1fbe879e5791d90bfaf18991eb3e6dd04810e57ef55d3c001ffd9a009781e1431f00b53b223aa04170404f4cd1bd8e817415ad40a463870eaa9b39b16177b05c190bbd91e67073debc8433925451a789b03420c40dd2d10200000 + (B:ℤ)^7 * (
    0x8000 * block 583 20 0x7779f5bf61d460e5c833ab8eaafa512a0b7b9b0578882451940d1ce317e30ef017e6f86338ce7c2c07c1116e8e455d24b8498a430cca2f8d33dbae50e5ec360ecb6ceb3fee18d4c5b9445701b92eb313a77e01a04ff67b0387e203f6d6404f5e375fe326a2c4bc93513b23b0193333d1d9b8f0274db6267122cb5b56092796bb69557c0b0c3599b1a60e457375293b5e7d824f556c3c25b2aa08722e16fc2766b99545c969ab6950fc28af7ee254880fc26e4e2b3ca35fafd41e26e56177e02ebb46fb30640103d78f5d8dbb57cee7b26feae1d82c557a54dcdb2a97034bb3cb8d53528752601c12cf49f4267553cbe6c02e87f1096d948007eb8715ae03dd1fd242f71b07b015a7547cca34e315b8b772df38a1b7645142f8d397791b4a386b9ebf7925f80e88c3c1f8635077c0a5202fe98c6da689b8927a4befd9a42f7f777d8053531e6537d32ea9abfc7a70e1738ccc5d6c363a0ed63ca5c0eeae9cd99e7b81a50e9e046e81b535d0c6172a3ebdf4b6cacd28e8284424557c0d5f8387220c1df6c780a1784d54a9f10b80c7cc7781aeece09d86e62a555e8c99701c3cc141bf5193ef6a622a62221194de667f938a5c6210002c8fa85042f1eda7fc34f96a915705baa3ef7e0931e4896a06cb33b4d53ef5be20d7640113106278aa78bf6b3eb9c5da4fdf1e97964fa1c7406b8baab0d2aa506533a9f2f9a49de5701eee992cada10e928485d711118470d6a5960950189244e3eba441a2beecee2f39242c5a8a530a3f9001dc4b6c5d3f6fddde84bb2bc75c8a3389fd2c7f882853e1057ca23bcbf4560033cc553cbceae73ffd333aaa8065ea668512fdcb1ce6f338d6ffb479e681c340a4c776655e7c4d115c8c8ba195793c85f7e33c1fe0e0b4a95eacd38a92cf6f421e04dcd2d0cab74281728a7aa1c16ff85f421df75af0a0dc730d25bbd4d5ae8952352c95963adde5bbdf3ccd6f70b6d55d69d5eaf4cec434608e9b89cce72fceead698c1de4ce2ade0db9cca21f14862920383e06dc83bceffa8b9c88502c9e1bbd17c74d8eebbf7051d2b614dea9a4bc204f550152bec82abbf1065cd77bca6396b257cec2ec6fcb13a976851cb856899d303a251457171a03003279e1ec8c5de915af2342c97538c0fafac6283723bf72c1dba9c6c4b56cd55421f5fcce547c8a4f3b4e54285a926a53c426e08183d24d3c225e9623ffdabce54f410532f3a177880023b6c6b4b5993f1a71b968f74bee26292c7ccd493528d0f3ff62d0182d2ef81f40ec2d4607afffb48eaea3cfc13334f54589c494f425a819132f528baedb85b6debb19d789d5f39000f391f5d6e62dadc272679573da7e86143fec777cff2ad355851aed35ed96b34112faf7a4ce55ead106b1e7879054113b68544fbf333b55422f171cfd6f607d58c8070313ae72ae0002f3b01d49940615a5bdade6894d42a927070918dc720878a28a7c3d43012482efbd78fcb6d57ee5bcbc76c62fbad80baff87448d7ed44008d16d660db32dbc7a6f0e291069938900004a65638b68a282476e220f78c6a51bca64ca60dea0adebe8cc76aa1d831e8f2b04ef18a75bf24aa097e01addbee997895a43a7d57f5ac202d1696ed6992c55e58642318638c4c20000673af01b542c984690e0475f767b9a14af04b69b926268a30ec9fceedca85abf1cdd4ff933a41b161d8a5568913e241a2227b65f22916fda899bc9435229e73b2d0429795265d00000e1df6dca067963f841f173db953e1468c3052f779e727ba90aebe45497186e20fef0c0a83c385b7e7292f5543796a3e01007380b01d6c873e3f829e55dafa5a372ec98258b3900000212aa88e4a16e0033ae90cc2baeba88c50fa780f5db3285ef7eab23212d744304e8e7c08447864815e98ea6c7dcdee187a5498182d5706739565812d6113972a35f3f1728d20800000428ca00faf518a811ab084d071eca3e25ae664cd064bed3d6cfbd80d16522b85c64361aabfcf2f53b202f86f3733e1fdf1ef82ae9bcc5293f4c7d6cbef74527f4deee57c146a000000 + (B:ℤ)^20 * (
    block 596 18 0x7fff9ff119343a7cc5521e56176c2a57fae798e6a7d5332a324f4bf640704210fb2917df8a5c575019b57e98d347c52bc3cd8ff935caadd2c5e545a7e0d2cf6db12ec4e570e0caf2255ba8000281c07b51cff58b00a3506db71a9a9e0b7cc020a793e4e6e6a9cafedd2dab8af725a9782958a900b55edf9e5bf2507d405a24654e7687b6412481b1bc30070e4d7dfe41e097c41c3b80027d5a6cefaa22c85fc66dba25ef412aaa0d50228dbeaba9708218b6a8923b28b26bcfa425b4593dffc5b5fb75ede7ddda66597ced7f74a090b3d9323e94d0d0656853b804f8f665cc280001d99029af4eaab4e821d900374b93d7ec4828dc380396c3cf2563c7d40cb082b3f47b58b18834ce59be2fd3a69b51068f52614bbc79b547a0b03d614488d8634f8037690820f7b55e7ff1ecd4e31702991f7d67acbf8b7b3aa0b1d10e7645dfefa7b07f38ff77b22c106ff94fca60cbb0749cc7ff6abc7ab31349e83259a7f7ce44afc40259f63d4e9b57c0f89a2983d8f26c67ff920b6f12a07e7f9c5cd6ba0fedfdb5be4eaba58c8ba927160a3c1e39b935a3c95a4a1dda866bb4a4eaf9737337fe943219fd6344edada74f5e4a3d01ffb423201c2b06ee4046484b9080425298d13fc669a74fbecfe71419b6520589883193d522ec18929e3a1e8eb256a43311bbfbc3e61d353c24044c138bb6aa54ebace541a62dee1466789061c1743b364dbe30d966f4810803e0a9de61444f2e7c1962864f4af2e39f3bbcffc37f6c29e5c203bff987060bbcf7214e5f37c7e663c5521a7b427a2c4bc84fb5bf7a11f2e90b46c1d9ee6cc3107366bd47a332679a407f0374053771495402397dece3637b7ca4d62b57c1c1ed02a9be2e5a5804a52fe5d07f2338b0f1c70063fd3aa39d83e10bf4b4dde6311c2e5fed22d13ad898c802942824c8094b80981387e96517dcb6316fecbf63942c7ccf446f209fc8ea1000e55c9ce583e3debd27e3d47ac97b4e8629607af6ecf540ebb0849b7a5b56c8001e7f1b3b583a941f240598f1037409e0c6b719d082e6971dfc732b219c81f5f20d84c13f76790087d4cb08398706d3b40a54bd981478e4b9eb4c3dd552ffa3e1af4e16b77eca62f3f3b0d1b69238a826e07607922947e5200172479c2c1e0860a1a7f5796fd257fa166914daec40d6609c589d14df2f855850854ec1fbd33a38c8da2cf66c4baa4c12efa3e1ed37a9aaf5edb90e62aba156a2bd86f416e33dcd1eeaea59df641640c079f087f4a2eda59b8d536ea7338c591f8ff5f9be7574879266319a061308059723cb59f144d0ffd12077afc067beb97f75d722045e912338aca5e429927be47a0fa128244f6ce298400806c7d454c98be3a04e090a2b779366b63558853b98e2f0de6c5897d45626787472a54cba9cb0e2e651d0ceebbef5376fa69f3a7c1bca3171c38f140db197d0bab410612cf689341e01cb0086ff3770652011078e800a107eb0984a1668b0066f9f2b54977a3b468c36c2fe06a03925838d4b81a727c63da16b70818a3ba89c2bcde9207c668819654560410a98c6cd53b8f0a60cc00affc4e5756ee05e2207e9fdd0a4d3405e03c6f0b2425649940467783bf8d3f58a514a9ed59a60d527063ad38248abdf015acccce0cdd42f786d2fbc26470ad7e030a3de82d1c72250700083938fe0dce04dda9e993e798f7c211f85dcd1b419bc2666388412f71c93149ae0715bd2aa70beed138366e28afc30a0aad0cc95c5e66f7fae8053b577848468ebc1048a923992305980025545548398c1e16ed0d8d9a285938e49163aeb6fff7305781f01b15c4680eed1d35841e2fc33c3365c2e215b483504034f8bfde579c00d2d860f98f50c3dc212fd8b17714cf49c1eb000 + (B:ℤ)^18 * (
    block 577 18 0x200000003a6ad5c9881c9bb92ea76329c27d54a7de2d5e7e100218dc8df49c84781456a6bcce9ac5820b467836bbfbfbcef0fb18264628facc238e7581965f032497f4627d45c7ab0fffffff4b6f44636a41f55a85433742ec3d9eed840279a93ce36d9585f276b16d3355f4da3432279eefcb7133b26a047415fdae5e348be7e03721e1edbc423413e2b344bd8612f147fffffebcc6d84fc714aca8768e96bb6ddcf95475014c5f9d4d4871767c5c489c2580c9e325a6d0a60868c29e723a2a11a13a42d6f4af59d60d9fef6ae444624f2301c9d0d12468e400000560c05b92df69b2dcb09cc8b4e844b29754f0513cd1bedcfbd99b9d7ddd097565ecb9763a901ec779bceb259f170efeed2c37292f5126a84a63a12fa9226e52244abdafc7c200000625b85bdcf8f20e05ba87b0aa3cc91c4fea59de60f015019277582eec124ab3b9358af3a1dbd6d242bb752857bb7a05574671cb6223ec47a4a118047a581f26490eec0c3430ffffe6cf5e3d86dc65d8126dfae8bf2ba775acda0dd2105f58120e078652daf77fa04a18fc20937826cacc2fdc58232d1e981934741ba752502563e131f26027708e6ea6a964d3667fffe47211ea3280b75dfc92510d56de964e98e975a6688ef038b738e0adfcae45d7a8f93d7e9a1f78c4228a363134666d09cc979f3bf6ec43f144c19c786ade56158eea54f551c540005a768e88ed7c124bbd42ca705252dca6a6b299efe292aea87f0c193bd66620dbf49482dd29b6ad359965e7fa773785ed67600f7a47d3bd74ed0b699c4b83b9e411a1711048fbe0006e07b102a039dfcad541487cd802a464a4c73e56bee9c076464d93351b9b8832133c7ac4a0cd1519829e6f422229e351256702d281d083361e8eee85532a5cc9a4621e167cd20ffef743b213b5d23a0cc48d7b21ec53ddf38cc17219fe313858c0381181b4d26a7a7ae8bdb1bff839878bb557f31af7188be852817f5665d1af8e6c07700192dd20d43c30cb29a9c7fe835d9beb656750139729a0438b8ca2830e2f80d722438cb5d01a2300d0f69810b06761dbbb50369e8b861ce19b14ee3f7cb8bf4b44dae5edce62b44b65e2756acdee5e0292a954028607ea8fa6513ac46c3ee8d682541a2e8e5386d6a72a4cb96179b00c1467fb79557e32f208cbddf13b8914a73f9865e14a36ad8854a4a7d50cf53dbd3645366539ff6ee7fb8cae046ab304c11eeeeb8172ac68b83003b3a443751d0e97ff92d6f25842269d294b867e7a6d150b1220a682a48f7f6208d4a9e1286ebb1d356d692468effbe355ec388c96696120f44cfad5ab4e560b8fc11405326bd6cb2763f586c5ab7f947307fda404d04cd149c85d5b89a052da879ef272b0f4ab01e84de48a25e3f3613ab1fcd7184b39ab7fd3bfb6ffbe81fc23c074b46e41e0a35a62cc0f704208687951f479b70bef1d8667be6742b9f5bdea654754dbbdaff24ae39b1f9a855e93d77143cb82662142b9c72fba6d34cf81a4080584708a532a3ef848c25a26ad8677829cdefc9498b6bd4066a3e514aa28478d1ae6e54509fb233679f2d399709186aac99035aed6eedcca25982aa5ca608d730eaf1cbb3691b7d248079a8021533d54790125be993394210efb539229bac0dbfb3419c66e00449ecd17c62d2377f446efc95ff5de182a4dcddcb2c178383b6a176cea7f872fd68f99a4a520862866a4ad61d67962a5bd3f84518b2835cbd6c16fd3a0e30b88dde367577d2bc6ee476df88beb0ed3989064e65c5c7f419c106534373a8e6bc6f18d745023a7a5f228a44de230821e6e0279219fe511d84f4ea88 + (B:ℤ)^18 * (
    block 543 17 0x40000000104385d13c05b5e92f2c5a4fb175b0942f8ded79cd893a6d5c8796d89f0a6e4c341065ab524a8fd9b1f0c418bd8049547cd55e0b2934569df226eac013bc38b57fffffff314838bf6a79f0fe302f971eb7679e38731fb42d319b968814022d8119e93e2f851f89c699db329ce8b322ae2d3b8a6c846bcbe8974839e54fedeb9d56487938fffffff9770d31a446c1519ac6a89c05c5135f5e12765bd416e0e3b75d6e8c375d8f4a577133ce16603d53e66ece6fe12b2fc208e91e2fcf9cf73e541d89692fdb408c420000009ebefd2c8eee34b309770b481a6d73766ddd0d5a53c84724be0d77309788ddcbf38164584638148d133a7661b7df5872ab572f7dee5c2b88014f4de5fc01620714000000b409fae3461a49620a42937e2e85c4ca8f52dff9ae1c155f378cfd3cc3060082a35f567389314674d26b0f9b86c9f08ebbfc10b3c93896705397458ab75d036cb7ffffb306dde80ac552ed0e781b8508ba240126457ec415e8478cd0d192b0b25261900785d7b49c27f9ba260c7dabad90cfa8251950d7b43c4fc4fa396a3b1137ba4f88500000d1a72299c734f9eed5ccfc7d50fee4fcf6bdd25c921d06144fa6c5159c5c583fc8440fcc54a6c35969a43f5db683560978b5885f5f4becc10e3ed8b867b7b78cbaa0001aca88802a54a05c53ef62a1d8fc2cabecb00af7c70866a8e4cf9d0ece26517bd0c9fdc2e6268742eb92bb7d0483d339b3da434fdd9ca0e5acfba953ea004ad5e7e53fff5e0eb4c3a05b60e51a656ddf38a58f4deba1abec2bcf1f0ca6cac97b25eec6cfd8db96d5e9e5b688de4a8eea9fab810e554cd290276e569005795a38bcf57a00b96e7ff92b99b7b1936acc67905c12968bb32eb5b78f8adcf9da7ac618ec078d3cfd0ecc47a46bef5b0d85224054360e6e86db82cc418a6d7fe989f511e02dd0961d5debe0410043990ada08cd34a591ef5d91962c409e1653c7e7e7c920152e6f649a766b8d74792428823be2f8c07ce3e4f83d51c2bb8fb9582d8b581b0ec3b93f4462bf50cdef39e20133388d0dedf0803c103e290bdb461ce6be0f553bf42954525c15df4ea6426920e9a7e6fc68d1a489d75d40e212c5e0b200fbfa91de7ae13d7bcd9e4d15638ac7665ae3ecd67ddc8bffccf08abbd8b2172bf62db6051fdc135ee9b5f3e88bf07183499c359d9f6a362cae0004d0b542f0fe5f9726e478a87693cfdc89c4629e0c38356b77b1b567e76599d0e012c91dcae25c0c745b8caf449d480c048bc2c70b430572377683ea14a53fd61677b52261b96291bda02d2d13aee2ed908137270455777871a07a65872e3f937f0b69ab8ab565f48c3ceb7adcf8e77521594daff0e8dd51ae23e1a1a8aca67457199d046270a62db104ce695a503d5992031f4389a16b3275509fc632d16df1cc7edc19e4cff1b2bb3cdce552b3776678550f21f54fa02d88b9b8f95076228654ec6d0d663595a7bc6776f7613b46dbcea360bbe60cb5c4c59cc5ed9822150936906234af01901ab96851775479f6de6cefafcbc95cd7daa7a2ce06b15003154ca7e7681c80fce2334db2e3d3d739df1f3c8af7a5e8b9d66d676169a9a4f3759e8b39b1115523290b36da + (B:ℤ)^17 * (
    0x17bb * block 492 10 0x800002b7583e9ba3f32233096d2fee58ca7fb562ec553300c60e5dd92a2f5d9c79639edfa1179eaabea13f03bde2bfa26de24cd6f1cb52d1608dcbc92168000033b40b6b92d495308911e869ec4871af17461d717e674940506125aa9e7fa1a297fffc3a5f8719b4251629673052e918da7e9a56e0d0d831dbfa327fff7232a873d61f583aa79a9221230d11f711a12a48276386780f0e40c36e2137ea60dfe0b44f98fb4ff968acb8af7d9aa5bbbbcbbf0bc6d86886f67798000f73f74d7c7a56104ac5b667b9d6e016f69968b638e78403399985649b0f4d3bd0ab4dba92322a436135f5ea1d05bc0958ba6a835c2466bd0bd564a080115c540300cb632d7b37564cef344ca73c75442072e91cbb5bf13d4e10db5d518d7c8a167ab04b7810f34c194d79bbbc34ab39befede68ac0d673c8847fb40c9c709b755fd9a7bcc4576bd5cdff55cbb39169d41977510a12cea9ab6b17a3c08dc9c7717e16eac6594e7640afb8ffec508d0a16b4dd95f8a82667f4ffe91582fd716c6cb20b9adc06d1504094ce0a8acd16d8bcbea6d9e954cf00e428629511f9ed7c3ebb869e40bdd3215cff02414677db27ea754592ed8855f2fcdc59afccf7b2ddbce548443c8d2529ddb5ea04d364c349005514275e9b0de74c877b5897bdf1b94d5e34f4a66298d7b11d355372ed52a82759a50a4975a91dd5d1756624cc862cb7a60d29fad6ea65a8978bf70c53ce325db8bd88265352e0b4f029e12f35dfb68eafdfd954ec929028f56314ec951590d15647c33a0cbeeb6b17860f0545e31f0ea0e5f639b293a065c6d9d09d52cdff7849526d56eb3baf98e882fdb09495ae224bcbac5247294d45057740650 + (B:ℤ)^10 * (
    0x8388e141ad6e * block 433 8 0x7fffff80b93072387d0444a8ee052f67d2823898d8491a92e5219393e5df5210a26b3699899c5459e7beedc062dee7fccc10365e85384000047cbd99394423972d3d2f56dd7ead192623881d947003f7ba44583a4a3969ca04d212345864e6206b0eda1be98a388f2ef775f4200005cf6a3f1582f66dd544451ea402a11f2a5a91b953d6a3f96475add7d5c2eedfcff5e1be7c45bf35c36e89d9eeb1a4ce93d287ab0fff5a039c96216623ee79f4c3803cf52e37325709fd24fdadd2c181065ffcdf59d2933d6dbdf5856ca18648636cae5396867a9a8f3088010333c274636ba8eb0bbf6d6d10935821b745f4e1bdeb2855d939a7053b66adcc717f56ce2114b3b09d1962583f8d1946d9d3cf5d340d2382644cca652127f38d8260e175a4ef23c8a3fb1a23b176ae06c2c1bbfca50554d35d23c650faaba624d05fd1233cf59c94b16771d0c169d275721acdcf990c09cdfdaefb31b5d99fe931bbf9bfc4b315961c373337e634a0027337a6fa2f553870beb1531168b467d39667ae1f013fe6c54700349d0821840168ae9e62c328ac7e402141e35e77790357eebf6d57b84937c177a18467c5e135d4fcf9b73f263e + (B:ℤ)^8 * (
    0x25ac3ed4b88f3ed2a44e36e49320 * block 343 6 0x2000094bc9cad0545c0008f3265d1d49fae560efba5dffcfaf94c73751a892348de37d35c6216d3ab061cc3ffe7997a704a5d0bd3ecc77bfd4d77910ca418fac99d4cc42ac9683708752ac357b6feb574b33256d2878800c082b82eef190dd59347ca3fb52e7e3483946a4a9bb33b133fae009258bd6862c7fa5f4efc1924e8ce500b591091b347602081ed0ce08e4123ee686af87b1537f97270982f21decc4cf0c8b2a5291cfbefd006cf2114730d0f7e6aeaa76a8dec11bf66b374f33c959908706ad9446d4dd680a6a08b1dfd8822a2c9a0f8534d997f5e377c9d5ace51d635ab57686cda079495f64316a0f85e5b423fd51542e2c7aa2ddb88cec31afa1076 + (B:ℤ)^6 * (
    0x8c63962067f556a9047b6ee3b78eb89296e750b3b445585aaeba000 * block 212 6 0x7fffffc65dc04714fb2ed25885e4e512bb53c14fcf5e28ccad18080001d45ae62956afc1e51ea62e2526ff0bd60d1d73e4b001fcc07ff98973805a06abc062ba7e223764dd7489b810fa2cd05eabfbc80c8c00b2d509e344f426d7bd7cec479aedbb5b1ea3770888856c72a36804037184365a0eb8a09f5f5184ba457798f88408082e119d065f57c0ca1f52d55458c3cdadf195db37c50c7217775ad4bec5))))))))

private def pk17 : ℤ :=
    0x556e0000000000 * block 538 9 0xdb46f64e830c07ed49ff43f2b0ed2c70953d1e63afa38e650c41ecf7a67e31676c8e22d2c4d04f13ecb93f595368ff10855990b0e1f00ff31ddc64917f6a7bc966e615552821827d7fe5c3ca13868899c682ac7d1266a31bd415e47ec2093c73fb88d0fdf6a04ba77f98b78cca1c1a126f2f52137c193b6a066d734dcc5bd12200197ef40b81a04d1d0f42ce92c4396b75ddcd2c8bf86ba9b3725307fc65715f82039e48e6614e77da0b953c65854201a595f082f956bce31323337912698984bf6d6a5a2197c7bc64088cb6e0f18e69e6704ef29b73c11d4f853de3ac5017a4a90f100678953d9406039b409f414e9f667bd1985f8dcb76d6f40d58a224a8d6499cddc60450a452ad518c06020a4eb033fb28ae4ccb042ab941f67001e50a1d9b8d56f0391da31a7683142706f34b53c594bd94d30f51f8457d5df67ab7d7a88ae8540345418437fde89c9b437190007f81bde0be90f4d39cd7b29179380cd0e2d45c338da83671de42ad8920751c0fa0cf42492b48b2f7498983d6807226feaf69f87dcd3558fae1daeb5f3486193641c8001fe9fec39fd6056525bbff5aac17d8bcfcd4c2c5b456b91f31bc9e6ff97273b30c8465a952afad942c2736f49c0138a35f6d42d970d90f1653fa3b406aefe530e1c00007ff85c9645fe308c77038bb19e839e0a6c4a47f660d4d59a8a4ca8c64310d2778dc8b34ed68a6eb0986a617fd95fa788443fea23af1ad417176e4fe8cd83ab0bb20000200027573776fe6cb7b2a1650afb79ff8d2e924a96a85f118bcff4eb9c2ea9f8d46e49db376d6e581f892bd2cc6c6080d3de469c95a8348ce027bb645d6604d8c000000 + (B:ℤ)^9 * (
    0x2000 * block 584 22 0x7de1daa5985eab30ec1bfebe80a30e749e65f4dc01ebd3851a1181aba9f5dce4fcc35cf97375cf028395cb81380bc8a1f552462e2764d8e8d30566b2ca77e37d1fef75ffbb1c96f8ec7ddc8c38a78357c4d8e7de4e8e512970e436586c53607f242b5fafdb85dbd572c78c588fb33e6b7098b5efa0a742d2eed49bffb27441c21a13c4eff123aa06f87f82c40e3dda1f014f849cd8f296757f47b34f1c794f18c8f04373fdd5a910c3e063a4262c23c9f84ed396dac1735bbbab7d1a092421b0ebe33d2beb782e7ebb66ab2797ffa097a1e5fb6238ebe2d5b97db6870556347d0c6beeab16a011679089d1be23c5256b2529338c6d0d4cad1ec68a89bfcf187542efd0239a2ea805641df735df516c46e46ff5033ec1f0967c9487caa2cf2a7e1d86b3cc786f76d5f35d063c0b3781a5e4acf930a04a244af50fed35458b7159abdf81d0ab8fc5636fb5aab1b500da300431297556e8ee331380fbbc64933de7028ed85434a6d0fc8591a360786f59246f334231b1ec86aba154a319a54b3adb1e5e9be685163a9b139c8352202d389eaafd52139bc4b20a1326ad56ed7c017f9bb741067501caa82e97923a789cd31ea3c504930b508937d1bfe6a8ce61567163681ca842591a4e58038ded2c5278acc21a25c1b01c5bc63409394ef75c971d2b2b9ed45022e7f4d262e3c5d72818f8bba99be523838a7b68ce966c12c4409eaf7c38338fd6f15dab6c2f531bbd96b8085ad5970a80dd15091f256bc750f1aac107563c0523c22bb04190b82338e1d4e00021691db48d20c56c34f72385046e78fd6f450c1b080077d0315be09dde261824fce486c8497756d699063c87d14c7130538aa4e156f3f41993b0397ccb395f08fa486c0d408a3dd01a774cd0485b1448353955365d23439355e366f1448ac05136711ca6f846db170a0c778bd7bb21524197fc0097e274f7187eda4c3ea60c1abe1f827392a4aa957e17cfcb6ab9ee4976cdd45c7faa85d849f5cad8a8d86d5ea6d61f97fbf18f8083d31a20828598ba8fe11c4f0860bbe64d05882d1733e02dca612f7c7b95fe10b29ed18cfe860f35967f59dd0363d6fb044f3c91df114183927e743e9314b343ebeaf0d7c029a51500bda56f550d1f926666f52be9f2a6c663d36672350e9a20253cfc4cf7b9aa5429d0f8da78341e4e6dfdd22f425807470c02132cb97d41b400a8c4cce4be3b5e7f493c5207a8cd482a008623989020aec835f1c62b66a842d0c1fea2458885e31bb84703982b8f531643b8c16f87d2896d4e7785a7cf0806a8d9177bfd260219d0289a5d9c134045e9a3d1896be73ca4cfe4003bbf85cdb6fdbc1f6e4ae4dcc1de16f32ede7e39d4ff82ccb0205992c6c6d5543e3268340ef90d20fa89c385d68070157a4fdbf9fa26777c9f1d184a108f184924543f24b6bc3ea80069bed116d80939403f111f08d1084b2f8dc591587f3e27ab00b6815f5404fb4ec375df883580052b70ee3cb85ecf12109cc96f87c04b9efcbe78ace5b287b89a5f333199bed85fa000b8a0fcf94d0b3564769dd3cb5bdcb0abcf22ed8bee0a2f8c29e88d9ce937bef6f6a0df46bca1f40d20c6267eedf5bd575187348e80c3d86d52440cc35796ef303cb04a3ec15c670000a2490ff2a9119e55dffdfcd945ef7fe04aceb61d8c8f434d62251a10f86a56c012d2a3bdec759c8126fad474c22ef6f49353af297099456a593ee3a3d15427c1362f642234fc9880006315cf27a0b16de73fb1d99786050b919947a3528173565269a5967f5827617c1851706350d7710cf2fc808adb233b6bb07bf39cd380e8bdba82c6dd042af188e7800a73629388000062568df41902cbe0e3905bdb52f1c484d45316803f912e9c1bf9704bf031da0ba1c252d69a906df42b8d01a996f0e546dac918eec02461af444ec6b5ee892fd1cab10fa1969a80000084ce394c4224e07f55a7cb20881110d29d06fe02d62b26bc50314b115b0daea4806d086b77ae27ce94847972fc02253f11f397810a4eccd847fa7fdbd8ff004023e1896074daa000008e0d7a432dde8ae660d2ad47626089c68a19a96e6638140b05622d3f1570cdb346f856af3c402ae7a8e0411b11a285b537193dc4878c81c239ee40a65e92b826fe84a7dca922800000830a20a2c972d75d091675401315b5925071eff4df71c3fdc55983afa4991da9e296331ac56ba2e539da35860280a47e78964fed2c20fd28fc1f24dc69f870f35e518bfe64c4000000 + (B:ℤ)^22 * (
    block 590 15 0x20001c83d0b302d0e4afeb15fd24afd803f94c05c80438322841eae566e9623251f3e6db3e94cb6a5d40be78c3e04b7edc5032b4483a12d6528c09766dde9ba1280f54dfadd1cd122eb980000483edabc935c584eaba21ab0140e5d3c58d4023d4b523e25570fd3dfc5a499856babe039b9826b732db4c052f1083a4c749e8b68173ac07f480e1fa797a11425bb982bbaea814c1fff2c340776c15fb09a1ef6910f738bdca0512565f2dbe9f0a1f693983426b5ea3846b847426a92a1e8d3a9fe12e62f131354292ee3c178423a62b603d142fefdc2f8dac9a4fc18050e7ffda43aa638120b62ee38458042f3f6d1d71f7e6315d92d04fcd2a7bc9feed7de6cbc61b7b404280c1beb87395427d79625044e4ede11976204621deef67eb6e17e77a2032c824a2fba0052d091546d3b01b2ced2ccc65ef9ebabfa16f2173033c4ff1a7d6b9ebe1201b56339202adf855c6f4e03c396582c9edb6f704aae338e73f4c31b0b828827b861a0b5999794682e6d8801d0756cb8a6a6e97fcdbb673865ac3640e727e89069ae5496cffcd189e12ff858241ab5382c7a3a890a92c7c81e0055f9b5b3cc3dfced2de4bd6b900b1570792febd38fb08c4d60d61fe5bcb130d8b3d811caa915b82bc5808d93ee2c8282fded3501cc3bff4f98bb634761cadc11c760a88ce6f10f4f1b4f47c5453b8bbf7d25316d01bc1ce07106cda90d6150e9b448b4907f1634fadfbd21c7611911ae59a35e9c84ac01e3066606d5bb39afb93c26b4d17174f9a7d7516f3b8dc0da144134f0960be50c3a31eb2a9c1adaf98792c489a60b12cffe932a2ed33062064faf6135d8730d3ac2d0a0f256e8d328b669e4dad4dd8a475a618308fb6f7d0334b3654303a610678c81d7e4f06b685d704ac986ec46299f8c6dd2aec139adea19d1d74d4097445308586baefdcad31547fe3697fcaacfaf7f102a4488db88ccd1d5dfadda5b0d6d1642f8c7c7aaf26604324d78b3c07223f2d9ebd45d88d8600c601a496098fe19de03bc81a9373c9840681f0adee51b6c2dafe64d34df19ff8d3127699f7211bbdb80cd7343ca81bc37ca90f02670d3a1ce3d80be9efaf9295a8da8ef772df74588ff5c02a6d6fbf97d5e509c0e627b34e1a8a94066082a44b23d42a075416f84b1540f4fc44bae071a0e8153bb98fc513b99cdac8b8d4449be12f5a3bd381fdb29f38d5b9b1f3fc952edf357304c230bd25802078324309b6acfb33f5a02003e262388037df9642655f07d3f5fa1c187c84cf7887e6ad769dac196c3d242af2887dd957292aa746f840f96078a7f7f286d68fb80cb6b7bb43b5a8038835cac34c26f9db4f893900df431ea94f2179c5e6ad6e0ec74c9c375b565c2826adabad05967203a3aa4282975b4fadaf78c0ff193f4471179250abd665ae639a10a883bd50642445d1e9660a973900bb676465f002ca847d1ab1fb07f55b376ea1a5f819a8dfb1653e164fee4af8b9c2dac950f945b53166208dff6cc4b0da7015aa2e0e8f84c97dee87683319f0598eeed88eda6e99c4a3100d67e31f000 + (B:ℤ)^15 * (
    block 571 16 0x80000011b914e9c90863c939dbe26fd908c65481ace154724ebd6b1d0e2ff9993f0b7e352f6e84a619bcbf44b40c34d14943806290038be7b8d89b6e6e1229bf128ec367c8ef184ffffff5013fa5a55c59b117975b786543df3660bb5164d7d145f903e130cf54b01fa5d1a2597791b49dad4ff3093afc91dafb9f86080ec532ecb2586a052216c34a9e50a907cc41fffffb34f138befc665285fe551a4c8e89fba0ccf75539abdd8bffe0f10d90bae1c0691a6a291b2bf0fdb7a69ec36052a0ca565a43a28b37ef62b335542f26cddf2d5d913cc6e5400003dac405ba15a86d6cd2ed2af4356a4887a42c809af2c3d88200ce7788973cb148127542b0fe19b7e6bc52c0234460b6ed2c7729dd9ba34ecb47c547aaae9f16a16c7200ef48000142ca67f876e59715b4ac4dd3e035b03208f1679ca7d5af2e024d412b7a7a330f65edd232213cd2d8f2dc69502121d3c279323839d062f9fe6171bf345666dfafbd3bf95394ffff00e93cf762c4430959e656c10aedd966ee18529c99638c80954bba132d285e05dca5a07087553ede24d5228d6a6f0dd3fc5f5c564916ba3dc58ff97194223b548c9d8210c59fffaeeb75eebecacc433baad9bda145c8acdda35b2f47fdf434abdbedf89f513185b0d2981636746eb40cc14d28e969c1e24112ce494f706e567e46750b7a544cd0c05c6f85552c00347bef93d59c40b05c4f4abbfa627f7977fa9af12742d4925a31c8353b9bd71f595648c3669337ac796fa30a716cfc4d0fb98655d9923c0b505ba0c4654687e4aec31b786798801296c5dd7273c3afc11482434608e32496026ff2283eab8ff21e3066d227e6b980f5d0fa7110b2c34099fd42233d0e5ed032df640689c72b5119814392bb38517837538d4035aff73489105f1047cde9b095d6b0d91861140750eb9965ba55d8f067cee3107d34200c0ebe5c663f2877c98cbfda3fd420fcd6e57479f5141a983f9840db8877135178ca4a4a33f1fc3b13407fa97467d9c9146b3cd4a6864613e070b74f969b3200b32bdea5d5dde3593494b84d4759fc2871c224f4d36068fcec76be0e4579ba6edfb59f20d978b584ca65315fbf41327d2e56346feff40e1c1e9d2a92106ed65d724d6394d0cfd7e0a1b663c07ff34b2b4c839f216ef134150b7d2eb86135945055715fd3dbc1ae2b15a493dd5cebdadebfa161b868ab08afcec770acf168ff3502aec545572a9f0e7e51ea56f39ad3b76890ef728ada5a1de1e2730bd3a8ffd288b79e960442b34152186d6763ef9f405ea54782b5935af8692dc218df709eeae5383be3c6659f74cbcd7b46fbfc1d7a1bdef5996922753b077ebb62fb7d86c125c6e3151e6b1843ddeb5f4661f70b2540385b5a1182661039cbae15dded7734f5642b858a5684eb25223d40d616e8f9c0f8dbc00122c8d51f208c37d1f984a8f74e5432b97b4df3d2a215f16b861b5b67585bdc1b38657ef53eddc925e95d88af273faf322c9b3fac362e4404cd538b9ab9e7c543f74fb66accc0ffecf9f382ee5bce52cc502532d6e2e18860b09c0fd357aba321bb1082779f20f6c4334f06d3ca281a266e5095355a77c5abb8e04e8a64 + (B:ℤ)^16 * (
    0x2 * block 541 14 0x2000000215a5206be2d9eba0811b822390fe227473fbb5aafb411664c252946bbbf2ab0017d5fe9b39e81a5e449f68d5120e8c00377b3c276bebf6c734fa8e85544478caffffffd192fe430ca4dee033f22e5ac22dea8678ad9a25f569b73efc079781ce4e9bdbf005a2fc6f438683453db52ebb3415380911445a8b71f9a11f624556a9d93bd537fffff408722763ba5502fcf513b3a43d37643d365ad7c064e176afab5eb86cb485dd4c27a00b61f3173adcb7efcec4657c7aca345c1620f25c129dc2c629ed784c6151400001d696ddb144be156ca598cbf83ca09ccad5db5aec15ebcdbe881076f6e6fc576dbda888cfa8f6969be32e2682338bcb904e95934be4005d0c4f7097c6fd8551b3ea00002de3c17331ab6875b54233b32d840cf57b061b4c82d17a7c267a6821acb5eadbe11f904220621363b81f71a5bcdf8e24b679e2405bce159d7828510e6f3b2209202ffff356089ed6ca4e35479350326ac9bc04f2896e822e3c17117428b9eba4debc428ed2cc11506665202a26721b406b1f6460065e1f7d7ac45190a265383faee2918a5c7fffb812474f0ee13f92c3dabb4bd643f367b5bdb090f8b200a197b91db2043a77be90baa2b51db1d703e81150bccf69019911d219c7ec53776dffbecf5514431040100c004013cfe055c3f2d73553d20efefc7ab58180d475b7d10cd549f22061f08761f5e71ed17ab250f3744f078a87fce45c779366c9f2f2750424b575f18fa55f0e3a51711ffe1215f51750962b5ff1e1663065fa63f1346df7c221ff9fcc26b7488662d84afc2ef8155a6cc477e0d2f6d7f66a8d44f3d80f8053a44e643aeb09959621a85a10bf54ff1d816a24342c4dada1cf8bcef9b2546c4a1da3379ef8dd8e08f72a644d854b51e3a6ea5de19337b0a516839f36707c8aa247e0780b8d77c3d6e40ca2a7c61c7a30dfe814b0fd397f790de8dd574d31a8915122fb84704cdf010dfa15cc321c1a28ad09780aec8391fde4da7b31f1a8ea2c13f7cba2518be844fbea08ffeedabe6c4c6bf56c4041614e4c4c44d2f104f2f55291f9ee5657bf154290ba39894d1f22bf545fe4791941397dde2048da2fc8aada1dd76716b9375182bf559559cc685b3833c3e126466b83f987273e7bcd580e14eb69af8e2c38510a14b8caf0e8ece8b63420f0ef335faeac28cc5f855a37daec30274207f7a82d06fc1dd7924085da4640eea209e7337faa6ce4f6381cf046c1672940e73f11fc2789b305f565e5e1b3c1f661bfe0151a6798ea69269d4f166c9dc4e9f722ec7802748bb02d3a7a75720bf05d8e73983e499ae075068aefb8 + (B:ℤ)^14 * (
    0x87 * block 502 8 0x7fff9fa9f0a33d43451f30eac70c434ac7dd090ab08c6c22ab457bea460c9b20537b373e960b78f1cec36a86caf0b983c8f7c4a7eaec8c4ca42ff73f0626ca0005f31054b2420e6d8855ef983601b634f6975d6900fa09e9682a35ee58d3cddbc76a2997eb41655a1cd7545d422feeb7d9e9c6ad682f31ca9241ec563927fff40fd8912eb17c182a27e3571a90a70a83cb0f1a75f2c7ec5bb8a5d0cd1e57371ab7c16a6d118c4e68b15a3913829c6af1c2db9d715ab7369ff58631871feef48e608e569de7e15b71e70af7a429e4f39d60b2b358a8fc6c823923be18c7e63331f47d8db7e192d16479712a1f856dbb6c3a6c1f143344e1db6a5c1a8249715e34fb83344ea9fa43cb0f2ab78310d15ce08ce502f8206d28315161c72aa76468df3244f40b40f321ff33654d2a1f2dbce23c239ed11f4001bf3ade12ef59215c748054fb1eb736ccae0f4e84d0fbf3ac25cd04444825133aec0a0627a3f2090c9ed3567acaafc91961298fcfac1d4c289456dd3ed21b36da5ac0514d25d1a685e41cbe13ee94c62e0d60e97804f2762be4331e9b49210ab061cd7b8381a61a0495835ee30df06024c88e3a9b417a9502a903de9d8e7ebd54fbc77f97ffa86a8845a8e95cba5c36ab8707cfb1c063c9f1f3a3ed11a38cc1a016704771ba6084c07845b05c46eadbebbbce7447c7bb2b88a51b4b54f17880 + (B:ℤ)^8 * (
    0x14db5b * block 468 7 0x7ffe623ab4f09ec31a19fd7ac41b301020828a968d832109ac333704d022a9c307153227d6fc0b2acf2bcfccdeaf9749450a4ddeaf2266df64fa8800710b9c41472a3408ef2c5c08fb6601e871c20659fa391111f7c8d833ad4bc8aa57acf975bf519fc6aa5e452dc83d1dc6192cf0bb9eee49d5be8049ee726665c5ff2267b391b01bd1eb41d3e719c3b6c28e7716e172d4a63b6c21830431d5aa3ba874acc3d28114d785d11516e4ced881d0df3fa7de918382edb939876a666d166d8c74c07f20456fceb6d40377affc1cf46c60e06f90bfb6edd68597ce83694ffc8859062960b63f749212cdbccb784d4e6f0611525cf1d31b04e52f4fc70729706c5e68eb8d957c63320d8f0f76f0dc72d1304d23bff6e11fa31602223b16808cabf1a63b100fb28e05548deb6afa533eb065018fd34b4813635a6d7ba3109917dfc7c57bbbff1f26afe1f237a4a72af27e5a0a48693e6b3c9d4958b97e98bfc55e7383d41efc7cdc37864603810e3e6db9394f5ca67519c7742354b17cd5ae228a6bab6a20eb861acf0c300281d9ff1ef6fad4e8e2ea83eab2581dd74 + (B:ℤ)^7 * (
    0x8388e141ad6e * block 422 7 0x1ffffb0d8f287d80594be5f69c5502817aa636a86ce8f5e3a37ce4f630e0b01de3f9d2b2539c8f2726f325a3c07119eea175646f208000c904fccf69ae862eba197267b57fea849bf72a1f0e3a7bf91051d5e7a93614bd001d248e06d92cc619645f801f39d21b90ff420023191bf7403a794fb7bd00d1c2c7fa22c203a8d2ae32bdb44b27b701fc3562a43c15bf96277bf821b8911472ff97213031477247f6af36ed3b4c8a90a9734fbc9d673dc9f1f801225adac1ebee93cff15973ed3db34e940ef3da83984ba7004d57592df4dcaef6ed1fab89011605d74238f4ecc1b009e7c8a99d67fb75dba0f621820c4037bb76bc5c1739243df5a30287e865e2868a34e956d2d96740bd3be4ab7076f8435374e4f7832c6f436f3cc1137b1609d25a51610bc3a6805d7a763c970ab16b73ba68b830dab0334ed390ff31406f93f36f8d832ab4dbc31e6a0f80fa65f320887e2911e63f967491a9ff993cfc71242b3e4a11808db8186ba4e0dc30f9eb2bba711 + (B:ℤ)^7 * (
    0x1243ff6ee51eaa188db950eaf20 * block 341 6 0x200019d99750de53d978e92893e1f821795eef5cb001bb37b6b1b9df89359f0e981b400074d4d1db8cf758fff4f00bf840fa05218b5ca56014107de1795ee276cc3b5cec74103739f5080815a04e118be01cf25f16c800154e7a23e8ae56b2d9b63582ddb5995a329fd82c780ed8ada2510bf2bd7f53ec659a8493f546bdba6e4093684971933c2aad1185fb5e6748259c91a2bf2ff997cf0bb2e6ff92ee7c962198fbbb2eba89aad075722aa08530465971ce82e2b74a549dcd4cc46521872cbb9213b8f2e9e54e0f434ac69a4c74e9b1cfd41e4c24e7aabf31b11855c85e5cf2914d54f08a8e3bd7e1d63c43a09a6768ff945c16e3b763f5451d159b50039e + (B:ℤ)^6 * (
    0x2208a083fa2bf5fa6db1512f725124fcbfbbf488a7d2c015fbd000 * block 210 6 0x7ffffef9bf7748ff64a084025af0bcc63e5eaa0a622dbfcb616020002038be278c3a92f996aaa76b7bd8d10419c0169a1a14ea4c07fe4c4dad7d3a2138d482c69b8764e2dedcdb6287440d659760f20c5de630a14d11bb70c99219cc5b27f26f26b9110b383bf74f0c51c60f160e8fff3e7e36b6e5c3705b5c36dcfe3f96e12552c3683f3c95e0c5584055d631394cce54b32805d8cc81d32e60a6eb077)))))))))

private def pk18 : ℤ :=
    ((B:ℤ)+3) * ((B:ℤ)+3) * (
    0xaadc0000000000 * block 529 9 0xd76bbc0b14d0d94b9085b7b2f5365e7fb49bb20d44067ce721adfd17f013d567e624bd77def35531dfadcd7b2c4008a2feca194d501d6065af3a3e25580ef7cf1825340c507bc2e9f460aff538791ff05c50f861687f044a271580ecc91478d5cdb5f3b57ba07e229d100963624e91d71d5d7ad87b747dc2f3e96107e98f45600a3216e8b87e732c8a69fb2a4f8f03d6895eb355cec705fe8a89797b223c82a07c565793bf79488c97ea59362867389566c7e8ad2ab1077d631c3875774506d1bbc01cbdc0b222a38fd5e1d930109258cd8b3cb4730218d3b254ee7f8c53d22c2bf8459d6a9362c1f79a6649e4594f9ebaae4827c4e8a4f61659e72ba5c9c4c5b0baa857b4f8b4a0109b4af4ecb23a8fcfeed17ad3e7d6698283901ea182d69ec68f00fd5b200e720be4243576f6cf028be13e763f3488c4bd9ecfe07291ade2bfbdb982d3f979cb99c007fcde2c8cca6fb0386234c40dfbf946c42f4e8282f6b366aee068bca7d25b8a24ce0857d3212a455c43b59d483f607a70bab614b1fa5edb15b4902c093d0eaac08003fc7e065e2b4f58853ba0d0823fc5f321174a09210e676eb169b63db005b002b886e307926b63bbfb1744960dfd46a18b68a1da14ccd943f1b3b3b521a020ff7a0001ffc47535a173a4147373a3a513be49c3d5072650cc5284217d8682a04fcb1b28a1f1a5be4fc5f413c66d22fc2d9905446f8e7f611e519b72757bb087d7327ad00001000298ae685ec16dd161e42b9ed00cd71ae6323ba372505731d14fde473cc19bb69b3f3d09959f76302f78faa82ef183777b63c6e8f49568d3a81d97df6757800000 + (B:ℤ)^9 * (
    0x30000 * block 571 18 0x23194cfb39d6cb6771a1ccc2413c6a49229d6ba9dd8f267b279767947c09620beaf9491ce3656ccddfa2410b1c5bc972e1a3b8baf4092d2bddec5f03064d8fbab78c4308b939d06bc13922eff4ed929c56a519c70539970e9beaee85432e97dba3aaf1a937272f1c268e7fe9aaee177006133965cb993c95c09b8f317a4200109eec6947093d2adc2b164808b17143658cc485985b0d10ea05be8e758fdceda48aa38af0f86ef3dc22f8ae5f9780bf9792ce5371147d60d376fe57c07b09bdb2971d79d8a43b868135a7b162a98be315c01412407e1c5175ca2e6fe2daafb708ca967c4ea288784beb77d849422005f4b5b26814857ab060e00a94d97b1c1d77242fe91fb67f61d2454131e1b8026203106c50b1fa42eb90de1323b711a2bad7dc69a499f8fb49f06953e531765672922216bc9f16b1ed450a625e74a809f0a1b99ade8a7debcd89f93a79799e1aa3e6576d9561e8addb26b5c4c0a7387db08c75af52d4a4387bc9a910e905a6582375a7283fda829957d65dace082a68fffa268ab46d4d9617073fcd6c065d69739f0fe08f60f8e43efb3c6507e6fd8a2f786be90916fd88c564d6c68451703a1d3f7ed5fd39d7f27243b60d715cc37296a0df777494718c8f7edeb2ad2dd54f7cf2a132fb0dcc55e29df26bd6ee2a46971b4b22bf236063b05a12c8a40796178efc1cd6335c11f81f16b0a5bb912edb48c7979fae540223bdc827329dfcb261716590f47cea69b0b35e5ab95735b8fb4bee1c7adda5c6ff1b271e2d9a3f2135cbb3729f349f296739eacc77a30366f868381f1582bdb43cb79115c69f6a2f7f45f85301a25fe9b79b36d05cd795d19ec3668f70bb7692fc6bd2c6dde045374407ba0eda0be6ec8ac602e6972110974993aa2216403b7a795c3a467e102bcf6cf221cfdb26fc33dcbccf4307a5c5aabfd24a7745a0fc8ce8a7ee6d771ab2b959d204dbeadc39826246d99c369a8b0533a92a55922fe32cc0d423493001f6e510dd9a8e9fe128cd088561b754c386229ffe8742cf370c51f4900b55f0988bb4aa675289b147450f954d20436d2c39fb72eb348222ce49c445aca63d9130922480c0325000f14d18515da1531b8c2b3df291ad1383f2ef692495d5223820dde445b04c2111f6072e6b2600f9cab522dcf82218d161a056de0ef8f63f9825888d2bea19da3ec09ef952459200343a8c54bfc5169681ef909654766cb4c0d41798811e10c7586c3902a099d51470eb601e19d1b1fa95c58fceae3d2692d96b740c373c47475a74354d0b39e1ef0c5fdf98eb9e8004bdc3770a1d2d1f927824a346ffc263b63af409ec860ee492afc71f90eca037690919cd475d73b2b77a203c1d0e67db204070cd0754b93c65761011d1db9a34a9e5548442c18000512a2fcdced357d6ca4a04f7ce112881c5f00cfe3f8e15280f360d66bd449590fe381393bdcf246d26ed80ed0c79d31eadc9450be6529327154c1df7dd7cc2d521eb8e6505c0000cce274aba144bbcf42b939938801916a88dd66ce9b220dfb2c77ed5905e89bce205b11f0a608d5ff6311eab4d5ef86bcbd61783d77b2c937eae329e90254834b7896602883000023d1bec98f04d25bb390e4090bd8ea1df61309b3b8d8ac95c7710eee698f4ea451dbb58fb03ec9cf7db1bf00b385caacbd1ec2f2f4af3e27496a957f363683ce641dfdc4e380000472ffbbbfdf75ad5b228ad1926fcb1c5e2276bbf11371f543d003c74a123fb33fd8135e4d2c8bb5a458649a0127379ca0bababa364753a3a7628feb51d9dc87a5120f0c1f000000 + (B:ℤ)^18 * (
    0xc * block 581 15 0x3fff7c098811a8530ef6c51ea28a01451b0698c3ad0b4b73da5f25fa4b695a1f8cbe00fb021c0ec023df9e87a20c7b69df04ed2bff9b93bd43ce3227ab53cade42b5f752645dbf006dffffcdf8a84830d808d51111ab0a0a4cc1b0628ecb61650d16c9c241e9eaf8d9c46fd4c43b40703e2ff3bebb8d7558f6044f436891812f8452797b44261789ecf37b4cef7b811b7df000eb5679f6d2aa3a8553b4694b83c45a997c312f2a3b408df6fddbdfbbd586f63ebcc488a84be6567d5d256190d22c1a0b6493dff60572f9cf2bf4f08ed25d2caf2d8731a395aaa78003ac2cbbd651adeb7ba3dee906f54b319d8e6954585b2d96cd83c0700c8cda8b44052e2b071e2e9f5661685139ac0dfef41994de1a71e4865489fa9295fd4fcd726c9d9368db7df3fe9d758b670fc4fb2802564b5fd77136b94b20e4a5d161542221b034f9ebda1b3aa2404c6ab620cf7d07cf195a3336e55f099c9af3a067095c55cc4d0c4dbd3a5ee58399b6a9e62a1ff638e24190203fb23dafdfa1f373b57bc9b2bca9f637ea74696f0b4f9952b9e6fcb41dd35d2a83f310ffd0a8a1b02d4e0a2b85592c07abea27191e15358dc9ef7d61bfd5410e422101bca335026df192e4339e149abeceb46cf8e1baa4c3a14e1cced5d7dfd04651e3d6672b69bbf6a38e2444e38ba9ec7ed7a197b4fdc037c48341e506252e94c8cb475605ede874bc08111893583a18dab5c659c4c0123292971aa5d6f6e7cbab205a0fd5c732f8aa59b7c17a5a7d55dee583b8ed0d0489c85d234cc5fbeb5f479b6b536067c86ca45066b4cdaa85152e503e35b22ba431b20e414242ea77b2bc9d5ccb92bca4c796132e205b3dc49bd8cd1f2f543b77710836d63c95c0d28fa3a4e1468c8f93da4e1fd51c788527ac5a76627ea2ef457b99f201e9867aef0aca75240ae9b9e52e25286d24fc134db96fe918c72cba73e5ee29c4357d18a80e641e2be8dab3fbff087a592506a048dceeafed686e0d062a7eca99cfbf78960da64cd011802416d0621bc45024712a0c33da401cdd4cfbd5072f645eb0430c48ed0407caaad6a9b409be13d24a985c1e4ce9bf8b8bb095a7398d384f9a76f5bc82529b7b78031bcf37ec5900971b2da59ac55fc1257ccf46b9e38f711cd4adbc2d38b4c2a6a0156e7382ad5987ff299f54573fe717e80ad244a83f430f83071aac4f2a74de0660a49496eb04c72635be68df0d2002fc2e3947d9b5e0a1bf8a2634deaaf271109b342c7882498baf71d02d39738520e66323dfe34b06ad269c25bb5ab7f66827912803c4f8cc4ac9c7d53b619880aadb88fe80811a33000d1dc2f3b14317d665b22bbca2367c716485d194e5af243bef9046e204f33b504102bfd71e1f4ccb94e431cb1a13f66bf52b44ca89bd2f32f0cce5387d3f6be9205d830606fa4570018d8adf1f63e5840e31f116159a9066cba8877a0109c60ac983d73404a2387df2e2fc6e788a9a442199dffefd046e6441d4caf977510d048532b243ffb6ac2fe310df5e16548641000 + (B:ℤ)^15 * (
    0x3 * block 565 15 0x400000c552926d2ed9d96d238322deae9bce95145b7d434fc82dca15cc255022ce648a3af256775b6933740bad50930a1b7388b62d67082acf749017fceb4590adb893cc93954200000996d0d4cd22796285e218def0427e627150ab9d86caaa83bee09ac64e0ccd8d83f4ff65f7f7cbc10262892d185e93dab5ab56b2d3497285541e86782286b374f17658a06ffffd1a13e12c5c0bdf758688ef7d2a6942e7f1bedc6ae77ebf4d6471e7e0a4c7da41b78e52effcf309a5726605e9e162acea922e36d8afbe57a2d67b69fd1102804c0081324c7fffddc4d4ef8b316e6bd2dfd35ca4adbe7fdd9fb38f681cc819b465925e14d3978dfdaeca1c1df31d141245ef0a46683f2774e8886a9d6738ac2b738fcb3f3411cae33486f8e40008fea5b9e2728d23e6e326e0987d01506776567599b307b6aeedad9b4ce0bbf5bf04fc4d04b181e648fcfcb245fda98542351c773b0ee64023db683e7c0744c60093fff66aa0007a0a7695ed7d629dd622eaaaf4c50f43ced7410e6f3d01d1803e7883cf4501d6e7ae8caadb643f6fd6dc3f23f2d89af16bf8dcc60dc3e2a45103f01bfd7ba48dce59a16f8affe8952582e24e3edacd49afc88b8196ffec21639d8ef1fecfafa1905c2833ed8d22e877010224351993d923623d3efefa2a51f007e2d728f64e36f7439725bdb76dcfd32ee0e7fe6518744d6541d6977d47d45e70f6e3c0b6452403d55e7ba2519ca6ce0b3bb04c9e2683c2bdf3fa6bb01cdf7aef1fa8a0814a7d4182cd26d097e7a6ffe566413a0446fce29740336d2120d6c4606b8f47e680d5f25b61005f1a36f49bf9e8ded63c49760b3cf76e38c1e71343f18bed9d0acd4e28a7bd22c929a17750fbe671d2bc0c55c3b702410c01a37c2204e5efc0f88737dac6ad1db5fd35342b3fe7cf7ff8206adf1cc5fc99b7596840c46e390fde759f6826214f85266ff270287eb994a96432b2aecce639cb51a569ab9a9c0b96c5afa1927c573cef317cfd37d33b3520006db29ec63e11c9149602845a1eae9588e3ed688c7004d96d2316a9b03da5aac7d3d3a655cd1b177f700da62979a813706b1e2874d5f25072b557393ce45fd19f45e71afef38c5c6a78737cde0bb259cd208d6f4c6b85592bc733895a5e2dd16042e6778ae356bea4b67b9db848a4461dae87999c42b09531b29bff6032648a5dce2cb0bb74c73b26ef813bb4a2aa31f052db3f7675c482f1a42b63917921bb607d7ec7682770f3870e6cb64cfe2953b0371903bb297a44eb940a44fa2d90db69918991c3bfbe71e16e938e4a4bad89c9d814357325b60d039a95146d098d6642b7dd9b4895f8528bb3b8e30beb1409157f746db054ff971b816edce71ed2186304bf895f850aa3112f13e27ab550f5423bb6d165618c4dac09cc0789d627331cf37a54ed8baecfba7193ba6d3f1d9856345c64a78cde9d350b9eef3537b0fc699c9d5a7ec3c9d6e77646b420ebdb4a7054a + (B:ℤ)^15 * (
    0x6 * block 539 15 0xfffffffd0c28d441f945c7f57195f4e3a70032e1ac18998e0e86a7659d65560cdd7946ed8c9cbe02a20ed1c9bf73efef15e6b3c1c39069d4d3c0e4b9dc758b01bceb8e600000014e2aa9cd2d14305ac2f46467622969748a6a2704b3468e6356186ab46d34f7be5f75dd3c1d6c36ca22fd0e0f254817b717fc4a19b4d62bd2857b9091fd2a7784000000ae37ad74d50aa3407f6fff8b9347898ddffdd1c7c27f426defc206c19a892088964c7cd8022a91d4ea0cf10a6fe99565b466891174c1cc74c252f647ec3c33647fffff6079b15776c7b45ea94ca8278c31348786ca1a322ea5bc2f1f3643a977cb9317ce0ad611a11fa0ae12348cb4be148642240793642429687d5c548160e2e21e624ffffffa6dd49e6963906f0317857f9aefbb22089b4359d2eb1dbc0071b0a853e2a57c2637f2c4625bb13b69579e77c12955c0277cf29097baf51c3eb9b15635660f9d5600002f65765f17efa9fa5440774e4a72cdf676caf9ddf173658b41ad3607e944af3763a2fbe1640e205c55fde4275bb829c7e1799fc164ca2f9c86e1c630eb430943933ffff03b530085796d48c18258fb7faf49b745e9f246f3a7bf628844b2dcd563ebe5cad02a485c11d986ef2600b3c1b4d5b8663a051886ce40e86bf22efe4da75cf027e7fff9627a7332b167a1fef2d3c77acac48b94c482175995eea65bf6261fcc66c171b91ee2a75abf4d0335be00ee67465f7266d184fe04979460ac7e63a787139ff1ce210008845b09535f32216391988e132957edf70e161363c8a1ef008d58f3e24c7cf38ba042465743427efefcac1aa25202476b91a9a0cb2de3c01ade35e695a34521398e5ffe3abb44055397861f67567fa9349b1adcd522edef9e20c71f040f779355ff6c2f0970e4cfe9a6c587adab22e671a8edf7698fbc4d558050deb9be060ea08df0563fc3fd23819aafa7a30d6a750fb2c041885e79ca9ce9c855ba18e8dd04620bbbdbd7ff82a336a85315049f40dbefd39c847821d7428a8c9e4c2115d2777644642f754ca352819987f0d002c2ddee1294f7c063e4b4a6f9d37faa30f4e415fbb9132611ff6c68b4e0202f247f1b80c78576d67d47200a79f3850b37c940e2aa5a2d12e07086fc45d710bfc0c9958bf95253f1eda406d7a3394d70b32b43f9955c683f6d5a9afd2421bdc4cff0f3067e98c97e44d3290167baf61fd3bfa04537a2ea4b36e906ebc580b8cd130158d4f6b01e5061ecb3435acf933f87c0d55e2cabcd4f1ffeabab8d0a75851817181badc6a18871a6c6ff75e8366a492bffbaa967cca5c3db74b494083123edaeaff37c1442a547064415bc863233c0eed6d1e052723c2e3c69b1898514440a8b4073e246130b7c6ec4e8d05554d46b8eb1ed5747b870f822216ada1dbb3c01328235bb2fbcbb9 + (B:ℤ)^15 * (
    0x87 * block 500 10 0x7ffffeac5a33233083fdeaff22cb2b0a06bf70b5d37143db054faf0812a422f9b616ff3a70fac409a249450bab3235510760a4b4afc0d0e260c744f77724e80000b2a56da1f099df70594661ec1fdc227719b9d5032a416451c9d710e492114edea0283f697a974361c0714306136aecbe4c8c43a86b7684a32a0830f87ffff765247b237acac4afbd4fc6765b0882f2f6bc9cbddaa81f4b5e49e8415f8f2854e9ca82df137f79820677ffce061ee1ea0a3ee3f3d8f3d0c88f82d157ffdc3768ff17b2e3e7a2330d183b65f6ea4dd70254283965054f9f78822500aca38ccd2754619f8ac354193cb661d53817def2a821505b9273f3b707eb00800ba374da4b9ba29393fd2afb2bea7a87aa9c1a32f752f01f6fac2c5d5864d5298502a90ec6c41ed1959aca555570b00f3a6aececea1d6938861a25137b48040876121fb21b929927d2866f447db30335bc96a776906478ece17b199f1bf4ce7aca18746b51371b9095b1eb6edd7127f33cba477d8161a1ee730726767d6ad59c179652ae7e9e5e904d59363dfa83433b00b3194a27b9de0c6298e9e3ae69e8f8c7898d77c29ec181117f36e95ed9d1ca8b1441b616467a346a2b57d3e1d23276852573fd9e46bbfa5ca45aabccd22938d4e59535aeea5a6acff04f1be3de955df80b96726fdfc3974beff66c56160af099296f2ce465b55102da4916e8d9974f4a071e66464b612e00583702b46bd714b18e3dfd4355d5babf238a3dd97453bae3cbf36a05af10f7d29060b6b3cba409751bb99ade2716009acd1964381c234750902a4a193a5f827eb062292c0e9620bc0da0207cca54fad9ff75ddd72436547541e58a4be3d3a986e5d73017279aa26d61a742057c + (B:ℤ)^10 * (
    0x3e9211 * block 459 7 0xfffe5dc68f5f713504a488953a95c12682fc60116c735ec9d5b226774af09c4b1bec0a874fc50ad3f4997781808a277ac838229121dfe085e62000bd81d8be25986cfbd9802d8251810fee9d59320c219a3022c0c98bdf444e9ffd9c0bf22b796aa757da8e4d36a2dd4588e558bfabde48ec6c01365e1c6038a3a64478e7729507e9fad0b7e71e71cd38f08ff125ef86eb46afee763324443cf43c8192dfed5524bd5724bbad034b0bbe7e347efafc70d4509ab6a5355e5cb2d2698aa66692cb650034bb7b39425ec5ae3513883d55366ea44914c59d8b83a2e4323283f4336ad6b47fd86a8f87bfdfcba64ae6bd4a7d0ba5282909c02c2cc16927117608a61d55d7b022356519a121fbf37025ebeec452202a69fe5221de6d11f9fdbb70dad232c90e7a43db75d0dbe817b2dcf2d7efd32434489809be34c4c4cbbd4a5312e1c40947be86c9babad66cc37e8e45a7da9c9b6ca87ea863a99b325ae5069eb4f567d7405a0a15cd40afaa5e8d9323271b2b8a921c54f1bdc31f35ee12223308255d1824c443d069a72f2833c986297860d52 + (B:ℤ)^7 * (
    0x18a9aa3c5084a * block 411 7 0xffffb2222bcdf447663290f99c25b9242375766b1ddcecede8bb6b1699c340c38367df4cb475cfbd5d39c57ee3a8e028c1467020004c060ef14e40ea70045d7bf5df9d96af845e0f32fa0d9281030e63159e353db3790dc223528d301d0f009e25e2c5f487d784009dddb4286617c2a1409b813a5291b488dfec9636a19c90d00c99564ac164d555dbfae527226dea16000bf80adbea53edf20a7ef0accbf883b1d5d95a9ad9c087943e935908f9b217a19546ae65c452a0e5d01ecfe9922a23885468067ff147049edc843e1dcf82dcd20e0f44edac1bfcdfb2890de69f4cccf9cbe7471ac309803844c376011d07f48e743c2a3ab20abb27e91e4cf703b3ae87d937e89f9551ab9d98996a1658ac760f93938c29279aeacf1a7373a1869c7b2c4cf587ae55a1f6101eebe1513ce382188200fd14f985c8c98d8ea6f6b1eac317d090032411c8bf6cf1ebb23c026f3e96ab40b2b45c63a14f19e91e43bd2bc49edc6f2f0705727 + (B:ℤ)^7 * (
    0x36cbfe4caf5bfe49a92bf2c0d60 * block 327 6 0x20019a6472fcdf94380aafe8354b29ea98708fea1988019b1d082ef7c935b2483baed11cd913109d333fca7d7a9f307317b196d8c38473f5e2410d1bc7eea1b0a328fdcc6ed418eddc2e29a97a796b4ee56a8120fe409b65516ee2af580aa325bea01914faea09d77363eea8775749e07bac5c4509d89c18adadab20e54a4f43318886ae37b940117c51b44452e3f5d48ac83e0443973fb41a8e65ebfc602aacb1980ce2b9958ba62cd61bb4fc99ef2dfc7c9e517de67a7c9e048cadc1d93a9e7ccf24ff58d3b812539d3ec46f41af1656cd75afccc0f587f1063b651a774bbde7b0c0007f2b208c754d6ad98a572a25366501e68eb + (B:ℤ)^6 * (
    0x330cf0c5f741f0f7a489f9c72b79b77b1f99eeccfbbc2020f9b800 * block 202 6 0x7fffff7394eb370fdb53b14a3334142459560a1173ae842a60200011782fe801cdf8333ef78d12792078b45daadbcdaceb7c07ff0fc2654af794eaa09579b8a91f9902be45b424cd83801c7207009a96e73687b8dc7053a762d3845245c14d56e6021bd454644ae46ce017f0303d95c51cc96d0dd322c0a187e4f3ae2f79bd5f5421755028e1f953f565a585c91fef9852a689a6f44da17))))))))))

private def pk19 : ℤ :=
    ((B:ℤ)+3) * ((B:ℤ)+3) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+4) * (
    0xa8f0c7800000000000 * block 491 6 0xeb1bf4c3f8a054d2c83e0b49804ca69d64ece77849aca427cb0ce2ce13c57c0e88f4cfaaf4d762e471634a3a27cab4f2ecf851f4b5841b83988b89eb3091eb121f356267a5a4deaea3870340097de9af81a26fe2e5c9c6f7779eaef9665cc6d41bc53cc46a32bec0dbc52f58639a9c4ea9ebf75d8217b4a75d2a077437ce93774e30daa1c82afe013aa53e9ceaac54105f2075eeafa545e12b979a5636034d019343eac513cb18064e7d210f7edea8d9e64ee26fd710557118afe38836e6d4569071b95d11742bae349274a8c8f84a4d6f83c58cd20adef480a3ffefe2846790d2bf76c424aeb2dcecdb40766380fe7bd51fdb6430203c66dac71c9ecca8839a12f42f0eeee91dbe770ebcf1eb6d8154d6c30e7b8c7bcdc21a8ad68bcdd54b218df56076dd58cece99a108ec66375955712003ffa5ea8761191fa0bc8e646b17393f0123528265447b96e200779e0332c151fda364e72a6ffdfe1da7740d82bf20dd230d3cd8d4e608c4e894859b0000 + (B:ℤ)^6 * (
    0x4800 * block 557 20 0x6b02013accfb1091f2f9cc54c431f406632a8c69c8af51939e43a945cae7fe8718fbd6e16de081758db11e016b1c4c7c6e85b5be0698fe8ed45a9c8c38a1a1d2150604ad268cbd91aeeef0f150897bfe44901e8da2841748c5a1ff0e0473faa19a4b0af21b1e966fe9a6b52fa7dff230541b6e4e360574e9e8e88036a09037bf4c385062c72b0f142281d9aa1f1d117797df78f7209da9ef203ae9760e02c8e9875ed10a06cc687410171bf4ae94de7ff1edd2173c46daf7cec9fcba036377944cc5c696b1f16d721628ae4c948b28dfe8a6db839dde933e3d53befb0fdb421bbec0f621499e3a0f229959b17719bda4a8158cbc39f7551a7a773e7526c97279eb58cb41180868799523c47f1ff76acbe22a87a8dffb840a02ed41895897b61fe810fa40a3cb44a87644c1f6ddd4ec7c55a65aa1b5a3c6d38f764b2550ac1f3597c5b70acef155fcd6921f88c7a9e871f00d103b1a191425adc2f82863e5f072b7ab9d6e50ca64f3e676f7d9733cbc537c10015396f3f8fcf1c711bfee546c31f1742e979a146c878f9b659988a971ca106a3643ef8646b00a0aaf76c03dc943b783444b85b4b70a7828b5229d309115915ea352692f59a6c73dcf7c79c6283b9057bfd9d06ffe0e9f9677a9418dcb3a84b27b427716bbf06a9ebaa227a34081557f20247886e803e2df19ba06920438dc14f745b6d4008a57929187c80fcc38c2d90c19354a296373546ec2289b343b763df7849ca460db427f03462a688efdd08643fd56fcc3bf28493a0d8029ee246dad232322795bce9b694998a522928676fe6f5e60ab4d28ccbdd767cbbb853411668e286b9f679e3117343c09e160dbfbb7656d24fcf4834227f42efdb66bcf10b0074731461ce02aaa02cbe88e751d57fcfac2fd87a483d946bdd6f09f34da804ac10ac87c2443d7e503816fd73091d88d619597f9d4429db1291e9df125021d8fa2d99e5c8300331eec2d542f93d6d43ccca8ab61d0285435566dbc4b6aceb306dbf3bc8e68af523c5f1b8700dfa9e38fe5cfddb5075b82b9b2cf02c2b4edebf5c97877f0a99950f1e68af00054b7e35b404625bc6991297d35cb96dd5b9f47180678a13ec069800803f5f026afe5288e8e5a063993aadf505abed748d332160ba74f3a98e51ed446ec1b70fcbf4a91e6000489cb990ca63de0cee8dbe413f230cc90bdf88f1ad6a83439820e0eb2535d0b2fb5d50c99b58fbb65780a61354d2e1aee0c58c0e4d31d5b39d5960c30d4ac7bcb6022ce0000585a23194eeb3e311dc16f77f9baae12cfc20bc58be498f51955c2b0f6e6a6f55fb35ed70d10ddc77da42827aefc9e6a0bab212ae819668a813f7cc7d3c8a2fc07c263d8000278f26e7bc2f37833e59ddeefa44a218a23b4a867553a9b90b7a744b1be0a4319b8fd9fc6ac61e3a12057cb6422e9baf0f68e501b0be7e9aed5ea221d84eb192c352d8c00000ddee556c898e72d33c42a3b68835c7b73e9a4e3846703c1af9c3098bcf8fb37a1386cff29ca317db1ddfbea0c591929f4426dac3b6999f4e4dfcc2ce7c553aee653f5e0000074fd4256aac6e445f506b94c23c9df626c8852ba18e31213b7a924ab01e8a0a18b76f6e2264b5f47d3b5c7c2b61d7449560d242fbca331f9652e26fed649940c42804000000414aa187d0cf3f257cf97b682b8e08d018d2acbd97a72f2d61498a63708a94c26ba41bbb5e1ea6c6a7c62e5fa4feb45a99081439a5971e84f1d5edb1ea5074984102b800000208eda1c2c6aa0955b74fead45c2ef7b9cc06cdb4c73072f8b786c1bfc2d37e29661e798758f1bbc044ffcae527a979a178edf2072c1144f2f81d8d07f92222ffa699000000100acf00ef3cc2375158a8ba8dea044204c891adfbbc051c657e0750542ad1403f4aef78631320a554038175795f63c9f34937380d50f6f52e6342d433d48248e5c140000000 + (B:ℤ)^20 * (
    0x12 * block 564 19 0x800004a5e39fbc03827404cca5ab9138cc483823198c603ce20f723817bcb8caac4d682e08db0e40f6a20000629dd021d1cbda1447aea134818ea3be1ab5f7b199869175eb9328000078d1965fcb12f1e35e31737eab5d5f092143c14214c8449ba44db7cae40177faf560d055aa0550b8a3d31d52d8561959dcee33393820dd29d67020082462dd52f77ad0b07fffdc06dbc3554377abaa68880c9c8ae17813291efdb5b1f3818efe56361ba1ec48db07761bf4e0c2403ee6089bc8ec6979e9dd2ab786b38d7abd827d15f17a20444ff5ab2887fffbcf85990b49b473aa2ca651b092e3d495d049a262e8f48aa4f6c8fa09b08028e5554229e9ab8b6005b3187684cba81803989d4ea38a95e706a085d49b90f28deea70f4fe28000ff2180b007244b1c8ef5dc95bf7824d0d43f42e841bedc943f2fd6cf488534ac8ad645a3fe36be83f02f65b5378ad6ceb9ef282ea0cd689d1fc9faf53d65ecc1fdf2d489980021630cb5f89cdc04c1c9a4ec28584bcde83d284ae5e37b8533f4284ff412dd395fab11a10f4abc7664db48511c820dcf06abaa3ecb526be71f5c48e34101f981c25dd1f1fd7ff994f0abd8a5c6cd5f20b308337ed36cfb8369b3f2de03744b3d574c48d05a7fe848bea600e4120dea8ef729d212b95bdf430fe3dca490ca62a1b74b85b213dccba88bb5fa37ff1947962475d681c4f71e9a93fec969a5383190db7c4ea018a7d1f88ce8dcefe63c4f3fe493ac4e77318ef82627f5ce4d11b64c4dd6c119af68e75f9337ff7c737e1fb54c738024c2881caeee75f1e6672098fe8f3298c2bd046ddaa89fbabc7c17799ebf44feecf66b5557e15e27ce03a691ecf80f1a8b4e7041289a0bcfcc52d2b4dcba6cd791c3a51b0ca80551975b51c74ce319414c59e2299b58081db1451faea5eefb540bc88a66fe9dc400ac838b05a840aa74be4b1fa03b2b03159adcddb36b7c2d21bffa47105ee79bc7530cec687f48c962d7bd86212d7fdb228aeb1e0424f6f796408ac59437da5273883d4b9456a1ace1c74bfe1fb3dcc1f4d12124e7636845cfb527f69505dc051367a0c9021a39e0c0797a07e56b0400fe88bbb1c9ce3b98a79f3fbe88b9168ba795da92b59b66ff7bc3769a9110b7428b2060801a240dc9925cfdde29fb1880a0cfca002e98e7fcdad13f80600b1845c5d4830d6120b9afdf1faea06eab042d6fe8cdeccf943fd941b6a155c3a76bc92e391e345d6b1d306cd02c10b8ce23349da07f5515fb62b5025543bd132e888b9096bfb208081f75886fb00e510b4ba429f23ed657f76896ffc811a5dc8b4038d1cb25483c82a645d2fd71955d0b5f7bc86fdc9219b14851f77e7ddca03a87c1da0dad08ce478f5de6791c5ee6301074f9de5a23521f53defcd83ec8a48f5afa6b3900cbaecc1aa238e5dc4d3301954b4a7063edbcba82ebd925357392ee8951f938ccd0725ef77a46dfca12367e2622a4b090a9f20678af2ec0da6ea5523b3db7b1490640b76549963dc8a4c1b12998bb3fe031088e0dedd02e53697594a66953e38231575507b9886835998174645f5b3d63d82d6a9a26c27c34c0a19504f8447d6ef13dbb081d3d504db910c581c041f41d7781b230e82ffe0d7ad6f1fa589ce6b3ea920a8a59ba576844cfcb5d9b9c8c0f6a991eafbaf3a0b9f46b5aaa0d56480c6d0a9f273259210e6e51de2cdc5a7a4fdf22a26326d7dd662e125c74563f624b83f67a86c5a1701e9cfacad9f6c901fce10d9aed4f3cc4cda9f0a2f8c60d232339cf0c0ecf002987a034080bdee59613b948e4c93d71472e49cfd464757178ee2cf207b52933b771e1c6acadf303c6687175bcf160100ce0eeb7c7a5c65184e5279648ecbc815b8819e6a8200 + (B:ℤ)^19 * (
    0x12 * block 541 16 0x7fffffef9d238c1063433df81be69937f583cf1cb24b43fa134ff5277d936638fdf1267c66d2d2dfe320570b15a9521c67e7d43eff6de816786d78afdfa9e2e6df52dfe4000000d3d8c3f5703d9d66fc6f4db8600ebf3be972a33040b3b47a9cb0bdf53cb0bf9add57a101c00c777311a4a479fd18a55fcc21a726fe995f51b53e4019e5571e0220000031ad660688b2393757d11b7d222f42198524012313f73c88835d96d2ab3e4bf56ef73451e15114cee12c9855aea8b43c33a299942a5fcc0a66f6870e4cfc72b510fffff86425f5d6016ef2f0e3e0d54968f2e850571941d1dbcf565d461df2cceef22f24e1eb5e0a9d3112b6b92de2212f4ef58da6ef9b460215929183b7e9635d3d5f29c7ffffccaafdbd488f3a60d4e3928de8495df91750db3756a4b39fa3d2e9471381cd33c0f65f3b49f87df6ac4d60bc1d4fd0c84a6632cb3fb764a58cbdb850575704fbc5400023393de93848a991060b8672eaff712c99eba0d3eb77b0c23f5d8d4f308a9ee11166c58a07497c0bf719ba542c0f2559047415780eac9b18fe95d4723099741721c9fffe9c48c0181df75dc9c084bc10bc075bd1b64d2167b524101b21a6333a9a69db83ef135b3a4f5176988619c57d3547e797b43002443725cd7da6e07e888db4103dfacfff8b6ca7de09630db01d63301880c87f33a52ce5c520611bec2bf10cb7a4a1978f677fdb6d6e9a4988e80b1522274eaaa8b46f31c660eaf03f3539e4acef6afbcb18d68009e6df4da4a49759c1436b16064762e9ffac438034d60dc8ca45655bac3b84290b9643c8793ef93fc4a36f5bc1b11cdfb21b642ad6ca2e53a10f871fabc2a309f45a9401324ce8f3dc11edc39792e6995f47796d59ec653fa35f47b4f17d268288b599acb2bfb1a465edfa4940e9cc828fb1547d2b52063f5eebbcc7b669dcdd36aa5b5ba1599fd93ad7afe45ba96e26f8389a207941e6ecad0b4b3a15e8e866adb79d70425726f9c365f9b04be519be02d16ac49de28b9fbded64369ee43e58dd63c7768fb9c954b6f4fd4a67b549c7df0bfafbb8fcc83062177bc0142a33accfc84acd0325b22162ac44e455f1854efb892d2ee83612b97e83b71695693267cb638e80ac2d5fb00c9c9332ef0872210d3965ce34defe21353967167444e17972eabb4b2d9562fb36c403ddbc8781b08209dec28ade6b256a645afd86794a61b3a5161bc277b5a784444f6e8599731304c5d7a8769d0345d9d3c06580c6b4a47463746356944ae3ac55ab90eefc64b7ba67272af14d7bbe66ac7b06b6a0a40a90dab3ce4b9823f3dd784397e8d55ec34f264e0404e98709b1eaf84612b7576b5eb794f465f18758e6cee959abe502ae9d7f44820672edbd9887dca392399791183cffe836d7969465ef06049b8235c910ca3ed9625ca20ae2ef755347d285b57136721fec5e9d4fe116036cdfdf7dbdd80f040be2531b3f4b071c56b574b95e5589eab59d6525b0f3dba34a046d965b31caddc92403b69a08098843 + (B:ℤ)^16 * (
    0x36 * block 509 13 0xffffffdc7a0ffb954b5d4eefbadd512ca60af1efc42931ab6600ebdff94c89123d486caff4145561a89de2e7e9ae976b27fdc2e4df360dd876d8d8172c13a8680000057523e7c57dca3e43edf9ee0659545a39d68d18d6be6e7b5d3f600d991d5b99448626ef9701651872e027fb1d0d1dd36ba63752b2a96cb69eb917cbbbc000007fb3a32153b6a4f2d1d3f7f1007e8b84d1bf2009ff3161117e894ecccd2c0ae98d40cff7b0ce75ffad49b869461cac8665abcae6ccf6e3fc31af24798dffffbecb6fecfec8ca97e37601cda73bfdf9a10f8813a26073631505e9fbab4a61f8899db9a0db48730e0ad07c63a843f9a65546ccc15258d0b1ec2ffc034db00003c8709a487f561ac7c8fb8b5c71113a671d23a0abf54779d2c0705d393571c4cbba734b5b28da71f3f950dc620875063244ba4dafcc1900583e5f071cad80017e5c4ca250eaa31b01b71e577c92ebfcf25ce1e86a0b93e52efbc79e119a1a33f975ac87275b27721bf95badb7ab9addd2b02ebf66c3e74a6e29a9620393ffbe7cb9d900e0934ba2cac41ad297e0a209098b4cc52f13dd43ce41b254e3bbda59cfbc806d89a48c0905295abe34807acdf52c3f4957e861ef8afffd16911ffccb38bdc1e140b2bdddca67b19f21ad127dab45a5bf18a22c400523c0b7e9c0139ad8136ef0016c45df1175cae945dfcdb4eae3b39e0152aae6258c30c52901d0749acc39c17dc9436325883362b4dec8260b575eb949d55861e8667be6ae50b33ad2f8636596a9b05bdc388fc92a3bdc3dd90ed06c7790a543d6c01f4847e8b02990f4dd57f3ee4e725343ad25c0b81b83f3627268b3ab6e9640796e5928f02352c8c96bd5a6e7eefc73c77d57a1b313a8fa832a8eb18938778a252fa338a626259f55e3d0649e89ac799490436c6d46e56086cdf5c30316e4da1f0dac6cc49cfcbbd8f69bfda402f5ba90c761a7dde5f4e79a87e41a4d829c529c65bb0d175d08343ea4de4378bc13e6883ceeb334854bf9860483e11d9d7b9a4e866f9b128007cdb9c077f9bc71cdc45dd7af190737326b5455a374fde1e08b4c365b298d1e63803b825e64b2c0e6183a233724a7e12541ef5f9e2b951bf9095d598057ea2f5deabd639aad33633ea3adcfb1a8611b12a0f856094903ea031ccb6a + (B:ℤ)^13 * (
    0x8e62 * block 468 9 0x7ffffd94a5d4b90071b44635060ed913961d55a54f34c1804c79fbbda5556f47ad195e27778489cb30abdd8dabab03e18377d783c891750d805ea80005f40e8fd87c4cb7bd30f9cc3074061996f617cbb08eea3bfcf9577deac7751959b6b48ab25fbc442ed5427adfe12bedaf6c0552bfd8331c007ffec8e4acf68fdf2cf75eceb38e4e16d186cf3049e2e2eaaeed33dede6214bb8880562e511a126e8e2bfb1a9d28ed156c02a126fe400b625b9657ff493ad324865dec510fa291e396b0e034b11116ce2b4dc78187446115a4d7dc8ea9069b300f617dc411abe866d6f61b67a8befed9409a3a34dd8066b440dabacd7eafc1798b1b3a304a87b7ab65f24d675e3a723e9d4fe1746480d8a7e35b020016f90163f2f2483c6e37d270098f3da4ffffc7b7fc53bedb09021611266f959882396d957b8b86cbd1e31600ff96414258c8b1fab81df0604252074a21c9f655be60b0a50709818b42ba8b809dc7728d44adec8c8478793f6462b93dedbcc4bd6f0148d82563ffb0c480984913397c666ab17ec11927f9df8978873385243c590a79b74c7a02084b2d2ad9ba87419f296e96314c4a9fed331c9736c1cf769ffc183c705edf1f7ed0db8e1006bfd2c7316122afe5f2d14d8898362d026d061753a127b8a17ca5dee7bc0bc64375e699e584c9b0589367262752ef939bb3e598d85aa4edab6d62deb4d5f664e4f9fc580459fc4eb2693d2b4f504949d2ee0 + (B:ℤ)^9 * (
    0x31535478a1094 * block 412 8 0x8000000f257dbba2012d2f9fcecea898c199643423a7f56856d0f34678abf3a8233192d109376e2015f9a94f645f57f14e5ada07ffffa524c3e6a83b88895ecf5c504a707c1a370125521fa2145729d8f9aa6f5896af1e930418d553e304e86eb6bbc088aa95108000385c4971813a9a81e07f1a83b3b73c40479e031d2080ad2223db66453ef283c376efe9832113785d7f220fb3e7d627efadc8000e94b21a4822e4a2d7162e724b88afa3001457e48d13edb5cede35d96ad1d6cdc8893cb55b81c97dae5cc26693c39c1275447fe17e6bf1744dd44c0129372eba620d6116d3c121c061670bd0bd271b3807598c2b15a090b47572299a1e67ee8cc92a8f678a0807079a7a68902d901f163dda21d6b9d135ab9062909ff22afd17accc52729295e3ee17870b5b59be2b1f7508c5a9a559c1380887156374ea6e0f9be06a8fb201cda317dd2c6ae046bd015fe7f7de50ce9d74843c196e7c2a04beb290206d8567d9194e110af4b3b6d561fd6ebe14b4d28d6db2ab1d1eae6f842efb6355f45d4efd43087498d3e030c21e62565954e25aecb5674f81976b845ba7 + (B:ℤ)^8 * (
    0xe20978fc535b78efd9d5495b72c0 * block 322 6 0x800019289024b4e430bda87a59403090c20d077bed29760e60e9222495a3b60af476c07c385a4c0520004f579f3032f7e23f02fcc88c1e8f2a156d33793652e46daae94fda47ef9e7e2ce666b559aa00c7fe5574d450b6b7eaa785b99f458ad84f0701f7250ea9bfa1b498b445f7d9a19a703770aa927a4792034d16fa68edff77eaf5a9980d381d35ab6556462b79389e40d90c170140f24eb03a25f870d77aac7a21c7ce0ef50180f4afdfb8dcd73b752be798a9d7e978eea23f0b764ea3d16fc56f94262d133a04f05e1ec7ceea415bb8b2f4dc1dc2ca4c7a8d8c0a3539caa1c344f06c5b394615d6689de93b88fac1f + (B:ℤ)^6 * (
    0x1a52ac26137e003fb0d724cab26ac29b7c4b5f21b1cd009100c2e000 * block 193 6 0x200000033ff85264855cc8185c05ea115c383c2e5c8db4500fffff1635795b6197c9cf2cdb7d4211fda9ffd55c88ae6408001d63b2ee1489ad7c1e54004b5041832943814052267c23fddc789796631c434a1c6174e4535dd6ac0af25ca96f80b218a4283d882313ccb98095832774e6595ff7f190fe3c5b20590110623a25c5a411e7ed9117c9b6039e3c922f8aae6a5d)))))))))

private def pk20 : ℤ :=
    ((B:ℤ)+3) * ((B:ℤ)+3) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+4) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * ((B:ℤ)+5) * (
    0x120534000000000 * block 489 8 0x9507a07585ba39b7978ec17fb80bf84fcdd71775b75112facd31fc6669ac42c8957710f726214c9e4bac36038cb3244b6ab558cef89b6bcc08ec2119ede463941f342501a179b15b31dcbfc37e6cd50f63e2b7664e3014ecf4964c2bb16a75e8667aa2ed5eecc9740b43cf0b25a29a278910419b216bc187dc83220c8fe498a9b0c4ced452a8976f2b8464ad5d9eb8578e5fb7b3079dad49921ffb1296df011da0d512a3fb3e772d4de8ac4acfa5e3814fd7da15348bac0e9bdb4d4931b2703bbd3db2a2a04afe1aa15e090766301d9c52653b469f62da1cb5e159780cbb1fd45dfab93795e60e013a2b6d53caa9034da879616007d8feb9038cf6452c129808228bd10ae4db065709fbfdb08002b982b45d65758bbd47820e19caac35686b2dff2dfd00c66e38b02fea56ddc0ed49b5000405d712cce2249762d4dbe9a39140cab403f89128c59dcdc3bbd3ed592151bf6d686d0da24e33ff85f5aa04c63a78c529c204590031b2ced84a3f87000200df2a30b9ac59c3fe7fd2e45e6bb5fd861da88dff8844fb10908907afed90fa8fa84abfedad2cf6eb3898f6a9d0771ad37ffc15010093d2aafb6c0000fff829ca0b74b5b5b7fa6445a70b1ec0a1b863f32edee4fa26fce11a13b6cd7d5b3df519c0a32d7990b60ead8996e7ff7f39a6f12a96c649df42c00000 + (B:ℤ)^8 * (
    0x21c000 * block 529 17 0xcaf338090c7872e43ca2fb73c97977c4f3de4b1a1857e29df57a88c9f463c83779db974f371e21edc438ed7021fdb4458c1ae0a720508b5ec8ac10cb1f57c2b4f8a7703050c6b3d85cf7f51345aa61e0d0dd295f1586dc19ce12266e2911b58bd5b074a8132bb105200dce0a8c6b0076313eb78badc83657f27e1bf3be2879405f5cf03edc81f511b2092ba1917f889a9d1e226fd13d875c5c8c8f0967e4803c1dfa1f6917a58f068d45f86d8c90c9e9619a588cc7622d1ea2dd4c143c682d37700f6bfe744c224c915ea6fa40c708aca35bcc975431720cf9ef891dfba2534ed6e6637954fe5ebf163f3df3c3f0392cdd70fe43d0b2129b3b91a79e09635656ec875c0fcf733185845d8b68509759f5e838ae308a171ee6c2e7a46c9564c39d2c36d8a9db924f2a9b551d881840148da725ad420f496c4f36841a22cabd64fe29cc7955cdecd9bb52af08d033d0d6788bf260a8d26f9cd5b0c068ac156fb8eb123c6995f638a23b9c5fe27f3d9fd7891e883743303a961df283226134a55f808ff5491d6dec62ef93fa821c87a4c626d0baf84ac3b0b0b90dfa074bb72613e68af55202710cf66b5ae672c710d7f204ee785f47a55b791e1b85351a10b2c9c001f5002769189365e0d5a66458cf015bad15a4018dd6dc61309a624fa8c5224b7e8f35924b2ee62928dce0f9003a24be4f5ad0c2fea62f27b28f10cd7dbdc0fb73c629f2bc5c3edd0a9d9f9e0ca77958001cb0247b8a7f568f265d8ff4b48599411c3bb36c307f509dce4831ec684b0e09b75218abbafa7ccd5c363c88a91b0a9597c4f45d05794f3246992cc171c608f38b00b6db5d07c616ba8827ce631ba513e8a773f16e4d8db4ed94d5ee7c8c5326672c090defe6aea0b0af593bbacf7a304a4ed310382b45461ee9b6940fd94b17b2b2e8006c21d2e9af7b1e6f8063df643d40b8ac2e7721db584fb05ebd76c406246406054258b22a1647d1c52a2ea2e408787153a0b941f7c0033db83862ec1e365a1451d80014ad3b8264363e736c53da80f7f13cfea7e382b72bee427f544c071a59cb29dacaf260808fc3484721e71971f97921bfc465790ffd9851192bf7fb4b57e9428d1800090c272918a205d9954753ec9eb32c4a2abb977d98be629d016d9474b03bd9aa201182f0b8edc0e09260482d1389bd20ac0c51d0db861738a57920719d50940a3c00098046d184edc4e242ea00c17f886f611e73c8515b88525ba84b25f47d80908055dcfd3f5c8135aa58f3e4b2833b6c61f7d2e7634bda826bd8bc55084a25248cb80004dd8005744b9dc799f35709c7a10128884add95b4ef3f3bba3458d76b8f3cfb159d06de337d8bf0fdf7873d448e945287ba4c96d53850dfac2824d139cc9a7b100001e262c65ff40e00e997d254e783face56db5b1c25c7c759072749a215e45a15437317dc837639bcde002ccfaee431f66cf45081fb5139e240594cfb8f9f5886400000ebf3c7497a8e6fb3b9f03742c8747588e78cce55ceca3db3fc60a8bad533e50deda75aa0700cc9ba23575e22e80b28dacb12512f8b8c91ffc7dc78784b3bc0c00000 + (B:ℤ)^17 * (
    0x21c * block 538 16 0x8000188b73ae2d77c14582718cf54a2612d3e1152e672d95714f9e4c6d2e46895074eaabb0b490a99b56bf28049ed5e0e93bbf04a85ab39d5e78dedf0345490f791e861ffff00ff1cd14fbd172c3793509f27792fe127224f9624b6eab52dad0e6729018c0687ebd7672115c1afc6b8396fcdc42670411c9bbed73e8fb105d0c269d6a3c1d3cb7ffeb71453705170cd77ddc7c0df33065cdc13f91309968b824857696716029676c8ac4cc30d26597e5c8ee7b6911628bf99f95cdcbdab90d3ba84d69df8b0f58fdca1a000f4f3346ecb305ad87c7fe7bbb4888d68cced2b748c7d218cb22f8cb3849bc89a6c1079c919f51a6c7a636882bfdd78052957c80cf83fbaffe3a3b8f3eac414a2339800878d32febaeedef0c73a576d03be91c4e08ef7858beab801c6dac0966f33826334bf296af790764ab736b1748b77f70057ac936a7d2c3ba9e768603d74f794d3e6d1ff6ce66af377f737cd1e25ba888c240115e6b8a9826b8ea1de12359248ffd58659042e8d654ed4198aa87753d79321f3dc85403e9b3162088afa9e147b8dedd192fac47fe2103e7d99ec1fad8d44197c7c026490d6db00a4df75ee9b26d324f7819c7094a16e8ac20fe3807c92bbc38d83c339034e803b7cac65f00839386a69595e6700b1d9203d3ca365dcd978329a96781bdad851ecf91ff8cc80ad49f9133792bffdb692adf1585b665e3de0bb4d8889c64a8342875cdd8f8721eaf55ec5f6d933eabacdb5936148000a12e084e91b4ff7fcdd8775f9d6dd0a9d45fad460d317f881d34840c907344496bd1bf30607bd2442147d5167f1d7b5d0e8a61b4b862801e9fae2aceaeaf5d78f81ed4842276b400cf9d40f1116f8a2265010b56c34b90ff99b6b66346b2852cf8ec77fad700e387da72a3324f72a896c86255450d897ef884d38589121167a665216ab7082aa922077e0c40ce59657480e69114efe64bc79fba388e00cca0c080dac4cb1e004d14753b88023a684d3af51cfc0a961f9b77eb5d11214cea8b5f8c54367be89f180244b67d665b6cab5e44dc53a8707f627cb11fff228319dea6a01afbf35d9b03676be6099691eefb238ee46eb109a788171bbba1371b150cd717f6fad6d3bafcfaec05406de5ba54fa5ade97a58770e405d6d116b81154c74a8ee92ebba5aed97881f63b222e2ea37ca8690bd3df917660cba18ceb69da85894d0b761b85e5d9bacdb869609440142f2efc6b2478c0e738a1462a07f9e0d7795319a9de694b13aa7e1c57cf765d749f2ad0855c067346a9d145785cf22ac2d6ceb8f95dc469b3d5cb7c6a7e4452a21df00c9956392fd4b293e97f7c8ff4f00820eb96451754effb3257f6e6fb037fc2a5114286c17dc526c6472168f446146451b7ca1bcae2913ec762264e47ade45a4e327540037af48fcf44419f68bf8d3bed1fff3f1582fd7468381f516ecaa4bb020696b6b05514a6baf20e773c8d99acc83a9ceb940045ffd9dee0e53ef213f4d21816eacd255c00 + (B:ℤ)^16 * (
    0x21c * block 517 15 0x400002cd57fa20d948466f69a5e1c0748c7629651b92f3f3008048213201cb7cce254e89e86d35f16501882d767d1a2264d4574d60df356984c6efbbef68c24b69ffffc1c2c44f49f97161280e3352f4e99a2a044dd3a49c376f868aee363a7f490c3feaf090119707c52d2784ae62ad895337d00d8579571b5487d1e281510ea18ffffbc91bb5609c1575bcdaf991c6da1315314ac6f7ad7f6f77f8da002794b05261840aa0482e5981d8fe9aded1d62becef4ca93cc40ffec393f48172f10fea26800129b6381b3093e96aa05021b0becd0ba0add2a555cf456b7ac635e57e05fbcce9411f3154c76b47e081b8ee92768e8f001cbf3ad4dc488fd47bf536a9164203fff61b328a059f8249acb7912874b045bb4e2310c445a1e9d2cbb4a12771629bbd0750f34320345958eef2a7051bb3263876392e6a9b89ade68beb236ba4bec11ffd52c0a32d6ea62a9a0d945fc15e95309a18d8382e676152f8169f3304ea9ea53bfd8d131ff2380cac637d3303cda2fad8ae5fc464a58b8388a932d1a7d9d6410045fd777067d897400581ea20e39cddf114efe0c5ef33f0b7ec4570b3d028f043e578180cf4426c33e7ee6ef59dd362a1f39d513f5cdf8be57d9b14e89cbfe9880297795fa3988f19304b23526998783ba1d050762314d2b0982a32b0ab59ccf1c8d8ab427bc353e398115540efd71cd737920ecec27e5d0ddbf2eb2e0675099e3f438ca959fe10dfd83fcba930f06188825ccd4d3ace9204ad8221c6195b4be172b5c7999d8151618c18e51f2c4abfd9c9d6c7e2f7069f3bb1797121f9d8de46da03134f5ae5639526fc28b4d042cb64e353f08173dece4de40aeb591a9bae5a765880c4ed3851ea31a8616f9e3579d5b261a4e5eb4680bf7b6b9d0c738af8110b1126b68c5650a1425111afaf19ba7944502b0dec0409faaf2ac0eb85068e0ca29164d1ed9494ad2ca5f3b5f918329132a2eecc02289d0523d15600ebd4f59dd5e4734d80d2d072431778e32e6e37d42a3264401c38b97cc3e0bb42d867f90d9f5c60f8872d82cb572365c4ce4ffdd3fbdf820d1b0e7a852e6977543602744e404f42f45aeaf4e161d89b81666ce5a574ec77d8a4a264e19e15273c6e3a4d6d5f89e60f134b6853e14087ac0a12721f5c91d65ff81508f5ab90ac1080f494e135b79966cb354880960880f19d2bca427806311f3a37b3b8c94e6559d5e533df6d066cd3fdbe55c2e26655116398c6ffeb4a2c530398f97733b081349681a571ac77daa9ef810593afadf1933ab9d8e486906db92e7ede5a90e703156b9dbecd435da729685f79f2117d41f217224a8516cf75773abbbc3a1938c390c2559fbf3b54b1e07 + (B:ℤ)^15 * (
    0xca8 * block 490 12 0x8000011e9281460f9087a46edef314cdf64233c0ac5640ed633453b3a0d5836af77649d1c22d041e6a9bd364611ecd937dad453bc382efcf8a4fca5ff21ffffe0267bccea11927d5a32495cd4fa2385041dc4ef3464540b49b36d50d4f0cb8d0d07155652852608681ff8eee6cba1be4f539c7a3686c5191f8b5a80000af4edb455043e5b10b49b83c0aec80029bb150f82c6b692de805e3b3811f0267de52812d10806802f54a3297f602f39beb4f3a589c22b56370534200028b00e8c2e7b6d7523b74fba80473c872e1ae4c3adbd2e1e0f5cb6d34026d405cec0ce65751eaaec5d055dce7b731d128e85bcf06ccad58bef803387ffbbce7e32373497aa159da12bfb9bdf0223bd85817282dff4b994b1bf57f57af1e1f4a7813bc8169a6cfff8b4ae0ecb0620e0c1d090cac3a82a9074c200136052ac94f4435087efff1d058258ce829594e19f3862d929d7d5575f842236b061e7f255ae4b67e47c9c2b1a50f18735d9500fb6de76caf9f69af8804999e81065d6242ffb96b2292655401114097ffef832393b06d83dabcba9f199ffb54ba9fdf7ed16139d2ef19964926258eaec373310dc94c9770a149f9884bb99ad365c9f020cb4fa33fe2ad7bce060200b9f96a7d1c466a1ad4e3c9c626be88afaece7923d98a2417faffdda82aea5add7b2a499e7f0a541c80e5b4fbb2fb0c9ff1282ab73403cdbd529d0ebc014956fa9d29f3368921b98ad83c5803f4f3f9b4407dd69f2a17920885a802e80a0b27e733a57ea329669b275585c3dfd3128a05209cbab6ee57b0e0832156d474e34e9d3b11cff667caa11fa002f2a3f159d363e5215edc9d884d18bf6048872eb6297e60d700f4acb7b0d18524ac09aa8bf3f8db295e52f6d0a6e2582ef5f2bd353bc44b2c7410a392a5276d5eaa021bcbecdb6990b62d832afe5833051e8cf76fad7d5201b011935c50f689b227fa6d94dfd8c4ca8772c5ecbbceb4768072e21a9da4fd11529726f476e0530a88fa7e2997a6a41b37aa69e62fab21218a9e1c + (B:ℤ)^12 * (
    0x2eed8cc * block 449 9 0x100000cfc81326c0b922aa7b626c77bf7a4fa20a652498b88b6bd4f7454b1169d9995c15d9a7b4c0397e133b4f80fff8d643c3ee52a009b307fffd0d7a5c95335e3fe31ed92c275698c6ff681fa172dab072e3168171d7e65393be4067b0d65ff906692a14fcbc39e3fc99780f5fb70f8bfffe304ac4184cae770edaca6d103eb3bd7c66393a5d68863bdd99c51335dd72a48f44e0515fae591b0634d3281d3ee20e4ed4a65c5adcf2002ffdaab593543f1bf84c7c585eb9fceccc7538e477375a75b016da5f2e1c5d93b02f7107a5e5a24a16bc0cd3a6283e21321fb465352db6ff65e40380af790f9531e2809b689a4e5f4ff561a3890e9c1883aa6d8313c98752fafabcc25324327c49f48a4e6c9e2309027b962eec7e807ffde062bcfd5481d1d687ba439968a25ed7f4e90dd9c0f5c6ad4b4b2312d8a870a6055906c3e73f3cad628a12038b72fd7b1deacfbb1dfbc68665fdb06c4725aee094e9cc7609dbf117baa53d42e96a419708cb92314e3b368aa6d465ed9ff0c9690d0b77d7b949d9b73eb0125799b189d4aace444216aa7358af3fc6cd573f40a124048058ad21535772c58ca6273b8387b76e253e4dd8bd886196315e2d43bfc45d12445e49d8bbd182be3182864a62297fe6d7e548ae1d5f817b99ff058d508df9da244507d550439608c821e4ab78387ef07a4891757829dc25da5bfae3c + (B:ℤ)^9 * (
    0x11574bb2689d408 * block 393 7 0x3fffb0bfa2681b83e5f5f0ee22f12e9a569944d5fa456ec2a9ae57eb98f09fa2a8588b1825e6873cd9b872f59cf29002ac2001f05d28d8c775fd814c00bf187b9e9f334d74e11f5928f1b73519ea8455f17948b8028bcb6daaaa04af48b4223ed3a00ff8dfb231010edd3c10b4338cade2c8c39b632b4d8ccae7a937d34b0ff25a8664a2df5de8149c536919c1341b724f2370280835bfdc96fb012d966384cb5dfdcab74fe146e5e66b061369003ca6614e725c295d93562bcd156b16d2bfc9986cca7a343db28dce62e52d176a126fe832ec201e7ebbf6a00a9bad26384c057b7d6e630f99f85d36b3724f5416b74e09080826c97cc11a634984e61bdf1a1e62d30d6d52ea3988e2080ecec3493bdd8243b16714d1e77e4ede7a9a9f0631b9fe34bfe31b27396558b66b510f55d745bd1087036decfac77a80977e8cf7c11a961341da8c5f20363cc0fabc16ddb706a99c2e8129906efc + (B:ℤ)^7 * (
    0x26876ecdeb4caecbcaf2e6af96780 * block 316 6 0x800063d9f53494b0226160a4d8def25e55973a041be435cc685176f251acd78a69d855a04d8228e7ffa5f274b8dbc854a2655e57c22d6eee9e61917b264f6f0d9a25cb6f4097217eb3845574356c22803d4880f94f7e4922ea5e255db832f61fd743ce1d4ec14de4b7899cc47cdef90bcaabf11d73c3f7e2491d7ece547a1cec657fa6277d4948f27346553f3fbc1647b9310ba826a7eff2db04b793e02686b6e99501f099b79ba526ad64839c39d2bb8f79d9b7cd7f6805fd7e6c34ffcd51036db4879b4e6d6c9ff2771887057b0fceddebd5884073d6327e1d6afff2db39a75bf11472317cd27203ffb8d609 + (B:ℤ)^6 * (
    0x23e5194b31da5d6e1fb103a00a91950292383be8210046972f956000 * block 188 6 0x8000000252eda351e45ef332501b1ca6df4362cfa2013807ffffe678e87183562ade04c9f529a6b4142ee4f0ca78c0800082fc5adf2359e32e53e1ffeaba02d41f33805e49cac7fe60a95e4b6e2c5953ab57becdd2b872ba92498a5c1604838b5eec757af994b973a9673381c205fb2da52e7ce88da25e36b2ad0d6546649024060a506517ae24e747a2e92977)))))))))

private def packed (i : ℕ) : ℤ :=
  match i with
  | 0 => pk0
  | 1 => pk1
  | 2 => pk2
  | 3 => pk3
  | 4 => pk4
  | 5 => pk5
  | 6 => pk6
  | 7 => pk7
  | 8 => pk8
  | 9 => pk9
  | 10 => pk10
  | 11 => pk11
  | 12 => pk12
  | 13 => pk13
  | 14 => pk14
  | 15 => pk15
  | 16 => pk16
  | 17 => pk17
  | 18 => pk18
  | 19 => pk19
  | 20 => pk20
  | _ => 0

private def lhs {A : Type} [Ring A] (t : A) (q : ℕ → A) : ℕ → A
  | 0 => ((1:ℤ):A) * (t*q 0)
  | 1 => ((1:ℤ):A) * (t*q 1) + ((1:ℤ):A) * q 1 + ((4:ℤ):A) * q 5
  | 2 => ((1:ℤ):A) * (t*q 2) + ((1:ℤ):A) * q 2 + ((6:ℤ):A) * q 5 + ((12:ℤ):A) * q 6
  | 3 => ((1:ℤ):A) * (t*q 3) + ((1:ℤ):A) * q 3 + ((4:ℤ):A) * q 6 + ((20:ℤ):A) * q 7
  | 4 => ((1:ℤ):A) * (t*q 4) + ((1:ℤ):A) * q 4 + ((2:ℤ):A) * q 7 + ((28:ℤ):A) * q 8
  | 5 => ((1:ℤ):A) * (t*q 5) + ((1:ℤ):A) * q 5 + ((24:ℤ):A) * q 9
  | 6 => ((1:ℤ):A) * (t*q 6) + ((2:ℤ):A) * q 6 + ((15:ℤ):A) * q 9 + ((48:ℤ):A) * q 10
  | 7 => ((1:ℤ):A) * (t*q 7) + ((3:ℤ):A) * q 7 + ((9:ℤ):A) * q 10 + ((72:ℤ):A) * q 11
  | 8 => ((1:ℤ):A) * (t*q 8) + ((4:ℤ):A) * q 8 + ((3:ℤ):A) * q 11
  | 9 => ((4:ℤ):A) * (t*q 9) + ((8:ℤ):A) * q 9 + ((24:ℤ):A) * q 12
  | 10 => ((4:ℤ):A) * (t*q 10) + ((12:ℤ):A) * q 10 + ((8:ℤ):A) * q 12 + ((40:ℤ):A) * q 13
  | 11 => ((4:ℤ):A) * (t*q 11) + ((16:ℤ):A) * q 11 + ((4:ℤ):A) * q 13 + ((56:ℤ):A) * q 14
  | 12 => ((3:ℤ):A) * (t*q 12) + ((9:ℤ):A) * q 12 + ((80:ℤ):A) * q 15
  | 13 => ((3:ℤ):A) * (t*q 13) + ((12:ℤ):A) * q 13 + ((15:ℤ):A) * q 15 + ((120:ℤ):A) * q 16
  | 14 => ((3:ℤ):A) * (t*q 14) + ((15:ℤ):A) * q 14 + ((5:ℤ):A) * q 16
  | 15 => ((8:ℤ):A) * (t*q 15) + ((32:ℤ):A) * q 15 + ((60:ℤ):A) * q 17
  | 16 => ((8:ℤ):A) * (t*q 16) + ((40:ℤ):A) * q 16 + ((6:ℤ):A) * q 17 + ((84:ℤ):A) * q 18
  | 17 => ((5:ℤ):A) * (t*q 17) + ((25:ℤ):A) * q 17 + ((168:ℤ):A) * q 19
  | 18 => ((5:ℤ):A) * (t*q 18) + ((30:ℤ):A) * q 18 + ((7:ℤ):A) * q 19
  | 19 => ((12:ℤ):A) * (t*q 19) + ((72:ℤ):A) * q 19 + ((16:ℤ):A) * q 20
  | 20 => ((1:ℤ):A) * (t*q 20) + ((7:ℤ):A) * q 20
  | _ => 0

private def rhs {A : Type} [Ring A] (t p : A) (q : ℕ → A) : ℕ → A
  | 0 => p + t * ((((-4):ℤ):A) * q 1)
  | 1 => t * ((((-112):ℤ):A) * q 0 + ((32:ℤ):A) * q 2)
  | 2 => t * ((((-168):ℤ):A) * q 0 + ((21:ℤ):A) * q 1 + ((64:ℤ):A) * q 2 + ((144:ℤ):A) * q 3)
  | 3 => t * (((10:ℤ):A) * q 2 + ((64:ℤ):A) * q 3 + ((320:ℤ):A) * q 4)
  | 4 => t * (((3:ℤ):A) * q 3 + ((32:ℤ):A) * q 4)
  | 5 => t * ((((-28):ℤ):A) * q 0 + ((12:ℤ):A) * q 2 + (((-24):ℤ):A) * q 5 + (((-16):ℤ):A) * q 6)
  | 6 => t * (((10:ℤ):A) * q 2 + ((60:ℤ):A) * q 3 + (((-15):ℤ):A) * q 5 + (((-56):ℤ):A) * q 6 + (((-96):ℤ):A) * q 7)
  | 7 => t * (((12:ℤ):A) * q 3 + ((140:ℤ):A) * q 4 + (((-6):ℤ):A) * q 6 + (((-56):ℤ):A) * q 7 + (((-240):ℤ):A) * q 8)
  | 8 => t * (((6:ℤ):A) * q 4 + (((-1):ℤ):A) * q 7 + (((-24):ℤ):A) * q 8)
  | 9 => t * (((1:ℤ):A) * q 2 + (((-6):ℤ):A) * q 5 + (((-4):ℤ):A) * q 6 + (((-60):ℤ):A) * q 9 + (((-32):ℤ):A) * q 10)
  | 10 => t * (((6:ℤ):A) * q 3 + (((-8):ℤ):A) * q 6 + (((-24):ℤ):A) * q 7 + (((-20):ℤ):A) * q 9 + (((-108):ℤ):A) * q 10 + (((-192):ℤ):A) * q 11)
  | 11 => t * (((15:ℤ):A) * q 4 + (((-6):ℤ):A) * q 7 + (((-60):ℤ):A) * q 8 + (((-6):ℤ):A) * q 10 + (((-92):ℤ):A) * q 11)
  | 12 => t * ((((-15):ℤ):A) * q 9 + (((-8):ℤ):A) * q 10 + (((-32):ℤ):A) * q 12 + (((-16):ℤ):A) * q 13)
  | 13 => t * ((((-15):ℤ):A) * q 10 + (((-48):ℤ):A) * q 11 + (((-6):ℤ):A) * q 12 + (((-48):ℤ):A) * q 13 + (((-96):ℤ):A) * q 14)
  | 14 => t * ((((-7):ℤ):A) * q 11 + (((-1):ℤ):A) * q 13 + (((-32):ℤ):A) * q 14)
  | 15 => t * ((((-8):ℤ):A) * q 12 + (((-4):ℤ):A) * q 13 + (((-60):ℤ):A) * q 15 + (((-32):ℤ):A) * q 16)
  | 16 => t * ((((-6):ℤ):A) * q 13 + (((-24):ℤ):A) * q 14 + (((-6):ℤ):A) * q 15 + (((-76):ℤ):A) * q 16)
  | 17 => t * ((((-15):ℤ):A) * q 15 + (((-8):ℤ):A) * q 16 + (((-24):ℤ):A) * q 17 + (((-16):ℤ):A) * q 18)
  | 18 => t * ((((-7):ℤ):A) * q 16 + (((-1):ℤ):A) * q 17 + (((-24):ℤ):A) * q 18)
  | 19 => t * ((((-6):ℤ):A) * q 17 + (((-4):ℤ):A) * q 18 + (((-28):ℤ):A) * q 19)
  | 20 => t * ((((-7):ℤ):A) * q 19)
  | _ => 0

private def solveRow (t : ℤ) (r : ℕ → ℤ) : ℕ → ℤ :=
  let v20 := (r 20) / (1*t+7)
  let v19 := (r 19 - (16*v20)) / (12*t+72)
  let v18 := (r 18 - (7*v19)) / (5*t+30)
  let v17 := (r 17 - (168*v19)) / (5*t+25)
  let v16 := (r 16 - (6*v17 + 84*v18)) / (8*t+40)
  let v15 := (r 15 - (60*v17)) / (8*t+32)
  let v14 := (r 14 - (5*v16)) / (3*t+15)
  let v13 := (r 13 - (15*v15 + 120*v16)) / (3*t+12)
  let v12 := (r 12 - (80*v15)) / (3*t+9)
  let v11 := (r 11 - (4*v13 + 56*v14)) / (4*t+16)
  let v10 := (r 10 - (8*v12 + 40*v13)) / (4*t+12)
  let v9 := (r 9 - (24*v12)) / (4*t+8)
  let v8 := (r 8 - (3*v11)) / (1*t+4)
  let v7 := (r 7 - (9*v10 + 72*v11)) / (1*t+3)
  let v6 := (r 6 - (15*v9 + 48*v10)) / (1*t+2)
  let v5 := (r 5 - (24*v9)) / (1*t+1)
  let v4 := (r 4 - (2*v7 + 28*v8)) / (1*t+1)
  let v3 := (r 3 - (4*v6 + 20*v7)) / (1*t+1)
  let v2 := (r 2 - (6*v5 + 12*v6)) / (1*t+1)
  let v1 := (r 1 - (4*v5)) / (1*t+1)
  let v0 := (r 0) / (1*t+0)
  fun
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | 7 => v7
  | 8 => v8
  | 9 => v9
  | 10 => v10
  | 11 => v11
  | 12 => v12
  | 13 => v13
  | 14 => v14
  | 15 => v15
  | 16 => v16
  | 17 => v17
  | 18 => v18
  | 19 => v19
  | 20 => v20
  | _ => 0

set_option maxHeartbeats 1800000 in
private lemma bound_col (c d : ℤ) (hc : |c| ≤ 16) (hd : |d| ≤ 16)
    (v w : ℕ → ℤ[X]) (p : ℤ[X]) (hp0 : Small p 1)
    (hv : ∀ i : Fin 21, Small (v i.val) 1) (hw : ∀ i : Fin 21, Small (w i.val) 1) (i : ℕ) (hi : i < 21) :
    ∀ j, |(lhs (X+C c) v i - rhs (X+C d) p w i).coeff j| < (B:ℤ) := by
  interval_cases i
  · exact bound_ok (minus (scaled 1 (shifted c hc (hv 0)))
      (plus hp0 (shifted d hd (scaled (-4) (hw 1))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 1 (shifted c hc (hv 1))) (scaled 1 (hv 1))) (scaled 4 (hv 5)))
      (shifted d hd (plus (scaled (-112) (hw 0)) (scaled 32 (hw 2))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 1 (shifted c hc (hv 2))) (scaled 1 (hv 2))) (scaled 6 (hv 5))) (scaled 12 (hv 6)))
      (shifted d hd (plus (plus (plus (scaled (-168) (hw 0)) (scaled 21 (hw 1))) (scaled 64 (hw 2))) (scaled 144 (hw 3))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 1 (shifted c hc (hv 3))) (scaled 1 (hv 3))) (scaled 4 (hv 6))) (scaled 20 (hv 7)))
      (shifted d hd (plus (plus (scaled 10 (hw 2)) (scaled 64 (hw 3))) (scaled 320 (hw 4))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 1 (shifted c hc (hv 4))) (scaled 1 (hv 4))) (scaled 2 (hv 7))) (scaled 28 (hv 8)))
      (shifted d hd (plus (scaled 3 (hw 3)) (scaled 32 (hw 4))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 1 (shifted c hc (hv 5))) (scaled 1 (hv 5))) (scaled 24 (hv 9)))
      (shifted d hd (plus (plus (plus (scaled (-28) (hw 0)) (scaled 12 (hw 2))) (scaled (-24) (hw 5))) (scaled (-16) (hw 6))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 1 (shifted c hc (hv 6))) (scaled 2 (hv 6))) (scaled 15 (hv 9))) (scaled 48 (hv 10)))
      (shifted d hd (plus (plus (plus (plus (scaled 10 (hw 2)) (scaled 60 (hw 3))) (scaled (-15) (hw 5))) (scaled (-56) (hw 6))) (scaled (-96) (hw 7))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 1 (shifted c hc (hv 7))) (scaled 3 (hv 7))) (scaled 9 (hv 10))) (scaled 72 (hv 11)))
      (shifted d hd (plus (plus (plus (plus (scaled 12 (hw 3)) (scaled 140 (hw 4))) (scaled (-6) (hw 6))) (scaled (-56) (hw 7))) (scaled (-240) (hw 8))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 1 (shifted c hc (hv 8))) (scaled 4 (hv 8))) (scaled 3 (hv 11)))
      (shifted d hd (plus (plus (scaled 6 (hw 4)) (scaled (-1) (hw 7))) (scaled (-24) (hw 8))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 4 (shifted c hc (hv 9))) (scaled 8 (hv 9))) (scaled 24 (hv 12)))
      (shifted d hd (plus (plus (plus (plus (scaled 1 (hw 2)) (scaled (-6) (hw 5))) (scaled (-4) (hw 6))) (scaled (-60) (hw 9))) (scaled (-32) (hw 10))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 4 (shifted c hc (hv 10))) (scaled 12 (hv 10))) (scaled 8 (hv 12))) (scaled 40 (hv 13)))
      (shifted d hd (plus (plus (plus (plus (plus (scaled 6 (hw 3)) (scaled (-8) (hw 6))) (scaled (-24) (hw 7))) (scaled (-20) (hw 9))) (scaled (-108) (hw 10))) (scaled (-192) (hw 11))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 4 (shifted c hc (hv 11))) (scaled 16 (hv 11))) (scaled 4 (hv 13))) (scaled 56 (hv 14)))
      (shifted d hd (plus (plus (plus (plus (scaled 15 (hw 4)) (scaled (-6) (hw 7))) (scaled (-60) (hw 8))) (scaled (-6) (hw 10))) (scaled (-92) (hw 11))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 3 (shifted c hc (hv 12))) (scaled 9 (hv 12))) (scaled 80 (hv 15)))
      (shifted d hd (plus (plus (plus (scaled (-15) (hw 9)) (scaled (-8) (hw 10))) (scaled (-32) (hw 12))) (scaled (-16) (hw 13))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 3 (shifted c hc (hv 13))) (scaled 12 (hv 13))) (scaled 15 (hv 15))) (scaled 120 (hv 16)))
      (shifted d hd (plus (plus (plus (plus (scaled (-15) (hw 10)) (scaled (-48) (hw 11))) (scaled (-6) (hw 12))) (scaled (-48) (hw 13))) (scaled (-96) (hw 14))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 3 (shifted c hc (hv 14))) (scaled 15 (hv 14))) (scaled 5 (hv 16)))
      (shifted d hd (plus (plus (scaled (-7) (hw 11)) (scaled (-1) (hw 13))) (scaled (-32) (hw 14))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 8 (shifted c hc (hv 15))) (scaled 32 (hv 15))) (scaled 60 (hv 17)))
      (shifted d hd (plus (plus (plus (scaled (-8) (hw 12)) (scaled (-4) (hw 13))) (scaled (-60) (hw 15))) (scaled (-32) (hw 16))))) (by decide)
  · exact bound_ok (minus (plus (plus (plus (scaled 8 (shifted c hc (hv 16))) (scaled 40 (hv 16))) (scaled 6 (hv 17))) (scaled 84 (hv 18)))
      (shifted d hd (plus (plus (plus (scaled (-6) (hw 13)) (scaled (-24) (hw 14))) (scaled (-6) (hw 15))) (scaled (-76) (hw 16))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 5 (shifted c hc (hv 17))) (scaled 25 (hv 17))) (scaled 168 (hv 19)))
      (shifted d hd (plus (plus (plus (scaled (-15) (hw 15)) (scaled (-8) (hw 16))) (scaled (-24) (hw 17))) (scaled (-16) (hw 18))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 5 (shifted c hc (hv 18))) (scaled 30 (hv 18))) (scaled 7 (hv 19)))
      (shifted d hd (plus (plus (scaled (-7) (hw 16)) (scaled (-1) (hw 17))) (scaled (-24) (hw 18))))) (by decide)
  · exact bound_ok (minus (plus (plus (scaled 12 (shifted c hc (hv 19))) (scaled 72 (hv 19))) (scaled 16 (hv 20)))
      (shifted d hd (plus (plus (scaled (-6) (hw 17)) (scaled (-4) (hw 18))) (scaled (-28) (hw 19))))) (by decide)
  · exact bound_ok (minus (plus (scaled 1 (shifted c hc (hv 20))) (scaled 7 (hv 20)))
      (shifted d hd (scaled (-7) (hw 19)))) (by decide)

private lemma map_lhs {A R : Type} [Ring A] [Ring R] (f : A →+* R)
    (t : A) (v : ℕ → A) (i : ℕ) (hi : i < 21) :
    f (lhs t v i) = lhs (f t) (fun j => f (v j)) i := by
  interval_cases i <;> simp only [lhs, map_add, map_mul, map_intCast]

private lemma map_rhs {A R : Type} [Ring A] [Ring R] (f : A →+* R)
    (t p : A) (v : ℕ → A) (i : ℕ) (hi : i < 21) :
    f (rhs t p v i) = rhs (f t) (f p) (fun j => f (v j)) i := by
  interval_cases i <;> simp only [rhs, map_add, map_mul, map_intCast]

private def tb (k : ℕ) : ℤ := (B:ℤ) - 15 + k

private def backward : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | i+1 =>
    let k := 20-i
    solveRow (tb k) (rhs (tb (k+1)) (packed k) (backward i))

private def qrow (k i : ℕ) : ℤ :=
  if i < 21 then (if k = 0 then 0 else backward (21-k) i) else 0

private def verify (k : ℕ) : Bool :=
  good (packed k) &&
    (List.range 21).all fun i =>
      good (qrow k i) &&
        (lhs (tb k) (qrow k) i == rhs (tb (k+1)) (packed k) (qrow (k+1)) i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem verified : (List.range 21).all verify = true ∧ packed 20 ≠ 0 := by
  decide +kernel

private lemma collected (k : ℕ) (hk : k < 21) :
    good (packed k) = true ∧ ∀ i : ℕ, i < 21 →
      good (qrow k i) = true ∧ lhs (tb k) (qrow k) i =
        rhs (tb (k+1)) (packed k) (qrow (k+1)) i := by
  have hv := List.all_eq_true.mp verified.1 k (List.mem_range.mpr hk)
  simpa only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] using hv

private lemma gf (k i : ℕ) (hk : k ≤ 21) : good (qrow k i) = true := by
  by_cases hi : i < 21
  · rcases eq_or_lt_of_le hk with rfl | ht
    · have h : qrow 21 i = 0 := by simp [qrow, backward]
      rw [h]
      exact ((collected 0 (by decide)).2 0 (by decide)).1
    · exact ((collected k ht).2 i hi).1
  · rw [qrow, if_neg hi]
    exact ((collected 0 (by decide)).2 0 (by decide)).1

private lemma small_of_good (x : ℤ) (h : good x = true) : Small (poly x) 1 := by
  intro i
  rw [one_mul]
  exact (unpack x h).2.1 i

private lemma zero_decoded : poly 0 = 0 := by
  have h : good 0 = true := ((collected 0 (by decide)).2 0 (by decide)).1
  exact vanishing _ (unpack 0 h).1 (bound_ok (small_of_good _ h) (by decide))

private noncomputable def qPoly (k i : ℕ) : ℤ[X] := poly (qrow k i)

set_option maxRecDepth 3000 in
private lemma polynomial_identity (k i : ℕ) (hk : k < 21) (hi : i < 21) :
    lhs (X+C ((k:ℤ)-15)) (qPoly k) i =
      rhs (X+C (((k+1:ℕ):ℤ)-15)) (poly (packed k)) (qPoly (k+1)) i := by
  obtain ⟨h1, h2⟩ := collected k hk
  apply sub_eq_zero.mp
  refine vanishing _ ?_ (bound_col ((k:ℤ)-15) (((k+1:ℕ):ℤ)-15)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) (qPoly k) (qPoly (k+1))
    (poly (packed k)) (small_of_good _ h1)
    (fun j => small_of_good _ (gf k j.val hk.le))
    (fun j => small_of_good _ (gf (k+1) j.val hk)) i hi)
  let f := evalRingHom (B:ℤ)
  have hv (j : ℕ) (hj : j ≤ 21) : (fun l => f (qPoly j l)) = qrow j := by
    funext l
    exact (unpack _ (gf j l hj)).1
  have hx (j : ℕ) : f (X+C ((j:ℤ)-15)) = tb j := by
    change (X+C ((j:ℤ)-15)).eval (B:ℤ) = (B:ℤ)-15+j
    rw [eval_add, eval_X, eval_C]
    ring
  have hp0 : f (poly (packed k)) = packed k := (unpack _ h1).1
  rw [eval_sub, sub_eq_zero]
  change f _ = f _
  rw [map_lhs f _ _ i hi, map_rhs f _ _ _ i hi, hx, hx, hv k hk.le,
    hv (k+1) hk, hp0]
  exact (h2 i hi).2

private noncomputable def P (k : ℕ) : ℚ[X] :=
  ((poly (packed k)).map (Int.castRingHom ℚ)).comp (X+C 15)

private noncomputable def Q (n k i : ℕ) : ℚ :=
  ((qPoly k i).eval ((n:ℤ)+15) : ℤ)

private lemma ep (k : ℕ) (x : ℤ) :
    (P k).eval ((x:ℚ)-15) = ((poly (packed k)).eval x : ℤ) := by
  rw [P, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  exact eval_map_apply (Int.castRingHom ℚ) x

private lemma identity (n k i : ℕ) (hk : k < 21) (hi : i < 21) :
    lhs ((n:ℚ)+k) (Q n k) i =
      rhs ((n:ℚ)+(k+1:ℕ)) ((P k).eval (n:ℚ)) (Q n (k+1)) i := by
  let f := (Int.castRingHom ℚ).comp (evalRingHom ((n:ℤ)+15))
  have h := congrArg f (polynomial_identity k i hk hi)
  have hx (j : ℕ) : f (X+C ((j:ℤ)-15)) = (n:ℚ)+j := by
    simp [f]
  have hp0 : f (poly (packed k)) = (P k).eval (n:ℚ) := by
    have e := ep k ((n:ℤ)+15)
    push_cast at e
    rw [add_sub_cancel_right] at e
    exact e.symm
  rw [map_lhs f _ _ i hi, map_rhs f _ _ _ i hi, hx, hx, hp0] at h
  exact h

private def dot (f : ℕ → ℚ) (z : Fin 21 → ℚ) : ℚ :=
  f 0*z 0 + f 1*z 1 + f 2*z 2 + f 3*z 3 + f 4*z 4 + f 5*z 5 + f 6*z 6 + f 7*z 7 + f 8*z 8 + f 9*z 9 + f 10*z 10 + f 11*z 11 + f 12*z 12 + f 13*z 13 + f 14*z 14 + f 15*z 15 + f 16*z 16 + f 17*z 17 + f 18*z 18 + f 19*z 19 + f 20*z 20

private lemma dot_congr (f g : ℕ → ℚ) (z : Fin 21 → ℚ)
    (h : ∀ i : ℕ, i < 21 → f i = g i) : dot f z = dot g z := by
  simp only [dot, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide), h 20 (by decide)]

set_option maxHeartbeats 4000000 in
private lemma transpose_block (u v : Fin 21 → ℚ) (t p : ℚ) (q : ℕ → ℚ)
    (h : t*v 0=t*(-112*u 1-168*u 2-28*u 5) ∧
      t*v 1=-v 1+t*(-4*u 0+21*u 2) ∧
      t*v 2=-v 2+t*(32*u 1+64*u 2+10*u 3+12*u 5+10*u 6+u 9) ∧
      t*v 3=-v 3+t*(144*u 2+64*u 3+3*u 4+60*u 6+12*u 7+6*u 10) ∧
      t*v 4=-v 4+t*(320*u 3+32*u 4+140*u 7+6*u 8+15*u 11) ∧
      t*v 5=-4*v 1-6*v 2-v 5+t*(-24*u 5-15*u 6-6*u 9) ∧
      t*v 6=-12*v 2-4*v 3-2*v 6+t*(-16*u 5-56*u 6-6*u 7-4*u 9-8*u 10) ∧
      t*v 7=-20*v 3-2*v 4-3*v 7+t*(-96*u 6-56*u 7-u 8-24*u 10-6*u 11) ∧
      t*v 8=-28*v 4-4*v 8+t*(-240*u 7-24*u 8-60*u 11) ∧
      4*t*v 9=-24*v 5-15*v 6-8*v 9+t*(-60*u 9-20*u 10-15*u 12) ∧
      4*t*v 10=-48*v 6-9*v 7-12*v 10+t*(-32*u 9-108*u 10-6*u 11-8*u 12-15*u 13) ∧
      4*t*v 11=-72*v 7-3*v 8-16*v 11+t*(-192*u 10-92*u 11-48*u 13-7*u 14) ∧
      3*t*v 12=-24*v 9-8*v 10-9*v 12+t*(-32*u 12-6*u 13-8*u 15) ∧
      3*t*v 13=-40*v 10-4*v 11-12*v 13+t*(-16*u 12-48*u 13-u 14-4*u 15-6*u 16) ∧
      3*t*v 14=-56*v 11-15*v 14+t*(-96*u 13-32*u 14-24*u 16) ∧
      8*t*v 15=-80*v 12-15*v 13-32*v 15+t*(-60*u 15-6*u 16-15*u 17) ∧
      8*t*v 16=-120*v 13-5*v 14-40*v 16+t*(-32*u 15-76*u 16-8*u 17-7*u 18) ∧
      5*t*v 17=-60*v 15-6*v 16-25*v 17+t*(-24*u 17-u 18-6*u 19) ∧
      5*t*v 18=-84*v 16-30*v 18+t*(-16*u 17-24*u 18-4*u 19) ∧
      12*t*v 19=-168*v 17-7*v 18-72*v 19+t*(-28*u 19-7*u 20) ∧
      t*v 20=-16*v 19-7*v 20) :
    dot (rhs t p q) u = p*u 0 + dot (lhs t q) v := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩
  norm_num [dot, rhs, lhs]
  linear_combination -q 0 * h0 - q 1 * h1 - q 2 * h2 - q 3 * h3 - q 4 * h4 - q 5 * h5 - q 6 * h6 - q 7 * h7 - q 8 * h8 - q 9 * h9 - q 10 * h10 - q 11 * h11 - q 12 * h12 - q 13 * h13 - q 14 * h14 - q 15 * h15 - q 16 * h16 - q 17 * h17 - q 18 * h18 - q 19 * h19 - q 20 * h20

private lemma zero_left (t : ℚ) (z : Fin 21 → ℚ) :
    dot (lhs t (fun _ => 0)) z = 0 := by simp [dot, lhs]

private lemma zero_right (t p : ℚ) (z : Fin 21 → ℚ) :
    dot (rhs t p (fun _ => 0)) z = p*z 0 := by simp [dot, rhs]

private lemma endpoint (n k : ℕ) (hk : k = 0 ∨ k = 21) : Q n k = fun _ => 0 := by
  funext i
  have h : qrow k i = 0 := by rcases hk with rfl | rfl <;> simp [qrow, backward]
  rw [Q, qPoly, h, zero_decoded, eval_zero, Int.cast_zero]

private theorem elimination : FCC8Interface.H2 := by
  refine ⟨(fun i => P i.val), ?_, ?_, ?_⟩
  · intro i
    have h := (unpack _ (collected i.val i.isLt).1).2.2
    change (P i.val).natDegree ≤ 109
    rw [P, natDegree_comp, natDegree_X_add_C, mul_one]
    exact natDegree_map_le.trans h
  · intro hp0
    change P 20 = 0 at hp0
    have h := ep 20 B
    rw [hp0, eval_zero, (unpack _ (collected 20 (by decide)).1).1] at h
    exact verified.2 (by exact_mod_cast h.symm)
  · intro n z h
    let S := fun k : ℕ => dot (lhs ((n:ℚ)+k) (Q n k)) (z k)
    have hstep (k : ℕ) (hk : k < 21) : S k = (P k).eval (n:ℚ) * z k 0 + S (k+1) := by
      dsimp only [S]
      rw [dot_congr _ _ _ (fun i hi => identity n k i hk hi)]
      by_cases ht : k < 20
      · have he := transpose_block (z k) (z (k+1)) (↑(n+k+1 : ℕ)) ((P k).eval (n:ℚ))
          (Q n (k+1)) (h k ht)
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he
      · rw [endpoint n (k+1) (Or.inr (by omega)), zero_right, zero_left, add_zero]
    change (∑ i : Fin 21, (P i.val).eval (n:ℚ) * z i.val 0) = 0
    calc
      _ = ∑ i ∈ Finset.range 21, (P i).eval (n:ℚ) * z i 0 := Fin.sum_univ_eq_sum_range (fun i => (P i).eval (n:ℚ) * z i 0) 21
      _ = ∑ i ∈ Finset.range 21, (S i - S (i+1)) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hstep i (Finset.mem_range.mp hi), add_sub_cancel_right]
      _ = S 0 - S 21 := Finset.sum_range_sub' _ _
      _ = 0 := by
        dsimp only [S]
        rw [endpoint n 0 (Or.inl rfl), endpoint n 21 (Or.inr rfl), zero_left,
          zero_left, sub_self]

end FCC8Certificate



theorem OMA.solution : type_of% @OMA.S_oeis_a271671.main := FCC8Interface.main FCCEight.h1_eight FCC8Certificate.elimination

