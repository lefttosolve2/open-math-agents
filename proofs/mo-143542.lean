/-
Copyright 2026 Open Math Agents.
Constructive proof of MathOverflow 143542: On a characterisation of regular D-modules.
Source: https://mathoverflow.net/questions/143542/on-a-characterisation-of-regular-d-modules
-/

import OMAStatements.S_mo_143542

namespace OMA.P_mo_143542

open OMA.S_mo_143542

/-! ### Section 1: Rational Arithmetic & Finite Sum Helpers -/

private theorem rat_natCast_add (a b : Nat) :
    ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact Rat.intCast_add a b

private theorem rat_natCast_succ_ne_zero (n : Nat) :
    ((n + 1 : Nat) : Rat) ≠ 0 := by
  intro h
  have h1 : (((n + 1 : Nat) : Int) : Rat) = (0 : Rat) := h
  have h2 : ((n + 1 : Nat) : Int) = 0 := by
    have := congrArg Rat.num h1
    exact this
  omega

private theorem rat_mul_div_cancel_left {a b : Rat} (hb : b ≠ 0) :
    b * (a / b) = a := by
  rw [Rat.mul_comm, Rat.div_mul_cancel hb]

private theorem rat_mul_eq_zero_right {a b : Rat} (ha : a ≠ 0) (hab : a * b = 0) :
    b = 0 := by
  have h := congrArg (fun x => a⁻¹ * x) hab
  rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_zero] at h
  exact h

private theorem rat_sub_eq_zero_iff (a b : Rat) :
    a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro h
    rw [h, Rat.sub_self]

private def ratSum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | m + 1, h => ratSum m h + h m

private theorem ratSum_congr (m : Nat) {h1 h2 : Nat → Rat}
    (heq : ∀ k : Nat, k < m → h1 k = h2 k) :
    ratSum m h1 = ratSum m h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [ratSum]
    rw [ih (fun k hk => heq k (Nat.lt_succ_of_lt hk)), heq m (Nat.lt_succ_self m)]

private theorem ratSum_add (m : Nat) (h1 h2 : Nat → Rat) :
    ratSum m (fun k => h1 k + h2 k) = ratSum m h1 + ratSum m h2 := by
  induction m with
  | zero => exact (Rat.add_zero 0).symm
  | succ m ih =>
    dsimp only [ratSum]
    rw [ih, Rat.add_assoc, ← Rat.add_assoc (ratSum m h2), Rat.add_comm (ratSum m h2),
        Rat.add_assoc (h1 m), ← Rat.add_assoc]

private theorem ratSum_mul_left (m : Nat) (c : Rat) (h : Nat → Rat) :
    c * ratSum m h = ratSum m (fun k => c * h k) := by
  induction m with
  | zero => exact Rat.mul_zero c
  | succ m ih =>
    dsimp only [ratSum]
    rw [Rat.mul_add, ih]

private theorem ratSum_mul_right (m : Nat) (h : Nat → Rat) (c : Rat) :
    ratSum m h * c = ratSum m (fun k => h k * c) := by
  induction m with
  | zero => exact Rat.zero_mul c
  | succ m ih =>
    dsimp only [ratSum]
    rw [Rat.add_mul, ih]

private theorem ratSum_shift (m : Nat) (h : Nat → Rat) :
    ratSum (m + 1) h = h 0 + ratSum m (fun k => h (k + 1)) := by
  induction m with
  | zero =>
    dsimp only [ratSum]
    rw [Rat.zero_add, Rat.add_zero]
  | succ m ih =>
    change ratSum (m + 1) h + h (m + 1) = h 0 + (ratSum m (fun k => h (k + 1)) + h (m + 1))
    rw [ih, Rat.add_assoc]

private theorem ratSum_rev (n : Nat) (h : Nat → Rat) :
    ratSum (n + 1) (fun k => h (n - k)) = ratSum (n + 1) h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratSum_shift (n + 1) (fun k => h (n + 1 - k))]
    have h0 : n + 1 - 0 = n + 1 := Nat.sub_zero (n + 1)
    rw [h0]
    have htail : ratSum (n + 1) (fun k => h (n + 1 - (k + 1))) = ratSum (n + 1) (fun k => h (n - k)) := by
      apply ratSum_congr
      intro k _
      rw [Nat.succ_sub_succ]
    rw [htail, ih, Rat.add_comm]
    rfl

private theorem ratSum_triangle (n : Nat) (F : Nat → Nat → Rat) :
    ratSum (n + 1) (fun i => ratSum (n - i + 1) (fun j => F i j)) =
    ratSum (n + 1) (fun s => ratSum (s + 1) (fun i => F i (s - i))) := by
  induction n with
  | zero =>
    dsimp only [ratSum]
    rw [Nat.sub_self]
    rfl
  | succ n ih =>
    have h1 : ratSum (n + 2) (fun i => ratSum (n + 1 - i + 1) (fun j => F i j)) =
        ratSum (n + 1) (fun i => ratSum (n - i + 1) (fun j => F i j) + F i (n + 1 - i)) +
        F (n + 1) 0 := by
      change ratSum (n + 1) (fun i => ratSum (n + 1 - i + 1) (fun j => F i j)) +
          ratSum (n + 1 - (n + 1) + 1) (fun j => F (n + 1) j) = _
      have hlast : ratSum (n + 1 - (n + 1) + 1) (fun j => F (n + 1) j) = F (n + 1) 0 := by
        rw [Nat.sub_self]
        dsimp only [ratSum]
        exact Rat.zero_add _
      rw [hlast]
      congr 1
      apply ratSum_congr
      intro i hi
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub]
      rfl
    rw [h1, ratSum_add, ih, Rat.add_assoc]
    change _ = ratSum (n + 1) (fun s => ratSum (s + 1) (fun i => F i (s - i))) +
      (ratSum (n + 1) (fun i => F i (n + 1 - i)) + F (n + 1) (n + 1 - (n + 1)))
    rw [Nat.sub_self]

/-! ### Section 2: Cauchy Product, Leibniz Rule & Endomorphism Complex -/

private theorem cauchyMul_go_eq (f g : Nat → Rat) (n : Nat) :
    ∀ (k : Nat) (acc : Rat),
      cauchyMul.go f g n k acc = acc + ratSum (k + 1) (fun j => f j * g (n - j)) := by
  intro k
  induction k with
  | zero =>
    intro acc
    dsimp only [cauchyMul.go, ratSum]
    rw [Rat.zero_add, Nat.sub_zero]
  | succ k ih =>
    intro acc
    dsimp only [cauchyMul.go]
    rw [ih]
    dsimp only [ratSum]
    rw [Rat.add_assoc, Rat.add_comm (f (k + 1) * g (n - (k + 1))), ← Rat.add_assoc]

private theorem cauchyMul_eq_ratSum (f g : Nat → Rat) (n : Nat) :
    cauchyMul f g n = ratSum (n + 1) (fun j => f j * g (n - j)) := by
  dsimp only [cauchyMul]
  rw [cauchyMul_go_eq, Rat.zero_add]

private theorem cauchyMul_comm (f g : Nat → Rat) (n : Nat) :
    cauchyMul f g n = cauchyMul g f n := by
  rw [cauchyMul_eq_ratSum, cauchyMul_eq_ratSum, ← ratSum_rev n (fun j => g j * f (n - j))]
  apply ratSum_congr
  intro k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Rat.mul_comm]

private theorem cauchyMul_assoc (a b c : Nat → Rat) (n : Nat) :
    cauchyMul a (cauchyMul b c) n = cauchyMul (cauchyMul a b) c n := by
  rw [cauchyMul_eq_ratSum, cauchyMul_eq_ratSum]
  have hl : ratSum (n + 1) (fun i => a i * cauchyMul b c (n - i)) =
      ratSum (n + 1) (fun i => ratSum (n - i + 1) (fun j => a i * (b j * c (n - i - j)))) := by
    apply ratSum_congr
    intro i _
    rw [cauchyMul_eq_ratSum, ratSum_mul_left]
  have hr : ratSum (n + 1) (fun s => cauchyMul a b s * c (n - s)) =
      ratSum (n + 1) (fun s => ratSum (s + 1) (fun i => (a i * b (s - i)) * c (n - s))) := by
    apply ratSum_congr
    intro s _
    rw [cauchyMul_eq_ratSum, ratSum_mul_right]
  rw [hl, hr, ratSum_triangle]
  apply ratSum_congr
  intro s hs
  apply ratSum_congr
  intro i hi
  have hsub : n - i - (s - i) = n - s := by omega
  rw [hsub, Rat.mul_assoc]

private theorem cauchyMul_const (c : Rat) (u : Nat → Rat) (n : Nat) :
    cauchyMul (qPolyConst c).coeff u n = c * u n := by
  rw [cauchyMul_eq_ratSum, ratSum_shift]
  have h0 : (qPolyConst c).coeff 0 * u (n - 0) = c * u n := by
    rw [Nat.sub_zero]; rfl
  rw [h0]
  have hrest : ratSum n (fun k => (qPolyConst c).coeff (k + 1) * u (n - (k + 1))) = 0 := by
    have hzero : ∀ m : Nat, ratSum m (fun _ => (0 : Rat)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [ratSum]; rw [ih, Rat.add_zero]
    rw [← hzero n]
    apply ratSum_congr
    intro k _
    change (0 : Rat) * u (n - (k + 1)) = 0
    exact Rat.zero_mul _
  rw [hrest, Rat.add_zero]

private theorem seriesDeriv_cauchyMul (g f : Nat → Rat) (n : Nat) :
    seriesDeriv (cauchyMul g f) n =
    cauchyMul (seriesDeriv g) f n + cauchyMul g (seriesDeriv f) n := by
  dsimp only [seriesDeriv]
  rw [cauchyMul_eq_ratSum, ratSum_mul_left]
  have hsplit : ratSum (n + 2) (fun k => ((n + 1 : Nat) : Rat) * (g k * f (n + 1 - k))) =
      ratSum (n + 2) (fun k => ((k : Rat) * g k) * f (n + 1 - k) +
        g k * (((n + 1 - k : Nat) : Rat) * f (n + 1 - k))) := by
    apply ratSum_congr
    intro k hk
    have hsum : n + 1 = k + (n + 1 - k) := by omega
    have hcast : ((n + 1 : Nat) : Rat) = (k : Rat) + ((n + 1 - k : Nat) : Rat) := by
      rw [← rat_natCast_add, ← hsum]
    rw [hcast, Rat.add_mul]
    congr 1
    · rw [Rat.mul_assoc]
    · rw [← Rat.mul_assoc, Rat.mul_comm ((n + 1 - k : Nat) : Rat) (g k), Rat.mul_assoc]
  rw [hsplit, ratSum_add]
  congr 1
  · rw [ratSum_shift (n + 1)]
    have h0 : ((0 : Nat) : Rat) * g 0 * f (n + 1 - 0) = 0 := by
      change (0 : Rat) * g 0 * f (n + 1 - 0) = 0
      rw [Rat.zero_mul, Rat.zero_mul]
    rw [h0, Rat.zero_add, cauchyMul_eq_ratSum]
    apply ratSum_congr
    intro k _
    rw [Nat.succ_sub_succ]
    rfl
  · change ratSum (n + 1) (fun k => g k * (((n + 1 - k : Nat) : Rat) * f (n + 1 - k))) +
        g (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * f (n + 1 - (n + 1))) =
        cauchyMul g (seriesDeriv f) n
    have hlast : g (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * f (n + 1 - (n + 1))) = 0 := by
      rw [Nat.sub_self]
      change g (n + 1) * ((0 : Rat) * f 0) = 0
      rw [Rat.zero_mul, Rat.mul_zero]
    rw [hlast, Rat.add_zero, cauchyMul_eq_ratSum]
    apply ratSum_congr
    intro k hk
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub]
    rfl

private theorem cauchyMul_sub_right (g u v : Nat → Rat) (n : Nat) :
    cauchyMul g (seriesSub u v) n = cauchyMul g u n - cauchyMul g v n := by
  rw [cauchyMul_eq_ratSum, cauchyMul_eq_ratSum, cauchyMul_eq_ratSum]
  have h : ratSum (n + 1) (fun j => g j * (u (n - j) - v (n - j))) +
      ratSum (n + 1) (fun j => g j * v (n - j)) =
      ratSum (n + 1) (fun j => g j * u (n - j)) := by
    rw [← ratSum_add]
    apply ratSum_congr
    intro j _
    rw [← Rat.mul_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  have h1 := congrArg (fun x => x - ratSum (n + 1) (fun j => g j * v (n - j))) h
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
  exact h1

private theorem endomorphism_leibniz (M : Rank1DMod) (g f : QPoly) (n : Nat) :
    seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
    (qPolyMul (polyDeriv g) f).coeff n := by
  dsimp only [seriesSub, dmodNabla, qPolyMul, polyDeriv]
  rw [seriesDeriv_cauchyMul, cauchyMul_sub_right]
  have hcomm : cauchyMul M.conn.coeff (cauchyMul g.coeff f.coeff) n =
      cauchyMul g.coeff (cauchyMul M.conn.coeff f.coeff) n := by
    have hmg : cauchyMul M.conn.coeff g.coeff = cauchyMul g.coeff M.conn.coeff :=
      funext (cauchyMul_comm M.conn.coeff g.coeff)
    rw [cauchyMul_assoc, hmg, ← cauchyMul_assoc]
  rw [hcomm]
  -- (A + B - C) - (B - C) = A
  have halg : ∀ A B C : Rat, (A + B - C) - (B - C) = A := by
    intro A B C
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.add_assoc,
        ← Rat.add_assoc (-C), Rat.add_comm (-C), Rat.add_assoc (-B),
        Rat.neg_add_cancel, Rat.add_zero, Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero]
  exact halg _ _ _

private theorem algebraicEnd_iff_const (g : QPoly) :
    IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n := by
  constructor
  · intro hg
    refine ⟨g.coeff 0, fun n => ?_⟩
    cases n with
    | zero => rfl
    | succ k =>
      have hk := hg k
      dsimp only [polyDeriv, seriesDeriv] at hk
      exact rat_mul_eq_zero_right (rat_natCast_succ_ne_zero k) hk
  · rintro ⟨c, hc⟩ n
    dsimp only [polyDeriv, seriesDeriv]
    rw [hc (n + 1)]
    change ((n + 1 : Nat) : Rat) * 0 = 0
    exact Rat.mul_zero _

private theorem polyDeriv_surj (q : QPoly) :
    ∃ p : QPoly, ∀ n : Nat, (polyDeriv p).coeff n = q.coeff n := by
  let p : QPoly := {
    coeff := fun n =>
      match n with
      | 0 => 0
      | k + 1 => q.coeff k / ((k + 1 : Nat) : Rat)
    bound := q.bound + 1
    vanish := fun n hn => by
      cases n with
      | zero => rfl
      | succ k =>
        dsimp only
        rw [q.vanish k (by omega)]
        rw [Rat.div_def, Rat.zero_mul]
  }
  refine ⟨p, fun n => ?_⟩
  dsimp only [polyDeriv, seriesDeriv, p]
  exact rat_mul_div_cancel_left (rat_natCast_succ_ne_zero n)

/-! ### Section 3: Counterexample — The Exponential D-Module M = (Q[z], d/dz - 1) -/

private def expDMod : Rank1DMod where
  conn := qPolyConst 1

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem rat_natFact_ne_zero (n : Nat) : ((natFact n : Nat) : Rat) ≠ 0 := by
  have hpos := natFact_pos n
  have h : ∃ k, natFact n = k + 1 := ⟨natFact n - 1, by omega⟩
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact rat_natCast_succ_ne_zero k

private theorem rat_natCast_mul (a b : Nat) :
    ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  exact Rat.intCast_mul a b

private def expSeries (n : Nat) : Rat :=
  1 / ((natFact n : Nat) : Rat)

private theorem expDMod_nabla_eq (u : Nat → Rat) (n : Nat) :
    dmodNabla expDMod u n = ((n + 1 : Nat) : Rat) * u (n + 1) - u n := by
  dsimp only [dmodNabla, expDMod, seriesSub, seriesDeriv]
  rw [cauchyMul_const, Rat.one_mul]

private theorem expSeries_horizontal : IsHorizontal expDMod expSeries := by
  intro n
  rw [expDMod_nabla_eq]
  dsimp only [expSeries, natFact]
  rw [rat_natCast_mul]
  have h1 : ((n + 1 : Nat) : Rat) * (1 / (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat))) =
      1 / ((natFact n : Nat) : Rat) := by
    have hn : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_succ_ne_zero n
    have hf : ((natFact n : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero n
    have hmul : (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat)) *
        (1 / (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat))) = 1 :=
      rat_mul_div_cancel_left (fun h => hf (rat_mul_eq_zero_right hn h))
    have hdiv := congrArg (fun x => x / ((natFact n : Nat) : Rat)) hmul
    have hrearr : (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat)) *
        (1 / (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat))) =
        (((n + 1 : Nat) : Rat) * (1 / (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat)))) *
        ((natFact n : Nat) : Rat) := by
      rw [Rat.mul_assoc, Rat.mul_comm ((natFact n : Nat) : Rat), ← Rat.mul_assoc]
    rw [hrearr, Rat.mul_div_cancel hf] at hdiv
    exact hdiv
  rw [h1, Rat.sub_self]

private def expAntideriv (v : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => (expAntideriv v n + v n) / ((n + 1 : Nat) : Rat)

private theorem expDMod_hasIsoDeRhamEnd : HasIsoDeRhamEnd expDMod := by
  refine ⟨polyDeriv_surj, ?_, ?_, ?_⟩
  · -- H^1(DR(expDMod)) = 0
    intro v
    refine ⟨expAntideriv v, fun n => ?_⟩
    rw [expDMod_nabla_eq]
    dsimp only [expAntideriv]
    rw [rat_mul_div_cancel_left (rat_natCast_succ_ne_zero n),
        Rat.sub_eq_add_neg, Rat.add_comm (expAntideriv v n), Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero]
  · -- H^0(DR(expDMod)) = Q * expSeries
    refine ⟨expSeries, expSeries_horizontal, ⟨0, ?_⟩, ?_⟩
    · change (1 : Rat) / (1 : Rat) ≠ 0
      intro h
      have h1 : (1 : Rat) / (1 : Rat) = 1 := by
        rw [← Rat.one_mul (1 / 1), rat_mul_div_cancel_left (by decide)]
      rw [h1] at h
      exact absurd h (by decide)
    · intro u hu
      refine ⟨u 0, fun n => ?_⟩
      induction n with
      | zero =>
        dsimp only [seriesSmul, expSeries, natFact]
        have h1 : (1 : Rat) / ((1 : Nat) : Rat) = 1 := by
          have := rat_mul_div_cancel_left (a := (1 : Rat)) (b := (1 : Rat)) (by decide)
          rw [Rat.one_mul] at this
          exact this
        rw [h1, Rat.mul_one]
      | succ n ih =>
        have hstep := (rat_sub_eq_zero_iff _ _).mp (by rw [← expDMod_nabla_eq]; exact hu n)
        have hstep_e := (rat_sub_eq_zero_iff _ _).mp (by rw [← expDMod_nabla_eq]; exact expSeries_horizontal n)
        dsimp only [seriesSmul] at ih ⊢
        rw [ih, ← hstep_e, ← Rat.mul_assoc, Rat.mul_comm (u 0), Rat.mul_assoc] at hstep
        have hmul_inv := congrArg (fun x => (((n + 1 : Nat) : Rat))⁻¹ * x) hstep
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm _ ((n + 1 : Nat) : Rat),
            Rat.mul_inv_cancel _ (rat_natCast_succ_ne_zero n), Rat.one_mul, Rat.one_mul] at hmul_inv
        exact hmul_inv
  · -- Unique algebraic endomorphism for every scalar c in Q
    intro c
    refine ⟨qPolyConst c, (algebraicEnd_iff_const _).mpr ⟨c, fun _ => rfl⟩, ?_, ?_⟩
    · intro u _ n
      exact cauchyMul_const c u n
    · intro g' hg' hact n
      obtain ⟨c', hc'⟩ := (algebraicEnd_iff_const g').mp hg'
      have h0 := hact expSeries expSeries_horizontal 0
      have hge : cauchyMul g'.coeff expSeries 0 = c' * expSeries 0 := by
        have hq : g'.coeff = (qPolyConst c').coeff := funext hc'
        rw [hq, cauchyMul_const]
      rw [hge] at h0
      dsimp only [seriesSmul] at h0
      have he0 : expSeries 0 = 1 := by
        dsimp only [expSeries, natFact]
        have := rat_mul_div_cancel_left (a := (1 : Rat)) (b := (1 : Rat)) (by decide)
        rw [Rat.one_mul] at this
        exact this
      rw [he0, Rat.mul_one, Rat.mul_one] at h0
      rw [hc' n, h0]

private theorem expDMod_theta_coeff (f : QLaur) (k : Int) :
    (dmodThetaInfty expDMod f).coeff k = (k : Rat) * f.coeff k + f.coeff (k + 1) := by
  dsimp only [dmodThetaInfty, expDMod, qPolyConst, laurMulPolyInv, laurMulPolyInv.go,
    laurAdd, laurLogDeriv, laurSmul, laurShiftNeg]
  rw [Rat.zero_add, Rat.one_mul]
  rfl

private theorem exists_min_nonzero_laur (f : QLaur) (k0 : Int) (hk0 : f.coeff k0 ≠ 0) :
    ∃ v : Int, f.coeff v ≠ 0 ∧ ∀ k : Int, k < v → f.coeff k = 0 := by
  have hge : f.valBound ≤ k0 := by
    by_cases h : k0 < f.valBound
    · exact absurd (f.vanishBelow k0 h) hk0
    · omega
  suffices ∀ (d : Nat) (k : Int),
      k = f.valBound + (d : Int) → f.coeff k ≠ 0 →
      ∃ v : Int, f.coeff v ≠ 0 ∧ ∀ j : Int, j < v → f.coeff j = 0 by
    exact this (k0 - f.valBound).toNat k0 (by omega) hk0
  intro d
  induction d with
  | zero =>
    intro k hk hne
    refine ⟨k, hne, fun j hj => f.vanishBelow j (by omega)⟩
  | succ d ih =>
    intro k hk hne
    -- Check if there is any strictly smaller nonzero coefficient in [valBound, valBound + d]
    have hsearch : ∀ (m : Nat),
        (∃ r : Nat, r < m ∧ f.coeff (f.valBound + (r : Int)) ≠ 0) ∨
        (∀ r : Nat, r < m → f.coeff (f.valBound + (r : Int)) = 0) := by
      intro m
      induction m with
      | zero => exact Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
      | succ m ihm =>
        cases ihm with
        | inl h =>
          obtain ⟨r, hr, hnz⟩ := h
          exact Or.inl ⟨r, Nat.lt_succ_of_lt hr, hnz⟩
        | inr h =>
          by_cases hm : f.coeff (f.valBound + (m : Int)) = 0
          · refine Or.inr (fun r hr => ?_)
            by_cases hlt : r < m
            · exact h r hlt
            · have hrm : r = m := by omega
              rw [hrm]; exact hm
          · exact Or.inl ⟨m, Nat.lt_succ_self m, hm⟩
    cases hsearch (d + 1) with
    | inl hex =>
      obtain ⟨r, hr, hnz⟩ := hex
      -- Find minimal r <= d by descending or strong induction; use ih? No, just recurse on a helper!
      -- Actually, even simpler: extract minimal r directly via Nat induction!
      have hmin : ∀ (m : Nat), (∃ r : Nat, r < m ∧ f.coeff (f.valBound + (r : Int)) ≠ 0) →
          ∃ r : Nat, r < m ∧ f.coeff (f.valBound + (r : Int)) ≠ 0 ∧
            ∀ s : Nat, s < r → f.coeff (f.valBound + (s : Int)) = 0 := by
        intro m
        induction m with
        | zero => rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
        | succ m ihm =>
          intro h
          cases hsearch m with
          | inl hm =>
            obtain ⟨r, hr, hnz', hprev⟩ := ihm hm
            exact ⟨r, Nat.lt_succ_of_lt hr, hnz', hprev⟩
          | inr hm =>
            obtain ⟨r, hr, hnz'⟩ := h
            have hrm : r = m := by
              by_cases hlt : r < m
              · exact absurd (hm r hlt) hnz'
              · omega
            rw [hrm] at hnz'
            exact ⟨m, Nat.lt_succ_self m, hnz', hm⟩
      obtain ⟨r, _, hnz', hprev⟩ := hmin (d + 1) ⟨r, hr, hnz⟩
      refine ⟨f.valBound + (r : Int), hnz', fun j hj => ?_⟩
      by_cases hlt : j < f.valBound
      · exact f.vanishBelow j hlt
      · have hj' : j = f.valBound + ((j - f.valBound).toNat : Int) := by omega
        rw [hj']
        exact hprev (j - f.valBound).toNat (by omega)
    | inr hall =>
      refine ⟨k, hne, fun j hj => ?_⟩
      by_cases hlt : j < f.valBound
      · exact f.vanishBelow j hlt
      · have hj' : j = f.valBound + ((j - f.valBound).toNat : Int) := by omega
        rw [hj']
        exact hall (j - f.valBound).toNat (by omega)

private theorem expDMod_not_regular : ¬ IsRegularAtInfty expDMod := by
  rintro ⟨f, B, ⟨k0, hk0⟩, hB⟩
  obtain ⟨v, hv_ne, hv_min⟩ := exists_min_nonzero_laur f k0 hk0
  have hiter : ∀ m : Nat,
      (iterateTheta expDMod m f).coeff (v - (m : Int)) ≠ 0 ∧
      ∀ k : Int, k < v - (m : Int) → (iterateTheta expDMod m f).coeff k = 0 := by
    intro m
    induction m with
    | zero =>
      have h0 : v - ((0 : Nat) : Int) = v := by omega
      rw [h0]
      exact ⟨hv_ne, hv_min⟩
    | succ m ih =>
      obtain ⟨ih_ne, ih_min⟩ := ih
      constructor
      · dsimp only [iterateTheta]
        rw [expDMod_theta_coeff]
        have h1 : v - ((m + 1 : Nat) : Int) < v - (m : Int) := by omega
        have h2 : v - ((m + 1 : Nat) : Int) + 1 = v - (m : Int) := by omega
        rw [ih_min _ h1, Rat.mul_zero, Rat.zero_add, h2]
        exact ih_ne
      · intro k hk
        dsimp only [iterateTheta]
        rw [expDMod_theta_coeff]
        have h1 : k < v - (m : Int) := by omega
        have h2 : k + 1 < v - (m : Int) := by omega
        rw [ih_min k h1, ih_min (k + 1) h2, Rat.mul_zero, Rat.add_zero]
  let m : Nat := (v - B + 1).toNat
  have hlt : v - (m : Int) < B := by omega
  exact (hiter m).1 (hB m (v - (m : Int)) hlt)

/-! ### Section 4: Positive Regular Witness — The Trivial D-Module M0 = (Q[z], d/dz) -/

private def trivDMod : Rank1DMod where
  conn := qPolyConst 0

private theorem trivDMod_nabla_eq (u : Nat → Rat) (n : Nat) :
    dmodNabla trivDMod u n = ((n + 1 : Nat) : Rat) * u (n + 1) := by
  dsimp only [dmodNabla, trivDMod, seriesSub, seriesDeriv]
  rw [cauchyMul_const, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem trivDMod_hasIsoDeRhamEnd : HasIsoDeRhamEnd trivDMod := by
  refine ⟨polyDeriv_surj, ?_, ?_, ?_⟩
  · -- H^1(DR(trivDMod)) = 0
    intro v
    refine ⟨fun n => match n with | 0 => 0 | k + 1 => v k / ((k + 1 : Nat) : Rat), fun n => ?_⟩
    rw [trivDMod_nabla_eq]
    exact rat_mul_div_cancel_left (rat_natCast_succ_ne_zero n)
  · -- H^0(DR(trivDMod)) = Q * 1
    refine ⟨(qPolyConst 1).coeff, ?_, ⟨0, by decide⟩, ?_⟩
    · intro n
      rw [trivDMod_nabla_eq]
      change ((n + 1 : Nat) : Rat) * 0 = 0
      exact Rat.mul_zero _
    · intro u hu
      refine ⟨u 0, fun n => ?_⟩
      cases n with
      | zero =>
        dsimp only [seriesSmul, qPolyConst]
        exact (Rat.mul_one _).symm
      | succ k =>
        dsimp only [seriesSmul, qPolyConst]
        rw [Rat.mul_zero]
        have hk := hu k
        rw [trivDMod_nabla_eq] at hk
        exact rat_mul_eq_zero_right (rat_natCast_succ_ne_zero k) hk
  · -- Unique algebraic endomorphism for every scalar c in Q
    intro c
    refine ⟨qPolyConst c, (algebraicEnd_iff_const _).mpr ⟨c, fun _ => rfl⟩, ?_, ?_⟩
    · intro u _ n
      exact cauchyMul_const c u n
    · intro g' hg' hact n
      obtain ⟨c', hc'⟩ := (algebraicEnd_iff_const g').mp hg'
      have hconst1 : IsHorizontal trivDMod (qPolyConst 1).coeff := by
        intro k
        rw [trivDMod_nabla_eq]
        change ((k + 1 : Nat) : Rat) * 0 = 0
        exact Rat.mul_zero _
      have h0 := hact (qPolyConst 1).coeff hconst1 0
      have hge : cauchyMul g'.coeff (qPolyConst 1).coeff 0 = c' * (qPolyConst 1).coeff 0 := by
        have hq : g'.coeff = (qPolyConst c').coeff := funext hc'
        rw [hq, cauchyMul_const]
      rw [hge] at h0
      dsimp only [seriesSmul, qPolyConst] at h0
      rw [Rat.mul_one, Rat.mul_one] at h0
      rw [hc' n, h0]

private theorem trivDMod_theta_coeff (f : QLaur) (k : Int) :
    (dmodThetaInfty trivDMod f).coeff k = (k : Rat) * f.coeff k := by
  dsimp only [dmodThetaInfty, trivDMod, qPolyConst, laurMulPolyInv, laurMulPolyInv.go,
    laurAdd, laurLogDeriv, laurSmul, laurShiftNeg]
  rw [Rat.zero_mul, Rat.zero_add, Rat.add_zero]

private theorem trivDMod_regular : IsRegularAtInfty trivDMod := by
  let f1 : QLaur := {
    coeff := fun k => if k = 0 then 1 else 0
    valBound := 0
    vanishBelow := fun k hk => by
      have hne : k ≠ 0 := by omega
      rw [if_neg hne]
  }
  refine ⟨f1, 0, ⟨0, by decide⟩, ?_⟩
  intro m
  induction m with
  | zero =>
    intro k hk
    exact f1.vanishBelow k hk
  | succ m ih =>
    intro k hk
    dsimp only [iterateTheta]
    rw [trivDMod_theta_coeff, ih k hk, Rat.mul_zero]

/-! ### Section 5: Main Theorem Assembly -/

private theorem main_proof :
    (∃ M : Rank1DMod,
      HasIsoDeRhamEnd M ∧ ¬ IsRegularAtInfty M) ∧
    (∃ M0 : Rank1DMod,
      HasIsoDeRhamEnd M0 ∧ IsRegularAtInfty M0) ∧
    (∀ (M : Rank1DMod) (g f : QPoly) (n : Nat),
      seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
      (qPolyMul (polyDeriv g) f).coeff n) ∧
    (∀ (g : QPoly), IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n) ∧
    (∀ (q : QPoly), ∃ p : QPoly, ∀ n : Nat, (polyDeriv p).coeff n = q.coeff n) :=
  ⟨⟨expDMod, expDMod_hasIsoDeRhamEnd, expDMod_not_regular⟩,
   ⟨trivDMod, trivDMod_hasIsoDeRhamEnd, trivDMod_regular⟩,
   endomorphism_leibniz,
   algebraicEnd_iff_const,
   polyDeriv_surj⟩

end OMA.P_mo_143542

theorem OMA.solution : type_of% @OMA.S_mo_143542.main :=
  OMA.P_mo_143542.main_proof
