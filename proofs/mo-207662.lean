import OMAStatements.S_mo_207662

/-!
# Proof of Indecomposable Classes on a Del Pezzo Surface (mo-207662)

Zero extra imports beyond `OMAStatements.S_mo_207662`, fully constructive
(zero `Classical.choice`).
-/

namespace OMA.S_mo_207662

private theorem dpClass_ext {k : Nat} {β γ : DPClass k}
    (hn : β.n = γ.n) (hm : ∀ i, β.m i = γ.m i) : β = γ := by
  cases β
  cases γ
  simp only at hn hm
  subst hn
  congr
  exact funext hm

/-! ## Finite Integer Sum Identities and Cauchy–Schwarz -/

private theorem finIntSum_add : ∀ (k : Nat) (f g : Fin k → Int),
    finIntSum k (fun i => f i + g i) = finIntSum k f + finIntSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [finIntSum]
      rw [finIntSum_add k]
      ring

private theorem finIntSum_sub : ∀ (k : Nat) (f g : Fin k → Int),
    finIntSum k (fun i => f i - g i) = finIntSum k f - finIntSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [finIntSum]
      rw [finIntSum_sub k]
      ring

private theorem finIntSum_const : ∀ (k : Nat) (c : Int),
    finIntSum k (fun _ => c) = (k : Int) * c
  | 0, _ => by simp [finIntSum]
  | k + 1, c => by
      simp only [finIntSum]
      rw [finIntSum_const k c]
      push_cast
      ring

private theorem finIntSum_mul_left : ∀ (k : Nat) (c : Int) (f : Fin k → Int),
    finIntSum k (fun i => c * f i) = c * finIntSum k f
  | 0, _, _ => by simp [finIntSum]
  | k + 1, c, f => by
      simp only [finIntSum]
      rw [finIntSum_mul_left k c]
      ring

private theorem finIntSum_nonneg : ∀ (k : Nat) (f : Fin k → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finIntSum k f
  | 0, _, _ => le_refl 0
  | k + 1, f, hf => by
      simp only [finIntSum]
      have h1 : 0 ≤ finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
        finIntSum_nonneg k _ (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf ⟨k, Nat.lt_succ_self k⟩
      omega

private theorem finIntSum_eq_zero_of_nonneg : ∀ (k : Nat) (f : Fin k → Int),
    (∀ i, 0 ≤ f i) → finIntSum k f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, f, hf, h0, i => by
      simp only [finIntSum] at h0
      have h1 : 0 ≤ finIntSum k (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) :=
        finIntSum_nonneg k _ (fun j => hf ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf ⟨k, Nat.lt_succ_self k⟩
      have hsum0 : finIntSum k (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by omega
      have hlast0 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      if hi : i.1 < k then
        have ih := finIntSum_eq_zero_of_nonneg k
          (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (fun j => hf ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hsum0 ⟨i.1, hi⟩
        exact ih
      else
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact hlast0

private theorem finIntSum_even : ∀ (k : Nat) (f : Fin k → Int),
    (∀ i, 2 ∣ f i) → 2 ∣ finIntSum k f
  | 0, _, _ => ⟨0, rfl⟩
  | k + 1, f, hf => by
      simp only [finIntSum]
      rcases finIntSum_even k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with ⟨q1, hq1⟩
      rcases hf ⟨k, Nat.lt_succ_self k⟩ with ⟨q2, hq2⟩
      exact ⟨q1 + q2, by rw [hq1, hq2]; ring⟩

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by ring
    omega

private theorem int_sq_eq_zero {x : Int} (hx : x * x = 0) : x = 0 := by
  if h : x = 0 then
    exact h
  else
    exfalso
    if hp : 0 < x then
      have : 0 < x * x := Int.mul_pos hp hp
      omega
    else
      have hn : 0 < -x := by omega
      have : 0 < (-x) * (-x) := Int.mul_pos hn hn
      have heq : (-x) * (-x) = x * x := by ring
      omega

private theorem int_nonneg_of_pos_mul_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) :
    0 ≤ b := by
  if hb : 0 ≤ b then
    exact hb
  else
    exfalso
    have hneg : 0 < -b := by omega
    have hpos : 0 < a * (-b) := Int.mul_pos ha hneg
    have heq : a * (-b) = -(a * b) := by ring
    omega

private theorem finIntSum_sub_sq (k : Nat) (f : Fin k → Int) (a : Int) :
    finIntSum k (fun i => (f i - a) * (f i - a)) =
      finIntSum k (fun i => f i * f i) - 2 * a * finIntSum k f + (k : Int) * (a * a) := by
  have hexp : (fun i => (f i - a) * (f i - a)) =
      (fun i => (f i * f i - (2 * a) * f i) + (a * a)) := by
    funext i
    ring
  rw [hexp, finIntSum_add, finIntSum_sub, finIntSum_mul_left, finIntSum_const]

private theorem finIntSum_cs : ∀ (k : Nat) (f : Fin k → Int),
    finIntSum k f * finIntSum k f ≤ (k : Int) * finIntSum k (fun i => f i * f i)
  | 0, _ => by simp [finIntSum]
  | k + 1, f => by
      simp only [finIntSum]
      set f' : Fin k → Int := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      set a : Int := f ⟨k, Nat.lt_succ_self k⟩
      change (finIntSum k f' + a) * (finIntSum k f' + a) ≤
        ((k + 1 : Nat) : Int) * (finIntSum k (fun i => f' i * f' i) + a * a)
      have ih := finIntSum_cs k f'
      have hsq : 0 ≤ finIntSum k (fun i => (f' i - a) * (f' i - a)) :=
        finIntSum_nonneg k _ (fun i => int_sq_nonneg (f' i - a))
      rw [finIntSum_sub_sq] at hsq
      have hid : ((k + 1 : Nat) : Int) * (finIntSum k (fun i => f' i * f' i) + a * a) -
          (finIntSum k f' + a) * (finIntSum k f' + a) =
          ((k : Int) * finIntSum k (fun i => f' i * f' i) - finIntSum k f' * finIntSum k f') +
          (finIntSum k (fun i => f' i * f' i) - 2 * a * finIntSum k f' + (k : Int) * (a * a)) := by
        push_cast
        ring
      omega

private theorem finIntSum_cs_eq : ∀ (k : Nat) (f : Fin k → Int),
    (k : Int) * finIntSum k (fun i => f i * f i) = finIntSum k f * finIntSum k f →
    ∀ i j : Fin k, f i = f j
  | 0, _, _, i, _ => Fin.elim0 i
  | k + 1, f, heq, i, j => by
      simp only [finIntSum] at heq
      set f' : Fin k → Int := fun r => f ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      set a : Int := f ⟨k, Nat.lt_succ_self k⟩
      change ((k + 1 : Nat) : Int) * (finIntSum k (fun r => f' r * f' r) + a * a) =
        (finIntSum k f' + a) * (finIntSum k f' + a) at heq
      have ih_ineq := finIntSum_cs k f'
      have hsq_nn : 0 ≤ finIntSum k (fun r => (f' r - a) * (f' r - a)) :=
        finIntSum_nonneg k _ (fun r => int_sq_nonneg (f' r - a))
      have hsub := finIntSum_sub_sq k f' a
      have hid : ((k + 1 : Nat) : Int) * (finIntSum k (fun r => f' r * f' r) + a * a) -
          (finIntSum k f' + a) * (finIntSum k f' + a) =
          ((k : Int) * finIntSum k (fun r => f' r * f' r) - finIntSum k f' * finIntSum k f') +
          finIntSum k (fun r => (f' r - a) * (f' r - a)) := by
        rw [hsub]
        push_cast
        ring
      have hsq0 : finIntSum k (fun r => (f' r - a) * (f' r - a)) = 0 := by omega
      have hconst : ∀ r : Fin (k + 1), f r = a := by
        intro r
        if hr : r.1 < k then
          have h0 := finIntSum_eq_zero_of_nonneg k
            (fun u => (f' u - a) * (f' u - a))
            (fun u => int_sq_nonneg (f' u - a)) hsq0 ⟨r.1, hr⟩
          have hdiff := int_sq_eq_zero h0
          dsimp only [f'] at hdiff
          have hreq : (⟨r.1, Nat.lt_succ_of_lt hr⟩ : Fin (k + 1)) = r := Fin.ext rfl
          rw [hreq] at hdiff
          omega
        else
          have hreq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          rw [hreq]
      rw [hconst i, hconst j]

/-! ## Basic Lattice Identities -/

private theorem acDeg_eq {k : Nat} (β : DPClass k) :
    acDeg β = 3 * β.n + finIntSum k β.m := by
  unfold acDeg dpDot antiCan
  dsimp only
  rw [finIntSum_mul_left]
  ring

private theorem acDeg_add {k : Nat} (β γ : DPClass k) :
    acDeg (dpAdd β γ) = acDeg β + acDeg γ := by
  rw [acDeg_eq, acDeg_eq, acDeg_eq]
  unfold dpAdd
  dsimp only
  rw [finIntSum_add]
  ring

private theorem antiCan_self (k : Nat) :
    dpDot (antiCan k) (antiCan k) = 9 - (k : Int) := by
  unfold dpDot antiCan
  dsimp only
  have h1 : (fun _ : Fin k => (-1 : Int) * (-1 : Int)) = (fun _ => (1 : Int)) := by
    funext _
    ring
  rw [h1, finIntSum_const]
  ring

private theorem even_sq_add (x : Int) : 2 ∣ (x * x + x) := by
  set q : Int := x / 2
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hdiv : x = 2 * q + x % 2 := by omega
  rcases hmod with h0 | h1
  · refine ⟨2 * q * q + q, ?_⟩
    have hx : x = 2 * q := by omega
    rw [hx]
    ring
  · refine ⟨2 * q * q + 3 * q + 1, ?_⟩
    have hx : x = 2 * q + 1 := by omega
    rw [hx]
    ring

private theorem adjunction_even (k : Nat) (β : DPClass k) :
    2 ∣ (dpDot β β - acDeg β) := by
  rw [acDeg_eq]
  unfold dpDot
  have hrew : β.n * β.n - finIntSum k (fun i => β.m i * β.m i) - (3 * β.n + finIntSum k β.m) =
      (β.n * β.n + β.n) - 4 * β.n - finIntSum k (fun i => β.m i * β.m i + β.m i) := by
    rw [finIntSum_add]
    ring
  rw [hrew]
  rcases even_sq_add β.n with ⟨q1, hq1⟩
  rcases finIntSum_even k (fun i => β.m i * β.m i + β.m i) (fun i => even_sq_add (β.m i)) with
    ⟨q2, hq2⟩
  exact ⟨q1 - 2 * β.n - q2, by rw [hq1, hq2]; ring⟩

private theorem univ_indecomposable (k : Nat) (Eff : DPClass k → Prop) (β : DPClass k)
    (hpos : ∀ γ, Eff γ → 1 ≤ acDeg γ) (hEff : Eff β) (hd : acDeg β = 1) :
    IsIndecomposable Eff β := by
  refine ⟨hEff, ?_⟩
  intro β₁ β₂ h1 h2 heq
  have h1d := hpos β₁ h1
  have h2d := hpos β₂ h2
  have hsum : acDeg (dpAdd β₁ β₂) = 1 := by rw [heq, hd]
  rw [acDeg_add] at hsum
  omega

private theorem hodge_index (k : Nat) (hk : k ≤ 8) (β : DPClass k) :
    (9 - (k : Int)) * dpDot β β ≤ acDeg β * acDeg β := by
  rw [acDeg_eq]
  unfold dpDot
  cases k with
  | zero =>
      simp only [finIntSum]
      have h : (9 - (0 : Int)) * (β.n * β.n - 0) = (3 * β.n + 0) * (3 * β.n + 0) := by ring
      omega
  | succ k' =>
      set S : Int := finIntSum (k' + 1) β.m
      set Q : Int := finIntSum (k' + 1) (fun i => β.m i * β.m i)
      have hcs : S * S ≤ ((k' + 1 : Nat) : Int) * Q := finIntSum_cs (k' + 1) β.m
      have hsq : 0 ≤ (((k' + 1 : Nat) : Int) * β.n + 3 * S) *
          (((k' + 1 : Nat) : Int) * β.n + 3 * S) := int_sq_nonneg _
      have h9k : 0 ≤ 9 - ((k' + 1 : Nat) : Int) := by omega
      have hmul : 0 ≤ (9 - ((k' + 1 : Nat) : Int)) * (((k' + 1 : Nat) : Int) * Q - S * S) :=
        Int.mul_nonneg h9k (by omega)
      have hid : ((k' + 1 : Nat) : Int) *
          ((3 * β.n + S) * (3 * β.n + S) - (9 - ((k' + 1 : Nat) : Int)) * (β.n * β.n - Q)) =
          (((k' + 1 : Nat) : Int) * β.n + 3 * S) * (((k' + 1 : Nat) : Int) * β.n + 3 * S) +
          (9 - ((k' + 1 : Nat) : Int)) * (((k' + 1 : Nat) : Int) * Q - S * S) := by
        ring
      have hprod : 0 ≤ ((k' + 1 : Nat) : Int) *
          ((3 * β.n + S) * (3 * β.n + S) - (9 - ((k' + 1 : Nat) : Int)) * (β.n * β.n - Q)) := by
        omega
      have hkpos : (0 : Int) < ((k' + 1 : Nat) : Int) := by omega
      have hres := int_nonneg_of_pos_mul_nonneg hkpos hprod
      omega

private theorem k8_acDeg1_eq_antiCan (β : DPClass 8)
    (hd : acDeg β = 1) (hsq : dpDot β β = 1) : β = antiCan 8 := by
  rw [acDeg_eq] at hd
  unfold dpDot at hsq
  set S : Int := finIntSum 8 β.m
  set Q : Int := finIntSum 8 (fun i => β.m i * β.m i)
  have hcs : S * S ≤ (8 : Int) * Q := finIntSum_cs 8 β.m
  have hsq_nn : 0 ≤ (8 * β.n + 3 * S) * (8 * β.n + 3 * S) := int_sq_nonneg _
  have hid : (8 * β.n + 3 * S) * (8 * β.n + 3 * S) + (8 * Q - S * S) =
      8 * ((3 * β.n + S) * (3 * β.n + S) - (β.n * β.n - Q)) := by ring
  have hzero : (8 * β.n + 3 * S) * (8 * β.n + 3 * S) + (8 * Q - S * S) = 0 := by
    rw [hid, hd, hsq]
    ring
  have hlin0 : (8 * β.n + 3 * S) * (8 * β.n + 3 * S) = 0 := by omega
  have hlin : 8 * β.n + 3 * S = 0 := int_sq_eq_zero hlin0
  have hcs_eq : (8 : Int) * Q = S * S := by omega
  have hconst := finIntSum_cs_eq 8 β.m hcs_eq
  set c : Int := β.m ⟨0, by omega⟩
  have hmall : ∀ i : Fin 8, β.m i = c := fun i => hconst i ⟨0, by omega⟩
  have hS : S = 8 * c := by
    have hfun : β.m = fun _ => c := funext hmall
    dsimp only [S]
    rw [hfun, finIntSum_const]
    rfl
  have hc : c = -1 := by omega
  have hn : β.n = 3 := by omega
  apply dpClass_ext hn
  intro i
  rw [hmall i, hc]
  rfl

private theorem part1_proof : Part1 := by
  refine ⟨antiCan_self, adjunction_even, univ_indecomposable, hodge_index, ?_, ?_⟩
  · intro k hk β hd hge
    have hhi := hodge_index k (by omega) β
    rw [hd] at hhi
    have h9k : 2 ≤ 9 - (k : Int) := by omega
    have hle0 : dpDot β β ≤ 0 := by
      if h1 : 1 ≤ dpDot β β then
        have hmul : 2 * 1 ≤ (9 - (k : Int)) * dpDot β β := by
          have : 0 ≤ (9 - (k : Int) - 2) * dpDot β β := Int.mul_nonneg (by omega) (by omega)
          have : (9 - (k : Int)) * dpDot β β = 2 * dpDot β β + (9 - (k : Int) - 2) * dpDot β β := by
            ring
          omega
        omega
      else
        omega
    rcases adjunction_even k β with ⟨q, hq⟩
    rw [hd] at hq
    exact ⟨by omega, hd⟩
  · intro β hd hge
    have hhi := hodge_index 8 (le_refl 8) β
    rw [hd] at hhi
    rcases adjunction_even 8 β with ⟨q, hq⟩
    rw [hd] at hq
    have hcases : dpDot β β = -1 ∨ dpDot β β = 1 := by omega
    rcases hcases with hm1 | hp1
    · exact Or.inl ⟨hm1, hd⟩
    · exact Or.inr (k8_acDeg1_eq_antiCan β hd hp1)

/-! ## Part 2: Exact Classification for `k = 0, 1, 2` -/

private theorem part2_k0 (β : DPClass 0) : IsIndecomposable Eff0 β ↔ β = dpLine 0 := by
  constructor
  · rintro ⟨hEff, hInd⟩
    unfold Eff0 at hEff
    if hn1 : β.n = 1 then
      exact dpClass_ext hn1 (fun i => Fin.elim0 i)
    else
      exfalso
      have hge2 : 2 ≤ β.n := by omega
      let β₂ : DPClass 0 := ⟨β.n - 1, fun i => Fin.elim0 i⟩
      have h1 : Eff0 (dpLine 0) := by unfold Eff0 dpLine; dsimp only; omega
      have h2 : Eff0 β₂ := by unfold Eff0; dsimp only [β₂]; omega
      have hsum : dpAdd (dpLine 0) β₂ = β := by
        apply dpClass_ext
        · unfold dpAdd dpLine; dsimp only [β₂]; omega
        · intro i; exact Fin.elim0 i
      exact hInd (dpLine 0) β₂ h1 h2 hsum
  · intro heq
    subst heq
    refine ⟨by unfold Eff0 dpLine; dsimp only; omega, ?_⟩
    intro β₁ β₂ h1 h2 hsum
    unfold Eff0 at h1 h2
    have hn := congrArg DPClass.n hsum
    unfold dpAdd dpLine at hn
    dsimp only at hn
    omega

private theorem dpClass1_ne_zero_iff (β : DPClass 1) :
    β ≠ dpZero 1 ↔ β.n ≠ 0 ∨ β.m ⟨0, Nat.zero_lt_one⟩ ≠ 0 := by
  constructor
  · intro hne
    if hn : β.n = 0 then
      right
      intro hm
      apply hne
      apply dpClass_ext hn
      intro i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
      rw [hi, hm]
      rfl
    else
      exact Or.inl hn
  · intro h heq
    rw [heq] at h
    unfold dpZero at h
    dsimp only at h
    omega

private theorem part2_k1 (β : DPClass 1) :
    IsIndecomposable Eff1 β ↔ β = dpExcep ⟨0, Nat.zero_lt_one⟩ ∨ β = dpSubExcep1 := by
  constructor
  · rintro ⟨hEff, hInd⟩
    rcases hEff with ⟨hne, hn, hnm⟩
    have hnz := (dpClass1_ne_zero_iff β).mp hne
    set a : Int := β.n + β.m ⟨0, Nat.zero_lt_one⟩
    set b : Int := β.n
    have hab1 : 1 ≤ a + b := by omega
    if hab : a + b = 1 then
      if hb0 : b = 0 then
        left
        apply dpClass_ext hb0
        intro i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
        rw [hi]
        unfold dpExcep
        simp only [ite_true]
        omega
      else
        right
        have hb1 : b = 1 := by omega
        apply dpClass_ext hb1
        intro i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
        rw [hi]
        unfold dpSubExcep1
        dsimp only
        omega
    else
      exfalso
      have hge2 : 2 ≤ a + b := by omega
      if ha1 : 1 ≤ a then
        let β₂ : DPClass 1 := ⟨β.n, fun _ => β.m ⟨0, Nat.zero_lt_one⟩ - 1⟩
        have hE1 : Eff1 (dpExcep ⟨0, Nat.zero_lt_one⟩) := by
          refine ⟨(dpClass1_ne_zero_iff _).mpr (Or.inr (by unfold dpExcep; simp)), ?_, ?_⟩
          · unfold dpExcep; dsimp only; omega
          · unfold dpExcep; simp
        have hE2 : Eff1 β₂ := by
          refine ⟨(dpClass1_ne_zero_iff _).mpr ?_, by dsimp only [β₂]; omega,
            by dsimp only [β₂]; omega⟩
          dsimp only [β₂]
          if hb0 : β.n = 0 then
            right; omega
          else
            left; exact hb0
        have hsum : dpAdd (dpExcep ⟨0, Nat.zero_lt_one⟩) β₂ = β := by
          apply dpClass_ext
          · unfold dpAdd dpExcep; dsimp only [β₂]; omega
          · intro i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
            rw [hi]
            unfold dpAdd dpExcep
            dsimp only [β₂]
            simp only [ite_true]
            omega
        exact hInd _ _ hE1 hE2 hsum
      else
        have ha0 : a = 0 := by omega
        have hb2 : 2 ≤ b := by omega
        let β₂ : DPClass 1 := ⟨β.n - 1, fun _ => β.m ⟨0, Nat.zero_lt_one⟩ + 1⟩
        have hE1 : Eff1 dpSubExcep1 := by
          refine ⟨(dpClass1_ne_zero_iff _).mpr (Or.inl (by unfold dpSubExcep1; dsimp only; omega)), ?_, ?_⟩
          · unfold dpSubExcep1; dsimp only; omega
          · unfold dpSubExcep1; dsimp only; omega
        have hE2 : Eff1 β₂ := by
          refine ⟨(dpClass1_ne_zero_iff _).mpr (Or.inl (by dsimp only [β₂]; omega)),
            by dsimp only [β₂]; omega, by dsimp only [β₂]; omega⟩
        have hsum : dpAdd dpSubExcep1 β₂ = β := by
          apply dpClass_ext
          · unfold dpAdd dpSubExcep1; dsimp only [β₂]; omega
          · intro i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
            rw [hi]
            unfold dpAdd dpSubExcep1
            dsimp only [β₂]
            omega
        exact hInd _ _ hE1 hE2 hsum
  · rintro (rfl | rfl)
    · refine ⟨⟨(dpClass1_ne_zero_iff _).mpr (Or.inr (by unfold dpExcep; simp)),
        by unfold dpExcep; dsimp only; omega, by unfold dpExcep; simp⟩, ?_⟩
      intro β₁ β₂ ⟨hne1, hn1, hnm1⟩ ⟨hne2, hn2, hnm2⟩ hsum
      have hnz1 := (dpClass1_ne_zero_iff β₁).mp hne1
      have hnz2 := (dpClass1_ne_zero_iff β₂).mp hne2
      have hn := congrArg DPClass.n hsum
      have hm := congrFun (congrArg DPClass.m hsum) ⟨0, Nat.zero_lt_one⟩
      unfold dpAdd dpExcep at hn hm
      dsimp only at hn hm
      simp only [ite_true] at hm
      omega
    · refine ⟨⟨(dpClass1_ne_zero_iff _).mpr (Or.inl (by unfold dpSubExcep1; dsimp only; omega)),
        by unfold dpSubExcep1; dsimp only; omega, by unfold dpSubExcep1; dsimp only; omega⟩, ?_⟩
      intro β₁ β₂ ⟨hne1, hn1, hnm1⟩ ⟨hne2, hn2, hnm2⟩ hsum
      have hnz1 := (dpClass1_ne_zero_iff β₁).mp hne1
      have hnz2 := (dpClass1_ne_zero_iff β₂).mp hne2
      have hn := congrArg DPClass.n hsum
      have hm := congrFun (congrArg DPClass.m hsum) ⟨0, Nat.zero_lt_one⟩
      unfold dpAdd dpSubExcep1 at hn hm
      dsimp only at hn hm
      omega

private theorem part2_k1_line_decomp : ¬ IsIndecomposable Eff1 (dpLine 1) := by
  rintro ⟨_, hInd⟩
  have hE1 : Eff1 (dpExcep ⟨0, Nat.zero_lt_one⟩) :=
    (part2_k1 _).mpr (Or.inl rfl) |>.1
  have hE2 : Eff1 dpSubExcep1 :=
    (part2_k1 _).mpr (Or.inr rfl) |>.1
  have hsum : dpAdd (dpExcep ⟨0, Nat.zero_lt_one⟩) dpSubExcep1 = dpLine 1 := by
    apply dpClass_ext
    · unfold dpAdd dpExcep dpSubExcep1 dpLine; dsimp only; omega
    · intro i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := by cases i; simp only [Fin.mk.injEq]; omega
      rw [hi]
      unfold dpAdd dpExcep dpSubExcep1 dpLine
      simp only [ite_true]
      omega
  exact hInd _ _ hE1 hE2 hsum

private theorem eff2_acDeg_pos (β : DPClass 2) (h : Eff2 β) : 1 ≤ acDeg β := by
  rcases h with ⟨a, b, c, habc, hn, hm0, hm1⟩
  rw [acDeg_eq]
  simp only [finIntSum]
  omega

private theorem eff2_excep0 : Eff2 (dpExcep ⟨0, by omega⟩) := by
  refine ⟨1, 0, 0, by omega, by unfold dpExcep; rfl, ?_, ?_⟩
  · unfold dpExcep; simp
  · unfold dpExcep; simp

private theorem eff2_excep1 : Eff2 (dpExcep ⟨1, by omega⟩) := by
  refine ⟨0, 1, 0, by omega, by unfold dpExcep; rfl, ?_, ?_⟩
  · unfold dpExcep; simp
  · unfold dpExcep; simp

private theorem eff2_line2 : Eff2 dpLine2 := by
  refine ⟨0, 0, 1, by omega, by unfold dpLine2; rfl, ?_, ?_⟩
  · unfold dpLine2; rfl
  · unfold dpLine2; rfl

private theorem part2_k2 (β : DPClass 2) :
    IsIndecomposable Eff2 β ↔
      β = dpExcep ⟨0, by omega⟩ ∨ β = dpExcep ⟨1, by omega⟩ ∨ β = dpLine2 := by
  constructor
  · rintro ⟨⟨a, b, c, habc, hn, hm0, hm1⟩, hInd⟩
    if h1 : a + b + c = 1 then
      if ha : a = 1 then
        left
        have hb : b = 0 := by omega
        have hc : c = 0 := by omega
        apply dpClass_ext (by rw [hn, hc]; unfold dpExcep; rfl)
        intro i
        have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          cases i; simp only [Fin.mk.injEq]; omega
        rcases hi with rfl | rfl
        · rw [hm0, ha, hc]; unfold dpExcep; simp
        · rw [hm1, hb, hc]; unfold dpExcep; simp
      else
        if hb : b = 1 then
          right; left
          have ha0 : a = 0 := by omega
          have hc : c = 0 := by omega
          apply dpClass_ext (by rw [hn, hc]; unfold dpExcep; rfl)
          intro i
          have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            cases i; simp only [Fin.mk.injEq]; omega
          rcases hi with rfl | rfl
          · rw [hm0, ha0, hc]; unfold dpExcep; simp
          · rw [hm1, hb, hc]; unfold dpExcep; simp
        else
          right; right
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          have hc1 : c = 1 := by omega
          apply dpClass_ext (by rw [hn, hc1]; unfold dpLine2; rfl)
          intro i
          have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
            cases i; simp only [Fin.mk.injEq]; omega
          rcases hi with rfl | rfl
          · rw [hm0, ha0, hc1]; unfold dpLine2; rfl
          · rw [hm1, hb0, hc1]; unfold dpLine2; rfl
    else
      exfalso
      have hge2 : 2 ≤ a + b + c := by omega
      if ha : 1 ≤ a then
        let β₂ : DPClass 2 := ⟨(c : Int), fun i =>
          if i.1 = 0 then ((a - 1 : Nat) : Int) - (c : Int) else (b : Int) - (c : Int)⟩
        have hE2 : Eff2 β₂ :=
          ⟨a - 1, b, c, by omega, rfl, by dsimp only [β₂]; simp, by dsimp only [β₂]; simp⟩
        have hsum : dpAdd (dpExcep ⟨0, by omega⟩) β₂ = β := by
          apply dpClass_ext
          · unfold dpAdd dpExcep; dsimp only [β₂]; omega
          · intro i
            have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
              cases i; simp only [Fin.mk.injEq]; omega
            rcases hi with rfl | rfl
            · rw [hm0]; unfold dpAdd dpExcep; dsimp only [β₂]; simp only [ite_true]; omega
            · rw [hm1]; unfold dpAdd dpExcep; dsimp only [β₂]
              have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
              rw [if_neg hne]; simp only [Nat.one_ne_zero, ite_false]; omega
        exact hInd _ _ eff2_excep0 hE2 hsum
      else
        if hb : 1 ≤ b then
          let β₂ : DPClass 2 := ⟨(c : Int), fun i =>
            if i.1 = 0 then (a : Int) - (c : Int) else ((b - 1 : Nat) : Int) - (c : Int)⟩
          have hE2 : Eff2 β₂ :=
            ⟨a, b - 1, c, by omega, rfl, by dsimp only [β₂]; simp, by dsimp only [β₂]; simp⟩
          have hsum : dpAdd (dpExcep ⟨1, by omega⟩) β₂ = β := by
            apply dpClass_ext
            · unfold dpAdd dpExcep; dsimp only [β₂]; omega
            · intro i
              have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
                cases i; simp only [Fin.mk.injEq]; omega
              rcases hi with rfl | rfl
              · rw [hm0]; unfold dpAdd dpExcep; dsimp only [β₂]
                have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
                rw [if_neg hne]; simp only [ite_true]; omega
              · rw [hm1]; unfold dpAdd dpExcep; dsimp only [β₂]
                simp only [ite_true, Nat.one_ne_zero, ite_false]; omega
          exact hInd _ _ eff2_excep1 hE2 hsum
        else
          have hc : 2 ≤ c := by omega
          let β₂ : DPClass 2 := ⟨((c - 1 : Nat) : Int), fun i =>
            if i.1 = 0 then (a : Int) - ((c - 1 : Nat) : Int)
            else (b : Int) - ((c - 1 : Nat) : Int)⟩
          have hE2 : Eff2 β₂ :=
            ⟨a, b, c - 1, by omega, rfl, by dsimp only [β₂]; simp, by dsimp only [β₂]; simp⟩
          have hsum : dpAdd dpLine2 β₂ = β := by
            apply dpClass_ext
            · unfold dpAdd dpLine2; dsimp only [β₂]; omega
            · intro i
              have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
                cases i; simp only [Fin.mk.injEq]; omega
              rcases hi with rfl | rfl
              · rw [hm0]; unfold dpAdd dpLine2; dsimp only [β₂]; simp only [ite_true]; omega
              · rw [hm1]; unfold dpAdd dpLine2; dsimp only [β₂]
                simp only [Nat.one_ne_zero, ite_false]; omega
          exact hInd _ _ eff2_line2 hE2 hsum
  · rintro (rfl | rfl | rfl)
    · exact univ_indecomposable 2 Eff2 _ eff2_acDeg_pos eff2_excep0
        (by rw [acDeg_eq]; simp [finIntSum, dpExcep])
    · exact univ_indecomposable 2 Eff2 _ eff2_acDeg_pos eff2_excep1
        (by rw [acDeg_eq]; simp [finIntSum, dpExcep])
    · exact univ_indecomposable 2 Eff2 _ eff2_acDeg_pos eff2_line2
        (by rw [acDeg_eq]; simp [finIntSum, dpLine2])

private theorem part2_k2_line_decomp : ¬ IsIndecomposable Eff2 (dpLine 2) := by
  rintro ⟨_, hInd⟩
  let β₂ : DPClass 2 := ⟨0, fun _ => 1⟩
  have hE2 : Eff2 β₂ := ⟨1, 1, 0, by omega, rfl, by dsimp only [β₂]; rfl, by dsimp only [β₂]; rfl⟩
  have hsum : dpAdd dpLine2 β₂ = dpLine 2 := by
    apply dpClass_ext
    · unfold dpAdd dpLine2 dpLine; dsimp only [β₂]; omega
    · intro i; unfold dpAdd dpLine2 dpLine; dsimp only [β₂]; omega
  exact hInd _ _ eff2_line2 hE2 hsum

private theorem part2_proof : Part2 :=
  ⟨part2_k0, part2_k1, part2_k1_line_decomp, part2_k2, part2_k2_line_decomp⟩

/-! ## Part 3: Sharp Degree Bounds and Low-Degree Classification of `(-1)`-Curves -/

private theorem excep_k0_false (β : DPClass 0) : ¬ IsExceptional β := by
  rintro ⟨hsq, _⟩
  unfold dpDot at hsq
  simp only [finIntSum] at hsq
  have hnn := int_sq_nonneg β.n
  omega

private theorem excep_quad_ineq (k : Nat) (β : DPClass k) (h : IsExceptional β) :
    (9 - (k : Int)) * β.n * β.n - 6 * β.n + (1 - (k : Int)) ≤ 0 := by
  rcases h with ⟨hsq, hd⟩
  rw [acDeg_eq] at hd
  unfold dpDot at hsq
  set S : Int := finIntSum k β.m
  set Q : Int := finIntSum k (fun i => β.m i * β.m i)
  have hcs : S * S ≤ (k : Int) * Q := finIntSum_cs k β.m
  have hS : S = 1 - 3 * β.n := by omega
  have hQ : Q = β.n * β.n + 1 := by omega
  rw [hS, hQ] at hcs
  have hid : (9 - (k : Int)) * β.n * β.n - 6 * β.n + (1 - (k : Int)) =
      (1 - 3 * β.n) * (1 - 3 * β.n) - (k : Int) * (β.n * β.n + 1) := by ring
  omega

private theorem excep_k8_ne_neg1 (β : DPClass 8) (h : IsExceptional β) : β.n ≠ -1 := by
  intro hn
  rcases h with ⟨hsq, hd⟩
  rw [acDeg_eq] at hd
  unfold dpDot at hsq
  rw [hn] at hd hsq
  set S : Int := finIntSum 8 β.m
  set Q : Int := finIntSum 8 (fun i => β.m i * β.m i)
  have hS : S = 4 := by omega
  have hQ : Q = 2 := by omega
  have hcs_eq : (8 : Int) * Q = S * S := by rw [hQ, hS]; rfl
  have hconst := finIntSum_cs_eq 8 β.m hcs_eq
  set c : Int := β.m ⟨0, by omega⟩
  have hmall : ∀ i : Fin 8, β.m i = c := fun i => hconst i ⟨0, by omega⟩
  have hSc : S = 8 * c := by
    have hfun : β.m = fun _ => c := funext hmall
    dsimp only [S]
    rw [hfun, finIntSum_const]
    rfl
  omega

private theorem excep_k8_ne_7 (β : DPClass 8) (h : IsExceptional β) : β.n ≠ 7 := by
  intro hn
  rcases h with ⟨hsq, hd⟩
  rw [acDeg_eq] at hd
  unfold dpDot at hsq
  rw [hn] at hd hsq
  set S : Int := finIntSum 8 β.m
  set Q : Int := finIntSum 8 (fun i => β.m i * β.m i)
  have hS : S = -20 := by omega
  have hQ : Q = 50 := by omega
  have hcs_eq : (8 : Int) * Q = S * S := by rw [hQ, hS]; rfl
  have hconst := finIntSum_cs_eq 8 β.m hcs_eq
  set c : Int := β.m ⟨0, by omega⟩
  have hmall : ∀ i : Fin 8, β.m i = c := fun i => hconst i ⟨0, by omega⟩
  have hSc : S = 8 * c := by
    have hfun : β.m = fun _ => c := funext hmall
    dsimp only [S]
    rw [hfun, finIntSum_const]
    rfl
  omega

private theorem excep_deg_bounds (k : Nat) (hk : k ≤ 8) (β : DPClass k) (h : IsExceptional β) :
    (9 - (k : Int)) * β.n * β.n - 6 * β.n + (1 - (k : Int)) ≤ 0 ∧
    0 ≤ β.n ∧ β.n ≤ (maxExcepDeg k : Int) := by
  have hq := excep_quad_ineq k β h
  refine ⟨hq, ?_, ?_⟩
  · if hnn : 0 ≤ β.n then
      exact hnn
    else
      exfalso
      if hneg2 : β.n ≤ -2 then
        have h1 : 0 ≤ (8 - (k : Int)) * (β.n * β.n) :=
          Int.mul_nonneg (by omega) (int_sq_nonneg β.n)
        have h2 : 0 ≤ (-(β.n + 1)) * (-(β.n - 7)) :=
          Int.mul_nonneg (by omega) (by omega)
        have hid : (9 - (k : Int)) * β.n * β.n - 6 * β.n + (1 - (k : Int)) =
            (8 - (k : Int)) * (β.n * β.n) + (-(β.n + 1)) * (-(β.n - 7)) + (8 - (k : Int)) := by
          ring
        have hpos : 0 < (-(β.n + 1)) * (-(β.n - 7)) :=
          Int.mul_pos (by omega) (by omega)
        omega
      else
        have hn1 : β.n = -1 := by omega
        if hk8 : k = 8 then
          subst hk8
          exact excep_k8_ne_neg1 β h hn1
        else
          rw [hn1] at hq
          omega
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (excep_k0_false β h)
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 0 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 1) * (8 * β.n + 2) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (1 : Int)) * β.n * β.n - 6 * β.n + (1 - (1 : Int)) ≤ 0 := hq
        have hid : (9 - (1 : Int)) * β.n * β.n - 6 * β.n + (1 - (1 : Int)) =
            (β.n - 1) * (8 * β.n + 2) + 2 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 1 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 2) * (7 * β.n + 8) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (2 : Int)) * β.n * β.n - 6 * β.n + (1 - (2 : Int)) ≤ 0 := hq
        have hid : (9 - (2 : Int)) * β.n * β.n - 6 * β.n + (1 - (2 : Int)) =
            (β.n - 2) * (7 * β.n + 8) + 15 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 1 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 2) * (6 * β.n + 6) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (3 : Int)) * β.n * β.n - 6 * β.n + (1 - (3 : Int)) ≤ 0 := hq
        have hid : (9 - (3 : Int)) * β.n * β.n - 6 * β.n + (1 - (3 : Int)) =
            (β.n - 2) * (6 * β.n + 6) + 10 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 1 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 2) * (5 * β.n + 4) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (4 : Int)) * β.n * β.n - 6 * β.n + (1 - (4 : Int)) ≤ 0 := hq
        have hid : (9 - (4 : Int)) * β.n * β.n - 6 * β.n + (1 - (4 : Int)) =
            (β.n - 2) * (5 * β.n + 4) + 5 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 2 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 3) * (4 * β.n + 6) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (5 : Int)) * β.n * β.n - 6 * β.n + (1 - (5 : Int)) ≤ 0 := hq
        have hid : (9 - (5 : Int)) * β.n * β.n - 6 * β.n + (1 - (5 : Int)) =
            (β.n - 3) * (4 * β.n + 6) + 14 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 2 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 3) * (3 * β.n + 3) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (6 : Int)) * β.n * β.n - 6 * β.n + (1 - (6 : Int)) ≤ 0 := hq
        have hid : (9 - (6 : Int)) * β.n * β.n - 6 * β.n + (1 - (6 : Int)) =
            (β.n - 3) * (3 * β.n + 3) + 4 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 3 then
        exact hle
      else
        exfalso
        have h1 : 0 ≤ (β.n - 4) * (2 * β.n + 2) := Int.mul_nonneg (by omega) (by omega)
        have hq' : (9 - (7 : Int)) * β.n * β.n - 6 * β.n + (1 - (7 : Int)) ≤ 0 := hq
        have hid : (9 - (7 : Int)) * β.n * β.n - 6 * β.n + (1 - (7 : Int)) =
            (β.n - 4) * (2 * β.n + 2) + 2 := by ring
        omega
    · dsimp only [maxExcepDeg]
      if hle : β.n ≤ 6 then
        exact hle
      else
        exfalso
        if h7 : β.n = 7 then
          exact excep_k8_ne_7 β h h7
        else
          have hge8 : 8 ≤ β.n := by omega
          have h1 : 0 ≤ (β.n - 8) * (β.n + 2) := Int.mul_nonneg (by omega) (by omega)
          have hq' : (9 - (8 : Int)) * β.n * β.n - 6 * β.n + (1 - (8 : Int)) ≤ 0 := hq
          have hid : (9 - (8 : Int)) * β.n * β.n - 6 * β.n + (1 - (8 : Int)) =
              (β.n - 8) * (β.n + 2) + 9 := by ring
          omega

private theorem finIntSum_unit_vec : ∀ (k : Nat) (f : Fin k → Int),
    finIntSum k (fun i => f i * f i) = 1 →
    finIntSum k f = 1 →
    ∃ i : Fin k, ∀ j : Fin k, f j = if j = i then 1 else 0
  | 0, _, hq, _ => by simp [finIntSum] at hq
  | k + 1, f, hq, hs => by
      simp only [finIntSum] at hq hs
      set f' : Fin k → Int := fun r => f ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      set a : Int := f ⟨k, Nat.lt_succ_self k⟩
      have hq' : 0 ≤ finIntSum k (fun r => f' r * f' r) :=
        finIntSum_nonneg k _ (fun r => int_sq_nonneg (f' r))
      have ha2 : 0 ≤ a * a := int_sq_nonneg a
      change finIntSum k (fun r => f' r * f' r) + a * a = 1 at hq
      change finIntSum k f' + a = 1 at hs
      if ha0 : a = 0 then
        have hq1 : finIntSum k (fun r => f' r * f' r) = 1 := by
          rw [ha0] at hq; simp only [mul_zero, add_zero] at hq; exact hq
        have hs1 : finIntSum k f' = 1 := by
          rw [ha0] at hs; omega
        rcases finIntSum_unit_vec k f' hq1 hs1 with ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        intro j
        if hj : j.1 < k then
          have hj' := hi ⟨j.1, hj⟩
          dsimp only [f'] at hj'
          have hiff : (j = ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ↔ (⟨j.1, hj⟩ = i) := by
            cases j; cases i; simp only [Fin.mk.injEq]
          if heq : j = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then
            rw [if_pos heq]
            rw [if_pos (hiff.mp heq)] at hj'
            exact hj'
          else
            rw [if_neg heq]
            rw [if_neg (fun h => heq (hiff.mpr h))] at hj'
            exact hj'
        else
          have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          have hne : j ≠ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
            intro heq
            have : j.1 = i.1 := congrArg Fin.val heq
            omega
          rw [if_neg hne, hjeq]
          exact ha0
      else
        have ha_ge1 : 1 ≤ a * a := by
          if hap : 0 < a then
            have : 0 ≤ (a - 1) * (a + 1) := Int.mul_nonneg (by omega) (by omega)
            have : a * a = (a - 1) * (a + 1) + 1 := by ring
            omega
          else
            have : 0 ≤ (-a - 1) * (-a + 1) := Int.mul_nonneg (by omega) (by omega)
            have : a * a = (-a - 1) * (-a + 1) + 1 := by ring
            omega
        have hq'0 : finIntSum k (fun r => f' r * f' r) = 0 := by omega
        have hf'0 : ∀ r : Fin k, f' r = 0 := fun r =>
          int_sq_eq_zero (finIntSum_eq_zero_of_nonneg k _ (fun u => int_sq_nonneg (f' u)) hq'0 r)
        have hs'0 : finIntSum k f' = 0 := by
          have hfun : f' = fun _ => 0 := funext hf'0
          rw [hfun, finIntSum_const]
          ring
        have ha1 : a = 1 := by omega
        refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
        intro j
        if hj : j.1 < k then
          have hne : j ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have : j.1 = k := congrArg Fin.val heq
            omega
          rw [if_neg hne]
          exact hf'0 ⟨j.1, hj⟩
        else
          have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          rw [if_pos hjeq, hjeq]
          exact ha1

private theorem int_sq_add_nonneg (x : Int) : 0 ≤ x * x + x := by
  if h : 0 ≤ x then
    have : 0 ≤ x * x := int_sq_nonneg x
    omega
  else
    have : 0 ≤ (-x) * (-x - 1) := Int.mul_nonneg (by omega) (by omega)
    have : x * x + x = (-x) * (-x - 1) := by ring
    omega

private theorem int_sq_add_eq_zero {x : Int} (hx : x * x + x = 0) : x = 0 ∨ x = -1 := by
  if h0 : x = 0 then
    exact Or.inl h0
  else
    if hm1 : x = -1 then
      exact Or.inr hm1
    else
      exfalso
      if hp : 1 ≤ x then
        have : 0 < x * (x + 1) := Int.mul_pos (by omega) (by omega)
        have : x * x + x = x * (x + 1) := by ring
        omega
      else
        have : 0 < (-x) * (-x - 1) := Int.mul_pos (by omega) (by omega)
        have : x * x + x = (-x) * (-x - 1) := by ring
        omega

private theorem excep_zero_neg1_of_sum_zero (k : Nat) (f : Fin k → Int)
    (h : finIntSum k (fun i => f i * f i) + finIntSum k f = 0) :
    ∀ i : Fin k, f i = 0 ∨ f i = -1 := by
  rw [← finIntSum_add] at h
  intro i
  exact int_sq_add_eq_zero (finIntSum_eq_zero_of_nonneg k _ (fun j => int_sq_add_nonneg (f j)) h i)

private theorem part3_proof : Part3 := by
  refine ⟨excep_k0_false, excep_deg_bounds, ?_, ?_, ?_⟩
  · intro k β ⟨hsq, hd⟩ hn0
    rw [acDeg_eq] at hd
    unfold dpDot at hsq
    rw [hn0] at hd hsq
    have hQ : finIntSum k (fun i => β.m i * β.m i) = 1 := by omega
    have hS : finIntSum k β.m = 1 := by omega
    rcases finIntSum_unit_vec k β.m hQ hS with ⟨i, hi⟩
    exact ⟨i, dpClass_ext hn0 hi⟩
  · intro k β ⟨hsq, hd⟩ hn1
    rw [acDeg_eq] at hd
    unfold dpDot at hsq
    rw [hn1] at hd hsq
    have hS : finIntSum k β.m = -2 := by omega
    have hQ : finIntSum k (fun i => β.m i * β.m i) = 2 := by omega
    exact ⟨excep_zero_neg1_of_sum_zero k β.m (by omega), hS⟩
  · intro k β ⟨hsq, hd⟩ hn2
    rw [acDeg_eq] at hd
    unfold dpDot at hsq
    rw [hn2] at hd hsq
    have hS : finIntSum k β.m = -5 := by omega
    have hQ : finIntSum k (fun i => β.m i * β.m i) = 5 := by omega
    exact ⟨excep_zero_neg1_of_sum_zero k β.m (by omega), hS⟩

/-! ## Part 4: Explicit `-K_{X_k}` Decompositions and `-K_{X_8}` Indecomposability -/

private def dpLineThru2 {k : Nat} (i j : Fin k) : DPClass k :=
  ⟨1, fun r => if r = i ∨ r = j then -1 else 0⟩

private def dpConic7 : DPClass 7 :=
  ⟨2, fun r => if r.1 < 5 then -1 else 0⟩

private theorem part4_k3 :
    ∃ cs : List (DPClass 3), cs.length = 6 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 3 := by
  let i0 : Fin 3 := ⟨0, by omega⟩
  let i1 : Fin 3 := ⟨1, by omega⟩
  let i2 : Fin 3 := ⟨2, by omega⟩
  let cs : List (DPClass 3) :=
    [dpLineThru2 i0 i1, dpLineThru2 i0 i2, dpLineThru2 i1 i2,
     dpExcep i0, dpExcep i1, dpExcep i2]
  refine ⟨cs, rfl, ?_, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      simp [dpDot, acDeg, antiCan, finIntSum, dpLineThru2, dpExcep, i0, i1, i2]
  · apply dpClass_ext
    · simp [cs, dpListSum, dpAdd, dpZero, dpLineThru2, dpExcep, antiCan]
    · intro r
      have hr : r = i0 ∨ r = i1 ∨ r = i2 := by
        cases r; simp only [i0, i1, i2, Fin.mk.injEq]; omega
      rcases hr with rfl | rfl | rfl <;>
        simp [cs, dpListSum, dpAdd, dpZero, dpLineThru2, dpExcep, antiCan, i0, i1, i2]

private theorem part4_k6 :
    ∃ cs : List (DPClass 6), cs.length = 3 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 6 := by
  let i0 : Fin 6 := ⟨0, by omega⟩
  let i1 : Fin 6 := ⟨1, by omega⟩
  let i2 : Fin 6 := ⟨2, by omega⟩
  let i3 : Fin 6 := ⟨3, by omega⟩
  let i4 : Fin 6 := ⟨4, by omega⟩
  let i5 : Fin 6 := ⟨5, by omega⟩
  let cs : List (DPClass 6) :=
    [dpLineThru2 i0 i1, dpLineThru2 i2 i3, dpLineThru2 i4 i5]
  refine ⟨cs, rfl, ?_, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      simp [dpDot, acDeg, antiCan, finIntSum, dpLineThru2, i0, i1, i2, i3, i4, i5]
  · apply dpClass_ext
    · simp [cs, dpListSum, dpAdd, dpZero, dpLineThru2, antiCan]
    · intro r
      have hr : r = i0 ∨ r = i1 ∨ r = i2 ∨ r = i3 ∨ r = i4 ∨ r = i5 := by
        cases r; simp only [i0, i1, i2, i3, i4, i5, Fin.mk.injEq]; omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [cs, dpListSum, dpAdd, dpZero, dpLineThru2, antiCan, i0, i1, i2, i3, i4, i5]

private theorem part4_k7 :
    ∃ cs : List (DPClass 7), cs.length = 2 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 7 := by
  let i5 : Fin 7 := ⟨5, by omega⟩
  let i6 : Fin 7 := ⟨6, by omega⟩
  let cs : List (DPClass 7) := [dpConic7, dpLineThru2 i5 i6]
  refine ⟨cs, rfl, ?_, ?_⟩
  · intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      decide
  · apply dpClass_ext
    · decide
    · intro r
      have hr : r.1 < 5 ∨ r = i5 ∨ r = i6 := by
        cases r; simp only [i5, i6, Fin.mk.injEq]; omega
      rcases hr with hlt | rfl | rfl
      · have hne5 : r ≠ i5 := by intro h; have := congrArg Fin.val h; dsimp only [i5] at this; omega
        have hne6 : r ≠ i6 := by intro h; have := congrArg Fin.val h; dsimp only [i6] at this; omega
        simp [cs, dpListSum, dpAdd, dpZero, dpConic7, dpLineThru2, antiCan, hlt, hne5, hne6]
      · decide
      · decide

private theorem part4_proof : Part4 := by
  refine ⟨part4_k3, part4_k6, part4_k7, ?_, ?_⟩
  · intro Eff hpos hEff
    have hd : acDeg (antiCan 8) = 1 := by
      unfold acDeg
      rw [antiCan_self 8]
      omega
    exact univ_indecomposable 8 Eff (antiCan 8) hpos hEff hd
  · intro β hd hge
    have h := part1_proof.2.2.2.2.2 β hd (by omega)
    rcases h with ⟨hm1, _⟩ | heq
    · omega
    · exact heq

end OMA.S_mo_207662

theorem OMA.solution : type_of% @OMA.S_mo_207662.main :=
  ⟨OMA.S_mo_207662.part1_proof, OMA.S_mo_207662.part2_proof,
   OMA.S_mo_207662.part3_proof, OMA.S_mo_207662.part4_proof⟩
