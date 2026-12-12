import OMAStatements.S_mo_344744

/-!
# Constructive Proof of MathOverflow 344744

Zero `Classical.choice` (`[propext, Quot.sound]`), pure `Mathlib.Init` (inherited from statement).
-/

namespace OMA.P_mo_344744

open OMA.S_mo_344744

/-! ### Part 1: Weight arithmetic and constructive equality -/

private theorem weightEqAux_true_iff {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightEqAux u v n hn = true ↔ ∀ (i : Fin g), i.val < n → u i = v i
  | 0, _ =>
    ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i.val), fun _ => rfl⟩
  | n + 1, hn => by
    constructor
    · intro h i hi
      change (weightEqAux u v n (by omega) && decide (u ⟨n, hn⟩ = v ⟨n, hn⟩)) = true at h
      have h1 : weightEqAux u v n (by omega) = true := (Bool.and_eq_true _ _).mp h |>.1
      have h2 : decide (u ⟨n, hn⟩ = v ⟨n, hn⟩) = true := (Bool.and_eq_true _ _).mp h |>.2
      refine Decidable.byCases (p := i.val < n) (fun hlt => ?_) (fun hlt => ?_)
      · exact (weightEqAux_true_iff u v n (by omega)).mp h1 i hlt
      · have heq : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
        rw [heq]
        exact of_decide_eq_true h2
    · intro h
      change (weightEqAux u v n (by omega) && decide (u ⟨n, hn⟩ = v ⟨n, hn⟩)) = true
      apply (Bool.and_eq_true _ _).mpr
      refine ⟨(weightEqAux_true_iff u v n (by omega)).mpr (fun i hi => h i (by omega)), ?_⟩
      exact decide_eq_true (h ⟨n, hn⟩ (Nat.lt_succ_self n))

private theorem weightEqb_true_iff {g : Nat} (u v : Weight g) :
    weightEqb u v = true ↔ u = v := by
  constructor
  · intro h
    funext i
    exact (weightEqAux_true_iff u v g (Nat.le_refl g)).mp h i i.isLt
  · intro h
    subst h
    exact (weightEqAux_true_iff u u g (Nat.le_refl g)).mpr (fun _ _ => rfl)

private theorem weightEqb_self {g : Nat} (u : Weight g) : weightEqb u u = true :=
  (weightEqb_true_iff u u).mpr rfl

private theorem weightEqb_false_of_ne {g : Nat} {u v : Weight g} (h : u ≠ v) :
    weightEqb u v = false := by
  cases hb : weightEqb u v
  · rfl
  · exact absurd ((weightEqb_true_iff u v).mp hb) h

private theorem revFin_revFin {g : Nat} (i : Fin g) : revFin (revFin i) = i :=
  Fin.ext (by
    change g - 1 - (g - 1 - i.val) = i.val
    omega)

private theorem revFin_lt_revFin {g : Nat} {i j : Fin g} (h : i.val < j.val) :
    (revFin j).val < (revFin i).val := by
  change g - 1 - j.val < g - 1 - i.val
  omega

private theorem revFin_le_revFin {g : Nat} {i j : Fin g} (h : i.val ≤ j.val) :
    (revFin j).val ≤ (revFin i).val := by
  change g - 1 - j.val ≤ g - 1 - i.val
  omega

private theorem dualWeight_dualWeight {g : Nat} (u : Weight g) :
    dualWeight (dualWeight u) = u := by
  funext i
  change -(-(u (revFin (revFin i)))) = u i
  rw [revFin_revFin]
  omega

private theorem subWeight_self {g : Nat} (u : Weight g) :
    subWeight u u = zeroWeight g := by
  funext i
  change u i - u i = 0
  omega

private theorem subWeight_eq_zero {g : Nat} {u v : Weight g}
    (h : subWeight u v = zeroWeight g) : u = v := by
  funext i
  have hi := congrFun h i
  change u i - v i = 0 at hi
  omega

private theorem subWeight_addWeight_left {g : Nat} (u v : Weight g) :
    subWeight u (addWeight u v) = negWeight v := by
  funext i
  change u i - (u i + v i) = -(v i)
  omega

private theorem negWeight_negWeight {g : Nat} (u : Weight g) :
    negWeight (negWeight u) = u := by
  funext i
  change -(-(u i)) = u i
  omega

/-! ### Part 2: Weyl group elements `w_{0,G}` and `w_rel = w_{0,M} · w_{0,G}` -/

private def w0G (g : Nat) : WeylCg g where
  signs := fun _ => false
  perm := id
  invPerm := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem weylAct_w0G {g : Nat} (μ : Weight g) :
    weylAct (w0G g) μ = negWeight μ := rfl

private def wRel (g : Nat) : WeylCg g where
  signs := fun _ => false
  perm := revFin
  invPerm := revFin
  left_inv := revFin_revFin
  right_inv := revFin_revFin

private theorem weylAct_wRel {g : Nat} (μ : Weight g) :
    weylAct (wRel g) μ = dualWeight μ := rfl

private theorem dualWeight_add {g : Nat} (u v : Weight g) :
    dualWeight (addWeight u v) = addWeight (dualWeight u) (dualWeight v) := by
  funext i
  change -(u (revFin i) + v (revFin i)) = -(u (revFin i)) + -(v (revFin i))
  omega

private theorem dualWeight_sub {g : Nat} (u v : Weight g) :
    dualWeight (subWeight u v) = subWeight (dualWeight u) (dualWeight v) := by
  funext i
  change -(u (revFin i) - v (revFin i)) = -(u (revFin i)) - -(v (revFin i))
  omega

private theorem dualWeight_basis {g : Nat} (i : Fin g) :
    dualWeight (basisWeight i) = negWeight (basisWeight (revFin i)) := by
  funext j
  change -(if revFin j = i then (1 : Int) else 0) =
    -(if j = revFin i then (1 : Int) else 0)
  refine Decidable.byCases (p := j = revFin i) (fun h => ?_) (fun h => ?_)
  · subst h
    rw [revFin_revFin, if_pos rfl, if_pos rfl]
  · have h' : revFin j ≠ i := fun heq => h (by rw [← heq, revFin_revFin])
    rw [if_neg h', if_neg h]

private theorem dualWeight_leviPos_imp {g : Nat} {α : Weight g}
    (hα : IsLeviPosRoot α) : IsLeviPosRoot (dualWeight α) := by
  rcases hα with ⟨i, j, hij, rfl⟩
  refine ⟨revFin j, revFin i, revFin_lt_revFin hij, ?_⟩
  funext m
  change -((if revFin m = i then (1 : Int) else 0) - (if revFin m = j then (1 : Int) else 0)) =
    (if m = revFin j then (1 : Int) else 0) - (if m = revFin i then (1 : Int) else 0)
  have h1 : (revFin m = i) ↔ (m = revFin i) :=
    ⟨fun h => by rw [← h, revFin_revFin], fun h => by rw [h, revFin_revFin]⟩
  have h2 : (revFin m = j) ↔ (m = revFin j) :=
    ⟨fun h => by rw [← h, revFin_revFin], fun h => by rw [h, revFin_revFin]⟩
  refine Decidable.byCases (p := m = revFin i) (fun hm1 => ?_) (fun hm1 => ?_) <;> refine Decidable.byCases (p := m = revFin j) (fun hm2 => ?_) (fun hm2 => ?_)
  · rw [if_pos (h1.mpr hm1), if_pos (h2.mpr hm2), if_pos hm2, if_pos hm1]; omega
  · rw [if_pos (h1.mpr hm1), if_neg (fun c => hm2 (h2.mp c)), if_neg hm2, if_pos hm1]; omega
  · rw [if_neg (fun c => hm1 (h1.mp c)), if_pos (h2.mpr hm2), if_pos hm2, if_neg hm1]; omega
  · rw [if_neg (fun c => hm1 (h1.mp c)), if_neg (fun c => hm2 (h2.mp c)),
      if_neg hm2, if_neg hm1]; omega

private theorem weylAct_wRel_leviPos {g : Nat} (α : Weight g) :
    IsLeviPosRoot (weylAct (wRel g) α) ↔ IsLeviPosRoot α := by
  rw [weylAct_wRel]
  constructor
  · intro h
    have h' := dualWeight_leviPos_imp h
    rwa [dualWeight_dualWeight] at h'
  · exact dualWeight_leviPos_imp

private theorem dualWeight_siegelPos_imp {g : Nat} {α : Weight g}
    (hα : IsSiegelPosRoot (negWeight α)) : IsSiegelPosRoot (dualWeight α) := by
  rcases hα with ⟨i, j, hij, hneg⟩
  have hαeq : α = negWeight (addWeight (basisWeight i) (basisWeight j)) := by
    rw [← negWeight_negWeight α, hneg]
  refine ⟨revFin j, revFin i, revFin_le_revFin hij, ?_⟩
  rw [hαeq]
  funext m
  change -(-((if revFin m = i then (1 : Int) else 0) + (if revFin m = j then (1 : Int) else 0))) =
    (if m = revFin j then (1 : Int) else 0) + (if m = revFin i then (1 : Int) else 0)
  have h1 : (revFin m = i) ↔ (m = revFin i) :=
    ⟨fun h => by rw [← h, revFin_revFin], fun h => by rw [h, revFin_revFin]⟩
  have h2 : (revFin m = j) ↔ (m = revFin j) :=
    ⟨fun h => by rw [← h, revFin_revFin], fun h => by rw [h, revFin_revFin]⟩
  refine Decidable.byCases (p := m = revFin i) (fun hm1 => ?_) (fun hm1 => ?_) <;> refine Decidable.byCases (p := m = revFin j) (fun hm2 => ?_) (fun hm2 => ?_)
  · rw [if_pos (h1.mpr hm1), if_pos (h2.mpr hm2), if_pos hm2, if_pos hm1]; omega
  · rw [if_pos (h1.mpr hm1), if_neg (fun c => hm2 (h2.mp c)), if_neg hm2, if_pos hm1]; omega
  · rw [if_neg (fun c => hm1 (h1.mp c)), if_pos (h2.mpr hm2), if_pos hm2, if_neg hm1]; omega
  · rw [if_neg (fun c => hm1 (h1.mp c)), if_neg (fun c => hm2 (h2.mp c)),
      if_neg hm2, if_neg hm1]; omega

private theorem weylAct_wRel_siegelPos {g : Nat} (α : Weight g) :
    IsSiegelPosRoot (weylAct (wRel g) α) ↔ IsSiegelPosRoot (negWeight α) := by
  rw [weylAct_wRel]
  constructor
  · intro h
    have h1 : IsSiegelPosRoot (dualWeight (negWeight (dualWeight α))) := by
      apply dualWeight_siegelPos_imp
      rwa [negWeight_negWeight]
    have heq : dualWeight (negWeight (dualWeight α)) = negWeight α := by
      funext i
      change -(-(-(α (revFin (revFin i))))) = -(α i)
      rw [revFin_revFin]
      omega
    rwa [heq] at h1
  · exact dualWeight_siegelPos_imp

private theorem inMPosCone_dual {g : Nat} {δ : Weight g}
    (h : InMPosCone δ) : InMPosCone (dualWeight δ) := by
  induction h with
  | zero =>
    have hz : dualWeight (zeroWeight g) = zeroWeight g := by
      funext _; rfl
    rw [hz]
    exact InMPosCone.zero
  | add _ hα ih =>
    rw [dualWeight_add]
    exact InMPosCone.add ih (dualWeight_leviPos_imp hα)

private theorem inMPosCone_to_inGPosCone {g : Nat} {δ : Weight g}
    (h : InMPosCone δ) : InGPosCone δ := by
  induction h with
  | zero => exact InGPosCone.zero
  | add _ hα ih => exact InGPosCone.add ih (Or.inl hα)

private theorem isMDominant_dual {g : Nat} {k : Weight g}
    (hk : IsMDominant k) : IsMDominant (dualWeight k) := by
  intro i j hij
  change -(k (revFin j)) ≤ -(k (revFin i))
  have h := hk (revFin j) (revFin i) (revFin_lt_revFin hij)
  omega

/-! ### Part 3: Weyl vector linear functional and cone antisymmetry -/

private def weylDotAux {g : Nat} (u : Weight g) : (n : Nat) → n ≤ g → Int
  | 0, _ => 0
  | n + 1, hn => weylDotAux u n (by omega) + Int.ofNat (g - n) * u ⟨n, hn⟩

private def weylDot {g : Nat} (u : Weight g) : Int :=
  weylDotAux u g (Nat.le_refl g)

private theorem weylDotAux_zero {g : Nat} :
    ∀ (n : Nat) (hn : n ≤ g), weylDotAux (zeroWeight g) n hn = 0
  | 0, _ => rfl
  | n + 1, hn => by
    change weylDotAux (zeroWeight g) n (by omega) + Int.ofNat (g - n) * 0 = 0
    rw [weylDotAux_zero n (by omega)]
    omega

private theorem weylDot_zero (g : Nat) : weylDot (zeroWeight g) = 0 :=
  weylDotAux_zero g (Nat.le_refl g)

private theorem weylDotAux_add {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weylDotAux (addWeight u v) n hn = weylDotAux u n hn + weylDotAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    change weylDotAux (addWeight u v) n (by omega) +
        Int.ofNat (g - n) * (u ⟨n, hn⟩ + v ⟨n, hn⟩) =
      (weylDotAux u n (by omega) + Int.ofNat (g - n) * u ⟨n, hn⟩) +
      (weylDotAux v n (by omega) + Int.ofNat (g - n) * v ⟨n, hn⟩)
    rw [weylDotAux_add u v n (by omega), Int.mul_add]
    omega

private theorem weylDot_add {g : Nat} (u v : Weight g) :
    weylDot (addWeight u v) = weylDot u + weylDot v :=
  weylDotAux_add u v g (Nat.le_refl g)

private theorem weylDotAux_sub {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weylDotAux (subWeight u v) n hn = weylDotAux u n hn - weylDotAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    change weylDotAux (subWeight u v) n (by omega) +
        Int.ofNat (g - n) * (u ⟨n, hn⟩ - v ⟨n, hn⟩) =
      (weylDotAux u n (by omega) + Int.ofNat (g - n) * u ⟨n, hn⟩) -
      (weylDotAux v n (by omega) + Int.ofNat (g - n) * v ⟨n, hn⟩)
    rw [weylDotAux_sub u v n (by omega), Int.mul_sub]
    omega

private theorem weylDot_sub {g : Nat} (u v : Weight g) :
    weylDot (subWeight u v) = weylDot u - weylDot v :=
  weylDotAux_sub u v g (Nat.le_refl g)

private theorem weylDotAux_neg {g : Nat} (u : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weylDotAux (negWeight u) n hn = -(weylDotAux u n hn)
  | 0, _ => rfl
  | n + 1, hn => by
    change weylDotAux (negWeight u) n (by omega) +
        Int.ofNat (g - n) * -(u ⟨n, hn⟩) =
      -(weylDotAux u n (by omega) + Int.ofNat (g - n) * u ⟨n, hn⟩)
    rw [weylDotAux_neg u n (by omega), Int.mul_neg]
    omega

private theorem weylDot_neg {g : Nat} (u : Weight g) :
    weylDot (negWeight u) = -(weylDot u) :=
  weylDotAux_neg u g (Nat.le_refl g)

private theorem weylDotAux_basis {g : Nat} (i : Fin g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weylDotAux (basisWeight i) n hn = if i.val < n then Int.ofNat (g - i.val) else 0
  | 0, _ => by simp [weylDotAux]
  | n + 1, hn => by
    change weylDotAux (basisWeight i) n (by omega) +
        Int.ofNat (g - n) * (if (⟨n, hn⟩ : Fin g) = i then (1 : Int) else 0) = _
    rw [weylDotAux_basis i n (by omega)]
    refine Decidable.byCases (p := i.val < n) (fun hlt => ?_) (fun hlt => ?_)
    · have hne : (⟨n, hn⟩ : Fin g) ≠ i := fun h => by
        have hv : n = i.val := congrArg Fin.val h; omega
      rw [if_neg hne, if_pos hlt, if_pos (by omega : i.val < n + 1)]
      omega
    · refine Decidable.byCases (p := i.val = n) (fun heq => ?_) (fun heq => ?_)
      · have hfeq : (⟨n, hn⟩ : Fin g) = i := Fin.ext heq.symm
        rw [if_pos hfeq, if_neg hlt, if_pos (by omega : i.val < n + 1), heq]
        omega
      · have hne : (⟨n, hn⟩ : Fin g) ≠ i := fun h => heq (congrArg Fin.val h).symm
        rw [if_neg hne, if_neg hlt, if_neg (by omega : ¬ i.val < n + 1)]
        omega

private theorem weylDot_basis {g : Nat} (i : Fin g) :
    weylDot (basisWeight i) = Int.ofNat (g - i.val) := by
  unfold weylDot
  rw [weylDotAux_basis i g (Nat.le_refl g), if_pos i.isLt]

private theorem weylDot_gPos_pos {g : Nat} {α : Weight g} (hα : IsGPosRoot α) :
    0 < weylDot α := by
  rcases hα with ⟨i, j, hij, rfl⟩ | ⟨i, j, _, rfl⟩
  · rw [weylDot_sub, weylDot_basis, weylDot_basis]
    change (0 : Int) < ↑(g - i.val) - ↑(g - j.val)
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rw [weylDot_add, weylDot_basis, weylDot_basis]
    change (0 : Int) < ↑(g - i.val) + ↑(g - j.val)
    have hi := i.isLt
    have hj := j.isLt
    omega

private theorem weylDot_inGPosCone_nonneg {g : Nat} {δ : Weight g}
    (h : InGPosCone δ) : 0 ≤ weylDot δ := by
  induction h with
  | zero => rw [weylDot_zero]; omega
  | add _ hα ih =>
    rw [weylDot_add]
    have hpos := weylDot_gPos_pos hα
    omega

private theorem inGPosCone_weylDot_zero {g : Nat} {δ : Weight g}
    (h : InGPosCone δ) (hz : weylDot δ = 0) : δ = zeroWeight g := by
  cases h with
  | zero => rfl
  | add hδ hα =>
    rw [weylDot_add] at hz
    have h1 := weylDot_inGPosCone_nonneg hδ
    have h2 := weylDot_gPos_pos hα
    omega

private theorem inGPosCone_antisym {g : Nat} {a b : Weight g}
    (hab : InGPosCone (subWeight a b)) (hba : InGPosCone (subWeight b a)) : a = b := by
  have h1 := weylDot_inGPosCone_nonneg hab
  have h2 := weylDot_inGPosCone_nonneg hba
  rw [weylDot_sub] at h1 h2
  have hz : weylDot (subWeight a b) = 0 := by rw [weylDot_sub]; omega
  exact subWeight_eq_zero (inGPosCone_weylDot_zero hab hz)

private theorem inGPosCone_neg_root_false {g : Nat} {α : Weight g}
    (hα : IsGPosRoot α) : ¬ InGPosCone (negWeight α) := by
  intro h
  have h1 := weylDot_inGPosCone_nonneg h
  rw [weylDot_neg] at h1
  have h2 := weylDot_gPos_pos hα
  omega

/-! ### Part 4: Coordinate sum bounds and parity -/

private theorem weightSumAux_zero {g : Nat} :
    ∀ (n : Nat) (hn : n ≤ g), weightSumAux (zeroWeight g) n hn = 0
  | 0, _ => rfl
  | n + 1, hn => by
    change weightSumAux (zeroWeight g) n (by omega) + 0 = 0
    rw [weightSumAux_zero n (by omega)]
    omega

private theorem weightSum_zero (g : Nat) : weightSum (zeroWeight g) = 0 :=
  weightSumAux_zero g (Nat.le_refl g)

private theorem weightSumAux_add {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (addWeight u v) n hn = weightSumAux u n hn + weightSumAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    change weightSumAux (addWeight u v) n (by omega) + (u ⟨n, hn⟩ + v ⟨n, hn⟩) =
      (weightSumAux u n (by omega) + u ⟨n, hn⟩) + (weightSumAux v n (by omega) + v ⟨n, hn⟩)
    rw [weightSumAux_add u v n (by omega)]
    omega

private theorem weightSum_add {g : Nat} (u v : Weight g) :
    weightSum (addWeight u v) = weightSum u + weightSum v :=
  weightSumAux_add u v g (Nat.le_refl g)

private theorem weightSumAux_sub {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (subWeight u v) n hn = weightSumAux u n hn - weightSumAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    change weightSumAux (subWeight u v) n (by omega) + (u ⟨n, hn⟩ - v ⟨n, hn⟩) =
      (weightSumAux u n (by omega) + u ⟨n, hn⟩) - (weightSumAux v n (by omega) + v ⟨n, hn⟩)
    rw [weightSumAux_sub u v n (by omega)]
    omega

private theorem weightSum_sub {g : Nat} (u v : Weight g) :
    weightSum (subWeight u v) = weightSum u - weightSum v :=
  weightSumAux_sub u v g (Nat.le_refl g)

private theorem weightSumAux_neg {g : Nat} (u : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (negWeight u) n hn = -(weightSumAux u n hn)
  | 0, _ => rfl
  | n + 1, hn => by
    change weightSumAux (negWeight u) n (by omega) + -(u ⟨n, hn⟩) =
      -(weightSumAux u n (by omega) + u ⟨n, hn⟩)
    rw [weightSumAux_neg u n (by omega)]
    omega

private theorem weightSum_neg {g : Nat} (u : Weight g) :
    weightSum (negWeight u) = -(weightSum u) :=
  weightSumAux_neg u g (Nat.le_refl g)

private theorem weightSumAux_basis {g : Nat} (i : Fin g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (basisWeight i) n hn = if i.val < n then 1 else 0
  | 0, _ => by simp [weightSumAux]
  | n + 1, hn => by
    change weightSumAux (basisWeight i) n (by omega) +
        (if (⟨n, hn⟩ : Fin g) = i then (1 : Int) else 0) = _
    rw [weightSumAux_basis i n (by omega)]
    refine Decidable.byCases (p := i.val < n) (fun hlt => ?_) (fun hlt => ?_)
    · have hne : (⟨n, hn⟩ : Fin g) ≠ i := fun h => by
        have hv : n = i.val := congrArg Fin.val h; omega
      rw [if_neg hne, if_pos hlt, if_pos (by omega : i.val < n + 1)]
      omega
    · refine Decidable.byCases (p := i.val = n) (fun heq => ?_) (fun heq => ?_)
      · have hfeq : (⟨n, hn⟩ : Fin g) = i := Fin.ext heq.symm
        rw [if_pos hfeq, if_neg hlt, if_pos (by omega : i.val < n + 1)]
        omega
      · have hne : (⟨n, hn⟩ : Fin g) ≠ i := fun h => heq (congrArg Fin.val h).symm
        rw [if_neg hne, if_neg hlt, if_neg (by omega : ¬ i.val < n + 1)]
        omega

private theorem weightSum_basis {g : Nat} (i : Fin g) :
    weightSum (basisWeight i) = 1 := by
  unfold weightSum
  rw [weightSumAux_basis i g (Nat.le_refl g), if_pos i.isLt]

private theorem weightSum_inGPosCone {g : Nat} {δ : Weight g}
    (h : InGPosCone δ) : 0 ≤ weightSum δ ∧ weightSum δ % 2 = 0 := by
  induction h with
  | zero => rw [weightSum_zero]; omega
  | add _ hα ih =>
    rw [weightSum_add]
    rcases hα with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
    · rw [weightSum_sub, weightSum_basis, weightSum_basis]; omega
    · rw [weightSum_add, weightSum_basis, weightSum_basis]; omega

/-! ### Part 5: Exact Levi constituent multiplicity `= 1` for `ρ_k` and `ρ_{k'}` -/

private theorem mem_le_sum_map {g : Nat} (cs : List (MConstituent g))
    (μ : Weight g) (c : MConstituent g) (hc : c ∈ cs) :
    c.mod.mult μ ≤ (cs.map (fun x => x.mod.mult μ)).sum := by
  induction cs with
  | nil => cases hc
  | cons a rest ih =>
    change _ ≤ a.mod.mult μ + (rest.map (fun x => x.mod.mult μ)).sum
    cases hc with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

private theorem constituentCount_zero_of_sum_zero {g : Nat}
    (cs : List (MConstituent g)) (target : Weight g)
    (hsum : (cs.map (fun c => c.mod.mult target)).sum = 0) :
    constituentCount cs target = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    change c.mod.mult target + (rest.map (fun x => x.mod.mult target)).sum = 0 at hsum
    have hc0 : c.mod.mult target = 0 := by omega
    have hr0 : (rest.map (fun x => x.mod.mult target)).sum = 0 := by omega
    have hne : c.hw ≠ target := by
      intro heq
      have h1 : c.mod.mult target = 1 := by rw [← heq]; exact c.mod.mult_highest
      omega
    change (if weightEqb c.hw target then 1 else 0) + constituentCount rest target = 0
    rw [weightEqb_false_of_ne hne, ih hr0]; rfl

private theorem constituentCount_eq_one_of_unique_contrib {g : Nat}
    (cs : List (MConstituent g)) (target : Weight g)
    (hsum : (cs.map (fun c => c.mod.mult target)).sum = 1)
    (huniq : ∀ c : MConstituent g, c ∈ cs → 0 < c.mod.mult target → c.hw = target) :
    constituentCount cs target = 1 := by
  induction cs with
  | nil =>
    change 0 = 1 at hsum
    omega
  | cons c rest ih =>
    change c.mod.mult target + (rest.map (fun x => x.mod.mult target)).sum = 1 at hsum
    change (if weightEqb c.hw target then 1 else 0) + constituentCount rest target = 1
    cases hb : weightEqb c.hw target
    · have hne : c.hw ≠ target := fun h => by
        rw [h, weightEqb_self] at hb; cases hb
      have hc0 : c.mod.mult target = 0 := by
        cases hm : c.mod.mult target
        · rfl
        · exfalso
          exact hne (huniq c (List.Mem.head rest) (by rw [hm]; omega))
      have hr1 : (rest.map (fun x => x.mod.mult target)).sum = 1 := by omega
      have hrest := ih hr1 (fun x hx hpos => huniq x (List.Mem.tail c hx) hpos)
      rw [hrest]; rfl
    · have heq : c.hw = target := (weightEqb_true_iff c.hw target).mp hb
      have hc1 : c.mod.mult target = 1 := by rw [← heq]; exact c.mod.mult_highest
      have hr0 : (rest.map (fun x => x.mod.mult target)).sum = 0 := by omega
      rw [constituentCount_zero_of_sum_zero rest target hr0]; rfl

private theorem constituentCount_add_le_length {g : Nat}
    (cs : List (MConstituent g)) {u v : Weight g} (hne : u ≠ v) :
    constituentCount cs u + constituentCount cs v ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
    change ((if weightEqb c.hw u then 1 else 0) + constituentCount rest u) +
      ((if weightEqb c.hw v then 1 else 0) + constituentCount rest v) ≤ rest.length + 1
    cases h1 : weightEqb c.hw u
    · cases h2 : weightEqb c.hw v <;> simp <;> omega
    · have hcu : c.hw = u := (weightEqb_true_iff c.hw u).mp h1
      have h2 : weightEqb c.hw v = false := weightEqb_false_of_ne (by rw [hcu]; exact hne)
      rw [h2]
      simp
      omega

private theorem levi_restriction_main {g : Nat} (k : Weight g) (hk : IsGDominant k)
    (V : GWeightModule g k) (D : LeviDecomposition V) :
    constituentCount D.constituents k = 1 ∧
    constituentCount D.constituents (dualWeight k) = 1 ∧
    (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0) ∧
    (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight (dualWeight k) α) = 0) ∧
    (∀ μ : Weight g, 0 < V.mult μ →
      -(weightSum k) ≤ weightSum μ ∧
      weightSum μ ≤ weightSum k ∧
      (weightSum k - weightSum μ) % 2 = 0) ∧
    (∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ) ∧
    (k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length) := by
  have hcount_k : constituentCount D.constituents k = 1 := by
    apply constituentCount_eq_one_of_unique_contrib
    · rw [← D.sum_mult k, V.mult_highest]
    · intro c hc hpos
      have h1 : InGPosCone (subWeight c.hw k) :=
        inMPosCone_to_inGPosCone (c.mod.support_le k hpos)
      have hVc : 0 < V.mult c.hw := by
        rw [D.sum_mult c.hw]
        have hle := mem_le_sum_map D.constituents c.hw c hc
        rw [c.mod.mult_highest] at hle
        omega
      have h2 : InGPosCone (subWeight k c.hw) := V.support_le c.hw hVc
      exact inGPosCone_antisym h1 h2
  have hcount_dual : constituentCount D.constituents (dualWeight k) = 1 := by
    apply constituentCount_eq_one_of_unique_contrib
    · rw [← D.sum_mult (dualWeight k)]
      have hw := V.weyl_inv (wRel g) k
      rw [weylAct_wRel, V.mult_highest] at hw
      exact hw
    · intro c hc hpos
      have h1m : InMPosCone (subWeight c.hw (dualWeight k)) :=
        c.mod.support_le (dualWeight k) hpos
      have h1d : InMPosCone (subWeight (dualWeight c.hw) k) := by
        have htmp := inMPosCone_dual h1m
        rw [dualWeight_sub, dualWeight_dualWeight] at htmp
        exact htmp
      have h1 : InGPosCone (subWeight (dualWeight c.hw) k) :=
        inMPosCone_to_inGPosCone h1d
      have hVc : 0 < V.mult c.hw := by
        rw [D.sum_mult c.hw]
        have hle := mem_le_sum_map D.constituents c.hw c hc
        rw [c.mod.mult_highest] at hle
        omega
      have hVcd : 0 < V.mult (dualWeight c.hw) := by
        have hw := V.weyl_inv (wRel g) c.hw
        rw [weylAct_wRel] at hw
        omega
      have h2 : InGPosCone (subWeight k (dualWeight c.hw)) :=
        V.support_le (dualWeight c.hw) hVcd
      have heq : dualWeight c.hw = k := inGPosCone_antisym h1 h2
      rw [← dualWeight_dualWeight c.hw, heq]
  have htop_k : ∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0 := by
    intro α hα
    cases hm : V.mult (addWeight k α)
    · rfl
    · exfalso
      have hcone := V.support_le (addWeight k α) (by rw [hm]; omega)
      rw [subWeight_addWeight_left] at hcone
      exact inGPosCone_neg_root_false (Or.inl hα) hcone
  have htop_dual : ∀ α : Weight g, IsLeviPosRoot α →
      V.mult (addWeight (dualWeight k) α) = 0 := by
    intro α hα
    have hw := V.weyl_inv (wRel g) (addWeight (dualWeight k) α)
    rw [weylAct_wRel, dualWeight_add, dualWeight_dualWeight] at hw
    rw [← hw]
    exact htop_k (dualWeight α) (dualWeight_leviPos_imp hα)
  have hself_dual : ∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ := by
    intro μ
    have hw := V.weyl_inv (w0G g) μ
    exact hw
  have hsum_bounds : ∀ μ : Weight g, 0 < V.mult μ →
      -(weightSum k) ≤ weightSum μ ∧
      weightSum μ ≤ weightSum k ∧
      (weightSum k - weightSum μ) % 2 = 0 := by
    intro μ hpos
    have h1 := weightSum_inGPosCone (V.support_le μ hpos)
    rw [weightSum_sub] at h1
    have hpos_neg : 0 < V.mult (negWeight μ) := by rw [hself_dual]; exact hpos
    have h2 := weightSum_inGPosCone (V.support_le (negWeight μ) hpos_neg)
    rw [weightSum_sub, weightSum_neg] at h2
    omega
  have hdist : k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length := by
    intro hne0
    have hne : dualWeight k ≠ k := by
      intro heq
      apply hne0
      funext i
      have h1 : 0 ≤ k i := hk.2 i
      have h2 : 0 ≤ k (revFin i) := hk.2 (revFin i)
      have hi := congrFun heq i
      change -(k (revFin i)) = k i at hi
      change k i = 0
      omega
    refine ⟨hne, ?_⟩
    have hle := constituentCount_add_le_length D.constituents hne.symm
    omega
  exact ⟨hcount_k, hcount_dual, htop_k, htop_dual, hsum_bounds, hself_dual, hdist⟩

/-! ### Part 6: Non-vacuity witness — Standard `2g`-dimensional representation `V_{e_1, 0}` -/

private def existsBasisAux {g : Nat} (μ : Weight g) : (n : Nat) → n ≤ g → Bool
  | 0, _ => false
  | n + 1, hn => existsBasisAux μ n (by omega) || weightEqb μ (basisWeight ⟨n, hn⟩)

private def isBasisWeightb {g : Nat} (μ : Weight g) : Bool :=
  existsBasisAux μ g (Nat.le_refl g)

private theorem existsBasisAux_true_iff {g : Nat} (μ : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      existsBasisAux μ n hn = true ↔ ∃ i : Fin g, i.val < n ∧ μ = basisWeight i
  | 0, _ =>
    ⟨fun h => Bool.noConfusion h, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i.val)⟩
  | n + 1, hn => by
    constructor
    · intro h
      change (existsBasisAux μ n (by omega) || weightEqb μ (basisWeight ⟨n, hn⟩)) = true at h
      rcases (Bool.or_eq_true _ _).mp h with h1 | h2
      · rcases (existsBasisAux_true_iff μ n (by omega)).mp h1 with ⟨i, hi, heq⟩
        exact ⟨i, by omega, heq⟩
      · exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, (weightEqb_true_iff _ _).mp h2⟩
    · rintro ⟨i, hi, heq⟩
      change (existsBasisAux μ n (by omega) || weightEqb μ (basisWeight ⟨n, hn⟩)) = true
      apply (Bool.or_eq_true _ _).mpr
      refine Decidable.byCases (p := i.val < n) (fun hlt => ?_) (fun hlt => ?_)
      · exact Or.inl ((existsBasisAux_true_iff μ n (by omega)).mpr ⟨i, hlt, heq⟩)
      · have hfeq : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
        rw [hfeq] at heq
        exact Or.inr ((weightEqb_true_iff _ _).mpr heq)

private theorem isBasisWeightb_true_iff {g : Nat} (μ : Weight g) :
    isBasisWeightb μ = true ↔ ∃ i : Fin g, μ = basisWeight i := by
  constructor
  · intro h
    rcases (existsBasisAux_true_iff μ g (Nat.le_refl g)).mp h with ⟨i, _, heq⟩
    exact ⟨i, heq⟩
  · rintro ⟨i, heq⟩
    exact (existsBasisAux_true_iff μ g (Nat.le_refl g)).mpr ⟨i, i.isLt, heq⟩

private theorem basisWeight_ne_neg_basisWeight {g : Nat} (i j : Fin g) :
    basisWeight i ≠ negWeight (basisWeight j) := by
  intro h
  have hi := congrFun h i
  change (if i = i then (1 : Int) else 0) = -(if i = j then (1 : Int) else 0) at hi
  refine Decidable.byCases (p := i = j) (fun hij => ?_) (fun hij => ?_)
  · rw [if_pos rfl, if_pos hij] at hi; omega
  · rw [if_pos rfl, if_neg hij] at hi; omega

private theorem weylAct_basis {g : Nat} (w : WeylCg g) (i : Fin g) :
    weylAct w (basisWeight i) =
      if w.signs (w.perm i) then basisWeight (w.perm i)
      else negWeight (basisWeight (w.perm i)) := by
  funext j
  change (if w.signs j then (if w.invPerm j = i then (1 : Int) else 0)
      else -(if w.invPerm j = i then (1 : Int) else 0)) = _
  have hiff : (w.invPerm j = i) ↔ (j = w.perm i) :=
    ⟨fun h => by rw [← h, w.right_inv], fun h => by rw [h, w.left_inv]⟩
  refine Decidable.byCases (p := j = w.perm i) (fun hj => ?_) (fun hj => ?_)
  · subst hj
    cases hs : w.signs (w.perm i) <;>
      simp [w.left_inv, basisWeight, negWeight]
  · have hne : w.invPerm j ≠ i := fun h => hj (hiff.mp h)
    cases hs : w.signs (w.perm i) <;> cases hsj : w.signs j <;>
      simp [hne, hj, basisWeight, negWeight]

private theorem weylAct_neg_basis {g : Nat} (w : WeylCg g) (i : Fin g) :
    weylAct w (negWeight (basisWeight i)) =
      if w.signs (w.perm i) then negWeight (basisWeight (w.perm i))
      else basisWeight (w.perm i) := by
  funext j
  change (if w.signs j then -(if w.invPerm j = i then (1 : Int) else 0)
      else -(-(if w.invPerm j = i then (1 : Int) else 0))) = _
  have hiff : (w.invPerm j = i) ↔ (j = w.perm i) :=
    ⟨fun h => by rw [← h, w.right_inv], fun h => by rw [h, w.left_inv]⟩
  refine Decidable.byCases (p := j = w.perm i) (fun hj => ?_) (fun hj => ?_)
  · subst hj
    cases hs : w.signs (w.perm i) <;>
      simp [w.left_inv, basisWeight, negWeight]
  · have hne : w.invPerm j ≠ i := fun h => hj (hiff.mp h)
    cases hs : w.signs (w.perm i) <;> cases hsj : w.signs j <;>
      simp [hne, hj, basisWeight, negWeight]

private def weylInv {g : Nat} (w : WeylCg g) : WeylCg g where
  signs := fun i => w.signs (w.perm i)
  perm := w.invPerm
  invPerm := w.perm
  left_inv := w.right_inv
  right_inv := w.left_inv

private theorem weylAct_weylInv {g : Nat} (w : WeylCg g) (μ : Weight g) :
    weylAct (weylInv w) (weylAct w μ) = μ := by
  funext i
  change (if w.signs (w.perm i) then
      (if w.signs (w.perm i) then μ (w.invPerm (w.perm i)) else -(μ (w.invPerm (w.perm i))))
    else
      -(if w.signs (w.perm i) then μ (w.invPerm (w.perm i)) else -(μ (w.invPerm (w.perm i))))) = μ i
  rw [w.left_inv]
  cases w.signs (w.perm i) <;> simp

private theorem std_witness (g : Nat) (hg : 1 ≤ g) :
    let e1 : Weight g := basisWeight ⟨0, hg⟩
    IsGDominant e1 ∧
    ∃ (V : GWeightModule g e1) (D : LeviDecomposition V),
      D.constituents.length = 2 ∧
      constituentCount D.constituents e1 = 1 ∧
      constituentCount D.constituents (dualWeight e1) = 1 := by
  let i0 : Fin g := ⟨0, hg⟩
  let e1 : Weight g := basisWeight i0
  have hdom : IsGDominant e1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      change (if j = i0 then (1 : Int) else 0) ≤ (if i = i0 then (1 : Int) else 0)
      have hjne : j ≠ i0 := fun h => by
        have hv : j.val = 0 := congrArg Fin.val h
        omega
      rw [if_neg hjne]
      refine Decidable.byCases (p := i = i0) (fun hi => by simp [hi]) (fun hi => by simp [hi])
    · intro i
      change (0 : Int) ≤ (if i = i0 then 1 else 0)
      refine Decidable.byCases (p := i = i0) (fun hi => by simp [hi]) (fun hi => by simp [hi])
  let posMult : Weight g → Nat := fun μ => if isBasisWeightb μ then 1 else 0
  let negMult : Weight g → Nat := fun μ => if isBasisWeightb (negWeight μ) then 1 else 0
  let posMod : MWeightModule g e1 :=
    { mult := posMult
      mult_highest := by
        change (if isBasisWeightb (basisWeight i0) then 1 else 0) = 1
        rw [(isBasisWeightb_true_iff _).mpr ⟨i0, rfl⟩]
        rfl
      support_le := by
        intro μ hpos
        have hb : isBasisWeightb μ = true := by
          cases h : isBasisWeightb μ
          · simp [posMult, h] at hpos
          · rfl
        rcases (isBasisWeightb_true_iff μ).mp hb with ⟨i, rfl⟩
        refine Decidable.byCases (p := i = i0) (fun hi => ?_) (fun hi => ?_)
        · rw [hi, subWeight_self]
          exact InMPosCone.zero
        · have hlt : i0.val < i.val := by
            have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
            change 0 < i.val
            omega
          have hadd : subWeight e1 (basisWeight i) =
              addWeight (zeroWeight g) (subWeight (basisWeight i0) (basisWeight i)) := by
            funext m
            change e1 m - basisWeight i m = 0 + (e1 m - basisWeight i m)
            omega
          rw [hadd]
          exact InMPosCone.add InMPosCone.zero ⟨i0, i, hlt, rfl⟩ }
  let negMod : MWeightModule g (dualWeight e1) :=
    { mult := negMult
      mult_highest := by
        change (if isBasisWeightb (negWeight (dualWeight (basisWeight i0))) then 1 else 0) = 1
        rw [dualWeight_basis, negWeight_negWeight,
          (isBasisWeightb_true_iff _).mpr ⟨revFin i0, rfl⟩]
        rfl
      support_le := by
        intro μ hpos
        have hb : isBasisWeightb (negWeight μ) = true := by
          cases h : isBasisWeightb (negWeight μ)
          · simp [negMult, h] at hpos
          · rfl
        rcases (isBasisWeightb_true_iff (negWeight μ)).mp hb with ⟨i, hi⟩
        have hμ : μ = negWeight (basisWeight i) := by
          rw [← negWeight_negWeight μ, hi]
        rw [hμ, dualWeight_basis]
        refine Decidable.byCases (p := i = revFin i0) (fun hrev => ?_) (fun hrev => ?_)
        · rw [hrev, subWeight_self]
          exact InMPosCone.zero
        · have hlt : i.val < (revFin i0).val := by
            have hltg := i.isLt
            have hne : i.val ≠ g - 1 := fun h => hrev (Fin.ext (by
              change i.val = g - 1 - 0; omega))
            change i.val < g - 1 - 0
            omega
          have hadd : subWeight (negWeight (basisWeight (revFin i0))) (negWeight (basisWeight i)) =
              addWeight (zeroWeight g) (subWeight (basisWeight i) (basisWeight (revFin i0))) := by
            funext m
            change -(basisWeight (revFin i0) m) - -(basisWeight i m) =
              0 + (basisWeight i m - basisWeight (revFin i0) m)
            omega
          rw [hadd]
          exact InMPosCone.add InMPosCone.zero ⟨i, revFin i0, hlt, rfl⟩ }
  have hweyl_std : ∀ (w : WeylCg g) (μ : Weight g),
      posMult (weylAct w μ) + negMult (weylAct w μ) = posMult μ + negMult μ := by
    have himp : ∀ (w : WeylCg g) (μ : Weight g),
        (isBasisWeightb μ = true ∨ isBasisWeightb (negWeight μ) = true) →
        (isBasisWeightb (weylAct w μ) = true ∨ isBasisWeightb (negWeight (weylAct w μ)) = true) := by
      intro w μ h
      rcases h with h1 | h2
      · rcases (isBasisWeightb_true_iff μ).mp h1 with ⟨i, rfl⟩
        rw [weylAct_basis]
        cases hs : w.signs (w.perm i)
        · right
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [negWeight_negWeight]
          exact (isBasisWeightb_true_iff _).mpr ⟨w.perm i, rfl⟩
        · left
          simp only [↓reduceIte]
          exact (isBasisWeightb_true_iff _).mpr ⟨w.perm i, rfl⟩
      · rcases (isBasisWeightb_true_iff (negWeight μ)).mp h2 with ⟨i, hi⟩
        have hμ : μ = negWeight (basisWeight i) := by rw [← negWeight_negWeight μ, hi]
        rw [hμ, weylAct_neg_basis]
        cases hs : w.signs (w.perm i)
        · left
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (isBasisWeightb_true_iff _).mpr ⟨w.perm i, rfl⟩
        · right
          simp only [↓reduceIte]
          rw [negWeight_negWeight]
          exact (isBasisWeightb_true_iff _).mpr ⟨w.perm i, rfl⟩
    have hdisj : ∀ (ν : Weight g),
        ¬ (isBasisWeightb ν = true ∧ isBasisWeightb (negWeight ν) = true) := by
      intro ν ⟨h1, h2⟩
      rcases (isBasisWeightb_true_iff ν).mp h1 with ⟨i, hi⟩
      rcases (isBasisWeightb_true_iff (negWeight ν)).mp h2 with ⟨j, hj⟩
      have hν : ν = negWeight (basisWeight j) := by rw [← negWeight_negWeight ν, hj]
      exact basisWeight_ne_neg_basisWeight i j (hi.symm.trans hν)
    intro w μ
    have hiff : (isBasisWeightb (weylAct w μ) = true ∨ isBasisWeightb (negWeight (weylAct w μ)) = true) ↔
        (isBasisWeightb μ = true ∨ isBasisWeightb (negWeight μ) = true) :=
      ⟨fun h => by
        have h' := himp (weylInv w) (weylAct w μ) h
        rwa [weylAct_weylInv] at h',
       himp w μ⟩
    have hval : ∀ (ν : Weight g),
        posMult ν + negMult ν =
          if isBasisWeightb ν || isBasisWeightb (negWeight ν) then 1 else 0 := by
      intro ν
      cases h1 : isBasisWeightb ν <;> cases h2 : isBasisWeightb (negWeight ν)
      · simp [posMult, negMult, h1, h2]
      · simp [posMult, negMult, h1, h2]
      · simp [posMult, negMult, h1, h2]
      · exact absurd ⟨h1, h2⟩ (hdisj ν)
    rw [hval (weylAct w μ), hval μ]
    have hbeq : (isBasisWeightb (weylAct w μ) || isBasisWeightb (negWeight (weylAct w μ))) =
        (isBasisWeightb μ || isBasisWeightb (negWeight μ)) := by
      cases hb1 : (isBasisWeightb (weylAct w μ) || isBasisWeightb (negWeight (weylAct w μ))) <;>
        cases hb2 : (isBasisWeightb μ || isBasisWeightb (negWeight μ))
      · rfl
      · exfalso
        have h := hiff.mpr ((Bool.or_eq_true _ _).mp hb2)
        have h' := (Bool.or_eq_true _ _).mpr h
        rw [hb1] at h'; cases h'
      · exfalso
        have h := hiff.mp ((Bool.or_eq_true _ _).mp hb1)
        have h' := (Bool.or_eq_true _ _).mpr h
        rw [hb2] at h'; cases h'
      · rfl
    rw [hbeq]
  let V : GWeightModule g e1 :=
    { mult := fun μ => posMult μ + negMult μ
      mult_highest := by
        have h1 : posMult e1 = 1 := posMod.mult_highest
        have h2 : negMult e1 = 0 := by
          cases hb : isBasisWeightb (negWeight e1)
          · simp [negMult, hb]
          · exfalso
            rcases (isBasisWeightb_true_iff (negWeight e1)).mp hb with ⟨j, hj⟩
            have he1 : e1 = negWeight (basisWeight j) := by
              rw [← negWeight_negWeight e1, hj]
            exact basisWeight_ne_neg_basisWeight i0 j he1
        omega
      support_le := by
        intro μ hpos
        refine Decidable.byCases (p := 0 < posMult μ) (fun hp => ?_) (fun hp => ?_)
        · exact inMPosCone_to_inGPosCone (posMod.support_le μ hp)
        · have hn : 0 < negMult μ := by omega
          have hb : isBasisWeightb (negWeight μ) = true := by
            cases h : isBasisWeightb (negWeight μ)
            · simp [negMult, h] at hn
            · rfl
          rcases (isBasisWeightb_true_iff (negWeight μ)).mp hb with ⟨i, hi⟩
          have hμ : μ = negWeight (basisWeight i) := by rw [← negWeight_negWeight μ, hi]
          rw [hμ]
          have hadd : subWeight e1 (negWeight (basisWeight i)) =
              addWeight (zeroWeight g) (addWeight (basisWeight i0) (basisWeight i)) := by
            funext m
            change e1 m - -(basisWeight i m) = 0 + (e1 m + basisWeight i m)
            omega
          rw [hadd]
          exact InGPosCone.add InGPosCone.zero
            (Or.inr ⟨i0, i, Nat.zero_le i.val, rfl⟩)
      weyl_inv := hweyl_std }
  let cPos : MConstituent g := ⟨e1, hdom.1, posMod⟩
  let cNeg : MConstituent g := ⟨dualWeight e1, isMDominant_dual hdom.1, negMod⟩
  let D : LeviDecomposition V :=
    { constituents := [cPos, cNeg]
      sum_mult := fun μ => by
        change posMult μ + negMult μ = posMult μ + (negMult μ + 0)
        omega }
  have hmain := levi_restriction_main e1 hdom V D
  exact ⟨hdom, V, D, rfl, hmain.1, hmain.2.1⟩

end OMA.P_mo_344744

theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  refine ⟨?_, OMA.P_mo_344744.std_witness⟩
  intro g k hk
  refine ⟨hk.1, OMA.P_mo_344744.isMDominant_dual hk.1, ?_, ?_⟩
  · exact ⟨OMA.P_mo_344744.wRel g, rfl,
      OMA.P_mo_344744.weylAct_wRel_leviPos,
      OMA.P_mo_344744.weylAct_wRel_siegelPos⟩
  · intro V D
    exact OMA.P_mo_344744.levi_restriction_main k hk V D
