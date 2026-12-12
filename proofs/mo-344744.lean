import OMAStatements.S_mo_344744
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_344744
open scoped BigOperators

namespace OMA.P_mo_344744

variable {g : Nat}

theorem rev_lt (i j : Fin g) (h : i.val < j.val) : (revFin j).val < (revFin i).val := by
  simp only [revFin]
  omega

@[simp] theorem rev_twice (i : Fin g) : revFin (revFin i) = i := by
  apply Fin.ext
  simp only [revFin]
  omega

@[simp] theorem dual_twice (u : Weight g) : dualWeight (dualWeight u) = u := by
  funext i
  simp [dualWeight]

theorem rev_basis (i j : Fin g) : basisWeight i (revFin j) = basisWeight (revFin i) j := by
  have h : revFin j = i ↔ j = revFin i := by
    constructor <;> intro e <;> simpa using congrArg revFin e
  simp [basisWeight, h]

theorem dual_levi {α : Weight g} (h : IsLeviPosRoot α) : IsLeviPosRoot (dualWeight α) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, rev_lt i j hij, ?_⟩
  funext t
  simp [dualWeight, subWeight, rev_basis]

theorem dual_siegel {α : Weight g} (h : IsSiegelPosRoot α) :
    IsSiegelPosRoot (negWeight (dualWeight α)) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, ?_, ?_⟩
  · simp only [revFin]
    omega
  · funext t
    simp [negWeight, dualWeight, addWeight, rev_basis, add_comm]

theorem dual_sub (u v : Weight g) :
    dualWeight (subWeight u v) = subWeight (dualWeight u) (dualWeight v) := by
  funext i
  simp [dualWeight, subWeight]
  omega

theorem dual_cone {δ : Weight g} (h : InMPosCone δ) : InMPosCone (dualWeight δ) := by
  induction h with
  | zero =>
    have e : dualWeight (zeroWeight g) = zeroWeight g := by
      funext i
      simp [dualWeight, zeroWeight]
    rw [e]
    exact .zero
  | @add δ α _ hα ih =>
    have e : dualWeight (addWeight δ α) = addWeight (dualWeight δ) (dualWeight α) := by
      funext i
      simp [dualWeight, addWeight, add_comm]
    rw [e]
    exact .add ih (dual_levi hα)

def evalWeight (a : Weight g) (u : Weight g) : Int := ∑ i, a i * u i

@[simp] theorem eval_basis (a : Weight g) (i : Fin g) : evalWeight a (basisWeight i) = a i := by
  simp [evalWeight, basisWeight, mul_ite]

@[simp] theorem eval_zero (a : Weight g) : evalWeight a (zeroWeight g) = 0 := by
  simp [evalWeight, zeroWeight]

@[simp] theorem eval_add (a u v : Weight g) :
    evalWeight a (addWeight u v) = evalWeight a u + evalWeight a v := by
  simp [evalWeight, addWeight, mul_add, Finset.sum_add_distrib]

@[simp] theorem eval_sub (a u v : Weight g) :
    evalWeight a (subWeight u v) = evalWeight a u - evalWeight a v := by
  simp [evalWeight, subWeight, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem eval_neg (a u : Weight g) : evalWeight a (negWeight u) = -evalWeight a u := by
  simp [evalWeight, negWeight, Finset.sum_neg_distrib]

theorem sum_eval (u : Weight g) : weightSum u = evalWeight (fun _ => 1) u := by
  suffices h : ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux u n hn = ∑ i : Fin n, u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ by
    simpa [weightSum, evalWeight] using h g (le_refl g)
  intro n
  induction n with
  | zero => simp [weightSumAux]
  | succ n ih =>
    intro hn
    rw [Fin.sum_univ_castSucc, weightSumAux, ih]
    rfl

def score : Weight g := fun i => (g : Int) - i.val

theorem score_levi {α : Weight g} (h : IsLeviPosRoot α) : 0 < evalWeight score α := by
  obtain ⟨i, j, hij, rfl⟩ := h
  simp [score]
  omega

theorem score_g {δ : Weight g} (h : InGPosCone δ) : 0 ≤ evalWeight score δ := by
  induction h with
  | zero => simp
  | @add δ α _ hα ih =>
    rw [eval_add]
    rcases hα with hα | ⟨i, j, _, rfl⟩
    · have := score_levi hα
      omega
    · have := i.isLt
      have := j.isLt
      simp [score]
      omega

theorem score_m {δ : Weight g} (h : InMPosCone δ) :
    δ = zeroWeight g ∨ 0 < evalWeight score δ := by
  induction h with
  | zero => exact Or.inl rfl
  | @add δ α _ hα ih =>
    have := score_levi hα
    right
    rw [eval_add]
    rcases ih with rfl | hp
    · simpa using this
    · omega

theorem sum_g {δ : Weight g} (h : InGPosCone δ) :
    0 ≤ weightSum δ ∧ weightSum δ % 2 = 0 := by
  induction h with
  | zero => simp [sum_eval]
  | @add δ α _ hα ih =>
    rcases hα with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
      simp only [sum_eval, eval_add, eval_sub, eval_basis] at ih ⊢ <;> omega

theorem eqb_spec {u v : Weight g} : weightEqb u v = true ↔ u = v := by
  suffices h : ∀ (n : Nat) (hn : n ≤ g), weightEqAux u v n hn = true ↔
      ∀ i : Fin g, i.val < n → u i = v i by
    rw [weightEqb, h]
    exact ⟨fun h => funext fun i => h i i.isLt, fun e _ _ => congrFun e _⟩
  intro n
  induction n with
  | zero => simp [weightEqAux]
  | succ n ih =>
    intro hn
    rw [weightEqAux, Bool.and_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, hl⟩ i hi
      by_cases hin : i.val < n
      · exact hs i hin
      · have e : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
        simpa [e] using hl
    · exact fun h => ⟨fun i hi => h i (by omega), h ⟨n, hn⟩ (by simp)⟩

theorem entry_le (cs : List (MConstituent g)) (u : Weight g) (c : MConstituent g)
    (hc : c ∈ cs) : c.mod.mult u ≤ (cs.map (fun d => d.mod.mult u)).sum := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    simp only [List.mem_cons] at hc
    simp only [List.map_cons, List.sum_cons]
    rcases hc with rfl | hc
    · omega
    · have := ih hc
      omega

theorem count_sum (cs : List (MConstituent g)) (u : Weight g)
    (h : ∀ c ∈ cs, 0 < c.mod.mult u → c.hw = u) :
    constituentCount cs u = (cs.map (fun c => c.mod.mult u)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [constituentCount, List.map_cons, List.sum_cons,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    by_cases e : c.hw = u
    · have hm : c.mod.mult u = 1 := e ▸ c.mod.mult_highest
      simp [eqb_spec.mpr e, hm]
    · have hm : c.mod.mult u = 0 := by
        by_contra hn
        exact e (h c (by simp) (by omega))
      have hb : weightEqb c.hw u = false := by
        cases hb : weightEqb c.hw u
        · rfl
        · exact (e (eqb_spec.mp hb)).elim
      simp [hb, hm]

theorem vanish {k u : Weight g} (V : GWeightModule g k)
    (h : ∀ μ, 0 < V.mult μ → 0 ≤ evalWeight score (subWeight u μ))
    {α : Weight g} (ha : IsLeviPosRoot α) : V.mult (addWeight u α) = 0 := by
  by_contra hn
  have hp := score_levi ha
  have hn' := h (addWeight u α) (by omega)
  simp only [eval_sub, eval_add] at hn'
  omega

theorem count_top {k u : Weight g} (V : GWeightModule g k) (D : LeviDecomposition V)
    (h : ∀ μ, 0 < V.mult μ → 0 ≤ evalWeight score (subWeight u μ)) :
    constituentCount D.constituents u = V.mult u := by
  rw [count_sum, ← D.sum_mult]
  intro c hc hm
  have ht : 0 < V.mult c.hw := by
    rw [D.sum_mult]
    have hb := entry_le D.constituents c.hw c hc
    rw [c.mod.mult_highest] at hb
    omega
  have hs := h c.hw ht
  rcases score_m (c.mod.support_le u hm) with he | hp
  · funext i
    have hi := congrFun he i
    simp [subWeight, zeroWeight] at hi
    omega
  · simp only [eval_sub] at hs hp
    omega

theorem firstPart (k : Weight g) (hk : IsGDominant k) :
    IsMDominant k ∧
    IsMDominant (dualWeight k) ∧
    (∃ wRel : WeylCg g, weylAct wRel k = dualWeight k ∧
      (∀ α : Weight g, IsLeviPosRoot (weylAct wRel α) ↔ IsLeviPosRoot α) ∧
      (∀ α : Weight g, IsSiegelPosRoot (weylAct wRel α) ↔ IsSiegelPosRoot (negWeight α))) ∧
    (∀ (V : GWeightModule g k) (D : LeviDecomposition V),
      constituentCount D.constituents k = 1 ∧
      constituentCount D.constituents (dualWeight k) = 1 ∧
      (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0) ∧
      (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight (dualWeight k) α) = 0) ∧
      (∀ μ : Weight g, 0 < V.mult μ →
        -(weightSum k) ≤ weightSum μ ∧ weightSum μ ≤ weightSum k ∧
        (weightSum k - weightSum μ) % 2 = 0) ∧
      (∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ) ∧
      (k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length)) := by
  let w : WeylCg g := ⟨fun _ => false, revFin, revFin, rev_twice, rev_twice⟩
  have hd (u : Weight g) : weylAct w u = dualWeight u := rfl
  refine ⟨hk.1, fun i j h => neg_le_neg (hk.1 _ _ (rev_lt i j h)),
    ⟨w, hd k, ?_, ?_⟩, ?_⟩
  · intro α
    rw [hd]
    exact ⟨fun h => by simpa using dual_levi h, dual_levi⟩
  · intro α
    rw [hd]
    constructor
    · intro h
      have e : negWeight (dualWeight (dualWeight α)) = negWeight α := by rw [dual_twice]
      simpa only [e] using dual_siegel h
    · intro h
      have e : negWeight (dualWeight (negWeight α)) = dualWeight α := by
        funext i
        simp [negWeight, dualWeight]
      simpa only [e] using dual_siegel h
  · intro V D
    have inv (u : Weight g) : V.mult (dualWeight u) = V.mult u := by
      rw [← hd]
      exact V.weyl_inv w u
    have neginv (u : Weight g) : V.mult (negWeight u) = V.mult u :=
      V.weyl_inv ⟨fun _ => false, id, id, fun _ => rfl, fun _ => rfl⟩ u
    have top (u : Weight g) (hu : 0 < V.mult u) := score_g (V.support_le u hu)
    have dualExclude (u : Weight g) (hu : InMPosCone (subWeight u (dualWeight k)))
        (hv : 0 < V.mult u) : u = dualWeight k := by
      have ht := top (dualWeight u) (by simpa only [inv] using hv)
      have hm := dual_cone hu
      rw [dual_sub, dual_twice] at hm
      rcases score_m hm with he | hp
      · have e : dualWeight u = k := by
          funext i
          have hi := congrFun he i
          simp [subWeight, zeroWeight] at hi
          omega
        simpa using congrArg dualWeight e
      · simp only [eval_sub] at hp ht
        omega
    have hc := count_top V D top
    rw [V.mult_highest] at hc
    have hcd : constituentCount D.constituents (dualWeight k) = 1 := by
      rw [count_sum, ← D.sum_mult, inv, V.mult_highest]
      intro c hmem hp
      apply dualExclude c.hw (c.mod.support_le _ hp)
      rw [D.sum_mult]
      have := entry_le D.constituents c.hw c hmem
      rw [c.mod.mult_highest] at this
      omega
    refine ⟨hc, hcd, fun α h => vanish V top h, ?_, ?_, neginv, ?_⟩
    · intro α h
      have e : dualWeight (addWeight (dualWeight k) α) = addWeight k (dualWeight α) := by
        funext i
        simp [addWeight, dualWeight, add_comm]
      rw [← inv, e]
      exact vanish V top (dual_levi h)
    · intro u hu
      have h := sum_g (V.support_le u hu)
      have hn := sum_g (V.support_le (negWeight u) (by simpa only [neginv] using hu))
      simp only [sum_eval, eval_sub, eval_neg] at h hn ⊢
      omega
    · intro hn
      have ne : dualWeight k ≠ k := by
        intro e
        apply hn
        funext i
        have hi := congrFun e i
        have := hk.2 i
        have := hk.2 (revFin i)
        simp only [dualWeight] at hi
        change k i = 0
        omega
      refine ⟨ne, ?_⟩
      cases hcs : D.constituents with
      | nil => simp [hcs, constituentCount] at hc
      | cons c cs =>
        cases cs with
        | cons d ds => simp
        | nil =>
          have one (u : Weight g) (h : constituentCount [c] u = 1) : c.hw = u := by
            apply eqb_spec.mp
            cases e : weightEqb c.hw u <;> simp [constituentCount, e] at h ⊢
          exact (ne ((one _ (hcs ▸ hcd)).symm.trans (one _ (hcs ▸ hc)))).elim

noncomputable def indicator (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

theorem indicator_pos {P : Prop} : 0 < indicator P ↔ P := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem indicator_one {P : Prop} (h : P) : indicator P = 1 := by
  classical
  simp [indicator, h]

theorem indicator_split (P Q : Prop) (h : ¬ (P ∧ Q)) :
    indicator (P ∨ Q) = indicator P + indicator Q := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp_all [indicator]

def positiveBasis (u : Weight g) : Prop := ∃ i, u = basisWeight i
def negativeBasis (u : Weight g) : Prop := ∃ i, u = negWeight (basisWeight i)
def signedBasis (u : Weight g) : Prop := positiveBasis u ∨ negativeBasis u

theorem basis_ne (i j : Fin g) : basisWeight i ≠ negWeight (basisWeight j) := by
  intro e
  have h := congrFun e i
  by_cases hij : i = j <;> simp [basisWeight, negWeight, hij] at h

theorem orbit_fwd (w : WeylCg g) {u : Weight g} (h : signedBasis u) :
    signedBasis (weylAct w u) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    have he (j : Fin g) : w.invPerm j = i ↔ j = w.perm i := by
      constructor
      · intro h
        simpa only [w.right_inv] using congrArg w.perm h
      · rintro rfl
        exact w.left_inv i
    cases hs : w.signs (w.perm i)
  · right
    refine ⟨w.perm i, ?_⟩
    funext j
    by_cases hj : j = w.perm i
    · subst j
      simp [weylAct, basisWeight, negWeight, he, hs]
    · simp [weylAct, basisWeight, negWeight, he, hj]
  · left
    refine ⟨w.perm i, ?_⟩
    funext j
    by_cases hj : j = w.perm i
    · subst j
      simp [weylAct, basisWeight, he, hs]
    · simp [weylAct, basisWeight, he, hj]
  · left
    refine ⟨w.perm i, ?_⟩
    funext j
    by_cases hj : j = w.perm i
    · subst j
      simp [weylAct, basisWeight, negWeight, he, hs]
    · simp [weylAct, basisWeight, negWeight, he, hj]
  · right
    refine ⟨w.perm i, ?_⟩
    funext j
    by_cases hj : j = w.perm i
    · subst j
      simp [weylAct, basisWeight, negWeight, he, hs]
    · simp [weylAct, basisWeight, negWeight, he, hj]

theorem orbit_inv (w : WeylCg g) (u : Weight g) :
    signedBasis (weylAct w u) ↔ signedBasis u := by
  refine ⟨?_, orbit_fwd w⟩
  intro h
  let v : WeylCg g := ⟨fun i => w.signs (w.perm i), w.invPerm, w.perm, w.right_inv, w.left_inv⟩
  have e : weylAct v (weylAct w u) = u := by
    funext i
    cases hs : w.signs (w.perm i) <;> simp [weylAct, v, hs, w.left_inv]
  simpa only [e] using orbit_fwd v h

theorem single_root {i j : Fin g} (h : i.val ≤ j.val) :
    InMPosCone (subWeight (basisWeight i) (basisWeight j)) := by
  by_cases e : i = j
  · subst j
    have hz : subWeight (basisWeight i) (basisWeight i) = zeroWeight g := by
      funext t
      simp [subWeight, zeroWeight]
    rw [hz]
    exact .zero
  · have he : i.val ≠ j.val := fun h => e (Fin.ext h)
    have h' := InMPosCone.add (InMPosCone.zero (g := g))
      (show IsLeviPosRoot (subWeight (basisWeight i) (basisWeight j)) from ⟨i, j, by omega, rfl⟩)
    simpa only [show ∀ u : Weight g, addWeight (zeroWeight g) u = u from
      fun u => funext fun t => by simp [addWeight, zeroWeight]] using h'

theorem m_to_g {u : Weight g} (h : InMPosCone u) : InGPosCone u := by
  induction h with
  | zero => exact .zero
  | add _ h ih => exact .add ih (.inl h)

theorem standard (g : Nat) (hg : 1 ≤ g) :
    let e1 : Weight g := basisWeight ⟨0, hg⟩
    IsGDominant e1 ∧ ∃ (V : GWeightModule g e1) (D : LeviDecomposition V),
      D.constituents.length = 2 ∧ constituentCount D.constituents e1 = 1 ∧
        constituentCount D.constituents (dualWeight e1) = 1 := by
  let i0 : Fin g := ⟨0, hg⟩
  let il := revFin i0
  let a := basisWeight i0
  let b := negWeight (basisWeight il)
  have ha : IsGDominant a := by
    constructor
    · intro i j hij
      have hj : j ≠ i0 := by
        intro e
        subst j
        exact Nat.not_lt_zero _ hij
      simp [a, basisWeight, hj]
      split <;> omega
    · intro i
      simp [a, basisWeight]
      split <;> omega
  have eb : dualWeight a = b := by
    funext j
    simp [a, b, dualWeight, negWeight, il, rev_basis]
  have hb : IsMDominant b := by
    rw [← eb]
    exact fun i j h => neg_le_neg (ha.1 _ _ (rev_lt i j h))
  have pa : positiveBasis a := ⟨i0, rfl⟩
  have nb : negativeBasis b := ⟨il, rfl⟩
  let A : MConstituent g := ⟨a, ha.1, ⟨fun u => indicator (positiveBasis u),
    indicator_one pa, by
      intro u hu
      obtain ⟨i, rfl⟩ := indicator_pos.mp hu
      exact single_root (Nat.zero_le i.val)⟩⟩
  let B : MConstituent g := ⟨b, hb, ⟨fun u => indicator (negativeBasis u),
    indicator_one nb, by
      intro u hu
      obtain ⟨i, rfl⟩ := indicator_pos.mp hu
      have e : subWeight b (negWeight (basisWeight i)) =
          subWeight (basisWeight i) (basisWeight il) := by
        funext j
        simp [b, subWeight, negWeight]
        omega
      rw [e]
      apply single_root
      have := i.isLt
      simp [il, revFin, i0]
      omega⟩⟩
  let V : GWeightModule g a := ⟨fun u => indicator (signedBasis u),
    indicator_one (.inl pa), by
      intro u hu
      rcases indicator_pos.mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact m_to_g (single_root (Nat.zero_le i.val))
      · have e : subWeight a (negWeight (basisWeight i)) =
            addWeight (basisWeight i0) (basisWeight i) := by
          funext j
          simp [a, subWeight, addWeight, negWeight]
        rw [e]
        have h := InGPosCone.add (InGPosCone.zero (g := g))
          (show IsGPosRoot (addWeight (basisWeight i0) (basisWeight i)) from
            .inr ⟨i0, i, Nat.zero_le i.val, rfl⟩)
        simpa only [show ∀ u : Weight g, addWeight (zeroWeight g) u = u from
          fun u => funext fun j => by simp [addWeight, zeroWeight]] using h,
    fun w u => congrArg indicator (propext (orbit_inv w u))⟩
  let D : LeviDecomposition V := ⟨[A, B], fun u => by
    simp only [V, A, B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, signedBasis]
    exact indicator_split _ _ (by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact basis_ne i j (hi.symm.trans hj))⟩
  exact ⟨ha, V, D, rfl, (firstPart a ha).2.2.2 V D |>.1, (firstPart a ha).2.2.2 V D |>.2.1⟩

end OMA.P_mo_344744

open OMA.P_mo_344744

theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  exact ⟨fun _ k hk => firstPart k hk, standard⟩
