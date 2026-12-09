import OMAStatements.S_mo_356907

open OMA.S_mo_356907

/-! ### Part 1: Retraction characterization of `𝔸¹`-locality -/

private theorem pull_zeroSec_pr (S : A1Site) (F : NisRepresentable S) (X : S.Obj)
    (x : F.sec X) : F.pull (S.zeroSec X) (F.pull (S.pr X) x) = x := by
  rw [← F.pull_comp, S.pr_zeroSec, F.pull_id]

private theorem a1Local_iff_retract (S : A1Site) (F : NisRepresentable S) :
    IsA1Local F ↔
      ∀ X (y : F.sec (S.A1 X)), F.pull (S.pr X) (F.pull (S.zeroSec X) y) = y := by
  constructor
  · intro hloc X y
    rcases (hloc X).2 y with ⟨x, hx⟩
    rw [← hx, pull_zeroSec_pr]
  · intro hret X
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h := congrArg (F.pull (S.zeroSec X)) hab
      rw [pull_zeroSec_pr, pull_zeroSec_pr] at h
      exact h
    · intro y
      exact ⟨F.pull (S.zeroSec X) y, hret X y⟩

/-! ### Part 2: Motivic fibrant-replacement collapse (`A1GenEquiv`) -/

private theorem bijective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsBijective f) (hg : IsBijective g) : IsBijective (fun x => g (f x)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    exact hf.1 x y (hg.1 (f x) (f y) hxy)
  · intro z
    rcases hg.2 z with ⟨y, hy⟩
    rcases hf.2 y with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [hx, hy]⟩

private theorem a1Local_inverts_genEquiv (S : A1Site) (F : NisRepresentable S)
    (hloc : IsA1Local F) :
    ∀ {X Y} (f : S.Hom X Y), A1GenEquiv S f → IsBijective (F.pull f) := by
  intro X Y f hf
  induction hf with
  | id X =>
    refine ⟨?_, ?_⟩
    · intro a b hab
      rw [F.pull_id, F.pull_id] at hab
      exact hab
    · intro y
      exact ⟨y, F.pull_id y⟩
  | pr X =>
    exact hloc X
  | zeroSec X =>
    have hret := (a1Local_iff_retract S F).mp hloc X
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h := congrArg (F.pull (S.pr X)) hab
      rw [hret a, hret b] at h
      exact h
    · intro y
      exact ⟨F.pull (S.pr X) y, pull_zeroSec_pr S F X y⟩
  | comp _ _ ihf ihg =>
    have hbij := bijective_comp ihg ihf
    refine ⟨?_, ?_⟩
    · intro a b hab
      rw [F.pull_comp, F.pull_comp] at hab
      exact hbij.1 a b hab
    · intro y
      rcases hbij.2 y with ⟨x, hx⟩
      exact ⟨x, (F.pull_comp _ _ x).trans hx⟩

/-! ### Part 3: Smooth-scheme weight-0 motivic Eilenberg–MacLane theorem -/

private theorem smooth_weight_zero_a1Local (S : A1Site) (A : Type) (a0 : A)
    (C : ConstantSheafCohomology S A a0)
    (hpi0 : Pi0A1Invariant C) (hvan : SmoothWeightZeroVanishing C) (n : Nat) :
    IsA1Local (C.H n) := by
  cases n with
  | zero =>
    apply (a1Local_iff_retract S (C.H 0)).mpr
    intro X y
    have hfn :
        (C.h0_iso (S.A1 X)) ((C.H 0).pull (S.pr X) ((C.H 0).pull (S.zeroSec X) y)) =
        (C.h0_iso (S.A1 X)) y := by
      funext c
      rw [C.h0_nat, C.h0_nat]
      have hc : C.pi0Map (S.zeroSec X) (C.pi0Map (S.pr X) c) = c := by
        apply (hpi0 X).1
        rw [← C.pi0Map_comp, S.pr_zeroSec, C.pi0Map_id]
      rw [hc]
    have hinv := congrArg (C.h0_iso (S.A1 X)).symm hfn
    rw [(C.h0_iso (S.A1 X)).symm_apply_apply, (C.h0_iso (S.A1 X)).symm_apply_apply] at hinv
    exact hinv
  | succ m =>
    apply (a1Local_iff_retract S (C.H (m + 1))).mpr
    intro X y
    exact (hvan m (S.A1 X) _).trans (hvan m (S.A1 X) y).symm

/-! ### Parts 4 & 5: Concrete affine-space site and positive/negative witnesses -/

/-- Affine-space site `𝔸^n` (`n : Nat`) with morphisms given by maps of `ℤ`-points
    `(Fin m → Int) → (Fin n → Int)` and `A1 n = n + 1`. -/
private def affineSite : A1Site where
  Obj := Nat
  Hom m n := (Fin m → Int) → (Fin n → Int)
  id _ := fun v => v
  comp f g := fun v => g (f v)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  A1 n := n + 1
  pr n := fun v i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  zeroSec n := fun v j => if h : j.val < n then v ⟨j.val, h⟩ else 0
  pr_zeroSec n := by
    funext v
    funext i
    dsimp only
    rw [dif_pos i.isLt]

/-- Constant `ℤ`-valued Nisnevich-representable presheaf on `affineSite`. -/
private def constIntNis : NisRepresentable affineSite where
  sec _ := Int
  base _ := 0
  pull _ x := x
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_base _ := rfl

/-- Trivial (zero) Nisnevich-representable presheaf on `affineSite`. -/
private def trivialNis : NisRepresentable affineSite where
  sec _ := Unit
  base _ := ()
  pull _ _ := ()
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_base _ := rfl

private def intEquivUnitFun : Int ≃ (Unit → Int) where
  toFun a _ := a
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext (fun u => by cases u; rfl)

/-- Smooth-scheme weight-0 cohomology witness (`H^0 = ℤ`, `H^{n+1} = 0`). -/
private def smoothWitness : ConstantSheafCohomology affineSite Int 0 where
  H
    | 0 => constIntNis
    | _ + 1 => trivialNis
  pi0 _ := Unit
  pi0Map _ _ := ()
  pi0Map_id _ := rfl
  pi0Map_comp _ _ _ := rfl
  h0_iso _ := intEquivUnitFun
  h0_nat _ _ _ := rfl
  h0_base _ _ := rfl

/-- Singular nodal-curve witness (`H^0 = ℤ`, `H^1 = ℤ`, `H^{n+2} = 0`, all `𝔸¹`-invariant). -/
private def nodalWitness : ConstantSheafCohomology affineSite Int 0 where
  H
    | 0 => constIntNis
    | 1 => constIntNis
    | _ + 2 => trivialNis
  pi0 _ := Unit
  pi0Map _ _ := ()
  pi0Map_id _ := rfl
  pi0Map_comp _ _ _ := rfl
  h0_iso _ := intEquivUnitFun
  h0_nat _ _ _ := rfl
  h0_base _ _ := rfl

/-- Non-`𝔸¹`-local negative witness: regular/coordinate functions `(Fin n → Int) → Int`
    (so `F(𝔸¹)` contains the non-constant coordinate function `t`, unlike `F(pt)`). -/
private def coordFuncNis : NisRepresentable affineSite where
  sec n := (Fin n → Int) → Int
  base _ := fun _ => 0
  pull f s := fun v => s (f v)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_base _ := rfl

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_356907.main := by
  refine ⟨a1Local_iff_retract, a1Local_inverts_genEquiv, smooth_weight_zero_a1Local,
    ?_, ?_, ?_⟩
  -- (4a) Smooth-scheme positive witness
  · have hpi0 : Pi0A1Invariant smoothWitness := fun _ =>
      ⟨fun a b _ => by cases a; cases b; rfl, fun c => ⟨(), by cases c; rfl⟩⟩
    have hvan : SmoothWeightZeroVanishing smoothWitness := fun _ _ x => by
      cases x; rfl
    refine ⟨affineSite, smoothWitness, hpi0, hvan,
      smooth_weight_zero_a1Local affineSite Int 0 smoothWitness hpi0 hvan, ?_⟩
    refine ⟨(0 : Nat), (1 : Int), ?_⟩
    show (1 : Int) ≠ 0
    decide
  -- (4b) Singular nodal-curve separation witness
  · refine ⟨affineSite, nodalWitness, ?_, ?_, ?_⟩
    · intro n X
      cases n with
      | zero => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
      | succ m =>
        cases m with
        | zero => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
        | succ _ => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    · intro hvan
      have h10 : (1 : Int) = 0 := hvan 0 (0 : Nat) (1 : Int)
      exact absurd h10 (by decide)
    · refine ⟨(0 : Nat), (1 : Int), ?_⟩
      show (1 : Int) ≠ 0
      decide
  -- (5) Negative witness: coordinate functions are not 𝔸¹-local
  · refine ⟨affineSite, coordFuncNis, ?_⟩
    intro hloc
    let coord0 : coordFuncNis.sec (affineSite.A1 (0 : Nat)) :=
      fun v => v ⟨0, Nat.zero_lt_one⟩
    rcases (hloc (0 : Nat)).2 coord0 with ⟨x, hx⟩
    have h0 := congrFun hx (fun _ => (0 : Int))
    have h1 := congrFun hx (fun _ => (1 : Int))
    have hpr : affineSite.pr (0 : Nat) (fun _ => (0 : Int)) = affineSite.pr (0 : Nat) (fun _ => (1 : Int)) :=
      funext (fun i => Fin.elim0 i)
    have h01 : (0 : Int) = 1 := by
      calc
        (0 : Int) = coord0 (fun _ => 0) := rfl
        _ = x (affineSite.pr (0 : Nat) (fun _ => 0)) := h0.symm
        _ = x (affineSite.pr (0 : Nat) (fun _ => 1)) := congrArg x hpr
        _ = coord0 (fun _ => 1) := h1
        _ = 1 := rfl
    exact absurd h01 (by decide)
