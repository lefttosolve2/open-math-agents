import OMAStatements.S_mo_250903

namespace OMA.S_mo_250903

/-! ### Part 1: Level-Shift Helpers for `ShiftedTSTModel` → `NFModel` -/

private def iterShift (S : ShiftedTSTModel) : ∀ n : Nat, S.T 0 ≃ S.T n
  | 0 => Equiv.refl (S.T 0)
  | n + 1 => (iterShift S n).trans (S.shift n)

private theorem iterShift_mem (S : ShiftedTSTModel) :
    ∀ n : Nat, ∀ a b : S.T 0,
      S.mem n (iterShift S n a) (iterShift S (n + 1) b) ↔ S.mem 0 a (S.shift 0 b)
  | 0 => fun _ _ => Iff.rfl
  | n + 1 => fun a b =>
      (S.shift_mem n (iterShift S n a) (iterShift S (n + 1) b)).symm.trans
        (iterShift_mem S n a b)

private theorem eval_shift_iff (S : ShiftedTSTModel) :
    ∀ (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ) (ρ : Nat → S.T 0),
      evalSetForm (S.T 0) (fun u v => S.mem 0 u (S.shift 0 v)) φ ρ ↔
        evalTST S.T S.mem φ σ h (fun k => iterShift S (σ k) (ρ k))
  | .eq i j, σ, h, ρ => by
      dsimp only [evalSetForm, evalTST]
      have h' : ∀ (m : Nat) (hm : σ i = m) (y : S.T 0),
          (ρ i = y) ↔ (hm ▸ iterShift S (σ i) (ρ i) = iterShift S m y) := by
        intro m hm y
        cases hm
        exact (iterShift S (σ i)).injective.eq_iff.symm
      exact h' (σ j) h (ρ j)
  | .mem i j, σ, h, ρ => by
      dsimp only [evalSetForm, evalTST]
      have h' : ∀ (m : Nat) (hm : σ i + 1 = m) (y : S.T 0),
          S.mem 0 (ρ i) (S.shift 0 y) ↔
            S.mem (σ i) (iterShift S (σ i) (ρ i)) (hm ▸ iterShift S m y) := by
        intro m hm y
        cases hm
        exact (iterShift_mem S (σ i) (ρ i) y).symm
      exact h' (σ j) h (ρ j)
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, σ, h, ρ => by
      dsimp only [evalSetForm, evalTST]
      have ih1 := eval_shift_iff S φ σ h.1 ρ
      have ih2 := eval_shift_iff S ψ σ h.2 ρ
      exact ⟨fun himp h1 => ih2.mp (himp (ih1.mpr h1)),
             fun himp h1 => ih2.mpr (himp (ih1.mp h1))⟩
  | .all φ, σ, h, ρ => by
      dsimp only [evalSetForm, evalTST]
      constructor
      · intro hall t ht y
        have hx := hall ((iterShift S t).symm y)
        have ih := (eval_shift_iff S φ (pushLevel t σ) ht
          (pushEnv ((iterShift S t).symm y) ρ)).mp hx
        have henv : (fun k => iterShift S (pushLevel t σ k)
            (pushEnv ((iterShift S t).symm y) ρ k)) =
            pushTypedEnv S.T t σ (fun k => iterShift S (σ k) (ρ k)) y := by
          funext k
          cases k with
          | zero => exact (iterShift S t).apply_symm_apply y
          | succ _ => rfl
        exact henv ▸ ih
      · intro hall x
        rcases h with ⟨t, ht⟩
        have hy := hall t ht (iterShift S t x)
        have henv : pushTypedEnv S.T t σ (fun k => iterShift S (σ k) (ρ k)) (iterShift S t x) =
            (fun k => iterShift S (pushLevel t σ k) (pushEnv x ρ k)) := by
          funext k
          cases k with
          | zero => rfl
          | succ _ => rfl
        exact (eval_shift_iff S φ (pushLevel t σ) ht (pushEnv x ρ)).mpr (henv ▸ hy)

private theorem shifted_to_nf (S : ShiftedTSTModel) :
    ∃ (N : NFModel) (hM : N.M = S.T 0),
      (∀ x y : S.T 0, N.mem (hM.symm ▸ x) (hM.symm ▸ y) ↔ S.mem 0 x (S.shift 0 y)) ∧
      (∀ (φ : SetForm) (σ : Nat → Nat) (ρ : Nat → S.T 0),
        IsStratified σ φ →
        ∃ A : S.T 0, ∀ x : S.T 0,
          S.mem 0 x (S.shift 0 A) ↔
            evalSetForm (S.T 0) (fun u v => S.mem 0 u (S.shift 0 v)) φ (pushEnv x ρ)) := by
  have hcomp : ∀ (φ : SetForm) (σ : Nat → Nat) (ρ : Nat → S.T 0),
      IsStratified σ φ →
      ∃ A : S.T 0, ∀ x : S.T 0,
        S.mem 0 x (S.shift 0 A) ↔
          evalSetForm (S.T 0) (fun u v => S.mem 0 u (S.shift 0 v)) φ (pushEnv x ρ) := by
    intro φ σ ρ h
    let ρ' : ∀ k, S.T (σ k) := fun k =>
      match k with
      | 0 => iterShift S (σ 0) (ρ 0)
      | k + 1 => iterShift S (σ (k + 1)) (ρ k)
    rcases S.comp φ σ h ρ' with ⟨B, hB⟩
    refine ⟨(iterShift S (σ 0 + 1)).symm B, ?_⟩
    intro x
    have hmem : S.mem 0 x (S.shift 0 ((iterShift S (σ 0 + 1)).symm B)) ↔
        S.mem (σ 0) (iterShift S (σ 0) x) B := by
      have h1 := (iterShift_mem S (σ 0) x ((iterShift S (σ 0 + 1)).symm B)).symm
      rw [(iterShift S (σ 0 + 1)).apply_symm_apply B] at h1
      exact h1
    have hB' := hB (iterShift S (σ 0) x)
    have henv : replaceEnv0 S.T σ ρ' (iterShift S (σ 0) x) =
        (fun k => iterShift S (σ k) (pushEnv x ρ k)) := by
      funext k
      cases k with
      | zero => rfl
      | succ _ => rfl
    rw [henv] at hB'
    exact hmem.trans (hB'.trans (eval_shift_iff S φ σ h (pushEnv x ρ)).symm)
  refine ⟨{
    M := S.T 0
    mem := fun x y => S.mem 0 x (S.shift 0 y)
    ext := fun x y hxy => (S.shift 0).injective (S.ext 0 (S.shift 0 x) (S.shift 0 y) hxy)
    stratComp := hcomp
  }, rfl, (fun _ _ => Iff.rfl), hcomp⟩

/-! ### Part 2: Converse `NFModel` → `ShiftedTSTModel` -/

private theorem eval_const_iff (N : NFModel) :
    ∀ (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ) (ρ : Nat → N.M),
      evalTST (fun _ => N.M) (fun _ => N.mem) φ σ h ρ ↔
        evalSetForm N.M N.mem φ ρ
  | .eq i j, σ, h, ρ => by
      dsimp only [evalTST, evalSetForm]
      have h' : ∀ (m : Nat) (hm : σ i = m) (x : (fun _ => N.M) (σ i)) (y : (fun _ => N.M) m),
          (hm ▸ x = y) ↔ (x = y) := by
        intro m hm x y
        cases hm
        exact Iff.rfl
      exact h' (σ j) h (ρ i) (ρ j)
  | .mem i j, σ, h, ρ => by
      dsimp only [evalTST, evalSetForm]
      have h' : ∀ (a b : Nat) (hab : a = b) (x : N.M) (y : (fun _ => N.M) b),
          N.mem x (hab ▸ y : (fun _ => N.M) a) ↔ N.mem x y := by
        intro a b hab x y
        cases hab
        exact Iff.rfl
      exact h' (σ i + 1) (σ j) h (ρ i) (ρ j)
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, σ, h, ρ => by
      dsimp only [evalTST, evalSetForm]
      have ih1 := eval_const_iff N φ σ h.1 ρ
      have ih2 := eval_const_iff N ψ σ h.2 ρ
      exact ⟨fun himp h1 => ih2.mp (himp (ih1.mpr h1)),
             fun himp h1 => ih2.mpr (himp (ih1.mp h1))⟩
  | .all φ, σ, h, ρ => by
      dsimp only [evalTST, evalSetForm]
      constructor
      · intro hall x
        rcases h with ⟨t, ht⟩
        have hx := hall t ht x
        have henv : pushTypedEnv (fun _ => N.M) t σ ρ x = pushEnv x ρ := by
          funext k
          cases k with
          | zero => rfl
          | succ _ => rfl
        rw [henv] at hx
        exact (eval_const_iff N φ (pushLevel t σ) ht (pushEnv x ρ)).mp hx
      · intro hall t ht x
        have hx := hall x
        have henv : pushTypedEnv (fun _ => N.M) t σ ρ x = pushEnv x ρ := by
          funext k
          cases k with
          | zero => rfl
          | succ _ => rfl
        rw [henv]
        exact (eval_const_iff N φ (pushLevel t σ) ht (pushEnv x ρ)).mpr hx

private theorem nf_to_shifted (N : NFModel) :
    ∃ (S : ShiftedTSTModel) (hT : ∀ n : Nat, S.T n = N.M),
      (∀ n : Nat, ∀ x y : N.M,
        S.mem n ((hT n).symm ▸ x) ((hT (n + 1)).symm ▸ y) ↔ N.mem x y) := by
  refine ⟨{
    T := fun _ => N.M
    mem := fun _ x y => N.mem x y
    ext := fun _ x y hxy => N.ext x y hxy
    comp := fun φ σ h ρ => by
      let ρtail : Nat → N.M := fun k => ρ (k + 1)
      rcases N.stratComp φ σ ρtail h with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      intro z
      have hz := hA z
      have henv : pushEnv z ρtail = replaceEnv0 (fun _ => N.M) σ ρ z := by
        funext k
        cases k with
        | zero => rfl
        | succ _ => rfl
      rw [henv] at hz
      exact hz.trans (eval_const_iff N φ σ h (replaceEnv0 (fun _ => N.M) σ ρ z)).symm
    shift := fun _ => Equiv.refl N.M
    shift_mem := fun _ _ _ => Iff.rfl
  }, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

/-! ### Part 3: HoTT / Powerset `TSTModel` & Cantor Obstruction -/

private theorem powerset_no_surj (X : Type) (n : Nat)
    (f : powersetType X n → powersetType X (n + 1)) :
    ¬ Function.Surjective f := by
  intro hsurj
  let D : powersetType X (n + 1) := fun x => ¬ f x x
  rcases hsurj D with ⟨a, ha⟩
  have hiff : f a a ↔ D a := by rw [ha]
  have hnot : ¬ f a a := fun h => (hiff.mp h) h
  exact hnot (hiff.mpr hnot)

private theorem powerset_obstruction (X : Type) :
    (∀ n : Nat, ∀ x y : powersetType X (n + 1),
      (∀ z : powersetType X n, powersetMem X n z x ↔ powersetMem X n z y) → x = y) ∧
    (∀ (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ)
      (ρ : ∀ k, powersetType X (σ k)),
      ∃ A : powersetType X (σ 0 + 1), ∀ z : powersetType X (σ 0),
        powersetMem X (σ 0) z A ↔
          evalTST (powersetType X) (powersetMem X) φ σ h
            (replaceEnv0 (powersetType X) σ ρ z)) ∧
    (∀ n : Nat, ∀ f : powersetType X n → powersetType X (n + 1),
      ¬ Function.Surjective f) ∧
    (∀ n : Nat, IsEmpty (powersetType X n ≃ powersetType X (n + 1))) := by
  refine ⟨?_, ?_, powerset_no_surj X, ?_⟩
  · intro _ _ _ hxy
    exact funext fun z => propext (hxy z)
  · intro φ σ h ρ
    exact ⟨fun z => evalTST (powersetType X) (powersetMem X) φ σ h
      (replaceEnv0 (powersetType X) σ ρ z), fun _ => Iff.rfl⟩
  · intro n
    exact ⟨fun e => powerset_no_surj X n e e.surjective⟩

/-! ### Part 4: Concrete Positive & Negative Witnesses -/

private theorem witness_checks :
    (¬ ∃ σ : Nat → Nat, IsStratified σ russellForm) ∧
    IsStratified (fun _ => 0) univForm ∧
    IsStratified (fun k => if k = 0 then 0 else 1) pairMemForm ∧
    (∃ emptySet univSet : powersetType Bool 1,
      emptySet ≠ univSet ∧
      (∀ x : Bool, ¬ powersetMem Bool 0 x emptySet) ∧
      (∀ x : Bool, powersetMem Bool 0 x univSet)) ∧
    IsEmpty (powersetType Bool 0 ≃ powersetType Bool 1) := by
  refine ⟨?_, rfl, rfl, ?_, ⟨fun e => powerset_no_surj Bool 0 e e.surjective⟩⟩
  · rintro ⟨σ, h⟩
    have h1 : σ 0 + 1 = σ 0 := h.1
    omega
  · refine ⟨(fun _ => False), (fun _ => True), ?_, (fun _ h => h), (fun _ => trivial)⟩
    intro heq
    have h := congrFun heq true
    exact Eq.mpr h trivial

/-! ### Main Theorem -/

end OMA.S_mo_250903

theorem OMA.solution : type_of% @OMA.S_mo_250903.main :=
  ⟨OMA.S_mo_250903.shifted_to_nf,
   OMA.S_mo_250903.nf_to_shifted,
   OMA.S_mo_250903.powerset_obstruction,
   OMA.S_mo_250903.witness_checks⟩
