import OMAStatements.S_mo_283655

namespace OMA.S_mo_283655_Proof

open OMA.S_mo_283655
open Classical

/-! ### Section 1: Basic PresentedGroup & Fin arithmetic helpers -/

private lemma fgLift_of {α G : Type*} [Group G] (f : α → G) (x : α) :
    FreeGroup.lift f (FreeGroup.of x) = f x := by
  simp

private lemma presentedGroup_rel_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

private lemma presentedGroup_hom_ext {α G : Type*} [Group G] {rels : Set (FreeGroup α)}
    {f g : PresentedGroup rels →* G}
    (h : ∀ x : α, f (PresentedGroup.of x) = g (PresentedGroup.of x)) :
    ∀ y : PresentedGroup rels, f y = g y := by
  have hmk : ∀ w : FreeGroup α,
      (f.comp (PresentedGroup.mk rels)) w = (g.comp (PresentedGroup.mk rels)) w := by
    intro w
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · exact (map_one _).trans (map_one _).symm
    · intro x; exact h x
    · intro x hx
      rw [map_inv, map_inv, hx]
    · intro u v hu hv
      rw [map_mul, map_mul, hu, hv]
  intro y
  exact QuotientGroup.induction_on y hmk

private lemma finNext_finShift {n : ℕ} (p : Fin n) (k : ℕ) :
    finNext (finShift p k) = finShift p (k + 1) := by
  ext
  simp only [finNext, finShift]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma finShift_finShift {n : ℕ} (p : Fin n) (k₁ k₂ : ℕ) :
    finShift (finShift p k₁) k₂ = finShift p (k₁ + k₂) := by
  ext
  simp only [finShift]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma finShift_zero {n : ℕ} (p : Fin n) : finShift p 0 = p := by
  ext
  simp only [finShift, Nat.add_zero, Nat.mod_eq_of_lt p.2]

private lemma finShift_self {n : ℕ} (p : Fin n) : finShift p n = p := by
  ext
  simp only [finShift, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

private lemma finShift_eq_of_add {n : ℕ} (p : Fin n) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    finShift p k₁ = finShift p k₂ :=
  congrArg (finShift p) h

private lemma cast_mul_group {α : Type*} {G : α → Type} [∀ i, Group (G i)]
    {i j : α} (h : i = j) (x y : G i) :
    cast (congrArg G h) (x * y) = cast (congrArg G h) x * cast (congrArg G h) y := by
  subst h; rfl

private lemma cast_one_group {α : Type*} {G : α → Type} [∀ i, Group (G i)]
    {i j : α} (h : i = j) :
    cast (congrArg G h) (1 : G i) = (1 : G j) := by
  subst h; rfl

private lemma cast_inj_group {α : Type*} {G : α → Type} {i j : α} (h : i = j) :
    Function.Injective (cast (congrArg G h)) := by
  subst h; exact Function.injective_id

private def castMulEquiv {α : Type*} {G : α → Type} [∀ i, Group (G i)]
    {i j : α} (h : i = j) : G i ≃* G j where
  toFun := cast (congrArg G h)
  invFun := cast (congrArg G h.symm)
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  map_mul' x y := cast_mul_group h x y

/-! ### Section 2: General Amalgamated Free Product via van der Waerden's Trick -/

section Amalg

variable {A B C : Type} [Group A] [Group B] [Group C]
variable (fA : C →* A) (fB : C →* B)

private def rcosetA (a : A) : Set A := { x | ∃ c : C, fA c * a = x }

private lemma mem_rcosetA_self (a : A) : a ∈ rcosetA fA a :=
  ⟨1, by simp⟩

private lemma rcosetA_mul_left (c : C) (a : A) :
    rcosetA fA (fA c * a) = rcosetA fA a := by
  ext x
  constructor
  · rintro ⟨c', rfl⟩
    exact ⟨c' * c, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' * c⁻¹, by rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩

private noncomputable def repA (a : A) : A :=
  if (1 : A) ∈ rcosetA fA a then 1
  else Classical.choose (show ∃ x, x ∈ rcosetA fA a from ⟨a, mem_rcosetA_self fA a⟩)

private lemma repA_mem_rcosetA (a : A) : repA fA a ∈ rcosetA fA a := by
  unfold repA
  split_ifs with h
  · exact h
  · exact Classical.choose_spec (show ∃ x, x ∈ rcosetA fA a from ⟨a, mem_rcosetA_self fA a⟩)

private lemma repA_eq_of_rcosetA_eq {a₁ a₂ : A} (h : rcosetA fA a₁ = rcosetA fA a₂) :
    repA fA a₁ = repA fA a₂ := by
  unfold repA
  simp only [h]

private lemma repA_mul_left (c : C) (a : A) : repA fA (fA c * a) = repA fA a :=
  repA_eq_of_rcosetA_eq fA (rcosetA_mul_left fA c a)

private lemma repA_eq_one_iff (a : A) : repA fA a = 1 ↔ ∃ c : C, fA c = a := by
  constructor
  · intro h
    have hmem : (1 : A) ∈ rcosetA fA a := h ▸ repA_mem_rcosetA fA a
    rcases hmem with ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_right (by simpa using hc)).symm
  · rintro ⟨c, rfl⟩
    have h1 : (1 : A) ∈ rcosetA fA (fA c) := ⟨c⁻¹, by rw [map_inv, inv_mul_cancel]⟩
    unfold repA
    simp [h1]

private lemma repA_idem (a : A) : repA fA (repA fA a) = repA fA a := by
  rcases repA_mem_rcosetA fA a with ⟨c, hc⟩
  have h1 := repA_mul_left fA c a
  rw [hc] at h1
  exact h1

private lemma exists_cofA (a : A) : ∃ c : C, fA c * repA fA a = a := by
  rcases repA_mem_rcosetA fA a with ⟨c, hc⟩
  refine ⟨c⁻¹, ?_⟩
  rw [← hc, map_inv, inv_mul_cancel_left]

private noncomputable def cofA (a : A) : C :=
  Classical.choose (exists_cofA fA a)

private lemma cofA_spec (a : A) : fA (cofA fA a) * repA fA a = a :=
  Classical.choose_spec (exists_cofA fA a)

private lemma cofA_mul_left (hfA : Function.Injective fA) (c : C) (a : A) :
    cofA fA (fA c * a) = c * cofA fA a := by
  apply hfA
  have h1 := cofA_spec fA (fA c * a)
  rw [repA_mul_left] at h1
  have h2 : fA (c * cofA fA a) * repA fA a = fA c * a := by
    rw [map_mul, mul_assoc, cofA_spec]
  exact mul_right_cancel (h1.trans h2.symm)

private lemma cofA_of_rep (hfA : Function.Injective fA) {a : A} (h : repA fA a = a) :
    cofA fA a = 1 := by
  apply hfA
  have h1 := cofA_spec fA a
  rw [h] at h1
  rw [map_one]
  exact mul_right_cancel (h1.trans (one_mul a).symm)

private lemma repA_fA (c : C) : repA fA (fA c) = 1 :=
  (repA_eq_one_iff fA (fA c)).mpr ⟨c, rfl⟩

private lemma cofA_fA (hfA : Function.Injective fA) (c : C) : cofA fA (fA c) = c := by
  apply hfA
  have h1 := cofA_spec fA (fA c)
  rw [repA_fA, mul_one] at h1
  exact h1

-- Symmetric right coset transversal for B
private def rcosetB (b : B) : Set B := { x | ∃ c : C, fB c * b = x }

private lemma mem_rcosetB_self (b : B) : b ∈ rcosetB fB b :=
  ⟨1, by simp⟩

private lemma rcosetB_mul_left (c : C) (b : B) :
    rcosetB fB (fB c * b) = rcosetB fB b := by
  ext x
  constructor
  · rintro ⟨c', rfl⟩
    exact ⟨c' * c, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨c', rfl⟩
    exact ⟨c' * c⁻¹, by rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩

private noncomputable def repB (b : B) : B :=
  if (1 : B) ∈ rcosetB fB b then 1
  else Classical.choose (show ∃ x, x ∈ rcosetB fB b from ⟨b, mem_rcosetB_self fB b⟩)

private lemma repB_mem_rcosetB (b : B) : repB fB b ∈ rcosetB fB b := by
  unfold repB
  split_ifs with h
  · exact h
  · exact Classical.choose_spec (show ∃ x, x ∈ rcosetB fB b from ⟨b, mem_rcosetB_self fB b⟩)

private lemma repB_eq_of_rcosetB_eq {b₁ b₂ : B} (h : rcosetB fB b₁ = rcosetB fB b₂) :
    repB fB b₁ = repB fB b₂ := by
  unfold repB
  simp only [h]

private lemma repB_mul_left (c : C) (b : B) : repB fB (fB c * b) = repB fB b :=
  repB_eq_of_rcosetB_eq fB (rcosetB_mul_left fB c b)

private lemma repB_eq_one_iff (b : B) : repB fB b = 1 ↔ ∃ c : C, fB c = b := by
  constructor
  · intro h
    have hmem : (1 : B) ∈ rcosetB fB b := h ▸ repB_mem_rcosetB fB b
    rcases hmem with ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_right (by simpa using hc)).symm
  · rintro ⟨c, rfl⟩
    have h1 : (1 : B) ∈ rcosetB fB (fB c) := ⟨c⁻¹, by rw [map_inv, inv_mul_cancel]⟩
    unfold repB
    simp [h1]

private lemma repB_idem (b : B) : repB fB (repB fB b) = repB fB b := by
  rcases repB_mem_rcosetB fB b with ⟨c, hc⟩
  have h1 := repB_mul_left fB c b
  rw [hc] at h1
  exact h1

private lemma exists_cofB (b : B) : ∃ c : C, fB c * repB fB b = b := by
  rcases repB_mem_rcosetB fB b with ⟨c, hc⟩
  refine ⟨c⁻¹, ?_⟩
  rw [← hc, map_inv, inv_mul_cancel_left]

private noncomputable def cofB (b : B) : C :=
  Classical.choose (exists_cofB fB b)

private lemma cofB_spec (b : B) : fB (cofB fB b) * repB fB b = b :=
  Classical.choose_spec (exists_cofB fB b)

private lemma cofB_mul_left (hfB : Function.Injective fB) (c : C) (b : B) :
    cofB fB (fB c * b) = c * cofB fB b := by
  apply hfB
  have h1 := cofB_spec fB (fB c * b)
  rw [repB_mul_left] at h1
  have h2 : fB (c * cofB fB b) * repB fB b = fB c * b := by
    rw [map_mul, mul_assoc, cofB_spec]
  exact mul_right_cancel (h1.trans h2.symm)

private lemma cofB_of_rep (hfB : Function.Injective fB) {b : B} (h : repB fB b = b) :
    cofB fB b = 1 := by
  apply hfB
  have h1 := cofB_spec fB b
  rw [h] at h1
  rw [map_one]
  exact mul_right_cancel (h1.trans (one_mul b).symm)

private lemma repB_fB (c : C) : repB fB (fB c) = 1 :=
  (repB_eq_one_iff fB (fB c)).mpr ⟨c, rfl⟩

private lemma cofB_fB (hfB : Function.Injective fB) (c : C) : cofB fB (fB c) = c := by
  apply hfB
  have h1 := cofB_spec fB (fB c)
  rw [repB_fB, mul_one] at h1
  exact h1

/-- Normal-form tail predicate for van der Waerden's action. -/
private def ValidNF : List (A ⊕ B) → Prop
  | [] => True
  | [.inl a] => repA fA a = a ∧ a ≠ 1
  | [.inr b] => repB fB b = b ∧ b ≠ 1
  | .inl a :: .inr b :: rest => (repA fA a = a ∧ a ≠ 1) ∧ ValidNF (.inr b :: rest)
  | .inr b :: .inl a :: rest => (repB fB b = b ∧ b ≠ 1) ∧ ValidNF (.inl a :: rest)
  | .inl _ :: .inl _ :: _ => False
  | .inr _ :: .inr _ :: _ => False

private lemma validNF_tail_inl {a : A} {rest : List (A ⊕ B)}
    (h : ValidNF fA fB (.inl a :: rest)) : ValidNF fA fB rest := by
  cases rest with
  | nil => trivial
  | cons x xs =>
    cases x with
    | inl _ => exact False.elim h
    | inr _ => exact h.2

private lemma validNF_tail_inr {b : B} {rest : List (A ⊕ B)}
    (h : ValidNF fA fB (.inr b :: rest)) : ValidNF fA fB rest := by
  cases rest with
  | nil => trivial
  | cons x xs =>
    cases x with
    | inl _ => exact h.2
    | inr _ => exact False.elim h

private lemma validNF_cons_inl {a : A} {rest : List (A ⊕ B)}
    (ha : repA fA a = a ∧ a ≠ 1)
    (hrest : ∀ a', rest ≠ .inl a' :: rest.tail)
    (hv : ValidNF fA fB rest) : ValidNF fA fB (.inl a :: rest) := by
  cases rest with
  | nil => exact ha
  | cons x xs =>
    cases x with
    | inl a' => exact False.elim (hrest a' rfl)
    | inr b' => exact ⟨ha, hv⟩

private lemma validNF_cons_inr {b : B} {rest : List (A ⊕ B)}
    (hb : repB fB b = b ∧ b ≠ 1)
    (hrest : ∀ b', rest ≠ .inr b' :: rest.tail)
    (hv : ValidNF fA fB rest) : ValidNF fA fB (.inr b :: rest) := by
  cases rest with
  | nil => exact hb
  | cons x xs =>
    cases x with
    | inl a' => exact ⟨hb, hv⟩
    | inr b' => exact False.elim (hrest b' rfl)

private abbrev AmalgNF := { p : C × List (A ⊕ B) // ValidNF fA fB p.2 }

private noncomputable def actA (a : A) (p : AmalgNF fA fB) : AmalgNF fA fB :=
  match p with
  | ⟨(c, []), _⟩ =>
    let x := a * fA c
    let r := repA fA x
    let c' := cofA fA x
    if hr : r = 1 then ⟨(c', []), trivial⟩
    else ⟨(c', [.inl r]), ⟨repA_idem fA x, hr⟩⟩
  | ⟨(c, .inl a₀ :: rest), hv⟩ =>
    let x := a * fA c * a₀
    let r := repA fA x
    let c' := cofA fA x
    if hr : r = 1 then ⟨(c', rest), validNF_tail_inl fA fB hv⟩
    else
      ⟨(c', .inl r :: rest), by
        apply validNF_cons_inl fA fB ⟨repA_idem fA x, hr⟩ _ (validNF_tail_inl fA fB hv)
        intro a' heq
        rw [heq] at hv
        exact hv⟩
  | ⟨(c, .inr b₀ :: rest), hv⟩ =>
    let x := a * fA c
    let r := repA fA x
    let c' := cofA fA x
    if hr : r = 1 then ⟨(c', .inr b₀ :: rest), hv⟩
    else ⟨(c', .inl r :: .inr b₀ :: rest), ⟨⟨repA_idem fA x, hr⟩, hv⟩⟩

private noncomputable def actB (b : B) (p : AmalgNF fA fB) : AmalgNF fA fB :=
  match p with
  | ⟨(c, []), _⟩ =>
    let x := b * fB c
    let r := repB fB x
    let c' := cofB fB x
    if hr : r = 1 then ⟨(c', []), trivial⟩
    else ⟨(c', [.inr r]), ⟨repB_idem fB x, hr⟩⟩
  | ⟨(c, .inr b₀ :: rest), hv⟩ =>
    let x := b * fB c * b₀
    let r := repB fB x
    let c' := cofB fB x
    if hr : r = 1 then ⟨(c', rest), validNF_tail_inr fA fB hv⟩
    else
      ⟨(c', .inr r :: rest), by
        apply validNF_cons_inr fA fB ⟨repB_idem fB x, hr⟩ _ (validNF_tail_inr fA fB hv)
        intro b' heq
        rw [heq] at hv
        exact hv⟩
  | ⟨(c, .inl a₀ :: rest), hv⟩ =>
    let x := b * fB c
    let r := repB fB x
    let c' := cofB fB x
    if hr : r = 1 then ⟨(c', .inl a₀ :: rest), hv⟩
    else ⟨(c', .inr r :: .inl a₀ :: rest), ⟨⟨repB_idem fB x, hr⟩, hv⟩⟩

private lemma actA_mul (a₁ a₂ : A) (p : AmalgNF fA fB) :
    actA fA fB a₁ (actA fA fB a₂ p) = actA fA fB (a₁ * a₂) p := by
  rcases p with ⟨⟨c, w⟩, hv⟩
  apply Subtype.ext
  cases w with
  | nil =>
    by_cases h1 : repA fA (a₂ * fA c) = 1
    · have hinner : actA fA fB a₂ ⟨(c, []), hv⟩ = ⟨(cofA fA (a₂ * fA c), []), trivial⟩ := by
        simp only [actA, h1, ↓reduceDIte]
      have hx : fA (cofA fA (a₂ * fA c)) = a₂ * fA c := by
        simpa [h1] using cofA_spec fA (a₂ * fA c)
      have heq : a₁ * fA (cofA fA (a₂ * fA c)) = a₁ * a₂ * fA c := by
        rw [hx, mul_assoc]
      rw [hinner]
      simp only [actA, heq]
    · have hinner : actA fA fB a₂ ⟨(c, []), hv⟩ =
          ⟨(cofA fA (a₂ * fA c), [.inl (repA fA (a₂ * fA c))]), ⟨repA_idem fA _, h1⟩⟩ := by
        simp only [actA, h1, ↓reduceDIte]
      have hx := cofA_spec fA (a₂ * fA c)
      have heq : a₁ * fA (cofA fA (a₂ * fA c)) * repA fA (a₂ * fA c) = a₁ * a₂ * fA c := by
        rw [mul_assoc, hx, mul_assoc]
      rw [hinner]
      simp only [actA, heq]
  | cons x rest =>
    cases x with
    | inl a₀ =>
      by_cases h1 : repA fA (a₂ * fA c * a₀) = 1
      · have hinner : actA fA fB a₂ ⟨(c, .inl a₀ :: rest), hv⟩ =
            ⟨(cofA fA (a₂ * fA c * a₀), rest), validNF_tail_inl fA fB hv⟩ := by
          simp only [actA, h1, ↓reduceDIte]
        have hx : fA (cofA fA (a₂ * fA c * a₀)) = a₂ * fA c * a₀ := by
          simpa [h1] using cofA_spec fA (a₂ * fA c * a₀)
        have heq : a₁ * fA (cofA fA (a₂ * fA c * a₀)) = a₁ * a₂ * fA c * a₀ := by
          rw [hx]; simp only [mul_assoc]
        rw [hinner]
        cases rest with
        | nil => simp only [actA, heq]
        | cons y ys =>
          cases y with
          | inl _ => exact False.elim hv
          | inr _ => simp only [actA, heq]
      · have hinner : (actA fA fB a₂ ⟨(c, .inl a₀ :: rest), hv⟩).1 =
            (cofA fA (a₂ * fA c * a₀), .inl (repA fA (a₂ * fA c * a₀)) :: rest) := by
          simp only [actA, h1, ↓reduceDIte]
        have hx := cofA_spec fA (a₂ * fA c * a₀)
        have heq : a₁ * fA (cofA fA (a₂ * fA c * a₀)) * repA fA (a₂ * fA c * a₀) =
            a₁ * a₂ * fA c * a₀ := by
          rw [mul_assoc, hx]; simp only [mul_assoc]
        have hstep : actA fA fB a₂ ⟨(c, .inl a₀ :: rest), hv⟩ =
            ⟨(cofA fA (a₂ * fA c * a₀), .inl (repA fA (a₂ * fA c * a₀)) :: rest),
              by rw [← hinner]; exact (actA fA fB a₂ ⟨(c, .inl a₀ :: rest), hv⟩).2⟩ :=
          Subtype.ext hinner
        rw [hstep]
        simp only [actA, heq]
    | inr b₀ =>
      by_cases h1 : repA fA (a₂ * fA c) = 1
      · have hinner : actA fA fB a₂ ⟨(c, .inr b₀ :: rest), hv⟩ =
            ⟨(cofA fA (a₂ * fA c), .inr b₀ :: rest), hv⟩ := by
          simp only [actA, h1, ↓reduceDIte]
        have hx : fA (cofA fA (a₂ * fA c)) = a₂ * fA c := by
          simpa [h1] using cofA_spec fA (a₂ * fA c)
        have heq : a₁ * fA (cofA fA (a₂ * fA c)) = a₁ * a₂ * fA c := by
          rw [hx, mul_assoc]
        rw [hinner]
        simp only [actA, heq]
      · have hinner : actA fA fB a₂ ⟨(c, .inr b₀ :: rest), hv⟩ =
            ⟨(cofA fA (a₂ * fA c), .inl (repA fA (a₂ * fA c)) :: .inr b₀ :: rest),
              ⟨⟨repA_idem fA _, h1⟩, hv⟩⟩ := by
          simp only [actA, h1, ↓reduceDIte]
        have hx := cofA_spec fA (a₂ * fA c)
        have heq : a₁ * fA (cofA fA (a₂ * fA c)) * repA fA (a₂ * fA c) = a₁ * a₂ * fA c := by
          rw [mul_assoc, hx, mul_assoc]
        rw [hinner]
        simp only [actA, heq]

private lemma actB_mul (b₁ b₂ : B) (p : AmalgNF fA fB) :
    actB fA fB b₁ (actB fA fB b₂ p) = actB fA fB (b₁ * b₂) p := by
  rcases p with ⟨⟨c, w⟩, hv⟩
  apply Subtype.ext
  cases w with
  | nil =>
    by_cases h1 : repB fB (b₂ * fB c) = 1
    · have hinner : actB fA fB b₂ ⟨(c, []), hv⟩ = ⟨(cofB fB (b₂ * fB c), []), trivial⟩ := by
        simp only [actB, h1, ↓reduceDIte]
      have hx : fB (cofB fB (b₂ * fB c)) = b₂ * fB c := by
        simpa [h1] using cofB_spec fB (b₂ * fB c)
      have heq : b₁ * fB (cofB fB (b₂ * fB c)) = b₁ * b₂ * fB c := by
        rw [hx, mul_assoc]
      rw [hinner]
      simp only [actB, heq]
    · have hinner : actB fA fB b₂ ⟨(c, []), hv⟩ =
          ⟨(cofB fB (b₂ * fB c), [.inr (repB fB (b₂ * fB c))]), ⟨repB_idem fB _, h1⟩⟩ := by
        simp only [actB, h1, ↓reduceDIte]
      have hx := cofB_spec fB (b₂ * fB c)
      have heq : b₁ * fB (cofB fB (b₂ * fB c)) * repB fB (b₂ * fB c) = b₁ * b₂ * fB c := by
        rw [mul_assoc, hx, mul_assoc]
      rw [hinner]
      simp only [actB, heq]
  | cons x rest =>
    cases x with
    | inr b₀ =>
      by_cases h1 : repB fB (b₂ * fB c * b₀) = 1
      · have hinner : actB fA fB b₂ ⟨(c, .inr b₀ :: rest), hv⟩ =
            ⟨(cofB fB (b₂ * fB c * b₀), rest), validNF_tail_inr fA fB hv⟩ := by
          simp only [actB, h1, ↓reduceDIte]
        have hx : fB (cofB fB (b₂ * fB c * b₀)) = b₂ * fB c * b₀ := by
          simpa [h1] using cofB_spec fB (b₂ * fB c * b₀)
        have heq : b₁ * fB (cofB fB (b₂ * fB c * b₀)) = b₁ * b₂ * fB c * b₀ := by
          rw [hx]; simp only [mul_assoc]
        rw [hinner]
        cases rest with
        | nil => simp only [actB, heq]
        | cons y ys =>
          cases y with
          | inr _ => exact False.elim hv
          | inl _ => simp only [actB, heq]
      · have hinner : (actB fA fB b₂ ⟨(c, .inr b₀ :: rest), hv⟩).1 =
            (cofB fB (b₂ * fB c * b₀), .inr (repB fB (b₂ * fB c * b₀)) :: rest) := by
          simp only [actB, h1, ↓reduceDIte]
        have hx := cofB_spec fB (b₂ * fB c * b₀)
        have heq : b₁ * fB (cofB fB (b₂ * fB c * b₀)) * repB fB (b₂ * fB c * b₀) =
            b₁ * b₂ * fB c * b₀ := by
          rw [mul_assoc, hx]; simp only [mul_assoc]
        have hstep : actB fA fB b₂ ⟨(c, .inr b₀ :: rest), hv⟩ =
            ⟨(cofB fB (b₂ * fB c * b₀), .inr (repB fB (b₂ * fB c * b₀)) :: rest),
              by rw [← hinner]; exact (actB fA fB b₂ ⟨(c, .inr b₀ :: rest), hv⟩).2⟩ :=
          Subtype.ext hinner
        rw [hstep]
        simp only [actB, heq]
    | inl a₀ =>
      by_cases h1 : repB fB (b₂ * fB c) = 1
      · have hinner : actB fA fB b₂ ⟨(c, .inl a₀ :: rest), hv⟩ =
            ⟨(cofB fB (b₂ * fB c), .inl a₀ :: rest), hv⟩ := by
          simp only [actB, h1, ↓reduceDIte]
        have hx : fB (cofB fB (b₂ * fB c)) = b₂ * fB c := by
          simpa [h1] using cofB_spec fB (b₂ * fB c)
        have heq : b₁ * fB (cofB fB (b₂ * fB c)) = b₁ * b₂ * fB c := by
          rw [hx, mul_assoc]
        rw [hinner]
        simp only [actB, heq]
      · have hinner : actB fA fB b₂ ⟨(c, .inl a₀ :: rest), hv⟩ =
            ⟨(cofB fB (b₂ * fB c), .inr (repB fB (b₂ * fB c)) :: .inl a₀ :: rest),
              ⟨⟨repB_idem fB _, h1⟩, hv⟩⟩ := by
          simp only [actB, h1, ↓reduceDIte]
        have hx := cofB_spec fB (b₂ * fB c)
        have heq : b₁ * fB (cofB fB (b₂ * fB c)) * repB fB (b₂ * fB c) = b₁ * b₂ * fB c := by
          rw [mul_assoc, hx, mul_assoc]
        rw [hinner]
        simp only [actB, heq]

private lemma actA_fA (hfA : Function.Injective fA) (c₀ : C) (p : AmalgNF fA fB) :
    actA fA fB (fA c₀) p = ⟨(c₀ * p.1.1, p.1.2), p.2⟩ := by
  rcases p with ⟨⟨c, w⟩, hv⟩
  cases w with
  | nil =>
    apply Subtype.ext
    simp only [actA, ← map_mul, repA_fA, ↓reduceDIte, cofA_fA fA hfA]
  | cons x rest =>
    cases x with
    | inl a₀ =>
      have ha₀ : repA fA a₀ = a₀ ∧ a₀ ≠ 1 := by
        cases rest with
        | nil => exact hv
        | cons y ys =>
          cases y with
          | inl _ => exact False.elim hv
          | inr _ => exact hv.1
      apply Subtype.ext
      simp only [actA, ← map_mul, repA_mul_left, ha₀.1, ha₀.2, ↓reduceDIte,
        cofA_mul_left fA hfA, cofA_of_rep fA hfA ha₀.1, mul_one]
    | inr b₀ =>
      apply Subtype.ext
      simp only [actA, ← map_mul, repA_fA, ↓reduceDIte, cofA_fA fA hfA]

private lemma actB_fB (hfB : Function.Injective fB) (c₀ : C) (p : AmalgNF fA fB) :
    actB fA fB (fB c₀) p = ⟨(c₀ * p.1.1, p.1.2), p.2⟩ := by
  rcases p with ⟨⟨c, w⟩, hv⟩
  cases w with
  | nil =>
    apply Subtype.ext
    simp only [actB, ← map_mul, repB_fB, ↓reduceDIte, cofB_fB fB hfB]
  | cons x rest =>
    cases x with
    | inr b₀ =>
      have hb₀ : repB fB b₀ = b₀ ∧ b₀ ≠ 1 := by
        cases rest with
        | nil => exact hv
        | cons y ys =>
          cases y with
          | inr _ => exact False.elim hv
          | inl _ => exact hv.1
      apply Subtype.ext
      simp only [actB, ← map_mul, repB_mul_left, hb₀.1, hb₀.2, ↓reduceDIte,
        cofB_mul_left fB hfB, cofB_of_rep fB hfB hb₀.1, mul_one]
    | inl a₀ =>
      apply Subtype.ext
      simp only [actB, ← map_mul, repB_fB, ↓reduceDIte, cofB_fB fB hfB]

private lemma actA_one (hfA : Function.Injective fA) (p : AmalgNF fA fB) :
    actA fA fB 1 p = p := by
  have h := actA_fA fA fB hfA 1 p
  rw [map_one, one_mul] at h
  exact h

private lemma actB_one (hfB : Function.Injective fB) (p : AmalgNF fA fB) :
    actB fA fB 1 p = p := by
  have h := actB_fB fA fB hfB 1 p
  rw [map_one, one_mul] at h
  exact h

private noncomputable def permA (hfA : Function.Injective fA) (a : A) :
    Equiv.Perm (AmalgNF fA fB) where
  toFun := actA fA fB a
  invFun := actA fA fB a⁻¹
  left_inv p := by rw [actA_mul, inv_mul_cancel, actA_one fA fB hfA]
  right_inv p := by rw [actA_mul, mul_inv_cancel, actA_one fA fB hfA]

private noncomputable def permB (hfB : Function.Injective fB) (b : B) :
    Equiv.Perm (AmalgNF fA fB) where
  toFun := actB fA fB b
  invFun := actB fA fB b⁻¹
  left_inv p := by rw [actB_mul, inv_mul_cancel, actB_one fA fB hfB]
  right_inv p := by rw [actB_mul, mul_inv_cancel, actB_one fA fB hfB]

private lemma permA_mul (hfA : Function.Injective fA) (a₁ a₂ : A) :
    permA fA fB hfA (a₁ * a₂) = permA fA fB hfA a₁ * permA fA fB hfA a₂ := by
  ext p : 1
  exact (actA_mul fA fB a₁ a₂ p).symm

private lemma permB_mul (hfB : Function.Injective fB) (b₁ b₂ : B) :
    permB fA fB hfB (b₁ * b₂) = permB fA fB hfB b₁ * permB fA fB hfB b₂ := by
  ext p : 1
  exact (actB_mul fA fB b₁ b₂ p).symm

private noncomputable def amalgAct (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    AmalgProd A B C fA fB →* Equiv.Perm (AmalgNF fA fB) :=
  PresentedGroup.toGroup (f := Sum.elim (permA fA fB hfA) (permB fA fB hfB)) <| by
    rintro r (⟨a₁, a₂, rfl⟩ | ⟨b₁, b₂, rfl⟩ | ⟨c, rfl⟩)
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inl]
      rw [← permA_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inr]
      rw [← permB_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inl, Sum.elim_inr]
      rw [mul_inv_eq_one]
      ext p : 1
      change actA fA fB (fA c) p = actB fA fB (fB c) p
      rw [actA_fA fA fB hfA, actB_fB fA fB hfB]

private def amalgInclA : A →* AmalgProd A B C fA fB where
  toFun a := PresentedGroup.of (.inl a)
  map_one' := by
    have h := presentedGroup_rel_eq_one (rels := amalgRels A B C fA fB)
      (Or.inl ⟨1, 1, rfl⟩)
    simp only [map_mul, map_inv, mul_one] at h
    simpa [PresentedGroup.of, mul_assoc] using h
  map_mul' a₁ a₂ := by
    have h := presentedGroup_rel_eq_one (rels := amalgRels A B C fA fB)
      (Or.inl ⟨a₁, a₂, rfl⟩)
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.mp h).symm

private def amalgInclB : B →* AmalgProd A B C fA fB where
  toFun b := PresentedGroup.of (.inr b)
  map_one' := by
    have h := presentedGroup_rel_eq_one (rels := amalgRels A B C fA fB)
      (Or.inr (Or.inl ⟨1, 1, rfl⟩))
    simp only [map_mul, map_inv, mul_one] at h
    simpa [PresentedGroup.of, mul_assoc] using h
  map_mul' b₁ b₂ := by
    have h := presentedGroup_rel_eq_one (rels := amalgRels A B C fA fB)
      (Or.inr (Or.inl ⟨b₁, b₂, rfl⟩))
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.mp h).symm

private lemma amalgIncl_comm (c : C) :
    amalgInclA fA fB (fA c) = amalgInclB fA fB (fB c) := by
  have h := presentedGroup_rel_eq_one (rels := amalgRels A B C fA fB)
    (Or.inr (Or.inr ⟨c, rfl⟩))
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

private def amalgLift {G : Type} [Group G]
    (gA : A →* G) (gB : B →* G) (hcomm : ∀ c : C, gA (fA c) = gB (fB c)) :
    AmalgProd A B C fA fB →* G :=
  PresentedGroup.toGroup (f := Sum.elim gA gB) <| by
    rintro r (⟨a₁, a₂, rfl⟩ | ⟨b₁, b₂, rfl⟩ | ⟨c, rfl⟩)
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inl, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inr, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, Sum.elim_inl, Sum.elim_inr, hcomm c, mul_inv_cancel]

private lemma amalgLift_inl {G : Type} [Group G]
    (gA : A →* G) (gB : B →* G) (hcomm : ∀ c : C, gA (fA c) = gB (fB c)) (a : A) :
    amalgLift fA fB gA gB hcomm (PresentedGroup.of (.inl a)) = gA a :=
  PresentedGroup.toGroup.of _

private lemma amalgLift_inr {G : Type} [Group G]
    (gA : A →* G) (gB : B →* G) (hcomm : ∀ c : C, gA (fA c) = gB (fB c)) (b : B) :
    amalgLift fA fB gA gB hcomm (PresentedGroup.of (.inr b)) = gB b :=
  PresentedGroup.toGroup.of _

private lemma amalgAct_eval_alternating
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    ∀ w : List (A ⊕ B), w ≠ [] → IsAlternating fA fB w →
      let p := amalgAct fA fB hfA hfB (evalAmalgWord fA fB w) ⟨(1, []), trivial⟩
      p.1.2.length = w.length ∧
      (∀ a rest, w = .inl a :: rest → ∃ a' tail, p.1.2 = .inl a' :: tail) ∧
      (∀ b rest, w = .inr b :: rest → ∃ b' tail, p.1.2 = .inr b' :: tail)
  | [], hne, _ => False.elim (hne rfl)
  | [.inl a], _, halt => by
    dsimp only
    have hact : amalgAct fA fB hfA hfB (evalAmalgWord fA fB [.inl a]) ⟨(1, []), trivial⟩ =
        actA fA fB a ⟨(1, []), trivial⟩ := by
      simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, amalgAct, PresentedGroup.toGroup.of, Sum.elim_inl]
      rfl
    rw [hact]
    have hrep : repA fA (a * fA 1) ≠ 1 := by
      rw [map_one, mul_one, ne_eq, repA_eq_one_iff]
      rintro ⟨c, hc⟩
      exact halt c hc
    simp only [actA, hrep, ↓reduceDIte, List.length_singleton, true_and]
    exact ⟨fun _ _ _ => ⟨_, [], rfl⟩, fun _ _ h => nomatch h⟩
  | [.inr b], _, halt => by
    dsimp only
    have hact : amalgAct fA fB hfA hfB (evalAmalgWord fA fB [.inr b]) ⟨(1, []), trivial⟩ =
        actB fA fB b ⟨(1, []), trivial⟩ := by
      simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, amalgAct, PresentedGroup.toGroup.of, Sum.elim_inr]
      rfl
    rw [hact]
    have hrep : repB fB (b * fB 1) ≠ 1 := by
      rw [map_one, mul_one, ne_eq, repB_eq_one_iff]
      rintro ⟨c, hc⟩
      exact halt c hc
    simp only [actB, hrep, ↓reduceDIte, List.length_singleton, true_and]
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ _ => ⟨_, [], rfl⟩)⟩
  | .inl a :: .inr b :: rest, _, halt => by
    dsimp only
    have ih := amalgAct_eval_alternating hfA hfB (.inr b :: rest) (List.cons_ne_nil _ _) halt.2
    rcases ih with ⟨hlen, _, hhead⟩
    set q := amalgAct fA fB hfA hfB (evalAmalgWord fA fB (.inr b :: rest)) ⟨(1, []), trivial⟩
    rcases hhead b rest rfl with ⟨b', tail, hq⟩
    have hact : amalgAct fA fB hfA hfB (evalAmalgWord fA fB (.inl a :: .inr b :: rest))
        ⟨(1, []), trivial⟩ = actA fA fB a q := by
      have h1 : evalAmalgWord fA fB (.inl a :: .inr b :: rest) =
          PresentedGroup.of (.inl a) * evalAmalgWord fA fB (.inr b :: rest) := rfl
      rw [h1, map_mul]
      change (amalgAct fA fB hfA hfB (PresentedGroup.of (.inl a))) q = _
      simp only [amalgAct, PresentedGroup.toGroup.of, Sum.elim_inl]
      rfl
    rw [hact]
    rcases q with ⟨⟨c, w'⟩, hv⟩
    dsimp only at hq hlen
    subst hq
    have hrep : repA fA (a * fA c) ≠ 1 := by
      rw [ne_eq, repA_eq_one_iff]
      rintro ⟨c', hc'⟩
      exact halt.1 (c' * c⁻¹) (by rw [map_mul, map_inv, hc', mul_inv_cancel_right])
    simp only [actA, hrep, ↓reduceDIte, List.length_cons, hlen, true_and]
    exact ⟨fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ h => nomatch h⟩
  | .inr b :: .inl a :: rest, _, halt => by
    dsimp only
    have ih := amalgAct_eval_alternating hfA hfB (.inl a :: rest) (List.cons_ne_nil _ _) halt.2
    rcases ih with ⟨hlen, hhead, _⟩
    set q := amalgAct fA fB hfA hfB (evalAmalgWord fA fB (.inl a :: rest)) ⟨(1, []), trivial⟩
    rcases hhead a rest rfl with ⟨a', tail, hq⟩
    have hact : amalgAct fA fB hfA hfB (evalAmalgWord fA fB (.inr b :: .inl a :: rest))
        ⟨(1, []), trivial⟩ = actB fA fB b q := by
      have h1 : evalAmalgWord fA fB (.inr b :: .inl a :: rest) =
          PresentedGroup.of (.inr b) * evalAmalgWord fA fB (.inl a :: rest) := rfl
      rw [h1, map_mul]
      change (amalgAct fA fB hfA hfB (PresentedGroup.of (.inr b))) q = _
      simp only [amalgAct, PresentedGroup.toGroup.of, Sum.elim_inr]
      rfl
    rw [hact]
    rcases q with ⟨⟨c, w'⟩, hv⟩
    dsimp only at hq hlen
    subst hq
    have hrep : repB fB (b * fB c) ≠ 1 := by
      rw [ne_eq, repB_eq_one_iff]
      rintro ⟨c', hc'⟩
      exact halt.1 (c' * c⁻¹) (by rw [map_mul, map_inv, hc', mul_inv_cancel_right])
    simp only [actB, hrep, ↓reduceDIte, List.length_cons, hlen, true_and]
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ _ => ⟨_, _, rfl⟩)⟩
  | .inl _ :: .inl _ :: _, _, halt => False.elim halt
  | .inr _ :: .inr _ :: _, _, halt => False.elim halt

private lemma part1_amalg_props
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    ∃ (ιA : A →* AmalgProd A B C fA fB) (ιB : B →* AmalgProd A B C fA fB),
      (∀ a : A, ιA a = PresentedGroup.of (.inl a)) ∧
      (∀ b : B, ιB b = PresentedGroup.of (.inr b)) ∧
      Function.Injective ιA ∧
      Function.Injective ιB ∧
      (∀ (a : A) (b : B), ιA a = ιB b → ∃ c : C, fA c = a ∧ fB c = b) ∧
      (∀ w : List (A ⊕ B), w ≠ [] → IsAlternating fA fB w →
        evalAmalgWord fA fB w ≠ 1) := by
  refine ⟨amalgInclA fA fB, amalgInclB fA fB, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ heq
    have hact := congrArg (fun x => (amalgAct fA fB hfA hfB x ⟨(1, []), trivial⟩).1) heq
    have hval : ∀ a : A, (amalgAct fA fB hfA hfB (amalgInclA fA fB a) ⟨(1, []), trivial⟩).1 =
        (cofA fA a, if repA fA a = 1 then [] else [.inl (repA fA a)]) := by
      intro a
      change (actA fA fB a ⟨(1, []), trivial⟩).1 = _
      simp only [actA, map_one, mul_one]
      split_ifs <;> rfl
    rw [hval, hval] at hact
    have hcof : cofA fA a₁ = cofA fA a₂ := congrArg Prod.fst hact
    have hlst : (if repA fA a₁ = 1 then ([] : List (A ⊕ B)) else [.inl (repA fA a₁)]) =
        (if repA fA a₂ = 1 then [] else [.inl (repA fA a₂)]) := congrArg Prod.snd hact
    have hrep : repA fA a₁ = repA fA a₂ := by
      by_cases h1 : repA fA a₁ = 1 <;> by_cases h2 : repA fA a₂ = 1
      · exact h1.trans h2.symm
      · simp [h1, h2] at hlst
      · simp [h1, h2] at hlst
      · simp only [h1, h2, ↓reduceIte] at hlst
        exact Sum.inl.inj (List.cons.inj hlst).1
    rw [← cofA_spec fA a₁, ← cofA_spec fA a₂, hcof, hrep]
  · intro b₁ b₂ heq
    have hact := congrArg (fun x => (amalgAct fA fB hfA hfB x ⟨(1, []), trivial⟩).1) heq
    have hval : ∀ b : B, (amalgAct fA fB hfA hfB (amalgInclB fA fB b) ⟨(1, []), trivial⟩).1 =
        (cofB fB b, if repB fB b = 1 then [] else [.inr (repB fB b)]) := by
      intro b
      change (actB fA fB b ⟨(1, []), trivial⟩).1 = _
      simp only [actB, map_one, mul_one]
      split_ifs <;> rfl
    rw [hval, hval] at hact
    have hcof : cofB fB b₁ = cofB fB b₂ := congrArg Prod.fst hact
    have hlst : (if repB fB b₁ = 1 then ([] : List (A ⊕ B)) else [.inr (repB fB b₁)]) =
        (if repB fB b₂ = 1 then [] else [.inr (repB fB b₂)]) := congrArg Prod.snd hact
    have hrep : repB fB b₁ = repB fB b₂ := by
      by_cases h1 : repB fB b₁ = 1 <;> by_cases h2 : repB fB b₂ = 1
      · exact h1.trans h2.symm
      · simp [h1, h2] at hlst
      · simp [h1, h2] at hlst
      · simp only [h1, h2, ↓reduceIte] at hlst
        exact Sum.inr.inj (List.cons.inj hlst).1
    rw [← cofB_spec fB b₁, ← cofB_spec fB b₂, hcof, hrep]
  · intro a b heq
    have hact := congrArg (fun x => (amalgAct fA fB hfA hfB x ⟨(1, []), trivial⟩).1) heq
    have hA : (amalgAct fA fB hfA hfB (amalgInclA fA fB a) ⟨(1, []), trivial⟩).1 =
        (cofA fA a, if repA fA a = 1 then [] else [.inl (repA fA a)]) := by
      change (actA fA fB a ⟨(1, []), trivial⟩).1 = _
      simp only [actA, map_one, mul_one]
      split_ifs <;> rfl
    have hB : (amalgAct fA fB hfA hfB (amalgInclB fA fB b) ⟨(1, []), trivial⟩).1 =
        (cofB fB b, if repB fB b = 1 then [] else [.inr (repB fB b)]) := by
      change (actB fA fB b ⟨(1, []), trivial⟩).1 = _
      simp only [actB, map_one, mul_one]
      split_ifs <;> rfl
    rw [hA, hB] at hact
    have hcof : cofA fA a = cofB fB b := congrArg Prod.fst hact
    have hlst : (if repA fA a = 1 then ([] : List (A ⊕ B)) else [.inl (repA fA a)]) =
        (if repB fB b = 1 then [] else [.inr (repB fB b)]) := congrArg Prod.snd hact
    by_cases h1 : repA fA a = 1 <;> by_cases h2 : repB fB b = 1
    · refine ⟨cofA fA a, ?_, ?_⟩
      · simpa [h1] using cofA_spec fA a
      · rw [hcof]; simpa [h2] using cofB_spec fB b
    · simp [h1, h2] at hlst
    · simp [h1, h2] at hlst
    · simp [h1, h2] at hlst
  · intro w hne halt heq
    have hlen := (amalgAct_eval_alternating fA fB hfA hfB w hne halt).1
    rw [heq, map_one] at hlen
    simp only [Equiv.Perm.coe_one, id_eq, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)

private lemma amalg_decomp_alternating (x : AmalgProd A B C fA fB) :
    (∃ c : C, x = amalgInclA fA fB (fA c)) ∨
    (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧ x = evalAmalgWord fA fB w) := by
  have hconsA : ∀ (a : A) (y : AmalgProd A B C fA fB),
      ((∃ c : C, y = amalgInclA fA fB (fA c)) ∨
        (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧ y = evalAmalgWord fA fB w)) →
      ((∃ c : C, amalgInclA fA fB a * y = amalgInclA fA fB (fA c)) ∨
        (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧
          amalgInclA fA fB a * y = evalAmalgWord fA fB w)) := by
    intro a y hy
    rcases hy with ⟨c, rfl⟩ | ⟨w, hne, halt, rfl⟩
    · by_cases hmem : ∃ c' : C, fA c' = a * fA c
      · rcases hmem with ⟨c', hc'⟩
        exact Or.inl ⟨c', by rw [← map_mul, hc']⟩
      · refine Or.inr ⟨[.inl (a * fA c)], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro c' hc'; exact hmem ⟨c', hc'⟩
        · simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rw [← map_mul]; rfl
    · cases w with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        cases hd with
        | inl a₀ =>
          by_cases hmem : ∃ c' : C, fA c' = a * a₀
          · rcases hmem with ⟨c', hc'⟩
            cases tl with
            | nil =>
              refine Or.inl ⟨c', ?_⟩
              simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one]
              change amalgInclA fA fB a * amalgInclA fA fB a₀ = _
              rw [← map_mul, ← hc']
            | cons hd2 tl2 =>
              cases hd2 with
              | inl _ => exact False.elim halt
              | inr b₀ =>
                refine Or.inr ⟨.inr (fB c' * b₀) :: tl2, List.cons_ne_nil _ _, ?_, ?_⟩
                · have hneB : ∀ c₂ : C, fB c₂ ≠ fB c' * b₀ := by
                    intro c₂ hc₂
                    have hb₀ : ∀ c₃ : C, fB c₃ ≠ b₀ := by
                      cases tl2 with
                      | nil => exact halt.2
                      | cons z zs =>
                        cases z with
                        | inl _ => exact halt.2.1
                        | inr _ => exact False.elim halt.2
                    exact hb₀ (c'⁻¹ * c₂) (by rw [map_mul, map_inv, hc₂, inv_mul_cancel_left])
                  cases tl2 with
                  | nil => exact hneB
                  | cons z zs =>
                    cases z with
                    | inl _ => exact ⟨hneB, halt.2.2⟩
                    | inr _ => exact False.elim halt.2
                · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
                  congr 1
                  change (amalgInclA fA fB a * amalgInclA fA fB a₀) * amalgInclB fA fB b₀ =
                    amalgInclB fA fB (fB c' * b₀)
                  rw [← map_mul, ← hc', amalgIncl_comm, ← map_mul]
          · refine Or.inr ⟨.inl (a * a₀) :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · have hneA : ∀ c₂ : C, fA c₂ ≠ a * a₀ := fun c₂ hc₂ => hmem ⟨c₂, hc₂⟩
              cases tl with
              | nil => exact hneA
              | cons z zs =>
                cases z with
                | inl _ => exact False.elim halt
                | inr _ => exact ⟨hneA, halt.2⟩
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
              congr 1
              change amalgInclA fA fB a * amalgInclA fA fB a₀ = amalgInclA fA fB (a * a₀)
              rw [← map_mul]
        | inr b₀ =>
          by_cases hmem : ∃ c' : C, fA c' = a
          · rcases hmem with ⟨c', hc'⟩
            refine Or.inr ⟨.inr (fB c' * b₀) :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · have hneB : ∀ c₂ : C, fB c₂ ≠ fB c' * b₀ := by
                intro c₂ hc₂
                have hb₀ : ∀ c₃ : C, fB c₃ ≠ b₀ := by
                  cases tl with
                  | nil => exact halt
                  | cons z zs =>
                    cases z with
                    | inl _ => exact halt.1
                    | inr _ => exact False.elim halt
                exact hb₀ (c'⁻¹ * c₂) (by rw [map_mul, map_inv, hc₂, inv_mul_cancel_left])
              cases tl with
              | nil => exact hneB
              | cons z zs =>
                cases z with
                | inl _ => exact ⟨hneB, halt.2⟩
                | inr _ => exact False.elim halt
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
              congr 1
              change amalgInclA fA fB a * amalgInclB fA fB b₀ = amalgInclB fA fB (fB c' * b₀)
              rw [← hc', amalgIncl_comm, ← map_mul]
          · refine Or.inr ⟨.inl a :: .inr b₀ :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · exact ⟨fun c₂ hc₂ => hmem ⟨c₂, hc₂⟩, halt⟩
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons]
              rfl
  have hconsB : ∀ (b : B) (y : AmalgProd A B C fA fB),
      ((∃ c : C, y = amalgInclA fA fB (fA c)) ∨
        (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧ y = evalAmalgWord fA fB w)) →
      ((∃ c : C, amalgInclB fA fB b * y = amalgInclA fA fB (fA c)) ∨
        (∃ w : List (A ⊕ B), w ≠ [] ∧ IsAlternating fA fB w ∧
          amalgInclB fA fB b * y = evalAmalgWord fA fB w)) := by
    intro b y hy
    rcases hy with ⟨c, rfl⟩ | ⟨w, hne, halt, rfl⟩
    · by_cases hmem : ∃ c' : C, fB c' = b * fB c
      · rcases hmem with ⟨c', hc'⟩
        refine Or.inl ⟨c', ?_⟩
        rw [amalgIncl_comm, ← map_mul, ← hc', amalgIncl_comm]
      · refine Or.inr ⟨[.inr (b * fB c)], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro c' hc'; exact hmem ⟨c', hc'⟩
        · simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one]
          rw [amalgIncl_comm, ← map_mul]
          rfl
    · cases w with
      | nil => exact False.elim (hne rfl)
      | cons hd tl =>
        cases hd with
        | inr b₀ =>
          by_cases hmem : ∃ c' : C, fB c' = b * b₀
          · rcases hmem with ⟨c', hc'⟩
            cases tl with
            | nil =>
              refine Or.inl ⟨c', ?_⟩
              simp only [evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one]
              change amalgInclB fA fB b * amalgInclB fA fB b₀ = _
              rw [← map_mul, ← hc', amalgIncl_comm]
            | cons hd2 tl2 =>
              cases hd2 with
              | inr _ => exact False.elim halt
              | inl a₀ =>
                refine Or.inr ⟨.inl (fA c' * a₀) :: tl2, List.cons_ne_nil _ _, ?_, ?_⟩
                · have hneA : ∀ c₂ : C, fA c₂ ≠ fA c' * a₀ := by
                    intro c₂ hc₂
                    have ha₀ : ∀ c₃ : C, fA c₃ ≠ a₀ := by
                      cases tl2 with
                      | nil => exact halt.2
                      | cons z zs =>
                        cases z with
                        | inr _ => exact halt.2.1
                        | inl _ => exact False.elim halt.2
                    exact ha₀ (c'⁻¹ * c₂) (by rw [map_mul, map_inv, hc₂, inv_mul_cancel_left])
                  cases tl2 with
                  | nil => exact hneA
                  | cons z zs =>
                    cases z with
                    | inr _ => exact ⟨hneA, halt.2.2⟩
                    | inl _ => exact False.elim halt.2
                · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
                  congr 1
                  change (amalgInclB fA fB b * amalgInclB fA fB b₀) * amalgInclA fA fB a₀ =
                    amalgInclA fA fB (fA c' * a₀)
                  rw [← map_mul, ← hc', ← amalgIncl_comm, ← map_mul]
          · refine Or.inr ⟨.inr (b * b₀) :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · have hneB : ∀ c₂ : C, fB c₂ ≠ b * b₀ := fun c₂ hc₂ => hmem ⟨c₂, hc₂⟩
              cases tl with
              | nil => exact hneB
              | cons z zs =>
                cases z with
                | inr _ => exact False.elim halt
                | inl _ => exact ⟨hneB, halt.2⟩
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
              congr 1
              change amalgInclB fA fB b * amalgInclB fA fB b₀ = amalgInclB fA fB (b * b₀)
              rw [← map_mul]
        | inl a₀ =>
          by_cases hmem : ∃ c' : C, fB c' = b
          · rcases hmem with ⟨c', hc'⟩
            refine Or.inr ⟨.inl (fA c' * a₀) :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · have hneA : ∀ c₂ : C, fA c₂ ≠ fA c' * a₀ := by
                intro c₂ hc₂
                have ha₀ : ∀ c₃ : C, fA c₃ ≠ a₀ := by
                  cases tl with
                  | nil => exact halt
                  | cons z zs =>
                    cases z with
                    | inr _ => exact halt.1
                    | inl _ => exact False.elim halt
                exact ha₀ (c'⁻¹ * c₂) (by rw [map_mul, map_inv, hc₂, inv_mul_cancel_left])
              cases tl with
              | nil => exact hneA
              | cons z zs =>
                cases z with
                | inr _ => exact ⟨hneA, halt.2⟩
                | inl _ => exact False.elim halt
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons, ← mul_assoc]
              congr 1
              change amalgInclB fA fB b * amalgInclA fA fB a₀ = amalgInclA fA fB (fA c' * a₀)
              rw [← hc', ← amalgIncl_comm, ← map_mul]
          · refine Or.inr ⟨.inr b :: .inl a₀ :: tl, List.cons_ne_nil _ _, ?_, ?_⟩
            · exact ⟨fun c₂ hc₂ => hmem ⟨c₂, hc₂⟩, halt⟩
            · simp only [evalAmalgWord, List.map_cons, List.prod_cons]
              rfl
  refine QuotientGroup.induction_on x fun w => ?_
  have hfg : ∀ u : FreeGroup (A ⊕ B),
      ∀ y : AmalgProd A B C fA fB,
        ((∃ c : C, y = amalgInclA fA fB (fA c)) ∨
          (∃ l : List (A ⊕ B), l ≠ [] ∧ IsAlternating fA fB l ∧ y = evalAmalgWord fA fB l)) →
        ((∃ c : C, PresentedGroup.mk (amalgRels A B C fA fB) u * y = amalgInclA fA fB (fA c)) ∨
          (∃ l : List (A ⊕ B), l ≠ [] ∧ IsAlternating fA fB l ∧
            PresentedGroup.mk (amalgRels A B C fA fB) u * y = evalAmalgWord fA fB l)) := by
    intro u
    refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro s y hy
      cases s with
      | inl a => exact hconsA a y hy
      | inr b => exact hconsB b y hy
    · intro s _ y hy
      cases s with
      | inl a =>
        have hinv : PresentedGroup.mk (amalgRels A B C fA fB) (FreeGroup.of (.inl a))⁻¹ =
            amalgInclA fA fB a⁻¹ := by
          rw [map_inv]
          exact (map_inv (amalgInclA fA fB) a).symm
        rw [hinv]
        exact hconsA a⁻¹ y hy
      | inr b =>
        have hinv : PresentedGroup.mk (amalgRels A B C fA fB) (FreeGroup.of (.inr b))⁻¹ =
            amalgInclB fA fB b⁻¹ := by
          rw [map_inv]
          exact (map_inv (amalgInclB fA fB) b).symm
        rw [hinv]
        exact hconsB b⁻¹ y hy
    · intro u₁ u₂ hu₁ hu₂ y hy
      rw [map_mul, mul_assoc]
      exact hu₁ _ (hu₂ y hy)
  have h1 := hfg w 1 (Or.inl ⟨1, by simp⟩)
  rw [mul_one] at h1
  exact h1

private def amalgSwap : AmalgProd A B C fA fB ≃* AmalgProd B A C fB fA :=
  let f1 := amalgLift fA fB (amalgInclB fB fA) (amalgInclA fB fA) (fun c => (amalgIncl_comm fB fA c).symm)
  let f2 := amalgLift fB fA (amalgInclB fA fB) (amalgInclA fA fB) (fun c => (amalgIncl_comm fA fB c).symm)
  { toFun := f1
    invFun := f2
    left_inv := presentedGroup_hom_ext (f := f2.comp f1) (g := MonoidHom.id _) fun x => by
      cases x with
      | inl a =>
        change f2 (f1 (PresentedGroup.of (.inl a))) = PresentedGroup.of (.inl a)
        rw [amalgLift_inl]
        exact amalgLift_inr _ _ _ _ _ a
      | inr b =>
        change f2 (f1 (PresentedGroup.of (.inr b))) = PresentedGroup.of (.inr b)
        rw [amalgLift_inr]
        exact amalgLift_inl _ _ _ _ _ b
    right_inv := presentedGroup_hom_ext (f := f1.comp f2) (g := MonoidHom.id _) fun x => by
      cases x with
      | inl b =>
        change f1 (f2 (PresentedGroup.of (.inl b))) = PresentedGroup.of (.inl b)
        rw [amalgLift_inl]
        exact amalgLift_inr _ _ _ _ _ b
      | inr a =>
        change f1 (f2 (PresentedGroup.of (.inr a))) = PresentedGroup.of (.inr a)
        rw [amalgLift_inr]
        exact amalgLift_inl _ _ _ _ _ a
    map_mul' := f1.map_mul }


private def amalgCastB {A B₁ B₂ C : Type} [Group A] [Group B₁] [Group B₂] [Group C]
    (fA : C →* A) (fB₁ : C →* B₁) (fB₂ : C →* B₂)
    (eB : B₁ ≃* B₂) (hB : ∀ c : C, eB (fB₁ c) = fB₂ c) :
    AmalgProd A B₁ C fA fB₁ ≃* AmalgProd A B₂ C fA fB₂ :=
  let fwd : AmalgProd A B₁ C fA fB₁ →* AmalgProd A B₂ C fA fB₂ :=
    amalgLift fA fB₁ (amalgInclA fA fB₂) ((amalgInclB fA fB₂).comp eB.toMonoidHom)
      (fun c => by
        rw [amalgIncl_comm]
        change amalgInclB fA fB₂ (fB₂ c) = amalgInclB fA fB₂ (eB (fB₁ c))
        rw [hB c])
  let bwd : AmalgProd A B₂ C fA fB₂ →* AmalgProd A B₁ C fA fB₁ :=
    amalgLift fA fB₂ (amalgInclA fA fB₁) ((amalgInclB fA fB₁).comp eB.symm.toMonoidHom)
      (fun c => by
        rw [amalgIncl_comm]
        change amalgInclB fA fB₁ (fB₁ c) = amalgInclB fA fB₁ (eB.symm (fB₂ c))
        rw [← hB c, eB.symm_apply_apply])
  { toFun := fwd
    invFun := bwd
    left_inv := presentedGroup_hom_ext (f := bwd.comp fwd) (g := MonoidHom.id _) fun x => by
      cases x with
      | inl a =>
        change bwd (fwd (PresentedGroup.of (.inl a))) = PresentedGroup.of (.inl a)
        dsimp only [fwd, bwd]
        rw [amalgLift_inl]
        exact amalgLift_inl _ _ _ _ _ a
      | inr b =>
        change bwd (fwd (PresentedGroup.of (.inr b))) = PresentedGroup.of (.inr b)
        dsimp only [fwd, bwd]
        rw [amalgLift_inr]
        change amalgLift _ _ _ _ _ (PresentedGroup.of (.inr (eB b))) = _
        rw [amalgLift_inr]
        change PresentedGroup.of (Sum.inr (eB.symm (eB b))) = _
        rw [eB.symm_apply_apply]
    right_inv := presentedGroup_hom_ext (f := fwd.comp bwd) (g := MonoidHom.id _) fun x => by
      cases x with
      | inl a =>
        change fwd (bwd (PresentedGroup.of (.inl a))) = PresentedGroup.of (.inl a)
        dsimp only [fwd, bwd]
        rw [amalgLift_inl]
        exact amalgLift_inl _ _ _ _ _ a
      | inr b =>
        change fwd (bwd (PresentedGroup.of (.inr b))) = PresentedGroup.of (.inr b)
        dsimp only [fwd, bwd]
        rw [amalgLift_inr]
        change amalgLift _ _ _ _ _ (PresentedGroup.of (.inr (eB.symm b))) = _
        rw [amalgLift_inr]
        change PresentedGroup.of (Sum.inr (eB (eB.symm b))) = _
        rw [eB.apply_symm_apply]
    map_mul' := fwd.map_mul }

private lemma amalgSwap_inl (a : A) :
    amalgSwap fA fB (PresentedGroup.of (Sum.inl a)) = PresentedGroup.of (Sum.inr a) := by
  dsimp only [amalgSwap, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact amalgLift_inl _ _ _ _ _ a

private lemma amalgSwap_inr (b : B) :
    amalgSwap fA fB (PresentedGroup.of (Sum.inr b)) = PresentedGroup.of (Sum.inl b) := by
  dsimp only [amalgSwap, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact amalgLift_inr _ _ _ _ _ b

private lemma amalgCastB_inl {A B₁ B₂ C : Type} [Group A] [Group B₁] [Group B₂] [Group C]
    (fA : C →* A) (fB₁ : C →* B₁) (fB₂ : C →* B₂)
    (eB : B₁ ≃* B₂) (hB : ∀ c : C, eB (fB₁ c) = fB₂ c) (a : A) :
    amalgCastB fA fB₁ fB₂ eB hB (PresentedGroup.of (Sum.inl a)) = PresentedGroup.of (Sum.inl a) := by
  dsimp only [amalgCastB, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact amalgLift_inl _ _ _ _ _ a

private lemma amalgCastB_inr {A B₁ B₂ C : Type} [Group A] [Group B₁] [Group B₂] [Group C]
    (fA : C →* A) (fB₁ : C →* B₁) (fB₂ : C →* B₂)
    (eB : B₁ ≃* B₂) (hB : ∀ c : C, eB (fB₁ c) = fB₂ c) (b : B₁) :
    amalgCastB fA fB₁ fB₂ eB hB (PresentedGroup.of (Sum.inr b)) = PresentedGroup.of (Sum.inr (eB b)) := by
  dsimp only [amalgCastB, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact amalgLift_inr _ _ _ _ _ b

end Amalg

/-! ### Section 3: Linear Arc Fundamental Group & Boundary Amalgam Injectivity -/

section Polygon

variable {n : ℕ} {F : Type} [Group F]
variable {E : Fin n → Type} [∀ i, Group (E i)]
variable {G : Fin n → Type} [∀ i, Group (G i)]
variable (P : PolygonOfGroups n F E G)

private def arcVertexIncl (p : Fin n) (r : ℕ) (j : Fin r) :
    G (finShift p (j.1 + 1)) →* ArcFundGroup P p r where
  toFun g := PresentedGroup.of ⟨j, g⟩
  map_one' := by
    have h := presentedGroup_rel_eq_one (rels := arcRels P p r) (Or.inl ⟨j, 1, 1, rfl⟩)
    simp only [map_mul, map_inv, mul_one] at h
    simpa [PresentedGroup.of, mul_assoc] using h
  map_mul' g₁ g₂ := by
    have h := presentedGroup_rel_eq_one (rels := arcRels P p r) (Or.inl ⟨j, g₁, g₂, rfl⟩)
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.mp h).symm

private lemma arcEdge_comm (p : Fin n) (r : ℕ) (j : Fin r) (hj : j.1 + 1 < r)
    (e : E (finShift p (j.1 + 1))) :
    arcVertexIncl P p r j (P.α (finShift p (j.1 + 1)) e) =
      arcVertexIncl P p r ⟨j.1 + 1, hj⟩
        (cast (congrArg G (finNext_finShift p (j.1 + 1))) (P.β (finShift p (j.1 + 1)) e)) := by
  have h := presentedGroup_rel_eq_one (rels := arcRels P p r) (Or.inr ⟨j, hj, e, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

private def polyVertexIncl (i : Fin n) : G i →* PolygonFundGroup P where
  toFun g := PresentedGroup.of ⟨i, g⟩
  map_one' := by
    have h := presentedGroup_rel_eq_one (rels := polygonRels P) (Or.inl ⟨i, 1, 1, rfl⟩)
    simp only [map_mul, map_inv, mul_one] at h
    simpa [PresentedGroup.of, mul_assoc] using h
  map_mul' g₁ g₂ := by
    have h := presentedGroup_rel_eq_one (rels := polygonRels P) (Or.inl ⟨i, g₁, g₂, rfl⟩)
    simp only [map_mul, map_inv] at h
    exact (mul_inv_eq_one.mp h).symm

private lemma polyEdge_comm (i : Fin n) (e : E i) :
    polyVertexIncl P i (P.α i e) = polyVertexIncl P (finNext i) (P.β i e) := by
  have h := presentedGroup_rel_eq_one (rels := polygonRels P) (Or.inr ⟨i, e, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

private def arcOneEquiv (p : Fin n) : ArcFundGroup P p 1 ≃* G (finShift p 1) := by
  let toG : ArcFundGroup P p 1 →* G (finShift p 1) :=
    PresentedGroup.toGroup (f := fun x : Σ j : Fin 1, G (finShift p (j.1 + 1)) =>
      cast (congrArg G (by rw [Fin.eq_zero x.1]; rfl)) x.2) <| by
      rintro w (⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, _, rfl⟩)
      · simp only [map_mul, map_inv, fgLift_of]
        rw [cast_mul_group (by rw [Fin.eq_zero j]; rfl), mul_inv_cancel]
      · omega
  let fromG : G (finShift p 1) →* ArcFundGroup P p 1 := arcVertexIncl P p 1 ⟨0, Nat.zero_lt_one⟩
  refine { toFun := toG, invFun := fromG, left_inv := ?_, right_inv := ?_, map_mul' := toG.map_mul }
  · refine presentedGroup_hom_ext (f := fromG.comp toG) (g := MonoidHom.id _) fun x => ?_
    rcases x with ⟨j, g⟩
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
    subst hj
    change arcVertexIncl P p 1 ⟨0, Nat.zero_lt_one⟩ (toG (PresentedGroup.of ⟨⟨0, Nat.zero_lt_one⟩, g⟩)) = _
    rw [PresentedGroup.toGroup.of]
    rfl
  · intro g
    change toG (PresentedGroup.of ⟨⟨0, Nat.zero_lt_one⟩, g⟩) = g
    rw [PresentedGroup.toGroup.of]
    rfl

private def arcSuccLeftMap (p : Fin n) (r : ℕ) (hr : 1 ≤ r) :
    E (finShift p r) →* ArcFundGroup P p r :=
  (arcVertexIncl P p r ⟨r - 1, by omega⟩).comp
    ((castMulEquiv (by rw [show r - 1 + 1 = r by omega])).toMonoidHom.comp (P.α (finShift p r)))

private lemma arcSuccLeftMap_injective (p : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (hvert : Function.Injective (arcVertexIncl P p r ⟨r - 1, by omega⟩)) :
    Function.Injective (arcSuccLeftMap P p r hr) := by
  intro e₁ e₂ he
  have h1 := hvert he
  have h2 := (castMulEquiv (by rw [show r - 1 + 1 = r by omega])).injective h1
  exact P.α_inj (finShift p r) h2

private def arcSuccRightMap (p : Fin n) (r : ℕ) :
    E (finShift p r) →* G (finShift p (r + 1)) :=
  (castMulEquiv (finNext_finShift p r)).toMonoidHom.comp (P.β (finShift p r))

private lemma arcSuccRightMap_injective (p : Fin n) (r : ℕ) :
    Function.Injective (arcSuccRightMap P p r) :=
  (castMulEquiv (finNext_finShift p r)).injective.comp (P.β_inj (finShift p r))

private def arcSuccEquiv (p : Fin n) (r : ℕ) (hr : 1 ≤ r) :
    ArcFundGroup P p (r + 1) ≃*
      AmalgProd (ArcFundGroup P p r) (G (finShift p (r + 1))) (E (finShift p r))
        (arcSuccLeftMap P p r hr) (arcSuccRightMap P p r) := by
  let fL := arcSuccLeftMap P p r hr
  let fR := arcSuccRightMap P p r
  let genTo : (Σ j : Fin (r + 1), G (finShift p (j.1 + 1))) →
      AmalgProd (ArcFundGroup P p r) (G (finShift p (r + 1))) (E (finShift p r)) fL fR :=
    fun x =>
      if h : x.1.1 < r then
        amalgInclA fL fR (arcVertexIncl P p r ⟨x.1.1, h⟩ x.2)
      else
        amalgInclB fL fR (cast (congrArg G (by
          have : x.1.1 = r := by omega
          rw [this])) x.2)
  have hrelTo : ∀ w ∈ arcRels P p (r + 1), FreeGroup.lift genTo w = 1 := by
    rintro w (⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, e, rfl⟩)
    · simp only [map_mul, map_inv, fgLift_of, genTo]
      split_ifs with h
      · exact mul_inv_cancel _
      · have hjr : j.1 = r := by have := j.2; omega
        rw [cast_mul_group (by rw [hjr]), map_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, genTo]
      by_cases hjr : j.1 + 1 < r
      · have hj1 : j.1 < r := by omega
        simp only [hj1, hjr, ↓reduceDIte]
        rw [mul_inv_eq_one]
        congr 1
        exact arcEdge_comm P p r ⟨j.1, hj1⟩ hjr e
      · have hjEq : j.1 = r - 1 := by omega
        have hj1 : j.1 < r := by omega
        have hj2 : ¬ (j.1 + 1 < r) := hjr
        simp only [hj1, hj2, ↓reduceDIte]
        rw [mul_inv_eq_one]
        have hidx : finShift p (j.1 + 1) = finShift p r := by rw [show j.1 + 1 = r by omega]
        let e' : E (finShift p r) := cast (congrArg E hidx) e
        have hcomm := amalgIncl_comm fL fR e'
        have hL : arcVertexIncl P p r ⟨j.1, hj1⟩ (P.α (finShift p (j.1 + 1)) e) = fL e' := by
          dsimp only [fL, arcSuccLeftMap, MonoidHom.comp_apply, castMulEquiv, MulEquiv.coe_toMonoidHom, e']
          have hsub : ∀ (k : ℕ) (hk : k = r - 1) (hkr : k < r) (e0 : E (finShift p (k + 1))),
              arcVertexIncl P p r ⟨k, hkr⟩ (P.α (finShift p (k + 1)) e0) =
              arcVertexIncl P p r ⟨r - 1, by omega⟩
                (cast (congrArg G (by rw [show r - 1 + 1 = r by omega]))
                  (P.α (finShift p r) (cast (congrArg E (by rw [hk, show r - 1 + 1 = r by omega])) e0))) := by
            intro k hk hkr e0
            subst hk
            congr 1
            have hα : ∀ (i₁ i₂ : Fin n) (hi : i₁ = i₂) (e1 : E i₁),
                P.α i₁ e1 = cast (congrArg G hi.symm) (P.α i₂ (cast (congrArg E hi) e1)) := by
              intro i₁ i₂ hi e1; subst hi; rfl
            exact hα (finShift p (r - 1 + 1)) (finShift p r) (by rw [show r - 1 + 1 = r by omega]) e0
          exact hsub j.1 hjEq hj1 e
        have hR : cast (congrArg G (by rw [show j.1 + 1 = r by omega]))
            (cast (congrArg G (finNext_finShift p (j.1 + 1))) (P.β (finShift p (j.1 + 1)) e)) =
            fR e' := by
          dsimp only [fR, arcSuccRightMap, MonoidHom.comp_apply, castMulEquiv, MulEquiv.coe_toMonoidHom]
          have h1 : j.1 + 1 = r := by omega
          have hsub : ∀ (k : ℕ) (hk : k = r) (e0 : E (finShift p k)),
              cast (congrArg G (by rw [hk]))
                (cast (congrArg G (finNext_finShift p k)) (P.β (finShift p k) e0)) =
              cast (congrArg G (finNext_finShift p r))
                (P.β (finShift p r) (cast (congrArg E (by rw [hk])) e0)) := by
            intro k hk e0; subst hk; rfl
          simpa using hsub (j.1 + 1) h1 e
        rw [hL, hR]
        exact hcomm
  let toA : ArcFundGroup P p (r + 1) →*
      AmalgProd (ArcFundGroup P p r) (G (finShift p (r + 1))) (E (finShift p r)) fL fR :=
    PresentedGroup.toGroup hrelTo
  let inclLeft : ArcFundGroup P p r →* ArcFundGroup P p (r + 1) :=
    PresentedGroup.toGroup (f := fun x : Σ j : Fin r, G (finShift p (j.1 + 1)) =>
      arcVertexIncl P p (r + 1) ⟨x.1.1, by omega⟩ x.2) <| by
      rintro w (⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, e, rfl⟩)
      · simp only [map_mul, map_inv, fgLift_of, mul_inv_cancel]
      · simp only [map_mul, map_inv, fgLift_of]
        rw [mul_inv_eq_one]
        exact arcEdge_comm P p (r + 1) ⟨j.1, by have := j.2; omega⟩ (show j.1 + 1 < r + 1 by omega) e
  let inclRight : G (finShift p (r + 1)) →* ArcFundGroup P p (r + 1) :=
    arcVertexIncl P p (r + 1) ⟨r, Nat.lt_succ_self r⟩
  have hcommFrom : ∀ e : E (finShift p r), inclLeft (fL e) = inclRight (fR e) := by
    intro e
    dsimp only [fL, fR, arcSuccLeftMap, arcSuccRightMap, MonoidHom.comp_apply,
      castMulEquiv, MulEquiv.coe_toMonoidHom, inclLeft, inclRight]
    change PresentedGroup.toGroup _ (PresentedGroup.of (⟨⟨r - 1, by omega⟩, _⟩ : Σ j : Fin r, G (finShift p (j.1 + 1)))) = _
    rw [PresentedGroup.toGroup.of]
    have hidx : finShift p r = finShift p (r - 1 + 1) := by rw [show r - 1 + 1 = r by omega]
    have hα : cast (congrArg G hidx) (P.α (finShift p r) e) =
        P.α (finShift p (r - 1 + 1)) (cast (congrArg E hidx) e) := by
      have h : ∀ (i₁ i₂ : Fin n) (hi : i₁ = i₂) (e1 : E i₁),
          cast (congrArg G hi) (P.α i₁ e1) = P.α i₂ (cast (congrArg E hi) e1) := by
        intro i₁ i₂ hi e1; subst hi; rfl
      exact h _ _ hidx e
    dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hα]
    rw [arcEdge_comm P p (r + 1) ⟨r - 1, by omega⟩ (show r - 1 + 1 < r + 1 by omega)
      (cast (congrArg E hidx) e)]
    have hsub : ∀ (m : ℕ) (hm : m = r) (hm1 : m < r + 1) (g : G (finShift p (m + 1))),
        arcVertexIncl P p (r + 1) ⟨m, hm1⟩ g =
          arcVertexIncl P p (r + 1) ⟨r, Nat.lt_succ_self r⟩ (cast (congrArg G (by rw [hm])) g) := by
      intro m hm hm1 g; subst hm; rfl
    rw [hsub (r - 1 + 1) (by omega) (by omega)]
    congr 1
    have hβ2 : ∀ (m : ℕ) (hm : m = r) (e1 : E (finShift p r)),
        cast (congrArg G (by rw [hm]))
          (cast (congrArg G (finNext_finShift p m)) (P.β (finShift p m) (cast (congrArg E (by rw [hm])) e1))) =
        cast (congrArg G (finNext_finShift p r)) (P.β (finShift p r) e1) := by
      intro m hm e1; subst hm; rfl
    exact hβ2 (r - 1 + 1) (by omega) e
  let fromA : AmalgProd (ArcFundGroup P p r) (G (finShift p (r + 1))) (E (finShift p r)) fL fR →*
      ArcFundGroup P p (r + 1) :=
    amalgLift fL fR inclLeft inclRight hcommFrom
  refine { toFun := toA, invFun := fromA, left_inv := ?_, right_inv := ?_, map_mul' := toA.map_mul }
  · refine presentedGroup_hom_ext (f := fromA.comp toA) (g := MonoidHom.id _) fun x => ?_
    rcases x with ⟨j, g⟩
    change fromA (toA (PresentedGroup.of ⟨j, g⟩)) = PresentedGroup.of ⟨j, g⟩
    rw [PresentedGroup.toGroup.of]
    dsimp only [genTo]
    split_ifs with hj
    · change fromA (PresentedGroup.of (.inl (PresentedGroup.of ⟨⟨j.1, hj⟩, g⟩))) = _
      rw [amalgLift_inl]
      dsimp only [inclLeft]
      rw [PresentedGroup.toGroup.of]
      rfl
    · change fromA (PresentedGroup.of (.inr _)) = _
      rw [amalgLift_inr]
      have hjr : j = ⟨r, Nat.lt_succ_self r⟩ := by ext; dsimp only; have := j.2; omega
      subst hjr
      rfl
  · refine presentedGroup_hom_ext (f := toA.comp fromA) (g := MonoidHom.id _) fun x => ?_
    cases x with
    | inl u =>
      change toA (fromA (PresentedGroup.of (.inl u))) = PresentedGroup.of (.inl u)
      rw [amalgLift_inl]
      revert u
      refine presentedGroup_hom_ext (f := toA.comp inclLeft) (g := amalgInclA fL fR) fun y => ?_
      rcases y with ⟨j, g⟩
      change toA (inclLeft (PresentedGroup.of ⟨j, g⟩)) = PresentedGroup.of (.inl (PresentedGroup.of ⟨j, g⟩))
      dsimp only [inclLeft]
      rw [PresentedGroup.toGroup.of]
      change toA (PresentedGroup.of ⟨⟨j.1, _⟩, g⟩) = _
      rw [PresentedGroup.toGroup.of]
      dsimp only [genTo]
      simp only [j.2, ↓reduceDIte]; rfl
    | inr g =>
      change toA (fromA (PresentedGroup.of (.inr g))) = PresentedGroup.of (.inr g)
      rw [amalgLift_inr]
      change toA (PresentedGroup.of ⟨⟨r, Nat.lt_succ_self r⟩, g⟩) = _
      rw [PresentedGroup.toGroup.of]
      dsimp only [genTo]
      simp only [lt_irrefl, ↓reduceDIte]; rfl

private lemma arcSuccEquiv_vertex_lt (p : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (j : Fin (r + 1)) (hj : j.1 < r) (g : G (finShift p (j.1 + 1))) :
    arcSuccEquiv P p r hr (arcVertexIncl P p (r + 1) j g) =
      amalgInclA (arcSuccLeftMap P p r hr) (arcSuccRightMap P p r)
        (arcVertexIncl P p r ⟨j.1, hj⟩ g) := by
  change (arcSuccEquiv P p r hr)
    (PresentedGroup.of (⟨j, g⟩ : Σ k : Fin (r + 1), G (finShift p (k.1 + 1)))) = _
  dsimp only [arcSuccEquiv]
  dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [PresentedGroup.toGroup.of]
  simp only [hj, ↓reduceDIte]

private lemma arcSuccEquiv_vertex_last (p : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (j : Fin (r + 1)) (hj : ¬ j.1 < r) (g : G (finShift p (j.1 + 1))) :
    arcSuccEquiv P p r hr (arcVertexIncl P p (r + 1) j g) =
      amalgInclB (arcSuccLeftMap P p r hr) (arcSuccRightMap P p r)
        (cast (congrArg G (by rw [show j.1 = r by have := j.2; omega])) g) := by
  change (arcSuccEquiv P p r hr)
    (PresentedGroup.of (⟨j, g⟩ : Σ k : Fin (r + 1), G (finShift p (k.1 + 1)))) = _
  dsimp only [arcSuccEquiv]
  dsimp only [MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [PresentedGroup.toGroup.of]
  simp only [hj, ↓reduceDIte]

private lemma arcVertexIncl_injective (p : Fin n) :
    ∀ (r : ℕ) (j : Fin r), Function.Injective (arcVertexIncl P p r j)
  | 0, j => Fin.elim0 j
  | 1, j => by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
    subst hj
    intro g₁ g₂ heq
    have h := congrArg (arcOneEquiv P p) heq
    change (arcOneEquiv P p) ((arcOneEquiv P p).symm g₁) =
      (arcOneEquiv P p) ((arcOneEquiv P p).symm g₂) at h
    simpa using h
  | r + 2, j => by
    have hr : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hfL : Function.Injective (arcSuccLeftMap P p (r + 1) hr) :=
      arcSuccLeftMap_injective P p (r + 1) hr (arcVertexIncl_injective p (r + 1) ⟨r, Nat.lt_succ_self r⟩)
    have hfR : Function.Injective (arcSuccRightMap P p (r + 1)) :=
      arcSuccRightMap_injective P p (r + 1)
    rcases part1_amalg_props (arcSuccLeftMap P p (r + 1) hr) (arcSuccRightMap P p (r + 1)) hfL hfR
      with ⟨ιA, ιB, hιA, hιB, hιA_inj, hιB_inj, _, _⟩
    let eqv := arcSuccEquiv P p (r + 1) hr
    intro g₁ g₂ heq
    have h := congrArg eqv heq
    by_cases hj : j.1 < r + 1
    · have hval : ∀ g : G (finShift p (j.1 + 1)),
          eqv (arcVertexIncl P p (r + 2) j g) =
            ιA (arcVertexIncl P p (r + 1) ⟨j.1, hj⟩ g) := by
        intro g
        rw [arcSuccEquiv_vertex_lt P p (r + 1) hr j hj g, hιA]
        rfl
      rw [hval, hval] at h
      exact arcVertexIncl_injective p (r + 1) ⟨j.1, hj⟩ (hιA_inj h)
    · have hval : ∀ g : G (finShift p (j.1 + 1)),
          eqv (arcVertexIncl P p (r + 2) j g) =
            ιB (cast (congrArg G (by rw [show j.1 = r + 1 by have := j.2; omega])) g) := by
        intro g
        rw [arcSuccEquiv_vertex_last P p (r + 1) hr j hj g, hιB]
        rfl
      rw [hval, hval] at h
      exact cast_inj_group (by rw [show j.1 = r + 1 by have := j.2; omega]) (hιB_inj h)

private lemma arc_ends_disjoint (p : Fin n) :
    ∀ (r : ℕ) (hr : 2 ≤ r) (x : G (finShift p 1)),
      (∀ e : E (finShift p 1), P.α (finShift p 1) e ≠ x) →
      ∀ y : G (finShift p r),
        arcVertexIncl P p r ⟨0, by omega⟩ x ≠
          arcVertexIncl P p r ⟨r - 1, by omega⟩
            (cast (congrArg G (by rw [show r - 1 + 1 = r by omega])) y)
  | 0, hr, _, _, _ => by omega
  | 1, hr, _, _, _ => by omega
  | 2, _, x, hx, y => by
    have hr : 1 ≤ 1 := le_refl 1
    have hfL : Function.Injective (arcSuccLeftMap P p 1 hr) :=
      arcSuccLeftMap_injective P p 1 hr (arcVertexIncl_injective P p 1 ⟨0, Nat.zero_lt_one⟩)
    have hfR : Function.Injective (arcSuccRightMap P p 1) :=
      arcSuccRightMap_injective P p 1
    rcases part1_amalg_props (arcSuccLeftMap P p 1 hr) (arcSuccRightMap P p 1) hfL hfR
      with ⟨ιA, ιB, hιA, hιB, _, _, hinter, _⟩
    intro heq
    have h := congrArg (arcSuccEquiv P p 1 hr) heq
    have hL : arcSuccEquiv P p 1 hr (arcVertexIncl P p 2 ⟨0, by omega⟩ x) =
        ιA (arcVertexIncl P p 1 ⟨0, Nat.zero_lt_one⟩ x) := by
      rw [arcSuccEquiv_vertex_lt P p 1 hr ⟨0, by omega⟩ Nat.zero_lt_one x, hιA]
      rfl
    have hR : arcSuccEquiv P p 1 hr (arcVertexIncl P p 2 ⟨2 - 1, by omega⟩ (cast (congrArg G (by rw [show 2 - 1 + 1 = 2 by omega])) y)) = ιB y := by
      rw [arcSuccEquiv_vertex_last P p 1 hr ⟨2 - 1, by omega⟩ (by dsimp only; omega), hιB]
      rfl
    rw [hL, hR] at h
    rcases hinter _ _ h with ⟨e, he, _⟩
    have hxe : P.α (finShift p 1) e = x :=
      arcVertexIncl_injective P p 1 ⟨0, Nat.zero_lt_one⟩ he
    exact hx e hxe
  | r + 3, _, x, hx, y => by
    have hr : 1 ≤ r + 2 := by omega
    have hfL : Function.Injective (arcSuccLeftMap P p (r + 2) hr) :=
      arcSuccLeftMap_injective P p (r + 2) hr (arcVertexIncl_injective P p (r + 2) ⟨r + 1, by omega⟩)
    have hfR : Function.Injective (arcSuccRightMap P p (r + 2)) :=
      arcSuccRightMap_injective P p (r + 2)
    rcases part1_amalg_props (arcSuccLeftMap P p (r + 2) hr) (arcSuccRightMap P p (r + 2)) hfL hfR
      with ⟨ιA, ιB, hιA, hιB, _, _, hinter, _⟩
    intro heq
    have h := congrArg (arcSuccEquiv P p (r + 2) hr) heq
    have hL : arcSuccEquiv P p (r + 2) hr (arcVertexIncl P p (r + 3) ⟨0, by omega⟩ x) =
        ιA (arcVertexIncl P p (r + 2) ⟨0, by omega⟩ x) := by
      rw [arcSuccEquiv_vertex_lt P p (r + 2) hr ⟨0, by omega⟩ (by dsimp only; omega) x, hιA]
      rfl
    have hR : arcSuccEquiv P p (r + 2) hr (arcVertexIncl P p (r + 3) ⟨r + 3 - 1, by omega⟩
        (cast (congrArg G (by rw [show r + 3 - 1 + 1 = r + 3 by omega])) y)) = ιB y := by
      rw [arcSuccEquiv_vertex_last P p (r + 2) hr ⟨r + 3 - 1, by omega⟩ (by dsimp only; omega), hιB]
      rfl
    rw [hL, hR] at h
    rcases hinter _ _ h with ⟨e, he, _⟩
    exact arc_ends_disjoint p (r + 2) (by omega) x hx (P.α (finShift p (r + 2)) e)
      (by simpa only [arcSuccLeftMap, MonoidHom.comp_apply, castMulEquiv,
        MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk] using he.symm)

private def arcBoundaryMap (p : Fin n) (r : ℕ) (hr : 2 ≤ r) :
    AmalgProd (E p) (E (finShift p r)) F (P.γ p) (P.γ (finShift p r)) →* ArcFundGroup P p r :=
  amalgLift (P.γ p) (P.γ (finShift p r))
    ((arcVertexIncl P p r ⟨0, by omega⟩).comp (P.β p))
    ((arcVertexIncl P p r ⟨r - 1, by omega⟩).comp
      ((castMulEquiv (by rw [show r - 1 + 1 = r by omega])).toMonoidHom.comp
        (P.α (finShift p r)))) <| by
    intro x
    have hchain : ∀ (k : ℕ) (hk : k < r),
        arcVertexIncl P p r ⟨0, by omega⟩ (P.β p (P.γ p x)) =
          arcVertexIncl P p r ⟨k, hk⟩ (P.α (finShift p (k + 1)) (P.γ (finShift p (k + 1)) x)) := by
      intro k
      induction k with
      | zero =>
        intro _
        congr 1
        exact P.comm p x
      | succ k ih =>
        intro hk
        rw [ih (by omega)]
        rw [arcEdge_comm P p r ⟨k, by omega⟩ hk (P.γ (finShift p (k + 1)) x)]
        congr 1
        have hcomm := P.comm (finShift p (k + 1)) x
        have hcast : ∀ (i j : Fin n) (hij : i = j),
            cast (congrArg G hij) (P.α i (P.γ i x)) = P.α j (P.γ j x) := by
          intro i j hij; subst hij; rfl
        rw [hcomm]
        exact hcast (finNext (finShift p (k + 1))) (finShift p (k + 2)) (finNext_finShift p (k + 1))
    have hlast := hchain (r - 1) (by omega)
    change arcVertexIncl P p r ⟨0, by omega⟩ (P.β p (P.γ p x)) = _
    rw [hlast]
    dsimp only [MonoidHom.comp_apply, castMulEquiv, MulEquiv.coe_toMonoidHom]
    congr 1
    have hr1 : r - 1 + 1 = r := by omega
    have hsub : ∀ (m : ℕ) (hm : m = r),
        P.α (finShift p m) (P.γ (finShift p m) x) =
          cast (congrArg G (by rw [hm])) (P.α (finShift p r) (P.γ (finShift p r) x)) := by
      intro m hm; subst hm; rfl
    exact hsub (r - 1 + 1) hr1

private lemma arcBoundaryMap_injective (p : Fin n) (r : ℕ) (hr : 2 ≤ r) :
    Function.Injective (arcBoundaryMap P p r hr) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  rcases amalg_decomp_alternating (P.γ p) (P.γ (finShift p r)) z with ⟨c, rfl⟩ | ⟨w, hne, halt, rfl⟩
  · have h1 : arcBoundaryMap P p r hr (amalgInclA (P.γ p) (P.γ (finShift p r)) (P.γ p c)) =
        arcVertexIncl P p r ⟨0, by omega⟩ (P.β p (P.γ p c)) :=
      amalgLift_inl _ _ _ _ _ (P.γ p c)
    rw [h1] at hz
    have h0 : arcVertexIncl P p r ⟨0, by omega⟩ (P.β p (P.γ p c)) =
        arcVertexIncl P p r ⟨0, by omega⟩ (P.β p (P.γ p 1)) := by
      rw [hz, map_one, map_one]
      exact (map_one (arcVertexIncl P p r ⟨0, by omega⟩)).symm
    have hc : c = 1 := P.γ_inj p (P.β_inj p (arcVertexIncl_injective P p r ⟨0, by omega⟩ h0))
    rw [hc, map_one, map_one]
  · exfalso
    have hr1 : 1 ≤ r - 1 := by omega
    have hrEq : r - 1 + 1 = r := by omega
    let eqv := arcSuccEquiv P p (r - 1) hr1
    let fL := arcSuccLeftMap P p (r - 1) hr1
    let fR := arcSuccRightMap P p (r - 1)
    have hfL : Function.Injective fL :=
      arcSuccLeftMap_injective P p (r - 1) hr1 (arcVertexIncl_injective P p (r - 1) ⟨r - 1 - 1, by omega⟩)
    have hfR : Function.Injective fR := arcSuccRightMap_injective P p (r - 1)
    rcases part1_amalg_props fL fR hfL hfR with ⟨_, _, _, _, _, _, _, hneAlt⟩
    -- Map each letter of w into ArcFundGroup P p (r - 1) ⊕ G (finShift p r)
    let mapLet : E p ⊕ E (finShift p r) → ArcFundGroup P p (r - 1) ⊕ G (finShift p ((r - 1) + 1))
      | .inl a => .inl (arcVertexIncl P p (r - 1) ⟨0, by omega⟩ (P.β p a))
      | .inr b => .inr (cast (congrArg G (by rw [hrEq])) (P.α (finShift p r) b))
    have hmap_not_fL : ∀ a : E p, (∀ c : F, P.γ p c ≠ a) →
        ∀ e : E (finShift p (r - 1)),
          fL e ≠ arcVertexIncl P p (r - 1) ⟨0, by omega⟩ (P.β p a) := by
      intro a ha e he
      have ha_not_α : ∀ e' : E (finShift p 1), P.α (finShift p 1) e' ≠ P.β p a := by
        intro e' he'
        rcases P.inter p a e' he'.symm with ⟨c, hc, _⟩
        exact ha c hc
      by_cases hr2 : r = 2
      · subst hr2
        have h1 : P.α (finShift p 1) e = P.β p a :=
          arcVertexIncl_injective P p 1 ⟨0, Nat.zero_lt_one⟩ he
        exact ha_not_α e h1
      · exact arc_ends_disjoint P p (r - 1) (by omega) (P.β p a) ha_not_α
          (P.α (finShift p (r - 1)) e) he.symm
    have hmap_not_fR : ∀ b : E (finShift p r), (∀ c : F, P.γ (finShift p r) c ≠ b) →
        ∀ e : E (finShift p (r - 1)),
          fR e ≠ cast (congrArg G (by rw [hrEq])) (P.α (finShift p r) b) := by
      intro b hb e he
      dsimp only [fR, arcSuccRightMap, MonoidHom.comp_apply, castMulEquiv,
        MulEquiv.coe_toMonoidHom] at he
      have hidx : finNext (finShift p (r - 1)) = finShift p r := by
        rw [finNext_finShift, hrEq]
      have he' : P.β (finShift p (r - 1)) e =
          cast (congrArg G hidx.symm) (P.α (finShift p r) b) := by
        apply cast_inj_group (finNext_finShift p (r - 1))
        simpa using he
      have hsub : ∀ (q : Fin n) (hq : finNext (finShift p (r - 1)) = q) (b0 : E q),
          P.β (finShift p (r - 1)) e = cast (congrArg G hq.symm) (P.α q b0) →
          ∃ c : F, P.γ q c = b0 := by
        intro q hq b0 hbe
        subst hq
        rcases P.inter (finShift p (r - 1)) e b0 hbe with ⟨c, _, hc⟩
        exact ⟨c, hc⟩
      rcases hsub (finShift p r) hidx b he' with ⟨c, hc⟩
      exact hb c hc
    have halt' : ∀ l : List (E p ⊕ E (finShift p r)),
        IsAlternating (P.γ p) (P.γ (finShift p r)) l →
        IsAlternating fL fR (l.map mapLet) := by
      intro l
      induction l with
      | nil => intro _; trivial
      | cons x xs ih =>
        cases xs with
        | nil =>
          cases x with
          | inl a => intro h; exact hmap_not_fL a h
          | inr b => intro h; exact hmap_not_fR b h
        | cons y ys =>
          cases x with
          | inl a =>
            cases y with
            | inl _ => intro h; exact False.elim h
            | inr b => intro h; exact ⟨hmap_not_fL a h.1, ih h.2⟩
          | inr b =>
            cases y with
            | inl a => intro h; exact ⟨hmap_not_fR b h.1, ih h.2⟩
            | inr _ => intro h; exact False.elim h
    have hcast_one : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂),
        cast (congrArg (ArcFundGroup P p) h) (1 : ArcFundGroup P p m₁) = 1 := by
      intro m₁ m₂ h; subst h; rfl
    have hcast_mul : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (u v : ArcFundGroup P p m₁),
        cast (congrArg (ArcFundGroup P p) h) (u * v) =
          cast (congrArg (ArcFundGroup P p) h) u * cast (congrArg (ArcFundGroup P p) h) v := by
      intro m₁ m₂ h u v; subst h; rfl
    have hhom : ∀ (x : E p ⊕ E (finShift p r)),
        eqv (cast (congrArg (ArcFundGroup P p) hrEq.symm)
          (arcBoundaryMap P p r hr (PresentedGroup.of x))) =
        PresentedGroup.of (mapLet x) := by
      intro x
      cases x with
      | inl a =>
        have h1 : arcBoundaryMap P p r hr (PresentedGroup.of (.inl a)) =
            arcVertexIncl P p r ⟨0, by omega⟩ (P.β p a) :=
          amalgLift_inl _ _ _ _ _ a
        rw [h1]
        have hsub : ∀ (k : ℕ) (hk : k = r - 1 + 1) (hk0 : 0 < k),
            eqv (cast (congrArg (ArcFundGroup P p) hk)
              (arcVertexIncl P p k ⟨0, hk0⟩ (P.β p a))) =
            PresentedGroup.of (.inl (arcVertexIncl P p (r - 1) ⟨0, by omega⟩ (P.β p a))) := by
          intro k hk hk0
          subst hk
          exact arcSuccEquiv_vertex_lt P p (r - 1) hr1 ⟨0, hk0⟩ (by dsimp only; omega) (P.β p a)
        exact hsub r hrEq.symm (by omega)
      | inr b =>
        have h1 : arcBoundaryMap P p r hr (PresentedGroup.of (.inr b)) =
            arcVertexIncl P p r ⟨r - 1, by omega⟩
              (cast (congrArg G (by rw [hrEq])) (P.α (finShift p r) b)) :=
          amalgLift_inr _ _ _ _ _ b
        rw [h1]
        have hsub : ∀ (k : ℕ) (hk : k = r - 1 + 1) (hkr : r - 1 < k),
            eqv (cast (congrArg (ArcFundGroup P p) hk)
              (arcVertexIncl P p k ⟨r - 1, hkr⟩
                (cast (congrArg G (by rw [hrEq])) (P.α (finShift p r) b)))) =
            PresentedGroup.of (.inr (cast (congrArg G (by rw [hrEq])) (P.α (finShift p r) b))) := by
          intro k hk hkr
          subst hk
          exact arcSuccEquiv_vertex_last P p (r - 1) hr1 ⟨r - 1, hkr⟩ (by dsimp only; omega) _
        exact hsub r hrEq.symm (by omega)
    have heval : ∀ (l : List (E p ⊕ E (finShift p r))),
        eqv (cast (congrArg (ArcFundGroup P p) hrEq.symm)
          (arcBoundaryMap P p r hr (evalAmalgWord (P.γ p) (P.γ (finShift p r)) l))) =
        evalAmalgWord fL fR (l.map mapLet) := by
      intro l
      induction l with
      | nil =>
        simp only [evalAmalgWord, List.map_nil, List.prod_nil, map_one]
        rw [hcast_one r (r - 1 + 1) hrEq.symm, map_one]
      | cons x xs ih =>
        dsimp only [evalAmalgWord] at ih ⊢
        rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
          map_mul, hcast_mul r (r - 1 + 1) hrEq.symm, map_mul, hhom x, ih]
    have heval_w := heval w
    rw [hz, hcast_one r (r - 1 + 1) hrEq.symm, map_one] at heval_w
    exact hneAlt (w.map mapLet) (by simpa using hne) (halt' w halt) heval_w.symm

/-! ### Section 4: Polygon-of-Groups Splitting Theorem -/

private lemma part2_polygon_splitting
    (p : Fin n) (r : ℕ) (hn : 4 ≤ n) (hr1 : 2 ≤ r) (hr2 : r + 2 ≤ n) :
    let q := finShift p r
    let C := AmalgProd (E p) (E q) F (P.γ p) (P.γ q)
    let L := ArcFundGroup P p r
    let R := ArcFundGroup P q (n - r)
    ∃ (ιL : C →* L) (ιR : C →* R)
      (toPolyL : L →* PolygonFundGroup P) (toPolyR : R →* PolygonFundGroup P)
      (e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR),
      (∀ a : E p,
        ιL (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩) ∧
      (∀ b : E q,
        ιL (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨r - 1, by omega⟩,
            cast (congrArg G (by
              ext
              simp only [q, finShift]
              have : r - 1 + 1 = r := by omega
              rw [this])) (P.α q b)⟩) ∧
      (∀ a : E p,
        ιR (PresentedGroup.of (.inl a)) =
          PresentedGroup.of ⟨⟨n - r - 1, by omega⟩,
            cast (congrArg G (by
              ext
              simp only [q, finShift]
              rw [Nat.mod_add_mod, Nat.add_assoc]
              have : r + (n - r - 1 + 1) = n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩) ∧
      (∀ b : E q,
        ιR (PresentedGroup.of (.inr b)) =
          PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩) ∧
      Function.Injective ιL ∧
      Function.Injective ιR ∧
      Function.Injective toPolyL ∧
      Function.Injective toPolyR ∧
      (∀ x : L, e (toPolyL x) = PresentedGroup.of (.inl x)) ∧
      (∀ y : R, e (toPolyR y) = PresentedGroup.of (.inr y)) ∧
      (∀ (i : Fin n),
        Function.Injective (fun g : G i =>
          PresentedGroup.of (rels := polygonRels P) ⟨i, g⟩)) := by
  dsimp only
  set q := finShift p r
  let C := AmalgProd (E p) (E q) F (P.γ p) (P.γ q)
  let L := ArcFundGroup P p r
  let R := ArcFundGroup P q (n - r)
  have hnr : 2 ≤ n - r := by omega
  have hqp : finShift q (n - r) = p := by
    rw [finShift_finShift, show r + (n - r) = n by omega, finShift_self]
  let ιL : C →* L := arcBoundaryMap P p r hr1
  have hιL_inj : Function.Injective ιL := arcBoundaryMap_injective P p r hr1
  -- Build ιR by transporting arcBoundaryMap P q (n - r) via hqp and amalgSwap
  let swapC : C ≃* AmalgProd (E q) (E (finShift q (n - r))) F (P.γ q) (P.γ (finShift q (n - r))) :=
    (amalgSwap (P.γ p) (P.γ q)).trans
      (amalgCastB (P.γ q) (P.γ p) (P.γ (finShift q (n - r))) (castMulEquiv hqp.symm) fun x => by
        dsimp only [castMulEquiv]
        have hsub : ∀ (p' : Fin n) (hp' : p' = p),
            cast (congrArg E hp'.symm) (P.γ p x) = P.γ p' x := by
          intro p' hp'; subst hp'; rfl
        exact hsub (finShift q (n - r)) hqp)
  let ιR : C →* R := (arcBoundaryMap P q (n - r) hnr).comp swapC.toMonoidHom
  have hιR_inj : Function.Injective ιR :=
    (arcBoundaryMap_injective P q (n - r) hnr).comp swapC.injective
  have hιL_inl : ∀ a : E p,
      ιL (PresentedGroup.of (.inl a)) = PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩ := fun a =>
    amalgLift_inl _ _ _ _ _ a
  have hιL_inr : ∀ b : E q,
      ιL (PresentedGroup.of (.inr b)) =
        PresentedGroup.of ⟨⟨r - 1, by omega⟩,
          cast (congrArg G (by
            ext; simp only [q, finShift]; exact congrArg (fun k => (p.1 + k) % n) (by omega)))
            (P.α q b)⟩ := fun b =>
    amalgLift_inr _ _ _ _ _ b
  have hιR_inr : ∀ b : E q,
      ιR (PresentedGroup.of (.inr b)) = PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩ := by
    intro b
    dsimp only [ιR, MonoidHom.comp_apply, swapC, MulEquiv.coe_toMonoidHom, MulEquiv.coe_trans,
      Function.comp_apply]
    rw [amalgSwap_inr, amalgCastB_inl]
    exact amalgLift_inl _ _ _ _ _ b
  have hιR_inl : ∀ a : E p,
      ιR (PresentedGroup.of (.inl a)) =
        PresentedGroup.of ⟨⟨n - r - 1, by omega⟩,
          cast (congrArg G (by
            ext; simp only [q, finShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
            have : r + (n - r - 1 + 1) = n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩ := by
    intro a
    dsimp only [ιR, MonoidHom.comp_apply, swapC, MulEquiv.coe_toMonoidHom, MulEquiv.coe_trans,
      Function.comp_apply]
    rw [amalgSwap_inl, amalgCastB_inr]
    dsimp only [arcBoundaryMap]
    rw [amalgLift_inr]
    dsimp only [MonoidHom.comp_apply, castMulEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, arcVertexIncl, MonoidHom.coe_mk, OneHom.coe_mk]
    apply congrArg (fun g : G (finShift q (n - r - 1 + 1)) =>
      PresentedGroup.of (rels := arcRels P q (n - r)) ⟨⟨n - r - 1, by omega⟩, g⟩)
    have hsub2 : ∀ (p₁ p₂ : Fin n) (h1 : p₁ = p₂) (h2 : p₂ = p),
        cast (congrArg G h1.symm) (P.α p₂ (cast (congrArg E h2.symm) a)) =
        cast (congrArg G (h1.trans h2).symm) (P.α p a) := by
      intro p₁ p₂ h1 h2; subst h1; subst h2; rfl
    exact hsub2 (finShift q (n - r - 1 + 1)) (finShift q (n - r))
      (by rw [show n - r - 1 + 1 = n - r by omega]) hqp
  -- Canonical homomorphisms toPolyL and toPolyR
  let toPolyL : L →* PolygonFundGroup P :=
    PresentedGroup.toGroup (f := fun x : Σ j : Fin r, G (finShift p (j.1 + 1)) =>
      polyVertexIncl P (finShift p (x.1.1 + 1)) x.2) <| by
      rintro w (⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, e, rfl⟩)
      · simp only [map_mul, map_inv, fgLift_of, mul_inv_cancel]
      · simp only [map_mul, map_inv, fgLift_of]
        rw [mul_inv_eq_one, polyEdge_comm]
        have hsub : ∀ (i₁ i₂ : Fin n) (hi : i₁ = i₂) (g : G i₁),
            polyVertexIncl P i₁ g = polyVertexIncl P i₂ (cast (congrArg G hi) g) := by
          intro i₁ i₂ hi g; subst hi; rfl
        exact hsub _ _ (finNext_finShift p (j.1 + 1)) _
  let toPolyR : R →* PolygonFundGroup P :=
    PresentedGroup.toGroup (f := fun x : Σ j : Fin (n - r), G (finShift q (j.1 + 1)) =>
      polyVertexIncl P (finShift q (x.1.1 + 1)) x.2) <| by
      rintro w (⟨j, g₁, g₂, rfl⟩ | ⟨j, hj, e, rfl⟩)
      · simp only [map_mul, map_inv, fgLift_of, mul_inv_cancel]
      · simp only [map_mul, map_inv, fgLift_of]
        rw [mul_inv_eq_one, polyEdge_comm]
        have hsub : ∀ (i₁ i₂ : Fin n) (hi : i₁ = i₂) (g : G i₁),
            polyVertexIncl P i₁ g = polyVertexIncl P i₂ (cast (congrArg G hi) g) := by
          intro i₁ i₂ hi g; subst hi; rfl
        exact hsub _ _ (finNext_finShift q (j.1 + 1)) _
  have hpolyComm : ∀ c : C, toPolyL (ιL c) = toPolyR (ιR c) :=
    presentedGroup_hom_ext (f := toPolyL.comp ιL) (g := toPolyR.comp ιR) fun x => by
      cases x with
      | inl a =>
        change toPolyL (ιL (PresentedGroup.of (.inl a))) = toPolyR (ιR (PresentedGroup.of (.inl a)))
        rw [hιL_inl, hιR_inl]
        dsimp only [toPolyL, toPolyR]
        rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
        have hsub : ∀ (i : Fin n) (hi : p = i) (g : G p),
            polyVertexIncl P i (cast (congrArg G hi) g) = polyVertexIncl P p g := by
          intro i hi g; subst hi; rfl
        rw [hsub _ (by
          rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self]) (P.α p a),
          polyEdge_comm]
        rfl
      | inr b =>
        change toPolyL (ιL (PresentedGroup.of (.inr b))) = toPolyR (ιR (PresentedGroup.of (.inr b)))
        rw [hιL_inr, hιR_inr]
        dsimp only [toPolyL, toPolyR]
        rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
        have hsub : ∀ (i : Fin n) (hi : q = i) (g : G q),
            polyVertexIncl P i (cast (congrArg G hi) g) = polyVertexIncl P q g := by
          intro i hi g; subst hi; rfl
        rw [hsub _ (by rw [show r - 1 + 1 = r by omega]) (P.α q b), polyEdge_comm]
        rfl
  let fromAmalg : AmalgProd L R C ιL ιR →* PolygonFundGroup P :=
    amalgLift ιL ιR toPolyL toPolyR hpolyComm
  -- Inverse map: PolygonFundGroup P →* AmalgProd L R C ιL ιR
  let dist (i : Fin n) : ℕ := (i.1 + n - p.1) % n
  have hdist_lt : ∀ i : Fin n, dist i < n := fun i => Nat.mod_lt _ (by omega)
  have hshift_dist : ∀ i : Fin n, finShift p (dist i) = i := by
    intro i
    ext
    simp only [finShift, dist]
    have hp : p.1 < n := p.2
    have hi : i.1 < n := i.2
    rw [Nat.add_mod_mod]
    have h1 : p.1 + (i.1 + n - p.1) = i.1 + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hdist_finShift : ∀ (k : ℕ), k < n → dist (finShift p k) = k := by
    intro k hk
    dsimp only [dist, finShift]
    have hp : p.1 < n := p.2
    by_cases h : p.1 + k < n
    · rw [Nat.mod_eq_of_lt h]
      have h1 : p.1 + k + n - p.1 = k + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have h1 : (p.1 + k) % n = p.1 + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : p.1 + k - n + n - p.1 = k := by omega
      rw [h2, Nat.mod_eq_of_lt hk]
  have hdist_next : ∀ i : Fin n, dist (finNext i) = (dist i + 1) % n := by
    intro i
    have h1 : finNext i = finShift p (dist i + 1) := by
      rw [← finNext_finShift, hshift_dist]
    rw [h1]
    by_cases h : dist i + 1 < n
    · rw [hdist_finShift (dist i + 1) h, Nat.mod_eq_of_lt h]
    · have hEq : dist i + 1 = n := by have := hdist_lt i; omega
      rw [hEq, finShift_self, Nat.mod_self]
      simpa [finShift_zero] using hdist_finShift 0 (by omega)
  let polyGenToAmalg : (Σ i : Fin n, G i) → AmalgProd L R C ιL ιR := fun x =>
    if h1 : 0 < dist x.1 ∧ dist x.1 ≤ r then
      amalgInclA ιL ιR (arcVertexIncl P p r ⟨dist x.1 - 1, by omega⟩
        (cast (congrArg G (by
          rw [show dist x.1 - 1 + 1 = dist x.1 by omega, hshift_dist])) x.2))
    else if h2 : r < dist x.1 then
      amalgInclB ιL ιR (arcVertexIncl P q (n - r) ⟨dist x.1 - r - 1, by have := hdist_lt x.1; omega⟩
        (cast (congrArg G (by
          rw [finShift_finShift, show r + (dist x.1 - r - 1 + 1) = dist x.1 by omega, hshift_dist])) x.2))
    else
      amalgInclB ιL ιR (arcVertexIncl P q (n - r) ⟨n - r - 1, by omega⟩
        (cast (congrArg G (by
          have hd0 : dist x.1 = 0 := by omega
          have hxp : x.1 = p := by rw [← hshift_dist x.1, hd0, finShift_zero]
          rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self, hxp])) x.2))
  have hpolyGen_left : ∀ (j : Fin r) (g : G (finShift p (j.1 + 1))),
      polyGenToAmalg ⟨finShift p (j.1 + 1), g⟩ =
        amalgInclA ιL ιR (arcVertexIncl P p r j g) := by
    intro j g
    have hd : dist (finShift p (j.1 + 1)) = j.1 + 1 := hdist_finShift (j.1 + 1) (by omega)
    dsimp only [polyGenToAmalg]
    have hcond : 0 < dist (finShift p (j.1 + 1)) ∧ dist (finShift p (j.1 + 1)) ≤ r := by
      rw [hd]; omega
    rw [dif_pos hcond]
    congr 1
    have hsub : ∀ (m : ℕ) (hm : m = j.1 + 1) (hmr : m - 1 < r),
        arcVertexIncl P p r ⟨m - 1, hmr⟩
          (cast (congrArg G (by rw [show m - 1 + 1 = m by omega, hm])) g) =
        arcVertexIncl P p r j g := by
      intro m hm hmr
      subst hm
      rfl
    exact hsub (dist (finShift p (j.1 + 1))) hd (by omega)
  have hpolyGen_right : ∀ (j : Fin (n - r)) (g : G (finShift q (j.1 + 1))),
      polyGenToAmalg ⟨finShift q (j.1 + 1), g⟩ =
        amalgInclB ιL ιR (arcVertexIncl P q (n - r) j g) := by
    intro j g
    by_cases hj : j.1 + 1 < n - r
    · have hfq : finShift q (j.1 + 1) = finShift p (r + (j.1 + 1)) := finShift_finShift p r (j.1 + 1)
      have hd : dist (finShift q (j.1 + 1)) = r + (j.1 + 1) := by
        rw [hfq]; exact hdist_finShift (r + (j.1 + 1)) (by omega)
      dsimp only [polyGenToAmalg]
      have h1 : ¬ (0 < dist (finShift q (j.1 + 1)) ∧ dist (finShift q (j.1 + 1)) ≤ r) := by
        rw [hd]; omega
      have h2 : r < dist (finShift q (j.1 + 1)) := by rw [hd]; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      have hcongr : ∀ (j₁ : Fin (n - r)) (hjEq : j₁ = j)
          (h : finShift q (j.1 + 1) = finShift q (j₁.1 + 1)),
          arcVertexIncl P q (n - r) j₁ (cast (congrArg G h) g) =
          arcVertexIncl P q (n - r) j g := by
        intro j₁ hjEq h; subst hjEq; rfl
      exact hcongr ⟨dist (finShift q (j.1 + 1)) - r - 1, by omega⟩ (by ext; dsimp only; omega)
        (by dsimp only; rw [hd, show r + (j.1 + 1) - r - 1 = j.1 by omega])
    · have hjEq : j.1 = n - r - 1 := by omega
      have hfq : finShift q (j.1 + 1) = p := by
        rw [finShift_finShift, show r + (j.1 + 1) = n by omega, finShift_self]
      have hd : dist (finShift q (j.1 + 1)) = 0 := by
        rw [hfq]
        simpa [finShift_zero] using hdist_finShift 0 (by omega)
      dsimp only [polyGenToAmalg]
      have h1 : ¬ (0 < dist (finShift q (j.1 + 1)) ∧ dist (finShift q (j.1 + 1)) ≤ r) := by
        rw [hd]; omega
      have h2 : ¬ (r < dist (finShift q (j.1 + 1))) := by rw [hd]; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      have hcongr : ∀ (j₁ : Fin (n - r)) (hjEq : j₁ = j)
          (h : finShift q (j.1 + 1) = finShift q (j₁.1 + 1)),
          arcVertexIncl P q (n - r) j₁ (cast (congrArg G h) g) =
          arcVertexIncl P q (n - r) j g := by
        intro j₁ hjEq h; subst hjEq; rfl
      exact hcongr ⟨n - r - 1, by omega⟩ (by ext; dsimp only; omega) (by dsimp only; rw [hjEq])
  have hrelPoly : ∀ w ∈ polygonRels P, FreeGroup.lift polyGenToAmalg w = 1 := by
    rintro w (⟨i, g₁, g₂, rfl⟩ | ⟨i, e, rfl⟩)
    · simp only [map_mul, map_inv, fgLift_of, polyGenToAmalg]
      split_ifs with h1 h2
      · rw [cast_mul_group (by rw [show dist i - 1 + 1 = dist i by omega, hshift_dist]),
          map_mul, map_mul, mul_inv_cancel]
      · rw [cast_mul_group (by rw [finShift_finShift, show r + (dist i - r - 1 + 1) = dist i by omega, hshift_dist]),
          map_mul, map_mul, mul_inv_cancel]
      · rw [cast_mul_group (by
            have h0 : dist i = 0 := by omega
            rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self,
              ← hshift_dist i, h0, finShift_zero]),
          map_mul, map_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of]
      rw [mul_inv_eq_one]
      have hdi := hdist_lt i
      by_cases h0 : dist i = 0
      · -- Cut edge p!
        have hip : i = p := by rw [← hshift_dist i, h0, finShift_zero]
        have hcutp : ∀ (i0 : Fin n) (hi0 : i0 = p) (e0 : E i0),
            polyGenToAmalg ⟨i0, P.α i0 e0⟩ = polyGenToAmalg ⟨finNext i0, P.β i0 e0⟩ := by
          intro i0 hi0 e0
          subst i0
          have hL_side : polyGenToAmalg ⟨p, P.α p e0⟩ =
              amalgInclB ιL ιR (ιR (PresentedGroup.of (.inl e0))) := by
            rw [hιR_inl]
            have h1 := hpolyGen_right ⟨n - r - 1, by omega⟩
              (cast (congrArg G (by
                rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self])) (P.α p e0))
            have hsub : ∀ (i' : Fin n) (hi' : p = i'),
                polyGenToAmalg ⟨i', cast (congrArg G hi') (P.α p e0)⟩ = polyGenToAmalg ⟨p, P.α p e0⟩ := by
              intro i' hi'; subst hi'; rfl
            rw [← hsub (finShift q (n - r - 1 + 1)) (by
              rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self])]
            exact h1
          have hR_side : polyGenToAmalg ⟨finNext p, P.β p e0⟩ =
              amalgInclA ιL ιR (ιL (PresentedGroup.of (.inl e0))) := by
            rw [hιL_inl]
            exact hpolyGen_left ⟨0, by omega⟩ (P.β p e0)
          rw [hL_side, hR_side]
          exact (amalgIncl_comm ιL ιR (PresentedGroup.of (.inl e0))).symm
        exact hcutp i hip e
      · by_cases hlt : dist i < r
        · -- Internal left edge
          have hiEq : i = finShift p ((dist i - 1) + 1) := by
            rw [show dist i - 1 + 1 = dist i by omega, hshift_dist]
          have hnext : finNext i = finShift p ((dist i) + 1) := by
            rw [← finNext_finShift, hshift_dist]
          have hsub : ∀ (i₁ : Fin n) (hi₁ : i₁ = finShift p ((dist i - 1) + 1)) (e0 : E i₁),
              polyGenToAmalg ⟨i₁, P.α i₁ e0⟩ = polyGenToAmalg ⟨finNext i₁, P.β i₁ e0⟩ := by
            intro i₁ hi₁ e0
            subst hi₁
            rw [hpolyGen_left ⟨dist i - 1, by omega⟩ (P.α _ e0)]
            have hcast : ∀ (k : Fin n) (hk : finNext (finShift p (dist i - 1 + 1)) = k),
                polyGenToAmalg ⟨finNext (finShift p (dist i - 1 + 1)), P.β _ e0⟩ =
                polyGenToAmalg ⟨k, cast (congrArg G hk) (P.β _ e0)⟩ := by
              intro k hk; subst hk; rfl
            rw [hcast (finShift p (dist i - 1 + 1 + 1)) (finNext_finShift p (dist i - 1 + 1))]
            rw [hpolyGen_left ⟨dist i - 1 + 1, by omega⟩]
            congr 1
            exact arcEdge_comm P p r ⟨dist i - 1, by omega⟩ (show dist i - 1 + 1 < r by omega) e0
          exact hsub i hiEq e
        · by_cases heqr : dist i = r
          · -- Cut edge q!
            have hiq : i = q := by rw [← hshift_dist i, heqr]
            subst hiq
            have hL_side : polyGenToAmalg ⟨q, P.α q e⟩ =
                amalgInclA ιL ιR (ιL (PresentedGroup.of (.inr e))) := by
              rw [hιL_inr]
              have h1 := hpolyGen_left ⟨r - 1, by omega⟩
                (cast (congrArg G (by rw [show r - 1 + 1 = r by omega])) (P.α q e))
              have hsub : ∀ (i' : Fin n) (hi' : q = i'),
                  polyGenToAmalg ⟨i', cast (congrArg G hi') (P.α q e)⟩ = polyGenToAmalg ⟨q, P.α q e⟩ := by
                intro i' hi'; subst hi'; rfl
              rw [← hsub (finShift p (r - 1 + 1)) (by rw [show r - 1 + 1 = r by omega])]
              exact h1
            have hR_side : polyGenToAmalg ⟨finNext q, P.β q e⟩ =
                amalgInclB ιL ιR (ιR (PresentedGroup.of (.inr e))) := by
              rw [hιR_inr]
              exact hpolyGen_right ⟨0, by omega⟩ (P.β q e)
            rw [hL_side, hR_side]
            exact amalgIncl_comm ιL ιR (PresentedGroup.of (.inr e))
          · -- Internal right edge: r < dist i < n
            have hgt : r < dist i := by omega
            have hiEq : i = finShift q ((dist i - r - 1) + 1) := by
              rw [finShift_finShift, show r + (dist i - r - 1 + 1) = dist i by omega, hshift_dist]
            have hsub : ∀ (i₁ : Fin n) (hi₁ : i₁ = finShift q ((dist i - r - 1) + 1)) (e0 : E i₁),
                polyGenToAmalg ⟨i₁, P.α i₁ e0⟩ = polyGenToAmalg ⟨finNext i₁, P.β i₁ e0⟩ := by
              intro i₁ hi₁ e0
              subst hi₁
              rw [hpolyGen_right ⟨dist i - r - 1, by omega⟩ (P.α _ e0)]
              have hcast : ∀ (k : Fin n) (hk : finNext (finShift q (dist i - r - 1 + 1)) = k),
                  polyGenToAmalg ⟨finNext (finShift q (dist i - r - 1 + 1)), P.β _ e0⟩ =
                  polyGenToAmalg ⟨k, cast (congrArg G hk) (P.β _ e0)⟩ := by
                intro k hk; subst hk; rfl
              rw [hcast (finShift q (dist i - r - 1 + 1 + 1)) (finNext_finShift q (dist i - r - 1 + 1))]
              rw [hpolyGen_right ⟨dist i - r - 1 + 1, by omega⟩]
              congr 1
              exact arcEdge_comm P q (n - r) ⟨dist i - r - 1, by omega⟩ (show dist i - r - 1 + 1 < n - r by omega) e0
            exact hsub i hiEq e
  let toAmalg : PolygonFundGroup P →* AmalgProd L R C ιL ιR :=
    PresentedGroup.toGroup hrelPoly
  have hto_L : ∀ x : L, toAmalg (toPolyL x) = amalgInclA ιL ιR x :=
    presentedGroup_hom_ext (f := toAmalg.comp toPolyL) (g := amalgInclA ιL ιR) fun y => by
      rcases y with ⟨j, g⟩
      change toAmalg (toPolyL (PresentedGroup.of ⟨j, g⟩)) = _
      dsimp only [toPolyL]
      rw [PresentedGroup.toGroup.of]
      change toAmalg (PresentedGroup.of ⟨finShift p (j.1 + 1), g⟩) = _
      rw [PresentedGroup.toGroup.of]
      exact hpolyGen_left j g
  have hto_R : ∀ y : R, toAmalg (toPolyR y) = amalgInclB ιL ιR y :=
    presentedGroup_hom_ext (f := toAmalg.comp toPolyR) (g := amalgInclB ιL ιR) fun y => by
      rcases y with ⟨j, g⟩
      change toAmalg (toPolyR (PresentedGroup.of ⟨j, g⟩)) = _
      dsimp only [toPolyR]
      rw [PresentedGroup.toGroup.of]
      change toAmalg (PresentedGroup.of ⟨finShift q (j.1 + 1), g⟩) = _
      rw [PresentedGroup.toGroup.of]
      exact hpolyGen_right j g
  have hleft_inv : Function.LeftInverse fromAmalg toAmalg :=
    presentedGroup_hom_ext (f := fromAmalg.comp toAmalg) (g := MonoidHom.id _) fun x => by
      rcases x with ⟨i, g⟩
      change fromAmalg (toAmalg (PresentedGroup.of ⟨i, g⟩)) = PresentedGroup.of ⟨i, g⟩
      rw [PresentedGroup.toGroup.of]
      dsimp only [polyGenToAmalg]
      split_ifs with h1 h2
      · change fromAmalg (PresentedGroup.of (.inl _)) = _
        rw [amalgLift_inl]
        change toPolyL (PresentedGroup.of (⟨⟨dist i - 1, by omega⟩, _⟩ : Σ j : Fin r, G (finShift p (j.1 + 1)))) = _
        dsimp only [toPolyL]
        rw [PresentedGroup.toGroup.of]
        dsimp only
        have hsub : ∀ (i' : Fin n) (hi' : i = i'),
            polyVertexIncl P i' (cast (congrArg G hi') g) = PresentedGroup.of ⟨i, g⟩ := by
          intro i' hi'; subst hi'; rfl
        exact hsub _ (by rw [show dist i - 1 + 1 = dist i by omega, hshift_dist])
      · change fromAmalg (PresentedGroup.of (.inr _)) = _
        rw [amalgLift_inr]
        have hdi := hdist_lt i
        change toPolyR (PresentedGroup.of (⟨⟨dist i - r - 1, by omega⟩, _⟩ : Σ j : Fin (n - r), G (finShift q (j.1 + 1)))) = _
        dsimp only [toPolyR]
        rw [PresentedGroup.toGroup.of]
        dsimp only
        have hsub : ∀ (i' : Fin n) (hi' : i = i'),
            polyVertexIncl P i' (cast (congrArg G hi') g) = PresentedGroup.of ⟨i, g⟩ := by
          intro i' hi'; subst hi'; rfl
        exact hsub _ (by rw [finShift_finShift, show r + (dist i - r - 1 + 1) = dist i by omega, hshift_dist])
      · change fromAmalg (PresentedGroup.of (.inr _)) = _
        rw [amalgLift_inr]
        change toPolyR (PresentedGroup.of (⟨⟨n - r - 1, by omega⟩, _⟩ : Σ j : Fin (n - r), G (finShift q (j.1 + 1)))) = _
        dsimp only [toPolyR]
        rw [PresentedGroup.toGroup.of]
        dsimp only
        have hsub : ∀ (i' : Fin n) (hi' : i = i'),
            polyVertexIncl P i' (cast (congrArg G hi') g) = PresentedGroup.of ⟨i, g⟩ := by
          intro i' hi'; subst hi'; rfl
        exact hsub _ (by
          have h0 : dist i = 0 := by omega
          rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self,
            ← hshift_dist i, h0, finShift_zero])
  have hright_inv : Function.RightInverse fromAmalg toAmalg :=
    presentedGroup_hom_ext (f := toAmalg.comp fromAmalg) (g := MonoidHom.id _) fun x => by
      cases x with
      | inl u =>
        change toAmalg (fromAmalg (PresentedGroup.of (.inl u))) = PresentedGroup.of (.inl u)
        rw [amalgLift_inl]
        exact hto_L u
      | inr v =>
        change toAmalg (fromAmalg (PresentedGroup.of (.inr v))) = PresentedGroup.of (.inr v)
        rw [amalgLift_inr]
        exact hto_R v
  let e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR :=
    { toFun := toAmalg
      invFun := fromAmalg
      left_inv := hleft_inv
      right_inv := hright_inv
      map_mul' := toAmalg.map_mul }
  rcases part1_amalg_props ιL ιR hιL_inj hιR_inj with ⟨ιA, ιB, hιA, hιB, hιA_inj, hιB_inj, _, _⟩
  have htoPolyL_inj : Function.Injective toPolyL := by
    intro x₁ x₂ heq
    have h := congrArg e heq
    change toAmalg (toPolyL x₁) = toAmalg (toPolyL x₂) at h
    rw [hto_L, hto_L] at h
    exact hιA_inj (by rw [hιA, hιA]; exact h)
  have htoPolyR_inj : Function.Injective toPolyR := by
    intro y₁ y₂ heq
    have h := congrArg e heq
    change toAmalg (toPolyR y₁) = toAmalg (toPolyR y₂) at h
    rw [hto_R, hto_R] at h
    exact hιB_inj (by rw [hιB, hιB]; exact h)
  have hvert_inj : ∀ i : Fin n,
      Function.Injective (fun g : G i => PresentedGroup.of (rels := polygonRels P) ⟨i, g⟩) := by
    intro i g₁ g₂ heq
    have h := congrArg toAmalg heq
    rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at h
    dsimp only [polyGenToAmalg] at h
    split_ifs at h with h1 h2
    · change PresentedGroup.of (Sum.inl _) = PresentedGroup.of (Sum.inl _) at h
      rw [← hιA, ← hιA] at h
      exact cast_inj_group (by dsimp only; rw [show dist i - 1 + 1 = dist i by omega, hshift_dist])
        (arcVertexIncl_injective P p r _ (hιA_inj h))
    · change PresentedGroup.of (Sum.inr _) = PresentedGroup.of (Sum.inr _) at h
      rw [← hιB, ← hιB] at h
      exact cast_inj_group (by dsimp only; rw [finShift_finShift, show r + (dist i - r - 1 + 1) = dist i by omega, hshift_dist])
        (arcVertexIncl_injective P q (n - r) _ (hιB_inj h))
    · change PresentedGroup.of (Sum.inr _) = PresentedGroup.of (Sum.inr _) at h
      rw [← hιB, ← hιB] at h
      exact cast_inj_group (by
          have h0 : dist i = 0 := by omega
          dsimp only
          rw [finShift_finShift, show r + (n - r - 1 + 1) = n by omega, finShift_self,
            ← hshift_dist i, h0, finShift_zero])
        (arcVertexIncl_injective P q (n - r) _ (hιB_inj h))
  exact ⟨ιL, ιR, toPolyL, toPolyR, e, hιL_inl, hιL_inr, hιR_inl, hιR_inr,
    hιL_inj, hιR_inj, htoPolyL_inj, htoPolyR_inj, hto_L, hto_R, hvert_inj⟩

end Polygon

/-! ### Section 5: Sharpness of the >= 2-Vertices-per-Side Condition (r = 1) -/

private lemma part3_sharpness :
    ∃ (G₀ EL ER F : Type) (_ : Group G₀) (_ : Group EL) (_ : Group ER) (_ : Group F)
      (γL : F →* EL) (γR : F →* ER) (βL : EL →* G₀) (αR : ER →* G₀)
      (ψ : AmalgProd EL ER F γL γR →* G₀),
      Function.Injective γL ∧ Function.Injective γR ∧
      Function.Injective βL ∧ Function.Injective αR ∧
      (∀ x : F, βL (γL x) = αR (γR x)) ∧
      (∀ (a : EL) (b : ER), βL a = αR b → ∃ x : F, γL x = a ∧ γR x = b) ∧
      (∀ a : EL, ψ (PresentedGroup.of (.inl a)) = βL a) ∧
      (∀ b : ER, ψ (PresentedGroup.of (.inr b)) = αR b) ∧
      ¬ Function.Injective ψ := by
  let S2 := Equiv.Perm (Fin 2)
  let γL : PUnit →* S2 := 1
  let γR : PUnit →* S2 := 1
  let βL : S2 →* S2 × S2 := MonoidHom.inl S2 S2
  let αR : S2 →* S2 × S2 := MonoidHom.inr S2 S2
  have hγL : Function.Injective γL := fun _ _ _ => Subsingleton.elim _ _
  have hγR : Function.Injective γR := fun _ _ _ => Subsingleton.elim _ _
  have hβL : Function.Injective βL := fun _ _ h => congrArg Prod.fst h
  have hαR : Function.Injective αR := fun _ _ h => congrArg Prod.snd h
  have hcomm : ∀ x : PUnit, βL (γL x) = αR (γR x) := fun _ => by simp [γL, γR]
  let ψ : AmalgProd S2 S2 PUnit γL γR →* S2 × S2 := amalgLift γL γR βL αR hcomm
  refine ⟨S2 × S2, S2, S2, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
    γL, γR, βL, αR, ψ, hγL, hγR, hβL, hαR, hcomm, ?_,
    fun a => amalgLift_inl _ _ _ _ _ a, fun b => amalgLift_inr _ _ _ _ _ b, ?_⟩
  · intro a b hab
    exact ⟨PUnit.unit, (congrArg Prod.fst hab).symm, congrArg Prod.snd hab⟩
  · intro hinj
    rcases part1_amalg_props γL γR hγL hγR with ⟨_, _, _, _, _, _, _, hneAlt⟩
    let s : S2 := Equiv.swap 0 1
    have hs1 : s ≠ 1 := by
      intro h
      have h0 : s 0 = (1 : S2) 0 := congrArg (fun f : S2 => f 0) h
      have hsw : s 0 = 1 := rfl
      rw [hsw] at h0
      exact Fin.zero_ne_one h0.symm
    have hs2 : s * s = 1 := Equiv.swap_mul_self 0 1
    let w : List (S2 ⊕ S2) := [.inl s, .inr s, .inl s, .inr s]
    have halt : IsAlternating γL γR w := by
      have hne : ∀ c : PUnit, (1 : S2) ≠ s := fun _ h => hs1 h.symm
      exact ⟨hne, hne, hne, hne⟩
    have hw_ne : evalAmalgWord γL γR w ≠ 1 := hneAlt w (List.cons_ne_nil _ _) halt
    have hψw : ψ (evalAmalgWord γL γR w) = 1 := by
      simp only [w, evalAmalgWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, map_mul]
      rw [amalgLift_inl, amalgLift_inr]
      ext <;> simp [βL, αR, hs2]
    exact hw_ne (hinj (hψw.trans (map_one ψ).symm))

end OMA.S_mo_283655_Proof

open OMA.S_mo_283655 OMA.S_mo_283655_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_283655.main :=
  ⟨fun _ _ _ _ _ _ fA fB hfA hfB => part1_amalg_props fA fB hfA hfB,
   fun _ _ _ _ _ _ _ P p r hn hr1 hr2 => part2_polygon_splitting P p r hn hr1 hr2,
   part3_sharpness⟩
