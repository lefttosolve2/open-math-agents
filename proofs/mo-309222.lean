import OMAStatements.S_mo_309222

open OMA.S_mo_309222

universe u

private def probe {X : Type u} (q : Set (Set X)) (x : X) (t : Set X) : Set (Set X) :=
  {s | x ∈ s ∨ s ∩ t ∈ q}

-- Each stage uses the current set to build the next set of accepted points.
private def stages {X : Type u} (v : OddPow 1 X) (q : EvenPow 1 X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => {x | probe q x (stages v q n) ∈ v}

private lemma stages_preimage {X Y : Type u} (f : X → Y) (v : OddPow 1 Y)
    (q : EvenPow 1 X) (n : ℕ) :
    stages (oddMap f 1 v) q n = f ⁻¹' stages v (evenMap f 1 q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change evenMap f 1 (probe q x (stages (oddMap f 1 v) q n)) ∈ v ↔
      probe (evenMap f 1 q) (f x) (stages v (evenMap f 1 q) n) ∈ v
    rw [ih]
    rfl

private def iteration (n : ℕ) : OddHom.{u} 1 1 :=
  ⟨fun _ v => {q | stages v q n ∈ q}, by
    intro X Y f v
    ext q
    change stages (oddMap f 1 v) q n ∈ q ↔
      stages v (evenMap f 1 q) n ∈ evenMap f 1 q
    rw [stages_preimage]
    rfl⟩

private def cutoff (n : ℕ) : Set (ULift.{u} ℕ) := {x | x.down < n}

private def test (target : ℕ) : Set (Set (ULift.{u} ℕ)) :=
  {s | s.Nonempty ∧ (s.Subsingleton ∨ ULift.up target ∈ s)}

private def initialSegments : OddPow 1 (ULift.{u} ℕ) :=
  {q | ∃ m : ℕ, ∀ y : ULift.{u} ℕ, ({y} : Set _) ∈ q ↔ y.down < m}

private lemma test_single_inter (target : ℕ) (y : ULift.{u} ℕ) (s : Set (ULift.{u} ℕ)) :
    ({y} ∩ s) ∈ test target ↔ y ∈ s := by
  constructor
  · rintro ⟨⟨z, hz, hs⟩, _⟩
    simpa [Set.mem_singleton_iff.mp hz] using hs
  · intro hy
    refine ⟨⟨y, by simp, hy⟩, Or.inl ?_⟩
    exact (Set.subsingleton_singleton (a := y)).anti Set.inter_subset_left

private lemma stages_initialSegments (target n : ℕ) :
    stages initialSegments.{u} (test target) n = cutoff n := by
  induction n with
  | zero => ext x; simp [stages, cutoff]
  | succ n ih =>
    ext x
    -- Evaluate a probe on singletons to read the set obtained by inserting x.
    have hp (y : ULift.{u} ℕ) :
        ({y} : Set _) ∈ probe (test target) x (stages initialSegments (test target) n) ↔
          x = y ∨ y.down < n := by
      change (x ∈ ({y} : Set _) ∨ ({y} ∩ stages initialSegments (test target) n) ∈
        test target) ↔ _
      rw [test_single_inter, ih]
      rfl
    change (∃ m : ℕ, ∀ y : ULift.{u} ℕ,
      ({y} : Set _) ∈ probe (test target) x (stages initialSegments (test target) n) ↔
        y.down < m) ↔ x.down < n + 1
    simp only [hp]
    constructor
    · rintro ⟨m, hm⟩
      have hx := (hm x).mp (Or.inl rfl)
      by_contra! hn
      have hl : (ULift.up n : ULift.{u} ℕ).down < m := by simpa using (show n < m by omega)
      rcases (hm (ULift.up n)).mpr hl with h | h
      · have hh := congrArg ULift.down h
        change x.down = n at hh
        omega
      · exact (Nat.lt_irrefl n h).elim
    · intro hx
      by_cases hn : x.down < n
      · refine ⟨n, fun y => ?_⟩
        exact ⟨fun h => h.elim (fun e => e ▸ hn) id, Or.inr⟩
      · refine ⟨n + 1, fun y => ?_⟩
        constructor
        · rintro (rfl | hy) <;> omega
        · intro hy
          by_cases h : y.down < n
          · exact Or.inr h
          · exact Or.inl (ULift.ext _ _ (by omega))

private lemma test_cutoff (target n : ℕ) (hn : 2 ≤ n) :
    cutoff.{u} n ∈ test target ↔ target < n := by
  constructor
  · rintro ⟨_, h | h⟩
    · have h₀ : (ULift.up 0 : ULift.{u} ℕ) ∈ cutoff n := by change 0 < n; omega
      have h₁ : (ULift.up 1 : ULift.{u} ℕ) ∈ cutoff n := by change 1 < n; omega
      have hh : (0 : ℕ) = 1 := congrArg ULift.down (h h₀ h₁)
      omega
    · exact h
  · intro ht
    exact ⟨⟨ULift.up target, ht⟩, Or.inr ht⟩

private lemma distinguish (m n : ℕ) (hmn : m < n) :
    (iteration.{u} (m + 2)) ≠ iteration.{u} (n + 2) := by
  intro h
  have he := congrArg (fun t : OddHom.{u} 1 1 =>
    test (m + 2) ∈ t.val (ULift.{u} ℕ) initialSegments) h
  change (stages initialSegments.{u} (test (m + 2)) (m + 2) ∈ test (m + 2)) =
    (stages initialSegments.{u} (test (m + 2)) (n + 2) ∈ test (m + 2)) at he
  rw [stages_initialSegments, stages_initialSegments, test_cutoff _ _ (by omega),
    test_cutoff _ _ (by omega)] at he
  exact (Nat.lt_irrefl (m + 2)) (he.mpr (by omega))

private lemma infiniteOddHom : ¬ Finite (OddHom.{u} 1 1) := by
  intro h
  have inj : Function.Injective (fun n => iteration.{u} (n + 2)) := by
    intro m n he
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact (distinguish.{u} m n hlt he).elim
    · rfl
    · exact (distinguish.{u} n m hgt he.symm).elim
  let : Finite ℕ := Finite.of_injective _ inj
  exact not_finite ℕ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309222.main) := by
  intro h
  exact infiniteOddHom (h 1 1).2
