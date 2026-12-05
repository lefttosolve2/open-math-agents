import OMAStatements.S_mo_33656
import Mathlib

-- Problem: Does the category of pro-pointed sets have a generator?
-- Upstream: formal-conjectures statements/mo-33656.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  classical
  rintro ⟨I, _, _, _, G, ptG, trG, _, _, _, hgen⟩
  let B0 : Type := ℕ × (Unit ⊕ Sigma G)
  let Alpha : Type := B0 → Prop
  let J : Type := B0 → Alpha
  let leJ : J → J → Prop := fun j1 j2 => ∀ b : B0, ∃ b' : B0, j2 b' = j1 b
  let instPreJ : Preorder J :=
    { le := leJ
      lt := fun j1 j2 => leJ j1 j2 ∧ ¬ leJ j2 j1
      le_refl := fun j b => ⟨b, rfl⟩
      le_trans := fun _ _ _ h12 h23 b =>
        let ⟨b1, hb1⟩ := h12 b
        let ⟨b2, hb2⟩ := h23 b1
        ⟨b2, hb2.trans hb1⟩
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  have hJ_nonempty : Nonempty J := ⟨fun _ _ => False⟩
  have hJ_dir : ∀ j1 j2 : J, ∃ j3 : J, @LE.le J instPreJ.toLE j1 j3 ∧ @LE.le J instPreJ.toLE j2 j3 := by
    intro j1 j2
    refine ⟨fun p => if p.1 % 2 = 0 then j1 (p.1 / 2, p.2) else j2 (p.1 / 2, p.2), ?_, ?_⟩
    · intro ⟨n, u⟩
      refine ⟨(2 * n, u), ?_⟩
      simp
    · intro ⟨n, u⟩
      refine ⟨(2 * n + 1, u), ?_⟩
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [hdiv]
  let X : J → Type := fun j => Option { a : Alpha // ∀ b : B0, j b ≠ a }
  let ptX : ∀ j, X j := fun _ => none
  let trX : ∀ {j1 j2 : J}, @LE.le J instPreJ.toLE j1 j2 → X j2 → X j1 :=
    fun h o => match o with
      | none => none
      | some ⟨a, ha⟩ => some ⟨a, fun b hb =>
          let ⟨b', hb'⟩ := h b
          ha b' (hb'.trans hb)⟩
  have htrX_refl : ∀ j x, trX (@le_refl J instPreJ j) x = x := by
    intro j x
    cases x with
    | none => rfl
    | some p => rfl
  have htrX_trans : ∀ {j1 j2 j3} (h1 : @LE.le J instPreJ.toLE j1 j2)
      (h2 : @LE.le J instPreJ.toLE j2 j3) x,
      trX h1 (trX h2 x) = trX (@le_trans J instPreJ _ _ _ h1 h2) x := by
    intro j1 j2 j3 h1 h2 x
    cases x with
    | none => rfl
    | some p => rfl
  have htrX_pt : ∀ {j1 j2} (h : @LE.le J instPreJ.toLE j1 j2), trX h (ptX j2) = ptX j1 := by
    intro j1 j2 h
    rfl
  have hX_nonzero : ∃ j : J, ∀ j' (h : @LE.le J instPreJ.toLE j j'), ∃ x : X j', trX h x ≠ ptX j := by
    refine ⟨fun _ _ => False, ?_⟩
    intro j' h
    let diag : Alpha := fun b => ¬ j' b b
    have hdiag : ∀ b : B0, j' b ≠ diag := by
      intro b hEq
      have hiff : j' b b ↔ ¬ j' b b := by
        simpa only [diag] using iff_of_eq (congrFun hEq b)
      exact iff_not_self hiff
    refine ⟨some ⟨diag, hdiag⟩, ?_⟩
    intro hcontra
    dsimp only [trX, ptX] at hcontra
    cases hcontra
  obtain ⟨idx, f, _, hcompat, ⟨j0, hnonz⟩⟩ :=
    hgen J instPreJ hJ_nonempty hJ_dir X ptX trX htrX_refl htrX_trans htrX_pt hX_nonzero
  let extract : X j0 → Alpha := fun o =>
    match o with
    | none => fun _ => False
    | some ⟨a, _⟩ => a
  let jKill : J := fun p =>
    match p.2 with
    | Sum.inl _ => fun _ => False
    | Sum.inr ⟨i, z⟩ => if h : i = idx j0 then extract (f j0 (h ▸ z)) else fun _ => False
  obtain ⟨j1, hj0, hjk⟩ := hJ_dir j0 jKill
  obtain ⟨i, hi0, hi1, hcomm⟩ := hcompat hj0
  obtain ⟨z, hz⟩ := hnonz i hi0
  have heq := hcomm z
  cases hf1 : f j1 (trG hi1 z) with
  | none =>
    rw [hf1] at heq
    exact hz heq.symm
  | some p =>
    rcases p with ⟨a, ha1⟩
    rw [hf1] at heq
    have hex : extract (f j0 (trG hi0 z)) = a := by
      rw [← heq]
    have hjk_val : jKill (0, Sum.inr ⟨idx j0, trG hi0 z⟩) = a := by
      simp only [jKill, ↓reduceDIte, hex]
    obtain ⟨b', hb'⟩ := hjk (0, Sum.inr ⟨idx j0, trG hi0 z⟩)
    exact ha1 b' (hb'.trans hjk_val)
