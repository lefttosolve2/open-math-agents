import OMAStatements.S_mo_421707


open scoped BigOperators

namespace OMA.S_mo_421707

variable {C : Type} {arity : C → ℕ}

noncomputable def vars : Formula C arity ℕ → Finset ℕ :=
  Formula.rec (motive := fun _ => Finset ℕ) (fun x => {x})
    (fun _ _ children => Finset.univ.biUnion children)

noncomputable def renameVars (σ : Equiv.Perm ℕ) (φ : Formula C arity ℕ) : Formula C arity ℕ :=
  φ.subst (fun x => .var (σ x))

theorem vars_card_le_size (φ : Formula C arity ℕ) : (vars φ).card ≤ φ.size := by
  induction φ with
  | var x => simp [vars, Formula.size]
  | app op args ih =>
    change (Finset.univ.biUnion fun i => vars (args i)).card ≤ 1 + ∑ i, (args i).size
    calc
      _ ≤ ∑ i, (vars (args i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i, (args i).size := Finset.sum_le_sum (fun i _ => ih i)
      _ ≤ _ := Nat.le_add_left _ _

theorem vars_rename (σ : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    vars (renameVars σ φ) = (vars φ).map σ.toEmbedding := by
  induction φ with
  | var x => simp [vars, renameVars, Formula.subst]
  | app op args ih =>
    ext x
    change x ∈ (Finset.univ.biUnion fun i => vars (renameVars σ (args i))) ↔
      x ∈ (Finset.univ.biUnion fun i => vars (args i)).map σ.toEmbedding
    simp only [ih, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i, y, hy, heq⟩
      exact ⟨y, ⟨i, hy⟩, heq⟩
    · rintro ⟨y, ⟨i, hy⟩, heq⟩
      exact ⟨i, y, hy, heq⟩

theorem size_rename (σ : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    (renameVars σ φ).size = φ.size := by
  induction φ with
  | var x => rfl
  | app op args ih =>
    change 1 + ∑ i, (renameVars σ (args i)).size = 1 + ∑ i, (args i).size
    simp only [ih]

theorem rename_comp (σ τ : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    renameVars τ (renameVars σ φ) = renameVars (σ.trans τ) φ := by
  induction φ with
  | var x => rfl
  | app op args ih =>
    change Formula.app op (fun i => renameVars τ (renameVars σ (args i))) =
      Formula.app op (fun i => renameVars (σ.trans τ) (args i))
    simp only [ih]

theorem orbit_rename (σ : Equiv.Perm ℕ) (φ : Formula C arity ℕ) :
    renamingOrbit (renameVars σ φ) = renamingOrbit φ := by
  ext ψ
  change (∃ τ : Equiv.Perm ℕ, renameVars τ (renameVars σ φ) = ψ) ↔
    (∃ τ : Equiv.Perm ℕ, renameVars τ φ = ψ)
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨σ.trans τ, (rename_comp σ τ φ).symm⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨σ.symm.trans τ, ?_⟩
    have hcomp : σ.trans (σ.symm.trans τ) = τ := by
      ext x
      change τ (σ.symm (σ x)) = τ x
      rw [σ.symm_apply_apply]
    rw [rename_comp, hcomp]

theorem finite_small [Finite C] (bound : ℕ) (m : ℕ) :
    {φ : Formula C arity ℕ | φ.size ≤ m ∧ ∀ x ∈ vars φ, x < bound}.Finite := by
  induction m with
  | zero =>
    refine (Set.finite_empty : (∅ : Set (Formula C arity ℕ)).Finite).subset ?_
    intro φ hφ
    have hs := hφ.1
    cases φ with
    | var x =>
      change 1 ≤ 0 at hs
      omega
    | app op args =>
      change 1 + ∑ i, (args i).size ≤ 0 at hs
      omega
  | succ m ih =>
    let small : Set (Formula C arity ℕ) :=
      {φ | φ.size ≤ m ∧ ∀ x ∈ vars φ, x < bound}
    have : Finite small := ih
    let leaf : Fin bound → Formula C arity ℕ := fun x => .var x.val
    let node : (Σ op : C, Fin (arity op) → small) → Formula C arity ℕ :=
      fun z => .app z.1 (fun i => (z.2 i).val)
    refine ((Set.finite_range leaf).union (Set.finite_range node)).subset ?_
    intro φ hφ
    rcases hφ with ⟨hsize, hvars⟩
    cases φ with
    | var x =>
      have hx : x < bound := hvars x (by simp [vars])
      exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    | app op args =>
      change 1 + ∑ j, (args j).size ≤ m + 1 at hsize
      have hchild (i : Fin (arity op)) : args i ∈ small := by
        refine ⟨?_, ?_⟩
        · have hlo : (args i).size ≤ ∑ j : Fin (arity op), (args j).size :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (args j).size) (Finset.mem_univ i)
          omega
        · intro x hx
          apply hvars x
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      exact Or.inr ⟨⟨op, fun i => ⟨args i, hchild i⟩⟩, rfl⟩

theorem finite_orbits [Finite C] (P : Formula C arity ℕ → Prop) (n : ℕ) :
    (renamingOrbit '' {φ | φ.size = n ∧ P φ}).Finite := by
  classical
  refine ((finite_small (arity := arity) n n).image renamingOrbit).subset ?_
  rintro _ ⟨φ, ⟨hsize, _⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (vars φ)
    (Finset.range (vars φ).card) (by simp)
  refine ⟨renameVars σ φ, ⟨?_, ?_⟩, orbit_rename σ φ⟩
  · rw [size_rename, hsize]
  · intro x hx
    rw [vars_rename, hσ] at hx
    exact (Finset.mem_range.mp hx).trans_le (hsize ▸ vars_card_le_size φ)

end OMA.S_mo_421707

open OMA.S_mo_421707
open Filter

private abbrev BinaryFormula (V : Type) := Formula Bool (fun _ => 2) V

private def binarySem : (op : Bool) → (Fin ((fun _ : Bool => 2) op) → Bool) → Bool
  | false, vals => !(vals 0 && vals 1)
  | true, _ => true

private theorem binarySem_injective :
    Function.Injective (fun op => (⟨2, binarySem op⟩ : Σ n : ℕ, (Fin n → Bool) → Bool)) := by
  intro b c h
  let evalAllTrue : (Σ n : ℕ, (Fin n → Bool) → Bool) → Bool := fun p => p.2 (fun _ => true)
  have he := congrArg evalAllTrue h
  cases b <;> cases c <;> simp [evalAllTrue, binarySem] at he ⊢

private def flipRoot (φ : BinaryFormula ℕ) : BinaryFormula ℕ :=
  match φ with
  | .var x => .var x
  | .app b args => .app (!b) args

private def constantRoot (φ : BinaryFormula ℕ) : Prop :=
  match φ with
  | .var _ => False
  | .app b _ => b = true

private theorem flipRoot_twice (φ : BinaryFormula ℕ) : flipRoot (flipRoot φ) = φ := by
  cases φ with
  | var x => rfl
  | app b args => cases b <;> rfl

private theorem flipRoot_size (φ : BinaryFormula ℕ) : (flipRoot φ).size = φ.size := by
  cases φ <;> rfl

private theorem flipRoot_rename (φ : BinaryFormula ℕ) (rename : Equiv.Perm ℕ) :
    flipRoot (φ.subst (fun x => Formula.var (rename x))) =
      (flipRoot φ).subst (fun x => Formula.var (rename x)) := by
  cases φ <;> rfl

private theorem constantRoot_rename (φ : BinaryFormula ℕ) (rename : Equiv.Perm ℕ) :
    constantRoot (φ.subst (fun x => Formula.var (rename x))) ↔ constantRoot φ := by
  cases φ <;> rfl

private theorem tautology_of_constantRoot {φ : BinaryFormula ℕ} (h : constantRoot φ) :
    IsTautology binarySem φ := by
  cases φ with
  | var x => cases h
  | app b args =>
    change b = true at h
    subst b
    intro valuation
    rfl

private theorem reducible_of_constantRoot {φ : BinaryFormula ℕ} (hsize : 3 < φ.size)
    (h : constantRoot φ) : ¬ IsIrreducible binarySem φ := by
  cases φ with
  | var x => cases h
  | app b args =>
    change b = true at h
    subst b
    intro hi
    let base : BinaryFormula ℕ := .app true (fun i => .var (i : ℕ))
    refine hi ⟨base, fun x => if x = 0 then args 0 else args 1, ?_, ?_, ?_⟩
    · exact tautology_of_constantRoot rfl
    · change 3 < (Formula.app (arity := fun _ : Bool => 2) true args).size
      exact hsize
    · change Formula.app true (fun i : Fin 2 => if (i : ℕ) = 0 then args 0 else args 1) =
        Formula.app (arity := fun _ : Bool => 2) true args
      congr 1
      funext i
      fin_cases i <;> rfl

private theorem constantRoot_flip_of_irreducible {φ : BinaryFormula ℕ} (hsize : 3 < φ.size)
    (hi : IsIrreducible binarySem φ) : constantRoot (flipRoot φ) := by
  cases φ with
  | var x =>
    change 3 < 1 at hsize
    omega
  | app b args =>
    cases b
    · rfl
    · exact (reducible_of_constantRoot hsize rfl hi).elim

private def flipOrbit (S : Set (BinaryFormula ℕ)) : Set (BinaryFormula ℕ) := flipRoot '' S

private theorem flipOrbit_of (φ : BinaryFormula ℕ) :
    flipOrbit (renamingOrbit φ) = renamingOrbit (flipRoot φ) := by
  ext ψ
  constructor
  · rintro ⟨_, ⟨rename, rfl⟩, rfl⟩
    exact ⟨rename, (flipRoot_rename φ rename).symm⟩
  · rintro ⟨rename, rfl⟩
    exact ⟨φ.subst (fun x => Formula.var (rename x)), ⟨rename, rfl⟩, flipRoot_rename φ rename⟩

private theorem flipOrbit_injective : Function.Injective flipOrbit := by
  have twice (S : Set (BinaryFormula ℕ)) : flipOrbit (flipOrbit S) = S := by
    change flipRoot '' (flipRoot '' S) = S
    rw [Set.image_image]
    simp [Function.comp_def, flipRoot_twice]
  intro A B h
  simpa only [twice] using congrArg flipOrbit h

private abbrev tautologyOrbits (n : ℕ) : Set (Set (BinaryFormula ℕ)) :=
  renamingOrbit '' {φ | φ.size = n ∧ IsTautology binarySem φ}

private abbrev irreducibleOrbits (n : ℕ) : Set (Set (BinaryFormula ℕ)) :=
  renamingOrbit '' {φ | φ.size = n ∧ IsTautology binarySem φ ∧ IsIrreducible binarySem φ}

private theorem twice_irreducible_count_le (n : ℕ) (hn : 3 < n)
    (hfin : (tautologyOrbits n).Finite) :
    2 * (irreducibleOrbits n).ncard ≤ (tautologyOrbits n).ncard := by
  let I := irreducibleOrbits n
  let J := flipOrbit '' I
  let A := tautologyOrbits n
  have hI : I ⊆ A := by
    rintro _ ⟨φ, ⟨hs, ht, _⟩, rfl⟩
    exact ⟨φ, ⟨hs, ht⟩, rfl⟩
  have hJ : J ⊆ A := by
    rintro _ ⟨_, ⟨φ, ⟨hs, _, hi⟩, rfl⟩, rfl⟩
    rw [flipOrbit_of]
    refine ⟨flipRoot φ, ⟨(flipRoot_size φ).trans hs, ?_⟩, rfl⟩
    exact tautology_of_constantRoot (constantRoot_flip_of_irreducible (hs ▸ hn) hi)
  have disjoint : Disjoint I J := by
    rw [Set.disjoint_left]
    rintro _ ⟨φ, ⟨hs, _, hi⟩, rfl⟩ ⟨_, ⟨θ, ⟨hs', _, hi'⟩, rfl⟩, h⟩
    rw [flipOrbit_of] at h
    let ψ := (flipRoot θ).subst (fun x => Formula.var x)
    have hψ : ψ ∈ renamingOrbit (flipRoot θ) := ⟨Equiv.refl ℕ, rfl⟩
    have hc : constantRoot ψ :=
      (constantRoot_rename (flipRoot θ) (Equiv.refl ℕ)).2
        (constantRoot_flip_of_irreducible (hs' ▸ hn) hi')
    have : ψ ∈ renamingOrbit φ := h ▸ hψ
    obtain ⟨rename, eq⟩ := this
    change φ.subst (fun x => Formula.var (rename x)) = ψ at eq
    exact reducible_of_constantRoot (hs ▸ hn)
      ((constantRoot_rename φ rename).1 (eq.symm ▸ hc)) hi
  have hJcard : J.ncard = I.ncard := Set.ncard_image_of_injective I flipOrbit_injective
  calc
    2 * I.ncard = I.ncard + J.ncard := by omega
    _ = (I ∪ J).ncard := (Set.ncard_union_eq disjoint (hfin.subset hI) (hfin.subset hJ)).symm
    _ ≤ A.ncard := Set.ncard_le_ncard (Set.union_subset hI hJ) hfin

private def growingTautology : ℕ → BinaryFormula ℕ
  | 0 => .var 0
  | n + 1 => .app true (fun i => if i = 0 then growingTautology n else .var 0)

private theorem growingTautology_size (n : ℕ) : (growingTautology n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + (∑ i : Fin 2, (if i = 0 then growingTautology n else Formula.var 0).size) =
      2 * (n + 1) + 1
    rw [Fin.sum_univ_two]
    have hone : (1 : Fin 2) ≠ 0 := by decide
    simp [hone, ih]
    change 1 + (2 * n + 1 + 1) = 2 * (n + 1) + 1
    omega

private theorem growingTautology_taut (n : ℕ) :
    IsTautology binarySem (growingTautology (n + 1)) := by
  intro valuation
  rfl

private theorem nandSynthesis {α β : Type*} [DecidableEq α] (seed : α)
    (var : α → β) (nand : β → β → β) (eval : β → (α → Bool) → Bool)
    (evVar : ∀ a v, eval (var a) v = v a)
    (evNand : ∀ t u v, eval (nand t u) v = !(eval t v && eval u v))
    (xs : List α) (f : (α → Bool) → Bool)
    (hf : ∀ v w, (∀ a ∈ xs, v a = w a) → f v = f w) :
    ∃ t, ∀ v, eval t v = f v := by
  induction xs generalizing f with
  | nil =>
      let t := nand (var seed) (nand (var seed) (var seed))
      have ht (v : α → Bool) : eval t v = true := by
        simp only [t, evNand, evVar]
        cases v seed <;> rfl
      have same (v : α → Bool) : f v = f (fun _ => false) :=
        hf _ _ (by simp)
      cases h : f (fun _ => false) with
      | false =>
          refine ⟨nand t t, fun v => ?_⟩
          simp [evNand, ht, same v, h]
      | true =>
          refine ⟨t, fun v => ?_⟩
          simp [ht, same v, h]
  | cons x xs ih =>
      have support (b : Bool) (v w : α → Bool)
          (agree : ∀ a ∈ xs, v a = w a) :
          f (Function.update v x b) = f (Function.update w x b) := by
        apply hf
        intro a ha
        by_cases h : a = x
        · subst a
          simp
        · have mem : a ∈ xs := (List.mem_cons.mp ha).resolve_left h
          simpa only [Function.update_of_ne h] using agree a mem
      obtain ⟨t, et⟩ := ih (fun v => f (Function.update v x true)) (support true)
      obtain ⟨u, eu⟩ := ih (fun v => f (Function.update v x false)) (support false)
      refine ⟨nand (nand (var x) t) (nand (nand (var x) (var x)) u), ?_⟩
      intro v
      have updateSelf : Function.update v x (v x) = v := by simp
      rw [← congrArg f updateSelf]
      cases h : v x <;> simp [evNand, evVar, et, eu, h]

private theorem binarySem_complete : Complete binarySem := by
  intro n hn f
  classical
  refine nandSynthesis ⟨0, hn⟩ Formula.var (fun p q => Formula.app false ![p, q])
    (fun φ ρ => φ.eval binarySem ρ) (by intro a v; rfl) (by intro t u v; rfl)
    (Finset.univ : Finset (Fin n)).toList f ?_
  intro v w h
  congr 1
  funext a
  exact h a (by simp)

private theorem no_limit_one (den : ℕ → ℕ) (ratio : ℕ → ℝ)
    (bounds : ∀ k : ℕ, 2 ≤ k → 0 < den (2 * k + 1) ∧ ratio (2 * k + 1) ≤ (1 : ℝ) / 2) :
    ¬ Tendsto ratio (atTop ⊓ principal {n | 0 < den n}) (nhds 1) := by
  intro hlim
  have he : ∀ᶠ n in atTop ⊓ principal {n | 0 < den n}, (3 : ℝ) / 4 < ratio n :=
    hlim.eventually (Ioi_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1))
  have he' : ∀ᶠ n in (atTop : Filter ℕ), 0 < den n → (3 : ℝ) / 4 < ratio n :=
    eventually_inf_principal.mp he
  obtain ⟨N, hN⟩ := eventually_atTop.mp he'
  obtain ⟨pos, le⟩ := bounds (N + 2) (by omega)
  have above := hN (2 * (N + 2) + 1) (by omega) pos
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421707.main) := by
  intro limitOne
  let den (n : ℕ) := (tautologyOrbits n).ncard
  let ratio (n : ℕ) : ℝ := ((irreducibleOrbits n).ncard : ℝ) / (den n : ℝ)
  refine no_limit_one den ratio ?_ ?_
  · intro k hk
    have hfin := finite_orbits (IsTautology binarySem) (2 * k + 1)
    have hpositive : 0 < den (2 * k + 1) := by
      apply (Set.ncard_pos hfin).2
      obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      exact ⟨_, growingTautology (q + 1),
        ⟨growingTautology_size (q + 1), growingTautology_taut q⟩, rfl⟩
    refine ⟨hpositive, ?_⟩
    have hc := twice_irreducible_count_le (2 * k + 1) (by omega) hfin
    have positiveReal : 0 < (den (2 * k + 1) : ℝ) := by exact_mod_cast hpositive
    change ((irreducibleOrbits (2 * k + 1)).ncard : ℝ) / (den (2 * k + 1) : ℝ) ≤ 1 / 2
    apply (div_le_iff₀ positiveReal).2
    have hcReal : (2 : ℝ) * ((irreducibleOrbits (2 * k + 1)).ncard : ℝ) ≤ (den (2 * k + 1) : ℝ) := by
      exact_mod_cast hc
    linarith
  · exact limitOne Bool (fun _ => 2) binarySem (by intro _; decide)
      binarySem_injective binarySem_complete
