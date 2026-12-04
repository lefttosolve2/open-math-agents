import OMAStatements.S_mo_363264

open Set

namespace OMA.S_mo_363264

private lemma distributive_unit (κ : Cardinal.{0}) : distributive Unit κ := by
  intro I _ D hD p
  refine ⟨(), le_rfl, Set.mem_iInter.mpr fun i => ?_⟩
  rcases (hD i).1 () with ⟨q, _, hq⟩
  cases q
  exact hq

private lemma distributive_le_two {P : Type} [PartialOrder P] :
    distributive P (Order.succ (1 : Cardinal.{0})) := by
  intro I hI D hD p
  have hle1 : Cardinal.mk I ≤ 1 := Order.lt_succ_iff.mp hI
  have hsub : Subsingleton I := Cardinal.le_one_iff_subsingleton.mp hle1
  by_cases hne : Nonempty I
  · rcases hne with ⟨i₀⟩
    rcases (hD i₀).1 p with ⟨q, hqp, hq⟩
    refine ⟨q, hqp, Set.mem_iInter.mpr fun i => ?_⟩
    rw [Subsingleton.elim i i₀]
    exact hq
  · refine ⟨p, le_rfl, Set.mem_iInter.mpr fun i => ?_⟩
    exact False.elim (hne ⟨i⟩)

private def seqP : ℕ → PartOrd.{0}
  | 0 => PartOrd.of (ℕ → Bool)
  | 1 => PartOrd.of Unit
  | 2 => PartOrd.of (OrderDual ℕ)
  | _ + 3 => PartOrd.of Unit

private lemma solution_proof :
    ¬ ∀ P : ℕ → PartOrd.{0},
      (∀ n, distributive (P (n + 1)) (Order.succ (Cardinal.mk (P n)))) →
      distributive ((n : ℕ) → P (n + 1)) (Cardinal.mk (P 0)) := by
  intro hall
  have hhyp : ∀ n : ℕ, distributive (seqP (n + 1)) (Order.succ (Cardinal.mk (seqP n))) := by
    intro n
    match n with
    | 0 => exact distributive_unit _
    | 1 =>
      have hcard : Cardinal.mk (seqP 1) = 1 := by
        change Cardinal.mk Unit = 1
        simp
      rw [hcard]
      exact distributive_le_two
    | _ + 2 => exact distributive_unit _
  have hprod := hall seqP hhyp
  have hlt : Cardinal.mk ℕ < Cardinal.mk (seqP 0) := by
    change Cardinal.mk ℕ < Cardinal.mk (ℕ → Bool)
    have h1 := Cardinal.cantor (Cardinal.mk ℕ)
    have h2 : (2 : Cardinal.{0}) ^ Cardinal.mk ℕ = Cardinal.mk (ℕ → Bool) := by
      simp [Cardinal.mk_arrow]
    simpa [h2] using h1
  let val1 : ((n : ℕ) → seqP (n + 1)) → ℕ := fun f => OrderDual.ofDual (f 1 : OrderDual ℕ)
  let D : ℕ → Set ((n : ℕ) → seqP (n + 1)) := fun k => {f | k < val1 f}
  have hD : ∀ k : ℕ, forcingDense (D k) ∧ IsLowerSet (D k) := by
    intro k
    constructor
    · intro f
      let g : (n : ℕ) → seqP (n + 1) := fun n =>
        match n with
        | 1 => (OrderDual.toDual (max (val1 f) (k + 1)) : OrderDual ℕ)
        | n => f n
      refine ⟨g, fun n => ?_, ?_⟩
      · cases n with
        | zero => exact le_rfl
        | succ m =>
          cases m with
          | zero => exact le_max_left (val1 f) (k + 1)
          | succ _ => exact le_rfl
      · change k < max (val1 f) (k + 1)
        exact lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
    · intro f g hgf hf
      have h1 : val1 f ≤ val1 g := hgf 1
      have hf' : k < val1 f := hf
      exact lt_of_lt_of_le hf' h1
  have hdense := hprod ℕ hlt D hD
  let p₀ : (n : ℕ) → seqP (n + 1) := fun n =>
    match n with
    | 0 => ()
    | 1 => (OrderDual.toDual (0 : ℕ) : OrderDual ℕ)
    | _ + 2 => ()
  rcases hdense p₀ with ⟨q, _, hq⟩
  have hqmem : val1 q < val1 q := Set.mem_iInter.mp hq (val1 q)
  exact lt_irrefl _ hqmem

end OMA.S_mo_363264

theorem OMA.solution : type_of% @OMA.S_mo_363264.main :=
  OMA.S_mo_363264.solution_proof
