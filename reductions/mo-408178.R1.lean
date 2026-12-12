import OMAStatements.S_mo_408178

/-! The continuum-small case reduces to countable partial elementary extensions and
back-and-forth. A finite pigeonhole argument supplies the distinct starting pair
in any free ultrapower, without using saturation. -/

namespace OMA.R_mo_408178_R1

open FirstOrder Filter Cardinal

private theorem product_card_le (U : Ultrafilter ℕ) (M : Type) [Countable M] :
    Cardinal.mk ((U : Filter ℕ).Product fun _ : ℕ => M) ≤ Cardinal.continuum := by
  have hq : Cardinal.mk ((U : Filter ℕ).Product fun _ : ℕ => M) ≤ Cardinal.mk (ℕ → M) :=
    Cardinal.mk_le_of_surjective (f := fun a : ℕ → M =>
      (a : (U : Filter ℕ).Product fun _ : ℕ => M))
      (@Quotient.mk'_surjective _ (Filter.productSetoid (U : Filter ℕ) fun _ => M))
  refine hq.trans ?_
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_nat,
    Cardinal.aleph0_power_aleph0] using
    (Cardinal.power_le_power_right (c := Cardinal.aleph0) (Cardinal.mk_le_aleph0 (α := M)))

private theorem exists_same_type (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (M : Type) [L.Structure M] [Infinite M] (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.atTop) :
    ∃ a b : (U : Filter ℕ).Product (fun _ : ℕ => M), a ≠ b ∧
      ∀ φ : L.Formula Unit, (φ.Realize fun _ => a) ↔ (φ.Realize fun _ => b) := by
  classical
  let _ : Encodable (L.Formula Unit) := Encodable.ofCountable _
  let evalCode (i : ℕ) (x : M) : Bool :=
    ((Encodable.decode (α := L.Formula Unit) i).map fun φ =>
      decide (φ.Realize fun _ => x)).getD false
  have pairs (n : ℕ) : ∃ x y : M, x ≠ y ∧ ∀ i < n, evalCode i x = evalCode i y := by
    let profile (x : M) (i : Fin n) := evalCode i x
    have h : ¬ Function.Injective profile := fun hi =>
      (not_finite_iff_infinite.mpr ‹Infinite M›) (Finite.of_injective profile hi)
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp h
    exact ⟨x, y, hne, fun i hi => congrFun hxy ⟨i, hi⟩⟩
  choose x y hne heq using pairs
  refine ⟨x, y, ?_, ?_⟩
  · intro h
    have h' : ∀ᶠ n : ℕ in U, x n = y n :=
      @Quotient.exact _ (Filter.productSetoid (U : Filter ℕ) fun _ => M) _ _ h
    obtain ⟨n, hn⟩ := h'.exists
    exact hne n hn
  · intro φ
    have hx := FirstOrder.Language.Ultraproduct.realize_formula_cast
      (u := U) (M := fun _ : ℕ => M) φ (fun _ => x)
    have hy := FirstOrder.Language.Ultraproduct.realize_formula_cast
      (u := U) (M := fun _ : ℕ => M) φ (fun _ => y)
    refine hx.trans (Iff.trans ?_ hy.symm)
    apply Filter.eventually_congr
    filter_upwards [hU (Filter.eventually_gt_atTop (Encodable.encode φ))] with n hn
    have h := heq n (Encodable.encode φ) hn
    simpa [evalCode, Encodable.encodek] using h

/-- In a free ultrapower of a countable structure, an elementary correspondence
between countable tuples can be extended over one further element. -/
def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M],
    Countable M → Infinite M → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.atTop →
    let N := (U : Filter ℕ).Product fun _ : ℕ => M
    ∀ (ι : Type) [Countable ι] (v w : ι → N),
      (∀ φ : L.Formula ι, φ.Realize v ↔ φ.Realize w) →
      ∀ a : N, ∃ b : N, ∀ φ : L.Formula (ι ⊕ Unit),
        φ.Realize (Sum.elim v (fun _ => a)) ↔ φ.Realize (Sum.elim w (fun _ => b))

/-- Back-and-forth at size at most aleph-one extends the correspondence between
two elements of the same type, given the extension property for countable tuples. -/
def H2 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (N : Type) [L.Structure N],
    Cardinal.mk N ≤ Cardinal.aleph 1 →
    (∀ (ι : Type) [Countable ι] (v w : ι → N),
      (∀ φ : L.Formula ι, φ.Realize v ↔ φ.Realize w) →
      ∀ a : N, ∃ b : N, ∀ φ : L.Formula (ι ⊕ Unit),
        φ.Realize (Sum.elim v (fun _ => a)) ↔ φ.Realize (Sum.elim w (fun _ => b))) →
    ∀ a b : N, (∀ φ : L.Formula Unit,
      (φ.Realize fun _ => a) ↔ (φ.Realize fun _ => b)) → ∃ σ : N ≃[L] N, σ a = b

/-- The remaining case with continuum strictly greater than aleph-one. -/
def H3 : Prop :=
  Cardinal.aleph.{0} 1 < Cardinal.continuum →
    ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M],
      Countable M → Infinite M → ∃ U : Ultrafilter ℕ,
        ∃ σ : ((U : Filter ℕ).Product fun _ : ℕ => M) ≃[L]
            ((U : Filter ℕ).Product fun _ : ℕ => M),
          σ ≠ FirstOrder.Language.Equiv.refl L _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_408178.main := by
  intro extend backAndForth large L _ M _ hM hInf
  let _ := hM
  let _ := hInf
  by_cases hc : Cardinal.aleph.{0} 1 < Cardinal.continuum
  · exact large hc L M hM hInf
  let U := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  obtain ⟨a, b, hne, htype⟩ := exists_same_type L M U hU
  obtain ⟨σ, hσ⟩ := backAndForth L _ ((product_card_le U M).trans (le_of_not_gt hc))
    (extend L M hM hInf U hU) a b htype
  exact ⟨U, σ, fun h => hne (by simpa [h] using hσ)⟩

end OMA.R_mo_408178_R1
