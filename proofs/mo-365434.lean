import OMAStatements.S_mo_365434

namespace OMA.X_mo_365434
open OMA.S_mo_365434

theorem separate {L : Type} [DistribLattice L] {a b : L} (h : ¬ a ≤ b) :
    ∃ χ : LatticeHom L Bool, χ a = true ∧ χ b = false := by
  classical
  have hd : Disjoint ((Order.PFilter.principal a : Order.PFilter L) : Set L)
      ((Order.Ideal.principal b : Order.Ideal L) : Set L) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact h (le_trans (Order.PFilter.mem_principal.1 hx) (Order.Ideal.mem_principal.1 hx'))
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have hinf : ∀ x y : L, x ⊓ y ∉ J ↔ x ∉ J ∧ y ∉ J := by
    intro x y
    constructor
    · intro hxy
      exact ⟨fun hx => hxy (J.lower inf_le_left hx), fun hy => hxy (J.lower inf_le_right hy)⟩
    · rintro ⟨hx, hy⟩
      have := Order.PFilter.inf_mem (F := hJ.compl_filter.toPFilter) (x := x) (y := y) hx hy
      exact this
  refine ⟨{ toFun := fun x => decide (x ∉ J), map_sup' := ?_, map_inf' := ?_ }, ?_, ?_⟩
  · intro x y
    simp only [Order.Ideal.sup_mem_iff, not_and_or]
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [hx, hy]
  · intro x y
    simp only [hinf]
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [hx, hy]
  · show decide (a ∉ J) = true
    rw [decide_eq_true_eq]
    intro ha
    exact Set.disjoint_left.1 hFJ (Order.PFilter.mem_principal.2 le_rfl) ha
  · show decide (b ∉ J) = false
    rw [decide_eq_false_iff_not, not_not]
    exact hIJ (Order.Ideal.mem_principal.2 le_rfl)

theorem X_main : type_of% @OMA.S_mo_365434.main := by
  intro L _ g hg α hα
  rintro ⟨X, h, hfree⟩
  classical
  have uniq : ∀ (M : Type) [DistribLattice M] (φ ψ : LatticeHom L M),
      (∀ i, φ (g i) = ψ (g i)) → φ = ψ := by
    intro M _ φ ψ hφψ
    obtain ⟨χ, -, hχ⟩ := hg M (fun i => ψ (g i))
    rw [hχ φ hφψ, hχ ψ (fun _ => rfl)]
  have hα0 : α (g 0) = g 0 := by
    rw [hα]; congr 1
  have hα1 : α (g 1) = g 2 := by
    rw [hα]; congr 1
  have hα2 : α (g 2) = g 1 := by
    rw [hα]; congr 1
  let αh : LatticeHom L L :=
    { toFun := α, map_sup' := fun a b => α.map_sup a b, map_inf' := fun a b => α.map_inf a b }
  obtain ⟨τ, hτ, -⟩ := hg L ![g 0, g 1 ⊓ g 2, g 1 ⊔ g 2]
  have hτ0 : τ (g 0) = g 0 := hτ 0
  have hτ1 : τ (g 1) = g 1 ⊓ g 2 := hτ 1
  have hτ2 : τ (g 2) = g 1 ⊔ g 2 := hτ 2
  have hA : ∀ a, α (τ a) = τ a := by
    have : αh.comp τ = τ := uniq L _ _ (by
      intro i; fin_cases i
      · show α (τ (g 0)) = τ (g 0); rw [hτ0, hα0]
      · show α (τ (g 1)) = τ (g 1); rw [hτ1, OrderIso.map_inf, hα1, hα2, inf_comm]
      · show α (τ (g 2)) = τ (g 2); rw [hτ2, OrderIso.map_sup, hα1, hα2, sup_comm])
    intro a; exact congrArg (fun φ : LatticeHom L L => φ a) this
  have hB : ∀ a, α a = a → τ a = a := by
    intro a ha
    have key : ∀ χ : LatticeHom L Bool, χ (τ a) = χ a := by
      intro χ
      have hχτ : ∀ ψ : LatticeHom L Bool, ψ (g 0) = χ (g 0) → ψ (g 1) = χ (g 1) ⊓ χ (g 2) →
          ψ (g 2) = χ (g 1) ⊔ χ (g 2) → χ (τ a) = ψ a := by
        intro ψ e0 e1 e2
        have : χ.comp τ = ψ := uniq Bool _ _ (by
          intro i; fin_cases i
          · show χ (τ (g 0)) = ψ (g 0); rw [hτ0, e0]
          · show χ (τ (g 1)) = ψ (g 1); rw [hτ1, map_inf, e1]
          · show χ (τ (g 2)) = ψ (g 2); rw [hτ2, map_sup, e2])
        exact congrArg (fun φ : LatticeHom L Bool => φ a) this
      cases h1 : χ (g 1) <;> cases h2 : χ (g 2)
      · exact hχτ χ rfl (by rw [h1, h2]; rfl) (by rw [h1, h2]; rfl)
      · exact hχτ χ rfl (by rw [h1, h2]; rfl) (by rw [h1, h2]; rfl)
      · rw [hχτ (χ.comp αh) ?_ ?_ ?_]
        · show χ (α a) = χ a; rw [ha]
        · show χ (α (g 0)) = χ (g 0); rw [hα0]
        · show χ (α (g 1)) = χ (g 1) ⊓ χ (g 2); rw [hα1, h1, h2]; rfl
        · show χ (α (g 2)) = χ (g 1) ⊔ χ (g 2); rw [hα2, h1, h2]; rfl
      · exact hχτ χ rfl (by rw [h1, h2]; rfl) (by rw [h1, h2]; rfl)
    by_contra hne
    by_cases h1 : τ a ≤ a
    · have h2 : ¬ a ≤ τ a := fun h2 => hne (le_antisymm h1 h2)
      obtain ⟨χ, hχ1, hχ2⟩ := separate h2
      have := key χ; rw [hχ1, hχ2] at this; exact absurd this (by decide)
    · obtain ⟨χ, hχ1, hχ2⟩ := separate h1
      have := key χ; rw [hχ1, hχ2] at this; exact absurd this (by decide)
  let Fx := fixedSublattice α
  let τF : LatticeHom L Fx :=
    { toFun := fun a => ⟨τ a, hA a⟩
      map_sup' := fun a b => Subtype.ext (map_sup τ a b)
      map_inf' := fun a b => Subtype.ext (map_inf τ a b) }
  have τF_surj : ∀ b : Fx, τF b = b := fun b => Subtype.ext (hB b b.2)
  let xF : Fx := ⟨g 0, hα0⟩
  let s2 : Fx := ⟨g 1 ⊓ g 2, by
    show α (g 1 ⊓ g 2) = _; rw [OrderIso.map_inf, hα1, hα2, inf_comm]⟩
  let s1 : Fx := ⟨g 1 ⊔ g 2, by
    show α (g 1 ⊔ g 2) = _; rw [OrderIso.map_sup, hα1, hα2, sup_comm]⟩
  have hs : s2 ≤ s1 := show g 1 ⊓ g 2 ≤ g 1 ⊔ g 2 from inf_le_sup
  let Θ : LatticeHom Fx Bool → {t : Bool × Bool × Bool // t.2.1 ≤ t.2.2} :=
    fun ψ => ⟨(ψ xF, ψ s2, ψ s1), OrderHomClass.mono ψ hs⟩
  have Θinj : Function.Injective Θ := by
    intro ψ ψ' hψ
    have e := congrArg Subtype.val hψ
    simp only [Θ, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    have : ψ.comp τF = ψ'.comp τF := uniq Bool _ _ (by
      intro i; fin_cases i
      · show ψ (τF (g 0)) = ψ' (τF (g 0))
        have : τF (g 0) = xF := Subtype.ext hτ0
        rw [this, e0]
      · show ψ (τF (g 1)) = ψ' (τF (g 1))
        have : τF (g 1) = s2 := Subtype.ext hτ1
        rw [this, e1]
      · show ψ (τF (g 2)) = ψ' (τF (g 2))
        have : τF (g 2) = s1 := Subtype.ext hτ2
        rw [this, e2])
    apply LatticeHom.ext
    intro b
    have := congrArg (fun φ : LatticeHom L Bool => φ b) this
    simp only [LatticeHom.comp_apply, τF_surj] at this
    exact this
  have Θsurj : Function.Surjective Θ := by
    rintro ⟨⟨t0, t1, t2⟩, ht⟩
    obtain ⟨φ, hφ, -⟩ := hg Bool ![t0, t1, t2]
    refine ⟨φ.comp Fx.subtype, ?_⟩
    apply Subtype.ext
    show (φ (g 0), φ (g 1 ⊓ g 2), φ (g 1 ⊔ g 2)) = (t0, t1, t2)
    rw [map_inf, map_sup, hφ 0, hφ 1, hφ 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    revert ht
    cases t1 <;> cases t2 <;> intro ht
    · rfl
    · rfl
    · exact absurd (show true ≤ false from ht) (by decide)
    · rfl
  have hcard : Nat.card (LatticeHom Fx Bool) = 6 := by
    rw [Nat.card_eq_of_bijective Θ ⟨Θinj, Θsurj⟩, Nat.card_eq_fintype_card]
    rfl
  have hX : Nat.card (X → Bool) = 6 := by
    rw [← hcard]
    symm
    apply Nat.card_eq_of_bijective (fun ψ : LatticeHom Fx Bool => fun x => ψ (h x))
    constructor
    · intro ψ ψ' e
      obtain ⟨χ, -, hχ⟩ := hfree Bool (fun x => ψ (h x))
      rw [hχ ψ (fun _ => rfl), hχ ψ' (fun x => (congr_fun e x).symm)]
    · intro f
      obtain ⟨χ, hχ, -⟩ := hfree Bool f
      exact ⟨χ, funext hχ⟩
  have hfin : Finite (X → Bool) := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
  have hXfin : Finite X := Finite.of_injective (fun x : X => fun y : X => decide (y = x)) (by
    intro x x' e
    have := congr_fun e x
    simpa [eq_comm] using this)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hX
  generalize Nat.card X = k at hX
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · interval_cases k <;> norm_num at hX
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h3
    omega

end OMA.X_mo_365434

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := OMA.X_mo_365434.X_main
