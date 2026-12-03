import OMAStatements.S_mo_466728

-- Problem: Finite approximability of graphs with finitely many automorphisms
-- Credit: @sambabob
-- Hrushovski's graph extension theorem (doi:10.1007/BF01305233) answers the question.
-- This proof adapts the valuation construction of Hubička, Konečný and Nešetřil,
-- All those EPPA classes, §3 (arXiv:1902.03855), allowing unused diagonal coordinates.

namespace OMA.MO466728

private theorem xor_agree (a b c d : Bool) (h : a ≠ b ↔ c ≠ d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem symmetric_mask {A : Type*} (D : A → Prop) (v : A → A → Bool)
    (σ : Equiv.Perm A)
    (preserves : ∀ a b, D a → D b → (v a b ≠ v b a ↔ v (σ a) (σ b) ≠ v (σ b) (σ a))) :
    ∃ m : A → A → Bool, (∀ a b, m a b = m b a) ∧
      ∀ a b, D a → m a b = Bool.xor (v a b) (v (σ a) (σ b)) := by
  classical
  let difference := fun a b => Bool.xor (v a b) (v (σ a) (σ b))
  refine ⟨fun a b => if D a then difference a b else if D b then difference b a else false, ?_, ?_⟩
  · intro a b
    by_cases ha : D a <;> by_cases hb : D b <;> simp [ha, hb]
    exact xor_agree _ _ _ _ (preserves a b ha hb)
  · intro a b ha
    simp [ha, difference]

private def valuationGraph (A : Type*) : SimpleGraph (A × (A → Bool)) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 y.1 ≠ y.2 x.1
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def valuation {A : Type*} [LinearOrder A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (a b : A) : Bool :=
  decide (a < b ∧ G.Adj a b)

private theorem valuation_ne_iff {A : Type*} [LinearOrder A] (G : SimpleGraph A)
    [DecidableRel G.Adj] (a b : A) : valuation G a b ≠ valuation G b a ↔ G.Adj a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [valuation, h, h.asymm]
  · simp
  · simpa [valuation, h, h.asymm] using (G.adj_comm b a)

-- Relabel the vertices and flip the same bit at both ends of each pair.
private def valuationIso {A : Type*} (σ : Equiv.Perm A) (m : A → A → Bool)
    (hm : ∀ a b, m a b = m b a) : valuationGraph A ≃g valuationGraph A where
  toEquiv :=
    { toFun := fun (a, f) => (σ a, fun b => Bool.xor (f (σ.symm b)) (m a (σ.symm b)))
      invFun := fun (a, f) => (σ.symm a, fun b => Bool.xor (f (σ b)) (m (σ.symm a) b))
      left_inv := by
        rintro ⟨a, f⟩
        simp
      right_inv := by
        rintro ⟨a, f⟩
        simp }
  map_rel_iff' := by
    intro x y
    change (σ x.1 ≠ σ y.1 ∧
      Bool.xor (x.2 (σ.symm (σ y.1))) (m x.1 (σ.symm (σ y.1))) ≠
        Bool.xor (y.2 (σ.symm (σ x.1))) (m y.1 (σ.symm (σ x.1)))) ↔ _
    simp only [Equiv.symm_apply_apply]
    rw [hm y.1 x.1]
    exact and_congr (not_congr σ.injective.eq_iff) (not_congr Bool.xor_left_inj)

private theorem extendValuation {A : Type*} [LinearOrder A] (G : SimpleGraph A)
    [DecidableRel G.Adj] (D : A → Prop) (σ : Equiv.Perm A)
    (hσ : ∀ a b, D a → D b → (G.Adj a b ↔ G.Adj (σ a) (σ b))) :
    ∃ ψ : valuationGraph A ≃g valuationGraph A,
      ∀ a, D a → ψ (a, valuation G a) = (σ a, valuation G (σ a)) := by
  obtain ⟨m, hm, hflip⟩ := symmetric_mask D (valuation G) σ (by
    intro a b ha hb
    simpa only [valuation_ne_iff] using hσ a b ha hb)
  refine ⟨valuationIso σ m hm, fun a ha => Prod.ext rfl ?_⟩
  funext b
  change Bool.xor (valuation G a (σ.symm b)) (m a (σ.symm b)) = valuation G (σ a) b
  rw [hflip a (σ.symm b) ha, σ.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end OMA.MO466728

open OMA.MO466728 in
theorem OMA.solution : type_of% @OMA.S_mo_466728.main := by
  classical
  intro V _ G F n φ
  let A := Fin F.card
  let label : F ≃ A := F.equivFin
  let H : SimpleGraph A := G.comap (fun a => (label.symm a : V))
  let ι : F ↪ A × (A → Bool) :=
    ⟨fun x => (label x, valuation H (label x)), fun _ _ h => label.injective (congrArg Prod.fst h)⟩
  have hι (x y : F) : G.Adj x y ↔ (valuationGraph A).Adj (ι x) (ι y) := by
    have h : H.Adj (label x) (label y) ↔ G.Adj x y := by simp [H]
    change G.Adj x y ↔ label x ≠ label y ∧ valuation H (label x) (label y) ≠
      valuation H (label y) (label x)
    rw [valuation_ne_iff, ← h]
    exact ⟨fun hxy => ⟨hxy.ne, hxy⟩, And.right⟩
  have extensions (i : Fin n) : ∃ ψ : valuationGraph A ≃g valuationGraph A,
      ∀ (x : F) (hx : φ i x ∈ F), ψ (ι x) = ι ⟨φ i x, hx⟩ := by
    let D (a : A) := φ i (label.symm a : V) ∈ F
    let image (a : {a // D a}) : A := label ⟨φ i (label.symm a.1 : V), a.2⟩
    have hinj : Function.Injective image := by
      intro a b hab
      apply Subtype.ext
      apply label.symm.injective
      apply Subtype.ext
      apply (φ i).injective
      exact congrArg Subtype.val (label.injective hab)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val image Subtype.val_injective hinj
    have hσ_image (a : A) (ha : D a) : σ a = label ⟨φ i (label.symm a : V), ha⟩ := hσ ⟨a, ha⟩
    obtain ⟨ψ, hψ⟩ := extendValuation H D σ (by
      intro a b ha hb
      rw [hσ_image a ha, hσ_image b hb]
      simpa [H] using ((φ i).map_adj_iff (v := (label.symm a : V)) (w := (label.symm b : V))).symm)
    refine ⟨ψ, ?_⟩
    intro x hx
    let y : F := ⟨φ i x, hx⟩
    have ha : D (label x) := by simpa [D] using hx
    have himage : σ (label x) = label y := by simpa using hσ_image (label x) ha
    change ψ (label x, valuation H (label x)) = (label y, valuation H (label y))
    rw [← himage]
    exact hψ (label x) ha
  choose ψ hψ using extensions
  exact ⟨A × (A → Bool), inferInstance, valuationGraph A, ι, ψ, hι, hψ⟩
