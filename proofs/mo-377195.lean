import OMAStatements.S_mo_377195

open OMA.S_mo_377195 FirstOrder FirstOrder.Language
open scoped BigOperators Classical

private def termProduct {α : Type} : (n : ℕ) →
    (Fin n → Language.ring.Term α) → Language.ring.Term α
  | 0, _ => 1
  | n+1, f => f 0 * termProduct n (fun i => f i.succ)

private theorem realize_termProduct {α F : Type} [Field F]
    [Ring.CompatibleRing F]
    (v : α → F) (n : ℕ) (f : Fin n → Language.ring.Term α) :
    (termProduct n f).realize v = ∏ i, (f i).realize v := by
  induction n with
  | zero => simp [termProduct, Ring.realize_one]
  | succ n ih => simp only [termProduct, Ring.realize_mul, ih, Fin.prod_univ_succ]

private def edgeFormula (n : ℕ) : Language.ring.Formula (Fin n) :=
  let y : Language.ring.Term (Fin n ⊕ Fin 1) := .var (.inr 0)
  (Language.BoundedFormula.equal (y * y + y)
    (termProduct n (fun i => .var (.inl i)))).ex

-- The image of the Artin-Schreier map has additive index two.
private def artinSchreier (F : Type) [Field F] [CharP F 2] : F →+ F :=
  (frobenius F 2).toAddMonoidHom + AddMonoidHom.id F

private theorem artin_apply {F : Type} [Field F] [CharP F 2] (x : F) :
    artinSchreier F x = x * x + x := by
  simp [artinSchreier, frobenius_def, pow_two]

private theorem artin_index {F : Type} [Field F] [CharP F 2] [Fintype F] :
    (artinSchreier F).range.index = 2 := by
  classical
  rw [AddSubgroup.index_range]
  have h (x : F) : x ∈ (artinSchreier F).ker ↔ x = 0 ∨ x = 1 := by
    rw [AddMonoidHom.mem_ker, artin_apply, ← mul_add_one, mul_eq_zero]
    have hz : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (add_right_cancel (hx.trans hz.symm))
    · rintro (rfl | rfl)
      · simp
      · exact Or.inr hz
  let e : (artinSchreier F).ker ≃ Bool :=
    { toFun := fun x => decide (x.val = 1)
      invFun := fun b => ⟨if b then 1 else 0, (h _).2 (by cases b <;> simp)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rcases (h x.val).mp x.property with hx | hx <;> simp [hx]
      right_inv := by intro b; cases b <;> simp }
  exact (Nat.card_congr e).trans (by simp)

private noncomputable def signOf {F : Type} [Field F] (H : AddSubgroup F) (x : F) : ℝ := by
  classical
  exact if x ∈ H then 1 else -1

private theorem signOf_zero {F : Type} [Field F] (H : AddSubgroup F) :
    signOf H 0 = 1 := by simp [signOf]

private theorem sign_add {F : Type} [Field F] (H : AddSubgroup F) (hH : H.index = 2)
    (x y : F) : signOf H (x+y) = signOf H x * signOf H y := by
  classical
  let q := QuotientAddGroup.mk' H
  obtain ⟨a, ha, hu⟩ := (Nat.card_eq_two_iff' (0 : F ⧸ H)).mp hH
  have hq (z : F) : q z = 0 ↔ z ∈ H := QuotientAddGroup.eq_zero_iff z
  have hxy : x ∉ H → y ∉ H → x + y ∈ H := by
    intro hx hy
    have hnx : -(q x) ≠ 0 := neg_ne_zero.mpr (fun h => hx ((hq x).mp h))
    have hny : q y ≠ 0 := fun h => hy ((hq y).mp h)
    have he := (hu _ hny).trans (hu _ hnx).symm
    apply (hq _).mp
    rw [map_add, he, add_neg_cancel]
  by_cases hx : x ∈ H
  · have he : x+y ∈ H ↔ y ∈ H :=
      ⟨fun h => by simpa using H.add_mem (H.neg_mem hx) h, H.add_mem hx⟩
    simp [signOf, hx, he]
  · by_cases hy : y ∈ H
    · have hh : x+y ∉ H := fun h => hx ((add_neg_cancel_right x y) ▸ H.add_mem h (H.neg_mem hy))
      simp [signOf, hx, hy, hh]
    · simp [signOf, hx, hy, hxy hx hy]

private theorem edge_sign {F : Type} [Field F] [CharP F 2] {n : ℕ} (x : Fin n → F) :
    signedEdge (edgeFormula n) x = signOf (artinSchreier F).range (∏ i, x i) := by
  classical
  let _ := Ring.compatibleRingOfRing F
  have h : (edgeFormula n).Realize x ↔ (∏ i, x i) ∈ (artinSchreier F).range := by
    simp [edgeFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.Realize,
      Ring.realize_add, Ring.realize_mul, realize_termProduct, Term.realize_var,
      AddMonoidHom.mem_range, artin_apply, Fin.snoc_zero]
  simp [signedEdge, signOf, h]

-- In characteristic two, the sum over the corners factors as the product
-- of the increments. The additive character turns this sum into a product.
private theorem octahedron {F : Type} [Field F] [CharP F 2] [Fintype F] {n : ℕ}
    (x d : Fin n → F) :
    (∏ b : Fin n → Bool, signedEdge (edgeFormula n)
      (fun i => if b i then x i + d i else x i)) =
      signOf (artinSchreier F).range (∏ i, d i) := by
  classical
  let H := (artinSchreier F).range
  have hH : H.index = 2 := by
    exact artin_index
  have hexp : (∏ i, d i) =
      ∑ b : Fin n → Bool, ∏ i, if b i then x i + d i else x i := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then x i + d i else x i)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    calc
      d i = (x i + x i) + d i := by rw [CharTwo.add_self_eq_zero, zero_add]
      _ = _ := by ac_rfl
  rw [hexp]
  simp only [edge_sign]
  change (∏ b : Fin n → Bool, signOf H _) = signOf H _
  symm
  induction (Finset.univ : Finset (Fin n → Bool)) using Finset.induction_on with
  | empty => simp [signOf_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add H hH, ih]

private theorem sum_sign {F : Type} [Field F] [Fintype F] (H : AddSubgroup F)
    (hH : H.index = 2) : ∑ u : Fˣ, signOf H (u : F) = -1 := by
  classical
  obtain ⟨a, ha, _⟩ := (Nat.card_eq_two_iff' (0 : F ⧸ H)).mp hH
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective H a
  have hc : c ∉ H := fun h => ha ((QuotientAddGroup.eq_zero_iff c).2 h)
  have hshift : (∑ x : F, signOf H (x+c)) = ∑ x : F, signOf H x :=
    Equiv.sum_comp (Equiv.addRight c) (signOf H)
  simp only [sign_add H hH, ← Finset.sum_mul] at hshift
  have hsc : signOf H c = -1 := if_neg hc
  rw [hsc] at hshift
  have hsum : (∑ x : F, signOf H x) = 0 := by linarith
  let e : Option Fˣ ≃ F :=
    (Equiv.optionCongr (unitsEquivNeZero (G₀ := F))).trans (Equiv.optionSubtypeNe (0 : F))
  have hs := Equiv.sum_comp e (signOf H)
  rw [hsum, Fintype.sum_option] at hs
  change signOf H 0 + (∑ u : Fˣ, signOf H (u : F)) = 0 at hs
  rw [signOf_zero] at hs
  linarith

private theorem deviation_eq {F : Type} [Field F] [CharP F 2] [Fintype F] (k : ℕ) :
    deviation (F := F) (signedEdge (edgeFormula (k+1))) = -1 / (Fintype.card Fˣ : ℝ) := by
  classical
  have oct (x : Fin (k+1) → F) (h : Fin k → Fˣ) (t : Fˣ) :
      (∏ b : Fin (k+1) → Bool, signedEdge (edgeFormula (k+1))
        (fun i => if b i then x i + ((Fin.cons (α := fun _ : Fin (k+1) => Fˣ) t h i : Fˣ) : F) else x i)) =
      signOf (artinSchreier F).range (((t * ∏ i, h i : Fˣ)) : F) := by
    rw [octahedron x (fun i => ((Fin.cons (α := fun _ : Fin (k+1) => Fˣ) t h i : Fˣ) : F))]
    simp [Fin.prod_univ_succ]
  have inner (h : Fin k → Fˣ) :
      (𝔼 t : Fˣ, signOf (artinSchreier F).range (((t * ∏ i, h i : Fˣ)) : F)) =
        -1 / (Fintype.card Fˣ : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulRight _) (fun u : Fˣ => signOf (artinSchreier F).range (u : F))).trans
      (sum_sign _ artin_index)
  simp only [deviation, oct, inner, Fintype.expect_const]

theorem OMA.solution : type_of% @OMA.S_mo_377195.main := by
  classical
  intro k _
  refine ⟨edgeFormula (k+1), ?_⟩
  intro N ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
  let n := N + m + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 n
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2^n := (Nat.card_eq_fintype_card (α := F)).symm.trans
    (GaloisField.card 2 n hn)
  have hgrowth (l : ℕ) : l + 1 ≤ 2^l := by
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ]; omega
  refine ⟨F, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [hcard]
    have := hgrowth n
    dsimp [n] at *
    omega
  · intro x π
    simp only [edge_sign, Function.comp_apply]
    rw [Equiv.prod_comp π]
  · rw [deviation_eq, abs_div, abs_neg, abs_one, abs_of_nonneg (Nat.cast_nonneg _)]
    have hu : n ≤ Fintype.card Fˣ := by
      rw [Fintype.card_units, hcard]
      have := hgrowth n
      omega
    have hm' : m ≤ Fintype.card Fˣ := by dsimp [n] at hu; omega
    have hlarge : ε⁻¹ < (Fintype.card Fˣ : ℝ) := hm.trans_le (by exact_mod_cast hm')
    have hpos : 0 < (Fintype.card Fˣ : ℝ) := (inv_pos.mpr hε).trans hlarge
    rw [div_lt_iff₀ hpos]
    simpa only [mul_comm ε] using (inv_lt_iff_one_lt_mul₀ hε).mp hlarge
