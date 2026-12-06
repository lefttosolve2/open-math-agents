import OMAStatements.S_mo_483588
import Mathlib

open OMA.S_mo_483588
open MeasureTheory
open scoped ENNReal

namespace MO483588Proof

private abbrev F2 : Type := FreeGroup (Fin 2)
private def genA : F2 := FreeGroup.of (0 : Fin 2)
private def genB : F2 := FreeGroup.of (1 : Fin 2)

private lemma genA_ne_one : genA ≠ 1 := by
  intro h
  have h1 := congr_arg FreeGroup.toWord h
  simp [genA, FreeGroup.toWord_of] at h1

private lemma genB_ne_one : genB ≠ 1 := by
  intro h
  have h1 := congr_arg FreeGroup.toWord h
  simp [genB, FreeGroup.toWord_of] at h1

private lemma genA_inv_ne_one : genA⁻¹ ≠ 1 := inv_ne_one.mpr genA_ne_one
private lemma genB_inv_ne_one : genB⁻¹ ≠ 1 := inv_ne_one.mpr genB_ne_one

private inductive Slot : Type
  | z
  | yA
  | yB
  | tA (k : Fin 3)
  | tB (k : Fin 3)
  deriving DecidableEq

private instance : Fintype Slot where
  elems := {.z, .yA, .yB, .tA 0, .tA 1, .tA 2, .tB 0, .tB 1, .tB 2}
  complete := by
    rintro (x | x | x | k | k)
    · simp
    · simp
    · simp
    · fin_cases k <;> simp
    · fin_cases k <;> simp

private abbrev V : Type := F2 × Slot
private instance : Nonempty V := ⟨(1, .z)⟩

private def inc (v : F2) : Fin 4 → V
  | 0 => (v, .yA)
  | 1 => (v * genA⁻¹, .yA)
  | 2 => (v, .yB)
  | 3 => (v * genB⁻¹, .yB)

private lemma inc_injective (v : F2) : Function.Injective (inc v) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [inc] at hij ⊢
  · exact absurd hij genA_ne_one
  · exact absurd (mul_left_cancel (a := v) (by simpa using hij)) genA_inv_ne_one
  · exact absurd hij genB_ne_one
  · exact absurd (mul_left_cancel (a := v) (by simpa using hij)) genB_inv_ne_one

/-- Base directed edge relation on `V = F2 × Slot`; `Γ` is its symmetric irreflexive closure. -/
private def rel (u w : V) : Prop :=
  (∃ v : F2, u = (v, .z) ∧ w = (v * genA, .z)) ∨
  (∃ v : F2, u = (v, .z) ∧ w = (v * genB, .z)) ∨
  (∃ (v : F2) (i j : Fin 3), i ≠ j ∧ u = (v, .tA i) ∧ w = (v, .tA j)) ∨
  (∃ (v : F2) (i j : Fin 3), i ≠ j ∧ u = (v, .tB i) ∧ w = (v, .tB j)) ∨
  (∃ (v : F2) (i : Fin 3), u = (v, .tA i) ∧ (w = (v, .z) ∨ w = (v * genA, .z) ∨ w = (v, .yA))) ∨
  (∃ (v : F2) (i : Fin 3), u = (v, .tB i) ∧ (w = (v, .z) ∨ w = (v * genB, .z) ∨ w = (v, .yB))) ∨
  (∃ (v : F2) (i j : Fin 4), i ≠ j ∧ u = inc v i ∧ w = inc v j)

private def Γ : SimpleGraph V := SimpleGraph.fromRel rel

private lemma adj_of_rel {u w : V} (hne : u ≠ w) (h : rel u w) : Γ.Adj u w :=
  ⟨hne, Or.inl h⟩

/-- Left multiplication by `g : F2` is a graph automorphism of `Γ`. -/
private def leftMul (g : F2) : V ≃ V where
  toFun p := (g * p.1, p.2)
  invFun p := (g⁻¹ * p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma leftMul_inc (g v : F2) (i : Fin 4) : leftMul g (inc v i) = inc (g * v) i := by
  fin_cases i <;> simp [leftMul, inc, mul_assoc]

private lemma rel_leftMul (g : F2) {u w : V} (h : rel u w) : rel (leftMul g u) (leftMul g w) := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, i, j, hij, rfl, rfl⟩ |
    ⟨v, i, j, hij, rfl, rfl⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, j, hij, rfl, rfl⟩
  · exact Or.inl ⟨g * v, rfl, by simp [leftMul, mul_assoc]⟩
  · exact Or.inr (Or.inl ⟨g * v, rfl, by simp [leftMul, mul_assoc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨g * v, i, j, hij, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g * v, i, j, hij, rfl, rfl⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g * v, i, rfl, ?_⟩))))
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [leftMul, mul_assoc]))
    · exact Or.inr (Or.inr rfl)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g * v, i, rfl, ?_⟩)))))
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [leftMul, mul_assoc]))
    · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g * v, i, j, hij, leftMul_inc g v i, leftMul_inc g v j⟩)))))

private def autOf (g : F2) : Γ ≃g Γ where
  toEquiv := leftMul g
  map_rel_iff' := by
    intro u w
    constructor
    · intro h
      have h1 : rel u w ∨ rel w u := by
        rcases h.2 with h' | h'
        · left
          have := rel_leftMul g⁻¹ h'
          simpa [leftMul] using this
        · right
          have := rel_leftMul g⁻¹ h'
          simpa [leftMul] using this
      exact ⟨fun heq => h.1 (congr_arg (leftMul g) heq), h1⟩
    · intro h
      refine ⟨fun heq => h.1 ((leftMul g).injective heq), ?_⟩
      rcases h.2 with h' | h'
      · exact Or.inl (rel_leftMul g h')
      · exact Or.inr (rel_leftMul g h')

/-! ### Cocompactness, bounded valence, and connectedness of `Γ` -/

private lemma Γ_cocompact : ∃ S : Finset V, ∀ x : V, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = x := by
  refine ⟨Finset.univ.image (fun s : Slot => ((1 : F2), s)), fun ⟨v, s⟩ => ?_⟩
  refine ⟨autOf v, (1, s), Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, ?_⟩
  simp [autOf, leftMul]

private lemma Γ_bounded_valence : ∃ D : ℕ, ∀ x : V, (Γ.neighborSet x).encard ≤ D := by
  let step : Finset F2 := {1, genA, genA⁻¹, genB, genB⁻¹}
  let ball2 : F2 → Finset F2 := fun v => (step ×ˢ step).image (fun p => v * p.1 * p.2)
  have hmem_ball : ∀ (v : F2) (a b : F2), a ∈ step → b ∈ step → v * a * b ∈ ball2 v := by
    intro v a b ha hb
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hstep1 : (1 : F2) ∈ step := by simp [step]
  have hstepA : genA ∈ step := by simp [step]
  have hstepAi : genA⁻¹ ∈ step := by simp [step]
  have hstepB : genB ∈ step := by simp [step]
  have hstepBi : genB⁻¹ ∈ step := by simp [step]
  have hrel_fst : ∀ {u w : V}, rel u w → w.1 ∈ ball2 u.1 ∧ u.1 ∈ ball2 w.1 := by
    intro u w h
    rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, i, j, _, rfl, rfl⟩ |
      ⟨v, i, j, _, rfl, rfl⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, j, _, rfl, rfl⟩
    · exact ⟨by simpa using hmem_ball v genA 1 hstepA hstep1,
             by simpa [mul_assoc] using hmem_ball (v * genA) genA⁻¹ 1 hstepAi hstep1⟩
    · exact ⟨by simpa using hmem_ball v genB 1 hstepB hstep1,
             by simpa [mul_assoc] using hmem_ball (v * genB) genB⁻¹ 1 hstepBi hstep1⟩
    · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
             by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
    · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
             by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
    · rcases hw with rfl | rfl | rfl
      · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
               by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
      · exact ⟨by simpa using hmem_ball v genA 1 hstepA hstep1,
               by simpa [mul_assoc] using hmem_ball (v * genA) genA⁻¹ 1 hstepAi hstep1⟩
      · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
               by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
    · rcases hw with rfl | rfl | rfl
      · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
               by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
      · exact ⟨by simpa using hmem_ball v genB 1 hstepB hstep1,
               by simpa [mul_assoc] using hmem_ball (v * genB) genB⁻¹ 1 hstepBi hstep1⟩
      · exact ⟨by simpa using hmem_ball v 1 1 hstep1 hstep1,
               by simpa using hmem_ball v 1 1 hstep1 hstep1⟩
    · have hinc_shift : ∀ k : Fin 4, ∃ a ∈ step, (inc v k).1 = v * a ∧ (inc v k).1 * a⁻¹ = v := by
        intro k
        fin_cases k
        · exact ⟨1, hstep1, by simp [inc], by simp [inc]⟩
        · exact ⟨genA⁻¹, hstepAi, by simp [inc], by simp [inc, mul_assoc]⟩
        · exact ⟨1, hstep1, by simp [inc], by simp [inc]⟩
        · exact ⟨genB⁻¹, hstepBi, by simp [inc], by simp [inc, mul_assoc]⟩
      have hstep_inv : ∀ a ∈ step, a⁻¹ ∈ step := by
        intro a ha
        simp only [step, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
      obtain ⟨a, ha, ha1, ha2⟩ := hinc_shift i
      obtain ⟨b, hb, hb1, hb2⟩ := hinc_shift j
      constructor
      · have heq : (inc v j).1 = (inc v i).1 * a⁻¹ * b := by rw [ha2, hb1]
        rw [heq]; exact hmem_ball _ _ _ (hstep_inv a ha) hb
      · have heq : (inc v i).1 = (inc v j).1 * b⁻¹ * a := by rw [hb2, ha1]
        rw [heq]; exact hmem_ball _ _ _ (hstep_inv b hb) ha
  refine ⟨225, fun x => ?_⟩
  let box : Finset V := ball2 x.1 ×ˢ (Finset.univ : Finset Slot)
  have hsub : Γ.neighborSet x ⊆ (box : Set V) := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases hw.2 with h | h
    · exact (hrel_fst h).1
    · exact (hrel_fst h).2
  have hcard_box : box.card ≤ 225 := by
    have h1 : (ball2 x.1).card ≤ (step ×ˢ step).card := Finset.card_image_le
    have h2 : step.card ≤ 5 := by
      calc step.card ≤ ({1, genA, genA⁻¹, genB} : Finset F2).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({1, genA, genA⁻¹} : Finset F2).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({1, genA} : Finset F2).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({1} : Finset F2).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 5 := by simp
    have h3 : (Finset.univ : Finset Slot).card = 9 := rfl
    calc box.card = (ball2 x.1).card * (Finset.univ : Finset Slot).card := Finset.card_product _ _
      _ ≤ (step ×ˢ step).card * 9 := by rw [h3]; exact Nat.mul_le_mul_right 9 h1
      _ = (step.card * step.card) * 9 := by rw [Finset.card_product]
      _ ≤ (5 * 5) * 9 := by gcongr
      _ = 225 := by norm_num
  calc (Γ.neighborSet x).encard ≤ (box : Set V).encard := Set.encard_le_encard hsub
    _ = (box.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard box
    _ ≤ (225 : ℕ∞) := by exact_mod_cast hcard_box

private lemma Γ_connected : Γ.Connected := by
  have hreach_z : ∀ v : F2, Γ.Reachable (1, .z) (v, .z) := by
    intro v
    refine FreeGroup.induction_on v (SimpleGraph.Reachable.refl _) ?_ ?_ ?_
    · intro i
      fin_cases i
      · change Γ.Reachable (1, .z) (genA, .z)
        exact SimpleGraph.Adj.reachable (adj_of_rel (by intro h; exact genA_ne_one (Prod.mk.inj h).1.symm)
          (Or.inl ⟨1, rfl, by simp⟩))
      · change Γ.Reachable (1, .z) (genB, .z)
        exact SimpleGraph.Adj.reachable (adj_of_rel (by intro h; exact genB_ne_one (Prod.mk.inj h).1.symm)
          (Or.inr (Or.inl ⟨1, rfl, by simp⟩)))
    · intro i _
      fin_cases i
      · change Γ.Reachable (1, .z) (genA⁻¹, .z)
        have hadj : Γ.Adj (genA⁻¹, .z) (1, .z) :=
          adj_of_rel (by intro h; exact genA_inv_ne_one (Prod.mk.inj h).1) (Or.inl ⟨genA⁻¹, rfl, by simp⟩)
        exact hadj.symm.reachable
      · change Γ.Reachable (1, .z) (genB⁻¹, .z)
        have hadj : Γ.Adj (genB⁻¹, .z) (1, .z) :=
          adj_of_rel (by intro h; exact genB_inv_ne_one (Prod.mk.inj h).1) (Or.inr (Or.inl ⟨genB⁻¹, rfl, by simp⟩))
        exact hadj.symm.reachable
    · intro x y hx hy
      have hy' : Γ.Reachable (x, .z) (x * y, .z) := by
        have hmap := hy.map (autOf x).toHom
        simpa [autOf, leftMul] using hmap
      exact hx.trans hy'
  have hslot : ∀ (v : F2) (s : Slot), Γ.Reachable (v, .z) (v, s) := by
    intro v s
    cases s with
    | z => exact SimpleGraph.Reachable.refl _
    | tA k =>
      have hadj : Γ.Adj (v, .tA k) (v, .z) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, k, rfl, Or.inl rfl⟩)))))
      exact hadj.symm.reachable
    | tB k =>
      have hadj : Γ.Adj (v, .tB k) (v, .z) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, k, rfl, Or.inl rfl⟩))))))
      exact hadj.symm.reachable
    | yA =>
      have h1 : Γ.Adj (v, .tA 0) (v, .z) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 0, rfl, Or.inl rfl⟩)))))
      have h2 : Γ.Adj (v, .tA 0) (v, .yA) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 0, rfl, Or.inr (Or.inr rfl)⟩)))))
      exact h1.symm.reachable.trans h2.reachable
    | yB =>
      have h1 : Γ.Adj (v, .tB 0) (v, .z) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 0, rfl, Or.inl rfl⟩))))))
      have h2 : Γ.Adj (v, .tB 0) (v, .yB) :=
        adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 0, rfl, Or.inr (Or.inr rfl)⟩))))))
      exact h1.symm.reachable.trans h2.reachable
  refine ⟨fun u w => ?_⟩
  have hu : Γ.Reachable (1, .z) u := (hreach_z u.1).trans (hslot u.1 u.2)
  have hw : Γ.Reachable (1, .z) w := (hreach_z w.1).trans (hslot w.1 w.2)
  exact hu.symm.trans hw

/-! ### Chromatic number `Γ.chromaticNumber = 5` -/

private def colZ (v : F2) : ZMod 5 :=
  Multiplicative.toAdd (FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ZMod 5)
    else Multiplicative.ofAdd (2 : ZMod 5)) v)

private lemma colZ_mul_genA (v : F2) : colZ (v * genA) = colZ v + 1 := by
  simp [colZ, genA, map_mul, toAdd_mul]

private lemma colZ_mul_genB (v : F2) : colZ (v * genB) = colZ v + 2 := by
  simp [colZ, genB, map_mul, toAdd_mul]

private lemma colZ_mul_genA_inv (v : F2) : colZ (v * genA⁻¹) = colZ v + 4 := by
  have h := colZ_mul_genA (v * genA⁻¹)
  simp only [inv_mul_cancel_right] at h
  have : colZ (v * genA⁻¹) = colZ v - 1 := eq_sub_of_add_eq h.symm
  rw [this, sub_eq_add_neg, show -(1 : ZMod 5) = 4 by decide]

private lemma colZ_mul_genB_inv (v : F2) : colZ (v * genB⁻¹) = colZ v + 3 := by
  have h := colZ_mul_genB (v * genB⁻¹)
  simp only [inv_mul_cancel_right] at h
  have : colZ (v * genB⁻¹) = colZ v - 2 := eq_sub_of_add_eq h.symm
  rw [this, sub_eq_add_neg, show -(2 : ZMod 5) = 3 by decide]

private def wlen (v : F2) : ℕ := (FreeGroup.toWord v).length

/-- Parity homomorphism `F2 →* Multiplicative (ZMod 2)` sending both generators to `1`. -/
private def parHom : F2 →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ZMod 2)

private lemma parHom_of (i : Fin 2) : parHom (FreeGroup.of i) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [parHom]

private lemma parHom_of_inv (i : Fin 2) : parHom (FreeGroup.of i)⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [map_inv, parHom_of]
  apply Multiplicative.toAdd.injective
  rw [toAdd_inv, toAdd_ofAdd]
  decide

private lemma parHom_mk (L : List (Fin 2 × Bool)) :
    parHom (FreeGroup.mk L) = Multiplicative.ofAdd (L.length : ZMod 2) := by
  induction L with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin 2 × Bool)) = (1 : F2) from rfl, map_one]
    rfl
  | cons hd tl ih =>
    have hcons : FreeGroup.mk (hd :: tl) =
        (if hd.2 then FreeGroup.of hd.1 else (FreeGroup.of hd.1)⁻¹) * FreeGroup.mk tl := by
      rcases hd with ⟨a, b⟩
      cases b <;> rfl
    rw [hcons, map_mul, ih]
    have hhd : parHom (if hd.2 then FreeGroup.of hd.1 else (FreeGroup.of hd.1)⁻¹) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      cases hd.2
      · simp only [Bool.false_eq_true, ite_false]; exact parHom_of_inv hd.1
      · simp only [ite_true]; exact parHom_of hd.1
    rw [hhd, ← ofAdd_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma wlen_mul_ne (v : F2) (i : Fin 2) (b : Bool) :
    let step : F2 := if b then FreeGroup.of i else (FreeGroup.of i)⁻¹
    wlen (v * step) ≠ wlen v := by
  intro step heq
  have h1 : parHom v = Multiplicative.ofAdd (wlen v : ZMod 2) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := v)]
    exact parHom_mk (FreeGroup.toWord v)
  have h2 : parHom (v * step) = Multiplicative.ofAdd (wlen (v * step) : ZMod 2) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := v * step)]
    exact parHom_mk (FreeGroup.toWord (v * step))
  have hstep : parHom step = Multiplicative.ofAdd (1 : ZMod 2) := by
    cases b
    · simp only [step, Bool.false_eq_true, ite_false]; exact parHom_of_inv i
    · simp only [step, ite_true]; exact parHom_of i
  have hmul : parHom (v * step) = Multiplicative.ofAdd ((wlen v : ZMod 2) + 1) := by
    rw [map_mul, h1, hstep, ← ofAdd_add]
  rw [h2, heq] at hmul
  have hadd := Multiplicative.ofAdd.injective hmul
  have h01 : (0 : ZMod 2) = 1 := by linear_combination hadd
  exact absurd h01 (by decide)

/-- At most one of the four neighbors `{v * a, v * a⁻¹, v * b, v * b⁻¹}` has `wlen ≤ wlen v`. -/
private lemma wlen_step_unique (v : F2) :
    ∀ (s₁ s₂ : Fin 2 × Bool), s₁ ≠ s₂ →
      let g : Fin 2 × Bool → F2 := fun p => if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹
      wlen (v * g s₁) ≤ wlen v → ¬ wlen (v * g s₂) ≤ wlen v := by
  intro s₁ s₂ hne g h1 h2
  have hred : ∀ (p : Fin 2 × Bool),
      wlen (v * g p) ≤ wlen v → (FreeGroup.toWord v).getLast? = some (p.1, !p.2) := by
    intro p hp
    have hmul : FreeGroup.toWord (v * g p) = FreeGroup.reduce (FreeGroup.toWord v ++ [(p.1, p.2)]) := by
      have hg : FreeGroup.toWord (g p) = [(p.1, p.2)] := by
        cases h : p.2 <;> simp [g, h, FreeGroup.toWord_of, FreeGroup.toWord_inv]
        rfl
      rw [FreeGroup.toWord_mul, hg]
    have hred_v : FreeGroup.IsReduced (FreeGroup.toWord v) :=
      FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_toWord v)
    cases hlast : (FreeGroup.toWord v).reverse with
    | nil =>
      have hv0 : FreeGroup.toWord v = [] := List.reverse_eq_nil_iff.mp hlast
      simp only [wlen, hmul, hv0, List.nil_append, FreeGroup.reduce_singleton, List.length_singleton,
        List.length_nil] at hp
      omega
    | cons hd tl =>
      have hv_eq : FreeGroup.toWord v = tl.reverse ++ [hd] := by
        have := congr_arg List.reverse hlast
        simpa using this
      by_cases hcancel : hd.1 = p.1 ∧ hd.2 = !p.2
      · rw [List.getLast?_eq_some_getLast (by rw [hv_eq]; simp)]
        have : (FreeGroup.toWord v).getLast (by rw [hv_eq]; simp) = hd := by
          simp [hv_eq]
        rw [this]
        rcases hd with ⟨a, b⟩
        simp only at hcancel
        rw [hcancel.1, hcancel.2]
      · have hpair_red : FreeGroup.IsReduced ([hd] ++ [(p.1, p.2)]) := by
          rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
          refine ⟨?_, FreeGroup.IsReduced.singleton⟩
          intro h1'
          cases hhd2 : hd.2 <;> cases hp2 : p.2 <;> simp_all
        have hfull_red : FreeGroup.IsReduced (FreeGroup.toWord v ++ [(p.1, p.2)]) := by
          rw [hv_eq]
          rw [hv_eq] at hred_v
          exact FreeGroup.IsReduced.append_overlap hred_v hpair_red (by simp)
        have hlen_eq : wlen (v * g p) = wlen v + 1 := by
          simp only [wlen, hmul, hfull_red.reduce_eq, List.length_append, List.length_singleton]
        omega
  have hl1 := hred s₁ h1
  have hl2 := hred s₂ h2
  have heq : (s₁.1, !s₁.2) = (s₂.1, !s₂.2) := Option.some.inj (hl1.symm.trans hl2)
  have h1' : s₁.1 = s₂.1 := (Prod.mk.inj heq).1
  have h2' : s₁.2 = s₂.2 := Bool.not_inj (Prod.mk.inj heq).2
  exact hne (Prod.ext h1' h2')

private def coloringFn : V → ZMod 5
  | (v, .z) => colZ v
  | (v, .yA) => if wlen v < wlen (v * genA) then colZ (v * genA) else colZ v
  | (v, .yB) => if wlen v < wlen (v * genB) then colZ (v * genB) else colZ v
  | (v, .tA k) => match k with | 0 => colZ v + 2 | 1 => colZ v + 3 | 2 => colZ v + 4
  | (v, .tB k) => match k with | 0 => colZ v + 1 | 1 => colZ v + 3 | 2 => colZ v + 4

private lemma zmod5_add_ne (x : ZMod 5) {a b : ZMod 5} (h : a ≠ b) : x + a ≠ x + b :=
  fun heq => h (add_left_cancel heq)

private lemma zmod5_self_ne_add (x : ZMod 5) {a : ZMod 5} (h : a ≠ 0) : x ≠ x + a :=
  fun heq => h (by linear_combination -heq)

private lemma zmod5_add_ne_self (x : ZMod 5) {a : ZMod 5} (h : a ≠ 0) : x + a ≠ x :=
  (zmod5_self_ne_add x h).symm

private lemma coloringFn_inc_cases (v : F2) :
    (coloringFn (inc v 0) = if wlen (v * genA) ≤ wlen v then colZ v else colZ v + 1) ∧
    (coloringFn (inc v 1) = if wlen (v * genA⁻¹) ≤ wlen v then colZ v else colZ v + 4) ∧
    (coloringFn (inc v 2) = if wlen (v * genB) ≤ wlen v then colZ v else colZ v + 2) ∧
    (coloringFn (inc v 3) = if wlen (v * genB⁻¹) ≤ wlen v then colZ v else colZ v + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [inc, coloringFn, colZ_mul_genA]
    split_ifs <;> first | rfl | omega
  · simp only [inc, coloringFn, inv_mul_cancel_right, colZ_mul_genA_inv]
    have hneq : wlen (v * genA⁻¹) ≠ wlen v := by simpa [genA] using wlen_mul_ne v 0 false
    split_ifs <;> first | rfl | omega
  · simp only [inc, coloringFn, colZ_mul_genB]
    split_ifs <;> first | rfl | omega
  · simp only [inc, coloringFn, inv_mul_cancel_right, colZ_mul_genB_inv]
    have hneq : wlen (v * genB⁻¹) ≠ wlen v := by simpa [genB] using wlen_mul_ne v 1 false
    split_ifs <;> first | rfl | omega

private lemma coloringFn_proper : ∀ {u w : V}, rel u w → coloringFn u ≠ coloringFn w := by
  intro u w h
  rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, i, j, hij, rfl, rfl⟩ |
    ⟨v, i, j, hij, rfl, rfl⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, rfl, hw⟩ | ⟨v, i, j, hij, rfl, rfl⟩
  · simp only [coloringFn, colZ_mul_genA]
    exact zmod5_self_ne_add _ (by decide)
  · simp only [coloringFn, colZ_mul_genB]
    exact zmod5_self_ne_add _ (by decide)
  · fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [coloringFn] <;> exact zmod5_add_ne _ (by decide)
  · fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [coloringFn] <;> exact zmod5_add_ne _ (by decide)
  · rcases hw with rfl | rfl | rfl
    · fin_cases i <;> simp only [coloringFn] <;> exact zmod5_add_ne_self _ (by decide)
    · fin_cases i <;> simp only [coloringFn, colZ_mul_genA] <;> exact zmod5_add_ne _ (by decide)
    · fin_cases i <;> simp only [coloringFn, colZ_mul_genA] <;> split_ifs <;>
      first | exact zmod5_add_ne _ (by decide) | exact zmod5_add_ne_self _ (by decide)
  · rcases hw with rfl | rfl | rfl
    · fin_cases i <;> simp only [coloringFn] <;> exact zmod5_add_ne_self _ (by decide)
    · fin_cases i <;> simp only [coloringFn, colZ_mul_genB] <;> exact zmod5_add_ne _ (by decide)
    · fin_cases i <;> simp only [coloringFn, colZ_mul_genB] <;> split_ifs <;>
      first | exact zmod5_add_ne _ (by decide) | exact zmod5_add_ne_self _ (by decide)
  · -- `K_4` on `inc v`: at most one of the four neighbors has `wlen ≤ wlen v`.
    obtain ⟨h0, h1, h2, h3⟩ := coloringFn_inc_cases v
    have hu := wlen_step_unique v
    have h01 : ¬ (wlen (v * genA) ≤ wlen v ∧ wlen (v * genA⁻¹) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (0, true) (0, false) (by decide) (by simpa [genA] using a) (by simpa [genA] using b)
    have h02 : ¬ (wlen (v * genA) ≤ wlen v ∧ wlen (v * genB) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (0, true) (1, true) (by decide) (by simpa [genA] using a) (by simpa [genB] using b)
    have h03 : ¬ (wlen (v * genA) ≤ wlen v ∧ wlen (v * genB⁻¹) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (0, true) (1, false) (by decide) (by simpa [genA] using a) (by simpa [genB] using b)
    have h12 : ¬ (wlen (v * genA⁻¹) ≤ wlen v ∧ wlen (v * genB) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (0, false) (1, true) (by decide) (by simpa [genA] using a) (by simpa [genB] using b)
    have h13 : ¬ (wlen (v * genA⁻¹) ≤ wlen v ∧ wlen (v * genB⁻¹) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (0, false) (1, false) (by decide) (by simpa [genA] using a) (by simpa [genB] using b)
    have h23 : ¬ (wlen (v * genB) ≤ wlen v ∧ wlen (v * genB⁻¹) ≤ wlen v) := fun ⟨a, b⟩ =>
      hu (1, true) (1, false) (by decide) (by simpa [genB] using a) (by simpa [genB] using b)
    have hpair_ne : ∀ {p q : Prop} [Decidable p] [Decidable q] {a b : ZMod 5},
        ¬ (p ∧ q) → a ≠ 0 → b ≠ 0 → a ≠ b →
        (if p then colZ v else colZ v + a) ≠ (if q then colZ v else colZ v + b) := by
      intro p q _ _ a b hnot ha hb hab
      split_ifs with hp hq
      · exact absurd ⟨hp, hq⟩ hnot
      · exact zmod5_self_ne_add _ hb
      · exact zmod5_add_ne_self _ ha
      · exact zmod5_add_ne _ hab
    have h01' : coloringFn (inc v 0) ≠ coloringFn (inc v 1) := by
      rw [h0, h1]; exact hpair_ne h01 (by decide) (by decide) (by decide)
    have h02' : coloringFn (inc v 0) ≠ coloringFn (inc v 2) := by
      rw [h0, h2]; exact hpair_ne h02 (by decide) (by decide) (by decide)
    have h03' : coloringFn (inc v 0) ≠ coloringFn (inc v 3) := by
      rw [h0, h3]; exact hpair_ne h03 (by decide) (by decide) (by decide)
    have h12' : coloringFn (inc v 1) ≠ coloringFn (inc v 2) := by
      rw [h1, h2]; exact hpair_ne h12 (by decide) (by decide) (by decide)
    have h13' : coloringFn (inc v 1) ≠ coloringFn (inc v 3) := by
      rw [h1, h3]; exact hpair_ne h13 (by decide) (by decide) (by decide)
    have h23' : coloringFn (inc v 2) ≠ coloringFn (inc v 3) := by
      rw [h2, h3]; exact hpair_ne h23 (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact h01'
    · exact h02'
    · exact h03'
    · exact h01'.symm
    · exact h12'
    · exact h13'
    · exact h02'.symm
    · exact h12'.symm
    · exact h23'
    · exact h03'.symm
    · exact h13'.symm
    · exact h23'.symm

private lemma Γ_colorable_five : Γ.Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk (fun p => (coloringFn p : Fin 5)) ?_⟩
  intro u w hadj
  rcases hadj.2 with h | h
  · exact coloringFn_proper h
  · exact (coloringFn_proper h).symm

private lemma Γ_not_colorable_lt_five {k : ℕ} (hk : k < 5) : ¬ Γ.Colorable k := by
  rintro ⟨C⟩
  let clique : Fin 5 → V
    | 0 => (1, .z)
    | 1 => (genA, .z)
    | 2 => (1, .tA 0)
    | 3 => (1, .tA 1)
    | 4 => (1, .tA 2)
  have hclique_adj : ∀ i j : Fin 5, i ≠ j → Γ.Adj (clique i) (clique j) := by
    intro i j hij
    have h1a : ((1 : F2), Slot.z) ≠ (genA, Slot.z) := by simp [genA_ne_one.symm]
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [clique]
    · exact adj_of_rel h1a (Or.inl ⟨1, rfl, by simp⟩)
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩)))))).symm
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩)))))).symm
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩)))))).symm
    · exact (adj_of_rel h1a (Or.inl ⟨1, rfl, by simp⟩)).symm
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
    · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 0, 1, by decide, rfl, rfl⟩)))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 0, 2, by decide, rfl, rfl⟩)))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 1, 0, by decide, rfl, rfl⟩)))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 1, 2, by decide, rfl, rfl⟩)))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩)))))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 2, 0, by decide, rfl, rfl⟩)))
    · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 2, 1, by decide, rfl, rfl⟩)))
  have hinj : Function.Injective (fun i : Fin 5 => C (clique i)) := fun i j hij => by
    by_contra hne
    exact C.valid (hclique_adj i j hne) hij
  have hle : Fintype.card (Fin 5) ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

private lemma Γ_chromaticNumber_eq_five : Γ.chromaticNumber = (5 : ℕ) := by
  apply le_antisymm
  · exact Γ_colorable_five.chromaticNumber_le
  · refine le_iInf fun k => le_iInf fun hk => ?_
    by_contra hlt
    exact Γ_not_colorable_lt_five (by exact_mod_cast not_le.mp hlt) hk

/-! ### Measure-theoretic contradiction -/

private lemma disproof_proof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro hmain
  obtain ⟨μ, hμ_univ, hμ_imp, hμ_inv⟩ :=
    hmain V Γ 5 Γ_connected Γ_chromaticNumber_eq_five Γ_bounded_valence Γ_cocompact
  letI : MeasurableSpace (V → Fin 5) := borel (V → Fin 5)
  haveI : BorelSpace (V → Fin 5) := ⟨rfl⟩
  let Imp : Set (V → Fin 5) := {c | ∃ u v, Γ.Adj u v ∧ c u = c v}
  have hEq_meas : ∀ u w : V, MeasurableSet {c : V → Fin 5 | c u = c w} := by
    intro u w
    have hcont : Continuous (fun c : V → Fin 5 => (c u, c w)) :=
      (continuous_apply u).prodMk (continuous_apply w)
    have hopen : IsOpen {c : V → Fin 5 | c u = c w} := by
      change IsOpen ((fun c : V → Fin 5 => (c u, c w)) ⁻¹' {p : Fin 5 × Fin 5 | p.1 = p.2})
      exact (isOpen_discrete _).preimage hcont
    exact hopen.measurableSet
  let E : Fin 4 → Set (V → Fin 5) := fun i => {c : V → Fin 5 | c (inc 1 i) = c (1, .z)}
  let FA : Set (V → Fin 5) := {c : V → Fin 5 | c (1, .yA) = c (genA, .z)}
  let FB : Set (V → Fin 5) := {c : V → Fin 5 | c (1, .yB) = c (genB, .z)}
  -- 1. `μ (E 0) + μ (E 1) + μ (E 2) + μ (E 3) ≤ 1` (since `E i` are pairwise disjoint off `Imp`).
  have hdisj_sum : ∑ i : Fin 4, μ (E i) ≤ 1 := by
    let E' : Fin 4 → Set (V → Fin 5) := fun i => E i \ Imp
    have hE_eq : ∀ i : Fin 4, μ (E i) ≤ μ (E' i) := by
      intro i
      have hsub : E i ⊆ E' i ∪ Imp := fun c hc => by
        by_cases h : c ∈ Imp
        · exact Or.inr h
        · exact Or.inl ⟨hc, h⟩
      calc μ (E i) ≤ μ (E' i ∪ Imp) := measure_mono hsub
        _ ≤ μ (E' i) + μ Imp := measure_union_le _ _
        _ = μ (E' i) := by rw [hμ_imp, add_zero]
    have hpair : Pairwise (Function.onFun Disjoint E') := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro c ⟨hci, hni⟩ ⟨hcj, _⟩
      apply hni
      refine ⟨inc 1 i, inc 1 j, ?_, hci.trans hcj.symm⟩
      exact adj_of_rel (fun h => hij (inc_injective 1 h))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, i, j, hij, rfl, rfl⟩))))))
    -- Measure of disjoint union of `E' i` (via `E i` measurable and `Imp` null).
    have hsub_meas : ∀ (i : Fin 4), μ (E i) ≤ μ (E i \ ⋃ (j : Fin 4) (_ : j < i), E j) := by
      intro i
      have hsub : E i ⊆ (E i \ ⋃ (j : Fin 4) (_ : j < i), E j) ∪ Imp := by
        intro c hci
        by_cases h : c ∈ Imp
        · exact Or.inr h
        · left
          refine ⟨hci, ?_⟩
          simp only [Set.mem_iUnion]
          rintro ⟨j, hji, hcj⟩
          exact Set.disjoint_left.mp (hpair (ne_of_gt hji)) ⟨hci, h⟩ ⟨hcj, h⟩
      calc μ (E i) ≤ μ ((E i \ ⋃ (j : Fin 4) (_ : j < i), E j) ∪ Imp) := measure_mono hsub
        _ ≤ μ (E i \ ⋃ (j : Fin 4) (_ : j < i), E j) + μ Imp := measure_union_le _ _
        _ = μ (E i \ ⋃ (j : Fin 4) (_ : j < i), E j) := by rw [hμ_imp, add_zero]
    let D : Fin 4 → Set (V → Fin 5) := fun i => E i \ ⋃ (j : Fin 4) (_ : j < i), E j
    have hD_meas : ∀ i : Fin 4, MeasurableSet (D i) := fun i =>
      (hEq_meas _ _).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hEq_meas _ _)
    have hD_disj : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro c hci hcj
      exact hcj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hci.1⟩⟩)
    calc ∑ i : Fin 4, μ (E i) ≤ ∑ i : Fin 4, μ (D i) := Finset.sum_le_sum fun i _ => hsub_meas i
      _ = μ (⋃ i : Fin 4, D i) := by rw [measure_iUnion hD_disj hD_meas, tsum_fintype]
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hμ_univ
  -- 2. `1 ≤ μ (E 0) + μ FA` and `1 ≤ μ (E 2) + μ FB`.
  have hcovA : 1 ≤ μ (E 0) + μ FA := by
    have hsub : (Set.univ : Set (V → Fin 5)) ⊆ E 0 ∪ FA ∪ Imp := by
      intro c _
      by_cases h : c ∈ Imp
      · exact Or.inr h
      · left
        -- The 5 vertices `(1,.z), (genA,.z), (1,.tA 0), (1,.tA 1), (1,.tA 2)` form a `K_5`,
        -- and `(1,.yA)` is adjacent to all three `(1,.tA k)`.
        have hadj_t : ∀ k : Fin 3, c (1, .yA) ≠ c (1, .tA k) := fun k heq =>
          h ⟨(1, .tA k), (1, .yA),
            adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, k, rfl, Or.inr (Or.inr rfl)⟩))))),
            heq.symm⟩
        have hclique_ne : ∀ (a b : Fin 5), a ≠ b →
            let f : Fin 5 → V := ![((1 : F2), .z), (genA, .z), (1, .tA 0), (1, .tA 1), (1, .tA 2)]
            c (f a) ≠ c (f b) := by
          intro a b hab f heq
          apply h
          refine ⟨f a, f b, ?_, heq⟩
          have h1a : ((1 : F2), Slot.z) ≠ (genA, Slot.z) := by simp [genA_ne_one.symm]
          fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact adj_of_rel h1a (Or.inl ⟨1, rfl, by simp⟩)
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩)))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩)))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩)))))).symm
          · exact (adj_of_rel h1a (Or.inl ⟨1, rfl, by simp⟩)).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩)))))).symm
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 0, 1, by decide, rfl, rfl⟩)))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 0, 2, by decide, rfl, rfl⟩)))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 1, 0, by decide, rfl, rfl⟩)))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 1, 2, by decide, rfl, rfl⟩)))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩)))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 2, 0, by decide, rfl, rfl⟩)))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inl ⟨1, 2, 1, by decide, rfl, rfl⟩)))
        let g : Fin 5 → Fin 5 := fun a => c (![((1 : F2), .z), (genA, .z), (1, .tA 0), (1, .tA 1), (1, .tA 2)] a)
        have hsurj : Function.Surjective g := Finite.surjective_of_injective fun a b hab => by
          by_contra hne; exact hclique_ne a b hne hab
        obtain ⟨a, ha⟩ := hsurj (c (1, .yA))
        fin_cases a
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
        · exact absurd ha.symm (hadj_t 0)
        · exact absurd ha.symm (hadj_t 1)
        · exact absurd ha.symm (hadj_t 2)
    calc (1 : ℝ≥0∞) = μ Set.univ := hμ_univ.symm
      _ ≤ μ (E 0 ∪ FA ∪ Imp) := measure_mono hsub
      _ ≤ μ (E 0 ∪ FA) + μ Imp := measure_union_le _ _
      _ ≤ μ (E 0) + μ FA + μ Imp := add_le_add (measure_union_le _ _) le_rfl
      _ = μ (E 0) + μ FA := by rw [hμ_imp, add_zero]
  have hcovB : 1 ≤ μ (E 2) + μ FB := by
    have hsub : (Set.univ : Set (V → Fin 5)) ⊆ E 2 ∪ FB ∪ Imp := by
      intro c _
      by_cases h : c ∈ Imp
      · exact Or.inr h
      · left
        have hadj_t : ∀ k : Fin 3, c (1, .yB) ≠ c (1, .tB k) := fun k heq =>
          h ⟨(1, .tB k), (1, .yB),
            adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, k, rfl, Or.inr (Or.inr rfl)⟩)))))),
            heq.symm⟩
        have hclique_ne : ∀ (a b : Fin 5), a ≠ b →
            let f : Fin 5 → V := ![((1 : F2), .z), (genB, .z), (1, .tB 0), (1, .tB 1), (1, .tB 2)]
            c (f a) ≠ c (f b) := by
          intro a b hab f heq
          apply h
          refine ⟨f a, f b, ?_, heq⟩
          have h1b : ((1 : F2), Slot.z) ≠ (genB, Slot.z) := by simp [genB_ne_one.symm]
          fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact adj_of_rel h1b (Or.inr (Or.inl ⟨1, rfl, by simp⟩))
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩))))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩))))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩))))))).symm
          · exact (adj_of_rel h1b (Or.inr (Or.inl ⟨1, rfl, by simp⟩))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩))))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩))))))).symm
          · exact (adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩))))))).symm
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inl rfl⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, Or.inr (Or.inl (by simp))⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, 1, by decide, rfl, rfl⟩))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, 2, by decide, rfl, rfl⟩))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inl rfl⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, rfl, Or.inr (Or.inl (by simp))⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, 0, by decide, rfl, rfl⟩))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, 2, by decide, rfl, rfl⟩))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inl rfl⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, rfl, Or.inr (Or.inl (by simp))⟩))))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, 0, by decide, rfl, rfl⟩))))
          · exact adj_of_rel (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 2, 1, by decide, rfl, rfl⟩))))
        let g : Fin 5 → Fin 5 := fun a => c (![((1 : F2), .z), (genB, .z), (1, .tB 0), (1, .tB 1), (1, .tB 2)] a)
        have hsurj : Function.Surjective g := Finite.surjective_of_injective fun a b hab => by
          by_contra hne; exact hclique_ne a b hne hab
        obtain ⟨a, ha⟩ := hsurj (c (1, .yB))
        fin_cases a
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
        · exact absurd ha.symm (hadj_t 0)
        · exact absurd ha.symm (hadj_t 1)
        · exact absurd ha.symm (hadj_t 2)
    calc (1 : ℝ≥0∞) = μ Set.univ := hμ_univ.symm
      _ ≤ μ (E 2 ∪ FB ∪ Imp) := measure_mono hsub
      _ ≤ μ (E 2 ∪ FB) + μ Imp := measure_union_le _ _
      _ ≤ μ (E 2) + μ FB + μ Imp := add_le_add (measure_union_le _ _) le_rfl
      _ = μ (E 2) + μ FB := by rw [hμ_imp, add_zero]
  -- 3. Automorphism invariance gives `μ FA = μ (E 1)` and `μ FB = μ (E 3)`.
  have hFA_eq : μ FA = μ (E 1) := by
    have hcont : Continuous (fun c : V → Fin 5 => c ∘ (autOf genA⁻¹)) :=
      continuous_pi fun v => continuous_apply (autOf genA⁻¹ v)
    have hmap := hμ_inv (autOf genA⁻¹)
    have h1 : μ FA = (Measure.map (fun c : V → Fin 5 => c ∘ (autOf genA⁻¹)) μ) FA := by
      rw [hmap]
    rw [h1, Measure.map_apply hcont.measurable (hEq_meas _ _)]
    congr 1
    ext c
    simp [FA, E, inc, autOf, leftMul]
  have hFB_eq : μ FB = μ (E 3) := by
    have hcont : Continuous (fun c : V → Fin 5 => c ∘ (autOf genB⁻¹)) :=
      continuous_pi fun v => continuous_apply (autOf genB⁻¹ v)
    have hmap := hμ_inv (autOf genB⁻¹)
    have h1 : μ FB = (Measure.map (fun c : V → Fin 5 => c ∘ (autOf genB⁻¹)) μ) FB := by
      rw [hmap]
    rw [h1, Measure.map_apply hcont.measurable (hEq_meas _ _)]
    congr 1
    ext c
    simp [FB, E, inc, autOf, leftMul]
  -- 4. Combine: `2 ≤ μ (E 0) + μ (E 1) + μ (E 2) + μ (E 3) ≤ 1`, contradiction!
  rw [hFA_eq] at hcovA
  rw [hFB_eq] at hcovB
  have hsum4 : ∑ i : Fin 4, μ (E i) = (μ (E 0) + μ (E 1)) + (μ (E 2) + μ (E 3)) := by
    rw [Fin.sum_univ_four]; ac_rfl
  rw [hsum4] at hdisj_sum
  have h2le1 : (2 : ℝ≥0∞) ≤ 1 := calc
    (2 : ℝ≥0∞) = 1 + 1 := by norm_num
    _ ≤ (μ (E 0) + μ (E 1)) + (μ (E 2) + μ (E 3)) := add_le_add hcovA hcovB
    _ ≤ 1 := hdisj_sum
  exact absurd h2le1 (by norm_num)

end MO483588Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) :=
  MO483588Proof.disproof_proof

