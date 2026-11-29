import OMAStatements.S_mo_480028
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi

/-!
Sharp lower bound on the number of points in the set of pairwise products of binary
coordinates lying outside a hyperplane over GF(2), together with a matching example.
-/

open OMA.S_mo_480028

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · contradiction
  · rfl

private lemma zmod2_mul_eq_one {x y : ZMod 2} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  have hx : x ≠ 0 := by intro hx0; rw [hx0, zero_mul] at h; exact zero_ne_one h
  have hy : y ≠ 0 := by intro hy0; rw [hy0, mul_zero] at h; exact zero_ne_one h
  exact ⟨zmod2_eq_one_of_ne_zero hx, zmod2_eq_one_of_ne_zero hy⟩

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma products_inj_of_ne_zero {n : ℕ} {x₁ x₂ : Fin n → ZMod 2}
    (hx₁ : products x₁ ≠ 0) (heq : products x₁ = products x₂) : x₁ = x₂ := by
  have hex : ∃ e : Edge n, products x₁ e ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₁ (funext h)
  obtain ⟨e, he⟩ := hex
  have he₁ : x₁ e.val.1 * x₁ e.val.2 = 1 := zmod2_eq_one_of_ne_zero he
  have he₂ : x₂ e.val.1 * x₂ e.val.2 = 1 := by
    rw [← products, ← heq]
    exact he₁
  obtain ⟨ha₁, _⟩ := zmod2_mul_eq_one he₁
  obtain ⟨ha₂, _⟩ := zmod2_mul_eq_one he₂
  funext i
  rcases lt_trichotomy i e.val.1 with hi | rfl | hi
  · let e' : Edge n := ⟨(i, e.val.1), hi⟩
    have h := congrFun heq e'
    dsimp [products, e'] at h
    rw [ha₁, ha₂, mul_one, mul_one] at h
    exact h
  · rw [ha₁, ha₂]
  · let e' : Edge n := ⟨(e.val.1, i), hi⟩
    have h := congrFun heq e'
    dsimp [products, e'] at h
    rw [ha₁, ha₂, one_mul, one_mul] at h
    exact h

private lemma card_productSet_filter_ne_zero {n : ℕ}
    (L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ((productSet n).filter (fun y => L y ≠ 0)).card =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => L (products x) ≠ 0)).card := by
  have himg : (productSet n).filter (fun y => L y ≠ 0) =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => L (products x) ≠ 0)).image products := by
    ext y
    simp only [productSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hy⟩
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
  rw [himg, Finset.card_image_of_injOn]
  intro x₁ hx₁ x₂ _ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
  have hne : products x₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₁
    exact hx₁ rfl
  exact products_inj_of_ne_zero hne heq

private lemma exists_edge_single_eq_one {n : ℕ}
    (L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∃ e : Edge n, L (Pi.single e 1) = 1 := by
  by_contra h
  push Not at h
  have hzero : ∀ e : Edge n, L (Pi.single e 1) = 0 := by
    intro e
    by_contra h0
    exact h e (zmod2_eq_one_of_ne_zero h0)
  apply hL
  refine LinearMap.ext fun y => ?_
  have hy : y = ∑ e : Edge n, y e • Pi.single e (1 : ZMod 2) := by
    ext e
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, map_sum]
  simp [map_smul, hzero]

private def extend {n : ℕ} {a b : Fin n}
    (z : {i : Fin n // i ≠ a ∧ i ≠ b} → ZMod 2) (u v : ZMod 2) (i : Fin n) : ZMod 2 :=
  if ha : i = a then u else if hb : i = b then v else z ⟨i, ha, hb⟩

private lemma extend_left {n : ℕ} {a b : Fin n}
    (z : {i : Fin n // i ≠ a ∧ i ≠ b} → ZMod 2) (u v : ZMod 2) :
    extend z u v a = u := by
  simp [extend]

private lemma extend_right {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (z : {i : Fin n // i ≠ a ∧ i ≠ b} → ZMod 2) (u v : ZMod 2) :
    extend z u v b = v := by
  simp [extend, hab.symm]

private lemma extend_other {n : ℕ} {a b : Fin n}
    (z : {i : Fin n // i ≠ a ∧ i ≠ b} → ZMod 2) (u v : ZMod 2)
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) :
    extend z u v i = z ⟨i, hia, hib⟩ := by
  simp [extend, hia, hib]

private lemma extend_products_sum {n : ℕ} {e₀ : Edge n}
    (z : {i : Fin n // i ≠ e₀.val.1 ∧ i ≠ e₀.val.2} → ZMod 2) :
    products (extend z 0 0) + products (extend z 1 0) +
      products (extend z 0 1) + products (extend z 1 1) = Pi.single e₀ 1 := by
  ext e
  simp only [Pi.add_apply, products, Pi.single_apply]
  have hab : e₀.val.1 < e₀.val.2 := e₀.property
  have hij : e.val.1 < e.val.2 := e.property
  by_cases h1a : e.val.1 = e₀.val.1
  · by_cases h2b : e.val.2 = e₀.val.2
    · have he : e = e₀ := Subtype.ext (Prod.ext h1a h2b)
      rw [h1a, h2b, if_pos he]
      simp [extend_left, extend_right hab.ne]
    · have h2a : e.val.2 ≠ e₀.val.1 := by omega
      have he : e ≠ e₀ := fun h => h2b (by rw [h])
      rw [h1a, if_neg he]
      simp [extend_left, extend_other z _ _ h2a h2b, zmod2_add_self]
  · by_cases h1b : e.val.1 = e₀.val.2
    · have h2a : e.val.2 ≠ e₀.val.1 := by omega
      have h2b : e.val.2 ≠ e₀.val.2 := by omega
      have he : e ≠ e₀ := fun h => h1a (by rw [h])
      rw [h1b, if_neg he]
      simp [extend_right hab.ne, extend_other z _ _ h2a h2b, zmod2_add_self]
    · by_cases h2a : e.val.2 = e₀.val.1
      · have he : e ≠ e₀ := fun h => h1a (by rw [h])
        rw [h2a, if_neg he]
        simp [extend_left, extend_other z _ _ h1a h1b, zmod2_add_self]
      · by_cases h2b : e.val.2 = e₀.val.2
        · have he : e ≠ e₀ := fun h => h1a (by rw [h])
          rw [h2b, if_neg he]
          simp [extend_right hab.ne, extend_other z _ _ h1a h1b, zmod2_add_self]
        · have he : e ≠ e₀ := fun h => h1a (by rw [h])
          rw [if_neg he]
          simp [extend_other z _ _ h1a h1b, extend_other z _ _ h2a h2b, zmod2_add_self]

private lemma card_compl_pair_fun {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Fintype.card ({i : Fin n // i ≠ a ∧ i ≠ b} → ZMod 2) = 2 ^ (n - 2) := by
  rw [Fintype.card_fun, ZMod.card]
  congr 1
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun i : Fin n => i ≠ a ∧ i ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext i
    simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ,
    Fintype.card_fin]
  · omega
  · exact Finset.mem_univ a
  · exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩

theorem OMA.solution : type_of% @OMA.S_mo_480028.main := by
  constructor
  · intro n L hL
    have hsplit := Finset.card_filter_add_card_filter_not (s := productSet n) (p := fun y => L y = 0)
    rw [← hsplit, card_productSet_filter_ne_zero]
    apply Nat.add_le_add_left
    obtain ⟨e₀, he₀⟩ := exists_edge_single_eq_one L hL
    have hab : e₀.val.1 ≠ e₀.val.2 := e₀.property.ne
    rw [← card_compl_pair_fun hab, ← Finset.card_univ]
    refine Finset.card_le_card_of_surjOn (fun (x : Fin n → ZMod 2) i => x i.val) ?_
    intro z _
    have hsum : L (products (extend z 0 0)) + L (products (extend z 1 0)) +
        L (products (extend z 0 1)) + L (products (extend z 1 1)) = 1 := by
      rw [← map_add, ← map_add, ← map_add, extend_products_sum, he₀]
    have hproj : ∀ u v : ZMod 2,
        (fun i : {i : Fin n // i ≠ e₀.val.1 ∧ i ≠ e₀.val.2} => extend z u v i.val) = z := by
      intro u v
      ext i
      exact extend_other z u v i.property.1 i.property.2
    by_cases h00 : L (products (extend z 0 0)) ≠ 0
    · exact ⟨extend z 0 0, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00⟩), hproj 0 0⟩
    · by_cases h10 : L (products (extend z 1 0)) ≠ 0
      · exact ⟨extend z 1 0, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩), hproj 1 0⟩
      · by_cases h01 : L (products (extend z 0 1)) ≠ 0
        · exact ⟨extend z 0 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩), hproj 0 1⟩
        · have h11 : L (products (extend z 1 1)) ≠ 0 := by
            push Not at h00 h10 h01
            rw [h00, h10, h01] at hsum
            simp only [zero_add] at hsum
            rw [hsum]
            decide
          exact ⟨extend z 1 1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11⟩), hproj 1 1⟩
  · intro n hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a < b := Nat.zero_lt_one
    let e₀ : Edge n := ⟨(a, b), hab⟩
    let L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => y e₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨L, ?_, ?_⟩
    · intro h0
      have h1 : L (Pi.single e₀ 1) = 1 := by simp [L]
      rw [h0] at h1
      exact zero_ne_one h1
    · have hsplit := Finset.card_filter_add_card_filter_not (s := productSet n) (p := fun y => L y = 0)
      rw [← hsplit, card_productSet_filter_ne_zero]
      congr 1
      rw [← card_compl_pair_fun hab.ne, ← Finset.card_univ]
      refine Finset.card_bij (fun z _ => extend z 1 1) ?_ ?_ ?_
      · intro z _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show extend z 1 1 a * extend z 1 1 b ≠ 0
        rw [extend_left, extend_right hab.ne, mul_one]
        decide
      · intro z₁ _ z₂ _ heq
        ext i
        have h := congrFun heq i.val
        simpa [extend_other _ _ _ i.property.1 i.property.2] using h
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hmul : x a * x b ≠ 0 := hx.2
        obtain ⟨ha, hb⟩ := zmod2_mul_eq_one (zmod2_eq_one_of_ne_zero hmul)
        refine ⟨fun i => x i.val, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hia : i = a
        · rw [hia, extend_left, ha]
        · by_cases hib : i = b
          · rw [hib, extend_right hab.ne, hb]
          · rw [extend_other _ _ _ hia hib]
