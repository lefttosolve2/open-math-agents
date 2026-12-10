import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2

-- Reduction LatinSquare.latinSquareNearTransversal.R2.H1.R1 of step LatinSquare.latinSquareNearTransversal.R2.H1
-- Credit: @AscentSB

/-!
# Near transversals of group tables, split along Hall–Paige

The step asks for `n²` near transversals of a group-based Latin square covering each cell at most
`n - 1` times. `main` proves that one near transversal `(ρ k, σ k)` of the group table suffices:
its two-sided translates `(a * ρ k, σ k * b)` form the family, and a cell lies in at most one
translate for each `k`. It also proves the odd-order case, where `x ↦ x * x` is injective.

What remains is the existence of one near transversal in an even-order group, split as in the
Hall–Paige theorem:
* `H1`: the Sylow 2-subgroup is cyclic (Goddyn and Halász, *All group-based latin squares possess
  near transversals*, J. Combin. Des. 28 (2020)).
* `H2`: no Sylow 2-subgroup is cyclic, and then the group has a complete mapping
  (Hall–Paige conjecture, proved by Wilcox, Evans and Bray).
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1

open Finset

/-- Groups of even order with a cyclic Sylow 2-subgroup have a near transversal. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 2 ∣ Fintype.card G → (∃ P : Sylow 2 G, IsCyclic P) →
    ∃ ρ σ : Fin (Fintype.card G - 1) → G, Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun k => ρ k * σ k)

/-- Groups with no cyclic Sylow 2-subgroup have a complete mapping. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∀ P : Sylow 2 G, ¬ IsCyclic P) →
    ∃ φ : G → G, Function.Injective φ ∧ Function.Injective (fun x => x * φ x)

lemma sq_injective_of_odd {G : Type} [Group G] [Fintype G] (hodd : ¬ 2 ∣ Fintype.card G) :
    Function.Injective (fun x : G => x * x) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card G = 2 * m + 1 := ⟨Fintype.card G / 2, by omega⟩
  have key : ∀ x : G, x = (x * x) ^ (m + 1) := by
    intro x
    have h1 : x ^ Fintype.card G = 1 := pow_card_eq_one
    rw [← sq, ← pow_mul, show 2 * (m + 1) = Fintype.card G + 1 by omega, pow_succ, h1, one_mul]
  intro x y hxy
  rw [key x, key y]
  exact congrArg (· ^ (m + 1)) hxy

lemma near_of_complete {G : Type} [Group G] [Fintype G] (φ : G → G) (hφ : Function.Injective φ)
    (hmul : Function.Injective (fun x => x * φ x)) :
    ∃ ρ σ : Fin (Fintype.card G - 1) → G, Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun k => ρ k * σ k) := by
  classical
  let e := (Fintype.equivFin G).symm
  let ρ : Fin (Fintype.card G - 1) → G := fun k => e (Fin.castLE (Nat.sub_le _ _) k)
  have hρ : Function.Injective ρ := e.injective.comp (Fin.castLE_injective _)
  exact ⟨ρ, fun k => φ (ρ k), hρ, hφ.comp hρ, hmul.comp hρ⟩

lemma near_cast {G : Type} [Group G] {m m' : ℕ} (hm : m = m')
    (h : ∃ ρ σ : Fin m → G, Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun k => ρ k * σ k)) :
    ∃ ρ σ : Fin m' → G, Function.Injective ρ ∧ Function.Injective σ ∧
      Function.Injective (fun k => ρ k * σ k) := by
  subst hm; exact h

lemma inj_on_image {α β γ : Type} [Fintype α] [DecidableEq β] (c : α → β) (P : β → γ)
    (hP : Function.Injective (P ∘ c)) :
    Function.Injective (fun x : (univ.image c : Finset β) => P x.val) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  obtain ⟨l, -, rfl⟩ := mem_image.mp hy
  have := hP hxy
  subst this
  rfl

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2.H1 := by
  classical
  intro h1 h2 n T hn hgb
  obtain ⟨G, _, f, g, h, hT⟩ := hgb
  letI : Fintype G := Fintype.ofEquiv _ f
  have hcard : Fintype.card G = n := by
    rw [← Fintype.card_congr f, Fintype.card_fin]
  -- one near transversal of the group table
  obtain ⟨ρ, σ, hρ, hσ, hρσ⟩ : ∃ ρ σ : Fin (n - 1) → G, Function.Injective ρ ∧
      Function.Injective σ ∧ Function.Injective (fun k => ρ k * σ k) := by
    apply near_cast (m := Fintype.card G - 1) (by rw [hcard])
    by_cases hev : 2 ∣ Fintype.card G
    · by_cases hcyc : ∃ P : Sylow 2 G, IsCyclic P
      · exact h1 G hev hcyc
      · simp only [not_exists] at hcyc
        obtain ⟨φ, hφ, hmul⟩ := h2 G hcyc
        exact near_of_complete φ hφ hmul
    · exact near_of_complete id Function.injective_id (sq_injective_of_odd hev)
  -- the translates
  let e2 : Fin (n * n) ≃ G × G := finProdFinEquiv.symm.trans (f.prodCongr f)
  let cell : G × G → Fin (n - 1) → Fin n × Fin n :=
    fun p k => (f.symm (p.1 * ρ k), g.symm (σ k * p.2))
  have cell_inj : ∀ p, Function.Injective (cell p) := by
    intro p k l hkl
    have h' := congrArg Prod.fst hkl
    simp only [cell, Equiv.apply_eq_iff_eq, mul_right_inj] at h'
    exact hρ h'
  have cell_eq : ∀ p q k, cell p k = cell q k → p = q := by
    intro p q k hpq
    simp only [cell, Prod.mk.injEq, Equiv.apply_eq_iff_eq, mul_left_inj, mul_right_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  refine ⟨fun m => univ.image (cell (e2 m)), fun m => ⟨?_, ?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [card_image_of_injective _ (cell_inj _), card_univ, Fintype.card_fin]
  · exact inj_on_image (cell (e2 m)) Prod.fst (fun k l hkl => cell_inj _ (by
      have : (f.symm ((e2 m).1 * ρ k)) = f.symm ((e2 m).1 * ρ l) := hkl
      simp only [cell, Prod.mk.injEq]
      refine ⟨this, ?_⟩
      simp only [Equiv.apply_eq_iff_eq, mul_right_inj] at this
      rw [hρ this]))
  · exact inj_on_image (cell (e2 m)) Prod.snd (fun k l hkl => by
      have : g.symm (σ k * (e2 m).2) = g.symm (σ l * (e2 m).2) := hkl
      simp only [Equiv.apply_eq_iff_eq, mul_left_inj] at this
      exact hσ this)
  · exact inj_on_image (cell (e2 m)) (fun c => T.mat c.1 c.2) (fun k l hkl => by
      have hkl' : T.mat (cell (e2 m) k).1 (cell (e2 m) k).2 =
          T.mat (cell (e2 m) l).1 (cell (e2 m) l).2 := hkl
      have := congrArg h hkl'
      simp only [hT, cell, Equiv.apply_symm_apply] at this
      have h3 : ρ k * σ k = ρ l * σ l := by
        have := mul_left_cancel (a := (e2 m).1) (by simpa only [mul_assoc] using this)
        simpa only [mul_assoc] using mul_right_cancel (b := (e2 m).2) (by simpa only [mul_assoc] using this)
      exact hρσ h3)
  · -- each cell lies in at most one translate for each k
    have bound : ∀ m, (if x ∈ univ.image (cell (e2 m)) then 1 else 0) ≤
        ∑ k : Fin (n - 1), (if cell (e2 m) k = x then 1 else 0) := by
      intro m
      split_ifs with hx
      · obtain ⟨k, -, hk⟩ := mem_image.mp hx
        exact (Finset.single_le_sum (f := fun k => if cell (e2 m) k = x then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ k)).trans' (by simp [hk])
      · exact Nat.zero_le _
    calc (∑ m : Fin (n * n), if x ∈ univ.image (cell (e2 m)) then 1 else 0)
        ≤ ∑ m : Fin (n * n), ∑ k : Fin (n - 1), (if cell (e2 m) k = x then 1 else 0) :=
          sum_le_sum fun m _ => bound m
      _ = ∑ k : Fin (n - 1), ∑ m : Fin (n * n), (if cell (e2 m) k = x then 1 else 0) := sum_comm
      _ ≤ ∑ _k : Fin (n - 1), 1 := by
          apply sum_le_sum
          intro k _
          rw [← card_filter]
          apply card_le_one.mpr
          intro a ha b hb
          simp only [mem_filter, mem_univ, true_and] at ha hb
          exact e2.injective (cell_eq _ _ k (ha.trans hb.symm))
      _ = n - 1 := by simp

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
