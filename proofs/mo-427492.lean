import OMAStatements.S_mo_427492
import Mathlib

open OMA.S_mo_427492
open scoped Pointwise

namespace MO427492

variable {d : ℕ}

theorem cost_cons (w : Lattice d → ℕ) (a : Lattice d) (v : List (Lattice d)) :
    Cost w (a :: v) = w a + Cost w v := by
  simp [Cost]

theorem cost_append (w : Lattice d → ℕ) (u v : List (Lattice d)) :
    Cost w (u ++ v) = Cost w u + Cost w v := by
  simp [Cost]

theorem spec (w : Lattice d → ℕ) (x : Lattice d) : Attains w x (shortest w x) := by
  classical
  unfold shortest
  convert Nat.find_spec (exists_cost w x)

theorem min' (w : Lattice d → ℕ) (x : Lattice d) (n : ℕ) (h : Attains w x n) :
    shortest w x ≤ n := by
  classical
  unfold shortest
  convert Nat.find_min' (exists_cost w x) h

theorem le_w (w : Lattice d → ℕ) (x : Lattice d) : shortest w x ≤ w x :=
  min' w x _ ⟨[x], by simp, by simp [Cost]⟩

theorem zero (w : Lattice d → ℕ) : shortest w 0 = 0 :=
  Nat.le_zero.mp (min' w 0 0 ⟨[], by simp, by simp [Cost]⟩)

theorem sum_map_neg' (l : List (Lattice d)) : (l.map (fun a => -a)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

theorem neg_le (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) (x : Lattice d) :
    shortest w (-x) ≤ shortest w x := by
  obtain ⟨v, hv, hc⟩ := spec w x
  apply min' w (-x) _ ⟨v.map (fun a => -a), ?_, ?_⟩
  · rw [sum_map_neg', hv]
  · rw [← hc]; unfold Cost; rw [List.map_map]
    congr 1
    exact List.map_congr_left fun a _ => hw a

theorem neg_eq (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) (x : Lattice d) :
    shortest w (-x) = shortest w x := by
  apply le_antisymm (neg_le w hw x)
  have := neg_le w hw (-x)
  rwa [neg_neg] at this

theorem add_le (w : Lattice d → ℕ) (x y : Lattice d) :
    shortest w (x + y) ≤ shortest w x + shortest w y := by
  obtain ⟨u, hu, hcu⟩ := spec w x
  obtain ⟨v, hv, hcv⟩ := spec w y
  exact min' w _ _ ⟨u ++ v, by rw [List.sum_append, hu, hv], by rw [cost_append, hcu, hcv]⟩

theorem length_le (ℓ : Lattice d → ℕ) (h : IsLength ℓ) (v : List (Lattice d)) :
    ℓ v.sum ≤ Cost ℓ v := by
  induction v with
  | nil => simp [Cost, h.1]
  | cons a v ih =>
    rw [List.sum_cons, cost_cons]
    exact (h.2.2 a v.sum).trans (Nat.add_le_add_left ih _)

theorem part1 (ℓ : Lattice d → ℕ) : IsLength ℓ ↔
    ∃ w : Lattice d → ℕ, (∀ x, w (-x) = w x) ∧ ℓ = shortest w := by
  constructor
  · intro h
    refine ⟨ℓ, h.2.1, ?_⟩
    funext x
    apply le_antisymm _ (le_w ℓ x)
    obtain ⟨v, hv, hc⟩ := spec ℓ x
    have := length_le ℓ h v
    rw [hv, hc] at this
    exact this
  · rintro ⟨w, hw, rfl⟩
    exact ⟨zero w, neg_eq w hw, add_le w⟩

theorem lists_finite (S : Set (Lattice d)) (hS : S.Finite) (k : ℕ) :
    {x | ∃ v : List (Lattice d), v.length ≤ k ∧ (∀ a ∈ v, a ∈ S) ∧ v.sum = x}.Finite := by
  induction k with
  | zero =>
    apply (Set.finite_singleton (0 : Lattice d)).subset
    rintro x ⟨v, hv, -, rfl⟩
    have : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hv)
    subst this; simp
  | succ k ih =>
    apply ((Set.finite_singleton (0 : Lattice d)).union (hS.add ih)).subset
    rintro x ⟨v, hv, hS', rfl⟩
    cases v with
    | nil => left; simp
    | cons a v =>
      right
      refine Set.mem_add.mpr ⟨a, hS' a (by simp), v.sum, ⟨v, ?_, ?_, rfl⟩, by simp⟩
      · simp at hv; omega
      · intro b hb; exact hS' b (by simp [hb])

theorem reduce (w : Lattice d → ℕ) (hpos : ∀ x ≠ 0, 0 < w x) (v : List (Lattice d)) :
    ∃ v' : List (Lattice d), v'.sum = v.sum ∧ v'.length ≤ Cost w v ∧
      ∀ a ∈ v', w a ≤ Cost w v := by
  induction v with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a v ih =>
    obtain ⟨v', hs, hl, hw⟩ := ih
    rw [cost_cons]
    by_cases ha : a = 0
    · refine ⟨v', by rw [hs, List.sum_cons, ha, zero_add], by omega, fun b hb => ?_⟩
      have := hw b hb; omega
    · have := hpos a ha
      refine ⟨a :: v', by rw [List.sum_cons, List.sum_cons, hs], by simp; omega, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := hw b hb; omega

theorem part2 (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) :
    Proper (shortest w) ↔ (∀ x ≠ 0, 0 < w x) ∧ ∀ n, {x | w x ≤ n}.Finite := by
  constructor
  · intro hP
    constructor
    · intro x hx
      by_contra h0
      have h0 : w x = 0 := by omega
      have hsub : Set.range (fun k : ℕ => k • x) ⊆ {y | shortest w y = 0} := by
        rintro y ⟨k, rfl⟩
        apply Nat.le_zero.mp
        apply min' w _ 0 ⟨List.replicate k x, by simp, ?_⟩
        simp [Cost, h0]
      have hinj : Function.Injective (fun k : ℕ => k • x) := by
        intro k k' hk
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hc
          apply hx
          funext i
          by_contra h
          exact hc ⟨i, h⟩
        have := congrFun hk i
        simp only [Pi.smul_apply, nsmul_eq_mul] at this
        exact_mod_cast mul_right_cancel₀ hi this
      exact (Set.infinite_range_of_injective hinj) ((hP 0).subset hsub)
    · intro n
      apply (Set.Finite.biUnion (Set.finite_Iic n) fun k _ => hP k).subset
      intro x hx
      exact Set.mem_biUnion (show shortest w x ∈ Set.Iic n from (le_w w x).trans hx) rfl
  · rintro ⟨hpos, hfin⟩ n
    apply (lists_finite {x | w x ≤ n} (hfin n) n).subset
    intro x hx
    obtain ⟨v, hv, hc⟩ := spec w x
    rw [show shortest w x = n from hx] at hc
    obtain ⟨v', hs, hl, hw'⟩ := reduce w hpos v
    exact ⟨v', hc ▸ hl, fun a ha => hc ▸ hw' a ha, hs.trans hv⟩

end MO427492

theorem OMA.solution : type_of% @OMA.S_mo_427492.main :=
  fun _ => ⟨MO427492.part1, MO427492.part2⟩
