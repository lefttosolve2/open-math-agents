import OMAStatements.S_mo_347877
import Mathlib

namespace OMA.P_mo_347877

/-- Sylvester Hadamard entry `(-1) ^ (u . v)` on `Fin m → Bool`. -/
noncomputable def h {m : ℕ} (u v : Fin m → Bool) : ℝ :=
  ∏ t, if (u t && v t) = true then (-1 : ℝ) else 1

theorem orth {m : ℕ} (v v' : Fin m → Bool) :
    ∑ u, h u v * h u v' = if v = v' then (2 : ℝ) ^ m else 0 := by
  have e1 : ∀ u : Fin m → Bool, h u v * h u v' = ∏ t, ((if (u t && v t) = true then (-1 : ℝ)
      else 1) * (if (u t && v' t) = true then (-1 : ℝ) else 1)) := by
    intro u
    simp only [h, Finset.prod_mul_distrib]
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun t b => (if (b && v t) = true then (-1 : ℝ) else 1) *
    (if (b && v' t) = true then (-1 : ℝ) else 1))]
  have hb : ∀ t, ∑ b : Bool, (if (b && v t) = true then (-1 : ℝ) else 1) *
      (if (b && v' t) = true then (-1 : ℝ) else 1) = if v t = v' t then 2 else 0 := by
    intro t
    cases v t <;> cases v' t <;> norm_num [Fintype.sum_bool]
  simp_rw [hb]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨t, ht⟩ : ∃ t, v t ≠ v' t := Function.ne_iff.mp hv
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem cs {m : ℕ} (x y : (Fin m → Bool) → ℝ) :
    (∑ u, ∑ v, x u * h u v * y v) ^ 2 ≤ (∑ u, x u ^ 2) * ((2 : ℝ) ^ m * ∑ v, y v ^ 2) := by
  have e1 : ∑ u, ∑ v, x u * h u v * y v = ∑ u, x u * (∑ v, h u v * y v) := by
    simp [Finset.mul_sum, mul_assoc]
  have e2 : ∑ u, (∑ v, h u v * y v) ^ 2 = (2 : ℝ) ^ m * ∑ v, y v ^ 2 := by
    calc ∑ u, (∑ v, h u v * y v) ^ 2
        = ∑ u, ∑ v, ∑ v', (h u v * h u v') * (y v * y v') := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring
      _ = ∑ v, ∑ v', (∑ u, h u v * h u v') * (y v * y v') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          simp [Finset.sum_mul]
      _ = ∑ v, (2 : ℝ) ^ m * (y v * y v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [orth, ite_mul]
      _ = (2 : ℝ) ^ m * ∑ v, y v ^ 2 := by
          rw [Finset.mul_sum]
          simp [sq]
  rw [e1, ← e2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sq_sum_le {m : ℕ} (x : (Fin m → Bool) → ℝ) (hx : ∀ a, x a = 0 ∨ x a = 1) :
    ∑ a, x a ^ 2 ≤ (2 : ℝ) ^ m := by
  calc ∑ a, x a ^ 2 ≤ ∑ _a : Fin m → Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by rcases hx a with h | h <;> simp [h]
    _ = (2 : ℝ) ^ m := by simp

theorem cs01 {m : ℕ} (x y : (Fin m → Bool) → ℝ) (hx : ∀ a, x a = 0 ∨ x a = 1)
    (hy : ∀ a, y a = 0 ∨ y a = 1) :
    (∑ u, ∑ v, x u * h u v * y v) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 3 := by
  refine (cs x y).trans ?_
  have h1 := sq_sum_le x hx
  have h2 := sq_sum_le y hy
  have h3 : 0 ≤ ∑ v, y v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ u, x u ^ 2) * ((2 : ℝ) ^ m * ∑ v, y v ^ 2)
      ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          (by positivity)
    _ = ((2 : ℝ) ^ m) ^ 3 := by ring

/-- The block matrix `[[0, H], [-H, 0]]` on `Bool × (Fin m → Bool)`. -/
noncomputable def B {m : ℕ} (p q : Bool × (Fin m → Bool)) : ℝ :=
  if p.1 = false ∧ q.1 = true then h p.2 q.2
  else if p.1 = true ∧ q.1 = false then -h p.2 q.2 else 0

theorem B_diag {m : ℕ} (p : Bool × (Fin m → Bool)) : B p p = 0 := by
  obtain ⟨a, u⟩ := p
  cases a <;> simp [B]

theorem cutId {m : ℕ} (x y : Bool × (Fin m → Bool) → ℝ) :
    ∑ p, ∑ q, x p * y q * B p q =
      ∑ u, ∑ v, x (false, u) * h u v * y (true, v) -
        ∑ u, ∑ v, x (true, u) * h u v * y (false, v) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, B]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, and_true, if_true,
    if_false, mul_zero, mul_neg]
  simp only [Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib]
  simp only [mul_comm, mul_assoc, mul_left_comm]
  ring

theorem habs {m : ℕ} (u v : Fin m → Bool) : |h u v| = 1 := by
  rw [h, Finset.abs_prod]
  refine Finset.prod_eq_one fun t _ => ?_
  split_ifs <;> simp

theorem l1B {m : ℕ} : ∑ p : Bool × (Fin m → Bool), ∑ q, |B p q| = 2 * ((2 : ℝ) ^ m) ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, B]
  simp [habs]
  ring

theorem reindex2 {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → β → ℝ) :
    ∑ i, ∑ j, g (e i) (e j) = ∑ p, ∑ q, g p q := by
  rw [Equiv.sum_comp e (fun p => ∑ j, g p (e j))]
  exact Finset.sum_congr rfl fun p _ => Equiv.sum_comp e (g p)

theorem sum_ind {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, f i j =
      ∑ i, ∑ j, (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ T then (1 : ℝ) else 0) * f i j := by
  have e : ∀ (U : Finset α) (g : α → ℝ), ∑ i ∈ U, g i = ∑ i, (if i ∈ U then (1 : ℝ) else 0) * g i :=
    by
    intro U g
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e T, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cutbound {m n : ℕ} (e : Fin n ≃ Bool × (Fin m → Bool)) (S T : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ T, B (e i) (e j)) ^ 2 ≤ 4 * ((2 : ℝ) ^ m) ^ 3 := by
  set x : Bool × (Fin m → Bool) → ℝ := fun p => if e.symm p ∈ S then 1 else 0 with hxdef
  set y : Bool × (Fin m → Bool) → ℝ := fun p => if e.symm p ∈ T then 1 else 0 with hydef
  have hx : ∀ p, x p = 0 ∨ x p = 1 := fun p => by simp only [hxdef]; split_ifs <;> simp
  have hy : ∀ p, y p = 0 ∨ y p = 1 := fun p => by simp only [hydef]; split_ifs <;> simp
  have e1 : ∑ i ∈ S, ∑ j ∈ T, B (e i) (e j) = ∑ p, ∑ q, x p * y q * B p q := by
    rw [sum_ind, ← reindex2 e (fun p q => x p * y q * B p q)]
    simp [hxdef, hydef]
  rw [e1, cutId]
  have a1 := cs01 (fun u => x (false, u)) (fun v => y (true, v)) (fun u => hx _) (fun v => hy _)
  have a2 := cs01 (fun u => x (true, u)) (fun v => y (false, v)) (fun u => hx _) (fun v => hy _)
  nlinarith [sq_nonneg ((∑ u, ∑ v, x (false, u) * h u v * y (true, v)) +
    (∑ u, ∑ v, x (true, u) * h u v * y (false, v)))]

end OMA.P_mo_347877

open OMA.P_mo_347877 in
theorem OMA.solution : type_of% @OMA.S_mo_347877.main := by
  intro k
  have hcard : Fintype.card (Bool × (Fin (2 * k) → Bool)) = 2 * 4 ^ k := by
    simp [pow_mul]
  set e : Fin (2 * 4 ^ k) ≃ Bool × (Fin (2 * k) → Bool) :=
    (Fintype.equivFinOfCardEq hcard).symm with he
  set B' : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ := fun i j => B (e i) (e j) with hB'
  set cs : Set ℝ := {r | ∃ S T : Finset (Fin (2 * 4 ^ k)), Disjoint S T ∧
    r = |∑ i ∈ S, ∑ j ∈ T, B' i j|} with hcs
  have hfin : cs.Finite := by
    refine (Set.finite_range (fun p : Finset (Fin (2 * 4 ^ k)) × Finset (Fin (2 * 4 ^ k)) =>
      |∑ i ∈ p.1, ∑ j ∈ p.2, B' i j|)).subset ?_
    rintro r ⟨S, T, _, rfl⟩
    exact ⟨(S, T), rfl⟩
  have hne : cs.Nonempty := ⟨_, ∅, ∅, Finset.disjoint_empty_left _, rfl⟩
  set c := sSup cs with hc
  obtain ⟨S0, T0, hd0, hc0⟩ : c ∈ cs := Set.Nonempty.csSup_mem hne hfin
  have hle : ∀ S T : Finset (Fin (2 * 4 ^ k)), Disjoint S T →
      |∑ i ∈ S, ∑ j ∈ T, B' i j| ≤ c := fun S T hST =>
    le_csSup (Set.Finite.bddAbove hfin) ⟨S, T, hST, rfl⟩
  have hc1 : 1 ≤ c := by
    have hd : Disjoint ({e.symm (false, fun _ => false)} : Finset (Fin (2 * 4 ^ k)))
        {e.symm (true, fun _ => false)} := by
      rw [Finset.disjoint_singleton]
      exact e.symm.injective.ne (by simp)
    have hval : ∑ i ∈ ({e.symm (false, fun _ => false)} : Finset (Fin (2 * 4 ^ k))),
        ∑ j ∈ ({e.symm (true, fun _ => false)} : Finset (Fin (2 * 4 ^ k))), B' i j = 1 := by
      rw [Finset.sum_singleton, Finset.sum_singleton]
      simp [hB', B, h]
    have := hle _ _ hd
    rw [hval, abs_one] at this
    exact this
  have hcpos : 0 < c := by linarith
  have hcsq : c ^ 2 ≤ 4 * ((2 : ℝ) ^ (2 * k)) ^ 3 := by
    rw [hc0, sq_abs]
    exact cutbound e S0 T0
  refine ⟨fun i j => B' i j / c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp [hB', B_diag]
  · dsimp only
    simp only [← Finset.sum_div]
    have htot : ∑ i, ∑ j, B' i j = 0 := by
      rw [hB']
      dsimp only
      rw [reindex2 e B]
      have := cutId (m := 2 * k) (fun _ => (1 : ℝ)) (fun _ => 1)
      simp only [one_mul, mul_one, sub_self] at this
      exact this
    rw [htot, zero_div]
  · have hdiv : ∀ S T : Finset (Fin (2 * 4 ^ k)),
        ∑ i ∈ S, ∑ j ∈ T, B' i j / c = (∑ i ∈ S, ∑ j ∈ T, B' i j) / c := by
      intro S T
      simp only [Finset.sum_div]
    unfold OMA.S_mo_347877.cutNorm
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨S0, T0, hd0, ?_⟩
      dsimp only
      rw [hdiv, abs_div, abs_of_pos hcpos, ← hc0, div_self hcpos.ne']
    · rintro r ⟨S, T, hST, rfl⟩
      dsimp only
      rw [hdiv, abs_div, abs_of_pos hcpos, div_le_one hcpos]
      exact hle S T hST
  · dsimp only
    simp only [abs_div, abs_of_pos hcpos, ← Finset.sum_div]
    have hl : ∑ i, ∑ j, |B' i j| = 2 * ((2 : ℝ) ^ (2 * k)) ^ 2 := by
      rw [hB']
      exact (reindex2 e (fun p q => |B p q|)).trans l1B
    rw [hl, le_div_iff₀ hcpos]
    have h2 : ((2 : ℝ) ^ k * c) ^ 2 ≤ (2 * ((2 : ℝ) ^ (2 * k)) ^ 2) ^ 2 := by
      calc ((2 : ℝ) ^ k * c) ^ 2 = (2 : ℝ) ^ (2 * k) * c ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
        _ ≤ (2 : ℝ) ^ (2 * k) * (4 * ((2 : ℝ) ^ (2 * k)) ^ 3) :=
            mul_le_mul_of_nonneg_left hcsq (by positivity)
        _ = (2 * ((2 : ℝ) ^ (2 * k)) ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
