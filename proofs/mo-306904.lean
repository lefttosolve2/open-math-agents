import OMAStatements.S_mo_306904
import Mathlib

/-!
# mo-306904: absolute power-sum coefficients of a monomial symmetric function

AI-assisted (Claude). Credit: @timlantin. Source: MathOverflow question 306904.

Proof sketch. The number of parts of `mergedParts a σ` is the number of cycles of `σ`, so all
permutations with the same merged multiset carry the same sign and the absolute coefficient
of `b` is the number of `σ` with `mergedParts a σ = b`, divided by the labeling factor. As the
parts are positive, every `mergedParts a σ` is a partition of `∑ a`, so regrouping gives
`∑ σ, z ^ (number of cycles of σ)` over the labeling factor. That sum is the rising factorial
`z (z + 1) ⋯ (z + m - 1)`: under `Equiv.Perm.decomposeFin`, the permutation built from `(p, e)`
has one more cycle than `e` when `p = 0` and the same number of cycles otherwise.
-/

namespace OMA.P306904

open OMA.S_mo_306904 Equiv Equiv.Perm

/-- A map that sends each step of `σ` into a single cycle of `τ` respects `SameCycle`. -/
theorem sameCycle_map {α β : Type*} [Finite α] (σ : Perm α) (τ : Perm β) (g : α → β)
    (h : ∀ a, SameCycle τ (g a) (g (σ a))) {a b : α} (hab : SameCycle σ a b) :
    SameCycle τ (g a) (g b) := by
  have key : ∀ n : ℕ, SameCycle τ (g a) (g ((σ ^ n) a)) := by
    intro n
    induction n with
    | zero => simpa using SameCycle.refl τ (g a)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (h _)
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  exact key n

/-- Two permutations related by mutually inverse (up to cycles) maps have equally many cycles. -/
theorem cyc_eq {α β : Type*} [Finite α] [Finite β] (σ : Perm α) (τ : Perm β)
    (g : α → β) (g' : β → α)
    (h : ∀ a, SameCycle τ (g a) (g (σ a))) (h' : ∀ b, SameCycle σ (g' b) (g' (τ b)))
    (h1 : ∀ a, SameCycle σ (g' (g a)) a) (h2 : ∀ b, SameCycle τ (g (g' b)) b) :
    Nat.card (Quotient (SameCycle.setoid σ)) = Nat.card (Quotient (SameCycle.setoid τ)) := by
  refine Nat.card_congr
    ⟨Quotient.map (sa := SameCycle.setoid σ) (sb := SameCycle.setoid τ) g
        (fun a b hab => sameCycle_map σ τ g h hab),
      Quotient.map (sa := SameCycle.setoid τ) (sb := SameCycle.setoid σ) g'
        (fun a b hab => sameCycle_map τ σ g' h' hab), ?_, ?_⟩
  · rintro ⟨a⟩; exact Quotient.sound (h1 a)
  · rintro ⟨b⟩; exact Quotient.sound (h2 b)

theorem dec_zero_zero {n : ℕ} (e : Perm (Fin n)) :
    decomposeFin.symm ((0 : Fin (n + 1)), e) 0 = 0 := by simp

theorem dec_zero_succ {n : ℕ} (e : Perm (Fin n)) (x : Fin n) :
    decomposeFin.symm ((0 : Fin (n + 1)), e) x.succ = (e x).succ := by simp

theorem sameCycle_step {α : Type*} (σ : Perm α) (x : α) : SameCycle σ x (σ x) :=
  ⟨1, by simp⟩

/-- Inserting a new fixed point adds one cycle. -/
theorem cyc_zero {n : ℕ} (e : Perm (Fin n)) :
    Nat.card (Cycles (decomposeFin.symm ((0 : Fin (n + 1)), e))) = Nat.card (Cycles e) + 1 := by
  set τ : Perm (Fin (n + 1)) := decomposeFin.symm ((0 : Fin (n + 1)), e) with hτ
  have h0 : τ 0 = 0 := dec_zero_zero e
  have hs : ∀ x : Fin n, τ x.succ = (e x).succ := dec_zero_succ e
  have hup : ∀ i j : Fin n, SameCycle e i j → SameCycle τ i.succ j.succ := fun i j hij =>
    sameCycle_map e τ Fin.succ (fun x => by rw [← hs]; exact sameCycle_step τ _) hij
  have hdown : ∀ i j : Fin n, SameCycle τ i.succ j.succ → SameCycle e i j := by
    intro i j hij
    have := sameCycle_map τ e (Fin.cases i id) (fun x => by
      refine Fin.cases ?_ (fun k => ?_) x
      · rw [h0]
      · rw [hs]; simpa using sameCycle_step e k) hij
    simpa using this
  rw [← Finite.card_option]
  refine Nat.card_congr
    ⟨Quotient.lift (s := SameCycle.setoid τ)
        (fun x => Fin.cases (motive := fun _ => Option (Cycles e)) none
          (fun i => some (Quotient.mk (SameCycle.setoid e) i)) x) ?_,
      fun o => Option.elim o (Quotient.mk (SameCycle.setoid τ) 0)
        (Quotient.map (sa := SameCycle.setoid e) (sb := SameCycle.setoid τ) Fin.succ hup),
      ?_, ?_⟩
  · intro x y hxy
    have hxy' : SameCycle τ x y := hxy
    induction x using Fin.cases with
    | zero =>
      have : (0 : Fin (n + 1)) = y := hxy'.eq_of_left h0
      subst this; rfl
    | succ i =>
      induction y using Fin.cases with
      | zero =>
        have : (0 : Fin (n + 1)) = i.succ := hxy'.symm.eq_of_left h0
        exact absurd this.symm (Fin.succ_ne_zero i)
      | succ j =>
        simp only [Fin.cases_succ]
        exact congrArg some (Quotient.sound (hdown i j hxy'))
  · rintro ⟨x⟩
    induction x using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · rintro (_ | ⟨⟨i⟩⟩)
    · rfl
    · rfl

/-- Inserting a new point into an existing cycle keeps the number of cycles. -/
theorem cyc_succ {n : ℕ} (e : Perm (Fin n)) (q : Fin n) :
    Nat.card (Cycles (decomposeFin.symm (q.succ, e))) = Nat.card (Cycles e) := by
  set σ : Perm (Fin (n + 1)) := decomposeFin.symm (q.succ, e) with hσ
  have h0 : σ 0 = q.succ := by simp [hσ]
  have hq : ∀ x : Fin n, e x = q → σ x.succ = 0 := by
    intro x hx; simp [hσ, hx]
  have hnq : ∀ x : Fin n, e x ≠ q → σ x.succ = (e x).succ := by
    intro x hx
    rw [hσ, decomposeFin_symm_apply_succ]
    exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_injective _ h))
  refine cyc_eq σ e (Fin.cases q id) Fin.succ ?_ ?_ ?_ ?_
  · intro a
    refine Fin.cases ?_ (fun x => ?_) a
    · rw [h0]; simpa using SameCycle.refl e q
    · by_cases hx : e x = q
      · rw [hq x hx]; simpa [hx] using sameCycle_step e x
      · rw [hnq x hx]; simpa using sameCycle_step e x
  · intro b
    by_cases hb : e b = q
    · have h2 : σ (σ b.succ) = (e b).succ := by rw [hq b hb, h0, hb]
      rw [← h2]
      exact (sameCycle_step σ _).trans (sameCycle_step σ _)
    · rw [← hnq b hb]; exact sameCycle_step σ _
  · intro a
    refine Fin.cases ?_ (fun x => ?_) a
    · simp only [Fin.cases_zero]; rw [← h0]; exact (sameCycle_step σ 0).symm
    · simpa using SameCycle.refl σ x.succ
  · intro b; simpa using SameCycle.refl e b

/-- The cycle-counting generating function of the symmetric group is a rising factorial. -/
theorem sum_cyc (z : ℝ) : ∀ n : ℕ,
    ∑ σ : Perm (Fin n), z ^ Nat.card (Cycles σ) = ∏ i : Fin n, (z + (i.val : ℝ)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [cyc_zero, cyc_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, pow_succ, ← Finset.sum_mul, ih]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

theorem card_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  classical
  unfold mergedParts
  rw [Multiset.card_map]
  exact (@Nat.card_eq_fintype_card (Cycles σ) (Fintype.ofFinite _)).symm

theorem sum_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  classical
  letI := Fintype.ofFinite (Cycles σ)
  unfold mergedParts
  rw [Finset.sum_map_val, Finset.sum_comm]
  simp

theorem pos_merged {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  classical
  intro x hx
  unfold mergedParts at hx
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
  induction c using Quotient.inductionOn with
  | h j =>
    refine lt_of_lt_of_le (ha j) ?_
    have := Finset.single_le_sum
      (f := fun i : Fin m => if Quotient.mk (SameCycle.setoid σ) i =
        Quotient.mk (SameCycle.setoid σ) j then a i else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simpa using this

end OMA.P306904

open OMA.S_mo_306904 OMA.P306904 Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  classical
  let P : Perm (Fin m) → Nat.Partition (∑ i, a i) := fun σ =>
    ⟨mergedParts a σ, fun {i} hi => pos_merged a ha σ i hi, sum_merged a σ⟩
  have hL : (0 : ℝ) < labelingFactor a := by
    unfold labelingFactor
    exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  have key : ∀ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card =
      ∑ σ : Perm (Fin m), if P σ = b then z ^ Nat.card (Cycles σ) / labelingFactor a else 0 := by
    intro b
    have hiff : ∀ σ, (mergedParts a σ = b.parts) ↔ P σ = b := fun σ => by
      rw [Nat.Partition.ext_iff]
    have h1 : coefficient a b.parts = (-1 : ℝ) ^ (m - b.parts.card) *
        (∑ σ : Perm (Fin m), if P σ = b then (1 : ℝ) else 0) / labelingFactor a := by
      unfold coefficient
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : mergedParts a σ = b.parts
      · rw [if_pos h, if_pos ((hiff σ).1 h), ← h, card_merged, mul_one]
      · rw [if_neg h, if_neg (fun h' => h ((hiff σ).2 h')), mul_zero]
    rw [h1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.sum_nonneg fun σ _ => by positivity), abs_of_pos hL,
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : P σ = b
    · have hc : b.parts.card = Nat.card (Cycles σ) := by
        rw [← (hiff σ).2 h, card_merged]
      rw [if_pos h, if_pos h, hc]; ring
    · simp [h]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_div, sum_cyc]
