import OMAStatements.S_mo_296253
import Mathlib

open OMA.S_mo_296253

theorem OMA.mo296253_through_inj {k : ℕ} : Function.Injective (through (k := k)) := by
  intro p q h
  ext i
  have := congrArg (fun d : Diagram k => d.val (Sum.inl i)) h
  have h2 : p i = q i := by simpa [through] using this
  rw [h2]

theorem OMA.mo296253_entry {k n : ℕ} (p : Equiv.Perm (Fin k)) (a b : Fin k → Fin n) :
    entry (through p) a b = if (∀ i, b (p i) = a i) then 1 else 0 := by
  unfold entry
  apply if_congr _ rfl rfl
  constructor
  · intro h i
    simpa [through] using h (Sum.inl i)
  · intro h v
    rcases v with i | j
    · simpa [through] using h i
    · have := h (p.symm j)
      simp only [Equiv.apply_symm_apply] at this
      simpa [through] using this.symm

theorem OMA.mo296253_inner {k n : ℕ} (hnk : n < k) (a b : Fin k → Fin n) :
    ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b = 0 := by
  have hb : ¬ Function.Injective b := by
    intro hinj
    have := Fintype.card_le_of_injective b hinj
    simp at this; omega
  simp only [Function.Injective, not_forall] at hb
  obtain ⟨i, j, hij, hne⟩ := hb
  set σ := Equiv.swap i j with hσ
  have hbσ : ∀ x, b (σ x) = b x := by
    intro x
    rcases eq_or_ne x i with rfl | hxi
    · simp [hσ, Equiv.swap_apply_left, hij]
    · rcases eq_or_ne x j with rfl | hxj
      · simp [hσ, Equiv.swap_apply_right, hij]
      · simp [hσ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have hsum := Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun p => ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b)
    (fun p => -(((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b)) (by
      intro p
      simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, hσ, Equiv.Perm.sign_swap hne,
        OMA.mo296253_entry, Equiv.Perm.coe_mul, Function.comp_apply]
      simp_rw [← hσ, hbσ]
      push_cast; ring)
  rw [Finset.sum_neg_distrib] at hsum
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_296253.main := by
  intro n k hnk
  classical
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun f : Diagram k →₀ ℚ => f (through 1)) h
    simp only [antisym, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finsupp.finsetSum_apply] at this
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))] at this
    · simp at this
    · intro p _ hp
      rw [Finsupp.single_apply, if_neg]
      exact fun h => hp (OMA.mo296253_through_inj h)
    · simp
  · intro e
    unfold antisym
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
    rw [Finset.sum_congr rfl (fun p _ => Finsupp.sum_single_index (by simp))]
    unfold pairing
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    have := OMA.mo296253_inner hnk a b
    calc ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * (entry (through p) a b * entry e b a)
        = (∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b) *
            entry e b a := by rw [Finset.sum_mul]; congr 1; ext p; ring
      _ = 0 := by rw [this, zero_mul]
