import OMAStatements.S_mo_414650
open OMA.S_mo_414650
namespace OMAAux_S_mo_414650

theorem main_aux :
    ∀ (n : ℕ),
    Nat.card (Quot (@SignedPermutation (n + 1))) ≤
      2 ^ (n + 1) * 3 ^ (n * (n + 1))  := by
  classical
  intro n
  let N := {M : Fin (n+1) → Fin 2 × (Fin n → Fin 3) // True}
  let dec : Fin 3 → ℚ := fun t => (t.val : ℚ) - 1
  let mk : (Fin (n+1) → Fin 2 × (Fin n → Fin 3)) → Fin (n+1) → Fin (n+1) → ℚ :=
    fun M i => Fin.cons ((M i).1.val : ℚ) (fun j => dec ((M i).2 j))
  have enc : ∀ v : ℚ, (v = -1 ∨ v = 0 ∨ v = 1) → ∃ t : Fin 3, dec t = v := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, by norm_num [dec]⟩
    · exact ⟨1, by norm_num [dec]⟩
    · exact ⟨2, by norm_num [dec]⟩
  have rep : ∀ A : OrthogonalTernary (n+1), ∃ (M : Fin (n+1) → Fin 2 × (Fin n → Fin 3)) (s : Fin (n+1) → ℚ),
      (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i j, mk M i j = s i * A.val i j := by
    intro A
    let s : Fin (n+1) → ℚ := fun i => if A.val i 0 = -1 then -1 else 1
    have hs : ∀ i, s i = 1 ∨ s i = -1 := by
      intro i
      simp only [s]
      split <;> simp
    have tern : ∀ i j, s i * A.val i j = -1 ∨ s i * A.val i j = 0 ∨ s i * A.val i j = 1 := by
      intro i j
      rcases hs i with h | h <;> rcases A.2.1 i j with h' | h' | h' <;> rw [h, h'] <;> norm_num
    have first : ∀ i, ∃ b : Fin 2, (b.val : ℚ) = s i * A.val i 0 := by
      intro i
      rcases A.2.1 i 0 with h | h | h
      · exact ⟨1, by simp [s, h]⟩
      · exact ⟨0, by simp [s, h]⟩
      · refine ⟨1, ?_⟩
        have : ¬ A.val i 0 = -1 := by rw [h]; norm_num
        simp only [s, if_neg this, h]
        norm_num
    choose b hb using first
    choose t ht using fun i (j : Fin n) => enc _ (tern i j.succ)
    refine ⟨fun i => (b i, t i), s, hs, fun i j => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [mk, Fin.cons_zero]
      exact hb i
    · simp only [mk, Fin.cons_succ]
      exact ht i k
  choose M s hs hM using rep
  have inj : Function.Injective (fun q : Quot (@SignedPermutation (n+1)) => M q.out) := by
    intro q1 q2 h
    rw [← Quot.out_eq q1, ← Quot.out_eq q2]
    apply Quot.sound
    change M q1.out = M q2.out at h
    refine ⟨Equiv.refl _, Equiv.refl _, fun i => s q2.out i * s q1.out i, fun _ => 1, fun i => ?_, fun _ => Or.inl rfl, fun i j => ?_⟩
    · show s q2.out i * s q1.out i = 1 ∨ s q2.out i * s q1.out i = -1
      rcases hs q2.out i with a | a <;> rcases hs q1.out i with b | b <;> rw [a, b] <;> norm_num
    · have h1 := hM q1.out i j
      have h2 := hM q2.out i j
      rw [h] at h1
      rw [h1] at h2
      have sq : s q2.out i * s q2.out i = 1 := by
        rcases hs q2.out i with a | a <;> rw [a] <;> norm_num
      show q2.out.val i j = s q2.out i * s q1.out i * q1.out.val i j * 1
      rw [mul_one, mul_assoc, h2, ← mul_assoc, sq, one_mul]
  refine le_trans (Nat.card_le_card_of_injective _ inj) (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [mul_pow, ← pow_mul]
end OMAAux_S_mo_414650

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by exact @OMAAux_S_mo_414650.main_aux
