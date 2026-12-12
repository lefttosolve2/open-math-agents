import OMAStatements.S_mo_288986

-- Reduction mo-288986.R1 of (Torsion in) homology of free nilpotent groups
-- Credit: @bravehon8690
namespace OMA.R_mo_288986_R1

open OMA.S_mo_288986

/-- A lower bound on the binary quotient, predicted by the central extension
of FreeNilpotent 3 2 by the eight basic commutators of weight three. -/
def H1 : Prop := ∃ π : groupHomology (Rep.trivial ℤ (FreeNilpotent 3 3) ℤ) 4 →+
    (Fin 174 → ZMod 2), Function.Surjective π

/-- The rational fourth Betti number is less than 174, expressed without tensor products.
The rational calculation predicts 171. -/
def H2 : Prop := ∀ f : Fin 174 → groupHomology (Rep.trivial ℤ (FreeNilpotent 3 3) ℤ) 4,
    ∃ c : Fin 174 → ℤ, (∃ i, c i ≠ 0) ∧ ∑ i, c i • f i = 0

lemma even_relation {A : Type} [AddCommGroup A] {n : ℕ}
    (π : A →+ (Fin n → ZMod 2)) (f : Fin n → A)
    (hf : ∀ i j, π (f i) j = if i = j then 1 else 0)
    (c : Fin n → ℤ) (hc : ∑ i, c i • f i = 0) (j : Fin n) : 2 ∣ c j := by
  have he := congrFun (congrArg π hc) j
  simp only [map_sum, map_zsmul, map_zero, Finset.sum_apply, Pi.smul_apply, hf,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at he
  have hz : (c j : ZMod 2) = 0 := by simpa [zsmul_eq_mul] using he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) 2).mp hz

lemma descent {A : Type} [AddCommGroup A] {n : ℕ}
    (π : A →+ (Fin n → ZMod 2)) (f : Fin n → A)
    (hf : ∀ i j, π (f i) j = if i = j then 1 else 0)
    (c : Fin n → ℤ) (hc : ∑ i, c i • f i = 0) (j : Fin n) (hj : c j ≠ 0) :
    ∃ x : A, x ≠ 0 ∧ 2 • x = 0 := by
  generalize h : (c j).natAbs = m
  induction m using Nat.strong_induction_on generalizing c with
  | h m ih =>
    choose b hb using even_relation π f hf c hc
    have ht : (2 : ℤ) • (∑ i, b i • f i) = 0 := by
      rw [Finset.smul_sum]
      simpa only [← mul_smul, ← hb] using hc
    by_cases hz : ∑ i, b i • f i = 0
    · have hlt : (b j).natAbs < m := by have := hb j; omega
      exact ih _ hlt b hz (by have := hb j; omega) rfl
    · exact ⟨_, hz, by simpa only [two_zsmul, two_nsmul] using ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_288986.main := by
  rintro ⟨π,hπ⟩ h
  choose f hf using fun i : Fin 174 => hπ (fun j => if i = j then 1 else 0)
  obtain ⟨c,⟨j,hj⟩,hc⟩ := h f
  exact ⟨3,3,4,descent π f (fun i => congrFun (hf i)) c hc j hj⟩

end OMA.R_mo_288986_R1
