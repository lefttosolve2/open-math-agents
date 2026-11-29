import OMAStatements.S_mo_356122
import Mathlib

/-!
`U_2(F_p)` is the group of matrices `[[1, x], [0, 1]]`, isomorphic to `ZMod p` (`UEquiv`).

* `p = 2`: `Aut(Z/3)` has `φ(3) = 2` elements (`IsCyclic.card_mulAut`), so it is isomorphic to
  `U_2(F_2)`, which also has order `2` (`mulEquivOfPrimeCardEq`).
* `p` odd: suppose `Aut(G) ≅ U_2(F_p)`, a group of odd prime order `p`.
  - `Inn(G) ≅ G / Z(G)` sits in the cyclic group `Aut(G)`, so `G` is abelian.
  - Inversion is then an automorphism whose square is the identity. A group of odd order has no
    element of order `2`, so inversion is trivial and `g * g = 1` for every `g`. So `G` is a vector
    space over `ZMod 2`.
  - If `G` has two different nontrivial elements `a, b`, they are linearly independent. Extend
    them to a basis; swapping `a` and `b` gives an automorphism of order `2`, a contradiction.
  - Otherwise `G` has at most one nontrivial element, so every automorphism is the identity.
    Then `|Aut(G)| = 1 ≠ p`.
-/

open OMA.S_mo_356122

namespace OMA.P356122

variable {p : ℕ}

lemma mem_U {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : M ∈ U 2 p) :
    M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 1 1 = 1 := by
  have h' : ∀ i j : Fin 2, j ≤ i → M i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := h
  refine ⟨?_, ?_, ?_⟩
  · simpa using h' 0 0 le_rfl
  · simpa using h' 1 0 (by decide)
  · simpa using h' 1 1 le_rfl

/-- The element `[[1, x], [0, 1]]` of `U_2(F_p)`. -/
def ofZ (x : ZMod p) : U 2 p :=
  ⟨!![1, x; 0, 1], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- `U_2(F_p) ≃* ZMod p` (written multiplicatively). -/
def UEquiv : U 2 p ≃* Multiplicative (ZMod p) where
  toFun M := Multiplicative.ofAdd ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1)
  invFun x := ofZ (Multiplicative.toAdd x)
  left_inv M := by
    obtain ⟨h00, h10, h11⟩ := mem_U M.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ofZ, h00, h10, h11]
  right_inv x := by simp [ofZ]
  map_mul' M N := by
    obtain ⟨hM00, -, -⟩ := mem_U M.2
    obtain ⟨-, -, hN11⟩ := mem_U N.2
    rw [← ofAdd_add]
    congr 1
    show ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) * (N : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM00, hN11]
    ring

/-- Two different nontrivial elements of an elementary abelian `2`-group can be swapped by an
involutive automorphism. -/
lemma exists_swap {G : Type} [CommGroup G] (hsq : ∀ g : G, g * g = 1) (a b : G) (ha : a ≠ 1)
    (hb : b ≠ 1) (hab : a ≠ b) : ∃ σ : G ≃* G, σ a = b ∧ ∀ g, σ (σ g) = g := by
  classical
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun x => by
    rw [two_nsmul]
    exact hsq (Additive.toMul x))
  set A : Additive G := Additive.ofMul a with hA
  set B : Additive G := Additive.ofMul b with hB
  have hA0 : A ≠ 0 := by simpa [hA] using ha
  have hB0 : B ≠ 0 := by simpa [hB] using hb
  have hAB : A ≠ B := by simpa [hA, hB] using hab
  have hli : LinearIndepOn (ZMod 2) id ({A, B} : Set (Additive G)) := by
    rw [linearIndepOn_pair_iff id hAB (by simpa using hA0)]
    intro c
    rcases (show c = 0 ∨ c = 1 by fin_cases c; exacts [Or.inl rfl, Or.inr rfl]) with rfl | rfl
    · rw [zero_smul]
      exact hB0.symm
    · rw [one_smul]
      exact hAB
  let bas := Module.Basis.extend hli
  let iA : hli.extend (Set.subset_univ _) := ⟨A, Module.Basis.subset_extend hli (by simp)⟩
  let iB : hli.extend (Set.subset_univ _) := ⟨B, Module.Basis.subset_extend hli (by simp)⟩
  let ψ := bas.equiv bas (Equiv.swap iA iB)
  have hψA : ψ A = B := by
    have := bas.equiv_apply (b' := bas) (e := Equiv.swap iA iB) iA
    rw [Module.Basis.extend_apply_self, Equiv.swap_apply_left, Module.Basis.extend_apply_self]
      at this
    exact this
  have hψψ : ∀ x, ψ (ψ x) = x := by
    have hlin : (ψ.toLinearMap ∘ₗ ψ.toLinearMap) = LinearMap.id := by
      apply bas.ext
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, ψ,
        Module.Basis.equiv_apply, Equiv.swap_apply_self]
    intro x
    exact congrArg (fun f => f x) hlin
  refine ⟨{ toFun := fun g => Additive.toMul (ψ (Additive.ofMul g)),
            invFun := fun g => Additive.toMul (ψ (Additive.ofMul g)),
            left_inv := fun g => by simp [hψψ],
            right_inv := fun g => by simp [hψψ],
            map_mul' := fun x y => by simp [ofMul_mul, map_add, toMul_add] }, ?_, ?_⟩
  · show Additive.toMul (ψ A) = b
    rw [hψA]
    rfl
  · intro g
    show Additive.toMul (ψ (Additive.ofMul (Additive.toMul (ψ (Additive.ofMul g))))) = g
    simp [hψψ]

theorem part1 : ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* U 2 2) := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, ⟨?_⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (MulAut (Multiplicative (ZMod 3))) = 2 := by
    rw [IsCyclic.card_mulAut]
    simp [Nat.totient_prime Nat.prime_three]
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  exact (mulEquivOfPrimeCardEq hcard hc2).trans UEquiv.symm

theorem part2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* U 2 p) := by
  rintro ⟨G, _, ⟨e⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : MulAut G ≃* Multiplicative (ZMod p) := e.trans UEquiv
  have hcard : Nat.card (MulAut G) = p := by
    rw [Nat.card_congr f.toEquiv]
    simp
  have : Finite (MulAut G) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have : IsCyclic (MulAut G) := isCyclic_of_prime_card hcard
  have hno2 : ∀ σ : MulAut G, σ * σ = 1 → σ = 1 := by
    intro σ hσ
    have h1 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hσ)
    have h2 : orderOf σ ∣ p := hcard ▸ orderOf_dvd_natCard σ
    have : orderOf σ = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
      · exact h
      · rw [h] at h2
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm hp2
    exact orderOf_eq_one_iff.mp this
  have hcomm : ∀ a b : G, a * b = b * a := by
    apply commutative_of_cyclic_center_quotient (MulAut.conj : G →* MulAut G)
    intro g hg
    rw [Subgroup.mem_center_iff]
    intro h
    have h1 := congrArg (fun σ : MulAut G => σ h) (MonoidHom.mem_ker.mp hg)
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    calc h * g = g * h * g⁻¹ * g := by rw [h1]
      _ = g * h := by group
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have hsq : ∀ g : G, g * g = 1 := by
    let ι : MulAut G :=
      { toFun := fun g => g⁻¹, invFun := fun g => g⁻¹, left_inv := inv_inv, right_inv := inv_inv,
        map_mul' := fun a b => by simp [mul_inv_rev, hcomm] }
    have hι : ι * ι = 1 := by
      ext g
      simp [ι]
    have hι1 := hno2 ι hι
    intro g
    have hg := congrArg (fun σ : MulAut G => σ g) hι1
    simp only [MulAut.one_apply] at hg
    change g⁻¹ = g at hg
    calc g * g = g * g⁻¹ := by rw [hg]
      _ = 1 := mul_inv_cancel g
  by_cases hbig : ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b
  · obtain ⟨a, b, ha, hb, hab⟩ := hbig
    obtain ⟨σ, hσa, hσσ⟩ := exists_swap hsq a b ha hb hab
    have h1 : σ * σ = 1 := by
      ext g
      exact hσσ g
    have h2 := hno2 σ h1
    apply hab
    rw [← hσa, h2]
    rfl
  · push Not at hbig
    have htriv : ∀ σ : MulAut G, σ = 1 := by
      intro σ
      ext g
      by_cases hg : g = 1
      · simp [hg]
      · have hσg : σ g ≠ 1 := by
          intro h
          apply hg
          apply σ.injective
          rw [h, map_one]
        exact hbig (σ g) g hσg hg
    have hle : Nat.card (MulAut G) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => by rw [htriv x, htriv y]⟩
    rw [hcard] at hle
    have := hp.two_le
    omega

end OMA.P356122

theorem OMA.solution : type_of% @OMA.S_mo_356122.main :=
  ⟨OMA.P356122.part1, OMA.P356122.part2⟩
