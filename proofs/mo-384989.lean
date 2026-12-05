import OMAStatements.S_mo_384989
import Mathlib

theorem OMA_orth_basis {k : Type} [Field k] (τ : k → k) (hmul : ∀ a b, τ (a * b) = τ a * τ b)
    (h0 : τ 0 = 0) (c : k) (hc : τ c ≠ c) (d : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (B : V → V → k),
      Module.finrank k V = d →
      (∀ x y z, B (x + y) z = B x z + B y z) → (∀ (a : k) x z, B (a • x) z = a * B x z) →
      (∀ x y, τ (B x y) = B y x) →
      ∃ (n : ℕ) (v : Module.Basis (Fin n) k V), ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ _ _ B hd hadd hsmul hherm
    have hzero : ∀ z, B 0 z = 0 := fun z => by simpa using hsmul 0 0 z
    by_cases hx : ∃ x, B x x ≠ 0
    · obtain ⟨x, hx⟩ := hx
      let f : V →ₗ[k] k :=
        { toFun := fun y => B y x
          map_add' := fun a b => hadd a b x
          map_smul' := fun a b => by simp [hsmul] }
      have hW : LinearMap.ker f ≠ ⊤ := by
        intro h
        have hxW : x ∈ LinearMap.ker f := h ▸ Submodule.mem_top
        exact hx hxW
      have hlt : Module.finrank k (LinearMap.ker f) < d := hd ▸ Submodule.finrank_lt hW
      obtain ⟨n, v, hv⟩ := ih _ hlt (LinearMap.ker f) (fun a b => B a b) rfl
        (fun a b c => hadd _ _ _) (fun a b c => hsmul _ _ _) (fun a b => hherm _ _)
      have hmem : ∀ w ∈ LinearMap.ker f, B w x = 0 := fun w hw => hw
      refine ⟨n + 1, Module.Basis.mkFinCons x v ?_ ?_, ?_⟩
      · intro c' w hw hcw
        have h1 := congrArg (fun z => B z x) hcw
        simp only [hadd, hsmul, hmem w hw, hzero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_right hx
      · intro z
        refine ⟨-(B z x) / B x x, ?_⟩
        show B (z + (-(B z x) / B x x) • x) x = 0
        rw [hadd, hsmul]
        field_simp
        ring
      · intro i j hij
        rw [Module.Basis.coe_mkFinCons]
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
            simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
            rw [← hherm, hmem _ (v j).2, h0]
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
            exact hmem _ (v i).2
          | succ j =>
            simp only [Fin.cons_succ, Function.comp_apply]
            exact hv i j (fun h => hij (by rw [h]))
    · push_neg at hx
      have hsym : ∀ x y, B x y + τ (B x y) = 0 := by
        intro x y
        have h1 := hx (x + y)
        rw [hadd, ← hherm (x + y) x, ← hherm (x + y) y, hadd, hadd, hx, hx, zero_add, add_zero,
          hherm y x] at h1
        exact h1
      have hB : ∀ x y, B x y = 0 := by
        intro x y
        have h1 := hsym (c • x) y
        rw [hsmul, hmul] at h1
        have h2 := hsym x y
        have h3 : (τ c - c) * τ (B x y) = 0 := by linear_combination h1 - c * h2
        have h4 : τ (B x y) = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc)
        rw [h4, add_zero] at h2
        exact h2
      exact ⟨_, Module.finBasis k V, fun i j _ => hB _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_384989.main := by
  intro k₀ k _ _ _ _ hfr τ hτ h hh
  have hfd : FiniteDimensional k₀ k := Module.finite_of_finrank_pos (by omega)
  have L1 : ∀ x, τ (τ x) = x := by
    have hcard : Fintype.card (k ≃ₐ[k₀] k) ≤ 2 := hfr ▸ AlgEquiv.card_le
    have ho : orderOf τ ∣ Fintype.card (k ≃ₐ[k₀] k) := orderOf_dvd_card
    have ho1 : orderOf τ ≠ 1 := by
      rw [Ne, orderOf_eq_one_iff]
      exact hτ
    have hle : orderOf τ ≤ 2 := (Nat.le_of_dvd Fintype.card_pos ho).trans hcard
    have hpos : 0 < orderOf τ := orderOf_pos τ
    have h2 : orderOf τ = 2 := by omega
    have h3 : τ ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one τ
    intro x
    have h4 := congrArg (fun f : k ≃ₐ[k₀] k => f x) h3
    simpa [pow_two] using h4
  have L2 : ∀ x, τ x = x → ∃ a, algebraMap k₀ k a = x := by
    intro x hx
    have hs := Subalgebra.isSimpleOrder_of_finrank hfr
    rcases hs.eq_bot_or_eq_top (AlgHom.equalizer (τ : k →ₐ[k₀] k) (AlgHom.id k₀ k)) with hb | ht
    · have hmem : x ∈ AlgHom.equalizer (τ : k →ₐ[k₀] k) (AlgHom.id k₀ k) := by simpa using hx
      rw [hb] at hmem
      exact Algebra.mem_bot.1 hmem
    · exfalso
      apply hτ
      ext y
      have hmem : y ∈ AlgHom.equalizer (τ : k →ₐ[k₀] k) (AlgHom.id k₀ k) := ht ▸ Algebra.mem_top
      simpa using hmem
  obtain ⟨c, hc⟩ : ∃ c, τ c ≠ c := by
    by_contra hcon
    push_neg at hcon
    exact hτ (AlgEquiv.ext hcon)
  have hh' : ∀ i j, τ (h j i) = h i j := fun i j => by
    have h1 := congrFun (congrFun hh i) j
    simpa using h1
  let B : (Fin 3 → k) → (Fin 3 → k) → k := fun x y => ∑ b, (∑ a, x a * h a b) * τ (y b)
  have hherm : ∀ x y, τ (B x y) = B y x := by
    intro x y
    simp only [B, Fin.sum_univ_three, map_add, map_mul, L1, hh']
    ring
  obtain ⟨n, v, hv⟩ := OMA_orth_basis (fun x => τ x) (fun a b => map_mul τ a b) (map_zero τ) c hc 3
    (Fin 3 → k) B (by simp)
    (fun x y z => by simp only [B, Fin.sum_univ_three, Pi.add_apply]; ring)
    (fun a x z => by simp only [B, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring)
    hherm
  have hn : n = 3 := by
    have h1 := Module.finrank_eq_card_basis v
    simpa using h1.symm
  subst hn
  let g : Matrix (Fin 3) (Fin 3) k := Matrix.of (fun i => v i)
  have hg : ∀ i j, (g * h * (g.map τ).transpose) i j = B (v i) (v j) := fun i j => by
    simp [Matrix.mul_apply, B, g]
  have hdiag : ∀ i, ∃ a, algebraMap k₀ k a = B (v i) (v i) := fun i => L2 _ (hherm _ _)
  choose μ hμ using hdiag
  refine ⟨g, ?_, μ, ?_⟩
  · rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact v.linearIndependent
  · ext i j
    rw [hg, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      exact (hμ i).symm
    · exact hv i j hij
