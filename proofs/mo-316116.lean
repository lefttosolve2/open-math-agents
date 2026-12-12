import OMAStatements.S_mo_316116
import Mathlib

-- Problem: mo-316116
-- Upstream: https://mathoverflow.net/questions/316116
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_316116 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  classical
  have dec : ∀ r : Cell, r = r.1 • gen + r.2 • act gen := by decide
  have symmAug : ∀ r, aug (act r) = aug r := by decide
  have inv : (∀ (B : Type) [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B),
      (∀ r, f (act r) = f r) ↔
        (∀ r, f r = aug r • f gen) ∧ (∀ r, f (boundary r) = 0)) := by
    intro B _ _ f
    constructor
    · intro h
      have hf (r : Cell) : f r = aug r • f gen := by
        calc
          f r = f (r.1 • gen + r.2 • act gen) := congrArg f (dec r)
          _ = _ := by rw [map_add, map_smul, map_smul, h, ← add_smul]; rfl
      refine ⟨hf, fun r => ?_⟩
      have hz : ∀ t, aug (boundary t) = 0 := by decide
      rw [hf, hz, zero_smul]
    · rintro ⟨h, -⟩ r
      rw [h, symmAug, ← h]
  have poly : (∀ (B : Type) [CommRing B] (p : Polynomial B) (q k : ℕ),
      (∀ ρ : Polynomial B →+* B, (∀ a, ρ (Polynomial.C a) = a) → ρ Polynomial.X = 0 →
        ρ p = restrictPoint p) ∧
      restrictPoint p = p.coeff 0 ∧
      (0 < q → ∀ x : B, x ≠ 0 → proposedSq p q 0 ≠ x) ∧
      proposedSq p q k = (if k = q then coefficientSq p q k else 0) ∧
      (proposedSq p q k = coefficientSq p q k ↔ k = q ∨ coefficientSq p q k = 0)) := by
    intro B _ p q k
    have hp (j : ℕ) : proposedSq p q j = if j = q then coefficientSq p q j else 0 := by
      unfold proposedSq restrictPoint coefficientSq
      rw [← coeff_zero_eq_eval_zero, coeff_monomial]
      split_ifs <;> first | rfl | omega
    refine ⟨?_, (coeff_zero_eq_eval_zero p).symm, ?_, hp k, ?_⟩
    · intro ρ hc hx
      have he : ρ = evalRingHom 0 := ringHom_ext (fun a => by simp [hc]) (by simp [hx])
      rw [he]
      rfl
    · intro h x hn
      rw [hp, if_neg (by omega)]
      exact Ne.symm hn
    · rw [hp]
      by_cases h : k = q <;> simp [h, eq_comm]
  refine ⟨?_, inv, poly, ?_, ?_, ?_, ?_⟩
  · have h₁ : ∀ r, boundary (boundary r) = 0 := by decide
    have h₂ : ∀ r, aug (boundary r) = 0 := by decide
    have h₃ : ∀ r : Cell, aug r = 0 → boundary (r.1, 0) = r := by decide
    have h₄ : ∀ r : Cell, boundary r = 0 → boundary (r.1, 0) = r := by decide
    refine ⟨fun x => ⟨(x, 0), add_zero x⟩, dec, by decide, ?_, ?_⟩
    · ext r
      exact ⟨by rintro ⟨t, rfl⟩; exact h₂ t, fun h => ⟨_, h₃ r h⟩⟩
    · ext r
      exact ⟨by rintro ⟨t, rfl⟩; exact h₁ t, fun h => ⟨_, h₄ r h⟩⟩
  · intro A B _ _ _ _ F h x q k
    have hc (j : ℕ) : coefficientSq (expansion F x q) q j = maySq F x q j := by
      unfold coefficientSq maySq mayD
      by_cases hj : j ≤ q
      · rw [if_pos hj, if_neg (by omega), show ((q : ℤ) - j).toNat = q - j by omega]
        simp only [expansion, finsetSum_coeff, coeff_monomial]
        rw [Finset.sum_ite_eq' _ (q-j), if_pos (Finset.mem_range.mpr (by omega))]
        exact h _ _ x x
      · rw [if_neg hj, if_pos (by omega)]
    refine ⟨?_, hc k, ?_, ?_⟩
    · intro i r
      obtain ⟨ha, hb⟩ := (inv B (contract F x i)).mp (fun t => h i t x x)
      refine ⟨?_, hb r⟩
      rw [ha]
      rw [mayD, if_neg (by omega), Int.toNat_natCast]
      rfl
    · simpa [coefficientSq, restrictPoint, coeff_zero_eq_eval_zero] using hc q
    · intro hk hn
      rw [(poly B _ q k).2.2.2.1, if_neg hk.ne]
      exact Ne.symm hn
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · exact (Set.finite_singleton 0).subset (by simp [Function.support])
    · simp [ite_pow]
  · intro b
    apply Subtype.ext
    funext i
    exact neg_neg _
  · intro X _ hx q b
    have rel (w : W) (a c : Co X q) :
        balancedInput (w ∘ antipode) c a = balancedInput w a c :=
      (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨w, c, a, rfl⟩)
    have bad : ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c := by
      have ne : antipode b ≠ b := by
        intro he
        have hz : b.val = 0 := by
          funext i
          have hi : -b.val i = b.val i := congrArg (fun t : SphereInf => t.val i) he
          change b.val i = 0
          linarith
        simpa [hz] using b.property.2
      intro hh
      have he := congrFun (hh (fun t => if t = b then 1 else 0) (fun _ => 1) (fun _ => 1))
        (ContinuousMap.const _ (Classical.choice hx))
      change (if antipode b = b then (1 : K) else 0) * 1 * 1 =
        (if b = b then (1 : K) else 0) * 1 * 1 at he
      simp [ne] at he
    refine ⟨fun _ _ _ _ => rfl, ?_, bad, ?_⟩
    · intro F
      constructor
      · intro h
        have hk : relations X q ≤ LinearMap.ker F := by
          apply Submodule.span_le.mpr
          rintro z ⟨w, a, c, rfl⟩
          change F (pureInput (w ∘ antipode) a c - pureInput w c a) = 0
          rw [map_sub, h, sub_self]
        exact ⟨(relations X q).liftQ F hk, fun _ => rfl⟩
      · rintro ⟨T, ht⟩ w a c
        rw [← ht, ← ht (pureInput w a c)]
        exact congrArg T (rel w a c)
    · rintro ⟨T, ht⟩
      apply bad
      intro w a c
      rw [← ht, ← ht w a c, rel]
