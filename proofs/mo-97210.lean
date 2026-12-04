import OMAStatements.S_mo_97210

-- Problem: What is the grading of x(x−1)R[x]? Loopspace for Karoubi-Villamayor K-theory.
-- Upstream: formal-conjectures statements/mo-97210.lean:0 (declaration OMA.S_mo_97210.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Direct proof, see the helper lemmas in the file.


namespace OMA.S_mo_97210


open Polynomial in
theorem core (P Q : Polynomial (Polynomial ℤ)) (hQ : Q * Q = P * Q + P * P * P)
    (h1 : P.eval 1 = X ^ 2 - X) (h2 : Q.eval 1 = X * (X ^ 2 - X)) (h0 : P.coeff 0 = 0)
    (ha : P.map (evalRingHom 0) = 0) (hb : P.map (evalRingHom 1) = 0) : False := by
  have hs : (X ^ 2 - X : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (eval 2) h
    norm_num at this
  have hP : P ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
    exact hs h1.symm
  set K := FractionRing (Polynomial (Polynomial ℤ))
  have hPK : algebraMap (Polynomial (Polynomial ℤ)) K P ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Polynomial (Polynomial ℤ)) K)]
    exact fun h => hP (IsFractionRing.injective _ K h)
  set w : K := algebraMap (Polynomial (Polynomial ℤ)) K Q / algebraMap (Polynomial (Polynomial ℤ)) K P with hwdef
  have key : w * algebraMap (Polynomial (Polynomial ℤ)) K P = algebraMap (Polynomial (Polynomial ℤ)) K Q := div_mul_cancel₀ _ hPK
  have hw : w ^ 2 - w - algebraMap (Polynomial (Polynomial ℤ)) K P = 0 := by
    have hQ' := congrArg (algebraMap (Polynomial (Polynomial ℤ)) K) hQ
    simp only [map_mul, map_add] at hQ'
    have : (w ^ 2 - w - algebraMap (Polynomial (Polynomial ℤ)) K P) * (algebraMap (Polynomial (Polynomial ℤ)) K P) ^ 2 = 0 := by
      linear_combination (w * algebraMap (Polynomial (Polynomial ℤ)) K P + algebraMap (Polynomial (Polynomial ℤ)) K Q - algebraMap (Polynomial (Polynomial ℤ)) K P) * key + hQ'
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hPK
  have hint : IsIntegral (Polynomial (Polynomial ℤ)) w := by
    refine ⟨X ^ 2 - X - C P, ?_, ?_⟩
    · have : (X ^ 2 - X - C P : Polynomial (Polynomial (Polynomial ℤ))) = X ^ 2 - (X + C P) := by ring
      rw [this]
      apply Polynomial.monic_X_pow_sub
      compute_degree!
    · simp [eval₂_sub, hw]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hQy : Q = y * P := by
    apply IsFractionRing.injective _ K
    rw [map_mul, hy, key]
  have hPy : P = y ^ 2 - y := by
    rw [hQy] at hQ
    have : P * P * (y ^ 2 - y - P) = 0 := by linear_combination hQ
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (mul_eq_zero.mp h) (by tauto)
    · linear_combination -h
  -- t = 1
  have hy1 : y.eval 1 = X := by
    have e1 : (y.eval 1) ^ 2 - y.eval 1 = X ^ 2 - X := by
      rw [← h1, hPy]; simp
    have e2 : (y.eval 1) * (X ^ 2 - X) = X * (X ^ 2 - X) := by
      rw [← h2, hQy, eval_mul, h1]
    exact mul_right_cancel₀ hs e2
  -- x = 0 line
  have hya : y.map (evalRingHom 0) = 0 := by
    have e : (y.map (evalRingHom 0)) * (y.map (evalRingHom 0) - 1) = 0 := by
      have := congrArg (Polynomial.map (evalRingHom (0 : ℤ))) hPy
      rw [ha] at this
      simp only [Polynomial.map_sub, Polynomial.map_pow] at this
      linear_combination -this
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · exfalso
      have h' := congrArg (eval 1) h
      rw [eval_sub, eval_one_map, hy1] at h'
      simp at h'
  have hyb : y.map (evalRingHom 1) = 1 := by
    have e : (y.map (evalRingHom 1)) * (y.map (evalRingHom 1) - 1) = 0 := by
      have := congrArg (Polynomial.map (evalRingHom (1 : ℤ))) hPy
      rw [hb] at this
      simp only [Polynomial.map_sub, Polynomial.map_pow] at this
      linear_combination -this
    rcases mul_eq_zero.mp e with h | h
    · exfalso
      have h' := congrArg (eval 1) h
      rw [eval_one_map, hy1] at h'
      simp at h'
    · exact sub_eq_zero.mp h
  -- t = 0
  have hz : (y.eval 0) * (y.eval 0 - 1) = 0 := by
    have := congrArg (eval 0) hPy
    rw [← coeff_zero_eq_eval_zero, h0] at this
    simp only [eval_sub, eval_pow] at this
    linear_combination -this
  have za : (y.eval 0).eval 0 = 0 := by
    have := congrArg (eval 0) hya
    rw [eval_zero_map] at this
    simpa using this
  have zb : (y.eval 0).eval 1 = 1 := by
    have := congrArg (eval 0) hyb
    rw [eval_zero_map] at this
    simpa using this
  rcases mul_eq_zero.mp hz with h | h
  · rw [h] at zb; simp at zb
  · rw [sub_eq_zero] at h
    rw [h] at za; simp at za

theorem main_aux :
    ¬ (∀ (B : Type u) [Ring B] (R : NonUnitalSubring B),
      ∃ G : ℕ → AddSubgroup (Polynomial B),
        G 0 = ⊥ ∧
        (∀ (i : ℕ) (p : Polynomial B), p ∈ G i → p ∈ loopSet R) ∧
        (∀ p ∈ loopSet R, ∃! h : Polynomial (Polynomial B),
          h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i) ∧
        (∀ (i j : ℕ) (p q : Polynomial B),
          p ∈ G i → q ∈ G j → p * q ∈ G (i + j))) := by
  intro H
  obtain ⟨G, hG0, hGL, hU, hM⟩ := H (ULift.{u} ℤ) ⊤
  have hmul : ∀ f g : Polynomial (Polynomial (ULift.{u} ℤ)), (∀ i, f.coeff i ∈ G i) →
      (∀ i, g.coeff i ∈ G i) → ∀ k, (f * g).coeff k ∈ G k := by
    intro f g hf hg k
    rw [Polynomial.coeff_mul]
    refine AddSubgroup.sum_mem _ (fun x hx => ?_)
    obtain ⟨a, b⟩ := x
    have : a + b = k := by simpa using hx
    rw [← this]
    exact hM _ _ _ _ (hf _) (hg _)
  have hs : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ULift.{u} ℤ)) ∈ loopSet ⊤ :=
    ⟨1, fun _ => trivial, by ring⟩
  have hy : (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X) : Polynomial (ULift.{u} ℤ)) ∈
      loopSet ⊤ := ⟨Polynomial.X, fun _ => trivial, by ring⟩
  have hyy : (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X)) *
      (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X)) ∈ loopSet (⊤ : NonUnitalSubring (ULift.{u} ℤ)) :=
    ⟨Polynomial.X * Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X), fun _ => trivial, by ring⟩
  obtain ⟨P, ⟨hP1, hPG⟩, -⟩ := hU _ hs
  obtain ⟨Q, ⟨hQ1, hQG⟩, -⟩ := hU _ hy
  obtain ⟨_, _, huniq⟩ := hU _ hyy
  have e1 := huniq (Q * Q) ⟨by rw [Polynomial.eval_mul, hQ1], hmul _ _ hQG hQG⟩
  have e2 := huniq (P * Q + P * P * P) ⟨by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, hP1, hQ1]
      ring, fun k => by
      rw [Polynomial.coeff_add]
      exact add_mem (hmul _ _ hPG hQG k) (hmul _ _ (hmul _ _ hPG hPG) hPG k)⟩
  have hQ : Q * Q = P * Q + P * P * P := e1.trans e2.symm
  set φ : Polynomial (ULift.{u} ℤ) →+* Polynomial ℤ :=
    Polynomial.mapRingHom (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom with hφ
  have hφX : φ Polynomial.X = Polynomial.X := by simp [hφ]
  have hcoef : ∀ (c : ℤ), (c = 0 ∨ c = 1) → ∀ i, Polynomial.eval c (φ (P.coeff i)) = 0 := by
    intro c hc i
    obtain ⟨q, -, hq⟩ := hGL i _ (hPG i)
    rw [hq, map_mul, map_sub, map_pow, hφX, Polynomial.eval_mul]
    rcases hc with rfl | rfl <;> simp
  apply core (P.map φ) (Q.map φ)
  · have := congrArg (Polynomial.map φ) hQ
    simpa only [Polynomial.map_mul, Polynomial.map_add] using this
  · rw [Polynomial.eval_one_map, hP1, map_sub, map_pow, hφX]
  · rw [Polynomial.eval_one_map, hQ1, map_mul, map_sub, map_pow, hφX]
  · rw [Polynomial.coeff_map]
    have := hPG 0
    rw [hG0, AddSubgroup.mem_bot] at this
    rw [this, map_zero]
  · ext i : 1
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom]
    exact hcoef 0 (Or.inl rfl) i
  · ext i : 1
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom]
    exact hcoef 1 (Or.inr rfl) i


end OMA.S_mo_97210

theorem OMA.solution : type_of% @OMA.S_mo_97210.main := @OMA.S_mo_97210.main_aux
