import OMAStatements.S_mo_459972

-- Problem: Invariant factors and commuting matrices over a discrete valuation ring
-- Upstream: formal-conjectures statements/mo-459972.lean:0 (declaration OMA.S_mo_459972.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Counterexample: A = Z_2, p = 2, d = 1, commuting nilpotent-shift matrices on Fin m x Fin m.

namespace MO459972

def Xm {A : Type} [CommRing A] (p : A) (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) A :=
  Matrix.of fun a b => (if a = b then p else 0) +
    (if h : a.1.val + 1 + a.2.val < m then
      (if b = (⟨a.1.val + 1, by omega⟩, a.2) then 1 else 0) else 0)

def Ym {A : Type} [CommRing A] (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) A :=
  Matrix.of fun a b =>
    (if h : a.1.val + a.2.val + 1 < m then
      (if b = (a.1, ⟨a.2.val + 1, by omega⟩) then 1 else 0) else 0)

lemma Xm_mulVec {A : Type} [CommRing A] (p : A) (m : ℕ) (v : Fin m × Fin m → A) (a : Fin m × Fin m) :
    (Xm p m).mulVec v a = p * v a +
      (if h : a.1.val + 1 + a.2.val < m then v (⟨a.1.val + 1, by omega⟩, a.2) else 0) := by
  simp only [Xm, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp
  · split_ifs with h <;> simp

lemma Ym_mulVec {A : Type} [CommRing A] (m : ℕ) (v : Fin m × Fin m → A) (a : Fin m × Fin m) :
    (Ym m).mulVec v a =
      (if h : a.1.val + a.2.val + 1 < m then v (a.1, ⟨a.2.val + 1, by omega⟩) else 0) := by
  simp only [Ym, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h <;> simp

lemma comm_mulVec {A : Type} [CommRing A] (p : A) (m : ℕ) (v : Fin m × Fin m → A) :
    (Xm p m).mulVec ((Ym m).mulVec v) = (Ym m).mulVec ((Xm p m).mulVec v) := by
  funext a
  simp only [Xm_mulVec, Ym_mulVec]
  by_cases h1 : a.1.val + a.2.val + 1 < m <;> by_cases h2 : a.1.val + 1 + a.2.val < m <;>
    simp [h1, h2] <;> first | (intro h; exfalso; omega) | (split_ifs <;> first | rfl | (exfalso; omega))

lemma comm {A : Type} [CommRing A] (p : A) (m : ℕ) : Commute (Xm p m) (Ym m) := by
  have h : ∀ v, (Xm p m * Ym m).mulVec v = (Ym m * Xm p m).mulVec v := by
    intro v; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, comm_mulVec]
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma hyp {A : Type} [CommRing A] (p : A) (m : ℕ) (v : Fin m × Fin m → A) :
    ∃ a b : Fin m × Fin m → A, p ^ 1 • v = (Xm p m).mulVec a + (Ym m).mulVec b := by
  refine ⟨fun c => if m ≤ c.1.val + c.2.val + 1 then v c else 0,
    fun c => if h : 1 ≤ c.2.val then p * v (c.1, ⟨c.2.val - 1, by omega⟩) -
      (if h2 : c.1.val + c.2.val + 1 = m then
        v (⟨c.1.val + 1, by omega⟩, ⟨c.2.val - 1, by omega⟩) else 0) else 0, ?_⟩
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one, Xm_mulVec, Ym_mulVec]
  by_cases h1 : x.1.val + x.2.val + 1 < m
  · have e1 : ¬ m ≤ x.1.val + x.2.val + 1 := by omega
    by_cases h3 : x.1.val + 1 + x.2.val + 1 = m
    · have e2 : x.1.val + 1 + x.2.val < m := by omega
      have e3 : m ≤ x.1.val + 1 + x.2.val + 1 := by omega
      have e4 : x.1.val + (x.2.val + 1) + 1 = m := by omega
      simp [e1, e2, e3, e4, h1]
    · have e4 : ¬ x.1.val + (x.2.val + 1) + 1 = m := by omega
      simp [e1, h1, e4]
      intro h5 h6
      exfalso; omega
  · have e1 : m ≤ x.1.val + x.2.val + 1 := by omega
    have e2 : ¬ x.1.val + 1 + x.2.val < m := by omega
    simp [e1, e2, h1]

lemma obstr {A : Type} [CommRing A] [IsDomain A] (p : A) (hp : Irreducible p) (m N : ℕ)
    (hN : N < m) (a b : Fin m × Fin m → A)
    (hab : p ^ N • Pi.single ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin m)) (1 : A) =
      (Xm p m).transpose.mulVec a + (Ym m).transpose.mulVec b) : False := by
  set u : Fin m × Fin m → A := fun c => if c.2.val = 0 then (-p) ^ c.1.val else 0 with hu
  have hY : (Ym m).mulVec u = 0 := by
    funext c
    simp [Ym_mulVec, hu]
  have hX : ∀ c, p ^ m ∣ (Xm p m).mulVec u c := by
    intro c
    rw [Xm_mulVec]
    by_cases hc : c.2.val = 0
    · by_cases h2 : c.1.val + 1 + c.2.val < m
      · rw [dif_pos h2]
        have e : p * u c + u (⟨c.1.val + 1, by omega⟩, c.2) = 0 := by
          simp only [hu, hc, ↓reduceIte]; ring
        rw [e]; exact dvd_zero _
      · rw [dif_neg h2, add_zero]
        have e : u c = (-1) ^ c.1.val * p ^ c.1.val := by
          simp only [hu, hc, ↓reduceIte]; rw [neg_pow]
        have hpow : p ^ m = p ^ (c.1.val + 1) := by congr 1; omega
        rw [e, hpow]
        exact ⟨(-1) ^ c.1.val, by ring⟩
    · simp [hu, hc]
  have key := congrArg (fun w => u ⬝ᵥ w) hab
  simp only [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hY,
    zero_dotProduct, add_zero] at key
  have hl : u ⬝ᵥ (p ^ N • Pi.single ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin m)) (1 : A))
      = p ^ N := by
    rw [dotProduct_smul, dotProduct_single]
    simp [hu]
  rw [hl] at key
  have hd : p ^ m ∣ p ^ N := by
    rw [key]
    exact Finset.dvd_sum fun c _ => Dvd.dvd.mul_right (hX c) _
  rw [pow_dvd_pow_iff hp.ne_zero hp.not_isUnit] at hd
  omega

end MO459972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro H
  have hp : Irreducible (2 : ℤ_[2]) := by simpa using PadicInt.irreducible_p (p := 2)
  obtain ⟨f, hf⟩ := H ℤ_[2] 2 hp
  obtain ⟨a, b, hab⟩ := hf 1 (Fin (f 1 + 1) × Fin (f 1 + 1)) (MO459972.Xm 2 (f 1 + 1))
    (MO459972.Ym (f 1 + 1)) (MO459972.comm 2 (f 1 + 1))
    (MO459972.hyp 2 (f 1 + 1)) (Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1)
  exact MO459972.obstr 2 hp (f 1 + 1) (f 1) (by omega) a b hab

