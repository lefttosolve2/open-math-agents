import OMAStatements.S_mo_128822

open scoped BigOperators

lemma OMA.mo_128822_key {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (w : X → ℤ) (hfree : ∀ p : X, Function.Injective (fun g : G => g • p))
    (hinv : ∀ (g : G) (p : X), w (g • p) = w p) :
    (Fintype.card G : ℤ) ∣ ∑ p, w p := by
  classical
  let s : Setoid X := MulAction.orbitRel G X
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  have hbij : Function.Bijective (fun qg : Quotient s × G => qg.2 • qg.1.out) := by
    constructor
    · rintro ⟨q, g⟩ ⟨q', g'⟩ h
      have h' : g • q.out = g' • q'.out := h
      have hq : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        apply Quotient.sound
        change q.out ∈ MulAction.orbit G q'.out
        refine ⟨g⁻¹ * g', ?_⟩
        change (g⁻¹ * g') • q'.out = q.out
        rw [mul_smul, ← h', inv_smul_smul]
      subst hq
      have hg : g = g' := hfree _ h'
      rw [hg]
    · intro p
      have h : (Quotient.mk s p).out ∈ MulAction.orbit G p := Quotient.mk_out (s := s) p
      obtain ⟨g, hg⟩ := h
      refine ⟨(Quotient.mk s p, g⁻¹), ?_⟩
      change g⁻¹ • (Quotient.mk s p).out = p
      have hg' : g • p = (Quotient.mk s p).out := hg
      rw [← hg', inv_smul_smul]
  have hsum : ∑ p, w p = ∑ q : Quotient s, (Fintype.card G : ℤ) * w q.out := by
    rw [← Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun qg => w (qg.2 • qg.1.out)) w
      (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [hinv]
  rw [hsum, ← Finset.mul_sum]
  exact dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  intro G I _ _ A P _ _ w hA hfree hinv i j
  rw [hA i j]
  exact OMA.mo_128822_key (w i j) (hfree i j) (hinv i j)
