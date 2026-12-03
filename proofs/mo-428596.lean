import OMAStatements.S_mo_428596
import Mathlib

open OMA.S_mo_428596

private def piQ8 : QuaternionGroup 2 → Bool × Bool
  | .a i => (decide (i = 1 ∨ i = 3), false)
  | .xa i => (decide (i = 1 ∨ i = 3), true)

private def vadd (p q : Bool × Bool) : Bool × Bool :=
  (xor p.1 q.1, xor p.2 q.2)

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  have hpi_mul : ∀ g h : QuaternionGroup 2, piQ8 (g * h) = vadd (piQ8 g) (piQ8 h) := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  have hpi_inv : ∀ g : QuaternionGroup 2, piQ8 g⁻¹ = piQ8 g := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hpi_eq : ∀ g h : QuaternionGroup 2, piQ8 g = piQ8 h → g = h ∨ g = QuaternionGroup.a 2 * h := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  have hpi_ord4 : ∀ g : QuaternionGroup 2, piQ8 g ≠ (false, false) →
      g⁻¹ = QuaternionGroup.a 2 * g ∧ g ≠ g⁻¹ := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hpi_zero : ∀ g : QuaternionGroup 2, piQ8 g = (false, false) → g ^ 2 = 1 := by
    rintro (i | i) <;> fin_cases i <;> decide
  have hord4 : ∀ g : QuaternionGroup 2, orderOf g = 4 → piQ8 g ≠ (false, false) := by
    intro g hg h0
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hpi_zero g h0)
    rw [hg] at hdvd
    exact absurd hdvd (by decide)
  have hv4 : ∀ a b : Bool × Bool, a ≠ (false, false) → b ≠ (false, false) → a ≠ b →
      vadd a b ≠ (false, false) ∧ vadd a b ≠ a ∧ vadd a b ≠ b ∧
      (∀ p q : Bool × Bool,
        ((p = (false, false) ∨ p = vadd a b) ∧ (q = a ∨ q = b)) ∨
        ((p = a ∨ p = b) ∧ (q = (false, false) ∨ q = vadd a b)) ↔
        (vadd p q = a ∨ vadd p q = b)) := by
    decide
  have hvadd_comm : ∀ p q : Bool × Bool, vadd p q = vadd q p := by decide
  have hvadd_self : ∀ p : Bool × Bool, vadd p p = (false, false) := by decide
  intro x y hx_ord hy_ord hyx hyxi
  have hx0 : piQ8 x ≠ (false, false) := hord4 x hx_ord
  have hy0 : piQ8 y ≠ (false, false) := hord4 y hy_ord
  have hxy_pi : piQ8 x ≠ piQ8 y := by
    intro heq
    rcases hpi_eq y x heq.symm with rfl | h2
    · exact hyx rfl
    · exact hyxi (h2.trans (hpi_ord4 x hx0).1.symm)
  obtain ⟨hsum0, hsuma, hsumb, hbip⟩ := hv4 (piQ8 x) (piQ8 y) hx0 hy0 hxy_pi
  have hxy_ne0 : piQ8 (x * y) ≠ (false, false) := by rw [hpi_mul]; exact hsum0
  let f : Fin 4 ⊕ Fin 4 → QuaternionGroup 2 :=
    Sum.elim ![QuaternionGroup.a 0, QuaternionGroup.a 2, x * y, (x * y)⁻¹] ![x, x⁻¹, y, y⁻¹]
  let bucket : Fin 4 ⊕ Fin 4 → Fin 4
    | .inl 0 => 0
    | .inl 1 => 0
    | .inl 2 => 1
    | .inl 3 => 1
    | .inr 0 => 2
    | .inr 1 => 2
    | .inr 2 => 3
    | .inr 3 => 3
  let bucketPi : Fin 4 → Bool × Bool
    | 0 => (false, false)
    | 1 => vadd (piQ8 x) (piQ8 y)
    | 2 => piQ8 x
    | 3 => piQ8 y
  have hf_bp : ∀ u : Fin 4 ⊕ Fin 4, piQ8 (f u) = bucketPi (bucket u) := by
    rintro (i | i) <;> fin_cases i
    · rfl
    · rfl
    · exact hpi_mul x y
    · exact (hpi_inv (x * y)).trans (hpi_mul x y)
    · rfl
    · exact hpi_inv x
    · rfl
    · exact hpi_inv y
  have hbp_inj : Function.Injective bucketPi := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [bucketPi] at hab <;> try rfl
    all_goals
      first | exact absurd hab hsum0.symm | exact absurd hab hsum0
            | exact absurd hab hx0.symm | exact absurd hab hx0
            | exact absurd hab hy0.symm | exact absurd hab hy0
            | exact absurd hab hsuma | exact absurd hab hsuma.symm
            | exact absurd hab hsumb | exact absurd hab hsumb.symm
            | exact absurd hab hxy_pi | exact absurd hab hxy_pi.symm
  have hf_inj : Function.Injective f := by
    have h02 : (QuaternionGroup.a 0 : QuaternionGroup 2) ≠ QuaternionGroup.a 2 := by decide
    have hxy_inv : x * y ≠ (x * y)⁻¹ := (hpi_ord4 (x * y) hxy_ne0).2
    have hx_inv : x ≠ x⁻¹ := (hpi_ord4 x hx0).2
    have hy_inv : y ≠ y⁻¹ := (hpi_ord4 y hy0).2
    intro u v huv
    have hb : bucket u = bucket v := hbp_inj (by rw [← hf_bp, ← hf_bp, huv])
    rcases u with i | i <;> fin_cases i <;> rcases v with j | j <;> fin_cases j <;>
      first | rfl | (exfalso; exact absurd hb (by decide))
            | (dsimp [f] at huv; exfalso;
               first | exact h02 huv | exact h02 huv.symm
                     | exact hxy_inv huv | exact hxy_inv huv.symm
                     | exact hx_inv huv | exact hx_inv huv.symm
                     | exact hy_inv huv | exact hy_inv huv.symm)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, QuaternionGroup.card]⟩
  let e : Fin 4 ⊕ Fin 4 ≃ QuaternionGroup 2 := Equiv.ofBijective f hf_bij
  have hadj_iff : ∀ g h : QuaternionGroup 2,
      (cayley x y).Adj g h ↔ vadd (piQ8 g) (piQ8 h) = piQ8 x ∨ vadd (piQ8 g) (piQ8 h) = piQ8 y := by
    intro g h
    have hmem : ∀ z : QuaternionGroup 2,
        (z = x ∨ z = x⁻¹ ∨ z = y ∨ z = y⁻¹) ↔ piQ8 z = piQ8 x ∨ piQ8 z = piQ8 y := by
      intro z
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp [hpi_inv]
      · rintro (hz | hz)
        · rcases hpi_eq z x hz with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (h2.trans (hpi_ord4 x hx0).1.symm))
        · rcases hpi_eq z y hz with rfl | h2
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (h2.trans (hpi_ord4 y hy0).1.symm)))
    simp only [cayley, SimpleGraph.fromRel_adj, hmem, hpi_mul, hpi_inv,
      hvadd_comm (piQ8 h), or_self]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro heq
    subst heq
    rw [hvadd_self] at h
    rcases h with h | h
    · exact hx0 h.symm
    · exact hy0 h.symm
  have hf_side : ∀ u : Fin 4 ⊕ Fin 4,
      (u.isLeft → piQ8 (f u) = (false, false) ∨ piQ8 (f u) = vadd (piQ8 x) (piQ8 y)) ∧
      (u.isRight → piQ8 (f u) = piQ8 x ∨ piQ8 (f u) = piQ8 y) := by
    intro u
    rw [hf_bp]
    rcases u with i | i <;> fin_cases i <;> simp [bucket, bucketPi]
  refine ⟨SimpleGraph.Iso.symm ⟨e, ?_⟩⟩
  intro u v
  change (cayley x y).Adj (f u) (f v) ↔ (completeBipartiteGraph (Fin 4) (Fin 4)).Adj u v
  rw [hadj_iff, ← hbip (piQ8 (f u)) (piQ8 (f v))]
  rcases u with i | i <;> rcases v with j | j
  · have hu := (hf_side (.inl i)).1 rfl
    have hv := (hf_side (.inl j)).1 rfl
    have hrhs : ¬ (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (.inl i) (.inl j) := by
      simp [completeBipartiteGraph_adj]
    refine iff_of_false ?_ hrhs
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · rcases hv with hv | hv <;> rw [hv] at h <;> rcases h with h | h <;>
        first | exact hx0 h.symm | exact hy0 h.symm | exact hsuma h | exact hsumb h
    · rcases hu with hu | hu <;> rw [hu] at h <;> rcases h with h | h <;>
        first | exact hx0 h.symm | exact hy0 h.symm | exact hsuma h | exact hsumb h
  · have hu := (hf_side (.inl i)).1 rfl
    have hv := (hf_side (.inr j)).2 rfl
    have hrhs : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (.inl i) (.inr j) := by
      simp [completeBipartiteGraph_adj]
    exact iff_of_true (Or.inl ⟨hu, hv⟩) hrhs
  · have hu := (hf_side (.inr i)).2 rfl
    have hv := (hf_side (.inl j)).1 rfl
    have hrhs : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (.inr i) (.inl j) := by
      simp [completeBipartiteGraph_adj]
    exact iff_of_true (Or.inr ⟨hu, hv⟩) hrhs
  · have hu := (hf_side (.inr i)).2 rfl
    have hv := (hf_side (.inr j)).2 rfl
    have hrhs : ¬ (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (.inr i) (.inr j) := by
      simp [completeBipartiteGraph_adj]
    refine iff_of_false ?_ hrhs
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · rcases hu with hu | hu <;> rw [hu] at h <;> rcases h with h | h <;>
        first | exact hx0 h | exact hy0 h | exact hsuma h.symm | exact hsumb h.symm
    · rcases hv with hv | hv <;> rw [hv] at h <;> rcases h with h | h <;>
        first | exact hx0 h | exact hy0 h | exact hsuma h.symm | exact hsumb h.symm
