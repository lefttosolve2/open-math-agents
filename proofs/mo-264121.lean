import OMAStatements.S_mo_264121
import Mathlib

/-!
All parts are elementary. The Laurent statements are case splits on the indices. For the
doubled line, each punctured point is moved by the torus to one of the representatives
`(1, 0)`, `(0, 1)`, `(t, 1)`, which gives invariance, orbit separation and the universal
property. For the gluing statement the quotient map sends a point of `U₁` to the left chart
and any other point to the right chart; the overlap relation makes both descriptions agree.
For the nilpotent cone, a nonzero nilpotent matrix is conjugated to the Jordan block by an
explicit matrix (two cases, `c = 0` or `c ≠ 0`), and conversely by its adjugate.
-/

open OMA.S_mo_264121 in
theorem OMA.solution : type_of% @OMA.S_mo_264121.main := by
  have hart : ∀ (R : Type) [CommRing R] (p : Laurent2 R),
      (isRegOnX p ∧ isRegOnY p ↔ isPoly2 p) := by
    intro R _ p
    constructor
    · intro h i j hij
      rcases hij with hi | hj
      · exact h.2 i j hi
      · exact h.1 i j hj
    · intro h
      exact ⟨fun i j hj => h i j (Or.inr hj), fun i j hi => h i j (Or.inl hi)⟩
  have hdiag : ∀ (R : Type) [CommRing R] (p : Laurent2 R), isPolyInXY p →
      ∀ i j : ℤ, (i < 0 ∨ j < 0) → p i j = 0 := by
    intro R _ p h i j hij
    by_cases e : i = j
    · subst e
      rcases hij with hi | hi
      · exact h.2 i hi
      · exact h.2 i hi
    · exact h.1 i j e
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro R _ p
    refine ⟨hart R p, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact ⟨h.2, fun n hn => h.1 n n hn⟩
      · intro h
        exact ⟨fun i j hj => hdiag R p h i j (Or.inr hj), h.1⟩
    · constructor
      · intro h
        exact ⟨h.2, fun n hn => h.1 n n hn⟩
      · intro h
        exact ⟨fun i j hi => hdiag R p h i j (Or.inl hi), h.1⟩
    · constructor
      · intro h
        exact ⟨h.2, fun n hn => h.1 n n (Or.inl hn)⟩
      · intro h
        exact ⟨fun i j hij => hdiag R p h i j hij, h.1⟩
  · intro k _ p
    refine ⟨?_, ?_, ?_⟩
    · simp [gmAct]
    · intro α β _ _
      simp only [gmAct, Prod.mk.injEq]
      exact ⟨by ring, by rw [mul_inv]; ring⟩
    · intro α hα
      simp [gmAct, inPuncturedPlane, hα]
  · intro k _ _
    have qnz : ∀ (p : k × k) (h : p.1 * p.2 ≠ 0),
        qDbl p = DoubledLine.nonzero (p.1 * p.2) h := fun p h => dif_neg h
    have q1 : ∀ p : k × k, p.1 ≠ 0 → p.2 = 0 → qDbl p = DoubledLine.origin1 := by
      intro p h1 h2
      simp [qDbl, h1, h2]
    have q2 : ∀ p : k × k, p.1 = 0 → qDbl p = DoubledLine.origin2 := by
      intro p h
      simp [qDbl, h]
    have hnzcongr : ∀ (s t : k) (hs : s ≠ 0) (ht : t ≠ 0), s = t →
        DoubledLine.nonzero s hs = DoubledLine.nonzero t ht := by
      intro s t hs ht e
      subst e
      rfl
    have cls : ∀ p : k × k, inPuncturedPlane p →
        (∃ h : p.1 * p.2 ≠ 0, qDbl p = DoubledLine.nonzero (p.1 * p.2) h) ∨
        (p.1 ≠ 0 ∧ p.2 = 0 ∧ qDbl p = DoubledLine.origin1) ∨
        (p.1 = 0 ∧ p.2 ≠ 0 ∧ qDbl p = DoubledLine.origin2) := by
      intro p hp
      by_cases h : p.1 * p.2 = 0
      · by_cases hx : p.1 = 0
        · exact Or.inr (Or.inr ⟨hx, Or.resolve_left hp (not_not.mpr hx), q2 p hx⟩)
        · have hy : p.2 = 0 := (mul_eq_zero.mp h).resolve_left hx
          exact Or.inr (Or.inl ⟨hx, hy, q1 p hx hy⟩)
      · exact Or.inl ⟨h, qnz p h⟩
    have hinv : ∀ (α : k) (p : k × k), α ≠ 0 → qDbl (gmAct α p) = qDbl p := by
      intro α p hα
      have hprod : (gmAct α p).1 * (gmAct α p).2 = p.1 * p.2 := by
        show α * p.1 * (α⁻¹ * p.2) = p.1 * p.2
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hα, one_mul]
      by_cases h : p.1 * p.2 = 0
      · by_cases hx : p.1 = 0
        · have hx' : (gmAct α p).1 = 0 := by
            show α * p.1 = 0
            rw [hx, mul_zero]
          rw [q2 (gmAct α p) hx', q2 p hx]
        · have hy : p.2 = 0 := (mul_eq_zero.mp h).resolve_left hx
          have hx' : (gmAct α p).1 ≠ 0 := mul_ne_zero hα hx
          have hy' : (gmAct α p).2 = 0 := by
            show α⁻¹ * p.2 = 0
            rw [hy, mul_zero]
          rw [q1 (gmAct α p) hx' hy', q1 p hx hy]
      · have h' : (gmAct α p).1 * (gmAct α p).2 ≠ 0 := by
          rw [hprod]
          exact h
        rw [qnz (gmAct α p) h', qnz p h]
        exact hnzcongr _ _ _ _ hprod
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hinv, ?_, ?_, ?_⟩
    · intro h
      simp [chart1, chart2] at h
    · intro t ht
      simp [chart1, chart2, ht]
    · intro t₁ t₂ h
      unfold chart1 at h
      split_ifs at h with h1 h2 h2
      · exact h1.trans h2.symm
      · exact DoubledLine.nonzero.inj h
    · intro t₁ t₂ h
      unfold chart2 at h
      split_ifs at h with h1 h2 h2
      · exact h1.trans h2.symm
      · exact DoubledLine.nonzero.inj h
    · intro p₁ p₂ hp₁ hp₂
      constructor
      · intro h
        rcases cls p₁ hp₁ with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩
        · rcases cls p₂ hp₂ with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩
          · rw [e1, e2] at h
            have es : p₁.1 * p₁.2 = p₂.1 * p₂.2 := DoubledLine.nonzero.inj h
            have hx1 : p₁.1 ≠ 0 := left_ne_zero_of_mul a1
            have hx2 : p₂.1 ≠ 0 := left_ne_zero_of_mul a2
            refine ⟨p₂.1 / p₁.1, div_ne_zero hx2 hx1, ?_⟩
            apply Prod.ext
            · show p₂.1 / p₁.1 * p₁.1 = p₂.1
              exact div_mul_cancel₀ _ hx1
            · show (p₂.1 / p₁.1)⁻¹ * p₁.2 = p₂.2
              rw [inv_div, div_mul_eq_mul_div, es]
              exact mul_div_cancel_left₀ _ hx2
          · rw [e1, e2] at h
            cases h
          · rw [e1, e2] at h
            cases h
        · rcases cls p₂ hp₂ with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩
          · rw [e1, e2] at h
            cases h
          · refine ⟨p₂.1 / p₁.1, div_ne_zero a2 a1, ?_⟩
            apply Prod.ext
            · show p₂.1 / p₁.1 * p₁.1 = p₂.1
              exact div_mul_cancel₀ _ a1
            · show (p₂.1 / p₁.1)⁻¹ * p₁.2 = p₂.2
              rw [b1, b2, mul_zero]
          · rw [e1, e2] at h
            cases h
        · rcases cls p₂ hp₂ with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩
          · rw [e1, e2] at h
            cases h
          · rw [e1, e2] at h
            cases h
          · refine ⟨p₁.2 / p₂.2, div_ne_zero b1 b2, ?_⟩
            apply Prod.ext
            · show p₁.2 / p₂.2 * p₁.1 = p₂.1
              rw [a1, a2, mul_zero]
            · show (p₁.2 / p₂.2)⁻¹ * p₁.2 = p₂.2
              rw [inv_div]
              exact div_mul_cancel₀ _ b1
      · rintro ⟨α, hα, rfl⟩
        exact (hinv α p₁ hα).symm
    · intro Y f hf
      have hf' : ∀ α : k, α ≠ 0 → ∀ u v : {p : k × k // inPuncturedPlane p},
          v.1 = gmAct α u.1 → f v = f u := by
        intro α hα u v h
        obtain ⟨v, hv⟩ := v
        change v = gmAct α u.1 at h
        subst h
        exact hf α hα u hv
      obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : DoubledLine k → Y,
          g DoubledLine.origin1 = f ⟨((1 : k), (0 : k)), Or.inl one_ne_zero⟩ ∧
          g DoubledLine.origin2 = f ⟨((0 : k), (1 : k)), Or.inr one_ne_zero⟩ ∧
          ∀ (t : k) (ht : t ≠ 0),
            g (DoubledLine.nonzero t ht) = f ⟨(t, (1 : k)), Or.inr one_ne_zero⟩ :=
        ⟨fun d => match d with
          | DoubledLine.origin1 => f ⟨((1 : k), (0 : k)), Or.inl one_ne_zero⟩
          | DoubledLine.origin2 => f ⟨((0 : k), (1 : k)), Or.inr one_ne_zero⟩
          | DoubledLine.nonzero t _ => f ⟨(t, (1 : k)), Or.inr one_ne_zero⟩,
          rfl, rfl, fun _ _ => rfl⟩
      refine ⟨g, ?_, ?_⟩
      · intro u
        rcases cls u.1 u.2 with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩
        · have hy : u.1.2 ≠ 0 := right_ne_zero_of_mul a
          rw [e, hg3]
          refine hf' u.1.2 hy u _ ?_
          apply Prod.ext
          · show u.1.1 * u.1.2 = u.1.2 * u.1.1
            exact mul_comm _ _
          · show (1 : k) = u.1.2⁻¹ * u.1.2
            exact (inv_mul_cancel₀ hy).symm
        · rw [e, hg1]
          refine hf' u.1.1⁻¹ (inv_ne_zero a) u _ ?_
          apply Prod.ext
          · show (1 : k) = u.1.1⁻¹ * u.1.1
            exact (inv_mul_cancel₀ a).symm
          · show (0 : k) = u.1.1⁻¹⁻¹ * u.1.2
            rw [b, mul_zero]
        · rw [e, hg2]
          refine hf' u.1.2 b u _ ?_
          apply Prod.ext
          · show (0 : k) = u.1.2 * u.1.1
            rw [a, mul_zero]
          · show (1 : k) = u.1.2⁻¹ * u.1.2
            exact (inv_mul_cancel₀ b).symm
      · intro g' hg'
        funext d
        cases d with
        | origin1 =>
          exact ((congrArg g' (q1 ((1 : k), (0 : k)) one_ne_zero rfl)).symm.trans
            (hg' ⟨((1 : k), (0 : k)), Or.inl one_ne_zero⟩)).trans hg1.symm
        | origin2 =>
          exact ((congrArg g' (q2 ((0 : k), (1 : k)) rfl)).symm.trans
            (hg' ⟨((0 : k), (1 : k)), Or.inr one_ne_zero⟩)).trans hg2.symm
        | nonzero t ht =>
          have ht' : ((t, (1 : k)) : k × k).1 * ((t, (1 : k)) : k × k).2 ≠ 0 := by
            show t * 1 ≠ 0
            rw [mul_one]
            exact ht
          have e : qDbl (t, (1 : k)) = DoubledLine.nonzero t ht :=
            (qnz (t, (1 : k)) ht').trans (hnzcongr _ _ _ _ (mul_one t))
          exact ((congrArg g' e).symm.trans
            (hg' ⟨(t, (1 : k)), Or.inr one_ne_zero⟩)).trans (hg3 t ht).symm
    · rintro ⟨h, hh⟩
      have a' : h 0 = DoubledLine.origin1 := by
        have a := hh ((1 : k), (0 : k)) (Or.inl one_ne_zero)
        rw [q1 ((1 : k), (0 : k)) one_ne_zero rfl] at a
        simpa using a
      have b' : h 0 = DoubledLine.origin2 := by
        have b := hh ((0 : k), (1 : k)) (Or.inr one_ne_zero)
        rw [q2 ((0 : k), (1 : k)) rfl] at b
        simpa using b
      rw [a'] at b'
      cases b'
  · intro G X Q₁ Q₂ act U₁ U₂ _ _ q₁ q₂ hU1 hU2 hq1 hq2 uni1 uni2
    obtain ⟨q, hqa, hqb⟩ : ∃ q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂),
        (∀ (x : X) (h : U₁ x) (h' : U₁ x ∨ U₂ x),
          q ⟨x, h'⟩ = Quot.mk _ (Sum.inl (q₁ ⟨x, h⟩))) ∧
        (∀ (x : X) (h : U₂ x) (h' : U₁ x ∨ U₂ x),
          q ⟨x, h'⟩ = Quot.mk _ (Sum.inr (q₂ ⟨x, h⟩))) := by
      refine ⟨fun u => if h : U₁ u.1 then Quot.mk _ (Sum.inl (q₁ ⟨u.1, h⟩))
        else Quot.mk _ (Sum.inr (q₂ ⟨u.1, Or.resolve_left u.2 h⟩)), ?_, ?_⟩
      · intro x h h'
        exact dif_pos h
      · intro x h h'
        by_cases h1 : U₁ x
        · exact (dif_pos h1).trans (Quot.sound (GlueRel.overlap x h1 h))
        · exact dif_neg h1
    refine ⟨q, ?_, ?_⟩
    · intro g u hu'
      obtain ⟨x, hx⟩ := u
      change q ⟨act g x, hu'⟩ = q ⟨x, hx⟩
      by_cases h1 : U₁ x
      · rw [hqa (act g x) (hU1 g x h1), hqa x h1]
        exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (hq1 g ⟨x, h1⟩ (hU1 g x h1))
      · have h2 : U₂ x := Or.resolve_left hx h1
        rw [hqb (act g x) (hU2 g x h2), hqb x h2]
        exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (hq2 g ⟨x, h2⟩ (hU2 g x h2))
    · intro Y f hf
      obtain ⟨g₁, hg1, hu1⟩ := uni1 Y (fun u => f ⟨u.1, Or.inl u.2⟩)
        (fun g u hu' => hf g ⟨u.1, Or.inl u.2⟩ (Or.inl hu'))
      obtain ⟨g₂, hg2, hu2⟩ := uni2 Y (fun u => f ⟨u.1, Or.inr u.2⟩)
        (fun g u hu' => hf g ⟨u.1, Or.inr u.2⟩ (Or.inr hu'))
      refine ⟨Quot.lift (Sum.elim g₁ g₂) ?_, ?_, ?_⟩
      · rintro _ _ ⟨x, h1, h2⟩
        exact (hg1 ⟨x, h1⟩).trans (hg2 ⟨x, h2⟩).symm
      · intro u
        obtain ⟨x, hx⟩ := u
        by_cases h1 : U₁ x
        · rw [hqa x h1]
          exact hg1 ⟨x, h1⟩
        · have h2 : U₂ x := Or.resolve_left hx h1
          rw [hqb x h2]
          exact hg2 ⟨x, h2⟩
      · intro g' hg'
        funext z
        induction z using Quot.ind with
        | mk s =>
          cases s with
          | inl a =>
            have e := hu1 (fun a => g' (Quot.mk _ (Sum.inl a)))
              (fun u => (congrArg g' (hqa u.1 u.2 (Or.inl u.2))).symm.trans
                (hg' ⟨u.1, Or.inl u.2⟩))
            exact congrFun e a
          | inr b =>
            have e := hu2 (fun b => g' (Quot.mk _ (Sum.inr b)))
              (fun u => (congrArg g' (hqb u.1 u.2 (Or.inr u.2))).symm.trans
                (hg' ⟨u.1, Or.inr u.2⟩))
            exact congrFun e b
  · intro k _ _
    have hconj : ∀ M : Mat2 k, inNilpCone M → M ≠ m2Zero →
        isGL2Conj M m2Jordan ∧ isGL2Conj m2Jordan M := by
      intro M hM hne
      obtain ⟨a, b, c, d⟩ := M
      obtain ⟨ht, hd⟩ := hM
      have ht' : a + d = 0 := ht
      have hd' : a * d - b * c = 0 := hd
      have hda : d = -a := by linear_combination ht'
      subst hda
      by_cases hc : c = 0
      · subst hc
        have h2 : a * a = 0 := by linear_combination -hd'
        have ha : a = 0 := mul_self_eq_zero.mp h2
        subst ha
        have hb : b ≠ 0 := by
          intro hb
          apply hne
          subst hb
          simp [m2Zero]
        refine ⟨⟨⟨b, 0, 0, 1⟩, ?_, ?_⟩, ⟨⟨1, 0, 0, b⟩, ?_, ?_⟩⟩
        · show b * 1 - 0 * 0 ≠ 0
          simpa using hb
        · simp [m2Mul, m2Jordan]
        · show 1 * b - 0 * 0 ≠ 0
          simpa using hb
        · simp [m2Mul, m2Jordan]
      · refine ⟨⟨⟨a, 1, c, 0⟩, ?_, ?_⟩, ⟨⟨0, -1, -c, a⟩, ?_, ?_⟩⟩
        · show a * 0 - 1 * c ≠ 0
          simpa using hc
        · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linear_combination -hd'
          · ring
          · ring
          · ring
        · show 0 * a - (-1) * (-c) ≠ 0
          simpa using hc
        · simp only [m2Mul, m2Jordan, Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · ring
          · ring
          · ring
          · linear_combination -hd'
    have hJc : inNilpCone (m2Jordan (k := k)) := by
      simp [inNilpCone, m2Tr, m2Det, m2Jordan]
    have hJne : m2Jordan (k := k) ≠ m2Zero := by
      simp [m2Jordan, m2Zero]
    refine ⟨⟨?_, hJc, hJne⟩, fun M hM hne => (hconj M hM hne).1, ?_, ?_, ?_⟩
    · simp [inNilpCone, m2Tr, m2Det, m2Zero]
    · rintro S hS hinv ⟨M0, hM0⟩ M hM hne
      have hJ := hinv M0 _ hM0 (hconj M0 (hS M0 hM0).1 (hS M0 hM0).2).1
      exact hinv _ M hJ (hconj M hM hne).2
    · intro p
      constructor
      · intro h
        exact ⟨(hart k p.1).mp ⟨h.1.1, h.2.1⟩, (hart k p.2).mp ⟨h.1.2, h.2.2⟩⟩
      · intro h
        exact ⟨⟨((hart k p.1).mpr h.1).1, ((hart k p.2).mpr h.2).1⟩,
          ⟨((hart k p.1).mpr h.1).2, ((hart k p.2).mpr h.2).2⟩⟩
    · intro Y f hf
      refine ⟨fun _ => f ⟨m2Jordan, hJc, hJne⟩, fun u => ?_, fun g' hg' => funext fun _ => hg' _⟩
      exact (hf u ⟨m2Jordan, hJc, hJne⟩ (hconj u.1 u.2.1 u.2.2).1).symm
