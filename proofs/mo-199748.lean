import OMAStatements.S_mo_199748
import Mathlib

namespace OMA.S_mo_199748

/-- Finite conjunction. -/
def bigAnd {P : Type} : List (Form P) → Form P
  | [] => Form.neg Form.fls
  | φ :: l => Form.and φ (bigAnd l)

theorem sat_bigAnd {K P : Type} (R : K → K → Prop) (V : P → K → Prop) (l : List (Form P))
    (w : K) : Sat R V (bigAnd l) w ↔ ∀ φ ∈ l, Sat R V φ w := by
  induction l with
  | nil => simp [bigAnd, Sat]
  | cons a l ih => simp [bigAnd, Sat, ih]

theorem bisim_sat {K : Type} (R : K → K → Prop) (s : Setoid K)
    (hb : ∀ u v u' : K, s.r u v → R u u' → ∃ v', R v v' ∧ s.r u' v')
    (φ : Form (Quotient s)) :
    ∀ u v : K, s.r u v →
      (Sat R (fun p w => Quotient.mk s w = p) φ u ↔ Sat R (fun p w => Quotient.mk s w = p) φ v) := by
  induction φ with
  | var p =>
    intro u v huv
    have : Quotient.mk s u = Quotient.mk s v := Quotient.sound huv
    simp [Sat, this]
  | fls => intro u v _; simp [Sat]
  | neg φ ih => intro u v huv; simp [Sat, ih u v huv]
  | and φ ψ ih1 ih2 => intro u v huv; simp [Sat, ih1 u v huv, ih2 u v huv]
  | box φ ih =>
    intro u v huv
    simp only [Sat]
    constructor
    · intro h v' hv'
      obtain ⟨u', hu', hs⟩ := hb v u v' (s.symm huv) hv'
      exact (ih v' u' hs).mpr (h u' hu')
    · intro h u' hu'
      obtain ⟨v', hv', hs⟩ := hb u v u' huv hu'
      exact (ih u' v' hs).mpr (h v' hv')

end OMA.S_mo_199748

open OMA.S_mo_199748 in
theorem OMA.solution : type_of% @OMA.S_mo_199748.main := by
  intro K _ R _ s
  constructor
  · rintro ⟨P, _, V, h⟩ u v u' huv hu'
    by_contra hcon0
    have hcon : ∀ v', R v v' → ¬ s.r u' v' := fun v' h1 h2 => hcon0 ⟨v', h1, h2⟩
    have key : ∀ w : K, ∃ φ : Form P, Sat R V φ u' ∧ (¬ s.r u' w → ¬ Sat R V φ w) := by
      intro w
      by_cases hw : s.r u' w
      · exact ⟨Form.neg Form.fls, by simp [Sat], fun h' => absurd hw h'⟩
      · have hne : ¬ ∀ φ : Form P, (Sat R V φ u' ↔ Sat R V φ w) := fun hall => hw ((h u' w).mpr hall)
        obtain ⟨φ, hφ⟩ := not_forall.mp hne
        by_cases h1 : Sat R V φ u'
        · refine ⟨φ, h1, fun _ h2 => hφ ⟨fun _ => h2, fun _ => h1⟩⟩
        · refine ⟨Form.neg φ, by simpa [Sat] using h1, fun _ => ?_⟩
          have h2 : Sat R V φ w := by
            by_contra h2
            exact hφ ⟨fun a => absurd a h1, fun a => absurd a h2⟩
          simpa [Sat] using h2
    choose ψ hψ1 hψ2 using key
    obtain ⟨_⟩ := nonempty_fintype K
    let l : List (Form P) := (Finset.univ : Finset K).toList.map ψ
    have hu : Sat R V (Form.neg (Form.box (Form.neg (bigAnd l)))) u := by
      simp only [Sat]
      intro hall
      apply hall u' hu'
      rw [sat_bigAnd]
      intro φ hφ
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hφ
      exact hψ1 w
    have hv := ((h u v).mp huv _).mp hu
    simp only [Sat] at hv
    obtain ⟨v', hv2⟩ := not_forall.mp hv
    obtain ⟨hv', hsat0⟩ := Classical.not_imp.mp hv2
    have hsat := not_not.mp hsat0
    rw [sat_bigAnd] at hsat
    have := hsat (ψ v') (List.mem_map.mpr ⟨v', by simp, rfl⟩)
    exact hψ2 v' (hcon v' hv') this
  · intro hb
    refine ⟨Quotient s, inferInstance, fun p w => Quotient.mk s w = p, fun u v => ?_⟩
    constructor
    · intro huv φ
      exact bisim_sat R s hb φ u v huv
    · intro hall
      have h1 := (hall (Form.var (Quotient.mk s u))).mp (by simp [Sat])
      simp only [Sat] at h1
      exact s.symm (Quotient.exact h1)
