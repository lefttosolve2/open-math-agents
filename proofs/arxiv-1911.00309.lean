import OMAStatements.S_arxiv_1911_00309
import Mathlib

open FirstOrder Language OMA.S_arxiv_1911_00309

theorem OMA.realize_mult {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {α : Type*}
    (v : α → Γ) (t : orderedGroupLanguage.Term α) (n : ℕ) :
    (multipleTerm t n).realize v = n • t.realize v := by
  induction n with
  | zero => simp [multipleTerm, Term.realize]; rfl
  | succ n ih =>
    simp only [multipleTerm, Term.realize] at ih ⊢
    rw [succ_nsmul', ← ih]; rfl

theorem OMA.realize_iff (p : ℕ) {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] (x : Γ) :
    (intervalFormula p).Realize (fun _ => x) ↔ ∀ y : Γ, 0 ≤ y → (y ≤ x ∨ y ≤ -x) → ∃ z, p • z = y := by
  simp only [intervalFormula, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
    Relations.boundedFormula₂, BoundedFormula.realize_rel]
  simp only [Relations.boundedFormula, BoundedFormula.Realize, OMA.realize_mult]
  simp [Term.realize, Fin.snoc, orderedGroupStructure, Structure.RelMap, Structure.funMap]

theorem OMA.mono_mem {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (p : ℕ)
    {x w : Γ} (hx : ∀ y : Γ, 0 ≤ y → y ≤ |x| → ∃ z, p • z = y) (hw : |w| ≤ |x|) :
    ∀ y : Γ, 0 ≤ y → y ≤ |w| → ∃ z, p • z = y :=
  fun y h0 h1 => hx y h0 (h1.trans hw)

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00309.main := by
  intro p hp Γ _ _ _
  have hp1 : 1 ≤ p := hp.one_lt.le
  let H : AddSubgroup Γ :=
    { carrier := {x | ∀ y : Γ, 0 ≤ y → y ≤ |x| → ∃ z, p • z = y}
      zero_mem' := by
        intro y h0 h1
        have : y = 0 := le_antisymm (by simpa using h1) h0
        exact ⟨0, by simp [this]⟩
      add_mem' := by
        intro a b ha hb y h0 h1
        have h2 : y ≤ |a| + |b| := h1.trans (abs_add_le a b)
        by_cases hya : y ≤ |a|
        · exact ha y h0 hya
        · have hya' : |a| < y := lt_of_not_ge hya
          obtain ⟨z1, hz1⟩ := ha |a| (abs_nonneg a) le_rfl
          obtain ⟨z2, hz2⟩ := hb (y - |a|) (sub_nonneg.mpr hya'.le) (sub_le_iff_le_add'.mpr h2)
          exact ⟨z1 + z2, by rw [smul_add, hz1, hz2]; abel⟩
      neg_mem' := by
        intro a ha y h0 h1
        exact ha y h0 (by simpa using h1) }
  have memH : ∀ x : Γ, x ∈ H ↔ ∀ y : Γ, 0 ≤ y → y ≤ |x| → ∃ z, p • z = y := fun x => Iff.rfl
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun a ha b hb c hc => ?_⟩
    have hc' : |c| ≤ max |a| |b| := abs_le_max_abs_abs hc.1 hc.2
    rcases le_max_iff.mp hc' with h | h
    · exact OMA.mono_mem p ha h
    · exact OMA.mono_mem p hb h
  · intro x hx
    obtain ⟨z, hz⟩ := hx |x| (abs_nonneg x) le_rfl
    have hzx : |z| ≤ |x| := by
      calc |z| = 1 • |z| := (one_nsmul _).symm
        _ ≤ p • |z| := nsmul_le_nsmul_left (abs_nonneg z) hp1
        _ = |p • z| := (abs_nsmul p z).symm
        _ = |x| := by rw [hz, abs_abs]
    rcases abs_choice x with h | h
    · refine ⟨z, OMA.mono_mem p hx hzx, ?_⟩
      rw [hz, h]
    · refine ⟨-z, OMA.mono_mem p hx (by simpa using hzx), ?_⟩
      rw [smul_neg, hz, h, neg_neg]
  · intro K hK x hx
    rw [memH]
    intro y h0 h1
    have habs : |x| ∈ K := by
      rcases abs_choice x with h | h
      · rw [h]; exact hx
      · rw [h]; exact K.neg_mem hx
    have hy : y ∈ K := hK.1.out K.zero_mem habs ⟨h0, h1⟩
    obtain ⟨z, -, hz⟩ := hK.2 y hy
    exact ⟨z, hz⟩
  · intro x
    rw [OMA.realize_iff, memH]
    simp only [le_abs]
