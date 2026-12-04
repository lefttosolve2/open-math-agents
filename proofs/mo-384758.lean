import OMAStatements.S_mo_384758
import Mathlib

lemma OMA.aux_line (f : MvPolynomial (Fin 2) ℂ) (g : ℂ → (Fin 2 → ℂ)) (hg : Continuous g)
    (hz : ∀ y : ℂ, y ≠ 0 → MvPolynomial.eval (g y) f = 0) :
    MvPolynomial.eval (g 0) f = 0 := by
  have hc : Continuous (fun y : ℂ => MvPolynomial.eval (g y) f) :=
    (MvPolynomial.continuous_eval f).comp hg
  have hk : Continuous (fun _ : ℂ => (0 : ℂ)) := continuous_const
  have h := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc hk (fun y hy => hz y hy)
  exact congrFun h 0

lemma OMA.aux_cont1 : Continuous (fun y : ℂ => (![0, y] : Fin 2 → ℂ)) := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id

lemma OMA.aux_cont2 : Continuous (fun y : ℂ => (![y, y] : Fin 2 → ℂ)) := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_id

lemma OMA.aux_zero : (![0, 0] : Fin 2 → ℂ) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro heq
  have h0 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₁ \ OMA.S_mo_384758.Y) ∩
      OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₂ \ OMA.S_mo_384758.Y) := by
    constructor
    · intro f hf
      have h := OMA.aux_line f (fun y => ![0, y]) OMA.aux_cont1 (fun y hy => by
        apply hf
        refine ⟨?_, ?_⟩
        · simp [OMA.S_mo_384758.Z₁]
        · simpa [OMA.S_mo_384758.Y] using hy)
      have h' : MvPolynomial.eval (![0, 0] : Fin 2 → ℂ) f = 0 := h
      rw [OMA.aux_zero] at h'
      exact h'
    · intro f hf
      have h := OMA.aux_line f (fun y => ![y, y]) OMA.aux_cont2 (fun y hy => by
        apply hf
        refine ⟨?_, ?_⟩
        · simp [OMA.S_mo_384758.Z₂]
        · simpa [OMA.S_mo_384758.Y] using hy)
      have h' : MvPolynomial.eval (![0, 0] : Fin 2 → ℂ) f = 0 := h
      rw [OMA.aux_zero] at h'
      exact h'
  rw [heq] at h0
  have h1 := h0 1 (fun s hs => by
    exfalso
    obtain ⟨⟨ha, hb⟩, hc⟩ := hs
    apply hc
    simp only [OMA.S_mo_384758.Z₁, OMA.S_mo_384758.Z₂, OMA.S_mo_384758.Y,
      Set.mem_setOf_eq] at ha hb ⊢
    rw [← hb, ha])
  rw [map_one] at h1
  exact one_ne_zero h1
