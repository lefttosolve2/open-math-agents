import OMAStatements.S_mo_495855
import Mathlib

lemma OMA.gron (g g' : ℝ → ℝ) (C : ℝ) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, ‖g' t‖ ≤ C * ‖g t‖) (h0 : g 0 = 0) : ∀ t, 0 ≤ t → g t = 0 := by
  intro t ht
  have hcont : ContinuousOn g (Set.Icc 0 t) :=
    fun s _ => (hd s).continuousAt.continuousWithinAt
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := g) (f' := g') (K := C)
    hcont (fun s _ => (hd s).hasDerivWithinAt) h0 (fun s _ => hb s) t ⟨ht, le_refl t⟩

lemma OMA.gron_all (g g' : ℝ → ℝ) (C : ℝ) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, ‖g' t‖ ≤ C * ‖g t‖) (h0 : g 0 = 0) : ∀ t, g t = 0 := by
  intro t
  rcases le_total 0 t with ht | ht
  · exact OMA.gron g g' C hd hb h0 t ht
  · have hd' : ∀ s, HasDerivAt (fun s => g (-s)) (-(g' (-s))) s := by
      intro s
      have h1 : HasDerivAt (fun s => g (-s)) (g' (-s) * -1) s :=
        (hd (-s)).comp s (hasDerivAt_neg s)
      have h2 : g' (-s) * -1 = -(g' (-s)) := by ring
      rw [h2] at h1
      exact h1
    have hb' : ∀ s, ‖-(g' (-s))‖ ≤ C * ‖g (-s)‖ := by
      intro s
      rw [norm_neg]
      exact hb (-s)
    have h0' : (fun s => g (-s)) 0 = 0 := by simpa using h0
    have := OMA.gron (fun s => g (-s)) (fun s => -(g' (-s))) C hd' hb' h0' (-t) (by linarith)
    simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG0
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hxd⟩ ⟨C, _, hb⟩
    refine ⟨x, ⟨hx0, hxd⟩, ?_⟩
    have hd : ∀ t, HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x t) (F (x t))) t := by
      intro t
      exact (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hxd t)
    have h0 : (fun t => G (x t)) 0 = 0 := by
      show G (x 0) = 0
      rw [hx0]
      exact hG0
    exact OMA.gron_all (fun t => G (x t)) (fun t => fderiv ℝ G (x t) (F (x t))) C hd
      (fun t => hb (x t)) h0
  · rintro hne ⟨x, ⟨hx0, hxd⟩, hz⟩
    apply hne
    have hd : HasDerivAt (fun t => G (x t)) (fderiv ℝ G (x 0) (F (x 0))) 0 :=
      (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hxd 0)
    have hfun : (fun t => G (x t)) = fun _ => (0 : ℝ) := funext hz
    rw [hfun] at hd
    have h := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hx0] at h
    exact h
