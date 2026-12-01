import OMAStatements.S_mo_196356
open MeasureTheory OMA.S_mo_196356
private theorem pass {s : Set ℝ} (hs : s.Nonempty) {k z : ℝ} (hk : 0 ≤ k) (h : ∀ a ∈ s, z ≤ a*k) : z ≤ sInf s*k := by
  rcases hk.eq_or_lt with e|e
  · subst k
    obtain ⟨a,ha⟩ := hs
    simpa using h a ha
  · apply (div_le_iff₀ e).mp
    exact le_csInf hs fun a ha => (div_le_iff₀ e).mpr (h a ha)

theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω m μ p ψ _ _ _ X Y _ _ hx hy
  let A := {c : ℝ | Admissible μ (fun x => (ψ x : EReal)) X c}
  let B := {c : ℝ | Admissible μ (conj ψ) Y c}
  have hA : 0 ≤ sInf A := le_csInf hx fun a ha => ha.1.le
  have hB : 0 ≤ sInf B := le_csInf hy fun b hb => hb.1.le
  change _ ≤ 2 * sInf A * sInf B
  by_cases hi : Integrable (fun w => X w * Y w) μ
  · have bound (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : ∫ w, X w * Y w ∂μ ≤ (a*b)*2 := by
      obtain ⟨ap, _, ai, av⟩ := ha
      obtain ⟨bp, bt, bi, bv⟩ := hb
      simp only [EReal.toReal_coe] at ai av
      let f := fun w => ψ (X w / a)
      let g := fun w => (conj ψ (Y w / b)).toReal
      change Integrable f μ at ai
      change Integrable g μ at bi
      have hm : ∀ᵐ w ∂μ, X w * Y w ≤ (a*b)*(f w + g w) := by
        filter_upwards [bt] with w hw
        have hh : (((X w / a)*(Y w / b) - f w : ℝ) : EReal) ≤ conj ψ (Y w / b) := le_iSup (fun x : ℝ => ((x*(Y w / b)-ψ x : ℝ) : EReal)) (X w / a)
        have ht := EReal.toReal_le_toReal hh (EReal.coe_ne_bot _) hw
        change (X w / a)*(Y w / b) - f w ≤ g w at ht
        have ht' : (X w * Y w)/(a*b) ≤ f w + g w := by rw [mul_div_mul_comm]; linarith
        linarith [(div_le_iff₀ (mul_pos ap bp)).mp ht']
      calc
        _ ≤ ∫ w, (a*b)*(f w + g w) ∂μ := integral_mono_ae hi ((ai.add bi).const_mul _) hm
        _ = (a*b)*((∫ w, f w ∂μ)+(∫ w, g w ∂μ)) := by rw [integral_const_mul, integral_add ai bi]
        _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (mul_pos ap bp).le; change (∫ w, f w ∂μ) ≤ 1 at av; change (∫ w, g w ∂μ) ≤ 1 at bv; linarith
    rw [mul_comm (2 * sInf A)]
    apply pass hy (by positivity)
    intro b hb
    rw [show b*(2*sInf A) = sInf A*(2*b) by ring]
    have bp : 0 < b := hb.1
    apply pass hx (by positivity)
    intro a ha
    linarith [bound a ha b hb]
  · rw [integral_undef hi]
    positivity
