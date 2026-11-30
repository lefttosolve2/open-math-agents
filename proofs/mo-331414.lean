import OMAStatements.S_mo_331414

namespace OMA.X_mo_331414

open MvPolynomial

/-- Chain rule for a polynomial along a path in the plane. -/
theorem hasDerivAt_eval_path (f : MvPolynomial (Fin 2) ℝ) (γ γ' : ℝ → Fin 2 → ℝ) (t : ℝ)
    (hγ : HasDerivAt γ (γ' t) t) :
    HasDerivAt (fun s => eval (γ s) f)
      (eval (γ t) (pderiv 0 f) * γ' t 0 + eval (γ t) (pderiv 1 f) * γ' t 1) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℝ)
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr_deriv (by ring)
  | mul_X p n hp =>
    have hn : HasDerivAt (fun s => γ s n) (γ' t n) t := (hasDerivAt_pi.mp hγ) n
    simp only [eval_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X]
    refine (hp.mul hn).congr_deriv ?_
    fin_cases n <;> simp <;> ring

/-- The unit circle path. -/
noncomputable def circ (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

theorem circ_deriv (θ : ℝ) : HasDerivAt circ ![-Real.sin θ, Real.cos θ] θ := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [circ] using Real.hasDerivAt_cos θ
  · simpa [circ] using Real.hasDerivAt_sin θ

/-- Moving along a coordinate axis. -/
theorem axis_deriv (v : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) t := by
  have := ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add v
  simpa using this


/-- Every point of the unit circle is on the path `circ`. -/
theorem circ_surj (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) : ∃ θ, circ θ = v := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hn2 : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz]; nlinarith
  have hn : ‖z‖ = 1 := by
    have := norm_nonneg z
    nlinarith
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; norm_num at hn
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · show Real.cos z.arg = v 0
    rw [Complex.cos_arg hz0, hn, div_one]
  · show Real.sin z.arg = v 1
    rw [Complex.sin_arg, hn, div_one]

/-- The closed unit disc. -/
def D : Set (Fin 2 → ℝ) := {w | w 0 ^ 2 + w 1 ^ 2 ≤ 1}

theorem D_compact : IsCompact D := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    intro w hw
    have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- An extremum of a polynomial on the disc at an interior point is a critical point. -/
theorem crit_of_ext (f : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 < 1)
    (h : (∀ w ∈ D, eval w f ≤ eval v f) ∨ (∀ w ∈ D, eval v f ≤ eval w f)) :
    ∀ i, eval v (pderiv i f) = 0 := by
  intro i
  set γ : ℝ → Fin 2 → ℝ := fun s => v + s • Pi.single i (1 : ℝ) with hγ
  have hd := hasDerivAt_eval_path f γ (fun _ => Pi.single i (1 : ℝ)) 0 (axis_deriv v i 0)
  have h0 : γ 0 = v := by simp [hγ]
  rw [h0] at hd
  have hd' : HasDerivAt (fun s => eval (γ s) f) (eval v (pderiv i f)) 0 := by
    refine hd.congr_deriv ?_
    fin_cases i <;> simp
  have hev : ∀ᶠ s in nhds (0 : ℝ), γ s ∈ D := by
    have hc : ContinuousAt (fun s => γ s 0 ^ 2 + γ s 1 ^ 2) 0 := by
      simp only [hγ]; fun_prop
    have := hc.eventually_lt continuousAt_const (show γ 0 0 ^ 2 + γ 0 1 ^ 2 < 1 by rw [h0]; exact hv)
    filter_upwards [this] with s hs
    exact le_of_lt hs
  rcases h with h | h
  · have hmax : IsLocalMax (fun s => eval (γ s) f) 0 := by
      filter_upwards [hev] with s hs
      rw [h0]; exact h _ hs
    exact hmax.hasDerivAt_eq_zero hd'
  · have hmin : IsLocalMin (fun s => eval (γ s) f) 0 := by
      filter_upwards [hev] with s hs
      rw [h0]; exact h _ hs
    exact hmin.hasDerivAt_eq_zero hd'

/-- The unit circle as a real algebraic curve. -/
noncomputable def circle : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1

theorem no_poly (f : MvPolynomial (Fin 2) ℝ)
    (hf : {v : Fin 2 → ℝ | ∀ i, eval v (pderiv i f) = 0} = {v | eval v circle = 0}) : False := by
  have hcrit : ∀ v : Fin 2 → ℝ, (∀ i, eval v (pderiv i f) = 0) → v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v hv
    have : v ∈ {v : Fin 2 → ℝ | eval v circle = 0} := hf ▸ hv
    simp [circle] at this
    linarith
  have hcrit' : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 → ∀ i, eval v (pderiv i f) = 0 := by
    intro v hv
    have : v ∈ {v : Fin 2 → ℝ | eval v circle = 0} := by simp [circle]; linarith
    rw [← hf] at this
    exact this
  -- `f` is constant on the circle.
  have hconst : ∀ θ, eval (circ θ) f = eval (circ 0) f := by
    have hder : ∀ θ, HasDerivAt (fun s => eval (circ s) f) 0 θ := by
      intro θ
      have hd := hasDerivAt_eval_path f circ (fun s => ![-Real.sin s, Real.cos s]) θ (circ_deriv θ)
      have hc := hcrit' (circ θ) (by simp [circ])
      refine hd.congr_deriv ?_
      rw [hc 0, hc 1]; ring
    intro θ
    exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) θ 0
  have hcirc : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 → eval v f = eval (circ 0) f := by
    intro v hv
    obtain ⟨θ, rfl⟩ := circ_surj v hv
    exact hconst θ
  have hcont : ContinuousOn (fun w => eval w f) D := (MvPolynomial.continuous_eval f).continuousOn
  have hne : D.Nonempty := ⟨0, by simp [D]⟩
  obtain ⟨a, ha, hamax⟩ := D_compact.exists_isMaxOn hne hcont
  obtain ⟨b, hb, hbmin⟩ := D_compact.exists_isMinOn hne hcont
  have ha1 : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    rcases lt_or_eq_of_le (show a 0 ^ 2 + a 1 ^ 2 ≤ 1 from ha) with h | h
    · exact hcrit a (crit_of_ext f a h (Or.inl fun w hw => hamax hw))
    · exact h
  have hb1 : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    rcases lt_or_eq_of_le (show b 0 ^ 2 + b 1 ^ 2 ≤ 1 from hb) with h | h
    · exact hcrit b (crit_of_ext f b h (Or.inr fun w hw => hbmin hw))
    · exact h
  have h0D : (0 : Fin 2 → ℝ) ∈ D := by simp [D]
  have hfa := hcirc a ha1
  have hfb := hcirc b hb1
  have hle : eval 0 f ≤ eval a f := hamax h0D
  have hge : eval b f ≤ eval 0 f := hbmin h0D
  have hmax0 : ∀ w ∈ D, eval w f ≤ eval 0 f := by
    intro w hw
    have : eval w f ≤ eval a f := hamax hw
    linarith
  have := hcrit 0 (crit_of_ext f 0 (by simp) (Or.inl hmax0))
  simp at this

end OMA.X_mo_331414

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331414.main) := by
  intro H
  obtain ⟨f, hf⟩ := H OMA.X_mo_331414.circle
  exact OMA.X_mo_331414.no_poly f hf
