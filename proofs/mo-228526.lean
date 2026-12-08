import OMAStatements.S_mo_228526
import Mathlib

-- Problem: mo-228526
-- Upstream: https://mathoverflow.net/questions/228526
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux228526
open OMA.S_mo_228526

theorem gen1 {G E : Type} [Group G] [Group E] (ι : Circle →* E)
    (s : G → E) (θ : G → G → Circle)
    (hθ : ∀ g h, s g * s h = ι (θ g h) * s (g * h)) :
    ∀ (l : List G) (P : G), s P * (l.map s).prod = ι (loopInt θ P l) * s (P * l.prod) := by
  intro l
  induction l with
  | nil => intro P; simp [loopInt]
  | cons g l ih =>
    intro P
    simp only [List.map_cons, List.prod_cons, loopInt, map_mul]
    rw [← mul_assoc, hθ, mul_assoc, ih, ← mul_assoc, ← mul_assoc, mul_assoc P g]

theorem gen3 {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle) :
    ∀ (l : List G) (P : G), loopInt (OMA.S_mo_228526.gauge θ ρ) P l =
      loopInt θ P l * (l.map ρ).prod * ρ P * (ρ (P * l.prod))⁻¹ := by
  intro l
  induction l with
  | nil => intro P; simp [loopInt]
  | cons g l ih =>
    intro P
    simp only [List.map_cons, List.prod_cons, loopInt, ih, OMA.S_mo_228526.gauge, mul_assoc]
    generalize ρ (P * (g * l.prod)) = a
    generalize ρ (P * g) = b
    generalize ρ P = c
    generalize ρ g = d
    generalize (List.map ρ l).prod = e
    generalize loopInt θ (P * g) l = f
    generalize θ P g = k
    have : b⁻¹ * (f * (e * (b * a⁻¹))) = f * e * a⁻¹ := by
      rw [mul_comm b, ← mul_assoc e, ← mul_assoc f, mul_comm, mul_assoc, mul_inv_cancel, mul_one, mul_assoc]
    rw [this]
    simp only [mul_assoc, mul_comm, mul_left_comm]

theorem exC : ∃ c : Circle, c ^ 4 ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / 4), ?_⟩
  intro h
  have h2 : Circle.exp (Real.pi / 4) ^ 4 = Circle.exp Real.pi := by
    rw [← Circle.exp_nsmul]; congr 1; simp; ring
  rw [h2] at h
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp [Circle.coe_exp] at this
  norm_num at this

end OMA.Aux228526

open OMA.S_mo_228526 OMA.Aux228526 in
theorem OMA.solution : type_of% @OMA.S_mo_228526.main := by
  intro G E _ _ π _hπ ι hι _hker hcent s _hs θ hθ
  have h3b : ∀ ρ : G → Circle, ∀ l : List G, l.prod = 1 →
        loopInt (OMA.S_mo_228526.gauge θ ρ) 1 l = loopInt θ 1 l * (l.map ρ).prod := by
    intro ρ l hl
    rw [gen3, mul_assoc, hl, mul_one, mul_inv_cancel, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have h := gen1 ι s θ hθ l 1
    rw [hl, mul_one, hcent] at h
    exact mul_left_cancel h
  · intro g h hgh
    have h1 := hθ g h
    have h2 := hθ h g
    rw [← hgh] at h2
    have h3 : s (g * h) = (ι (θ h g))⁻¹ * (s h * s g) := by rw [h2]; group
    rw [h1, h3, map_mul, map_inv]
    simp [mul_assoc]
  · intro ρ
    refine ⟨?_, h3b ρ⟩
    intro g h
    simp only [OMA.S_mo_228526.gauge, map_mul, map_inv]
    have e1 : ι (ρ g) * s g * (ι (ρ h) * s h) = ι (ρ g) * ι (ρ h) * (s g * s h) := by
      rw [mul_assoc, ← mul_assoc (s g), ← hcent, mul_assoc, mul_assoc]
    rw [e1, hθ]
    have c1 := hcent (ρ g) (ι (θ g h))
    have c2 := hcent (ρ h) (ι (θ g h))
    rw [mul_assoc (ι (ρ g)), ← mul_assoc (ι (ρ h)), c2, ← mul_assoc, ← mul_assoc, c1]
    simp only [mul_assoc]
    rw [inv_mul_cancel_left]
  · intro g h hgh
    obtain ⟨c, hc⟩ := exC
    refine ⟨fun _ => c, ?_⟩
    have hl : ([g, h, g⁻¹, h⁻¹] : List G).prod = 1 := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, hgh]; group
    rw [h3b _ _ hl]
    intro h'
    apply hc
    have : (List.map (fun _ : G => c) [g, h, g⁻¹, h⁻¹]).prod = c ^ 4 := by
      simp [pow_succ, mul_assoc]
    rw [this] at h'
    exact mul_left_cancel (h'.trans (mul_one _).symm)
