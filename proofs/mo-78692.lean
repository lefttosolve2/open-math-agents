import OMAStatements.S_mo_78692
import Mathlib
open MvPolynomial OMA.S_mo_78692 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78692.main) := by
  intro h
  obtain ⟨H,⟨p,hp⟩,hh⟩ := h 3 2 (by decide)
  let F : Ternary := (X 0 - C (p 0 0) * X 2) ^ 2 * (X 1 - C (p 1 1) * X 2)
  have hf : F.IsHomogeneous 3 := (( (isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 2).C_mul (p 0 0))).pow 2).mul ((isHomogeneous_X ℂ 1).sub ((isHomogeneous_X ℂ 2).C_mul (p 1 1)))
  let f : OMA.S_mo_78692.Poly := (X 0 - C (p 0 0)) ^ 2 * (X 1 - C (p 1 1))
  have eq : chart 2 F = f := by
    simp only [F,chart,map_mul,map_pow,map_sub,bind₁_X_right,bind₁_C_right]
    change (X 0 - C _ * 1)^2 * (X 1 - C _ * 1) = _
    simp [f]
  have hn : F ≠ 0 := by
    intro e
    have he : f = 0 := by rw [← eq,e]; simp [chart]
    have he' := congrArg (eval (fun i : Fin 2 => if i = 0 then p 0 0 + 1 else p 1 1 + 1)) he
    simp [f] at he'
  have hz : ∀ i, eval (p i) (chart 2 F) = 0 := by intro i; fin_cases i <;> simp [eq,f]
  let l : ℂ → Point := fun t j => if j = 0 then p 0 0 else t
  have hs (t : ℂ) : Singular f (l t) := by
    refine ⟨by simp [f,l], ?_⟩
    intro i
    simp [f,l]
  have hspec := hh p hp F hf hn hz 2
  rw [eq] at hspec
  have he := (hspec (l 0) (hs 0)).1
  have hc : Continuous l := by apply continuous_pi; intro j; by_cases e : j = 0 <;> simp [l,e,continuous_const,continuous_id']
  have he' := hc.continuousAt.eventually he
  have bad : ∀ᶠ t : ℂ in 𝓝 0, t = 0 := by
    filter_upwards [he'] with t ht
    simpa [l] using congrFun (ht (hs t)) 1
  have h1 : ∀ᶠ t : ℂ in 𝓝[≠] 0, t = 0 := bad.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (h1.and h2).exists
  exact ht' ht
