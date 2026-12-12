import OMAStatements.S_mo_200508
import Mathlib

open OMA.S_mo_200508

private lemma convex_upper {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) : Convex ℝ (upper f g) := by
  rintro z ⟨x,hx,hx'⟩ w ⟨y,hy,hy'⟩ a b ha hb hab
  refine ⟨a • x + b • y, ?_, ?_⟩
  · refine (hg.2 trivial trivial ha hb hab).trans ?_
    change a * g x + b * g y ≤ a * z.1 + b * w.1
    gcongr
  · refine (hf.2 trivial trivial ha hb hab).trans ?_
    change a * f x + b * f y ≤ a * z.2 + b * w.2
    gcongr

theorem OMA.solution : type_of% @OMA.S_mo_200508.main := by
  intro n f g₁ g₂ hf hg₁ hg₂ t
  rw [(convex_upper hf hg₁).convexHull_union (convex_upper hf hg₂)
    ⟨(g₁ 0, f 0), 0, le_rfl, le_rfl⟩ ⟨(g₂ 0, f 0), 0, le_rfl, le_rfl⟩]
  constructor
  · rintro ⟨p,x,y,hp,hp',h₁,h₂⟩
    refine ⟨p • (g₁ x, f x) + (1-p) • (g₂ y, f y), mem_convexJoin.mpr ?_, h₁,h₂⟩
    exact ⟨_, ⟨x, le_rfl, le_rfl⟩, _, ⟨y, le_rfl, le_rfl⟩,
      p, 1-p, hp, sub_nonneg.mpr hp', by ring, rfl⟩
  · rintro ⟨z,hz,h₁,h₂⟩
    rcases mem_convexJoin.mp hz with ⟨u,⟨x,hx,hx'⟩,v,⟨y,hy,hy'⟩,a,b,ha,hb,hab,rfl⟩
    have he : 1-a = b := by linarith
    refine ⟨a,x,y,ha,by linarith,?_,?_⟩ <;> rw [he]
    · refine le_trans ?_ h₁
      change a * g₁ x + b * g₂ y ≤ a * u.1 + b * v.1
      gcongr
    · refine le_trans ?_ h₂
      change a * f x + b * f y ≤ a * u.2 + b * v.2
      gcongr
