import OMAStatements.S_mo_439586
import Mathlib

-- Problem: mo-439586
-- Upstream: https://mathoverflow.net/questions/439586
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_439586 in
theorem OMA.solution : type_of% @OMA.S_mo_439586.main := by
  classical
  intro G ι X _ _ _ chart N Ω hchart _ hΩ hN
  have hsector (v w : ι → ℝ) :
      sector chart w ⊆ sector chart v ↔ ∀ i, v i ≤ w i := by
    constructor
    · intro h i
      by_contra hle
      have hlt : w i < v i := lt_of_not_ge hle
      let x : ι → ℝ := fun j => if j = i then v i else w j + 1
      have hx : ∀ j, w j < x j := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [x] using hlt
        · simp [x, hji]
      obtain ⟨y, hy, heq⟩ := h (show chart x ∈ sector chart w from ⟨x, hx, rfl⟩)
      change ∀ j, v j < y j at hy
      have hyx : y = x := hchart heq
      subst y
      exact (lt_irrefl (v i)) (by simpa [x] using hy i)
    · intro h
      rintro _ ⟨x, hx, rfl⟩
      change ∀ i, w i < x i at hx
      exact ⟨x, fun i => lt_of_le_of_lt (h i) (hx i), rfl⟩
  have hdir (v : ι → ℝ) (b : G) : b ∈ directionFixers chart ↔
      ∃ w, sector chart w ⊆ sector chart v ∧ b ∈ fixer (sector chart w) := by
    simp only [directionFixers, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu⟩
      let w : ι → ℝ := fun i => max (v i) (u i)
      have hwv := (hsector v w).2 (fun i => le_max_left (v i) (u i))
      have hwu := (hsector u w).2 (fun i => le_max_right (v i) (u i))
      exact ⟨w, hwv, fun x hx => hu x (hwu hx)⟩
    · rintro ⟨w, _, hw⟩
      exact ⟨w, hw⟩
  refine ⟨hsector, hdir, ?_⟩
  intro hdecomp C hC
  obtain ⟨⟨g, v⟩, rfl⟩ := hC
  obtain ⟨p, hp, n, hn, b, hb, rfl⟩ := hdecomp g
  obtain ⟨w, hw, hbw⟩ := (hdir v b).1 hb
  refine ⟨translate p (Set.range chart), ⟨p, rfl⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨x, hΩ hx, hp x hx⟩
  · refine ⟨translate (p * n * b) (sector chart w), ⟨(p * n * b, w), rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hw hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxrange : x ∈ Set.range chart := by
        obtain ⟨u, _, rfl⟩ := hx
        exact ⟨u, rfl⟩
      refine ⟨n • x, ?_, ?_⟩
      · rw [← hN n hn]
        exact ⟨x, hxrange, rfl⟩
      · simp only [mul_smul, hbw x hx]
