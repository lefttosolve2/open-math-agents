import OMAStatements.S_mo_362036
import Mathlib

/-!
Necessity: person `0` meets each of the other 15 people on exactly one day and 3 people on each
day, so `3 k = 15`. Sufficiency: the five parallel classes of the affine plane over `𝔽₄`, checked
by `decide`.
-/

/-- The schedule: lines `y = m x + c` for the four slopes `m`, and the vertical lines. -/
def mo362036_sched : Fin 5 → Fin 16 → Fin 4 :=
  ![![0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3],
    ![0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0],
    ![0, 1, 2, 3, 2, 3, 0, 1, 3, 2, 1, 0, 1, 0, 3, 2],
    ![0, 1, 2, 3, 3, 2, 1, 0, 1, 0, 3, 2, 2, 3, 0, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]]

theorem mo362036_card : ∀ d g,
    (Finset.univ.filter (fun p => mo362036_sched d p = g)).card = 4 := by decide

theorem mo362036_meet : ∀ p q : Fin 16, p ≠ q →
    (Finset.univ.filter (fun d => mo362036_sched d p = mo362036_sched d q)).card = 1 := by
  decide

theorem mo362036_nec (k : ℕ) (f : Fin k → Fin 16 → Fin 4)
    (h1 : ∀ d g, (Finset.univ.filter (fun p => f d p = g)).card = 4)
    (h2 : ∀ p q, p ≠ q → ∃! d, f d p = f d q) : k = 5 := by
  have hday : ∀ d, (Finset.univ.filter (fun q => q ≠ (0 : Fin 16) ∧ f d q = f d 0)).card = 3 := by
    intro d
    have h := h1 d (f d 0)
    have hs : Finset.univ.filter (fun q => q ≠ (0 : Fin 16) ∧ f d q = f d 0) =
        (Finset.univ.filter (fun p => f d p = f d 0)).erase 0 := by
      ext q; simp [and_comm]
    rw [hs, Finset.card_erase_of_mem (by simp), h]
  have hper : ∀ q : Fin 16, q ≠ 0 → (Finset.univ.filter (fun d => f d q = f d 0)).card = 1 := by
    intro q hq
    obtain ⟨d, hd, hu⟩ := h2 q 0 hq
    rw [Finset.card_eq_one]
    refine ⟨d, ?_⟩
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hu d' h, fun h => h ▸ hd⟩
  have hsum : ∑ d : Fin k, (Finset.univ.filter (fun q => q ≠ (0 : Fin 16) ∧ f d q = f d 0)).card
      = ∑ q : Fin 16, if q ≠ 0 then (Finset.univ.filter (fun d => f d q = f d 0)).card else 0 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = 0
    · simp [hq]
    · simp [hq]
  have hr : ∑ q : Fin 16, (if q ≠ 0 then (Finset.univ.filter (fun d => f d q = f d 0)).card
      else 0) = 15 := by
    rw [Finset.sum_congr rfl (fun q _ => show (if q ≠ 0 then
        (Finset.univ.filter (fun d => f d q = f d 0)).card else 0) = if q ≠ 0 then 1 else 0 by
      by_cases hq : q = 0
      · simp [hq]
      · simp [hq, hper q hq])]
    decide
  rw [hr, Finset.sum_congr rfl (fun d _ => hday d)] at hsum
  simp at hsum
  omega

theorem OMA.solution : type_of% @OMA.S_mo_362036.main := by
  intro k
  constructor
  · rintro ⟨f, h1, h2⟩
    exact mo362036_nec k f h1 h2
  · rintro rfl
    refine ⟨mo362036_sched, mo362036_card, fun p q hpq => ?_⟩
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (mo362036_meet p q hpq)
    have hmem : d ∈ Finset.univ.filter (fun d => mo362036_sched d p = mo362036_sched d q) := by
      rw [hd]; exact Finset.mem_singleton_self d
    refine ⟨d, (Finset.mem_filter.mp hmem).2, fun d' h' => ?_⟩
    have : d' ∈ Finset.univ.filter (fun d => mo362036_sched d p = mo362036_sched d q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
    rw [hd] at this
    exact Finset.mem_singleton.mp this
