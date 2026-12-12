import OMAStatements.S_mo_389307

/-!
# Chord compositions for intersections of weighted cross-polytopes
Source: https://mathoverflow.net/questions/389307. Credit: @SimonkingCat.

A positive weighted cross-polytope is given by ∑ wᵢ |xᵢ| ≤ 1. A finite
intersection admits coordinate chords ending at opposite coordinate signs.
H1 gives genuine two-point-or-singleton sections and the antipodal composition.
The assembly transports words by invertible linear changes of coordinates.
H2 concerns bodies outside the resulting class of centrally symmetric polytopes.
-/

namespace OMA.R_mo_389307_R1
open OMA.S_mo_389307

def H1 : Prop :=
  ∀ (n r : ℕ) (w : Fin (r+1) → Fin n → ℝ), 2 ≤ n → (∀ a i, 0 < w a i) →
    let K : Set (E n) := {x | ∀ a, ∑ i, w a i * |x i| ≤ 1}
    let u : Fin n → E n := fun i => PiLp.single 2 i 1
    (∀ i, u i ≠ 0 ∧ ∀ x ∈ frontier K,
      let s := {y ∈ frontier K | ∃ t : ℝ, y = x + t • u i}
      s.Finite ∧ s.ncard ≤ 2 ∧ ∃! y, Theta K (u i) x y) ∧
    ∀ x : Fin (n+1) → E n, x 0 ∈ frontier K →
      (∀ i : Fin n, Theta K (u i) (x i.castSucc) (x i.succ)) →
      x (Fin.last n) = -x 0 ∧ x (Fin.last n) ≠ x 0

def H2 : Prop :=
  ∀ (n : ℕ) (K : Set (E n)), 2 ≤ n → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (¬ ∃ (r : ℕ) (w : Fin (r+1) → Fin n → ℝ) (e : E n ≃L[ℝ] E n),
      (∀ a i, 0 < w a i) ∧ K = e '' {x | ∀ a, ∑ i, w a i * |x i| ≤ 1}) →
    ∃ (m : ℕ) (u : Fin m → E n), 1 ≤ m ∧ (∀ i, Admissible K (u i)) ∧
      ∀ x : Fin (m+1) → E n, x 0 ∈ frontier K →
        (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) → x (Fin.last m) ≠ x 0

private theorem pull_frontier {n : ℕ} (e : E n ≃L[ℝ] E n) (K : Set (E n)) (x : E n) :
    x ∈ frontier (e '' K) ↔ e.symm x ∈ frontier K := by
  have he : e '' frontier K = frontier (e '' K) := e.toHomeomorph.image_frontier K
  rw [← he]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hx
    exact ⟨e.symm x, hx, e.apply_symm_apply x⟩

private theorem pull_line {n : ℕ} (e : E n ≃L[ℝ] E n) (u x y : E n) :
    (∃ t : ℝ, y = x + t • e u) ↔ ∃ t : ℝ, e.symm y = e.symm x + t • u := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simpa using congrArg e ht⟩

private theorem pull_chord {n : ℕ} (e : E n ≃L[ℝ] E n) {K : Set (E n)} {u x y : E n}
    (h : Theta (e '' K) (e u) x y) : Theta K u (e.symm x) (e.symm y) := by
  obtain ⟨hy, hl, hother⟩ := h
  refine ⟨(pull_frontier e K y).mp hy, (pull_line e u x y).mp hl, ?_⟩
  rcases hother with hne | hsame
  · exact Or.inl fun he => hne (e.symm.injective he)
  · right
    intro z hz hzl
    have hz' : e z ∈ frontier (e '' K) := (pull_frontier e K (e z)).mpr (by simpa using hz)
    have hl' : ∃ t : ℝ, e z = x + t • e u := (pull_line e u x (e z)).mpr (by simpa using hzl)
    simpa using congrArg e.symm (hsame _ hz' hl')

theorem main : H1 → H2 → type_of% @OMA.S_mo_389307.main := by
  intro h₁ h₂ n K hn hc hk hi hs
  by_cases hw : ∃ (r : ℕ) (w : Fin (r+1) → Fin n → ℝ) (e : E n ≃L[ℝ] E n),
      (∀ a i, 0 < w a i) ∧ K = e '' {x | ∀ a, ∑ i, w a i * |x i| ≤ 1}
  · obtain ⟨r, w, e, hp, rfl⟩ := hw
    let B : Set (E n) := {x | ∀ a, ∑ i, w a i * |x i| ≤ 1}
    let u : Fin n → E n := fun i => PiLp.single 2 i 1
    obtain ⟨hu, hchain⟩ := h₁ n r w hn hp
    refine ⟨n, fun i => e (u i), by omega, ?_, ?_⟩
    · intro i
      refine ⟨fun h => (hu i).1 (e.injective (h.trans e.map_zero.symm)), ?_⟩
      intro x hx
      let s := {z ∈ frontier B | ∃ t : ℝ, z = e.symm x + t • u i}
      obtain ⟨hf, hsize, _⟩ := (hu i).2 (e.symm x) ((pull_frontier e B x).mp hx)
      have hsub : {y ∈ frontier (e '' B) | ∃ t : ℝ, y = x + t • e (u i)} ⊆ e '' s := by
        rintro y ⟨hy, hline⟩
        exact ⟨e.symm y, ⟨(pull_frontier e B y).mp hy, (pull_line e (u i) x y).mp hline⟩,
          e.apply_symm_apply y⟩
      have hbound := Set.ncard_le_ncard hsub (hf.image e)
      rw [Set.ncard_image_of_injective _ e.injective] at hbound
      exact hbound.trans hsize
    · intro x hx hx' he
      have hpull (i : Fin n) := pull_chord e (K := B) (u := u i) (hx' i)
      exact (hchain (fun j => e.symm (x j)) ((pull_frontier e B _).mp hx) hpull).2
        (congrArg e.symm he)
  · exact h₂ n K hn hc hk hi hs hw

end OMA.R_mo_389307_R1
