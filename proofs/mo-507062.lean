import OMAStatements.S_mo_507062
import Mathlib

open OMA.S_mo_507062

def OMA.Aex : Fin 4 → P := ![(1,0), (-1,0), (0,1), (0,-1)]
def OMA.bex : Fin 4 → ℝ := ![2, -1, 2, -1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro h
  obtain ⟨ε, hε, hs⟩ := h 4 OMA.Aex OMA.bex (poly OMA.Aex OMA.bex)
    ⟨(3/2, 3/2), by intro i; fin_cases i <;> simp [OMA.Aex, OMA.bex, dot] <;> norm_num⟩
    (by
      intro i
      fin_cases i
      · exact ⟨(5/2, 3/2), by simp [OMA.Aex, OMA.bex, dot]; norm_num, by intro j hj; fin_cases j <;> simp [OMA.Aex, OMA.bex, dot] at hj ⊢ <;> norm_num⟩
      · exact ⟨(1/2, 3/2), by simp [OMA.Aex, OMA.bex, dot]; norm_num, by intro j hj; fin_cases j <;> simp [OMA.Aex, OMA.bex, dot] at hj ⊢ <;> norm_num⟩
      · exact ⟨(3/2, 5/2), by simp [OMA.Aex, OMA.bex, dot]; norm_num, by intro j hj; fin_cases j <;> simp [OMA.Aex, OMA.bex, dot] at hj ⊢ <;> norm_num⟩
      · exact ⟨(3/2, 1/2), by simp [OMA.Aex, OMA.bex, dot]; norm_num, by intro j hj; fin_cases j <;> simp [OMA.Aex, OMA.bex, dot] at hj ⊢ <;> norm_num⟩)
    ⟨2, by
      intro p hp
      have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
      simp [OMA.Aex, OMA.bex, dot] at h0 h1 h2 h3
      constructor <;> rw [abs_le] <;> constructor <;> linarith⟩
    (by
      ext p; constructor
      · intro hp; exact ⟨p, hp, 0, fun x hx => by simpa using hx, by simp⟩
      · rintro ⟨x, hx, s, hs, rfl⟩; simpa [add_comm] using hs x hx)
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ ε := min_le_left _ _
  have he2 : e ≤ 1 := min_le_right _ _
  have key := hs ![e/8, e/2, e/8, e/2] (by intro i; fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩)
  have hp : ((1 + e/2, 1 + e/2) : P) ∈ poly OMA.Aex (fun i => OMA.bex i * (1 + (![e/8, e/2, e/8, e/2] : Fin 4 → ℝ) i)) := by
    intro i; fin_cases i <;> simp [OMA.Aex, OMA.bex, dot] <;> linarith
  rw [key] at hp
  obtain ⟨x, hx, s, hsd, -⟩ := hp
  have m1 : ((1, 3/2) : P) ∈ poly OMA.Aex OMA.bex := by intro i; fin_cases i <;> simp [OMA.Aex, OMA.bex, dot] <;> norm_num
  have m2 : ((2, 3/2) : P) ∈ poly OMA.Aex OMA.bex := by intro i; fin_cases i <;> simp [OMA.Aex, OMA.bex, dot] <;> norm_num
  have e1 := hsd _ m1 1
  have e2 := hsd _ m2 0
  simp [OMA.Aex, OMA.bex, dot] at e1 e2
  linarith
