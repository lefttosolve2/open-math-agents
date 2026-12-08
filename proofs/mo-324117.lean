import OMAStatements.S_mo_324117

namespace OMA.P_mo_324117

open OMA.S_mo_324117

def g : List ℕ → List Bool
  | [] => []
  | [x] => List.replicate (x - 1) true
  | x :: y :: r => List.replicate (x - 1) true ++ false :: g (y :: r)

lemma run_props (w : List Bool) : ∀ i : ℕ, 0 < i →
    (∀ x ∈ run w i, 0 < x) ∧ (run w i).sum = w.length + i := by
  induction w with
  | nil =>
    intro i hi
    simp [run, hi]
  | cons l w ih =>
    intro i hi
    cases l with
    | true =>
      obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
      refine ⟨by simpa [run] using h1, ?_⟩
      simp only [run, if_true, List.length_cons]
      rw [h2]
      ring
    | false =>
      obtain ⟨h1, h2⟩ := ih 1 (by omega)
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [run, Bool.false_eq_true, if_false, List.mem_cons] at hx
        rcases hx with hx | hx
        · omega
        · exact h1 x hx
      · simp only [run, Bool.false_eq_true, if_false, List.sum_cons, List.length_cons]
        rw [h2]
        ring

lemma run_ne_nil (w : List Bool) : ∀ i, run w i ≠ [] := by
  induction w with
  | nil => intro i; simp [run]
  | cons l w ih =>
    intro i
    cases l with
    | true => simpa [run] using ih (i + 1)
    | false => simp [run]

lemma g_run (w : List Bool) : ∀ i : ℕ, 0 < i →
    g (run w i) = List.replicate (i - 1) true ++ w := by
  induction w with
  | nil =>
    intro i hi
    simp [run, g]
  | cons l w ih =>
    intro i hi
    cases l with
    | true =>
      simp only [run, if_true]
      rw [ih (i + 1) (by omega)]
      have : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [this, List.replicate_succ', List.append_assoc]
      rfl
    | false =>
      simp only [run, Bool.false_eq_true, if_false]
      have hne := run_ne_nil w 1
      have h1 := ih 1 (by omega)
      obtain ⟨y, r, hyr⟩ : ∃ y r, run w 1 = y :: r := by
        cases h : run w 1 with
        | nil => exact absurd h hne
        | cons y r => exact ⟨y, r, rfl⟩
      rw [hyr] at h1 ⊢
      simp only [g]
      rw [h1]
      simp

lemma run_rep (m : ℕ) (w : List Bool) : ∀ i, run (List.replicate m true ++ w) i = run w (i + m) := by
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [List.replicate_succ, List.cons_append]
    simp only [run, if_true]
    rw [ih (i + 1)]
    congr 1
    ring

lemma run_g (c : List ℕ) : c ≠ [] → (∀ x ∈ c, 0 < x) → run (g c) 1 = c := by
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _ hpos
    have hx : 0 < x := hpos x (by simp)
    cases t with
    | nil =>
      simp only [g]
      have := run_rep (x - 1) [] 1
      rw [List.append_nil] at this
      rw [this]
      simp [run]
      omega
    | cons y r =>
      simp only [g]
      rw [run_rep]
      simp only [run, Bool.false_eq_true, if_false]
      have hx' : 1 + (x - 1) = x := by omega
      rw [hx']
      congr 1
      apply ih (by simp)
      intro z hz
      exact hpos z (by simp [hz])

end OMA.P_mo_324117

open OMA.P_mo_324117

theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := run_props w 1 (by omega)
    refine ⟨h1, ?_⟩
    rw [OMA.S_mo_324117.f, h2]
    have hw' : w.length = n := hw
    rw [hw']
  · intro w₁ _ w₂ _ h
    have e1 := g_run w₁ 1 (by omega)
    have e2 := g_run w₂ 1 (by omega)
    simp only [OMA.S_mo_324117.f] at h
    rw [h] at e1
    simpa using e1.symm.trans e2
  · intro c hc
    obtain ⟨hpos, hsum⟩ := hc
    have hne : c ≠ [] := by
      rintro rfl
      simp at hsum
    have hfc : OMA.S_mo_324117.f (g c) = c := run_g c hne hpos
    refine ⟨g c, ?_, hfc⟩
    obtain ⟨_, h2⟩ := run_props (g c) 1 (by omega)
    have : (OMA.S_mo_324117.f (g c)).sum = (g c).length + 1 := h2
    rw [hfc, hsum] at this
    show (g c).length = n
    omega
