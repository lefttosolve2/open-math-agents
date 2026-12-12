import OMAStatements.S_mo_482894
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_482894

private def edges : List Edge := [(0,1),(1,2),(3,2),(4,5),(5,6),(7,8),(8,9)]
private def pos : ℕ → Pt
 | 0 => (0,0)
 | 1 => (1,1)
 | 2 => (3,-1)
 | 3 => (4,0)
 | 4 => (0,3)
 | 5 => (3,0)
 | 6 => (4,1)
 | 7 => (4,-3)
 | 8 => (1,0)
 | _ => (0,-1)

private def Hit (a w b c : Pt) : Prop := ∃ z, OnSeg a w z ∧ OnSeg b c z

private def Blocked (w : Pt) : Prop :=
  Hit (0,0) w (0,3) (3,0) ∨ Hit (4,0) w (3,0) (4,1) ∨
  Hit (4,0) w (4,-3) (1,0) ∨ Hit (0,0) w (1,0) (0,-1)

private def Original : Prop := (1,2) ∈ edges ∧ Simple edges ∧ Geometric edges pos ∧ Simple (contract edges (1,2))

set_option maxHeartbeats 1000000 in
private theorem original : Original := by
  refine ⟨by simp [edges], ?_, ⟨?_, ?_⟩, ?_⟩
  · norm_num [Simple, edges, List.pairwise_cons]
  · norm_num [edges, pos]
  · simp only [edges, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, List.Pairwise.nil, and_true]
    repeat' apply And.intro
    all_goals
      rintro ⟨x,y⟩ ⟨t, ht, ht', hx, hy⟩ ⟨s, hs, hs', gx, gy⟩
      norm_num [pos] at hx hy gx gy
      first
      | linarith
      | refine ⟨_, Or.inr rfl, by decide, ?_⟩
        apply Prod.ext <;> norm_num [pos] <;> linarith
  · norm_num [contract, Simple, edges, List.pairwise_cons]

private theorem hitOfCoords {a w b c : Pt} (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : a.1 + t * (w.1 - a.1) = b.1 + u * (c.1 - b.1))
    (hy : a.2 + t * (w.2 - a.2) = b.2 + u * (c.2 - b.2)) :
    Hit a w b c :=
  ⟨(a.1 + t * (w.1 - a.1), a.2 + t * (w.2 - a.2)),
    ⟨t, ht, ht', rfl, rfl⟩, ⟨u, hu, hu', hx, hy⟩⟩

private theorem blocked (w : Pt) : Blocked w := by
  obtain ⟨x, y⟩ := w
  rcases le_total 0 y with hy | hy
  · rcases le_total 3 x with hx | hx
    · have h : 0 < x + y := by linarith
      refine Or.inl (hitOfCoords (3 / (x + y)) (x / (x + y))
        (div_nonneg (by norm_num) h.le) ((div_le_one h).mpr (by linarith))
        (div_nonneg (by linarith) h.le) ((div_le_one h).mpr (by linarith)) ?_ ?_)
      all_goals dsimp only; field_simp; ring
    · have h : 0 < 4 - x + y := by linarith
      refine Or.inr (Or.inl (hitOfCoords (1 / (4 - x + y)) (y / (4 - x + y))
        (div_nonneg (by norm_num) h.le) ((div_le_one h).mpr (by linarith))
        (div_nonneg hy h.le) ((div_le_one h).mpr (by linarith)) ?_ ?_))
      all_goals dsimp only; field_simp; ring
  · rcases le_total x 1 with hx | hx
    · have h : 0 < 4 - x - y := by linarith
      refine Or.inr (Or.inr (Or.inl (hitOfCoords (3 / (4 - x - y)) ((4 - x) / (4 - x - y))
        (div_nonneg (by norm_num) h.le) ((div_le_one h).mpr (by linarith))
        (div_nonneg (by linarith) h.le) ((div_le_one h).mpr (by linarith)) ?_ ?_)))
      all_goals dsimp only; field_simp; ring
    · have h : 0 < x - y := by linarith
      refine Or.inr (Or.inr (Or.inr (hitOfCoords (1 / (x - y)) (-y / (x - y))
        (div_nonneg (by norm_num) h.le) ((div_le_one h).mpr (by linarith))
        (div_nonneg (by linarith) h.le) ((div_le_one h).mpr (by linarith)) ?_ ?_)))
      all_goals dsimp only; field_simp; ring

private theorem assemble (original : Original) (blocked : ∀ w, Blocked w) :
    type_of% @OMA.S_mo_482894.main := by
  obtain ⟨hm, hs, hg, hc⟩ := original
  refine ⟨edges, pos, (1, 2), hm, hs, hg, hc, ?_⟩
  intro w hw
  let p := Function.update pos 1 w
  have hp : List.Pairwise (MeetsProperly p)
      [(0,1), (3,1), (4,5), (5,6), (7,8), (8,9)] := hw.2
  rw [List.pairwise_cons, List.pairwise_cons] at hp
  have avoid (a b c d : ℕ) (hm : MeetsProperly p (a,b) (c,d))
      (disj : ∀ i, i = a ∨ i = b → i = c ∨ i = d → False) :
      ¬ Hit (p a) (p b) (p c) (p d) := by
    rintro ⟨z, h₁, h₂⟩
    obtain ⟨i, hi, hj, _⟩ := hm z h₁ h₂
    exact disj i hi hj
  rcases blocked w with h | h | h | h
  · exact avoid 0 1 4 5 (hp.1 (4,5) (by simp)) (by omega) h
  · exact avoid 3 1 5 6 (hp.2.1 (5,6) (by simp)) (by omega) h
  · exact avoid 3 1 7 8 (hp.2.1 (7,8) (by simp)) (by omega) h
  · exact avoid 0 1 8 9 (hp.1 (8,9) (by simp)) (by omega) h

theorem OMA.solution : type_of% @OMA.S_mo_482894.main := by
  exact assemble original blocked
