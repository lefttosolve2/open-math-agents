import OMAStatements.S_arxiv_2203_15079
import Mathlib

open OMA.S_arxiv_2203_15079

def OMA.repSubgroup {V : Type} [DecidableEq V] (G : SimpleGraph V) : AddSubgroup (V → ℤ) where
  carrier := {D | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D}
  add_mem' := by
    rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, ?_, by simp⟩
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h
  zero_mem' := ⟨[], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨l.map Prod.swap, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hl e' he').symm
    · clear hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Prod.fst_swap, Prod.snd_swap] at ih ⊢
        rw [ih]; abel

lemma OMA.rep_walk {V : Type} [DecidableEq V] (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    vertexDivisor u - vertexDivisor v ∈ OMA.repSubgroup G := by
  induction p with
  | nil => rw [sub_self]; exact (OMA.repSubgroup G).zero_mem
  | @cons a b c h p ih =>
    have h1 : vertexDivisor a - vertexDivisor b ∈ OMA.repSubgroup G :=
      ⟨[(a, b)], by simpa using h, by simp⟩
    have := (OMA.repSubgroup G).add_mem h1 ih
    rwa [sub_add_sub_cancel] at this

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  obtain ⟨v0⟩ := hG.nonempty
  have hw : ∀ v, vertexDivisor v - vertexDivisor v0 ∈ OMA.repSubgroup G := fun v => by
    obtain ⟨p⟩ := hG.preconnected v v0
    exact OMA.rep_walk G p
  have hsum := (OMA.repSubgroup G).sum_mem
    (fun v (_ : v ∈ Finset.univ) => (OMA.repSubgroup G).zsmul_mem (hw v) (D v))
  have heq : ∑ v, D v • (vertexDivisor v - vertexDivisor v0) = D := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, vertexDivisor, Pi.single_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ v, D v * (if w = v then (1:ℤ) else 0) = D w := by simp
    have h2 : ∑ v, D v * (if w = v0 then (1:ℤ) else 0) = 0 := by
      rw [← Finset.sum_mul, hD, zero_mul]
    rw [h1, h2, sub_zero]
  rw [heq] at hsum
  exact hsum
