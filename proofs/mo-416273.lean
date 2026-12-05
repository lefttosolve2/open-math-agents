import OMAStatements.S_mo_416273
import Mathlib

open OMA.S_mo_416273 Polynomial

private theorem bound (s t : ℂ) (ht : t ≠ 0) : ∃ S : Finset (ℂ × ℂ), (S : Set (ℂ × ℂ)) = zeros s t ∧ S.card ≤ 8 := by
  classical
  let f : ℂ[X] := (X^2 - 1)^4 + C (s*14400)
  have hd : f.natDegree = 8 := by
    dsimp [f]
    compute_degree!
  have hf : f ≠ 0 := fun h => by simp [h] at hd
  let g : ℂ → ℂ × ℂ := fun w => (w,-w)
  refine ⟨f.roots.toFinset.image g, ?_, ?_⟩
  · ext ⟨w,v⟩
    simp only [Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    change (∃ a, f.eval a = 0 ∧ (a,-a) = (w,v)) ↔ p s w v = 0 ∧ p s w v + t*(w+v) = 0
    have he (a : ℂ) : f.eval a = p s a (-a) := by simp [f,p]; ring
    constructor
    · rintro ⟨a,ha,h⟩
      cases h
      rw [he] at ha
      simp [ha]
    · rintro ⟨h,k⟩
      rw [h,zero_add] at k
      have hk := (mul_eq_zero.mp k).resolve_left ht
      have hv : v = -w := by linear_combination hk
      subst v
      exact ⟨w, (he w).trans h, rfl⟩
  · calc
      _ ≤ f.roots.toFinset.card := Finset.card_image_le
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := f.card_roots'
      _ = 8 := hd

private theorem infFiber (s : ℂ) : (zeros s 0).Infinite := by
  intro h
  apply (Set.infinite_univ (α := ℂ))
  apply (h.image Prod.fst).subset
  intro w _
  suffices ∃ v, p s w v = 0 by
    obtain ⟨v,hv⟩ := this
    exact ⟨(w,v), by simp [zeros,hv], rfl⟩
  by_cases hs : s = 0
  · exact ⟨1, by simp [hs,p]⟩
  let q : ℂ[X] := (C (w-1)*C (w+1)*(X-1)*(X+1))^2 + C s*((C w+X-4)*(C w+X-5)*(C w+X-6))^2
  have hd : q.natDegree = 6 := by dsimp [q]; compute_degree!
  have hn : q.degree ≠ 0 := by intro hh; simp [natDegree, hh] at hd
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root q hn
  exact ⟨v, by simpa [q,IsRoot.def,p] using hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_416273.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t h
    exact bound s t (fun ht => infFiber s (ht ▸ h))
  · intro s t ht
    obtain ⟨S,h,-⟩ := bound s t ht
    exact h ▸ S.finite_toSet
  · let S : Finset (ℝ × ℝ) := {(1,3),(1,4),(1,5),(-1,5),(-1,6),(-1,7),(3,1),(4,1),(5,1),(5,-1),(6,-1),(7,-1)}
    refine ⟨S, ?_, ?_⟩
    · ext ⟨w,v⟩
      change (w,v) ∈ S ↔ p 1 w v = 0 ∧ _
      constructor
      · intro h
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> norm_num [p]
      · rintro ⟨h,-⟩
        simp only [p,one_mul] at h
        have ha : (w-1)*(w+1)*(v-1)*(v+1) = 0 := by nlinarith [sq_nonneg ((w+v-4)*(w+v-5)*(w+v-6))]
        have hb : (w+v-4)*(w+v-5)*(w+v-6) = 0 := by nlinarith [sq_nonneg ((w-1)*(w+1)*(v-1)*(v+1))]
        simp only [mul_eq_zero] at ha hb
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases ha with ((h|h)|h)|h <;> rcases hb with (k|k)|k <;> (repeat' first | left; constructor <;> linarith | right) <;> constructor <;> linarith
    · norm_num [S, Finset.card_insert_of_notMem]
  · intro y
    simp [zeros,p]
