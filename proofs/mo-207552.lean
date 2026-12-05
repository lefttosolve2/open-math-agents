import OMAStatements.S_mo_207552
import Mathlib
open OMA.S_mo_207552
private def fiber {n k : ℕ} (p : Fin n → Fin k) (i : Fin k) := Finset.univ.filter fun j => p j = i
private theorem part {n k : ℕ} (a : Fin n → ℝ) (p : Fin n → Fin k) : Multipodal (fun i => vertex a (fiber p i)) := by
  constructor
  · intro i i' j
    simp only [vertex]; split <;> split <;> simp
  · intro j hj
    have hn : a j ≠ 0 := by
      obtain ⟨i, hi⟩ := hj
      intro h; apply hi; simp [vertex,h]
    refine ⟨p j, ?_, ?_⟩
    · simpa [vertex, fiber] using abs_pos.mpr hn
    · intro i hi
      by_contra h
      simp [vertex, fiber, Ne.symm h, not_lt.mpr (abs_nonneg (a j))] at hi
private theorem sums {n k : ℕ} (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
    (h : ∀ s : Finset (Fin n), f (vertex a s) = f (vertex a ∅) + ∑ j ∈ s, (f (vertex a {j}) - f (vertex a ∅))) (p : Fin n → Fin k) :
    (∑ i, f (vertex a (fiber p i))) = (k : ℝ) * f (vertex a ∅) + ∑ j, (f (vertex a {j}) - f (vertex a ∅)) := by
  calc
    _ = ∑ i, (f (vertex a ∅) + ∑ j ∈ fiber p i, (f (vertex a {j}) - f (vertex a ∅))) := Finset.sum_congr rfl fun i _ => h _
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [fiber, Finset.sum_filter]; rw [Finset.sum_comm]; simp

theorem OMA.solution : type_of% @OMA.S_mo_207552.main := by
  intro n k hk f
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let w : Fin k := ⟨2, by omega⟩
  have huv : u ≠ v := by simp [u,v]
  have hwu : w ≠ u := by simp [w,u]
  have hwv : w ≠ v := by simp [w,v]
  constructor
  · intro hf a
    have add (s t : Finset (Fin n)) (hd : Disjoint s t) : f (vertex a (s ∪ t)) + f (vertex a ∅) = f (vertex a s) + f (vertex a t) := by
      let p : Fin n → Fin k := fun j => if j ∈ s ∪ t then u else w
      let q : Fin n → Fin k := fun j => if j ∈ s then u else if j ∈ t then v else w
      have ep := hf _ (part a p)
      have eq := hf _ (part a q)
      have hp0 : fiber p u = s ∪ t := by ext j; by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [fiber,p,hs,ht,hwu]
      have hp1 : fiber p v = ∅ := by ext j; by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [fiber,p,hs,ht,huv,hwv]
      have hq0 : fiber q u = s := by ext j; by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [fiber,q,hs,ht,Ne.symm huv,hwu]
      have hq1 : fiber q v = t := by
        ext j; by_cases ht : j ∈ t
        · have hs : j ∉ s := fun hs => Finset.disjoint_left.mp hd hs ht
          simp [fiber,q,hs,ht]
        · by_cases hs : j ∈ s <;> simp [fiber,q,hs,ht,huv,hwv]
      have rest (i : Fin k) (hi0 : i ≠ u) (hi1 : i ≠ v) : fiber p i = fiber q i := by
        ext j; by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [fiber,p,q,hs,ht,Ne.symm hi0,Ne.symm hi1]
      change ∑ i, f (vertex a (fiber p i)) = 0 at ep
      change ∑ i, f (vertex a (fiber q i)) = 0 at eq
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)] at ep eq
      have hm : v ∈ (Finset.univ : Finset (Fin k)).erase u := by simp [Ne.symm huv]
      rw [← Finset.sum_erase_add _ _ hm] at ep eq
      have e : (∑ i ∈ (Finset.univ.erase u).erase v, f (vertex a (fiber p i))) = ∑ i ∈ (Finset.univ.erase u).erase v, f (vertex a (fiber q i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [rest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
      simp only [hp0,hp1,e] at ep
      simp only [hq0,hq1] at eq
      linarith
    have hs (s : Finset (Fin n)) : f (vertex a s) = f (vertex a ∅) + ∑ j ∈ s, (f (vertex a {j}) - f (vertex a ∅)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have e := add {j} s (by simpa using hj)
        rw [Finset.singleton_union] at e
        rw [Finset.sum_insert hj]
        linarith
    exact ⟨hs, (sums f a hs (fun _ => u)).symm.trans (hf _ (part a _))⟩
  · intro hf x hx
    let a := x u
    classical
    let p : Fin n → Fin k := fun j => if h : ∃ i, 0 < x i j then h.choose else u
    have ex (i : Fin k) : vertex a (fiber p i) = x i := by
      funext j
      have ha : |x i j| = |a j| := hx.1 i u j
      by_cases hz : x i j = 0
      · have hza : a j = 0 := by simpa [hz, eq_comm] using ha
        simp [vertex,hz,hza]
      · obtain ⟨l, hl, hu⟩ := hx.2 j ⟨i,hz⟩
        have h : ∃ l, 0 < x l j := ⟨l,hl⟩
        have hp : 0 < x (p j) j := by simpa [p,dif_pos h] using h.choose_spec
        by_cases he : p j = i
        · have hi : 0 < x i j := he ▸ hp
          simpa [vertex,fiber,he,abs_of_pos hi] using ha.symm
        · have hi : x i j ≤ 0 := le_of_not_gt fun hh => he ((hu _ hp).trans (hu _ hh).symm)
          simp [vertex,fiber,he,← ha,abs_of_nonpos hi]
    simpa only [ex] using (sums f a (hf a).1 p).trans (hf a).2
