import OMAStatements.S_mo_153059

open Set

namespace OMA.X_mo_153059

private def digitSet (n : ℕ) : Set (Fin n → ℤ) := {c | ∀ i, 0 ≤ c i ∧ c i ≤ 2}

private def value {n : ℕ} (c : Fin n → ℤ) : ℤ := ∑ i, c i * 3^(i.val)

private theorem value_succ {n : ℕ} (c : Fin (n+1) → ℤ) :
    value c = c 0 + 3 * value (c ∘ Fin.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ, Function.comp_apply, pow_succ]
  ring

private theorem all_values (n : ℕ) : BijOn (@value n) (digitSet n) (Ico 0 (3^n)) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro c hc
      simp [value]
    · intro c hc d hd h
      exact Subsingleton.elim _ _
    · intro z hz
      have h : z = 0 := by simp at hz; omega
      refine ⟨fun _ => 0, fun i => Fin.elim0 i, ?_⟩
      simp [value,h]
  | succ n ih =>
    have htail {c : Fin (n+1) → ℤ} (hc : c ∈ digitSet (n+1)) :
        c ∘ Fin.succ ∈ digitSet n := fun i => hc i.succ
    refine ⟨?_,?_,?_⟩
    · intro c hc
      have hq := ih.mapsTo (htail hc)
      have hz := hc 0
      rw [mem_Ico] at hq
      rw [mem_Ico, value_succ, pow_succ]
      exact ⟨by omega, by omega⟩
    · intro c hc d hd he
      have hz := hc 0
      have hz' := hd 0
      rw [value_succ, value_succ] at he
      have hhead : c 0 = d 0 := by omega
      have ht := ih.injOn (htail hc) (htail hd)
        (show value (c ∘ Fin.succ) = value (d ∘ Fin.succ) by omega)
      funext i
      refine Fin.cases hhead (fun j => congrFun ht j) i
    · intro z hz
      rw [mem_Ico, pow_succ] at hz
      have hq : z / 3 ∈ Ico 0 ((3:ℤ)^n) := ⟨by omega, by omega⟩
      obtain ⟨t,ht,he⟩ := ih.surjOn hq
      refine ⟨Fin.cons (z % 3) t, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          omega
        · exact ht j
      · rw [value_succ, Fin.cons_zero]
        have h : Fin.cons (z % 3) t ∘ Fin.succ = t := by
          funext i
          exact Fin.cons_succ _ _ _
        rw [h,he]
        omega

end OMA.X_mo_153059

open OMA.X_mo_153059 in
theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  let s : Set (Fin n → ℤ) := {c | ∀ i, c i ∈ ({-1,0,1} : Set ℤ)}
  let shift : (Fin n → ℤ) → (Fin n → ℤ) := fun c i => c i + 1
  have hm : BijOn shift s (digitSet n) := by
    have he (a : ℤ) : a ∈ ({-1,0,1} : Set ℤ) ↔ (0 ≤ a+1 ∧ a+1 ≤ 2) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    refine ⟨fun c hc i => (he _).mp (hc i), ?_, ?_⟩
    · intro c hc d hd h
      funext i
      exact add_right_cancel (congrFun h i)
    · intro c hc
      refine ⟨fun i => c i - 1, fun i => (he _).mpr ?_, ?_⟩
      · simpa using hc i
      · funext i
        simp [shift]
  have hx := (all_values n).comp hm
  have h : value ∘ shift =
      fun c : Fin n → ℤ => (∑ i, c i * 3^(i.val)) + ∑ i : Fin n, (3:ℤ)^(i.val) := by
    funext c
    simp [value, shift, add_mul, Finset.sum_add_distrib]
  rwa [h] at hx
