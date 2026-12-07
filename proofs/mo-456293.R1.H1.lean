import OMAReductions.R_mo_456293_R1

-- Step mo-456293.R1.H1: hypothesis H1 of reduction mo-456293.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 3 ≤ n → ∀ x y : Fin n → ℤ, d n x y = d n y x

open OMA.S_mo_456293

-- Reverse each direction while keeping the time and coordinate unchanged.
private def flipWalk {n k : ℕ} (w : Fin k → Fin n × Bool) : Fin k → Fin n × Bool :=
  fun j => ((w j).1, !(w j).2)

private lemma flip_twice {n k : ℕ} (w : Fin k → Fin n × Bool) :
    flipWalk (flipWalk w) = w := by
  funext j
  simp [flipWalk]

private lemma step_flip {n : ℕ} (s : Fin n × Bool) :
    step (s.1, !s.2) = -step s := by
  rcases s with ⟨i,b⟩
  ext j
  by_cases h : j = i
  · subst j
    cases b <;> simp [step]
  · cases b <;> simp [step, Pi.single_eq_of_ne h]

private lemma endpoint_flip {n k : ℕ} (w : Fin k → Fin n × Bool) :
    ∑ j, step (flipWalk w j) = -∑ j, step (w j) := by
  simp only [flipWalk, step_flip, Finset.sum_neg_distrib]

private lemma count_flip (n k : ℕ) (v : Fin n → ℤ) :
    walks n k (-v) = walks n k v := by
  unfold walks
  apply Finset.card_bij' (fun w _ => flipWalk w) (fun w _ => flipWalk w)
  · intro w hw
    have e := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [endpoint_flip, e, neg_neg]⟩
  · intro w hw
    have e := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [endpoint_flip, e]⟩
  · exact fun w _ => flip_twice w
  · exact fun w _ => flip_twice w

-- This equality is termwise. It needs no transience estimate.
private lemma green_even (n : ℕ) (v : Fin n → ℤ) : G n (-v) = G n v := by
  unfold G
  exact tsum_congr fun k => by rw [count_flip]

private lemma symmetric_all (n : ℕ) (x y : Fin n → ℤ) : d n x y = d n y x := by
  by_cases h : x = y
  · rw [h]
  · rw [d, d, if_neg h, if_neg (Ne.symm h), ← neg_sub x y, green_even]

theorem OMA.solution : OMA.R_mo_456293_R1.H1 := by
  exact fun n _ => symmetric_all n
