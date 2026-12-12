import OMAStatements.S_mo_428534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428534.main := by
  refine ⟨?_,by intros; ring⟩
  intro ι fi e d g δ χ he hd h hg
  classical
  let t := ∑ i, e i*d i
  have ht : t=1 ∧ g=0 ∧ δ=0 := by
    have a : 0*(t:ℤ)+χ=0+1 := h 0
    have b : 1*(t:ℤ)+χ=1+1 := h 1
    have ht : t=1 := by omega
    have hχ := hg ht
    omega
  have hc : Fintype.card ι ≤ 1 := by
    calc
      _ = ∑ _i : ι, (1:ℕ) := by simp
      _ ≤ t := Finset.sum_le_sum (fun i _ => Nat.mul_pos (he i) (hd i))
      _ = 1 := ht.1
  have hn : Nonempty ι := by
    by_contra! hem
    have h0 : t=0 := by simp [t]
    omega
  obtain ⟨i⟩ := hn
  have hs := Fintype.card_le_one_iff_subsingleton.mp hc
  have hp : e i*d i=1 := by
    have heq : t=e i*d i := Finset.sum_eq_single i
      (fun j _ hne => (hne (Subsingleton.elim j i)).elim) (by simp)
    exact heq.symm.trans ht.1
  have a := Nat.eq_one_of_dvd_one (show e i ∣ 1 from ⟨d i,hp.symm⟩)
  have b : d i = 1 := by simpa [a] using hp
  exact ⟨ht.2.1,ht.2.2,i,a,b,fun j => Subsingleton.elim _ _⟩
