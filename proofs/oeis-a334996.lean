-- AI-assisted (Claude). Credit @timlantin. Row sums of A334996 equal A002033(n-1).
import OMAStatements.S_oeis_a334996

namespace OMA.P334996

open OMA.S_oeis_a334996

theorem key : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) →
    l.prod ≠ 0 ∧ l.length ≤ (l.prod).primeFactorsList.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ha : 2 ≤ a := h a (by simp)
    obtain ⟨h0, h1⟩ := ih (fun x hx => h x (by simp [hx]))
    have ha0 : a ≠ 0 := by omega
    refine ⟨by rw [List.prod_cons]; exact Nat.mul_ne_zero ha0 h0, ?_⟩
    have hp := (Nat.perm_primeFactorsList_mul ha0 h0).length_eq
    rw [List.length_append] at hp
    have hpos : 0 < a.primeFactorsList.length := by
      rcases Nat.eq_zero_or_pos a.primeFactorsList.length with h' | h'
      · have := List.eq_nil_of_length_eq_zero h'
        rw [Nat.primeFactorsList_eq_nil] at this
        omega
      · exact h'
    rw [List.prod_cons, hp, List.length_cons]
    omega

theorem fin (n : ℕ) (hn : 1 < n) :
    {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}.Finite := by
  have hf : {l : List (Fin (n + 1)) | l.length ≤ n.primeFactorsList.length}.Finite :=
    List.finite_length_le _ _
  refine (hf.image (fun l => l.map Fin.val)).subset ?_
  rintro l ⟨h2, hp⟩
  have hb : ∀ x ∈ l, x < n + 1 := by
    intro x hx
    have hd : x ∣ n := hp ▸ List.dvd_prod hx
    have := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨l.pmap (fun x h => (⟨x, h⟩ : Fin (n + 1))) hb, ?_, ?_⟩
  · have := (key l h2).2
    rw [hp] at this
    simpa using this
  · simp [List.map_pmap]

end OMA.P334996

theorem OMA.solution : type_of% @OMA.S_oeis_a334996.main := by
  intro n hn
  have hn' : n - 1 + 1 = n := by omega
  unfold OMA.S_oeis_a334996.T OMA.S_oeis_a334996.A002033
  rw [hn']
  have hfin := OMA.P334996.fin n hn
  have hs : ∀ m, {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}
      = ↑(hfin.toFinset.filter (fun l => l.length = m)) := by
    intro m
    ext l
    simp [and_comm]
  simp_rw [hs, Set.ncard_coe_finset]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  symm
  refine Finset.card_eq_sum_card_fiberwise ?_
  intro l hl
  have hl' := (Set.Finite.mem_toFinset hfin).1 hl
  have := (OMA.P334996.key l hl'.1).2
  rw [hl'.2] at this
  simp only [Finset.coe_range, Set.mem_Iio]
  omega
