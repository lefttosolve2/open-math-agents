import OMAStatements.S_arxiv_2209_04597

/-!
Proof (Doğa Özden and Claude) of Lemma 5.4 of arXiv:2209.04597 (Esser–Totaro–Wang).

As in the paper, induction on `C`, proving the stronger identity
`Σ_{j<d} Π_{c∈C} f_c(j) = (d if C = ∅, else 0)` for every `d` divisible by all `c ∈ C`.
For `C = insert a C'` write `d = a m` and `f_a(j) = a·[a ∣ j] − 1`; the terms with `a ∣ j` are
`j = a i` with `i < m`, and since `a` is coprime to every `c ∈ C'`, `c ∣ a i ↔ c ∣ i`.
Both resulting sums are given by the induction hypothesis (at `m` and at `a m`), and they cancel.
-/

namespace OMA.P2209_04597

open Finset in
theorem gen : ∀ (C : Finset ℕ) (d : ℕ), (∀ c ∈ C, 0 < c) → (C : Set ℕ).Pairwise Nat.Coprime →
    (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = if C = ∅ then (d : ℤ) else 0 := by
  intro C
  induction C using Finset.induction_on with
  | empty => intro d _ _ _; simp
  | @insert a C ha ih =>
    intro d hpos hpw hdvd
    have hapos : 0 < a := hpos a (mem_insert_self a C)
    obtain ⟨m, rfl⟩ := hdvd a (mem_insert_self a C)
    have hcop : ∀ c ∈ C, Nat.Coprime c a := fun c hc =>
      hpw (mem_insert_of_mem hc) (mem_insert_self a C) (by rintro rfl; exact ha hc)
    have hpos' : ∀ c ∈ C, 0 < c := fun c hc => hpos c (mem_insert_of_mem hc)
    have hpw' : (C : Set ℕ).Pairwise Nat.Coprime := hpw.mono (by simp)
    have hdvd' : ∀ c ∈ C, c ∣ m := fun c hc =>
      (hcop c hc).dvd_of_dvd_mul_left (hdvd c (mem_insert_of_mem hc))
    set P : ℕ → ℤ := fun j => ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) with hP
    have hPa : ∀ i, P (a * i) = P i := by
      intro i; simp only [hP]
      refine prod_congr rfl fun c hc => ?_
      exact if_congr ⟨(hcop c hc).dvd_of_dvd_mul_left, fun h => h.mul_left a⟩ rfl rfl
    have hsplit : ∀ j, (∏ c ∈ insert a C, (if c ∣ j then (c : ℤ) - 1 else -1))
        = (a : ℤ) * (if a ∣ j then P j else 0) - P j := by
      intro j; rw [prod_insert ha]; simp only [hP]; split_ifs <;> ring
    simp only [hsplit, sum_sub_distrib, ← mul_sum]
    have hfilt : ∑ j ∈ range (a * m), (if a ∣ j then P j else 0) = ∑ i ∈ range m, P i := by
      rw [← sum_filter]
      have : (range (a * m)).filter (a ∣ ·) = (range m).image (a * ·) := by
        ext j; simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hj, i, rfl⟩
          exact ⟨i, by nlinarith, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨by nlinarith, dvd_mul_right a i⟩
      rw [this, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hapos h)]
      exact sum_congr rfl fun i _ => hPa i
    rw [hfilt, ih m hpos' hpw' hdvd', ih (a * m) hpos' hpw'
      (fun c hc => (hdvd' c hc).mul_left a)]
    simp only [insert_ne_empty, if_false]
    split_ifs <;> push_cast <;> ring

open Finset in
theorem main_proof : ∀ (C : Finset ℕ) (d : ℕ), C.Nonempty → (∀ c ∈ C, 0 < c) →
    (C : Set ℕ).Pairwise Nat.Coprime → 0 < d → (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = 0 := by
  intro C d hne hpos hpw _ hdvd
  rw [gen C d hpos hpw hdvd, if_neg hne.ne_empty]

end OMA.P2209_04597

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := OMA.P2209_04597.main_proof
