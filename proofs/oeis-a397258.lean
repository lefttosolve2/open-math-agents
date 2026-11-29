import OMAStatements.S_oeis_a397258
import Mathlib

namespace OMA.A397258proof
open OMA.S_oeis_a397258

theorem hist_mem (j x : ℕ) : x ∈ history j ↔ ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ B i = x := by
  induction j generalizing x with
  | zero =>
    show x ∈ [2] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton] at h
      exact ⟨1, le_refl _, le_refl _, by rw [h]; rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      obtain rfl : i = 1 := by omega
      exact List.mem_singleton.2 rfl
  | succ j ih =>
    show x ∈ next (history j).prod :: history j ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨j + 2, by omega, le_refl _, by rw [h]; rfl⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (j + 2) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · left
        obtain rfl : i = j + 2 := by omega
        rw [← h3]
        rfl

theorem key (hP : ∀ p : ℕ, p.Prime ↔ ∃ k : ℕ, 0 < k ∧ B k = p) (j i : ℕ) (hi : 1 ≤ i)
    (hij : i ≤ j + 1) : B (j + 2) ≠ B i := by
  intro heq
  have hdvd : B i ∣ (history j).prod :=
    List.dvd_prod ((hist_mem j (B i)).2 ⟨i, hi, hij, rfl⟩)
  have hPpos : 0 < (history j).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨k, hk1, -, rfl⟩ := (hist_mem j x).1 hx
    exact ((hP _).2 ⟨k, by omega, rfl⟩).pos
  have hne : ({p : ℕ | p.Prime ∧ (history j).prod + 1 < p} : Set ℕ).Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((history j).prod + 2)
    exact ⟨p, hp2, by omega⟩
  have hs : (sInf {p : ℕ | p.Prime ∧ (history j).prod + 1 < p}).Prime ∧
      (history j).prod + 1 < sInf {p : ℕ | p.Prime ∧ (history j).prod + 1 < p} :=
    Nat.sInf_mem hne
  have hB : B (j + 2) = sInf {p : ℕ | p.Prime ∧ (history j).prod + 1 < p} - (history j).prod :=
    rfl
  have hq : (B (j + 2)).Prime := (hP _).2 ⟨j + 2, by omega, rfl⟩
  have hqd : B (j + 2) ∣ sInf {p : ℕ | p.Prime ∧ (history j).prod + 1 < p} := by
    have e : sInf {p : ℕ | p.Prime ∧ (history j).prod + 1 < p} =
        B (j + 2) + (history j).prod := by rw [hB]; omega
    rw [e]
    exact Nat.dvd_add (dvd_refl _) (heq ▸ hdvd)
  rcases hs.1.eq_one_or_self_of_dvd _ hqd with h | h
  · exact hq.one_lt.ne' h
  · omega

theorem thm : type_of% @OMA.S_oeis_a397258.main := by
  intro hP m hm
  constructor
  · intro hall k hk
    by_contra hlt
    push_neg at hlt
    have hpk : (B k).Prime := (hP _).2 ⟨k, by omega, rfl⟩
    obtain ⟨i, hi0, him, hBi⟩ := hall _ hpk hlt
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    exact key hP j i hi0 (by omega) hBi.symm
  · intro hge p hp hpm
    obtain ⟨k, hk0, hk⟩ := (hP p).1 hp
    refine ⟨k, hk0, ?_, hk⟩
    by_contra hkm
    push_neg at hkm
    rcases eq_or_lt_of_le hkm with h | h
    · subst h
      omega
    · have := hge k h
      omega

end OMA.A397258proof

theorem OMA.solution : type_of% @OMA.S_oeis_a397258.main := OMA.A397258proof.thm
