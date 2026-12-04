import OMAStatements.S_oeis_a083964
import Mathlib
open Nat List

namespace A083964Proof
open OMA.S_oeis_a083964

lemma ofDigits_rep (d : ℕ) (l : List ℕ) (h : 10 ^ l.length ≡ 1 [MOD d]) (t : ℕ) :
    ofDigits 10 (replicate t l).flatten ≡ t * ofDigits 10 l [MOD d] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [replicate_succ, flatten_cons, ofDigits_append]
    have h1 : 10 ^ l.length * ofDigits 10 (replicate t l).flatten
        ≡ 1 * (t * ofDigits 10 l) [MOD d] := Nat.ModEq.mul h ih
    have h2 := Nat.ModEq.add_left (ofDigits 10 l) h1
    have e : (t + 1) * ofDigits 10 l = ofDigits 10 l + 1 * (t * ofDigits 10 l) := by
      ring
    rw [e]
    exact h2

lemma last_of_split (D T : List ℕ) (hD : D ≠ []) :
    ∀ (M : List ℕ) (h : M ≠ []), M = T ++ D → M.getLast h = D.getLast hD := by
  intro M h hM
  subst hM
  exact getLast_append_of_ne_nil _ hD

lemma core (d : ℕ) (hd : 1 ≤ d) (hcop : Nat.Coprime 10 d) :
    ∃ m, 0 < m ∧ d ∣ m ∧ (digits 10 m).reverse = digits 10 m ∧
      ∃ tail : List ℕ, digits 10 m = tail ++ digits 10 d := by
  obtain ⟨c, hc⟩ : ∃ c, totient d = c + 1 :=
    ⟨totient d - 1, by have := totient_pos.mpr hd; omega⟩
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hDne : digits 10 d ≠ [] := digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hDlt : ∀ x ∈ digits 10 d, x < 10 := fun x hx => digits_lt_base (by norm_num) hx
  have hDlast : (digits 10 d).getLast hDne ≠ 0 := getLast_digit_ne_zero 10 (by omega)
  generalize digits 10 d = D at hDne hDlt hDlast ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = D.reverse ++ (replicate (2 * D.length * c) 0 ++ D) := ⟨_, rfl⟩
  have hlrev : l.reverse = l := by
    rw [hl]
    simp
  have hlen : l.length = totient d * (2 * D.length) := by
    rw [hc, hl]
    simp
    ring
  have hpow : 10 ^ l.length ≡ 1 [MOD d] := by
    rw [hlen, pow_mul]
    have h1 := (Nat.ModEq.pow_totient hcop).pow (2 * D.length)
    rwa [one_pow] at h1
  have hsplit : (replicate d l).flatten =
      ((replicate e l).flatten ++ (D.reverse ++ replicate (2 * D.length * c) 0))
        ++ D := by
    rw [he, replicate_succ', flatten_append, hl]
    simp
  have hrev : ((replicate d l).flatten).reverse = (replicate d l).flatten := by
    rw [reverse_flatten, map_replicate, reverse_replicate, hlrev]
  have hne : (replicate d l).flatten ≠ [] := by
    rw [hsplit]
    simp [hDne]
  have hlt : ∀ x ∈ (replicate d l).flatten, x < 10 := by
    intro x hx
    rw [mem_flatten] at hx
    obtain ⟨l', hl', hx⟩ := hx
    rw [eq_of_mem_replicate hl', hl] at hx
    simp only [mem_append, mem_reverse, mem_replicate] at hx
    rcases hx with hx | ⟨-, rfl⟩ | hx
    · exact hDlt x hx
    · norm_num
    · exact hDlt x hx
  have hlast : ∀ h : (replicate d l).flatten ≠ [],
      ((replicate d l).flatten).getLast h ≠ 0 := by
    intro h
    rw [last_of_split D _ hDne _ h hsplit]
    exact hDlast
  have hdig := digits_ofDigits 10 (by norm_num) _ hlt hlast
  refine ⟨ofDigits 10 (replicate d l).flatten, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    have hz : ofDigits 10 (replicate d l).flatten = 0 := by omega
    rw [hz, digits_zero] at hdig
    exact hne hdig.symm
  · have h1 := ofDigits_rep d l hpow d
    exact (modEq_zero_iff_dvd).mp
      (h1.trans ((modEq_zero_iff_dvd).mpr (dvd_mul_right d _)))
  · rw [hdig]
    exact hrev
  · rw [hdig]
    exact ⟨_, hsplit⟩

end A083964Proof

open OMA.S_oeis_a083964 A083964Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a083964.main := by
  intro n hn h5
  have hodd : ¬ 2 ∣ (2 * n - 1) := by omega
  have c2 : Nat.Coprime 2 (2 * n - 1) := (Nat.Prime.coprime_iff_not_dvd prime_two).mpr hodd
  have c5 : Nat.Coprime 5 (2 * n - 1) := (Nat.Prime.coprime_iff_not_dvd prime_five).mpr h5
  have c10 : Nat.Coprime 10 (2 * n - 1) := Nat.Coprime.mul_left c2 c5
  have h : ∃ m, admissible n m := core (2 * n - 1) (by omega) c10
  have key : ∀ (inst : DecidablePred (admissible n)), @Nat.find _ inst h ≠ 0 :=
    fun inst => (@Nat.find_spec _ inst h).1.ne'
  unfold a
  rw [dif_pos h]
  exact key _
