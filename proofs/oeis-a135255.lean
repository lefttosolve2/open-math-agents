import OMAStatements.S_oeis_a135255
import Mathlib.Tactic

/-!
Every binary Lyndon word over the ordered decimal digits 1 and 2, except
for the singleton 1, ends in 2. The sum through any later Lyndon word is
odd and exceeds 1. This resolves the question about Lyndon partial sums.
-/

open OMA.S_oeis_a135255

private theorem not_lex_last_one (l : List ℕ)
    (h : ∀ a ∈ l, a = 1 ∨ a = 2) :
    ¬ List.Lex (· < ·) (l ++ [1]) (1 :: l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht : ∀ b ∈ l, b = 1 ∨ b = 2 := fun b hb => h b (by simp [hb])
    rcases h a (by simp) with rfl|rfl
    · simpa [List.lex_cons_iff] using ih ht
    · intro he
      cases he with
      | rel h => omega

private theorem even_or_one {n : ℕ} (h : isLyndonNumber n) : n % 2 = 0 ∨ n = 1 := by
  have hval := Nat.ofDigits_digits 10 n
  cases hd : Nat.digits 10 n with
  | nil =>
    rw [hd] at hval
    simp at hval
    omega
  | cons a s =>
    have hw : decimalWord n = s.reverse ++ [a] := by simp [decimalWord,hd]
    have ha := h.1.2 a (by simp [hw])
    rw [hd,Nat.ofDigits_cons] at hval
    rcases ha with rfl|rfl
    · cases s with
      | nil => right; simpa using hval.symm
      | cons b t =>
        exfalso
        let l := (b::t).reverse
        have hl : 0 < l.length := by simp [l]
        have hr := h.2 l.length hl (by rw [hw]; simp [l])
        change decimalWord n = l ++ [1] at hw
        rw [hw,List.rotate_append_length_eq] at hr
        exact not_lex_last_one l (fun d hd => h.1.2 d (by simp [hw,hd])) hr
    · left; omega

private theorem lyndon_one : isLyndonNumber 1 := by
  have h : decimalWord 1 = [1] := by decide +kernel
  constructor
  · exact ⟨by decide, by simp [h]⟩
  · intro k hk hlt
    simp [h] at hlt
    omega

private theorem sum_odd_and_large {k : ℕ} (hk : 1 < k) (h : isLyndonNumber k) :
    partialSum k % 2 = 1 ∧ k ≤ partialSum k := by
  classical
  let s := (Finset.Icc 1 k).filter isLyndonNumber
  have h₁ : 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hk.le⟩,lyndon_one⟩
  have h₂ : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.le,le_rfl⟩,h⟩
  change (∑ i ∈ s,i) % 2 = 1 ∧ k ≤ ∑ i ∈ s,i
  constructor
  · have he : ∀ i ∈ s.erase 1, i % 2 = 0 := by
      intro i hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      exact (even_or_one (Finset.mem_filter.mp hm).2).resolve_right hne
    have hz : (∑ i ∈ s.erase 1,i) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp [Finset.sum_congr rfl he]
    have hs := s.sum_erase_add (fun x => x) h₁
    omega
  · exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) h₂

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135255.main) := by
  rintro ⟨_,k,hk,h,hs⟩
  obtain ⟨hodd,hbig⟩ := sum_odd_and_large hk h
  rcases even_or_one hs with he|he <;> omega
