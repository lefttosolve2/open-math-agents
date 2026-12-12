import OMAStatements.S_mo_84207


namespace D8Div
open Finset

lemma endpoint (n : ℕ) : ∀ a : ℕ, 0 < a → a ≤ n →
    ∃ k : ℕ, n < 2*(2^k*a) ∧ 2^k*a ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha han
    by_cases h : n < 2*a
    · exact ⟨0, by simpa using h, by simpa using han⟩
    · obtain ⟨k,hlo,hhi⟩ := ih (n/2) (by omega) a ha (by omega)
      have he : 2^(k+1)*a=2*(2^k*a) := by rw [pow_succ]; ring
      refine ⟨k+1,?_,?_⟩ <;> rw [he] <;> omega

lemma comparable (a b k l : ℕ) (he : 2^k*a=2^l*b) : a ∣ b ∨ b ∣ a := by
  rcases le_total k l with hk | hl
  · have hp : (2 : ℕ)^l=2^k*2^(l-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
    have hab : a=2^(l-k)*b := mul_left_cancel₀ (by positivity : (2 : ℕ)^k ≠ 0) (by
      rw [← mul_assoc,← hp]
      exact he)
    exact Or.inr ⟨2^(l-k),by rw [hab]; ring⟩
  · have hp : (2 : ℕ)^k=2^l*2^(k-l) := by rw [← pow_add,Nat.add_sub_of_le hl]
    have hba : b=2^(k-l)*a := mul_left_cancel₀ (by positivity : (2 : ℕ)^l ≠ 0) (by
      rw [← mul_assoc,← hp]
      exact he.symm)
    exact Or.inl ⟨2^(k-l),by rw [hba]; ring⟩

lemma full (n : ℕ) (S : Finset ℕ) (hsub : S ⊆ Icc 1 n) (hcard : (n+1)/2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by
  classical
  by_contra hnot
  have ha : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a=b := by
    intro a ha b hb hd
    by_contra hn
    exact hnot ⟨a,ha,b,hb,hn,hd⟩
  have hex (a : S) : ∃ k : ℕ, n < 2*(2^k*a.val) ∧ 2^k*a.val ≤ n :=
    endpoint n a.val (by have := (mem_Icc.mp (hsub a.property)).1; omega)
      (mem_Icc.mp (hsub a.property)).2
  choose k hklo hkhi using hex
  let f : S → Ioc (n/2) n := fun a => ⟨2^(k a)*a.val,by
    apply mem_Ioc.mpr
    have hl := hklo a
    have hh := hkhi a
    exact ⟨by omega,hh⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    have hh : 2^(k a)*a.val=2^(k b)*b.val := congrArg Subtype.val he
    apply Subtype.ext
    rcases comparable a.val b.val (k a) (k b) hh with hab | hba
    · exact ha a.val a.property b.val b.property hab
    · exact (ha b.val b.property a.val a.property hba).symm
  have hc := Fintype.card_le_of_injective f hf
  have hbound : S.card ≤ n-n/2 := by simpa using hc
  omega

end D8Div

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  exact D8Div.full
