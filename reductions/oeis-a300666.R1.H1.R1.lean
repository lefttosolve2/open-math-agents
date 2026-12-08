import OMAReductions.R_oeis_a300666_R1

-- Reduction oeis-a300666.R1.H1.R1 of step oeis-a300666.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a300666_R1_H1_R1

/-- The subfamily x=a², y=2at+3t² has x+3y=(a+3t)² and already works modulo
every positive modulus for an input not divisible by 16. -/
def H1 : Prop := ∀ n : ℕ, ¬16 ∣ n → ∀ M : ℕ, 0 < M → ∃ a t z w : ℕ,
  a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD M]

/-- The remaining integral representation problem, restricted to fourth-power-free
inputs and given all the local representations by the first subfamily. -/
def H2 : Prop := ∀ n : ℕ, (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
  (¬ ∃ z w : ℕ, n=z^2+w^2) →
  (∀ M : ℕ, 0<M → ∃ a t z w : ℕ, a^4+(2*a*t+3*t^2)^2+z^2+w^2 ≡ n [MOD M]) →
  ∃ x y a b z w : ℕ, (x=a^2 ∨ y=2*a^2) ∧ x+3*y=b^2 ∧ x^2+y^2+z^2+w^2=n

theorem main : H1 → H2 → OMA.R_oeis_a300666_R1.H1 := by
  intro hloc hglobal n hn hns
  have rep (v : ℕ) (hpos : 0<v) (h16 : ¬16 ∣ v) :
      ∃ x y a b z w : ℕ, (x=a^2 ∨ y=2*a^2) ∧ x+3*y=b^2 ∧ x^2+y^2+z^2+w^2=v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hsum : ∃ z w : ℕ, v=z^2+w^2
      · obtain ⟨z,w,h⟩ := hsum
        exact ⟨0,0,0,0,z,w,Or.inl rfl,rfl,by simpa using h.symm⟩
      by_cases free : ∀ p : ℕ, p.Prime → ¬p^4 ∣ v
      · exact hglobal v free hsum (hloc v h16)
      push Not at free
      obtain ⟨p,hp,m,hm⟩ := free
      have hmp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hpos)
      have hp4 : 1 < p^4 := one_lt_pow₀ hp.one_lt (by decide)
      have hmv : m < v := hm ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hp4 hmp)
      have hm16 : ¬16 ∣ m := fun hd => h16 (hm ▸ dvd_mul_of_dvd_right hd _)
      obtain ⟨x,y,a,b,z,w,hc,hl,hs⟩ := ih m hmv hmp hm16
      refine ⟨p^2*x,p^2*y,p*a,p*b,p^2*z,p^2*w,?_,?_,?_⟩
      · rcases hc with h|h
        · exact Or.inl (by rw [h]; ring)
        · exact Or.inr (by rw [h]; ring)
      · linear_combination p^2*hl
      · rw [hm,← hs]; ring
  obtain ⟨x,y,a,b,z,w,hc,hl,hs⟩ := rep n (by by_contra! h; exact hn (by simp [show n=0 by omega])) hn
  refine ⟨z^2+w^2,Nat.eq_sq_add_sq_iff.mp ⟨z,w,rfl⟩,?_⟩
  rcases hc with rfl|rfl
  · left
    have hd : b^2-a^2=3*y := by omega
    refine ⟨a,b,by omega,hd ▸ dvd_mul_right 3 y,?_⟩
    rw [hd, Nat.mul_div_cancel_left _ (by decide : 0<3)]
    linear_combination hs
  · right
    refine ⟨a,b,by omega,?_⟩
    rw [show b^2-6*a^2=x by omega]
    linear_combination hs

end OMA.R_oeis_a300666_R1_H1_R1
