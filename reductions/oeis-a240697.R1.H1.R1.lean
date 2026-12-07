import OMAReductions.R_oeis_a240697_R1

-- Reduction oeis-a240697.R1.H1.R1 of step oeis-a240697.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a240697_R1_H1_R1

-- An overlapping witness has a prescribed first prime and gives an explicit prime quartet.
def H1 : Prop := ∀ n p q : ℕ, p % 3 = 1 → q % 3 = 2 → p.Prime → (p+6).Prime →
  q.Prime → (q+6).Prime → p+q+6 = 2*n → ¬ (p+6 ≤ q ∨ q+6 ≤ p) →
  p = (if n%6=0 then n-5 else n-2) ∧
    ((n%6=0 ∧ (n-5).Prime ∧ (n-1).Prime ∧ (n+1).Prime ∧ (n+5).Prime) ∨
     (n%6=3 ∧ (n-4).Prime ∧ (n-2).Prime ∧ (n+2).Prime ∧ (n+4).Prime))

-- The unrestricted convolution only asks for one witness (the two pairs may overlap).
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n%3=0 → ∃ p q : ℕ, p%3=1 ∧ q%3=2 ∧
  p.Prime ∧ (p+6).Prime ∧ q.Prime ∧ (q+6).Prime ∧ p+q+6=2*n

-- Only at the explicit prime quartets do we need a second lower endpoint.
def H3 : Prop := ∀ n : ℕ, 12 ≤ n →
  ((n%6=0 ∧ (n-5).Prime ∧ (n-1).Prime ∧ (n+1).Prime ∧ (n+5).Prime) ∨
   (n%6=3 ∧ (n-4).Prime ∧ (n-2).Prime ∧ (n+2).Prime ∧ (n+4).Prime)) →
  ∃ p q : ℕ, p%3=1 ∧ q%3=2 ∧ p.Prime ∧ (p+6).Prime ∧ q.Prime ∧ (q+6).Prime ∧
    p+q+6=2*n ∧ p ≠ (if n%6=0 then n-5 else n-2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a240697_R1.H1 := by
  intro classify first second n hn he hf h3
  have h12 : 12 ≤ n := by
    by_contra! h
    interval_cases n <;> first | contradiction | omega | exact he (by decide) | exact hf (by decide)
  obtain ⟨p,q,hp3,hq3,hp,hp6,hq,hq6,hs⟩ := first n h12 h3
  by_cases hsep : p+6≤q ∨ q+6≤p
  · exact ⟨p,q,hp3,hq3,hp,hp6,hq,hq6,hsep,hs⟩
  obtain ⟨_,hex⟩ := classify n p q hp3 hq3 hp hp6 hq hq6 hs hsep
  obtain ⟨a,b,ha3,hb3,ha,ha6,hb,hb6,hs',hne⟩ := second n h12 hex
  exact ⟨a,b,ha3,hb3,ha,ha6,hb,hb6,by
    by_contra h'; exact hne (classify n a b ha3 hb3 ha ha6 hb hb6 hs' h').1,hs'⟩

end OMA.R_oeis_a240697_R1_H1_R1
