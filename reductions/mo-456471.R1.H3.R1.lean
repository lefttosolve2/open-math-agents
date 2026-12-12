import OMAReductions.R_mo_456471_R1

/-!
# Short odd itineraries with unbounded starting point

For two true bits, the word is forced to begin with a true bit
and its affine constant is x + 2^i. With three, the constant is
x^2 + 2^i*x + 2^j. Thus the number of words to consider is only
linear or quadratic in the number of halvings, respectively.

H1 and H2 are bounded tests on the length, without an input bound
on the odd integer in the cycle. H3 retains all longer cases and
all words containing at least four odd steps.
-/

namespace OMA.R_mo_456471_R1_H3_R1

def H1 : Prop := ∀ x l i : ℕ, Odd x → l ≤ 512 → ¬ 2 ∣ l →
    x^2 < 2^l → 2^l < (x+1)^2 → 0 < i → i < l →
    2^l - x^2 ∣ x + 2^i → x = 5 ∨ x = 181

def H2 : Prop := ∀ x l i j : ℕ, Odd x → l ≤ 96 → ¬ 3 ∣ l →
    x^3 < 2^l → 2^l < (x+1)^3 → 0 < i → i < j → j < l →
    2^l - x^3 ∣ x^2 + 2^i*x + 2^j → x = 5

def H3 : Prop := ∀ (x : ℕ) (w : List Bool), Odd x →
    let k := w.count true
    2 ≤ k → ¬ k ∣ w.length → x^k < 2^w.length → 2^w.length < (x+1)^k →
    (k = 2 → 512 < w.length) → (k = 3 → 96 < w.length) →
    let r := w.foldr (fun b (v : ℕ × ℕ) =>
      if b then (v.1*x, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
    (∃ n : ℕ, 1 < n ∧ Odd n ∧ r.1*n+r.2 = 2^w.length*n) → x = 5 ∨ x = 181

lemma decode (x : ℕ) (c : List Bool → ℕ × ℕ) (nil : c [] = (1,0))
    (zero : ∀ w, c (false::w) = ((c w).1,2*(c w).2))
    (one : ∀ w, c (true::w) = ((c w).1*x,(c w).1 + 2*(c w).2)) (w : List Bool) :
    (c w).1 = x^(w.count true) ∧
    (w.count true = 0 → (c w).2 = 0) ∧
    (w.count true = 1 → ∃ i < w.length, (c w).2 = 2^i) ∧
    (w.count true = 2 → ∃ i j, i < j ∧ j < w.length ∧ (c w).2 = 2^i*x + 2^j) := by
  induction w with
  | nil => simp [nil]
  | cons b w ih =>
    obtain ⟨a,d,e,f⟩ := ih
    cases b with
    | false =>
      simp only [zero,List.length_cons,List.count_cons]
      refine ⟨a,fun h => by rw [d h,mul_zero],fun h => ?_,fun h => ?_⟩
      · obtain ⟨i,hi,v⟩ := e h
        exact ⟨i+1,by omega,by rw [v,pow_succ']⟩
      obtain ⟨i,j,hij,hj,v⟩ := f h
      exact ⟨i+1,j+1,by omega,by omega,by rw [v,pow_succ',pow_succ' _ j];ring⟩
    | true =>
      simp only [one,List.length_cons,List.count_cons,BEq.rfl,↓reduceIte]
      refine ⟨by rw [a,pow_succ],fun h => by omega,fun h => ?_,fun h => ?_⟩
      · have v : w.count true = 0 := by omega
        exact ⟨0,by omega,by simp [a,d v,v]⟩
      have v : w.count true = 1 := by omega
      obtain ⟨j,hj,hc⟩ := e v
      exact ⟨0,j+1,by omega,by omega,by simp [a,v,hc,pow_succ']⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_456471_R1.H3 := by
  intro h₂ h₃ rem x w hx
  dsimp only
  intro k nd low high he
  by_cases g : (w.count true = 2 → 512 < w.length) ∧ (w.count true = 3 → 96 < w.length)
  · exact rem x w hx k nd low high g.1 g.2 he
  let c := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (v.1*x, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
  have form := decode x c rfl (fun _ => rfl) (fun _ => rfl)
  obtain ⟨n,hn,ho,v⟩ := he
  change (c w).1*n+(c w).2=2^w.length*n at v
  have d : 2^w.length-x^(w.count true) ∣ (c w).2 := by
    refine ⟨n,?_⟩
    rw [Nat.sub_mul,← (form w).1,← v,Nat.add_sub_cancel_left]
  cases w with
  | nil => simp at k
  | cons b w =>
    have a := (form w).1
    rw [List.length_cons] at g low high nd d v
    cases b with
    | false =>
      have odd : Odd (c w).1 := by rw [a];exact hx.pow
      change (c w).1*n+2*(c w).2=2^(w.length+1)*n at v
      rw [pow_succ',mul_assoc] at v
      have := Nat.odd_iff.mp (odd.mul ho)
      omega
    | true =>
      simp only [List.count_cons,BEq.rfl,↓reduceIte] at g low high nd d
      change 2^(w.length+1) - x^(w.count true+1) ∣ (c w).1 + 2*(c w).2 at d
      by_cases u : w.count true = 1
      · have hl : w.length+1 ≤ 512 := by omega
        obtain ⟨i,hi,r⟩ := (form w).2.2.1 u
        rw [a,u,pow_one,r,← pow_succ'] at d
        rw [u] at low high nd
        exact h₂ x (w.length+1) (i+1) hx hl nd low high (by omega) (by omega) d
      have u' : w.count true = 2 := by omega
      have hl : w.length+1 ≤ 96 := by omega
      obtain ⟨i,j,hij,hj,r⟩ := (form w).2.2.2 u'
      rw [a,u',r,mul_add] at d
      rw [u'] at low high nd
      left
      apply h₃ x (w.length+1) (i+1) (j+1) hx hl nd low high (by omega) (by omega) (by omega)
      rw [pow_succ' _ i,pow_succ' _ j, mul_assoc 2 _ x,add_assoc]
      exact d

end OMA.R_mo_456471_R1_H3_R1
