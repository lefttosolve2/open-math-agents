import OMAStatements.S_mo_456471

/-!
# A finite word and a narrow interval for each pair of counts

Pair every odd step with the halving immediately following it. A bit
records whether to multiply and add before the halving. Folding the
word backwards gives the numerator A*n+C of the resulting affine map.

H1 gives the exact integer test, including sufficiency: the equation
itself forces all intermediate parities. H2 locates the root
strictly between two consecutive integers for the corresponding
power of two. In H3 each pair (length, weight) has at most one
candidate x, and the weight cannot divide the length.
-/

namespace OMA.R_mo_456471_R1

open OMA.S_mo_456471

def H1 : Prop := ∀ x n : ℕ, Odd x → 1 < n → Odd n →
    ((∃ t : ℕ, 0 < t ∧ (step x)^[t] n = n) ↔
      ∃ w : List Bool, 0 < w.length ∧
        let r := w.foldr (fun b (v : ℕ × ℕ) =>
          if b then (v.1*x, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
        r.1*n+r.2 = 2^w.length*n)

def H2 : Prop := ∀ (x n : ℕ) (w : List Bool), Odd x → 1 < n → Odd n → 0 < w.length →
    let r := w.foldr (fun b (v : ℕ × ℕ) =>
      if b then (v.1*x, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
    r.1*n+r.2 = 2^w.length*n →
    let k := w.count true
    2 ≤ k ∧ ¬ k ∣ w.length ∧ x^k < 2^w.length ∧ 2^w.length < (x+1)^k

def H3 : Prop := ∀ (x : ℕ) (w : List Bool), Odd x →
    let k := w.count true
    2 ≤ k → ¬ k ∣ w.length → x^k < 2^w.length → 2^w.length < (x+1)^k →
    let r := w.foldr (fun b (v : ℕ × ℕ) =>
      if b then (v.1*x, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
    (∃ n : ℕ, 1 < n ∧ Odd n ∧ r.1*n+r.2 = 2^w.length*n) → x = 5 ∨ x = 181

lemma even_growth (x n t : ℕ) (hx : 0 < x) (he : Even x) (hn : Odd n) (ht : 0 < t) :
    n < (step x)^[t] n := by
  have grows (m : ℕ) (ho : Odd m) : m < step x m ∧ Odd (step x m) := by
    have h := Nat.odd_iff.mp ho
    rw [step,if_neg (by omega)]
    exact ⟨Nat.lt_succ_of_le (Nat.le_mul_of_pos_left m hx), (he.mul_right m).add_one⟩
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨a,b⟩ := grows n hn
    by_cases h : t = 0
    · simpa [h] using a
    exact a.trans (ih _ b (by omega))

theorem criterion (a : H1) (b : H2) : (type_of% @OMA.S_mo_456471.main) ↔ H3 := by
  constructor
  · intro h x w hx
    dsimp only
    intro hk hdiv hl hu he
    obtain ⟨n,hn,ho,eq⟩ := he
    have hw : 0 < w.length := by
      by_contra! h0
      have ht : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      simp at hk
    have hp : 0 < x := by have := Nat.odd_iff.mp hx;omega
    exact (h x hp).mp ⟨n,hn,ho,(a x n hx hn ho).mpr ⟨w,hw,eq⟩⟩
  intro h x hx
  constructor
  · rintro ⟨n,hn,ho,t,ht,eq⟩
    have odd : Odd x := by
      rcases Nat.even_or_odd x with he|he
      · exact False.elim ((even_growth x n t hx he ho ht).ne eq.symm)
      exact he
    obtain ⟨w,hw,v⟩ := (a x n odd hn ho).mp ⟨t,ht,eq⟩
    obtain ⟨hk,hd,hl,hu⟩ := b x n w odd hn ho hw v
    exact h x w odd hk hd hl hu ⟨n,hn,ho,v⟩
  rintro (rfl|rfl)
  · exact ⟨3,by decide,by decide,7,by decide,by decide +kernel⟩
  · exact ⟨27,by decide,by decide,17,by decide,by decide +kernel⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_456471.main := by
  intro a b c
  exact (criterion a b).mpr c

end OMA.R_mo_456471_R1
