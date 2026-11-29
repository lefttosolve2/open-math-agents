import OMAStatements.S_oeis_a118006

open OMA.S_oeis_a118006

private def score (a b : Fin 4) : ℕ :=
  (if a = 2 then 1 else 0) + (if b = 1 then 1 else 0)

private theorem image_parity : ∀ a : Fin 4, ∀ r : Fin 3,
    (image a r).val % 2 = (a.val + r.val) % 2 := by decide +kernel

private theorem score_first : ∀ a : Fin 4,
    score (image a 0) (image a 1) = (a.val + 1) % 2 := by decide +kernel

private theorem score_second : ∀ a : Fin 4,
    score (image a 1) (image a 2) = a.val % 2 := by decide +kernel

private theorem score_boundary : ∀ a b : Fin 4,
    score (image a 2) (image b 0) = score a b := by decide +kernel

private theorem middle : ∀ a : Fin 4, bit (image a 1) = 1 := by decide +kernel

private theorem edge : ∀ a b : Fin 4,
    bit (image a 2) + bit (image b 0) = (score a b : ℤ) := by decide +kernel

private theorem block_sum : ∀ a : Fin 4,
    bit (image a 2) + bit (image a 1) + bit (image a 0) - bit a = 1 := by decide +kernel

private theorem in_block (q : ℕ) (r : Fin 3) :
    symbol (3*q+r.val) = image (symbol q) r := by
  have hr := r.isLt
  by_cases hz : 3*q+r.val=0
  · have hq : q=0 := by omega
    have hval : r.val=0 := by omega
    have hr0 : r=0 := Fin.ext hval
    subst q
    subst r
    decide +kernel
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, 3*q+r.val=k+1 := ⟨3*q+r.val-1, by omega⟩
    rw [hk, symbol]
    have hd : (k+1)/3=q := by omega
    have hm : (⟨(k+1)%3, by omega⟩ : Fin 3)=r := Fin.ext (by dsimp; omega)
    rw [hd, hm]

private theorem block0 (q : ℕ) : symbol (3*q) = image (symbol q) 0 := by
  simpa using in_block q 0

private theorem block1 (q : ℕ) : symbol (3*q+1) = image (symbol q) 1 := in_block q 1

private theorem block2 (q : ℕ) : symbol (3*q+2) = image (symbol q) 2 := in_block q 2

private theorem symbol_parity (n : ℕ) : (symbol n).val % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      decide +kernel
    · let q := n/3
      let r : Fin 3 := ⟨n%3, by omega⟩
      have hr : n=3*q+r.val := by dsimp [q,r]; omega
      have hq : q<n := by dsimp [q]; omega
      have e := (congrArg symbol hr).trans (in_block q r)
      rw [e, image_parity]
      have eq := ih q hq
      omega

private theorem adjacent (n : ℕ) (hn : 0<n) :
    score (symbol (n-1)) (symbol n) = n%2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n/3
    have hq : n=3*q+n%3 := by dsimp [q]; omega
    rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with h | h | h
    · have hq0 : 0<q := by omega
      have hq_lt : q<n := by omega
      have h0 : n=3*q := by omega
      have hprev : n-1=3*(q-1)+2 := by omega
      rw [hprev, h0, block2, block0, score_boundary, ih q hq_lt hq0]
      omega
    · have h0 : n=3*q+1 := by omega
      have hprev : n-1=3*q := by omega
      rw [hprev, h0, block0, block1, score_first]
      have hpar := symbol_parity q
      omega
    · have h0 : n=3*q+2 := by omega
      have hprev : n-1=3*q+1 := by omega
      rw [hprev, h0, block1, block2, score_second, symbol_parity]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118006.main := by
  intro n
  by_cases hn : n<3
  · interval_cases n <;> decide +kernel
  · let q := n/3
    have hq : n=3*q+n%3 := by dsimp [q]; omega
    have hq0 : 0<q := by omega
    have hp := adjacent q hq0
    unfold leftCoefficient previous composed coefficient periodic
    rw [if_pos (by omega : 1≤n), if_pos (by omega : 2≤n), if_neg (by omega : n≠0)]
    rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with h | h | h
    · rw [if_neg (by omega : ¬ (2≤n ∧ (n-2)%3=0)),
        show n-1=3*(q-1)+2 by omega, show n-2=3*(q-1)+1 by omega,
        show n=3*q by omega, block2, block1, block0, middle]
      have hh := edge (symbol (q-1)) (symbol q)
      rw [hp] at hh
      split <;> omega
    · rw [if_neg (by omega : ¬ (2≤n ∧ (n-2)%3=0)),
        show n-1=3*q by omega, show n-2=3*(q-1)+2 by omega,
        show n=3*q+1 by omega, block0, block2, block1, middle]
      have hh := edge (symbol (q-1)) (symbol q)
      rw [hp] at hh
      split <;> omega
    · rw [if_pos (by omega : 2≤n ∧ (n-2)%3=0),
        show (n-2)/3=q by omega, show n-1=3*q+1 by omega, show n-2=3*q by omega,
        show n=3*q+2 by omega, block0, block1, block2, block_sum]
      split <;> omega