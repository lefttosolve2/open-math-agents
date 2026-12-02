import OMAStatements.S_arxiv_2203_11037

open Finset OMA.S_arxiv_2203_11037

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw h11 hz hr
  have haux (b : ℕ) : ∀ n m, n+m=b → 1 ≤ m → m ≤ n → 0 < Z n m := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro n m hb hm hmn
      by_cases h : (n,m)=(1,1)
      · cases h
        exact h11
      rw [hr n m hm hmn h]
      apply mul_pos (hw n m)
      by_cases hmn' : m<n
      · have hleft := ih (n-1+m) (by omega) (n-1) m rfl hm (by omega)
        by_cases h₂ : m=1
        · rw [hz n (m-1) (by omega),add_zero]
          exact hleft
        · exact add_pos hleft (ih (n+(m-1)) (by omega) n (m-1) rfl (by omega) (by omega))
      · rw [hz (n-1) m (by omega),zero_add]
        have hm' : 1 ≤ m-1 := by
          by_contra! hh
          apply h
          exact Prod.ext (by omega) (by omega)
        exact ih (n+(m-1)) (by omega) n (m-1) rfl hm' (by omega)
  have hpos (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : 0 < Z n m :=
    haux (n+m) n m rfl hm hmn
  refine ⟨hpos,?_,?_⟩
  · intro n m hm hmn
    have hl := (hpos (n-1) m (by omega) (by omega)).ne'
    have hv := (hpos n (m-1) (by omega) (by omega)).ne'
    have hd := (hpos (n-1) (m-1) (by omega) (by omega)).ne'
    have hn : (n,m) ≠ (1,1) := fun h => by have hh := congrArg Prod.snd h; simp at hh; omega
    constructor <;> unfold U V <;> rw [hr n m (by omega) hmn.le hn] <;>
      field_simp <;> ring
  · have h22 : Z 2 2 = w 2 2 * Z 2 1 := by
      rw [hr 2 2 (by omega) (by omega) (by decide)]
      change w 2 2*(Z 1 2+Z 2 1) = _
      rw [hz 1 2 (by omega),zero_add]
    let R (n : ℕ) : ℝ := ∏ i ∈ Icc 3 n, w i 1
    let S (n : ℕ) : ℝ := ∑ l ∈ Icc 2 n, R l * ∏ j ∈ Icc l n, w j 2
    have hR₂ : R 2 = 1 := by simp [R,Icc_eq_empty_of_lt (by decide : (2:ℕ)<3)]
    have hR (n : ℕ) (hn : 2 ≤ n) : R (n+1) = R n * w (n+1) 1 :=
      prod_Icc_succ_top (by omega) _
    have hrow1 (n : ℕ) (hn : 2 ≤ n) : Z n 1 = Z 2 1 * R n := by
      induction n, hn using Nat.le_induction with
      | base => rw [hR₂,mul_one]
      | succ n hn ih =>
        rw [hr (n+1) 1 (by omega) (by omega) (fun h => by have hh := congrArg Prod.fst h; simp at hh; omega)]
        simp only [Nat.add_sub_cancel,Nat.sub_self,hz (n+1) 0 (by omega),add_zero,hR n hn,ih]
        ring
    have hS (n : ℕ) (hn : 2 ≤ n) : S (n+1) = w (n+1) 2 * (S n + R (n+1)) := by
      change (∑ l ∈ Icc 2 (n+1), R l * ∏ j ∈ Icc l (n+1), w j 2) = _
      rw [sum_Icc_succ_top (by omega),Icc_self,prod_singleton]
      have he : (∑ l ∈ Icc 2 n, R l * ∏ j ∈ Icc l (n+1), w j 2) = S n * w (n+1) 2 := by
        dsimp only [S]
        rw [sum_mul]
        apply sum_congr rfl
        intro l hl
        rw [prod_Icc_succ_top (by have h := (mem_Icc.mp hl).2; omega),mul_assoc]
      rw [he]
      ring
    have hrow2 (n : ℕ) (hn : 2 ≤ n) : Z n 2 = Z 2 1 * S n := by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [h22]
        simp [S,hR₂,mul_comm]
      | succ n hn ih =>
        rw [hr (n+1) 2 (by omega) (by omega) (by simp)]
        change w (n+1) 2*(Z n 2+Z (n+1) 1) = _
        rw [ih,hrow1 (n+1) (by omega),hS n hn]
        ring
    intro k
    rw [Nat.add_comm 2 k,hrow2 (k+2) (by omega),h22]
    change Z 2 1 * S (k+2)/(w 2 2 * Z 2 1) = 1/w 2 2 * S (k+2)
    have he := (hpos 2 1 (by omega) (by omega)).ne'
    have hw₂ := (hw 2 2).ne'
    field_simp
