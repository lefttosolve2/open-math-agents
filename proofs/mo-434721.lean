import OMAStatements.S_mo_434721

open OMA.S_mo_434721

namespace OMA.X_mo_434721

private theorem pow_bound {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : n ≤ 2^r := by
  obtain ⟨h0,hr,hinc,hstep⟩ := h
  have hm : ∀ j ≤ r, ∀ i ≤ j, a i ≤ a j := by
    intro j
    induction j with
    | zero =>
      intro hj i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      intro hj i hi
      by_cases he : i=j+1
      · simp [he]
      · exact (ih (by omega) i (by omega)).trans (hinc j (by omega)).le
  have hb : ∀ i ≤ r, a i ≤ 2^i := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro hi
      obtain ⟨j,k,hk,hj,he⟩ := hstep (i+1) (by omega) hi
      have hj' : j ≤ i := by omega
      have h₁ := hm i (by omega) j hj'
      have h₂ := hm i (by omega) k (hk.trans hj')
      rw [he,pow_succ]
      linarith [ih (by omega)]
  exact hr ▸ hb r le_rfl

private theorem lower {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  by_cases hn : n=0
  · simp [hn]
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.pow_log_le_self 2 hn).trans (pow_bound h))

private theorem shortest {n : ℕ} (hn : 1 ≤ n) : ∃ a, IsAddChain n (chainLength n) a := by
  change sInf {r | ∃ a, IsAddChain n r a} ∈ {r | ∃ a, IsAddChain n r a}
  apply Nat.sInf_mem
  refine ⟨n-1,fun i => i+1,by simp,by dsimp; omega,fun i hi => by dsimp; omega,?_⟩
  intro i h₁ h₂
  exact ⟨i-1,0,by omega,by omega,by dsimp; omega⟩

private theorem power_eq {n : ℕ} (hn : 1 ≤ n) :
    chainLength n = Nat.log 2 n ↔ ∃ e, n = 2^e := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := shortest hn
    refine ⟨Nat.log 2 n,le_antisymm ?_ (Nat.pow_log_le_self 2 (by omega))⟩
    simpa only [h] using pow_bound ha
  · rintro ⟨e,rfl⟩
    rw [Nat.log_pow (by decide)]
    apply le_antisymm
    · apply Nat.sInf_le (show ∃ a, IsAddChain (2^e) e a from ?_)
      refine ⟨fun i => 2^i,by simp,rfl,fun i _ => pow_lt_pow_right₀ (by decide) (by omega),?_⟩
      intro i hi h
      refine ⟨i-1,i-1,le_rfl,by omega,?_⟩
      change 2^i = 2^(i-1) + 2^(i-1)
      nth_rw 1 [show i=(i-1)+1 by omega]
      rw [pow_succ,Nat.mul_two]
    · obtain ⟨a,ha⟩ := shortest hn
      simpa only [Nat.log_pow (by decide : 1 < (2:ℕ))] using lower ha

end OMA.X_mo_434721

open OMA.X_mo_434721

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨fun _ _ _ h => lower h,fun _ => power_eq,?_⟩
  intro e f hf
  let n := 2^e+2^f
  have hn' : 2^e < n := Nat.lt_add_of_pos_right (pow_pos (by decide) _)
  have hn : 1 ≤ n := (Nat.zero_le _).trans_lt hn'
  have hl : Nat.log 2 n = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow hn'.le
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add_left (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hf) _
  change chainLength n = Nat.log 2 n+1
  rw [hl]
  apply le_antisymm
  · apply Nat.sInf_le (show ∃ a, IsAddChain n (e+1) a from ?_)
    let a (i : ℕ) := if i ≤ e then 2^i else n
    refine ⟨a,by simp [a],by simp [a],?_,?_⟩
    · intro i hi
      by_cases h : i<e
      · rw [show a i = 2^i from if_pos h.le,show a (i+1) = 2^(i+1) from if_pos (by omega)]
        exact pow_lt_pow_right₀ (by decide) (by omega)
      · have he : i=e := by omega
        subst i
        simpa [a] using hn'
    · intro i h₁ h₂
      by_cases he : i≤e
      · refine ⟨i-1,i-1,le_rfl,by omega,?_⟩
        simp only [a,if_pos he,if_pos (show i-1 ≤ e by omega)]
        nth_rw 1 [show i=(i-1)+1 by omega]
        rw [pow_succ,Nat.mul_two]
      · have he' : i=e+1 := by omega
        subst i
        refine ⟨e,f,hf.le,by omega,?_⟩
        simp [a,hf.le,n]
  · obtain ⟨a,ha⟩ := shortest hn
    have hb := lower ha
    rw [hl] at hb
    by_contra! h
    have hp : chainLength n = Nat.log 2 n := by omega
    obtain ⟨k,hk⟩ := (power_eq hn).mp hp
    have he : k=e := by simpa [hk,Nat.log_pow (by decide : 1 < (2:ℕ))] using hl
    exact (ne_of_gt hn') (he ▸ hk)
