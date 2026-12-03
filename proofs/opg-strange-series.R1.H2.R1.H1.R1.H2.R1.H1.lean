import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

-- Parent reduction: @Oceanswave, PR #133059.
-- Own finite affine calculations and iterate composition.
-- The three unbounded descent assumptions remain open in H2.
open OMA.S_opg_strange_series

private def step (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 % 2 = 1 then (3*s.1,3*s.2+1) else (s.1/2,s.2/2)

private def safe : ℕ → (ℕ × ℕ) → Bool
  | 0, _ => true
  | j+1,s => decide (s.1 % 2 = 0 ∧ 1 < s.2) && safe j (step s)

private theorem step_eq (s : ℕ × ℕ) (h : s.1 % 2=0 ∧ 1<s.2) (q : ℕ) :
    f (s.1*q+s.2) = (step s).1*q+(step s).2 := by
  rcases s with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := h
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  have hm : (2*c*q+b)%2=b%2 := by simp [Nat.add_mod,Nat.mul_mod]
  have hn : 2*c*q+b≠1 := by omega
  simp only [f,if_neg hn,hm,step,Prod.fst,Prod.snd]
  split_ifs with ho
  · simp only [Prod.fst,Prod.snd,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · simp only [Prod.fst,Prod.snd]
    rw [Nat.mul_assoc,Nat.mul_add_div (by decide : 0<2)]
    simp

private theorem iter_eq (j : ℕ) (s : ℕ × ℕ) (h : safe j s=true) (q : ℕ) :
    f^[j] (s.1*q+s.2) = (step^[j] s).1*q+(step^[j] s).2 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have hh : (s.1%2=0 ∧ 1<s.2) ∧ safe j (step s)=true := by
      simpa only [safe,Bool.and_eq_true,decide_eq_true_eq] using h
    rw [Function.iterate_succ_apply,step_eq s hh.1]
    simpa only [Function.iterate_succ_apply] using ih (step s) hh.2

private theorem certificates :
    (safe 18 (1024,327)=true ∧ step^[18] (1024,327)=(6561,2105)) ∧
    (safe 18 (1024,359)=true ∧ step^[18] (1024,359)=(6561,2308)) ∧
    (safe 17 (1024,487)=true ∧ step^[17] (1024,487)=(2187,1043)) := by
  decide +kernel

private theorem affine (q : ℕ) :
    f^[18] (1024*q+327)=6561*q+2105 ∧
    f^[18] (1024*q+359)=6561*q+2308 ∧
    f^[17] (1024*q+487)=2187*q+1043 := by
  obtain ⟨⟨a,a'⟩,⟨b,b'⟩,⟨c,c'⟩⟩ := certificates
  have h1 := iter_eq 18 (1024,327) a q
  have h2 := iter_eq 18 (1024,359) b q
  have h3 := iter_eq 17 (1024,487) c q
  rw [a'] at h1
  rw [b'] at h2
  rw [c'] at h3
  exact ⟨h1,h2,h3⟩

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h n _ _ hmem
  obtain ⟨h327,h359,h487⟩ := h
  let q := n/1024
  have hrepr : n=1024*q+n%1024 := by dsimp [q];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with hmem | hmem | hmem
  · have heq : n=1024*q+327 := by omega
    obtain ⟨k,hk⟩ := h327 q
    refine ⟨k+18,?_⟩
    rw [Function.iterate_add_apply,heq]
    rw [(affine q).1]
    exact hk
  · have heq : n=1024*q+359 := by omega
    obtain ⟨k,hk⟩ := h359 q
    refine ⟨k+18,?_⟩
    rw [Function.iterate_add_apply,heq]
    rw [(affine q).2.1]
    exact hk
  · have heq : n=1024*q+487 := by omega
    obtain ⟨k,hk⟩ := h487 q
    refine ⟨k+17,?_⟩
    rw [Function.iterate_add_apply,heq]
    rw [(affine q).2.2]
    exact hk

