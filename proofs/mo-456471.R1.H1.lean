import OMAReductions.R_mo_456471_R1

namespace CollatzBits

open OMA.S_mo_456471

private def code (x : ℕ) (w : List Bool) : ℕ × ℕ :=
  w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (v.1*x, v.1+2*v.2) else (v.1,2*v.2)) (1,0)

private theorem odd_a {x : ℕ} (hx : Odd x) (w : List Bool) : Odd (code x w).1 := by
  induction w with
  | nil => exact odd_one
  | cons b w ih =>
    cases b
    · exact ih
    · exact ih.mul hx

private theorem split_step {x u m : ℕ} (hx : Odd x) {w : List Bool}
    (h : (code x w).1 * u + 2*(code x w).2 = 2*(2^w.length*m)) :
    u%2=0 ∧ (code x w).1*(u/2)+(code x w).2=2^w.length*m := by
  have hh : (code x w).1 * u % 2 = 0 := by omega
  rw [Nat.mul_mod,Nat.odd_iff.mp (odd_a hx w),one_mul,Nat.mod_mod] at hh
  refine ⟨hh,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  have hu := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hh)
  rw [mul_add, mul_left_comm 2,hu]
  exact h

private theorem forward {x m : ℕ} (hx : Odd x) (hm : Odd m) (t n : ℕ)
    (h : (step x)^[t] n = m) :
    ∃ w : List Bool, (0 < t → 0 < w.length) ∧
      (code x w).1*n+(code x w).2 = 2^w.length*m := by
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    cases t with
    | zero =>
      change n=m at h
      exact ⟨[],by omega,by simp [code,h]⟩
    | succ t =>
      rw [Function.iterate_succ_apply,step] at h
      split at h
      · next e =>
        obtain ⟨w,_,v⟩ := ih t (by omega) _ h
        refine ⟨false::w,fun _ => by simp,?_⟩
        change (code x w).1*n+2*(code x w).2=2^(w.length+1)*m
        have u : 2*(n/2) = n := by omega
        rw [pow_succ',mul_assoc 2,← v,mul_add,mul_left_comm 2,u]
      · next e =>
        have hu : (x*n+1)%2=0 := by
          have hn : n%2=1 := by omega
          rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp hx,hn]
        cases t with
        | zero =>
          change x*n+1=m at h
          have := Nat.odd_iff.mp hm
          omega
        | succ t =>
          rw [Function.iterate_succ_apply,step,if_pos hu] at h
          obtain ⟨w,_,v⟩ := ih t (by omega) _ h
          refine ⟨true::w,fun _ => by simp,?_⟩
          change (code x w).1*x*n+((code x w).1+2*(code x w).2) = 2^(w.length+1)*m
          have u : 2*((x*n+1)/2) = x*n+1 := by omega
          rw [pow_succ',mul_assoc 2,← v,mul_add,mul_left_comm 2,u]
          ring

private theorem backward {x m : ℕ} (hx : Odd x) (w : List Bool) (n : ℕ)
    (h : (code x w).1*n+(code x w).2 = 2^w.length*m) :
    ∃ t : ℕ, (0 < w.length → 0 < t) ∧ (step x)^[t] n = m := by
  induction w generalizing n with
  | nil =>
    simp [code] at h
    exact ⟨0,by simp,h⟩
  | cons b w ih =>
    rw [List.length_cons,pow_succ',mul_assoc] at h
    cases b with
    | false =>
      change (code x w).1*n+2*(code x w).2=2*(2^w.length*m) at h
      obtain ⟨e,v⟩ := split_step hx h
      obtain ⟨t,_,ht⟩ := ih _ v
      refine ⟨t+1,fun _ => by omega,?_⟩
      rw [Function.iterate_succ_apply,step,if_pos e,ht]
    | true =>
      change (code x w).1*x*n+((code x w).1+2*(code x w).2)=2*(2^w.length*m) at h
      rw [← add_assoc,mul_assoc,← mul_add_one] at h
      obtain ⟨e,v⟩ := split_step hx h
      have hn : n%2≠0 := by
        intro f
        rw [Nat.add_mod,Nat.mul_mod,f] at e
        norm_num at e
      obtain ⟨t,_,ht⟩ := ih _ v
      refine ⟨t+2,fun _ => by omega,?_⟩
      rw [Function.iterate_succ_apply,step,if_neg hn,Function.iterate_succ_apply,step,if_pos e,ht]

end CollatzBits

open CollatzBits

theorem OMA.solution : OMA.R_mo_456471_R1.H1 := by
  intro x n hx _ hn
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨w,u,v⟩ := forward hx hn t n h
    exact ⟨w,u ht,v⟩
  rintro ⟨w,hw,h⟩
  obtain ⟨t,u,v⟩ := backward (m:=n) hx w n h
  exact ⟨t,u hw,v⟩
