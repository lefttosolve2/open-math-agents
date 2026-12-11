import OMAReductions.R_oeis_a096303_R1
import Mathlib

-- Reduction oeis-a096303.R1.H2.R2 of step oeis-a096303.R1.H2
-- Credit: @kumagi. The original tail reduction is by @goldjoshua81-dev.
-- The digit estimates and one-bit translation below are from @Aeronix-Liu,
-- https://github.com/lefttosolve2/open-math-agents/pull/221366 .
-- The varying drift, iterated lifting, and finite certificate are new here.

namespace OMA.R_oeis_a096303_R1_H2_R2
open OMA.S_oeis_a096303
private lemma grow {n : ℕ} (h : 0 < n) : n < step n := by
  have last := Nat.getLast_digit_ne_zero 2 h.ne'
  have mem := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr h.ne' : Nat.digits 2 n ≠ [])
  have le := List.le_sum_of_mem mem
  unfold step
  omega

private lemma digit_bound {n k : ℕ} (h : n < 2^k) : (Nat.digits 2 n).sum ≤ k := by
  have bound (L : List ℕ) (hl : ∀ d ∈ L, d < 2) : L.sum ≤ L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      have tail := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons,List.length_cons]
      omega
  exact (bound _ (fun _ hx => Nat.digits_lt_base (by decide) hx)).trans
    ((Nat.digits_length_le_iff (by decide) n).mpr h)

private lemma shift (k x : ℕ) (hx : x < 2^k) :
    step (2^k+x) = 2^k+(step x+1) := by
  let l := Nat.digitsAppend 2 k x
  have len : l.length = k := Nat.length_digitsAppend (by decide) _ hx
  have val : Nat.ofDigits 2 l = x := by simp [l,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
  have digits : ∀ u ∈ l++[1], u < 2 := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact Nat.lt_of_mem_digitsAppend (by decide) k u h
    · simp only [List.mem_singleton] at h
      omega
  have eq := Nat.sum_digits_ofDigits_eq_sum (b:=2) (l:=(l++[1]).length) (L:=l++[1]) (by decide) ⟨rfl,digits⟩
  have sumL : l.sum = (Nat.digits 2 x).sum := by
    simp only [l,Nat.digitsAppend,List.sum_append_nat,List.sum_replicate,nsmul_zero,add_zero]
  rw [Nat.ofDigits_append,val,len,Nat.ofDigits_singleton,mul_one,List.sum_append_nat,sumL] at eq
  change (Nat.digits 2 (x+2^k)).sum = (Nat.digits 2 x).sum+1 at eq
  unfold step
  rw [Nat.add_comm (2^k) x,eq]
  omega

/-- At drift c, the first overshoot at 2^k is less than k+c. For c=0 the
zero seed is stationary, which is why eligibility is stated as 0<n+c. -/
private theorem cross (c k n : ℕ) (pos : 0<n+c) (small : n<2^k) :
    ∃ i x : ℕ, x<k+c ∧ (fun u => step u+c)^[i] n=2^k+x := by
  have up : n<step n+c := by
    by_cases hn : n=0
    · subst n;simp [step] at *;omega
    · have := grow (Nat.pos_of_ne_zero hn);omega
  by_cases h : step n+c<2^k
  · obtain ⟨i,x,hx,eq⟩ := cross c k (step n+c) (by omega) h
    exact ⟨i+1,x,hx,by simpa only [Function.iterate_succ_apply] using eq⟩
  · have gap := digit_bound small
    refine ⟨1,step n+c-2^k,?_,?_⟩
    · unfold step at *
      omega
    · rw [Function.iterate_one]
      omega
termination_by 2^k-n

private theorem translate (c k j x : ℕ) (hz : (fun u => step u+(c+1))^[j] x<2^k) :
    (fun u => step u+c)^[j] (2^k+x)=2^k+(fun u => step u+(c+1))^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hz ⊢
    rw [Function.iterate_succ_apply']
    have h : (fun u => step u+(c+1))^[j] x<2^k := by
      change ((fun u => step u+(c+1))^[j] x) + (Nat.digits 2 ((fun u => step u+(c+1))^[j] x)).sum + (c+1)<2^k at hz
      omega
    rw [ih h,shift _ _ h];omega

theorem promote (c k z : ℕ) (hz : z<2^k)
    (sync : ∀ x<k+c, ∃ i : ℕ, (fun u => step u+(c+1))^[i] x=z) :
    ∀ n<2^k, 0<n+c → ∃ i : ℕ, (fun u => step u+c)^[i] n=2^k+z := by
  intro n hn hpos
  obtain ⟨i,x,hx,hi⟩ := cross c k n hpos hn
  obtain ⟨j,hj⟩ := sync x hx
  exact ⟨j+i,by rw [Function.iterate_add_apply,hi,translate c k j x (hj.symm ▸ hz),hj]⟩

private theorem twice_lt_pow {b : ℕ} (hb : 3≤b) : 2*b < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [pow_succ];omega

/-- Each level doubles the synchronized range of the exponential tower
relative to its displayed top. The same common meeting point works for all
seeds in that range, with the zero seed excluded only at drift zero. -/
theorem tower_lift (D B : ℕ) (db : D≤B) (hb : 3≤B)
    (base : ∃ z<2^(B+1), ∀ x<2*B, ∃ i : ℕ, (fun u => step u+D)^[i] x=z)
    (r : ℕ) (hr : r≤D) :
    let A := (fun u : ℕ => 2^u)^[r] B
    ∃ z<2^(A+1), ∀ x<2*A, 0<x+(D-r) →
      ∃ i : ℕ, (fun u => step u+(D-r))^[i] x=z := by
  induction r with
  | zero =>
    obtain ⟨z,hz,all⟩ := base
    exact ⟨z,hz,fun x hx _ => all x hx⟩
  | succ r ih =>
    let A := (fun u : ℕ => 2^u)^[r] B
    have hBA : B≤A := by
      dsimp [A]
      exact Function.id_le_iterate_of_id_le (fun n => (Nat.lt_two_pow_self (n:=n)).le) r B
    obtain ⟨z,hz,hmerge⟩ := ih (by omega)
    change z<2^(A+1) at hz
    change ∀ x<2*A, 0<x+(D-r) → ∃ i, (fun u => step u+(D-r))^[i] x=z at hmerge
    let c := D-(r+1)
    have hc : D-r=c+1 := by dsimp [c];omega
    have cap := promote c (A+1) z hz (by
      intro x hx
      rw [←hc]
      exact hmerge x (by omega) (by omega))
    rw [Function.iterate_succ_apply']
    change ∃ w<2^(2^A+1), ∀ x<2*2^A, 0<x+c → ∃ i, (fun u => step u+c)^[i] x=w
    refine ⟨2^(A+1)+z,?_,?_⟩
    · have small := twice_lt_pow (b := 2^A) (by
        have := twice_lt_pow (b := A) (by omega);omega)
      rw [pow_succ] at hz ⊢
      omega
    · intro x hx hxpos;exact cap x (by rw [pow_succ];omega) hxpos

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem cert57 : ∀ x<2*57, ∃ i : ℕ, (fun u => step u+57)^[i] x=6145 := by
  let ts : List ℕ := [97, 97, 97, 97, 97, 97, 97, 96, 97, 96, 97, 96, 96, 96, 96, 97, 96, 97, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 95, 95, 96, 96, 95, 95, 95, 95, 96, 96, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95]
  have h : ∀ x : Fin 114, (fun u => step u+57)^[ts.getD x.val 0] x.val = 6145 := by
    dsimp only [ts]
    decide +kernel
  exact fun x hx => ⟨_,h ⟨x,hx⟩⟩

/-- All positive seeds in this range reach one common integer. -/
theorem synchronized57 : ∃ z : ℕ, ∀ n : ℕ, 0<n →
    n<2*((fun u : ℕ => 2^u)^[57] 57) → ∃ i, step^[i] n=z := by
  obtain ⟨z,_,h⟩ := tower_lift 57 57 (by decide) (by decide) ⟨6145,by decide,cert57⟩ 57 (by decide)
  simp only [Nat.sub_self,Nat.add_zero] at h
  exact ⟨z,fun n hn hb => h n hb hn⟩

/-- At unbounded positive drifts, all adjacent seeds of the short initial
window have intersecting forward orbits. -/
def H1 : Prop := ∀ b : ℕ, ∃ c≥b, ∀ x : ℕ, x+1<2*c →
    ∃ i j : ℕ, (fun u => step u+c)^[i] x=(fun u => step u+c)^[j] (x+1)

/-- For large drifts, adjacent seeds of this window whose orbits intersect
already intersect below the displayed exponential bound. -/
def H2 : Prop := ∃ b : ℕ, ∀ c≥b, ∀ x : ℕ, x+1<2*c →
    (∃ i j : ℕ, (fun u => step u+c)^[i] x=(fun u => step u+c)^[j] (x+1)) →
    ∃ i j : ℕ, (fun u => step u+c)^[i] x=(fun u => step u+c)^[j] (x+1) ∧
      (fun u => step u+c)^[i] x<2^(c+1)

private theorem follows {f : ℕ → ℕ} {x a b i j : ℕ} (h : i≤j)
    (ha : f^[i] x=a) (hb : f^[j] x=b) : ∃ k, f^[k] a=b := by
  exact ⟨j-i,by rw [←ha,←Function.iterate_add_apply,show j-i+i=j by omega,hb]⟩

private theorem via {f : ℕ → ℕ} {x a b : ℕ} (h : ∃ i, f^[i] x=a)
    (h' : ∃ j, f^[j] a=b) : ∃ k, f^[k] x=b := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨j+i,by rw [Function.iterate_add_apply,hi,hj]⟩

private theorem common (f : ℕ → ℕ) (m L : ℕ) (hL : 0<L)
    (pairs : ∀ x < m, ∃ i j : ℕ, f^[i] x=f^[j] (x+1) ∧ f^[i] x<L) :
    ∃ z<L, ∀ x ≤ m, ∃ i, f^[i] x=z := by
  induction m with
  | zero =>
    refine ⟨0,hL,fun x hx => ⟨0,?_⟩⟩
    simpa only [Function.iterate_zero, id_eq] using Nat.eq_zero_of_le_zero hx
  | succ m ih =>
    obtain ⟨z,hz,all⟩ := ih (fun x hx => pairs x (by omega))
    obtain ⟨a,ha⟩ := all m le_rfl
    obtain ⟨i,j,hij,hl⟩ := pairs m (by omega)
    by_cases h : a ≤ i
    · refine ⟨f^[i] m,hl,fun x hx => ?_⟩
      rcases Nat.eq_or_lt_of_le hx with he|lt
      · subst x;exact ⟨j,hij.symm⟩
      · exact via (all x (by omega)) (follows h ha rfl)
    · refine ⟨z,hz,fun x hx => ?_⟩
      rcases Nat.eq_or_lt_of_le hx with he|lt
      · subst x;exact via ⟨j,hij.symm⟩ (follows (by omega : i ≤ a) rfl ha)
      · exact all x (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a096303_R1.H2 := by
  intro qual quant n hn
  obtain ⟨b,speed⟩ := quant
  obtain ⟨c,hc,adj⟩ := qual (max n (max b 3))
  have hnc : n≤c := le_trans (le_max_left ..) hc
  have hbc : b≤c := le_trans (le_max_left ..) (le_trans (le_max_right ..) hc)
  have hc3 : 3≤c := le_trans (le_max_right ..) (le_trans (le_max_right ..) hc)
  obtain ⟨z,hz,all⟩ := common (fun u => step u+c) (2*c-1) (2^(c+1)) (by positivity)
    (fun x hx => speed c hbc x (by omega) (adj x (by omega)))
  obtain ⟨w,_,hw⟩ := tower_lift c c le_rfl hc3 ⟨z,hz,fun x hx => all x (by omega)⟩ c le_rfl
  simp only [Nat.sub_self,Nat.add_zero] at hw
  have ht : c≤(fun u : ℕ => 2^u)^[c] c :=
    Function.id_le_iterate_of_id_le (fun n => (Nat.lt_two_pow_self (n:=n)).le) c c
  obtain ⟨i,hi⟩ := hw n (by omega) (by omega)
  obtain ⟨j,hj⟩ := hw 1 (by omega) (by decide)
  exact ⟨i,j,hi.trans hj.symm⟩

end OMA.R_oeis_a096303_R1_H2_R2
