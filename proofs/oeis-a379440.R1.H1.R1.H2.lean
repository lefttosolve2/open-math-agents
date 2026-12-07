import OMAReductions.R_oeis_a379440_R1_H1_R1

/-!
The successors chosen by the greedy rule are distinct, hence eventually
larger than any fixed target. Take a predecessor p^(e+1) r² after this
cutoff by choosing r larger than every entry of the finite initial
history. The target p^e q is admissible there. If still unused, it would
bound the next term from above, contradicting the cutoff.
-/
namespace OMA.A379440Boundary
open OMA.S_oeis_a379440
open OMA.R_oeis_a379440_R1_H1_R1 (least term_head occurred pair_adm pair_fac)

private lemma past {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact fun _ h => h
  | succ d ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)

private lemma distinct_next : Function.Injective (fun k => next (terms k)) := by
  have prior {i j : ℕ} (h : i < j) : next (terms i) ≠ next (terms j) := by
    have hi : next (terms i) ∈ terms (i+1) := List.mem_cons_self
    have hj := past (show i+1 ≤ j by omega) hi
    exact fun eq => (least j).1.1 (eq ▸ hj)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (prior h eq).elim
  · exact h
  · exact (prior h eq.symm).elim

theorem boundary : OMA.R_oeis_a379440_R1_H1_R1.H2 := by
  intro p q hp hq hpq e he supply
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp distinct_next.nat_tendsto_atTop (p^e*q+1)
  obtain ⟨r,rb,hr⟩ := Nat.exists_infinite_primes ((terms N).sum+p+q+1)
  have rp : r ≠ p := by omega
  have rq : r ≠ q := by omega
  obtain ⟨n,hn,ha⟩ := supply r hr rp rq
  have big : r ≤ p^(e+1)*r^2 := Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _))
    ((dvd_pow_self r (by decide : 2 ≠ 0)).trans (dvd_mul_left _ _))
  have hn2 : 2 ≤ n := by
    by_contra! small
    have eq : n=1 := by omega
    subst n
    change 1=p^(e+1)*r^2 at ha
    have := hr.two_le
    omega
  let k := n-2
  have hx : (terms k).headD 0=p^(e+1)*r^2 := by
    rw [← term_head,show k+2=n by dsimp [k]; omega,ha]
  have late : N ≤ k := by
    by_contra! early
    have hmem : (terms k).headD 0 ∈ terms k := by cases k <;> simp [terms]
    have sm := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (past early.le hmem)
    rw [hx] at sm
    omega
  have ep : (p^(e+1)*r^2).factorization p=e+1 := by simp [pair_fac hp hr,rp.symm]
  have eq : (p^(e+1)*r^2).factorization q=0 := by simp [pair_fac hp hr,rq.symm,hpq.symm]
  have hd : p ∣ p^(e+1)*r^2 := (dvd_pow_self p (Nat.succ_ne_zero e)).trans (dvd_mul_right _ _)
  have ad : Adm ((terms k).headD 0) (p^e*q) := by
    rw [hx]
    simpa only [pow_one] using
      pair_adm (e := e) (f := 1) hp hq hpq he (by decide) hd (by rw [ep]; omega) (by rw [eq]; decide)
  by_cases seen : p^e*q ∈ terms k
  · exact occurred seen
  · have small := (least k).2 ⟨seen,ad⟩
    have large := hN k late
    change p^e*q+1 ≤ next (terms k) at large
    omega

end OMA.A379440Boundary

theorem OMA.solution : OMA.R_oeis_a379440_R1_H1_R1.H2 := OMA.A379440Boundary.boundary
