import OMAReductions.R_mo_388795_R2
import Mathlib.Tactic

/-! On width 50 the four possible residue classes become two explicit
15-tuples. Modulo 19 every parameter in the other two classes loses a
candidate. The periodicity and coprimality lemmas below are from the
upstream R2 reduction, whose helpers are private. -/
namespace OMA.R_mo_388795_R2_H1_R1
open OMA.S_mo_388795

private theorem periodic (n d : ℕ) (hd : 0 < d) : ((n ^ 2 - n + 4) / 2) % d = (((n%(2*d)) ^ 2 - (n%(2*d)) + 4) / 2) % d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n<2*d
    · rw [Nat.mod_eq_of_lt hlt]
    let b := n-2*d
    have he : n=b+2*d := by dsimp [b]; omega
    have hb : b<n := by dsimp [b]; omega
    have hsq : b≤b^2 := Nat.le_self_pow (by decide : 2≠0) b
    have hsq' : n≤n^2 := Nat.le_self_pow (by decide : 2≠0) n
    have heq : n^2-n+4 = (b^2-b+4)+2*(d*(2*b+2*d-1)) := by
      have h₁ := Nat.sub_add_cancel hsq
      have h₂ := Nat.sub_add_cancel hsq'
      have h₃ : 2*b+2*d-1+1 = 2*b+2*d := by omega
      rw [he] at h₂ ⊢
      nlinarith [congrArg (fun z : ℕ => 2*d*z) h₃]
    have shift : ((n ^ 2 - n + 4) / 2) = ((b ^ 2 - b + 4) / 2) + d*(2*b+2*d-1) := by rw [heq]; omega
    have per : n%(2*d)=b%(2*d) := by rw [he,Nat.add_mod_right]
    rw [shift,Nat.add_mul_mod_self_left,per,ih b hb]


private theorem gt17 {n : ℕ} (hn : 7 ≤ n) : 17 < ((n ^ 2 - n + 4) / 2) := by
  have hsq : n ≤ n^2 := Nat.le_self_pow (by decide : 2≠0) n
  have h : 34+n ≤ n^2 := by nlinarith [Nat.mul_le_mul hn (by omega : 6 ≤ n-1),Nat.sub_add_cancel (by omega : 1≤n)]
  omega

private theorem good30 {n : ℕ} (hn : 7≤n) (hp : (((n ^ 2 - n + 4) / 2)).Prime) : (((n ^ 2 - n + 4) / 2)).Coprime 30 := by
  have hh := gt17 hn
  apply hp.coprime_iff_not_dvd.mpr
  intro h; change ((n ^ 2 - n + 4) / 2) ∣ 2*3*5 at h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · have := Nat.le_of_dvd (by decide) h; omega

private theorem good510 {n : ℕ} (hn : 7≤n) (hp : (((n ^ 2 - n + 4) / 2)).Prime) : (((n ^ 2 - n + 4) / 2)).Coprime 510 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h; change ((n ^ 2 - n + 4) / 2) ∣ 30*17 at h
  rcases hp.dvd_mul.mp h with h|h
  · exact hp.coprime_iff_not_dvd.mp (good30 hn hp) h
  · have := Nat.le_of_dvd (by decide) h; have := gt17 hn; omega

private theorem cap (a r j : ℕ) (ha : 7 ≤ a) (hr : a%1020=r)
    (S : Finset ℕ)
    (table : (Finset.range 50).filter (fun u =>
      let n := (r+u)%1020
      ((n^2-n+4)/2).Coprime 510) = S)
    (count : S.card = 15) (mem : j∈S)
    (missing : ¬ (((a+j)^2-(a+j)+4)/2).Prime) : C a (a+49) ≤ 14 := by
  have bound : C a (a+49) ≤ (S.erase j).card := by
    apply Finset.card_le_card_of_injOn (fun n => n-a)
    · intro n hn
      obtain ⟨inside, prime⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp inside
      apply Finset.mem_erase.mpr
      refine ⟨fun eq => missing (by rw [show a+j=n by dsimp at eq; omega]; exact prime), ?_⟩
      rw [← table]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), ?_⟩
      have eq : (r+(n-a))%1020=n%1020 := by
        rw [← hr,Nat.mod_add_mod]; congr 1; omega
      rw [eq]
      have good := good510 (ha.trans lo) prime
      change Nat.gcd _ _ = 1 at good ⊢
      rw [Nat.gcd_comm, Nat.gcd_rec, ← periodic n 510 (by decide), ← Nat.gcd_rec, Nat.gcd_comm]
      exact good
    · intro n hn m hm eq
      have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      dsimp at eq; omega
  rw [Finset.card_erase_of_mem mem,count] at bound
  exact bound

private theorem loss19 (a r : ℕ) (ha : 306 ≤ a) (hr : a%1020=r) (S : Finset ℕ)
    (hits : ∀ u : Fin 19, ∃ j : Fin 50, j.val∈S ∧
      let n := (r+1020*u.val+j.val)%38
      ((n^2-n+4)/2)%19=0) :
    ∃ j ∈ S, ¬ (((a+j)^2-(a+j)+4)/2).Prime := by
  obtain ⟨j,hj,hit⟩ := hits ⟨(a/1020)%19,Nat.mod_lt _ (by decide)⟩
  refine ⟨j.val,hj,?_⟩
  intro hp
  have eq : (a+j.val)%38 = (r+1020*((a/1020)%19)+j.val)%38 := by omega
  have hd : 19 ∣ ((a+j.val)^2-(a+j.val)+4)/2 := by
    rw [Nat.dvd_iff_mod_eq_zero, periodic (a+j.val) 19 (by decide), eq]
    exact hit
  have high : 19 < ((a+j.val)^2-(a+j.val)+4)/2 := by
    have hsq := Nat.sub_add_cancel (Nat.le_self_pow (a := a+j.val) (by decide : 2≠0))
    have hbig : 40+(a+j.val) ≤ (a+j.val)^2 := by nlinarith [Nat.zero_le j.val]
    omega
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

def H1 : Prop := ∀ t : ℕ, ∃ j ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ),
  let n := 366 + 1020*t+j
  ¬ ((n^2-n+4)/2).Prime

def H2 : Prop := ∀ t : ℕ, ∃ j ∈ ({0,4,9,13,16,21,24,25,28,33,36,40,45,48,49} : Finset ℕ),
  let n := 606 + 1020*t+j
  ¬ ((n^2-n+4)/2).Prime

theorem main : H1 → H2 → OMA.R_mo_388795_R2.H1 := by
  intro h₁ h₂ a ha hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with hr|hr|hr|hr
  · let S : Finset ℕ := {0,1,4,9,13,16,21,24,25,28,33,36,45,48,49}
    obtain ⟨j,hj,miss⟩ := loss19 a 306 (by omega) hr S (by decide +kernel)
    exact cap a 306 j ha hr S (by decide +kernel) (by decide +kernel) hj miss
  · let S : Finset ℕ := {0,1,4,9,13,16,21,24,25,28,33,36,40,45,49}
    obtain ⟨j,hj,miss⟩ := h₁ (a/1020)
    change ¬ (((366+1020*(a/1020)+j)^2-(366+1020*(a/1020)+j)+4)/2).Prime at miss
    rw [show 366+1020*(a/1020)=a by omega] at miss
    exact cap a 366 j ha hr S (by decide +kernel) (by decide +kernel) hj miss
  · let S : Finset ℕ := {0,4,9,13,16,21,24,25,28,33,36,40,45,48,49}
    obtain ⟨j,hj,miss⟩ := h₂ (a/1020)
    change ¬ (((606+1020*(a/1020)+j)^2-(606+1020*(a/1020)+j)+4)/2).Prime at miss
    rw [show 606+1020*(a/1020)=a by omega] at miss
    exact cap a 606 j ha hr S (by decide +kernel) (by decide +kernel) hj miss
  · let S : Finset ℕ := {0,1,4,13,16,21,24,25,28,33,36,40,45,48,49}
    obtain ⟨j,hj,miss⟩ := loss19 a 666 (by omega) hr S (by decide +kernel)
    exact cap a 666 j ha hr S (by decide +kernel) (by decide +kernel) hj miss

end OMA.R_mo_388795_R2_H1_R1
