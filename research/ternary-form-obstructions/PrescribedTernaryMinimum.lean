import Mathlib

namespace TernaryObstructions.Prescribed

/-- A bounded modular two-square representation gives valuation exactly one.
Both coordinates at most p/2 suffice to keep the positive sum below p². -/
private theorem local_residues {p d : ℕ} (prime : p.Prime) (hp : 2<p) (hd : 0<d)
    (small : d<p) : ∃ a b : ℕ, p ∣ a^2+b^2+d ∧ ¬p^2 ∣ a^2+b^2+d := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,b,ab,bb,eq⟩ := Nat.sq_add_sq_modEq p (p-d)
  have div : p ∣ a^2+b^2+d := by
    apply Nat.modEq_zero_iff_dvd.mp
    have t := eq.add_right d
    rw [Nat.sub_add_cancel small.le] at t
    exact t.trans Nat.modulus_modEq_zero
  have ap : 2*a≤p := by omega
  have bp : 2*b≤p := by omega
  have aa := Nat.pow_le_pow_left ap 2
  have ba := Nat.pow_le_pow_left bp 2
  have low : 0<a^2+b^2+d := by omega
  have hi : a^2+b^2+d<p^2 := by nlinarith [Nat.mul_le_mul_left p hp.le]
  exact ⟨a,b,div,fun bad => (not_le_of_gt hi) (Nat.le_of_dvd low bad)⟩

private theorem local_exclusion {p d a b X Y : ℕ} (prime : p.Prime) (inert : p%4=3)
    (hd : 0<d) (lo : p∣a^2+b^2+d) (hi : ¬p^2 ∣ a^2+b^2+d)
    (hx : X ≡ a [MOD p^2]) (hy : Y ≡ b [MOD p^2]) :
    ¬∃ u v : ℕ, X^2+Y^2+d=u^2+v^2 := by
  let r := X^2+Y^2+d
  have cong : r ≡ a^2+b^2+d [MOD p^2] := ((hx.pow 2).add (hy.pow 2)).add_right d
  have pr : p∣r := (cong.dvd_iff (dvd_pow_self p (by decide : 2≠0))).mpr lo
  have notSq : ¬p^2 ∣ r := fun h => hi ((cong.dvd_iff (dvd_refl _)).mp h)
  have nz : r≠0 := by dsimp [r];omega
  have facPos := prime.factorization_pos_of_dvd nz pr
  have facLow := mt (prime.pow_dvd_iff_le_factorization nz).mpr notSq
  have one : padicValNat p r=1 := by rw [←Nat.factorization_def _ prime];omega
  intro sum
  have even := Nat.eq_sq_add_sq_iff.mp sum p (Nat.mem_primeFactors.mpr ⟨prime,pr,nz⟩) inert
  change Even (padicValNat p r) at even
  rw [one] at even
  obtain ⟨j,hj⟩ := even
  omega

private def Controlled (T stop M a b : ℕ) : Prop :=
  ∀ X Y : ℕ, X ≡ a [MOD M] → Y ≡ b [MOD M] →
    X%8=1 ∧ Y%8=1 ∧ ∀ z<stop, ¬∃ u v : ℕ,
      X^2+Y^2+125*T^2=u^2+v^2+125*z^2

private theorem build (T j : ℕ) (hj : j≤T) :
    ∃ M a b : ℕ, 0<M ∧ Controlled T j M a b := by
  induction j with
  | zero =>
    refine ⟨8,1,1,by decide,?_⟩
    intro X Y hx hy
    exact ⟨hx,hy,by omega⟩
  | succ j ih =>
    obtain ⟨M,a,b,pos,prior⟩ := ih (by omega)
    let d := 125*T^2-125*j^2
    have strict := Nat.pow_lt_pow_left (show j<T by omega) (by decide : 2≠0)
    have gap : 0<d := by dsimp [d];omega
    obtain ⟨p,more,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (M+d+3)
      (by decide : 4≠0) (by decide : Nat.Coprime 3 4)
    have inert : p%4=3 := cong
    obtain ⟨u,v,lo,hi⟩ := local_residues prime (by omega) gap (by omega)
    have cp : M.Coprime (p^2) := by
      apply Nat.Coprime.pow_right
      exact (prime.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬p≤M) (Nat.le_of_dvd pos h))).symm
    let A := Nat.chineseRemainder cp a u
    let B := Nat.chineseRemainder cp b v
    refine ⟨M*p^2,A.val,B.val,Nat.mul_pos pos (pow_pos prime.pos _),?_⟩
    intro X Y hx hy
    have ox := (hx.of_dvd (dvd_mul_right M (p^2))).trans A.property.1
    have oy := (hy.of_dvd (dvd_mul_right M (p^2))).trans B.property.1
    obtain ⟨rx,ry,old⟩ := prior X Y ox oy
    refine ⟨rx,ry,?_⟩
    intro z hz rep
    by_cases earlier : z<j
    · exact old z earlier rep
    · have eq : z=j := by omega
      subst z
      have xx := (hx.of_dvd (dvd_mul_left (p^2) M)).trans A.property.2
      have yy := (hy.of_dvd (dvd_mul_left (p^2) M)).trans B.property.2
      apply local_exclusion prime inert gap lo hi xx yy
      obtain ⟨x,y,represented⟩ := rep
      exact ⟨x,y,by dsimp [d];omega⟩

/-- Every odd positive integer is the least third coordinate of arbitrarily
large represented integers congruent to seven modulo eight. -/
theorem arbitrary_odd_minimum (T : ℕ) (odd : Odd T) (bound : ℕ) :
    ∃ n>bound, n%8=7 ∧ (∃ x y : ℕ, n=x^2+y^2+125*T^2) ∧
      ∀ u v z : ℕ, n=u^2+v^2+125*z^2 → T≤z := by
  obtain ⟨M,a,b,pos,ctrl⟩ := build T T le_rfl
  let X := M*(bound+1)+a
  let n := X^2+b^2+125*T^2
  have xx : X ≡ a [MOD M] := by simp [X,Nat.ModEq]
  obtain ⟨rx,ry,earlier⟩ := ctrl X b xx (Nat.ModEq.refl _)
  have xb : bound<X := by have := Nat.mul_le_mul_right (bound+1) pos; dsimp [X];omega
  have sq : X≤X^2 := Nat.le_self_pow (by decide) _
  have eight : T^2%8=1 := by
    rw [Nat.pow_mod]
    have oe := Nat.odd_iff.mp odd
    have cases : T%8=1 ∨ T%8=3 ∨ T%8=5 ∨ T%8=7 := by omega
    rcases cases with h|h|h|h <;> rw [h]
  have residue : n%8=7 := by
    have ex : X ≡ 1 [MOD 8] := rx
    have ey : b ≡ 1 [MOD 8] := ry
    have et : T^2 ≡ 1 [MOD 8] := eight
    have combined := ((ex.pow 2).add (ey.pow 2)).add (et.mul_left 125)
    exact combined.trans (by decide : 1^2+1^2+125*1 ≡ 7 [MOD 8])
  refine ⟨n,by dsimp [n];omega,residue,⟨X,b,rfl⟩,?_⟩
  intro u v z rep
  by_contra! less
  exact earlier z less ⟨u,v,rep⟩

end TernaryObstructions.Prescribed
