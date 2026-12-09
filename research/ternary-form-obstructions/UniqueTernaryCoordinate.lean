import Mathlib

/-!
# A unique prescribed third coordinate in a finite window

We represent n as X² + Y² + 125T². For each other tested z we force
X² + Y² + 125T² to agree with 125z² modulo a fresh inert prime p but disagree
modulo p². Either sign of T²−z² is allowed. When the initial coordinate pair
happens to give agreement modulo p², changing a nonzero coordinate by p fixes it.
-/
namespace TernaryObstructions.Prescribed

private theorem bump {a b A B p : ℕ} (pp : p.Prime) (two : 2<p) (pos : 0<a) (small : a<p)
    (eq : a^2+b^2+A ≡ B [MOD p^2]) : ¬(a+p)^2+b^2+A ≡ B [MOD p^2] := by
  intro bad
  have ident : (a+p)^2+b^2+A = (a^2+b^2+A) + p*(2*a+p) := by ring
  rw [ident] at bad
  have delta := Nat.ModEq.add_left_cancel' (a^2+b^2+A)
    (show (a^2+b^2+A)+p*(2*a+p) ≡ (a^2+b^2+A)+0 [MOD p^2] by simpa using bad.trans eq.symm)
  have dvd := Nat.modEq_zero_iff_dvd.mp delta
  rw [sq] at dvd
  have d := Nat.dvd_of_mul_dvd_mul_left pp.pos dvd
  have f := pp.dvd_mul.mp (Nat.dvd_add_self_right.mp d)
  exact f.elim (Nat.not_dvd_of_pos_of_lt (by decide) two) (Nat.not_dvd_of_pos_of_lt pos small)

private theorem tune_pair {A B p : ℕ} (pp : p.Prime) (large : A+B+2<p) (ne : A≠B) :
    ∃ a b : ℕ, a^2+b^2+A ≡ B [MOD p] ∧ ¬a^2+b^2+A ≡ B [MOD p^2] := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨a,b,ha,hb,hit⟩ := Nat.sq_add_sq_modEq p (B+p-A)
  have base : a^2+b^2+A ≡ B [MOD p] := by
    have h := hit.add_right A
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h.trans (by simp [Nat.ModEq])
  by_cases exactHit : a^2+b^2+A ≡ B [MOD p^2]
  · have bumped (u v : ℕ) (h₁ : 0<u) (h₂ : u<p)
        (low : u^2+v^2+A ≡ B [MOD p]) (high : u^2+v^2+A ≡ B [MOD p^2]) :
        ∃ a b : ℕ, a^2+b^2+A ≡ B [MOD p] ∧ ¬a^2+b^2+A ≡ B [MOD p^2] := by
      refine ⟨u+p,v,?_,bump pp (by omega) h₁ h₂ high⟩
      have keep : u+p ≡ u [MOD p] := by simp [Nat.ModEq]
      exact (((keep.pow 2).add_right (v^2)).add_right A).trans low
    by_cases apos : 0<a
    · exact bumped a b apos (by omega) base exactHit
    · have bpos : 0<b := by
        by_contra! zb
        have e : A ≡ B [MOD p] := by simpa [show a=0 by omega,show b=0 by omega] using base
        change A % p = B % p at e
        exact ne (by simpa [Nat.mod_eq_of_lt (by omega : A<p), Nat.mod_eq_of_lt (by omega : B<p)] using e)
      apply bumped b a bpos (by omega)
      · rwa [add_comm (b^2) (a^2)]
      · rwa [add_comm (b^2) (a^2)]
  · exact ⟨a,b,base,exactHit⟩

private theorem forbid {C D a b X Y p : ℕ} (pp : p.Prime) (p3 : p%4=3)
    (hit : a^2+b^2+C ≡ D [MOD p]) (miss : ¬a^2+b^2+C ≡ D [MOD p^2])
    (hx : X ≡ a [MOD p^2]) (hy : Y ≡ b [MOD p^2]) :
    ¬∃ u v : ℕ, X^2+Y^2+C=u^2+v^2+D := by
  rintro ⟨u,v,rep⟩
  have congr := ((hx.pow 2).add (hy.pow 2)).add_right C
  rw [rep] at congr
  have eq := (congr.of_dvd (dvd_pow_self _ (by decide : 2≠0))).trans hit
  have yes : p ∣ u^2+v^2 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' D (by simpa using eq))
  have no : ¬p^2 ∣ u^2+v^2 := by
    intro dvd
    have e := (Nat.modEq_zero_iff_dvd.mpr dvd).add_right D
    exact miss (congr.symm.trans (by simpa using e))
  have nz : u^2+v^2≠0 := fun e => no (e ▸ dvd_zero _)
  have pos := pp.factorization_pos_of_dvd nz yes
  have small := mt (pp.pow_dvd_iff_le_factorization nz).mpr no
  have h := Nat.eq_sq_add_sq_iff.mp ⟨u,v,rfl⟩ p (Nat.mem_primeFactors.mpr ⟨pp,yes,nz⟩) p3
  rw [← Nat.factorization_def _ pp] at h
  obtain ⟨k,hk⟩ := h
  omega

/-- Two simultaneous residue classes represent the prescribed coordinate and
exclude every different tested coordinate below the cutoff. -/
theorem isolating_coordinate_classes (T B : ℕ) : ∃ M a b : ℕ, 0<M ∧
    ∀ X Y : ℕ, X ≡ a [MOD M] → Y ≡ b [MOD M] → X%8=1 ∧ Y%8=1 ∧
      ∀ z<B, z≠T → ¬∃ u v : ℕ, X^2+Y^2+125*T^2=u^2+v^2+125*z^2 := by
  induction B with
  | zero => exact ⟨8,1,1,by decide,fun _ _ hx hy => ⟨hx,hy,by omega⟩⟩
  | succ z ih =>
    obtain ⟨M,a,b,pos,previous⟩ := ih
    by_cases same : z=T
    · refine ⟨M,a,b,pos,?_⟩
      intro X Y hx hy
      obtain ⟨x,y,rest⟩ := previous X Y hx hy
      exact ⟨x,y,fun i hi ne => rest i (by omega) ne⟩
    obtain ⟨p,large,pp,p3⟩ := Nat.forall_exists_prime_gt_and_modEq (M+125*T^2+125*z^2+2)
      (by decide : 4≠0) (by decide : Nat.Coprime 3 4)
    have sq : T^2≠z^2 := by
      intro eq
      exact same ((Nat.pow_left_injective (by decide : 2 ≠ 0)) eq).symm
    obtain ⟨x,y,hit,miss⟩ := tune_pair (A:=125*T^2) (B:=125*z^2) pp (by omega) (by omega)
    have cp : M.Coprime (p^2) := (pp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pos (by omega : M<p))).symm.pow_right 2
    let A := Nat.chineseRemainder cp a x
    let B := Nat.chineseRemainder cp b y
    refine ⟨M*p^2,A,B,Nat.mul_pos pos (pow_pos pp.pos _),?_⟩
    intro X Y hx hy
    obtain ⟨rx,ry,rest⟩ := previous X Y ((hx.of_dvd (dvd_mul_right ..)).trans A.property.1)
      ((hy.of_dvd (dvd_mul_right ..)).trans B.property.1)
    refine ⟨rx,ry,?_⟩
    intro i hi ne
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with small|rfl
    · exact rest _ small ne
    · exact forbid pp p3 hit miss ((hx.of_dvd (dvd_mul_left ..)).trans A.property.2)
        ((hy.of_dvd (dvd_mul_left ..)).trans B.property.2)

/-- At arbitrarily large represented n ≡ 7 mod 8, a chosen odd T is the only
third coordinate at most B whenever T≤B. If B<T, every coordinate up to B is excluded. -/
theorem arbitrary_unique_coordinate (T B N : ℕ) (odd : Odd T) :
    ∃ n>N, n%8=7 ∧ (∃ x y : ℕ, n=x^2+y^2+125*T^2) ∧
      ∀ z≤B, (∃ x y : ℕ, n=x^2+y^2+125*z^2) ↔ z=T := by
  obtain ⟨M,a,b,pos,classes⟩ := isolating_coordinate_classes T (B+1)
  let X := M*(N+1)+a
  let n := X^2+b^2+125*T^2
  have hx : X ≡ a [MOD M] := by simp [X,Nat.ModEq]
  obtain ⟨rx,ry,rest⟩ := classes X b hx (Nat.ModEq.refl _)
  have high : N<X := by have := Nat.mul_le_mul_right (N+1) pos; dsimp [X];omega
  have square := Nat.le_self_pow (by decide : 2≠0) X
  have et : T^2 ≡ 1 [MOD 8] := by
    change T^2%8=1
    rw [Nat.pow_mod]
    have oe := Nat.odd_iff.mp odd
    have cs : T%8=1 ∨ T%8=3 ∨ T%8=5 ∨ T%8=7 := by omega
    rcases cs with h|h|h|h <;> rw [h]
  have ex : X ≡ 1 [MOD 8] := rx
  have ey : b ≡ 1 [MOD 8] := ry
  have eq := ((ex.pow 2).add (ey.pow 2)).add (et.mul_left 125)
  have seven : n%8=7 := eq.trans (by decide : 1^2+1^2+125*1 ≡ 7 [MOD 8])
  refine ⟨n,by dsimp [n];omega,seven,⟨X,b,rfl⟩,?_⟩
  intro z hz
  exact ⟨fun rep => by by_contra ne; exact rest z (by omega) ne rep,fun e => e ▸ ⟨X,b,rfl⟩⟩

end TernaryObstructions.Prescribed
