import Mathlib

namespace FibonacciPrimePowerLayers

open QuadraticAlgebra

private abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R 1 1
private abbrev golden (R : Type*) [CommRing R] : Quad R := QuadraticAlgebra.omega

private theorem im_golden_pow {R : Type*} [CommRing R] (n : ℕ) :
    ((golden R)^n).im = (n.fib : R) := by
  have square : (golden R)^2 = 1 + golden R := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [golden]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [golden]
  | more n a b =>
    rw [pow_add,square,mul_add,mul_one,←pow_succ,im_add,a,b,Nat.fib_add_two]
    push_cast
    rfl

/-- The index prime itself never divides a Fibonacci number at its powers,
apart from the ramified prime five. -/
theorem prime_not_dvd_own_index {l : ℕ} (hp : l.Prime) (ho : Odd l)
    (h5 : l ≠ 5) (k : ℕ) : ¬ l ∣ (l^k).fib := by
  let : Fact l.Prime := ⟨hp⟩
  let R := ZMod l
  let W := golden R
  let B := 2*W-1
  have w2 : W^2 = 1+W := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [W,golden]
  have b2 : B^2=5 := by
    dsimp [B]
    linear_combination 4*w2
  have char : CharP (Quad R) l := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective l
  have f := @add_pow_char_pow (Quad R) _ B 1 l k _ char
  rw [one_pow, show B+1=2*W by dsimp [B]; ring, mul_pow] at f
  obtain ⟨u, hu⟩ := ho.pow (n:=k)
  have calcB : B^(l^k) = 5^u * B := by
    rw [hu,pow_succ,pow_mul,b2]
  rw [calcB] at f
  have h := congrArg (fun z : Quad R => z.im) f
  have castpow (x t : ℕ) : ((x : Quad R)^t).im=0 := by
    rw [←Nat.cast_pow]; exact QuadraticAlgebra.im_natCast _
  have castreal (x t : ℕ) : ((x : Quad R)^t).re=(x : R)^t := by
    rw [←Nat.cast_pow,QuadraticAlgebra.re_natCast,Nat.cast_pow]
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one,
    add_zero] at h
  rw [show ((2:Quad R)^(l^k)).im=0 from castpow 2 _, show ((2:Quad R)^(l^k)).re=(2:R)^(l^k) from castreal 2 _,
    show ((5:Quad R)^u).im=0 from castpow 5 _, show ((5:Quad R)^u).re=(5:R)^u from castreal 5 _] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  have bi : B.im=2 := by simp [B,W,golden,QuadraticAlgebra.im_mul]
  rw [bi,show W=golden R from rfl,im_golden_pow] at h
  intro hbad
  have zero : (((l^k).fib : ℕ) : R)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hbad
  rw [zero,mul_zero] at h
  have nonzero (x : ℕ) (xp : x.Prime) (ne : x≠l) : (x:R)≠0 := by
    intro hz
    exact ne ((Nat.prime_dvd_prime_iff_eq hp xp).mp ((ZMod.natCast_eq_zero_iff ..).mp hz)).symm
  have nt : (2:R)≠0 := nonzero 2 (by decide) (by rintro rfl; exact (by decide : ¬Odd 2) ho)
  have nf : (5:R)≠0 := nonzero 5 (by decide) (by omega)
  exact (mul_ne_zero (pow_ne_zero u nf) nt) h.symm

/-- A prime shared by a Fibonacci number and its index-multiple quotient divides
the multiplier. This first-order lifting statement includes the prime two. -/
theorem common_quotient_prime {b D k : ℕ} (bp : b.Prime) (hD : 0 < D)
    (old : b ∣ D.fib) (both : b ∣ (D*k).fib / D.fib) : b ∣ k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  let : Fact b.Prime := ⟨bp⟩
  let U : ZMod b := d.fib
  let c (j : ℕ) := ((d+1)*j).fib / (d+1).fib
  have exactC (j : ℕ) : c j * (d+1).fib = ((d+1)*j).fib :=
    Nat.div_mul_cancel (Nat.fib_dvd _ _ (dvd_mul_right ..))
  have divRec (j : ℕ) : c (j+1) = d.fib*c j+((d+1)*j+1).fib := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.fib_pos.mpr hD)
    rw [exactC (j+1), show (d+1)*(j+1)=d+((d+1)*j)+1 by ring, Nat.fib_add, ←exactC j]
    ring
  have sv : (((d+1).fib : ℕ) : ZMod b)=0 := (ZMod.natCast_eq_zero_iff ..).mpr old
  have su : ((d+2).fib : ZMod b)=U := by rw [Nat.fib_add_two]; push_cast; simp [U,sv]
  have pair (j : ℕ) :
      ((((d+1)*j+1).fib : ℕ) : ZMod b)=U^j ∧ (c j : ZMod b)*U = j*U^j := by
    induction j with
    | zero => simp [c]
    | succ j ih =>
      constructor
      · rw [show (d+1)*(j+1)+1=(d+1)+(d+1)*j+1 by ring,Nat.fib_add]
        push_cast
        rw [sv,su,ih.1,pow_succ]
        ring
      · rw [divRec]
        push_cast
        rw [ih.1,pow_succ]
        change (U * (c j : ZMod b) + U^j) * U = ((j:ZMod b)+1) * (U^j * U)
        linear_combination U * ih.2
  have nz : U ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff d.fib b).mp h
    exact bp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.fib_coprime_fib_succ d) hd old)
  have vanish : (c k : ZMod b)=0 := (ZMod.natCast_eq_zero_iff ..).mpr both
  have depth := (pair k).2
  rw [vanish,zero_mul] at depth
  exact (ZMod.natCast_eq_zero_iff k b).mp ((mul_eq_zero.mp depth.symm).resolve_right (pow_ne_zero _ nz))

/-- Consecutive prime-power Fibonacci layers are coprime away from the ramified index prime. -/
theorem prime_power_layer_coprime {l : ℕ} (hp : l.Prime) (ho : Odd l) (h5 : l ≠ 5) (k : ℕ) :
    ((l^k).fib).Coprime ((l^(k+1)).fib / (l^k).fib) := by
  apply Nat.coprime_of_dvd
  intro b bp old both
  have bl := common_quotient_prime bp (pow_pos hp.pos k) old (by simpa [pow_succ] using both)
  have eq := (Nat.prime_dvd_prime_iff_eq bp hp).mp bl
  subst b
  exact prime_not_dvd_own_index hp ho h5 k old

end FibonacciPrimePowerLayers

#print axioms FibonacciPrimePowerLayers.prime_not_dvd_own_index
#print axioms FibonacciPrimePowerLayers.prime_power_layer_coprime
