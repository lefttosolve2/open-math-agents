import OMAReductions.R_oeis_a293660_R1_H2_R1
/-! Base-seven rotation congruences and the unit orbit. Credit: @billylubanski -/
namespace CircularSieve

private theorem one {b M : ℕ} (l : List ℕ) (period : b^l.length ≡ 1 [MOD M]) :
    b * Nat.ofDigits b (l.rotate 1) ≡ Nat.ofDigits b l [MOD M] := by
  cases l with
  | nil => simp [Nat.ModEq]
  | cons d t =>
    simp only [List.length_cons] at period
    simp only [List.rotate_cons_succ, List.rotate_zero, Nat.ofDigits_append,
      Nat.ofDigits_cons]
    calc
      b * (Nat.ofDigits b t + b^t.length*d) = b^ (t.length+1)*d + b*Nat.ofDigits b t := by ring
      _ ≡ 1*d + b*Nat.ofDigits b t [MOD M] := (period.mul_right d).add_right _
      _ = _ := by simp

theorem rotation {b M : ℕ} (l : List ℕ) (period : b^l.length ≡ 1 [MOD M]) (k : ℕ) :
    b^k * Nat.ofDigits b (l.rotate k) ≡ Nat.ofDigits b l [MOD M] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have step := one (b:=b) (M:=M) (l.rotate k) (by simpa using period)
    rw [List.rotate_rotate] at step
    simpa [pow_succ, Nat.mul_assoc] using (step.mul_left (b^k)).trans ih

theorem allRotations {b M : ℕ} (l : List ℕ) (period : b^l.length ≡ 1 [MOD M])
    :
    (∀ k, (Nat.ofDigits b (l.rotate k)).Coprime M) ↔ (Nat.ofDigits b l).Coprime M := by
  refine ⟨fun h => by simpa using h 0, fun h k => ?_⟩
  have eq := (rotation l period k).gcd_eq
  have hprod : (b^k * Nat.ofDigits b (l.rotate k)).Coprime M := eq.trans h
  exact (Nat.coprime_mul_iff_left.mp hprod).2

end CircularSieve
open OMA.S_oeis_a293660

namespace CircularSieve
private theorem primeSelf {n} (h : IsCircularPrime n) : n.Prime := by
  simpa [Nat.ofDigits_digits] using h 0

private theorem allEqual {n : ℕ} (h : ∀ k, Nat.ofDigits 7 ((Nat.digits 7 n).rotate k) = n) :
    HasEqualDigits n := by
  let l := Nat.digits 7 n
  have val (d : ℕ) (hd : d ∈ l) : d = n%7 := by
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hd
    have head := List.head?_rotate (l := l) hi
    rw [List.getElem?_eq_getElem hi, ei] at head
    obtain ⟨tail, ht⟩ : ∃ tail, l.rotate i = d :: tail := by
      cases he : l.rotate i with
      | nil => simp [he] at head
      | cons f t => simp [he] at head; subst f; exact ⟨t,rfl⟩
    have he : Nat.ofDigits 7 (l.rotate i) = n := h i
    rw [ht, Nat.ofDigits_cons] at he
    have small := Nat.digits_lt_base (by decide : 1<7) hd
    omega
  exact fun d hd e he => (val d hd).trans (val e he).symm

theorem unitWord {n : ℕ} (circle : IsCircularPrime n) (nonconstant : ¬ HasEqualDigits n) :
    n.Coprime (7^(Nat.digits 7 n).length-1) := by
  let l := Nat.digits 7 n
  have pn := primeSelf circle
  apply pn.coprime_iff_not_dvd.mpr
  intro divides
  have per : 7^l.length ≡ 1 [MOD n] :=
    ((Nat.modEq_iff_dvd' (by have h : 0 < 7^l.length := pow_pos (by decide) _; omega : 1 ≤ 7^l.length)).mpr divides).symm
  have n7 : n ≠ 7 := by
    rintro rfl
    exact (by decide : ¬ (Nat.ofDigits 7 ((Nat.digits 7 7).rotate 1)).Prime) (circle 1)
  have cp : n.Coprime 7 := pn.coprime_iff_not_dvd.mpr (fun h => n7 ((Nat.prime_dvd_prime_iff_eq pn (by decide)).mp h))
  apply nonconstant
  apply allEqual
  intro k
  have h := rotation l per k
  have v : Nat.ofDigits 7 l = n := Nat.ofDigits_digits _ _
  rw [v] at h
  have dv : n ∣ 7^k * Nat.ofDigits 7 (l.rotate k) :=
    Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  exact ((Nat.prime_dvd_prime_iff_eq pn (circle k)).mp ((cp.pow_right k).dvd_of_dvd_mul_left dv)).symm

theorem primeOrbit {n : ℕ} (circle : IsCircularPrime n) (nc : ¬ HasEqualDigits n) (k : ℕ) :
    ((7^k*n) % (7^(Nat.digits 7 n).length-1)).Prime := by
  let l := Nat.digits 7 n
  let M := 7^l.length-1
  have len : 0<l.length := by
    by_contra! empty
    have hnil : l=[] := List.length_eq_zero_iff.mp (by omega)
    exact nc (by intro d hd; change d ∈ l at hd; simp [hnil] at hd)
  have MP : 1 < M := by
    have h : 7^1 ≤ 7^l.length := Nat.pow_le_pow_right (by decide) len
    dsimp [M]; omega
  have per : 7^l.length ≡ 1 [MOD M] :=
    ((Nat.modEq_iff_dvd' (by have h : 0 < 7^l.length := pow_pos (by decide) _; omega : 1 ≤ 7^l.length)).mpr dvd_rfl).symm
  let j := (l.length-1)*k
  have hj : j+k=l.length*k := by dsimp [j]; rw [← Nat.succ_pred_eq_of_pos len]; simp [Nat.succ_mul]
  have rev := rotation (l.rotate j) (b:=7) (M:=M) (by simpa using per) k
  rw [List.rotate_rotate, hj, List.rotate_length_mul, show Nat.ofDigits 7 l=n from Nat.ofDigits_digits _ _] at rev
  have upper : Nat.ofDigits 7 (l.rotate j) < 7^l.length := by
    rw [← List.length_rotate l j]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro d hd
    exact Nat.digits_lt_base (by decide : 1<7) ((List.mem_rotate.mp hd) : d ∈ l)
  have bound : Nat.ofDigits 7 (l.rotate j) < M := by
    have units := (allRotations l per).mpr (show (Nat.ofDigits 7 l).Coprime M by
      rw [show Nat.ofDigits 7 l = n from Nat.ofDigits_digits _ _]; exact unitWord circle nc) j
    by_contra! bad
    have eq : Nat.ofDigits 7 (l.rotate j) = M := by dsimp [M] at *; omega
    rw [eq,Nat.coprime_self] at units
    omega
  change ((7^k*n)%M).Prime
  rw [show (7^k*n)%M=Nat.ofDigits 7 (l.rotate j) from Eq.trans rev (Nat.mod_eq_of_lt bound)]
  exact circle j
end CircularSieve

theorem OMA.solution : OMA.R_oeis_a293660_R1_H2_R1.H1 := by
  intro n circ nc
  let l := Nat.digits 7 n
  have hlen : 0 < l.length := by
    by_contra! empty
    have hnil : l=[] := List.length_eq_zero_iff.mp (by omega)
    exact nc (by intro d hd; change d ∈ l at hd; simp [hnil] at hd)
  have unit := CircularSieve.unitWord circ nc
  have bound : n < 7^l.length := by
    calc n = Nat.ofDigits 7 l := (Nat.ofDigits_digits _ _).symm
         _ < _ := Nat.ofDigits_lt_base_pow_length (by decide) (fun _ hd => Nat.digits_lt_base (by decide : 1<7) hd)
  have strict : n < 7^l.length-1 := by
    by_contra! h
    have eq : 7^l.length-1=n := by omega
    change n.Coprime (7^l.length-1) at unit
    rw [eq,Nat.coprime_self] at unit
    have pn : n.Prime := by simpa [Nat.ofDigits_digits] using circ 0
    exact pn.ne_one unit
  exact ⟨l.length, hlen, strict, CircularSieve.unitWord circ nc, CircularSieve.primeOrbit circ nc⟩
