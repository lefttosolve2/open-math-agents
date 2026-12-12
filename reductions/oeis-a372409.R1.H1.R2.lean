import OMAReductions.R_oeis_a372409_R1
import Mathlib

/-! Sun's first A372409 determinant conjecture. The two spectral lemmas evaluate
real and imaginary quadratic prime determinants, separately from Dirichlet's signed
class-number formula. Doubling the finite character sum and reducing the border
modulo four recover the sign in the imaginary quadratic case. Credit: @para1lel. -/

namespace SunReductionAux
section
namespace JacobiCorner

open Matrix
open scoped BigOperators

private theorem det_eq_prod_diag_zmod_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι (ZMod 4)) (heven : ∀ i j, i ≠ j → 2 ∣ B i j) :
    B.det = ∏ i, B i i := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    have hprod : (∏ i, B (σ i) i) = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! h
        exact hσ (Equiv.ext h)
      have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
      obtain ⟨a, ha⟩ := heven (σ i) i hi
      obtain ⟨b, hb⟩ := heven (σ (σ i)) (σ i) hj
      let f : ι → ZMod 4 := fun j => B (σ j) j
      have hmem : σ i ∈ (Finset.univ : Finset ι).erase i := by simp [hi]
      change ∏ j, f j = 0
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f hmem]
      let c := ∏ j ∈ ((Finset.univ : Finset ι).erase i).erase (σ i), f j
      change B (σ i) i * (B (σ (σ i)) (σ i) * c) = 0
      rw [ha, hb]
      calc
        (2 * a) * (2 * b * c) = (2 * 2) * (a * b * c) := by ring
        _ = 0 := by rw [show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
    rw [hprod, mul_zero]
  · simp

/-- The determinant of a bordered matrix modulo four is the signed product of its first
column below the border. The first row consists of ones, the lower diagonal consists of zeros,
and each off-diagonal entry is a sign. -/
theorem bordered_det_mod_four {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ)
    (htop : ∀ j, A 0 j = 1) (hdiag : ∀ i : Fin s, A i.succ i.succ = 0)
    (hsign : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) :
    (A.det : ZMod 4) = (-1 : ZMod 4) ^ s * ∏ i : Fin s, (A i.succ 0 : ZMod 4) := by
  let P : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := fun i j =>
    if i = 0 then (if j = 0 then 1 else -1) else if i = j then 1 else 0
  have hPdet : P.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      by_cases hi : i = 0 <;> simp [P, hi]
    · intro i j hji
      change j < i at hji
      have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hji)
      simp [P, hi, ne_of_gt hji]
  have hmul_zero (i : Fin (s + 1)) : (A * P) i 0 = A i 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [P]
  have hmul_succ (i : Fin (s + 1)) (j : Fin s) : (A * P) i j.succ = A i j.succ - A i 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [P, mul_ite, Finset.sum_ite_eq', sub_eq_add_neg, add_comm]
  let B := (A * P).submatrix Fin.succ Fin.succ
  have hdet : A.det = B.det := by
    calc
      A.det = (A * P).det := by rw [Matrix.det_mul, hPdet, mul_one]
      _ = B.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hmul_zero]
        simp [htop, hmul_succ, B]
  let f := Int.castRingHom (ZMod 4)
  have heven (i j : Fin s) (hij : i ≠ j) : 2 ∣ (f.mapMatrix B) i j := by
    have hB : 2 ∣ B i j := by
      change 2 ∣ (A * P) i.succ j.succ
      rw [hmul_succ]
      have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      rcases hsign i.succ j.succ hij' with h | h <;>
        rcases hsign i.succ 0 i.succ_ne_zero with hv | hv <;> norm_num [h, hv]
    simpa [f] using map_dvd f hB
  have hBdiag (i : Fin s) : (f.mapMatrix B) i i = -(A i.succ 0 : ZMod 4) := by
    change ((A * P) i.succ i.succ : ZMod 4) = _
    rw [hmul_succ, hdiag]
    simp
  change f A.det = _
  rw [hdet, RingHom.map_det, det_eq_prod_diag_zmod_four _ heven]
  simp only [hBdiag]
  calc
    (∏ i : Fin s, -(A i.succ 0 : ZMod 4)) =
        ∏ i : Fin s, (-1 : ZMod 4) * (A i.succ 0 : ZMod 4) := by simp only [neg_one_mul]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end JacobiCorner
end

section
namespace JacobiModFour
theorem border_mod {p s : ℕ} (hp : p.Prime) (hs : s < p) :
    ((Matrix.of fun i j : Fin (s+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det : ZMod 4) = (-1:ZMod 4)^s * ∏ i : Fin s, (jacobiSym (i.val+1) p : ZMod 4) := by
  rw [JacobiCorner.bordered_det_mod_four (Matrix.of fun i j : Fin (s+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p)]
  · simp [Matrix.of_apply]
  · intro j; rfl
  · intro i; simp [jacobiSym.zero_left hp.one_lt]
  · intro i j hij
    simp only [Matrix.of_apply]
    split
    · exact Or.inl rfl
    · apply jacobiSym.eq_one_or_neg_one
      rw [Int.gcd_eq_natAbs]
      apply (hp.coprime_iff_not_dvd.mpr _).symm
      have hne : (i.val:ℤ) ≠ j.val := by exact_mod_cast (fun he => hij (Fin.ext he) : i.val ≠ j.val)
      have hi := i.isLt
      have hj := j.isLt
      have ha : ((i.val:ℤ)-j.val).natAbs < p := by omega
      exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) ha


end JacobiModFour
end

section
namespace JacobiHalfExcess
open Finset

private theorem paired {p d : ℕ} (hp : p%2=1) (hd : d=1 ∨ d=2) (f : ℕ → ℤ) :
    ∑ j ∈ Icc 1 (p-1), f j = ∑ i ∈ Icc 1 ((p-1)/2), (f (d*i) + f (p-d*i)) := by
  let S := Icc 1 (p-1)
  let A := Icc 1 ((p-1)/2)
  let c := fun j : ℕ => if d=1 then j≤(p-1)/2 else j%2=0
  have hl : Set.BijOn (fun i : ℕ => d*i) (A : Set ℕ) ((S.filter c : Finset ℕ) : Set ℕ) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases hd with rfl|rfl <;> simp_all [A,S,c] <;> omega
    · intro i _ j _ he
      change d*i=d*j at he
      rcases hd with rfl|rfl <;> omega
    · intro j hj
      rcases hd with rfl|rfl
      · refine ⟨j,?_,Nat.one_mul _⟩
        simp_all [A,S,c]
      · refine ⟨j/2,?_,?_⟩ <;> simp_all [A,S,c] <;> omega
  have hr : Set.BijOn (fun i : ℕ => p-d*i) (A : Set ℕ) ((S.filter (fun j => ¬c j) : Finset ℕ) : Set ℕ) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases hd with rfl|rfl <;> simp_all [A,S,c] <;> omega
    · intro i hi j hj he
      rcases hd with rfl|rfl <;> simp_all [A,S] <;> omega
    · intro j hj
      rcases hd with rfl|rfl
      · refine ⟨p-j,?_,?_⟩ <;> simp_all [A,S,c] <;> omega
      · refine ⟨(p-j)/2,?_,?_⟩ <;> simp_all [A,S,c] <;> omega
  rw [← sum_filter_add_sum_filter_not S c, sum_add_distrib]
  congr 1
  · exact (sum_nbij _ hl.mapsTo hl.injOn hl.surjOn (fun _ _ => rfl)).symm
  · exact (sum_nbij _ hr.mapsTo hr.injOn hr.surjOn (fun _ _ => rfl)).symm

/-- The weighted Dirichlet identity gives the quadratic excess in the lower half. -/
theorem half_of_weight {p : ℕ} [Fact p.Prime] (h4 : p%4=3) (h : ℤ)
    (hw : ∑ i ∈ Icc 1 (p-1), (i:ℤ)*legendreSym p i = -(p:ℤ)*h) :
    ∑ i ∈ Icc 1 ((p-1)/2), legendreSym p i = (2-legendreSym p 2)*h := by
  let A := Icc 1 ((p-1)/2)
  let f (i : ℕ) := (i:ℤ)*legendreSym p i
  let U := ∑ i ∈ A, f i
  let E := ∑ i ∈ A, legendreSym p i
  have hneg : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_eq_if_mod_four]
    simp [h4,show p%2≠0 by omega]
  have hflip (j : ℕ) (hj : j≤p) : legendreSym p ((p-j:ℕ):ℤ) = -legendreSym p j := by
    have he : legendreSym p ((p-j:ℕ):ℤ) = legendreSym p (-(j:ℤ)) := by
      unfold legendreSym
      simp [Nat.cast_sub hj]
    rw [he,← neg_one_mul,legendreSym.mul,hneg,neg_one_mul]
  have hp : p%2=1 := by omega
  have hpair (d : ℕ) (hd : d=1 ∨ d=2) : -(p:ℤ)*h = (legendreSym p d)*(2*(d:ℤ)*U-(p:ℤ)*E) := by
    rw [← hw, paired hp hd f]
    dsimp only [U,E]
    simp only [mul_sub, mul_assoc, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hle : d*i≤p := by have := (mem_Icc.mp hi).2; rcases hd with rfl|rfl <;> omega
    dsimp only [f]
    rw [hflip _ hle]
    simp only [Nat.cast_sub hle,Nat.cast_mul,legendreSym.mul]
    ring
  have h1 := hpair 1 (Or.inl rfl)
  have h2 := hpair 2 (Or.inr rfl)
  simp only [Nat.cast_one,legendreSym.at_one,one_mul,mul_one] at h1
  norm_num only [Nat.cast_ofNat] at h2
  have hc := legendreSym.sq_one (p:=p) (a:=2) (by
    have hh : ((2:ℕ):ZMod p)≠0 := fun hh => (by decide : (2:ℕ)≠0) (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hh) (by omega))
    simpa using hh)
  change E = _
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp0
  linear_combination 2*h1 - (legendreSym p 2)*h2 - (4*U-(p:ℤ)*E)*hc
end JacobiHalfExcess
end

section
open Finset JacobiModFour
namespace JacobiClassSign

private theorem sign_count {α : Type*} (s : Finset α) (f : α → ℤ)
    (hs : ∀ i ∈ s, f i=1 ∨ f i= -1) : ∃ m : ℕ,
    ∑ i ∈ s, f i = (s.card:ℤ)-2*m ∧ ∏ i ∈ s, f i = (-1:ℤ)^m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm,hp⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    rcases hs i (mem_insert_self ..) with hf|hf
    · exact ⟨m,by rw [sum_insert hi,hf,hm,card_insert_of_notMem hi]; push_cast; ring,
        by simp [hi,hf,hp]⟩
    · exact ⟨m+1,by rw [sum_insert hi,hf,hm,card_insert_of_notMem hi]; push_cast; ring,
        by simp [hi,hf,hp,pow_succ]⟩

theorem full_of_weight {p n h : ℕ} [Fact p.Prime] (hp : p=2*n+1) (h4 : p%4=3)
    (hw : ∑ i ∈ Icc 1 (p-1), (i:ℤ)*legendreSym p i = -(p:ℤ)*h)
    (ha : |(Matrix.of fun i j : Fin (n+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det|=1) : (Matrix.of fun i j : Fin (n+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det=(-1:ℤ)^((h-1)/2) := by
  let f (i : Fin n) := legendreSym p ((i.val:ℤ)+1)
  have he := JacobiHalfExcess.half_of_weight h4 h hw
  have hsum : (∑ i : Fin n, f i) = ∑ i ∈ Icc 1 ((p-1)/2), legendreSym p i := by
    apply sum_nbij (fun i : Fin n => i.val+1)
    · intro i _; exact mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩
    · intro i _ j _ hij; apply Fin.ext; change i.val+1=j.val+1 at hij; omega
    · intro j hj; have := mem_Icc.mp hj; exact ⟨⟨j-1,by omega⟩,mem_univ _,by change j-1+1=j; omega⟩
    · intro i _; simp [f]
  obtain ⟨m,hm,hprod⟩ := sign_count univ f (by
    intro i _
    apply legendreSym.eq_one_or_neg_one
    have ht : ((i.val+1:ℕ):ZMod p)≠0 := fun hz => (by omega : i.val+1≠0) (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (by have := i.isLt; omega))
    simpa using ht)
  rw [card_univ,Fintype.card_fin,hsum,he] at hm
  have htwo := legendreSym.at_two (p:=p) (by omega)
  rw [ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by omega)] at htwo
  have hpar : (n+m)%2=((h-1)/2)%2 := by
    rcases (show p%8=3 ∨ p%8=7 by omega) with h8|h8 <;> simp [h8] at htwo <;> rw [htwo] at hm <;> omega
  have hsign : (-1:ℤ)^(n+m)=(-1:ℤ)^((h-1)/2) := by
    rw [neg_one_pow_eq_pow_mod_two (n+m),neg_one_pow_eq_pow_mod_two ((h-1)/2),hpar]
  have hz := border_mod (s:=n) (Fact.out : p.Prime) (by omega)
  have hprod' := congrArg (fun z : ℤ => (z:ZMod 4)) hprod
  push_cast at hprod'
  simp only [f,jacobiSym.legendreSym.to_jacobiSym] at hprod'
  rw [hprod',← pow_add] at hz
  have heq : ((Matrix.of fun i j : Fin (n+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det:ZMod 4) = ((-1:ℤ)^((h-1)/2):ℤ) := by
    rw [← hsign]; simpa only [Int.cast_pow,Int.cast_neg,Int.cast_one] using hz
  have hne : ((1:ℤ):ZMod 4) ≠ ((-1:ℤ):ZMod 4) := by decide
  rcases (abs_eq (by decide : (0:ℤ)≤1)).mp ha with ht|ht <;> rcases neg_one_pow_eq_or ℤ ((h-1)/2) with hk|hk <;> rw [ht,hk] at heq ⊢ <;> first | rfl | exact (hne heq).elim | exact (hne heq.symm).elim
end JacobiClassSign
end

section
open OMA.S_oeis_a372409
open scoped Matrix
namespace JacobiSigns

/-- The first reduced form of discriminant `-p` is `(1,1,(p+1)/4)`. -/
theorem h_pos {p : ℕ} (hp : p % 4 = 3) : 0 < h p := by
  unfold h
  apply Finset.card_pos.mpr
  let k := p / 4
  have he : p = 4*k+3 := by dsimp [k]; omega
  refine ⟨(1,1,(k : ℤ)+1),?_⟩
  rw [he]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, one_pow, abs_one]
  push_cast
  constructor <;> repeat' apply And.intro <;> first | positivity | omega | ring | simp

theorem class_sign {p : ℕ} (hp : p % 4 = 3) :
    (-1 : ℤ)^((h p+1)/2) = -((-1 : ℤ)^((h p-1)/2)) := by
  have hpos := h_pos hp
  rw [show (h p+1)/2 = (h p-1)/2+1 by omega, pow_succ]
  ring
end JacobiSigns
end
end SunReductionAux

open SunReductionAux
namespace OMA.R_oeis_a372409_R1_H1_R2
open OMA.S_oeis_a372409

/-- The cyclotomic evaluations of the complete and truncated matrices for real quadratic primes. -/
def H1 : Prop := ∀ k : ℕ, let n := 2*k; let p := 2*n+1; p.Prime →
  let D := (Matrix.of fun i j : Fin (n+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det
  D=(-1:ℤ)^k ∧ a n = -(((p-2)/3:ℕ):ℤ)*D

/-- In the imaginary quadratic case only the magnitude of the full border and the signed ratio are needed. -/
def H2 : Prop := ∀ n : ℕ, let p := 2*n+1; 1<n → p.Prime → p%4=3 →
  let D := (Matrix.of fun i j : Fin (n+1) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det
  |D|=1 ∧ a n = -(((p-2)/3:ℕ):ℤ)*D

/-- Dirichlet's signed class-number formula for the reduced forms in the catalog. -/
def H3 : Prop := ∀ p : ℕ, [Fact p.Prime] → 3<p → p%4=3 →
  ∑ i ∈ Finset.Icc 1 (p-1), (i:ℤ)*legendreSym p i = -(p:ℤ)*(h p:ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a372409_R1.H1 := by
  intro hreal himag hclass n hn hp
  by_cases hr : (2*n+1)%4=1
  · obtain ⟨k,hk⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
    subst n
    obtain ⟨hd,ha⟩ := hreal k hp
    rw [if_pos hr,ha,hd,show (2*(2*k)+1+3)/4=k+1 by omega,pow_succ]
    ring
  · have h4 : (2*n+1)%4=3 := by omega
    let _ : Fact (2*n+1).Prime := ⟨hp⟩
    obtain ⟨hm,ha⟩ := himag n hn hp h4
    have hs := JacobiClassSign.full_of_weight (p:=2*n+1) (n:=n) rfl h4 (hclass _ (by omega) h4) hm
    rw [if_neg hr,ha,hs,JacobiSigns.class_sign h4]
    ring
end OMA.R_oeis_a372409_R1_H1_R2
