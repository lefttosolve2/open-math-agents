import OMAStatements.S_mo_317274
import Mathlib

/-!
# Unbounded twist families over real quadratic fields

Take D the product of at least three different primes. Each prime a
and its complementary divisor D/a give isomorphic models over the
quadratic field. The primes are pairwise distinct even modulo squares in
that field. Applying the period condition to coordinate vectors now
forces every matrix entry to vanish, simultaneously in all dimensions.
-/

namespace OMA.S_mo_317274
open Real Finset

lemma pairCoprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    p.Coprime q := by
  rw [hp.coprime_iff_not_dvd,Nat.dvd_prime hq]
  exact not_or.mpr ⟨hp.ne_one, ne⟩

lemma irr {p q : ℕ} (hp : p.Prime) (hc : p.Coprime q) :
    Irrational (√((p*q:ℕ):ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨k,hk⟩
  have h : p ∣ k*k := by rw [← hk]; exact dvd_mul_right _ _
  have hd : p ∣ k := hp.dvd_of_dvd_pow (n:=2) (by simpa [sq] using h)
  obtain ⟨r,rfl⟩ := hd
  apply (hp.coprime_iff_not_dvd.mp hc)
  have e : q = p * (r*r) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hk]
    ring
  exact ⟨_,e⟩

lemma eraseCoprime {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) {p} (h : p ∈ s) :
    p.Coprime (∏ x ∈ s.erase p, x) := by
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨ne,h'⟩ := mem_erase.mp hq
  exact pairCoprime (hp p h) (hp q h') ne.symm

lemma irrProd {s : Finset ℕ} (hs : s.Nonempty) (hp : ∀ p ∈ s, Nat.Prime p) :
    Irrational (√((∏ x ∈ s, x : ℕ) : ℝ)) := by
  obtain ⟨p,hp'⟩ := hs
  rw [← mul_prod_erase s (fun x => x) hp']
  exact irr (hp _ hp') (eraseCoprime hp hp')

lemma modOK {a : ℕ} (ha : 0<a) : model a := by
  have e : (twist a).Δ = 64*(a:ℤ)^6 := by
    simp [twist,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  refine ⟨e,by rw [e]; positivity,?_⟩
  rw [e]
  simp [twist,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
  ring

end OMA.S_mo_317274

namespace OMA.S_mo_317274
open Real Finset

lemma notSq {r : ℕ} (h : Irrational (√(r:ℝ))) (q : ℚ) : (q:ℝ)^2 ≠ r := by
  intro e
  apply h
  refine ⟨|q|,?_⟩
  rw [Rat.cast_abs, ← e, sqrt_sq_eq_abs]

lemma independent {D a b c : ℕ} (hd : Irrational (√(D:ℝ)))
    (hab : Irrational (√((a*b:ℕ):ℝ))) (hc : Irrational (√(c:ℝ)))
    (ha : 0 < a) (hb : 0 < b) (he : a*b*c=D)
    (u v : ℚ) : ((u:ℝ) + v*√D)^2 ≠ (a:ℝ)*b := by
  intro eq
  have hs := sq_sqrt (Nat.cast_nonneg (α:=ℝ) D)
  have sub : (2 * (u:ℝ) * v) * √D = (a:ℝ)*b - u^2 - (v:ℝ)^2*D := by
    nlinarith only [eq,congrArg (fun z => (v:ℝ)^2*z) hs]
  by_cases hz : (2*(u:ℝ)*v) = 0
  · by_cases hv : v=0
    · apply notSq hab u
      simpa [hv] using eq
    · have hu : u=0 := by
        simp [hv] at hz
        exact hz
      rw [hu,Rat.cast_zero,zero_add,mul_pow,hs,← he] at eq
      push_cast at eq
      have ev : (v:ℝ) ≠ 0 := by exact_mod_cast hv
      apply notSq hc v⁻¹
      rw [Rat.cast_inv,inv_pow,inv_eq_iff_eq_inv]
      have h : (v:ℝ)^2 * c = 1 := by
        apply mul_right_cancel₀ (show (a:ℝ)*b≠0 by positivity)
        linarith
      exact eq_inv_of_mul_eq_one_left h
  · apply hd
    refine ⟨(((a:ℚ)*b-u^2-v^2*D)/(2*u*v)),?_⟩
    push_cast
    rw [div_eq_iff hz]
    linarith

lemma separate {D a b c : ℕ} (hd : Irrational (√(D:ℝ)))
    (hab : Irrational (√((a*b:ℕ):ℝ))) (hc : Irrational (√(c:ℝ)))
    (ha : 0 < a) (hb : 0 < b) (he : a*b*c=D)
    (g : ℕ) (P : ℝ) (hP : 0<P) (M : Matrix (Fin g) (Fin g) ℝ)
    (hM : ∀ i j, quad D (M i j)) (hp : preserves P a b M) : M=0 := by
  ext i j
  change M i j=0
  obtain ⟨y,hy⟩ := hp (fun k => if k=j then 1 else 0)
  have e := congrFun hy i
  simp [Matrix.mulVec,dotProduct] at e
  have pa : 0 < √(a:ℝ) := by positivity
  have pb : 0 < √(b:ℝ) := by positivity
  have h : M i j * √(b:ℝ) = (y i:ℝ) * √(a:ℝ) := by
    field_simp at e
    linarith
  by_cases hz : y i = 0
  · rw [hz,Int.cast_zero,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right pb.ne'
  have nz : (y i:ℝ) ≠ 0 := by exact_mod_cast hz
  obtain ⟨u,v,heq⟩ := hM i j
  exfalso
  apply independent hd hab hc ha hb he (u*b/y i) (v*b/y i)
  push_cast
  have r : (u:ℝ)*b/y i+v*b/y i*√D = √a*√b := by
    have hh : M i j * b = y i * (√a*√b) := by
      have h1 := congrArg (fun z => z*√(b:ℝ)) h
      simp only [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg b)] at h1
      exact h1
    rw [heq] at hh
    field_simp
    linarith
  rw [r,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]

end OMA.S_mo_317274

open OMA.S_mo_317274 Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_317274.main := by
  intro N
  obtain ⟨s,primes,card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (N+3)
  have hp (p) (h : p ∈ s) : Nat.Prime p := primes h
  have hD := irrProd (s:=s) (card_pos.mp (by omega)) hp
  have pos : 0 < ∏ p ∈ s, p := prod_pos (fun p h => (hp _ h).pos)
  refine ⟨_,s,pos,hD,by omega,?_,?_⟩
  · intro a ha
    let b := ∏ x ∈ s.erase a, x
    have e : a*b = ∏ x ∈ s, x := mul_prod_erase s (fun x => x) ha
    have pa := (hp _ ha).pos
    have pb : 0 < b := prod_pos (fun p h => (hp _ (mem_of_mem_erase h)).pos)
    refine ⟨pa,modOK pa,b,pb,e,eraseCoprime hp ha,modOK pb,√(↑(a*b:ℕ):ℝ)/a,?_,by positivity,?_⟩
    · refine ⟨0,1/a,?_⟩
      rw [← e]
      push_cast
      ring
    · rw [div_pow,sq_sqrt (by positivity)]
      push_cast
      field_simp
  · intro a ha b hb hn
    have hb' := mem_erase.mpr ⟨hn.symm,hb⟩
    let u := (s.erase a).erase b
    have u0 : u.Nonempty := by
      apply card_pos.mp
      unfold u
      rw [card_erase_of_mem hb',card_erase_of_mem ha,card]
      omega
    have up (p) (h : p ∈ u) : p.Prime := hp _ (mem_of_mem_erase (mem_of_mem_erase h))
    have e : a*b*(∏ x ∈ u, x) = ∏ x ∈ s, x := by
      unfold u
      rw [mul_assoc,mul_prod_erase _ (fun x => x) hb',mul_prod_erase _ (fun x => x) ha]
    exact separate hD (irr (hp a ha) (pairCoprime (hp a ha) (hp b hb) hn))
      (irrProd u0 up) (hp _ ha).pos (hp _ hb).pos e
