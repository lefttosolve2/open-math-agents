import FiveMetric

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- An equilateral triangle with one vertex on each side of an equilateral outer triangle
has the same directed side fraction on the three cyclically ordered sides. -/
theorem inscribed_equilateral (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {P Q R : Plane} (pi0 : b.coord i P = 0) (qj0 : b.coord j Q = 0) (rk0 : b.coord k R = 0)
    (h1 : dist P Q = dist Q R) (h2 : dist Q R = dist R P) :
    b.coord k P = b.coord i Q ∧ b.coord i Q = b.coord j R := by
  have su (F : Fin 3 → ℝ) : ∑ n, F n = F i + F j + F k := by
    have H : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
      ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
    rw [H]; simp [hij,hik,hjk]; ring
  let x := b.coord k P
  let y := b.coord i Q
  let z := b.coord j R
  have sco (p : Plane) : b.coord i p+b.coord j p+b.coord k p=1 := by
    have h := b.sum_coord_apply_eq_one p
    rwa [su] at h
  have p1 : b.coord j P = 1-x := by dsimp [x]; linarith only [sco P,pi0]
  have q1 : b.coord k Q = 1-y := by dsimp [y]; linarith only [sco Q,qj0]
  have r1 : b.coord i R = 1-z := by dsimp [z]; linarith only [sco R,rk0]
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [su] at d
  have pq := d P Q
  have qr := d Q R
  have rp := d R P
  rw [h1] at pq
  rw [←h2] at rp
  have a := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (pq.symm.trans qr)
  have c := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (qr.symm.trans rp)
  simp only [pi0,qj0,rk0,p1,q1,r1] at a c
  let s := x+y+z
  have ax : (3-2*s)*(x-y)-s*(y-z)=0 := by
    dsimp [s]; dsimp [x,y,z] at *; linarith only [a,c]
  have ay : (3-s)*(y-z)+s*(x-y)=0 := by
    dsimp [s]; dsimp [x,y,z] at *; linarith only [a,c]
  have pos : 0 < (3-2*s)*(3-s) + s^2 := by nlinarith [sq_nonneg (s-3/2)]
  have e1 : ((3-2*s)*(3-s)+s^2)*(x-y)=0 := by linear_combination (3-s)*ax + s*ay
  have e2 : ((3-2*s)*(3-s)+s^2)*(y-z)=0 := by linear_combination (3-2*s)*ay - s*ax
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left pos.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left pos.ne')⟩

end TriLower
