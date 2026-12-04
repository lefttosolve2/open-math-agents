import OMAStatements.S_oeis_a389940

namespace OMA.S_oeis_a389940

def pt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x,y,z]

lemma pt_dist (x y z X Y Z : ℝ) :
    dist (pt x y z) (pt X Y Z) ^ 2 = (x-X)^2 + (y-Y)^2 + (z-Z)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  change dist x X ^ 2 + dist y Y ^ 2 + dist z Z ^ 2 = _
  simp [Real.dist_eq, sq_abs]

lemma fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

lemma geom (R A B : ℕ) (y z : ℝ)
    (hy : (R : ℝ)^2 + y^2 = 4 * R * A)
    (hz : (R : ℝ)^2 + z^2 = 4 * R * B)
    (hyz : (y+z)^2 = 4 * (A : ℝ) * B)
    (hR : 0 < R) (hA : 0 < A) (hB : 0 < B)
    (hg : Nat.gcd R (Nat.gcd A B) = 1) : IsTerm R ∧ IsTerm B := by
  let r : Fin 4 → ℕ := ![R,R,A,B]
  let c : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![pt 0 0 R, pt (2*R) 0 R, pt R y A, pt R (-z) B]
  have hr (i : Fin 4) : 0 < r i := by
    fin_cases i <;> first | exact hR | exact hA | exact hB
  have hc (i : Fin 4) : WithLp.ofLp (c i) (2 : Fin 3) = (r i : ℝ) := by
    fin_cases i <;> rfl
  have hgcd : Finset.univ.gcd r = 1 := by
    apply Nat.dvd_one.mp
    rw [← hg]
    have g0 := Finset.gcd_dvd (f := r) (Finset.mem_univ (0 : Fin 4))
    have g2 := Finset.gcd_dvd (f := r) (Finset.mem_univ (2 : Fin 4))
    have g3 := Finset.gcd_dvd (f := r) (Finset.mem_univ (3 : Fin 4))
    exact Nat.dvd_gcd g0 (Nat.dvd_gcd g2 g3)
  have ht : Pairwise (fun i j => dist (c i) (c j) = (r i : ℝ) + (r j : ℝ)) := by
    intro i j hij
    have hr0 : r 0 = R := rfl
    have hr1 : r 1 = R := rfl
    have hr2 : r 2 = A := rfl
    have hr3 : r 3 = B := rfl
    have hc0 : c 0 = pt 0 0 R := rfl
    have hc1 : c 1 = pt (2*R) 0 R := rfl
    have hc2 : c 2 = pt R y A := rfl
    have hc3 : c 3 = pt R (-z) B := rfl
    have heq : dist (c i) (c j) ^ 2 = ((r i : ℝ) + (r j : ℝ)) ^ 2 := by
      rcases fin4 i with rfl | rfl | rfl | rfl <;>
        rcases fin4 j with rfl | rfl | rfl | rfl <;> try contradiction
      all_goals simp only [hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, pt_dist]
      all_goals first | (ring; done) | linear_combination hy | linear_combination hz | linear_combination hyz
    have hp : 0 ≤ (r i : ℝ) + (r j : ℝ) := by positivity
    have hh := congrArg Real.sqrt heq
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hp] using hh
  exact ⟨⟨r,c,hr,hgcd,⟨0,rfl⟩,hc,ht⟩,⟨r,c,hr,hgcd,⟨3,rfl⟩,hc,ht⟩⟩

lemma triple_gcd (P Q T : ℕ) (hpq : P.Coprime Q) (htp : T.Coprime P)
    (htq : T.Coprime Q) : Nat.gcd (P*T) (Nat.gcd (Q*T) (P*Q)) = 1 := by
  rw [← Nat.gcd_assoc, Nat.gcd_mul_right, hpq.gcd_eq_one, one_mul]
  exact htp.mul_right htq

lemma family (u t : ℕ) (hu : 0 < u) (ht : 0 < t) (h : (3*u).Coprime t) :
    IsTerm (3*u^2*t^2) ∧ IsTerm (3*u^2*(3*u^2+3*u*t+t^2)) := by
  let P := 3*u^2
  let Q := 3*u^2+3*u*t+t^2
  have hP : P ∣ (3*u)^2 := ⟨3, by dsimp [P]; ring⟩
  have hq : (3*u).Coprime Q := by
    rw [show Q = (3*u)*(u+t)+t^2 by dsimp [Q]; ring]
    exact (Nat.coprime_add_iff_right (dvd_mul_right (3*u) (u+t))).2 (h.pow_right 2)
  have htP : t.Coprime P := ((h.pow_left 2).of_dvd_left hP).symm
  have htQ : t.Coprime Q := by
    rw [show Q = t*(3*u+t)+P by dsimp [P,Q]; ring]
    exact (Nat.coprime_add_iff_right (dvd_mul_right t (3*u+t))).2 htP
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply geom (P*t^2) (Q*t^2) (P*Q)
    (Real.sqrt 3 * (u*(3*u+2*t)*t^2)) (Real.sqrt 3 * (3*u^2*(2*u+t)*t))
  · simp only [P, Q, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_pow, h3]
    ring
  · simp only [P, Q, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_pow, h3]
    ring
  · rw [← mul_add, mul_pow, h3]
    push_cast [P, Q]
    ring
  · dsimp [P]; positivity
  · dsimp [Q]; positivity
  · dsimp [P,Q]; positivity
  · exact triple_gcd P Q (t^2) ((hq.pow_left 2).of_dvd_left hP) (htP.pow_left 2) (htQ.pow_left 2)

lemma close_terms (m : ℕ) :
    IsTerm (12*(12*m+4)^2) ∧ IsTerm (12*(12*m+4)^2+36) := by
  have hc : (3*2 : ℕ).Coprime (12*m+1) :=
    (Nat.coprime_add_iff_right (show (3*2 : ℕ) ∣ 12*m from ⟨2*m, by ring⟩)).2 (by simp)
  have h1 := (family (2*(12*m+4)) 1 (by positivity) (by decide) (by simp)).1
  have h2 := (family 2 (12*m+1) (by decide) (by positivity) hc).2
  constructor
  · convert h1 using 1 <;> ring
  · convert h2 using 1 <;> ring

lemma large_close (M : ℕ) : ∃ x : ℕ, M < x ∧ IsTerm x ∧ IsTerm (x+36) := by
  refine ⟨12*(12*M+4)^2, ?_, close_terms M⟩
  nlinarith [Nat.zero_le M, Nat.zero_le (M^2)]

end OMA.S_oeis_a389940

open OMA.S_oeis_a389940 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := by
  intro h
  have hi : (Set.ofPred IsTerm).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    obtain ⟨x, hx, hp, _⟩ := large_close M
    exact hx.not_ge (hM hp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h 37)
  obtain ⟨x, hx, hp, hq⟩ := large_close (Nat.nth IsTerm (N : ℕ))
  have hm : x ∈ Set.range (Nat.nth IsTerm) := (Nat.range_nth_of_infinite hi).symm ▸ hp
  have hm' : x+36 ∈ Set.range (Nat.nth IsTerm) := (Nat.range_nth_of_infinite hi).symm ▸ hq
  obtain ⟨i, hiX⟩ := hm
  obtain ⟨j, hjX⟩ := hm'
  have hiN : (N : ℕ) < i := (Nat.nth_lt_nth hi).mp (hiX ▸ hx)
  have hij : i < j := (Nat.nth_lt_nth hi).mp (by rw [hiX, hjX]; omega)
  let k : PNat := ⟨i+1, Nat.succ_pos i⟩
  have hk : N ≤ k := by change (N : ℕ) ≤ i+1; omega
  have hgap := hN k hk
  change 37 ≤ Nat.nth IsTerm (i+1) - Nat.nth IsTerm (i+1-1) at hgap
  have hnext : Nat.nth IsTerm (i+1) ≤ x+36 := hjX ▸ Nat.nth_monotone hi hij
  rw [Nat.add_sub_cancel, hiX] at hgap
  omega
