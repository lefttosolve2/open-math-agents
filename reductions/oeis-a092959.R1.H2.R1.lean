import OMAReductions.R_oeis_a092959_R1

-- Credit: @billylubanski
namespace OMA.R_oeis_a092959_R1_H2_R1

open Finset

/-- Two bounded searches for each common difference d. For eight terms it
suffices to try small starts a, or small gaps w from an explicit polynomial.
In the second branch t and then x are uniquely determined by d and w. -/
def H1 : Prop :=
  ∃ d : ℕ, 16 < d ∧
    ((∃ a : ℕ, 0 < a ∧ a ≤ 4*d^2+3 ∧
      IsSquare ((∏ i ∈ range 8, (a+i*d)) + 1)) ∨
    (∃ w : ℕ, d < w ∧ w < 4*d^2 ∧ ∃ t x : ℕ, 0 < x ∧
      t^2 = 1024*d^12 + 2*w*(w^2 + 42*w*d^4 + 336*d^8 - 1) ∧
      2*w*(x+7*d^2) = t+32*d^6 ∧ IsSquare (4*x+49*d^2)))

/-- For longer progressions split the first and second halves independently
into complementary divisors. Seek two cross-products at distance two. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∃ a d u v r s : ℕ, 0 < a ∧ 0 < d ∧
    (∏ i ∈ range m, (a+i*d)) = u*v ∧
    (∏ i ∈ range m, (a+(m+i)*d)) = r*s ∧ v*s = u*r+2

section

private lemma paired (a d : ℕ) :
    (∏ i ∈ range 8, (a+i*d)) + 1 =
      let x := a*(a+7*d)
      x*(x+6*d^2)*(x+10*d^2)*(x+12*d^2)+1 := by
  norm_num [Finset.prod_range_succ]
  ring

/-- If the discriminant is a square, the gap cannot be as small as d. -/
private lemma gap_large (d w t : ℕ) (hd : 0 < d) (hw : 0 < w)
    (hs : t^2 = 1024*d^12 + 2*w*(w^2 + 42*w*d^4 + 336*d^8 - 1)) : d < w := by
  by_contra! h
  let U := 64*d^6+21*w*d^2
  have hd4 : d ≤ d^4 := by simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 4)
  have hd6 : d ≤ d^6 := by simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 6)
  have hp : 1 ≤ w^2+42*w*d^4+336*d^8 := by have : 0 < w^2 := Nat.pow_pos hw; omega
  have he : (2*t)^2 + 105*w^2*d^4 + 8*w = U^2 + 8*w^3 := by
    unfold U
    rw [mul_pow, hs]
    have := Nat.sub_add_cancel hp
    nlinarith only [congrArg (fun z : ℕ => 8*w*z) this]
  have hsm : 8*w^3 < 105*w^2*d^4 + 8*w := by
    nlinarith [Nat.mul_le_mul_left (w^2) (h.trans hd4)]
  have hbig : 105*w^2*d^4 + 8*w + 1 < 2*U := by
    unfold U
    nlinarith [Nat.mul_le_mul_right (d^4) (Nat.pow_le_pow_left h 2)]
  have ht : 2*t < U := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (by omega)
  have ht' : (2*t)^2 ≤ (U-1)^2 := Nat.pow_le_pow_left (by omega) _
  have hid : (U-1)^2 + 2*U = U^2 + 1 := by
    have hu : U = U-1+1 := by omega
    nlinarith only [congrArg (fun z : ℕ => z^2) hu, hu]
  omega

private lemma gap_forward (a d y : ℕ) (ha : 0 < a) (hd : 0 < d)
    (h : (∏ i ∈ range 8, (a+i*d)) + 1 = y*y) :
    ∃ w t : ℕ, d < w ∧ w * (a*(a+7*d)) < 64*d^6 ∧
      t^2 = 1024*d^12 + 2*w*(w^2 + 42*w*d^4 + 336*d^8 - 1) ∧
      2*w*(a*(a+7*d)+7*d^2) = t+32*d^6 := by
  let x := a*(a+7*d)
  let Q := x^2 + 14*d^2*x + 28*d^4
  rw [paired] at h
  change x*(x+6*d^2)*(x+10*d^2)*(x+12*d^2)+1 = y*y at h
  have hid : Q^2 + 1 = y^2 + 64*d^6*x + 784*d^8 := by unfold Q; nlinarith only [h]
  have hy : y < Q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have : 0 < d^8 := by positivity
    omega
  let w := Q-y
  have hw : 0 < w := Nat.sub_pos_of_lt hy
  have hyw : y+w=Q := Nat.add_sub_of_le hy.le
  have hx : w*x < 64*d^6 := by
    have hwQ : w*Q < 64*d^6*x + 784*d^8 := by
      nlinarith only [hid, congrArg (fun z : ℕ => z^2) hyw, congrArg (fun z : ℕ => w*z) hyw,
        Nat.zero_le (w*y)]
    apply Nat.lt_of_mul_lt_mul_right (a := x+14*d^2)
    unfold Q at hwQ
    nlinarith only [hwQ, Nat.zero_le (w*d^4), Nat.zero_le (d^8)]
  have hgap : 2*w*(x+7*d^2)^2+1 =
      w^2 + 42*w*d^4 + 64*d^6*(x+7*d^2) + 336*d^8 := by
    have hq : Q^2 + w^2 = y^2 + 2*w*Q := by rw [← hyw]; ring
    unfold Q at hid hq
    nlinarith only [hid,hq]
  let A := 2*w*(x+7*d^2)
  let B := 32*d^6
  let R := w^2 + 42*w*d^4 + 336*d^8 - 1
  have hr : R+1 = w^2+42*w*d^4+336*d^8 :=
    Nat.sub_add_cancel (by have : 0 < w^2 := Nat.pow_pos hw; omega)
  have ha2 : A^2 = 2*A*B+2*w*R := by
    unfold A B
    nlinarith only [congrArg (fun z : ℕ => 2*w*z) hgap, congrArg (fun z : ℕ => 2*w*z) hr]
  have hl : B ≤ A := by
    have : 0 < A := by unfold A; positivity
    nlinarith
  let t := A-B
  have ht : t+B=A := Nat.sub_add_cancel hl
  have ht2 : t^2 = 1024*d^12 + 2*w*R := by
    have hB : B^2 = 1024*d^12 := by unfold B; ring
    rw [← ht] at ha2
    nlinarith only [ha2,hB]
  exact ⟨w,t,gap_large d w t hd hw ht2,hx,ht2,ht.symm⟩



private lemma gap_backward (d w t x : ℕ) (hd : 0 < d) (hw : d < w) (hx : 0 < x)
    (ht : t^2 = 1024*d^12 + 2*w*(w^2 + 42*w*d^4 + 336*d^8 - 1))
    (he : 2*w*(x+7*d^2) = t+32*d^6) (hs : IsSquare (4*x+49*d^2)) :
    ∃ a : ℕ, 0 < a ∧ IsSquare ((∏ i ∈ range 8, (a+i*d)) + 1) := by
  obtain ⟨v,hv⟩ := hs
  have hvd : 7*d < v := Nat.mul_self_lt_mul_self_iff.mp (by nlinarith)
  have hp : v % 2 = (7*d) % 2 := by
    have modsq : ∀ n : ℕ, n*n%2 = n%2 := by
      intro n
      rw [Nat.mul_mod]
      have := Nat.mod_lt n (by decide : 0 < 2)
      interval_cases n%2 <;> decide
    rw [← modsq, ← hv, ← modsq (7*d)]
    rw [show 49*d^2 = 7*d*(7*d) by ring]
    omega
  let a := (v-7*d)/2
  have ha : 0 < a := by unfold a; omega
  have hav : 2*a + 7*d = v := by unfold a; omega
  have hax : a*(a+7*d) = x := by rw [← hav] at hv; nlinarith
  have hw0 := hd.trans hw
  let Q := x^2+14*d^2*x+28*d^4
  let R := w^2+42*w*d^4+336*d^8-1
  have hr : R+1 = w^2+42*w*d^4+336*d^8 :=
    Nat.sub_add_cancel (by have : 0 < w^2 := Nat.pow_pos hw0; omega)
  have hh : 2*w*(x+7*d^2)^2 = R+64*d^6*(x+7*d^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*w by omega)
    change t^2 = 1024*d^12+2*w*R at ht
    nlinarith only [ht, congrArg (fun z : ℕ => z^2) he,
      congrArg (fun z : ℕ => 64*d^6*z) he]
  have hid : x*(x+6*d^2)*(x+10*d^2)*(x+12*d^2)+1+2*w*Q = Q^2 + w^2 := by
    unfold Q
    nlinarith only [hh,hr]
  refine ⟨a,ha,?_⟩
  rw [paired]
  dsimp only
  rw [hax]
  rcases le_total w Q with h | h
  · use Q-w
    have hs := Nat.sub_add_cancel h
    nlinarith only [hid,congrArg (fun z : ℕ => z^2) hs, congrArg (fun z : ℕ => 2*w*z) hs]
  · use w-Q
    have hs := Nat.sub_add_cancel h
    nlinarith only [hid,congrArg (fun z : ℕ => z^2) hs, congrArg (fun z : ℕ => 2*Q*z) hs]

-- Approximate square roots merely supply candidates. Only the two strict
-- inequalities against consecutive squares are used by the proof.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sieve (d i : ℕ) (hd : 0 < d) (hd' : d ≤ 16) (hi : 0 < i) (hi' : i ≤ 4*d^2+3) :
    ¬ IsSquare ((∏ j ∈ range 8, (i+j*d))+1) ∧
      (1 < d → d < i → ¬ IsSquare (1024*d^12+2*i*(i^2+42*i*d^4+336*d^8-1))) := by
  let descend (N : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (fun b => b) (fun _ f b => f ((b + N / b) / 2))
  let misses (N b : ℕ) : Bool :=
    let z := descend N 12 b
    decide (z*z < N ∧ N < (z+1)*(z+1) ∨ (z-1)*(z-1) < N ∧ N < z*z)
  let valid (D I : ℕ) : Bool :=
    let x := I*(I+7*D)
    let N := x*(x+6*D^2)*(x+10*D^2)*(x+12*D^2)+1
    let Q := x^2 + 14*D^2*x + 28*D^4
    let T := 1024*D^12+2*I*(I^2+42*I*D^4+336*D^8-1)
    misses N Q && (decide (D=1 ∨ I≤D) || misses T (64*D^6+21*I*D^2))
  have check : ∀ j : Fin 16, ∀ k : Fin (4*(j.val+1)^2+3),
      valid (j.val+1) (k.val+1) = true := by decide +kernel
  have sound (N b : ℕ) (h : misses N b = true) : ¬ IsSquare N := by
    intro hs
    obtain ⟨m,hm⟩ := hs
    unfold misses at h
    simp only [decide_eq_true_eq] at h
    rw [hm] at h
    simp only [Nat.mul_self_lt_mul_self_iff] at h
    omega
  have h : valid d i = true := by
    have ht := check ⟨d-1,by omega⟩ ⟨i-1,by
      change i-1 < 4*(d-1+1)^2+3
      rw [Nat.sub_add_cancel hd]
      omega⟩
    simpa only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hi] using ht
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [paired]
  exact ⟨sound _ _ h.1, fun hd1 hi1 => sound _ _ (h.2.resolve_left (by omega))⟩

private lemma gap_small (d a w : ℕ) (hd : 0 < d) (hw : d < w)
    (hx : w * (a*(a+7*d)) < 64*d^6) (ha : 4*d^2+3 < a) :
    1 < d ∧ w < 4*d^2 := by
  constructor
  · by_contra! hh
    have : d=1 := by omega
    subst d
    norm_num at hx ha
    nlinarith [Nat.mul_le_mul_right (a*(a+7)) (by omega : 1 ≤ w)]
  · have hsq : 16*d^4 < a*(a+7*d) := by
      nlinarith [Nat.pow_lt_pow_left (by omega : 4*d^2 < a) (by decide : (2:ℕ) ≠ 0)]
    apply Nat.lt_of_mul_lt_mul_right (a := 16*d^4)
    nlinarith only [Nat.mul_lt_mul_of_pos_left hsq (hd.trans hw), hx]

end

/-- Every eight-term solution has common difference at least seventeen,
with no bound assumed on the first term. -/
theorem eight_minimum_difference (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hs : IsSquare ((∏ i ∈ range 8, (a+i*d))+1)) : 16 < d := by
  by_contra! hle
  by_cases h : a ≤ 4*d^2+3
  · exact (sieve d a hd hle ha h).1 hs
  obtain ⟨y,hy⟩ := hs
  obtain ⟨w,t,hw,hx,ht,_⟩ := gap_forward a d y ha hd hy
  obtain ⟨hd1,hw'⟩ := gap_small d a w hd hw hx (by omega)
  exact (sieve d w hd hle (hd.trans hw) (by omega)).2 hd1 hw ⟨t,by rw [← sq,ht]⟩

/-- The gap test is necessary as well as sufficient at length eight. -/
theorem eight_iff : H1 ↔ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
    IsSquare ((∏ i ∈ range 8, (a+i*d))+1) := by
  constructor
  · rintro ⟨d,hd,⟨a,ha,_,hs⟩ | ⟨w,hw,_,t,x,hx,ht,he,hs⟩⟩
    · exact ⟨a,d,ha,by omega,hs⟩
    · obtain ⟨a,ha,has⟩ := gap_backward d w t x (by omega) hw hx ht he hs
      exact ⟨a,d,ha,by omega,has⟩
  · rintro ⟨a,d,ha,hd,hs⟩
    have h16 := eight_minimum_difference a d ha hd hs
    by_cases h : a ≤ 4*d^2+3
    · exact ⟨d,h16,Or.inl ⟨a,ha,h,hs⟩⟩
    obtain ⟨y,hy⟩ := hs
    obtain ⟨w,t,hw,hx,ht,he⟩ := gap_forward a d y ha hd hy
    have hw' := (gap_small d a w hd hw hx (by omega)).2
    exact ⟨d,h16,Or.inr ⟨w,hw,hw',t,a*(a+7*d),by positivity,ht,he,2*a+7*d,by ring⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a092959_R1.H2 := by
  intro h8 hlong k
  by_cases h : k < 4
  · interval_cases k
    · exact ⟨1,2,by decide,by decide,2,by decide⟩
    · exact ⟨1,1,by decide,by decide,5,by decide⟩
    · exact ⟨2,1,by decide,by decide,71,by decide⟩
    · exact eight_iff.mp h8
  obtain ⟨a,d,u,v,r,s,ha,hd,hf,hg,he⟩ := hlong (k+1) (by omega)
  refine ⟨a,d,ha,hd,u*r+1,?_⟩
  rw [show 2*k+2 = (k+1)+(k+1) by omega, Finset.prod_range_add, hf, hg,
    show u*v*(r*s) = (u*r)*(v*s) by ring, he]
  ring

/-- A square witness splits between the two halves by the decomposition
property of natural-number divisibility. -/
theorem necessary (h : OMA.R_oeis_a092959_R1.H2) : H1 ∧ H2 := by
  refine ⟨eight_iff.mpr (h 3), ?_⟩
  intro m hm
  obtain ⟨a,d,ha,hd,y,hy⟩ := h (m-1)
  rw [show 2*(m-1)+2 = m+m by omega, Finset.prod_range_add] at hy
  let A := ∏ i ∈ range m, (a+i*d)
  let B := ∏ i ∈ range m, (a+(m+i)*d)
  change A*B+1=y*y at hy
  have hA : 0 < A := Finset.prod_pos (fun _ _ => by omega)
  have hB : 0 < B := Finset.prod_pos (fun _ _ => by omega)
  have hpos : 1 < y := by nlinarith [Nat.mul_pos hA hB]
  obtain ⟨z,hz⟩ : ∃ z : ℕ, y=z+1 := ⟨y-1,by omega⟩
  rw [hz] at hy
  have hz' : A*B = z*(z+2) := by nlinarith
  obtain ⟨u,r,⟨v,hu⟩,⟨s,hr⟩,hur⟩ := Nat.dvd_mul.mp (show z ∣ A*B from ⟨z+2,hz'⟩)
  refine ⟨a,d,u,v,r,s,ha,hd,hu,hr,?_⟩
  rw [hur]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < z by omega)
  calc
    z * (v*s) = A*B := by rw [hu,hr,← hur]; ring
    _ = z*(z+2) := hz'


end OMA.R_oeis_a092959_R1_H2_R1
