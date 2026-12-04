import OMAReductions.R_oeis_a352503_R1_H2_R1

namespace CubeWindows

private def low (n : ℕ) := ((1 : ℕ) <<< n)-1

private lemma low_bit {n i : ℕ} (h : i < n) : (low n).testBit i = true := by
  simp only [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact h

/-- Add a whole family of summands while retaining only the low part of the set. -/
private def sums (f : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sums f base j ||| ((base <<< f j) &&& low 32000000)

private lemma unpack {f : ℕ → ℕ} {base count i : ℕ} (h : (sums f base count).testBit i = true) :
    ∃ j < count, ∃ u, base.testBit u = true ∧ f j + u = i := by
  induction count with
  | zero => simp [sums] at h
  | succ j ih =>
    simp only [sums,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨⟨hj,hit⟩,_⟩
    · obtain ⟨k,hk,u,hu,he⟩ := ih h
      exact ⟨k,by omega,u,hu,he⟩
    · exact ⟨j,by omega,i-f j,hit,by omega⟩

private def sixth := sums (fun t => t^6) 1 18
private def fifth := sums (fun z => 5*z^3) sixth 186
private def fourth := sums (fun y => 4*y^3) fifth 200
private def base := sums (fun x => 2*x^3) fourth 252

private lemma base_sound {i : ℕ} (h : base.testBit i = true) :
    ∃ x y z t : ℕ, i = 2*x^3 + 4*y^3 + 5*z^3 + t^6 := by
  obtain ⟨x,_,u,hu,hx⟩ := unpack (base := fourth) h
  obtain ⟨y,_,v,hv,hy⟩ := unpack (base := fifth) hu
  obtain ⟨z,_,s,hs,hz⟩ := unpack (base := sixth) hv
  obtain ⟨t,_,r,hr,ht⟩ := unpack (base := 1) hs
  have hr0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
  change 2*x^3 + u = i at hx
  change 4*y^3 + v = u at hy
  change 5*z^3 + s = v at hz
  change t^6 + r = s at ht
  exact ⟨x,y,z,t,by omega⟩

/-- Use the ten consecutive positive cubes ending at the start of a band. -/
private def window (b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => window b j k ||| (b >>> (j^3-(j-k)^3))

private lemma window_sound {j k i : ℕ} (hk : k ≤ j) (h : (window base j k).testBit i = true) :
    ∃ w x y z t : ℕ, 0 < w ∧ j^3+i = w^3 + 2*x^3 + 4*y^3 + 5*z^3 + t^6 := by
  induction k with
  | zero => simp [window] at h
  | succ k ih =>
    simp only [window,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h | h
    · exact ih (by omega) h
    · obtain ⟨x,y,z,t,he⟩ := base_sound h
      have hc := Nat.pow_le_pow_left (Nat.sub_le j k) 3
      exact ⟨j-k,x,y,z,t,by omega,by omega⟩

private def width (j : ℕ) := min ((j+1)^3) 1000000001 - j^3

private def ok (b j : ℕ) : Bool :=
  let mask := low (width j)
  (window b j 10 &&& mask) == mask

private lemma use_band {j i} (h : ok base j = true) (hi : i < width j) (hj : 10 ≤ j) :
    ∃ w x y z t : ℕ, 0 < w ∧ j^3+i = w^3 + 2*x^3 + 4*y^3 + 5*z^3 + t^6 := by
  have hc : (window base j 10 &&& low (width j)) = low (width j) := beq_iff_eq.mp h
  have hz := congrArg (fun n : ℕ => n.testBit i) hc
  exact window_sound hj (by simpa only [Nat.testBit_and,low_bit hi,Bool.and_true] using hz)

private def allBands (b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => allBands b k && ok b (100+k)

private theorem band_at {b count j : ℕ} (h : allBands b count = true)
    (lo : 100 ≤ j) (hi : j < 100+count) : ok b j = true := by
  induction count with
  | zero => omega
  | succ k ih =>
    simp only [allBands,Bool.and_eq_true] at h
    by_cases last : j = 100+k
    · exact last.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked : allBands base 901 = true := by decide +kernel


end CubeWindows

open CubeWindows in
theorem OMA.solution : OMA.R_oeis_a352503_R1_H2_R1.H1 := by
  intro n hlow hhigh _
  let P := fun j : ℕ => j^3 ≤ n
  let j := Nat.findGreatest P 1000
  have start : P 100 := by dsimp [P]; omega
  have hj : 100 ≤ j := Nat.le_findGreatest (by decide) start
  have hcap : j ≤ 1000 := Nat.findGreatest_le _
  have hjn : j^3 ≤ n := Nat.findGreatest_spec (by decide : 100 ≤ 1000) start
  have hup : n < (j+1)^3 := by
    by_cases eq : j = 1000
    · rw [eq]; omega
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (n := 1000) (k := j+1) (Nat.lt_succ_self j) (by omega))
  have hb := band_at checked hj (by omega)
  have hw : n-j^3 < width j := by unfold width; omega
  have hs := use_band hb hw (by omega)
  rwa [Nat.add_sub_of_le hjn] at hs
