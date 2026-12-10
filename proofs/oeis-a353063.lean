import OMAStatements.S_oeis_a353063

open OMA.S_oeis_a353063

namespace OMA.P_oeis_a353063

lemma os (m k : ℕ) : orbit (m+1) k = step (orbit m k) := by
  exact Function.iterate_succ_apply' step m k

lemma step_shift (x b : ℕ) :
    step (x + 2*b) = step x + (if x % 2 = 0 then b else 3*b) := by
  have h : (x+2*b)%2 = x%2 := by omega
  unfold step
  rw [h]
  split <;> omega

lemma shift (m k : ℕ) : ∃ a : ℕ, a%2 = 1 ∧
    (∀ t : ℕ, orbit m (k+2^m*t) = orbit m k+a*t) ∧
    (k<2^m → orbit m k<a) := by
  induction m generalizing k with
  | zero =>
    refine ⟨1, by decide, ?_, ?_⟩
    · intro t
      simp [orbit]
    · simp [orbit]
  | succ m ih =>
    let L : ℕ := 2^m
    have hL : 0<L := by positivity
    let r := k%L
    let q := k/L
    have hr : r<L := Nat.mod_lt _ hL
    have hk : r+L*q=k := Nat.mod_add_div k L
    obtain ⟨a, ha, hs, hb⟩ := ih r
    have hn := hb hr
    let x := orbit m r+a*q
    have hx : orbit m k=x := by
      rw [← hk]
      exact hs q
    have ht (t : ℕ) : orbit m (k+2^(m+1)*t)=x+2*(a*t) := by
      have he : k+2^(m+1)*t = r+L*(q+2*t) := by
        rw [pow_succ, ← hk]
        change r+L*q+L*2*t = r+L*(q+2*t)
        ring
      rw [he]
      change orbit m (r+2^m*(q+2*t)) = x+2*(a*t)
      rw [hs]
      dsimp [x]
      ring
    have hbase : orbit (m+1) k=step x := by rw [os,hx]
    have hsmall (h : k<2^(m+1)) : x<2*a := by
      have hq : q<2 := by
        apply (Nat.div_lt_iff_lt_mul hL).2
        simpa [pow_succ, L, Nat.mul_comm] using h
      have hc : q=0 ∨ q=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq)
      rcases hc with hc | hc <;> dsimp [x] <;> rw [hc] <;> simp <;> omega
    by_cases hp : x%2=0
    · refine ⟨a, ha, ?_, ?_⟩
      · intro t
        rw [os, ht, step_shift, if_pos hp, hbase]
      · intro h
        rw [hbase, step, if_pos hp]
        have := hsmall h
        omega
    · refine ⟨3*a, by omega, ?_, ?_⟩
      · intro t
        rw [os, ht, step_shift, if_neg hp, hbase]
        ring
      · intro h
        rw [hbase, step, if_neg hp]
        have := hsmall h
        omega

def d (n : ℕ) : ℤ := if n%2=0 then -(2*(n:ℤ)+1) else 2*(n:ℤ)+1

lemma cd (m k : ℕ) : centeredDifference m k = d (orbit m k) := by
  unfold centeredDifference d
  rw [os]
  generalize orbit m k = n
  unfold step
  split <;> rename_i hp <;> simp [hp] <;> omega

lemma shift_d (n a : ℕ) (ha : a%2=1) :
    d (n+a) + d n = if n%2=0 then 2*(a:ℤ) else -(2*(a:ℤ)) := by
  by_cases hp : n%2=0
  · have h : (n+a)%2≠0 := by omega
    simp [d, hp, h]
    ring
  · have h : (n+a)%2=0 := by omega
    simp [d, hp, h]
    ring

lemma recur (n a : ℕ) (ha : a%2=1) :
    d (n+a+a)+2*d (n+a)+d n=0 := by
  have h1 := shift_d n a ha
  have h2 := shift_d (n+a) a ha
  by_cases hp : n%2=0
  · have h : (n+a)%2≠0 := by omega
    simp [hp,h] at h1 h2
    linarith
  · have h : (n+a)%2=0 := by omega
    simp [hp,h] at h1 h2
    linarith

lemma pos_orbit (m k : ℕ) (hk : 0<k) : 0<orbit m k := by
  induction m with
  | zero => exact hk
  | succ m ih =>
    rw [os,step]
    split <;> omega

lemma pair_value (m : ℕ) (first second : ℕ → ℤ) (hrow : IsRow m first second)
    (k : ℕ) (hk : 0<k) (hL : k<2^m) :
    pairedValue first second k = (orbit m k:ℚ) := by
  obtain ⟨a,ha,hs,hb⟩ := shift m k
  have hn := hb hL
  have hni : orbit m k+1≤a := hn
  have hnq : (orbit m k:ℚ)+1≤(a:ℚ) := by exact_mod_cast hni
  have haq : (0:ℚ)≤a := by positivity
  obtain ⟨h0,h1,_⟩ := hrow k hk (Nat.le_of_lt hL)
  have hi : orbit m (k+2^m)=orbit m k+a := by simpa using hs 1
  rw [cd] at h0
  rw [cd,cd,hi] at h1
  have hd := shift_d (orbit m k) a ha
  by_cases hp : orbit m k%2=0
  · simp [d,hp] at h0
    simp [hp] at hd
    have hf : first k=2*(a:ℤ)-2*(orbit m k:ℤ)-1 := by
      simp [d,hp] at h1
      have hh : (orbit m k+a)%2≠0 := by omega
      simp [d,hh] at h1
      linarith
    have hg : second k= -(a:ℤ) := by linarith
    rw [pairedValue,hf,hg]
    push_cast
    rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
    ring
  · simp [d,hp] at h0
    simp [hp] at hd
    have hf : first k=2*(orbit m k:ℤ)+1-2*(a:ℤ) := by
      have hh : (orbit m k+a)%2=0 := by omega
      simp [d,hp,hh] at h1
      push_cast at h1
      linarith
    have hg : second k=(a:ℤ) := by linarith
    rw [pairedValue,hf,hg]
    push_cast
    rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
    ring

end OMA.P_oeis_a353063

open OMA.P_oeis_a353063

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m
    choose a ha hs hb using shift m
    refine ⟨fun k => centeredDifference m (k+2^m)+2*centeredDifference m k,
      fun k => if orbit m k%2=0 then -(a k:ℤ) else (a k:ℤ), ?_⟩
    intro k hk hL
    dsimp
    have h1 : orbit m (k+2^m)=orbit m k+a k := by simpa using hs k 1
    refine ⟨?_, rfl, ?_⟩
    · rw [cd,cd,h1]
      have h := shift_d (orbit m k) (a k) (ha k)
      split <;> rename_i hp <;> simp [hp] at h <;> linarith
    · intro t
      simp only [cd,hs]
      have h := recur (orbit m k+a k*t) (a k) (ha k)
      convert h using 2 <;> ring
  · exact pair_value
  · intro h k hk
    obtain ⟨m,f,g,hr,hl,hv⟩ := h k hk
    rw [pair_value m f g hr k hk hl] at hv
    have hle : orbit m k≤2 := by exact_mod_cast hv
    have hpos := pos_orbit m k hk
    have hc : orbit m k=1 ∨ orbit m k=2 := by omega
    rcases hc with hc | hc
    · exact ⟨m,hc⟩
    · exact ⟨m+1,by rw [os,hc]; decide⟩
