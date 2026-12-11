import SixfoldExtrema

open Set Filter Topology
namespace TriLower

private noncomputable def rate (m : {n : ℕ // 15 ≤ n}) : ℝ :=
  (maxSixfold m.1 : ℝ)/((m.1:ℝ)-1)

/-- Candidate for the asymptotic maximum: take the best number of marks
per tile added by replacing one tile in a dissection. -/
noncomputable def sixfoldDensity : ℝ := sSup (range rate)

private theorem rate_nonneg (m) : 0 ≤ rate m := by
  have h : (15:ℝ) ≤ m.1 := by exact_mod_cast m.property
  unfold rate
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem rate_bounded (m) : rate m ≤ 1/6 := by
  obtain ⟨_,bound⟩ := maxSixfold_bounds m.property
  have h : (15:ℝ) ≤ m.1 := by exact_mod_cast m.property
  have b : 6*(maxSixfold m.1:ℝ)+12 ≤ m.1 := by exact_mod_cast bound
  apply (div_le_iff₀ (by linarith : 0 < (m.1:ℝ)-1)).mpr
  linarith

private theorem bounded : BddAbove (range rate) := ⟨1/6, by rintro _ ⟨m,rfl⟩; exact rate_bounded m⟩
private theorem rate_le (m) : rate m ≤ sixfoldDensity := le_csSup bounded (mem_range_self m)
private theorem rates_nonempty : (range rate).Nonempty := ⟨_,mem_range_self ⟨15,by decide⟩⟩

theorem sixfold_density_bounds : 1/16 ≤ sixfoldDensity ∧ sixfoldDensity ≤ 1/6 := by
  have non : 0 ≤ sixfoldDensity := (rate_nonneg ⟨15,by decide⟩).trans (rate_le _)
  constructor
  · by_contra! small
    have gap : 0 < 1-16*sixfoldDensity := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (31/(1-16*sixfoldDensity))
    let n := N+15
    have large : 15 ≤ n := by dsimp [n]; omega
    have side : (15:ℝ) ≤ n := by exact_mod_cast large
    have upper := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp (rate_le ⟨n,large⟩)
    have low := (maxSixfold_bounds large).1
    have approx : n ≤ 16*maxSixfold n+30 := by omega
    have realApprox : (n:ℝ) ≤ 16*(maxSixfold n:ℝ)+30 := by exact_mod_cast approx
    have big := (div_lt_iff₀ gap).mp hN
    have more : (N:ℝ) ≤ n := by dsimp [n]; push_cast; linarith
    have contradiction := mul_le_mul_of_nonneg_right more gap.le
    nlinarith
  · exact csSup_le rates_nonempty (by rintro _ ⟨m,rfl⟩; exact rate_bounded m)

private theorem block_lower
    (combine : ∀ m n, 14 ≤ m → 15 ≤ n →
      maxSixfold (m+1)+maxSixfold n ≤ maxSixfold (m+n))
    (m : {n : ℕ // 15 ≤ n}) {n : ℕ} (large : 15 ≤ n) :
    rate m*((n:ℝ)-m.1-15) ≤ maxSixfold n := by
  let t := m.1-1
  have ht : 14 ≤ t := by dsimp [t]; omega
  have tm : t+1=m.1 := by dsimp [t]; omega
  let q := (n-15)/t
  let r := (n-15)%t+15
  have rpos : 15 ≤ r := by dsimp [r]; omega
  have build (j : ℕ) : j*maxSixfold m.1 ≤ maxSixfold (t*j+r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := combine t (t*j+r) ht (by omega)
      rw [tm] at step
      rw [Nat.succ_mul,Nat.mul_succ]
      rw [show t*j+t+r=t+(t*j+r) by omega]
      omega
  have split : t*q+r=n := by
    have sum := Nat.mod_add_div (n-15) t
    dsimp [q,r]; omega
  have floor := build q
  rw [split] at floor
  have f : (q:ℝ)*(maxSixfold m.1:ℝ) ≤ maxSixfold n := by exact_mod_cast floor
  have rmax : r ≤ m.1+15 := by
    have h := Nat.mod_lt (n-15) (by omega : 0<t)
    dsimp [r]; omega
  have natural : n ≤ t*q+(m.1+15) := by omega
  have realbound : (n:ℝ) ≤ (t:ℝ)*q+(m.1+15) := by exact_mod_cast natural
  have tl : (t:ℝ)=(m.1:ℝ)-1 := by exact_mod_cast (show (t:ℤ)=m.1-1 by omega)
  have tp : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have prod : rate m*(t:ℝ)=maxSixfold m.1 := by
    unfold rate; rw [←tl]; exact div_mul_cancel₀ _ tp.ne'
  calc
    _ ≤ rate m*((t:ℝ)*q) := mul_le_mul_of_nonneg_left (by linarith) (rate_nonneg m)
    _ = (q:ℝ)*maxSixfold m.1 := by rw [←prod]; ring
    _ ≤ _ := f

theorem sixfold_density_limit_of_gluing
    (combine : ∀ m n, 14 ≤ m → 15 ≤ n →
      maxSixfold (m+1)+maxSixfold n ≤ maxSixfold (m+n)) :
    Tendsto (fun n : ℕ => (maxSixfold n : ℝ)/n) atTop (𝓝 sixfoldDensity) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup rates_nonempty hl
    have lim : Tendsto (fun n : ℕ => rate m-rate m*((m.1:ℝ)+15)/(n:ℝ)) atTop (𝓝 (rate m)) := by
      simpa using (tendsto_const_nhds (x:=rate m)).sub
        ((tendsto_const_nhds (x:=rate m*((m.1:ℝ)+15))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [lim.eventually (lt_mem_nhds hm),eventually_ge_atTop 15] with n del hn
    have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    apply del.trans_le
    apply (le_div_iff₀ pos).mpr
    have lower := block_lower combine m hn
    rw [sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [lower]
  · intro L larger
    filter_upwards [eventually_ge_atTop 15] with n hn
    apply lt_of_le_of_lt _ larger
    have side : (15:ℝ) ≤ n := by exact_mod_cast hn
    have upper := (div_le_iff₀ (by linarith : 0<(n:ℝ)-1)).mp (rate_le ⟨n,hn⟩)
    have non := (rate_nonneg ⟨n,hn⟩).trans (rate_le _)
    apply (div_le_iff₀ (by linarith : 0<(n:ℝ))).mpr
    linarith

end TriLower
#print axioms TriLower.sixfold_density_bounds
#print axioms TriLower.sixfold_density_limit_of_gluing
