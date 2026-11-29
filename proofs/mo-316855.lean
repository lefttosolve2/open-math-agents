import OMAStatements.S_mo_316855

open OMA.S_mo_316855

private theorem gridInterior {p N : ℕ} (b : Fin p) (i : Fin N) :
    0 < coord b i ∧ coord b i ≤ p*N := by
  have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt b.isLt)
  dsimp [coord]; rw [Nat.succ_mul] at this; omega

private theorem barrierPos {p N t : ℕ} (ht : 0 < t) (hu : t ≤ p*N) :
    0 < barrier p N t := by
  unfold barrier
  apply mul_pos (by exact_mod_cast ht)
  apply sub_pos.mpr
  exact_mod_cast (show t < p*N+1 by omega)

private theorem interpolation {p N : ℕ} (b : Fin p) (i : Fin N) :
    (((N:ℝ)-i.val)/((N:ℝ)+1)) * barrier p N (b.val*N) +
    (((i.val:ℝ)+1)/((N:ℝ)+1)) * barrier p N (b.val*N+N+1) +
    ((i.val:ℝ)+1)*((N:ℝ)-i.val) = barrier p N (coord b i) := by
  unfold barrier coord
  push_cast
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw _ htest z v hv hn he
  classical
  obtain ⟨a₀,b₀,i₀,hv₀⟩ := hn
  let s := (Finset.univ : Finset (Fin d × Fin (p*N+2)))
  let ratio (x : Fin d × Fin (p*N+2)) := ‖v x.1 x.2.val‖ / barrier p N x.2.val
  have mempt : (a₀, (⟨coord b₀ i₀, by have := gridInterior b₀ i₀; omega⟩ : Fin (p*N+2))) ∈ s :=
    Finset.mem_univ _
  obtain ⟨⟨a,t⟩, _, hmax⟩ := Finset.exists_max_image s ratio ⟨_, mempt⟩
  let M := ratio (a,t)
  have hM : 0 < M := (div_pos (norm_pos_iff.mpr hv₀)
    (barrierPos (gridInterior b₀ i₀).1 (gridInterior b₀ i₀).2)).trans_le (hmax _ mempt)
  have inner : 0 < t.val ∧ t.val ≤ p*N := by
    by_contra hnot
    have ht := t.isLt
    have : t.val = 0 ∨ t.val = p*N+1 := by omega
    rcases this with hz | hz <;> simp [M,ratio,hz,hv] at hM
  have bound (k : Fin d) (x : ℕ) (hx : x ≤ p*N+1) :
      ‖v k x‖ ≤ M * barrier p N x := by
    by_cases h0 : x = 0
    · simp [h0, hv, barrier]
    by_cases h1 : x = p*N+1
    · simp [h1, hv, barrier]
    exact (div_le_iff₀ (barrierPos (by omega) (by omega))).mp
      (hmax (k,⟨x,by omega⟩) (Finset.mem_univ _))
  have attain : ‖v a t.val‖ = M * barrier p N t.val := by
    change _ = (‖v a t.val‖ / barrier p N t.val) * _
    field_simp [(barrierPos inner.1 inner.2).ne']
  let b : Fin p := ⟨(t.val-1)/N, (Nat.div_lt_iff_lt_mul hN).mpr (by omega)⟩
  let i : Fin N := ⟨(t.val-1)%N, Nat.mod_lt _ hN⟩
  have ht : coord b i = t.val := by
    have eqn := Nat.mod_add_div (t.val-1) N
    dsimp [coord,b,i]; rw [Nat.mul_comm N ((t.val-1)/N)] at eqn; omega
  let L : ℝ := ((N:ℝ)-i.val)/((N:ℝ)+1)
  let R : ℝ := ((i.val:ℝ)+1)/((N:ℝ)+1)
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr (by exact_mod_cast i.isLt.le)) (by positivity)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have endpt : b.val*N+N ≤ p*N := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right N (Nat.succ_le_of_lt b.isLt)
  have left := mul_le_mul_of_nonneg_left (bound a (b.val*N) (by omega)) hL
  have right := mul_le_mul_of_nonneg_left (bound a (b.val*N+N+1) (by omega)) hR
  let S := ∑ j, |green h i j| * w j * barrier p N (coord b j)
  have rows (k : Fin d) :
      ‖∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤ M*S := by
    refine (norm_sum_le _ _).trans ?_
    change _ ≤ M * ∑ j, _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    have := mul_le_mul_of_nonneg_left (bound k (coord b j) (by have := gridInterior b j; omega))
      (mul_nonneg (abs_nonneg (green h i j)) (hw j))
    linarith only [this]
  have pert : ‖∑ k, (J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤
      (∑ k, |J a k|) * (M*S) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (rows k) (abs_nonneg _)
  have mainbound := norm_add_le ((L:ℂ) * v a (b.val*N) + (R:ℂ) * v a (b.val*N+N+1))
    (∑ k, (J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j))
  have sides := norm_add_le ((L:ℂ)*v a (b.val*N)) ((R:ℂ)*v a (b.val*N+N+1))
  change ‖action J h w v a b i‖ ≤ _ at mainbound
  rw [← he, norm_mul, ht, attain] at mainbound
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL,
    abs_of_nonneg hR] at sides
  have interp := interpolation b i
  change L * _ + R * _ + _ = _ at interp
  rw [ht] at interp
  have strict := mul_lt_mul_of_pos_left (htest a b i) hM
  change M * ((∑ k, |J a k|) * S) < _ at strict
  apply (mul_lt_mul_iff_left₀ (mul_pos hM (barrierPos inner.1 inner.2))).mp
  · rw [one_mul]
    nlinarith only [mainbound,sides,pert,left,right,strict,congrArg (M * ·) interp]

