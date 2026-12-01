import OMAStatements.S_mo_281981
open OMA.S_mo_281981 Finset
open scoped BigOperators
namespace GridProof
private lemma proj {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {t : ℝ} (ht : |t| ≤ 1) : ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ x i = t := by
  classical
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; split at this <;> simp_all
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => (if k = i then t else 0) + (if k = j then Real.sqrt (1-t^2) else 0))
  refine ⟨x, ?_, by simp [x, Ne.symm hji]⟩
  have hsq (k : Fin n) : ‖x k‖^2 = (if k = i then t^2 else 0) + (if k = j then 1-t^2 else 0) := by
    have hh : 0 ≤ 1-t^2 := by nlinarith [sq_abs t, mul_self_le_mul_self (abs_nonneg t) ht]
    by_cases h : k = i <;> by_cases h' : k = j <;> simp_all [x, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
  rw [EuclideanSpace.norm_eq]; simp only [hsq, sum_add_distrib]; simp
private lemma lower {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 < e) {A : Fin n → Finset ℝ} (ha : Covers A e) : (n : ℝ)/e ≤ cost A := by
  classical
  have aux (i : Fin n) : 1/e ≤ ((A i).card : ℝ) := by
    have sub : Set.Ioo (-1 : ℝ) 1 ⊆ ⋃ a ∈ A i, Set.Ioo (a-e) (a+e) := by
      intro t ht
      obtain ⟨x,hx,hit⟩ := proj hn i (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
      obtain ⟨y,hy,hd⟩ := ha x hx
      have h := (PiLp.dist_apply_le x y i).trans_lt hd
      rw [Real.dist_eq, hit, abs_lt] at h
      exact Set.mem_iUnion₂.mpr ⟨y i,hy i,by constructor <;> linarith [h.1,h.2]⟩
    have H := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) sub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    simp only [Real.volume_Ioo] at H
    simp_rw [show ∀ a : ℝ, a+e-(a-e)=2*e by intro; ring] at H
    rw [sum_const, ← ENNReal.ofReal_nsmul] at H
    have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
    rw [nsmul_eq_mul] at hh
    apply (div_le_iff₀ he).mpr
    linarith
  simpa [cost, div_eq_mul_inv] using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => aux i)
private lemma bracket {q b : ℝ} (hq : 1 ≤ q) (hb : 1 ≤ b) (K : ℕ) (h : b ≤ q^K) : ∃ k ≤ K, q^k ≤ b ∧ b ≤ q^k*q := by
  induction K with
  | zero => exact ⟨0, le_rfl, by simpa, by simpa using (h.trans (by simpa using hq))⟩
  | succ K ih =>
    by_cases hh : b ≤ q^K
    · obtain ⟨k,hk,hs⟩ := ih hh
      exact ⟨k,by omega,hs⟩
    · exact ⟨K,by omega,by linarith,by simpa [pow_succ] using h⟩
private lemma est {e s t u : ℝ} (he : 0 < e) (hs : 0 < s) (h1 : u ≤ 1+abs t*s) (h2 : 1+abs t*s ≤ u*(1+e/3)) : let v := (u-1)/s; let a := if 0 ≤ t then v else -v; dist t a ^2 ≤ (2*t^2+2*(1/s)^2)*(e/3)^2 := by
  dsimp only
  let v := (u-1)/s
  let a := if 0 ≤ t then v else -v
  change dist t a ^2 ≤ _
  have hv : v ≤ abs t := (div_le_iff₀ hs).mpr (by linarith)
  have hw : abs t-v ≤ (abs t+1/s)*(e/3) := by
    have hh := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ e/3)
    dsimp [v]; field_simp [hs.ne']; nlinarith
  have hd : dist t a = abs t-v := by
    rw [Real.dist_eq]; dsimp [a]; split <;> rename_i hh
    · rw [abs_of_nonneg hh] at hv ⊢; exact abs_of_nonneg (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hh)] at hv ⊢; rw [abs_of_nonpos (by linarith : t - -v ≤ 0)]; ring
  rw [hd]
  have H := (sq_le_sq₀ (by linarith : 0 ≤ abs t-v) (by positivity)).mpr hw
  have J := mul_le_mul_of_nonneg_right (show (abs t+1/s)^2 ≤ 2*t^2+2*(1/s)^2 by nlinarith [sq_nonneg (abs t-1/s),sq_abs t]) (sq_nonneg (e/3))
  nlinarith only [H,J]
private lemma upper (n : ℕ) (hn : 0 < n) (e : ℝ) (he : 0 < e) : ∃ A : Fin n → Finset ℝ, Covers A e ∧ cost A ≤ n*(2*(steps n e+1)) := by
  classical
  let K := steps n e
  have hK : Real.log (1+Real.sqrt n)/Real.log (1+e/3) ≤ K := Nat.le_ceil _
  let s : ℝ := Real.sqrt n
  have hs : 0 < s := by dsimp [s]; positivity
  let q := 1+e/3
  have hq : 1 < q := by dsimp [q]; linarith
  have hp : 1+s ≤ q^K := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos (by linarith : 0 < q) _)).mp
    rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos hq)).mp hK
  let v (k : ℕ) := (q^k-1)/s
  let R := range (K+1)
  let A := R.image v ∪ R.image (fun k => -v k)
  refine ⟨fun _ => A, ?_, ?_⟩
  swap
  · have h := (card_union_le _ _).trans (Nat.add_le_add (card_image_le (f := v) (s := R)) (card_image_le (f := fun k => -v k) (s := R)))
    have hc : A.card ≤ 2*(K+1) := by simpa [R,two_mul,A] using h
    simpa [cost,K] using Nat.mul_le_mul_left n hc
  intro x hx
  have aux (i : Fin n) : ∃ a ∈ A, dist (x i) a ^2 ≤ (2*(x i)^2+2*(1/s)^2)*(e/3)^2 := by
    let t := x i
    have ht : abs t ≤ 1 := by simpa [t,hx, Real.norm_eq_abs] using PiLp.norm_apply_le x i
    obtain ⟨k,hk,h1,h2⟩ := bracket hq.le (show 1 ≤ 1+abs t*s by linarith [mul_nonneg (abs_nonneg t) hs.le]) K (le_trans (by nlinarith [mul_le_mul_of_nonneg_right ht hs.le] : 1+abs t*s ≤ 1+s) hp)
    refine ⟨if 0 ≤ t then v k else -v k, ?_, est he hs h1 h2⟩
    have hk' : k ∈ R := mem_range.mpr (by omega)
    split
    · exact mem_union_left _ (mem_image_of_mem _ hk')
    · exact mem_union_right _ (mem_image_of_mem _ hk')
  choose a ha hd using aux
  refine ⟨WithLp.toLp 2 a, ha, ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' he]
  have hsum : ∑ i, (x i)^2 = 1 := by simpa [EuclideanSpace.norm_eq] using hx
  have hs2 : s^2 = n := Real.sq_sqrt (by positivity)
  have hh : (n:ℝ)*(1/s)^2 = 1 := by rw [← hs2]; field_simp
  have H := sum_le_sum (s := univ) (fun i _ => hd i)
  rw [← sum_mul, sum_add_distrib, ← mul_sum,hsum] at H
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  change ∑ i, dist (x i) (a i)^2 < e^2
  have J : (n:ℝ)*(2*(1/s)^2)=2 := by linarith
  rw [J] at H
  nlinarith [sq_pos_of_pos he]
private lemma oneDim (e : ℝ) (he : 0 < e) (A : Fin 1 → Finset ℝ) (ha : Covers A e) (hm : ∀ B : Fin 1 → Finset ℝ, Covers B e → cost A ≤ cost B) : cost A = if e ≤ 1 then 2 else 1 := by
  classical
  let pt (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => r)
  have norm1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hp (r : ℝ) : pt r 0 = r := rfl
  obtain ⟨y,hy,dy⟩ := ha (pt 1) (by rw [norm1,hp]; norm_num)
  obtain ⟨z,hz,dz⟩ := ha (pt (-1)) (by rw [norm1,hp]; norm_num)
  split <;> rename_i h
  · apply le_antisymm
    · let B : Fin 1 → Finset ℝ := fun _ => {1,-1}
      have hb : Covers B e := by
        intro x hx
        rw [norm1, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hx
        refine ⟨x,?_,by simpa using he⟩
        intro i
        fin_cases i
        simpa [B] using hx
      have hc : cost B = 2 := by norm_num [cost,B,Fin.sum_univ_one]
      exact hc ▸ hm B hb
    · by_contra! hlt
      have hc : (A 0).card ≤ 1 := by simpa [cost,Fin.sum_univ_one] using (show cost A ≤ 1 by omega)
      have hyz := card_le_one.mp hc _ (hy 0) _ (hz 0)
      have d1 := (PiLp.dist_apply_le (pt 1) y 0).trans_lt dy
      have d2 := (PiLp.dist_apply_le (pt (-1)) z 0).trans_lt dz
      rw [Real.dist_eq,hp,abs_lt,hyz] at d1
      rw [Real.dist_eq,hp,abs_lt] at d2
      linarith [d1.2,d2.1]
  · apply le_antisymm
    · let B : Fin 1 → Finset ℝ := fun _ => {0}
      have hb : Covers B e := by
        intro x hx
        exact ⟨0, by simp [B], by simpa [hx] using (lt_of_not_ge h)⟩
      simpa [B,cost,Fin.sum_univ_one] using hm B hb
    · simpa [cost,Fin.sum_univ_one] using (one_le_card.mpr ⟨_,hy 0⟩)
end GridProof
open GridProof
theorem OMA.solution : type_of% @OMA.S_mo_281981.main := by
  classical
  intro n hn e he
  obtain ⟨G,hG,hbound⟩ := upper n hn e he
  let P (k : ℕ) := ∃ A : Fin n → Finset ℝ, Covers A e ∧ cost A = k
  have hp : ∃ k,P k := ⟨_,G,hG,rfl⟩
  obtain ⟨A,hA,hcost⟩ := Nat.find_spec hp
  have hm (B : Fin n → Finset ℝ) (hb : Covers B e) : cost A ≤ cost B := hcost ▸ Nat.find_min' hp (show P (cost B) from ⟨B,hb,rfl⟩)
  refine ⟨A,hA,hm,(hm G hG).trans hbound,fun hh => lower hh he hA,?_⟩
  rintro rfl
  exact oneDim e he A hA hm
