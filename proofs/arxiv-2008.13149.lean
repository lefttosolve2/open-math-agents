import OMAStatements.S_arxiv_2008_13149

namespace OMA.X_arxiv_2008_13149

open Complex Finset Filter Set
open scoped Topology

private def root (q : ℂ) (k : ℕ) : ℂ := q ^ (2*k+1)

private def series (N : ℕ) (a z : ℂ) : ℂ := ∑ j ∈ range N, (a*z)^j

private noncomputable def term (N : ℕ) (a z : ℂ) : ℂ :=
  (1+z^N) / ((1-a*z)*(1-a⁻¹*z))

private lemma root_pow {q : ℂ} {N : ℕ} (hq : q^N = -1) (k : ℕ) :
    root q k ^ N = -1 := by
  rw [root, ← pow_mul, Nat.mul_comm, pow_mul, hq, pow_add, pow_mul]
  norm_num

private lemma reciprocal_pow {a : ℂ} {N : ℕ} (ha : a^N = -1) : (a⁻¹)^N = -1 := by
  rw [inv_pow,ha]
  norm_num

private lemma factor_ne {a z : ℂ} {N : ℕ} (ha : a^N = -1) (hz : z^N ≠ -1) :
    1-a*z ≠ 0 := by
  intro h
  have h' : a*z=1 := by exact (sub_eq_zero.mp h).symm
  have hp := congrArg (fun w : ℂ => w^N) h'
  simp only [mul_pow,one_pow,ha,neg_one_mul] at hp
  exact hz (neg_eq_iff_eq_neg.mp hp)

private lemma geom_quot {a z : ℂ} {N : ℕ} (ha : a^N = -1) (hz : z^N ≠ -1) :
    (1+z^N)/(1-a*z) = series N a z := by
  apply (div_eq_iff (factor_ne ha hz)).mpr
  simpa [series, mul_pow, ha, sub_neg_eq_add] using (geom_sum_mul_neg (a*z) N).symm

private lemma sum_div_aux (x y t : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x+y-x*y)*(t/(x*y)) = t/x+t/y-t := by
  field_simp
  ring

private lemma term_identity {a z : ℂ} {N : ℕ} (ha : a^N = -1) (hz : z^N ≠ -1) :
    (1-z^2)*term N a z = series N a z + series N a⁻¹ z - (1+z^N) := by
  have h1 := factor_ne ha hz
  have h2 := factor_ne (reciprocal_pow ha) hz
  have ha0 : a ≠ 0 := by
    intro h
    rcases eq_or_ne N 0 with rfl | hN
    · norm_num at ha
    · simp [h,hN] at ha
  have hm : a*a⁻¹=1 := mul_inv_cancel₀ ha0
  have hf : 1-z^2 = (1-a*z)+(1-a⁻¹*z)-(1-a*z)*(1-a⁻¹*z) := by
    linear_combination z^2 * hm
  rw [← geom_quot ha hz, ← geom_quot (reciprocal_pow ha) hz,term,hf]
  exact sum_div_aux _ _ _ h1 h2

private lemma root_reflect {q : ℂ} {N k : ℕ} (hN : 0 < N) (hk : k < N) (hq : q ^ N = -1) :
    root q (N-1-k) = (root q k)⁻¹ := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h,hN.ne'] at hq
  have ha := pow_ne_zero (2*k+1) hq0
  have hz : root q (N-1-k) * root q k = 1 := by
    rw [root, root, ← pow_add, show 2*(N-1-k)+1+(2*k+1)=N*2 by omega, pow_mul, hq]
    norm_num
  exact (eq_inv_of_mul_eq_one_left hz)

private lemma sum_pairs {q : ℂ} {m : ℕ} (hm : 0 < m) (hq : q^(2*m) = -1) (F : ℂ→ℂ) :
    ∑ k ∈ range m, (F (root q k) + F (root q k)⁻¹) =
      ∑ k ∈ range (2*m), F (root q k) := by
  rw [sum_add_distrib, two_mul, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun k => F (root q (m+k))) m]
  apply sum_congr rfl
  intro k hk
  have hkm := mem_range.mp hk
  have he : m+(m-1-k) = 2*m-1-k := by omega
  rw [he, root_reflect (by omega : 0 < 2*m) (by omega) hq]

private lemma sum_series {q z : ℂ} {N : ℕ} (hN : 0 < N) (hq : IsPrimitiveRoot (q^2) N) :
    ∑ k ∈ range N, series N (root q k) z = (N : ℂ) := by
  unfold series
  rw [sum_comm]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    have jr := mem_range.mp hj
    have hne : (q^2)^j ≠ 1 := by
      intro he
      exact (not_le_of_gt jr) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) ((hq.pow_eq_one_iff_dvd j).mp he))
    have hzsum : ∑ k ∈ range N, (((q^2)^j)^k) = 0 := by
      have h := geom_sum_mul ((q^2)^j) N
      have hp : (((q^2)^j)^N) = 1 := by
        rw [← pow_mul (q^2) j N,Nat.mul_comm j N,pow_mul (q^2) N j,hq.pow_eq_one,one_pow]
      rw [hp,sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
    calc
      _ = ∑ k ∈ range N, (q*z)^j * (((q^2)^j)^k) := by
        apply sum_congr rfl
        intro k _
        rw [root,pow_add,pow_one,pow_mul,mul_assoc,mul_pow,mul_comm,← pow_mul,Nat.mul_comm k j,pow_mul]
      _ = 0 := by rw [← mul_sum,hzsum,mul_zero]
  · simp [hN]

private lemma even_geom (m : ℕ) (z : ℂ) :
    (1-z^2) * (∑ j ∈ range m, z^(2*j)) = 1-z^(2*m) := by
  simp_rw [pow_mul]
  rw [mul_comm,geom_sum_mul_neg]

private lemma away {q : ℂ} {m : ℕ} (hm : 0 < m) (hq : q^(2*m) = -1)
    (hp : IsPrimitiveRoot (q^2) (2*m)) (z : ℂ) (hz : z^(2*m) ≠ -1) (hs : z^2 ≠ 1) :
    (1/(m:ℂ)) * (∑ k ∈ range m, term (2*m) (root q k) z) =
      ∑ j ∈ range m, z^(2*j) := by
  have hmC : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : (1-z^2)*(∑ k ∈ range m, term (2*m) (root q k) z) =
      (m:ℂ)*(1-z^(2*m)) := by
    rw [mul_sum]
    simp_rw [term_identity (root_pow hq _) hz]
    rw [sum_sub_distrib, sum_pairs hm hq (fun a => series (2*m) a z),sum_series (by omega) hp]
    push_cast
    simp
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hs))
  rw [← mul_assoc, mul_comm (1-z^2), mul_assoc, he, even_geom]
  field_simp

private lemma dense_square_ne : Dense {z : ℂ | z^2 ≠ 1} := by
  have hf : ({1,-1} : Set ℂ).Finite := by simp
  convert (dense_univ : Dense (univ : Set ℂ)).sdiff_finite hf using 1
  ext z
  simp [sq_eq_one_iff]

private lemma trace_sum {q : ℂ} {m : ℕ} (hm : 0 < m) (hq : q^(2*m) = -1)
    (hp : IsPrimitiveRoot (q^2) (2*m)) (z : ℂ) (hz : z^(2*m) ≠ -1) :
    (1/(m:ℂ)) * (∑ k ∈ range m, term (2*m) (root q k) z) =
      ∑ j ∈ range m, z^(2*j) := by
  let D := {w : ℂ | w^2 ≠ 1}
  have : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp (dense_square_ne z)
  have cont_term (k : ℕ) : ContinuousAt (term (2*m) (root q k)) z := by
    unfold term
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (factor_ne (root_pow hq k) hz)
        (factor_ne (reciprocal_pow (root_pow hq k)) hz)
  have cont_l : ContinuousAt (fun w : ℂ => (1/(m:ℂ)) * ∑ k ∈ range m, term (2*m) (root q k) w) z := by
    fun_prop
  have cont_r : ContinuousAt (fun w : ℂ => ∑ j ∈ range m, w^(2*j)) z := by fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[D] z)
    cont_l.continuousWithinAt cont_r.continuousWithinAt
  have event₁ : ∀ᶠ w : ℂ in 𝓝 z, w^(2*m) ≠ -1 := (continuous_pow (2*m)).continuousAt.eventually_ne hz
  have event₂ : ∀ᶠ w in 𝓝[D] z, w ∈ D := self_mem_nhdsWithin
  filter_upwards [event₁.filter_mono nhdsWithin_le_nhds,event₂] with w hw hs
  exact away hm hq hp w hw hs

end OMA.X_arxiv_2008_13149

open Complex OMA.X_arxiv_2008_13149 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : 2 ^ (n+1) = 2 * 2^n := by rw [pow_succ,mul_comm]
  have heC : (2 : ℂ) ^ (n+1) = ((2*2^n : ℕ) : ℂ) := by push_cast; rw [pow_succ,mul_comm]
  have hpos : 0 < (2*2^n : ℕ) := by positivity
  let c : ℂ := Real.pi * I / ((2*2^n : ℕ) : ℂ)
  let q := exp c
  have qc : q^(2*2^n) = -1 := by
    dsimp [q]
    rw [← exp_nat_mul]
    have hc : ((2*2^n : ℕ) : ℂ)*c = Real.pi*I := by
      unfold c
      field_simp [Nat.cast_ne_zero.mpr hpos.ne']
    rw [hc, exp_pi_mul_I]
  have hp : IsPrimitiveRoot (q^2) (2*2^n) := by
    dsimp [q]
    rw [← exp_nat_mul]
    have hc : ((2 : ℕ) : ℂ)*c = 2*(Real.pi : ℂ)*I / ((2*2^n : ℕ) : ℂ) := by
      simp only [Nat.cast_ofNat]
      unfold c
      ring
    rw [hc]
    exact isPrimitiveRoot_exp _ hpos.ne'
  rw [he] at hz
  constructor
  · rw [he, heC]
    simpa [root,term,c,q] using trace_sum (q := q) (m := 2^n) (by positivity) qc hp z hz
  · intro h
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).mpr
    rw [mul_comm,he]
    simpa using (even_geom (2^n) z).symm
