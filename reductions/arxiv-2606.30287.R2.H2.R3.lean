import OMAReductions.R_arxiv_2606_30287_R2

/-!
# Equal-coordinate padding for weighted Bernoulli sums

The parent is @Ico-NLE's strict critical-subset step in #42953. A failure
yields positive normalized weights with a genuine deficit for the closed
event at a bias strictly between one quarter and one third. Scale these
weights by α = (4p−1)/3, and spread the remaining mass over 4n equal weights.
One block of n, together with the scaled weights, has critical mass p.
The other three blocks are exterior.

Conditional on the selected normalized mass, the padded strict event is an
explicit binomial tail. Every original strictly losing atom is separated
from the bias on the finite cube, so its padded winning probability tends
to zero geometrically. The argument keeps all originally tied outcomes on
the weak winning side. A failure therefore persists for every sufficiently
large n. The two remaining steps require only cofinally many good n, in the
uniform and nonuniform normalized-weight cases respectively.
-/
noncomputable section

open Finset Filter Topology

namespace OMA.R_arxiv_2606_30287_R2_H2_R3
open OMA.S_arxiv_2606_30287

def H1 : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (p : ℝ), 1/4 < p → p < 1/3 → 4 ≤ k →
    (∀ i, 0 < w i) → (∑ i, w i) = 1 → (∀ i, w i < p) →
    (∀ i, (1-2*p)^3*(w i)^2 < (1-p)*(∑ j, if j=i then 0 else (w j)^2)) →
    (∀ i j, w i=w j) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ (∀ i, (1-(4*p-1)/3)/(4*n) < ((4*p-1)/3)*w i) ∧
      p ≤ ∑ x : Fin k → Bool, (∏ i, if x i then p else 1-p) *
        ∑ j ∈ range (4*n+1), (((4*n).choose j : ℕ) : ℝ) *
          (p^j*(1-p)^(4*n-j)) *
          (if ((4*n : ℕ) : ℝ)*((p-((4*p-1)/3)*(∑ i, if x i then w i else 0))/(1-(4*p-1)/3)) < (j:ℝ)*1
           then (1:ℝ) else 0)

def H2 : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (p : ℝ), 1/4 < p → p < 1/3 → 4 ≤ k →
    (∀ i, 0 < w i) → (∑ i, w i) = 1 → (∀ i, w i < p) →
    (∀ i, (1-2*p)^3*(w i)^2 < (1-p)*(∑ j, if j=i then 0 else (w j)^2)) →
    (∃ i j, w i≠w j) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ (∀ i, (1-(4*p-1)/3)/(4*n) < ((4*p-1)/3)*w i) ∧
      p ≤ ∑ x : Fin k → Bool, (∏ i, if x i then p else 1-p) *
        ∑ j ∈ range (4*n+1), (((4*n).choose j : ℕ) : ℝ) *
          (p^j*(1-p)^(4*n-j)) *
          (if ((4*n : ℕ) : ℝ)*((p-((4*p-1)/3)*(∑ i, if x i then w i else 0))/(1-(4*p-1)/3)) < (j:ℝ)*1
           then (1:ℝ) else 0)

theorem initial_size {k : ℕ} (p : ℝ) (v : Fin k → ℝ) (hp0 : 0<p) (hp1 : p<1/3)
    (hk : 1 ≤ k) (hv : ∀ i, v i <p) (hnorm : ∑ i,v i=1) : 4≤k := by
  have h : (∑ i,v i) < ∑ _:Fin k,p := sum_lt_sum_of_nonempty
    (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩) (fun i _ => hv i)
  simp [hnorm,nsmul_eq_mul] at h
  by_contra! contra
  have low : (k:ℝ) ≤ 3 := by exact_mod_cast (show k≤3 by omega)
  nlinarith [mul_le_mul_of_nonneg_right low hp0.le]

theorem normalized_failure (bad : ¬ OMA.R_arxiv_2606_30287_R2.H2) :
    ∃ (p : ℝ) (k : ℕ) (v : Fin k → ℝ),
      1/4 < p ∧ p < 1/3 ∧ 4 ≤ k ∧ (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧
      (∀ i, v i < p) ∧
      (∀ i, (1-2*p)^3*(v i)^2 < (1-p)*(∑ j, if j=i then 0 else (v j)^2)) ∧
      probAboveMean k v p < p := by
  classical
  have fail : ¬(∀ (p:ℝ), 1/4 < p → p ≤ 1/3 → ∀ (m:ℕ) (w:Fin m → ℝ),
      1 ≤ m → (∀ i, 0<w i) → (∑ i,w i)=1 → p ≤ probAboveMean m w p) := by
    intro strip
    have allW := OMA.R_arxiv_2606_30287_R2.of_critical_subsets.mpr
      (OMA.R_arxiv_2606_30287_R2.upper_strip_iff.mp strip)
    apply bad
    intro m w hm hw ht S
    dsimp only
    intro hp hp' hs hl hc hpa hf _
    exact allW m w hm hw ht S hp hp' hs hl hc hpa hf
  push Not at fail
  obtain ⟨p,hp,hp',m,w,hm,hw,ht,badW⟩ := fail
  have hp0 : 0<p := by linarith
  have hp1 : p<1 := by linarith
  have hthird : p<1/3 := by
    apply lt_of_le_of_ne hp'
    rintro rfl
    have good := OMA.R_arxiv_2606_30287_R2.reciprocal 3 (by decide) m w ht
    norm_num at good
    linarith
  have small (i : Fin m) : w i < p := by
    by_contra! h
    exact (not_le.mpr badW) (OMA.R_arxiv_2606_30287_R2.of_large_weight w p hp0.le hp1.le
      (fun j => (hw j).le) i h)
  refine ⟨p,m,w,hp,hthird,initial_size p w hp0 hthird hm small ht,hw,ht,small,?_,badW⟩
  intro i
  by_contra! h
  have bound := OMA.R_arxiv_2606_30287_R2.strict_of_coordinate w i p hp0 hthird.le hw ht h
  apply (not_le.mpr badW)
  apply le_trans bound
  unfold probAboveMean
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · by_cases hy : p < ∑ j, w j * (if x j then 1 else 0)
    · rw [if_pos hy,if_pos hy.le]
    · rw [if_neg hy]
      split <;> norm_num
  · apply prod_nonneg
    intro j _
    split <;> linarith

theorem weak_of_cofinal (h₁ : H1) (h₂ : H2) {k : ℕ} (w : Fin k → ℝ) (p : ℝ)
    (ha : 1/4 < p) (hb : p<1/3) (hk : 4≤k) (hw : ∀ i, 0<w i) (hnorm : (∑ i,w i)=1)
    (hl : ∀ i,w i<p)
    (hn : ∀ i,(1-2*p)^3*(w i)^2 < (1-p)*(∑ j, if j=i then 0 else (w j)^2)) :
    p ≤ ∑ x : Fin k → Bool, (∏ i, if x i then p else 1-p) *
      (if p ≤ (∑ i, if x i then w i else 0) then (1:ℝ) else 0) := by
  classical
  let atom (p : ℝ) (n k : ℕ) : ℝ := p^k * (1-p)^(n-k)

  let binomialTail (n : ℕ) (p β v : ℝ) : ℝ :=
    ∑ j ∈ range (n+1), (n.choose j : ℝ) * atom p n j * (if v < (j:ℝ)*β then 1 else 0)

  have atom_nonnegative {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
      0 ≤ atom p n k := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

  have total_critical_mass {ι : Type} (S : Finset ι) (p : ℝ) :
      ∑ A ∈ S.powerset, atom p S.card A.card = 1 := by
    simp [atom, sum_pow_mul_eq_add_pow]

  have binomial_mass_one (n : ℕ) (p : ℝ) :
      ∑ j ∈ range (n+1), (n.choose j : ℝ)*atom p n j = 1 := by
    have h := total_critical_mass (univ : Finset (Fin n)) p
    rw [sum_powerset] at h
    simp only [card_univ, Fintype.card_fin] at h
    calc
      _ = ∑ j ∈ range (n+1), ∑ A ∈ (univ : Finset (Fin n)).powersetCard j, atom p n A.card := by
        apply sum_congr rfl
        intro j _
        rw [show (∑ A ∈ (univ : Finset (Fin n)).powersetCard j, atom p n A.card) =
            ∑ _A ∈ (univ : Finset (Fin n)).powersetCard j, atom p n j from
          sum_congr rfl (fun A hA => by rw [(mem_powersetCard.mp hA).2])]
        simp [card_powersetCard]
      _ = 1 := h

  have strict_tail_likelihood (n k : ℕ) (p r β v : ℝ) (hp : 0 < p)
      (hp' : p < r) (hr : r < 1)
      (hk : ∀ j ≤ n, v < (j:ℝ)*β → k ≤ j) :
      binomialTail n p β v ≤
        ((1-p)/(1-r))^n * (p*(1-r)/(r*(1-p)))^k := by
    let c := (1-p)/(1-r)
    let s := p*(1-r)/(r*(1-p))
    have hc : 0 < c := div_pos (by linarith) (by linarith)
    have hq : 0 < 1-r := by linarith
    have hq' : 0 < 1-p := by linarith
    have hr0 : 0 < r := hp.trans hp'
    have hden : 0 < r*(1-p) := mul_pos hr0 hq'
    have hs : 0 ≤ s := (div_pos (mul_pos hp hq) hden).le
    have hs1 : s ≤ 1 := by
      dsimp [s]
      apply (div_le_one hden).mpr
      linarith
    have h1 : s*c*r = p := by dsimp [s,c]; field_simp
    have h0 : c*(1-r) = 1-p := by dsimp [c]; field_simp
    have lr (j : ℕ) (hj : j ≤ n) :
        atom p n j = (c^n*s^j)*atom r n j := by
      calc
        _ = (s*c*r)^j * (c*(1-r))^(n-j) := by rw [h0,h1]
        _ = (c^n*s^j)*atom r n j := by
          have he : c^j*c^(n-j) = c^n := by rw [←pow_add, Nat.add_sub_of_le hj]
          rw [←he]
          simp only [atom, mul_pow]
          ring
    change _ ≤ c^n*s^k
    calc
      _ ≤ ∑ j ∈ range (n+1), c^n*s^k * ((n.choose j : ℝ)*atom r n j) := by
        apply sum_le_sum
        intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have ha := atom_nonnegative hr0.le hr.le n j
        by_cases win : v < (j:ℝ)*β
        · simp only [if_pos win, mul_one,lr j hjn]
          have ht := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 (hk j hjn win)) (pow_nonneg hc.le n)
          have v0 : 0 ≤ (n.choose j : ℝ)*atom r n j := mul_nonneg (by positivity) ha
          calc
            _ = (c^n*s^j) * ((n.choose j:ℝ)*atom r n j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right ht v0
        · simp only [if_neg win, mul_zero]
          positivity
      _ = c^n*s^k := by rw [←mul_sum,binomial_mass_one,mul_one]

  have all_n_geometric (p r t : ℝ) (hp : 0 < p) (hpr : p < r) (hr : r < 1) (hrt : r < t) :
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n : ℕ, binomialTail n p 1 ((n:ℝ)*t) ≤ b^n := by
    let c : ℝ := (1-p)/(1-r)
    let s : ℝ := p*(1-r)/(r*(1-p))
    have hc : 0<c := div_pos (by linarith) (by linarith)
    have hr0 := hp.trans hpr
    have hq : 0 < 1-r := by linarith
    have hq' : 0 < 1-p := by linarith
    have hd := mul_pos hr0 hq'
    have hs : 0<s := div_pos (mul_pos hp hq) hd
    have hs1 : s<1 := (div_lt_one hd).mpr (by linarith)
    have hpr' : 0 ≤ p/r := (div_pos hp hr0).le
    have eq : s*c = p/r := by dsimp [s,c]; field_simp
    have mean := Real.geom_mean_le_arith_mean2_weighted hr0.le hq.le hpr' hc.le (by ring)
    have bound : c*s^r ≤ 1 := by
      have sumone : r*(p/r)+(1-r)*c = 1 := by dsimp [c]; field_simp; ring
      rw [sumone,←eq,Real.mul_rpow hs.le hc.le] at mean
      have deg : c^r*c^(1-r)=c := by rw [←Real.rpow_add hc,show r+(1-r)=1 by ring, Real.rpow_one]
      rw [mul_assoc,deg,mul_comm] at mean
      exact mean
    have gap : c*s^t < 1 := by
      apply lt_of_lt_of_le _ bound
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hs hs1 hrt) hc
    refine ⟨c*s^t,mul_pos hc (Real.rpow_pos_of_pos hs t),gap,?_⟩
    intro n
    let k := ⌊(n:ℝ)*t⌋₊+1
    have nt : 0 ≤ (n:ℝ)*t := mul_nonneg (Nat.cast_nonneg n) (hr0.trans hrt).le
    have first (j : ℕ) (_ : j ≤ n) (h : (n:ℝ)*t < (j:ℝ)*1) : k ≤ j := by
      exact (Nat.floor_lt nt).mpr (by simpa only [mul_one] using h)
    have lik := strict_tail_likelihood n k p r 1 ((n:ℝ)*t) hp hpr hr first
    change _ ≤ c^n*s^k at lik
    apply lik.trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
    have hk : (n:ℝ)*t ≤ (k:ℝ) := (Nat.lt_succ_floor ((n:ℝ)*t)).le
    have h := Real.rpow_le_rpow_of_exponent_ge hs hs1.le hk
    rwa [Real.rpow_natCast, mul_comm (n:ℝ) t, Real.rpow_mul hs.le, Real.rpow_natCast] at h

  have binomialTail_le_one (n : ℕ) (p β v : ℝ) (hp : 0≤p) (hp' : p≤1) :
      binomialTail n p β v ≤ 1 := by
    rw [←binomial_mass_one n p]
    apply sum_le_sum
    intro j _
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (atom_nonnegative hp hp' _ _)

  have binomialTail_antitone (n : ℕ) (p β x y : ℝ) (hp : 0≤p) (hp' : p≤1) (h : x≤y) :
      binomialTail n p β y ≤ binomialTail n p β x := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (atom_nonnegative hp hp' _ _))
    by_cases h' : y < (j:ℝ)*β
    · simp [h',h.trans_lt h']
    · rw [if_neg h']; split <;> norm_num

  let weakMass {ι : Type} [Fintype ι] (μ V : ι → ℝ) (p : ℝ) :=
    ∑ i, μ i * (if p ≤ V i then (1:ℝ) else 0)

  let dilutedMass {ι : Type} [Fintype ι] (μ V : ι → ℝ) (p α : ℝ) (n : ℕ) :=
    ∑ i, μ i * binomialTail n p 1 ((n:ℝ)*((p-α*V i)/(1-α)))

  have finite_dilution {ι : Type} [Fintype ι]
      (μ V : ι → ℝ) (p α : ℝ) (hp : 0<p) (hp' : p<1) (hα : 0<α) (hα' : α<1)
      (hμ : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i=1) :
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n : ℕ,
        dilutedMass μ V p α n ≤ weakMass μ V p + (1-weakMass μ V p)*b^n := by
    classical
    let T (i : ι) := (p-α*V i)/(1-α)
    let L := (univ : Finset ι).filter (fun i => V i < p)
    let Z := insert (1:ℝ) (L.image T)
    have nonempty : Z.Nonempty := ⟨1,mem_insert_self _ _⟩
    let t := Z.min' nonempty
    have tt : t ≤ 1 := min'_le _ _ (mem_insert_self _ _)
    have pt : p < t := by
      apply (lt_min'_iff Z nonempty).mpr
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact hp'
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        have hV : V i < p := (mem_filter.mp hi).2
        apply (lt_div_iff₀ (by linarith : 0<1-α)).mpr
        nlinarith [mul_pos hα (sub_pos.mpr hV)]
    obtain ⟨b,hb0,hb1,hb⟩ := all_n_geometric p ((p+t)/2) t hp (by linarith) (by linarith) (by linarith)
    refine ⟨b,hb0,hb1,?_⟩
    intro n
    have h (i : ι) : binomialTail n p 1 ((n:ℝ)*T i) ≤
        (if p ≤ V i then (1:ℝ) else 0) + (1-(if p ≤ V i then (1:ℝ) else 0))*b^n := by
      by_cases win : p ≤ V i
      · simpa [win] using binomialTail_le_one n p 1 ((n:ℝ)*T i) hp.le hp'.le
      · have hi : T i ∈ Z := mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge win⟩))
        have ht : t ≤ T i := min'_le _ _ hi
        simpa [win] using (binomialTail_antitone n p 1 _ _ hp.le hp'.le
            (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))).trans (hb n)
    calc
      _ ≤ ∑ i, μ i * ((if p ≤ V i then (1:ℝ) else 0) +
              (1-(if p ≤ V i then (1:ℝ) else 0))*b^n) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hμ i))
      _ = _ := by
        simp_rw [mul_add,←mul_assoc, mul_sub, mul_one, sum_add_distrib, ←sum_mul,
          sum_sub_distrib, hmass, weakMass]

  have eventually_dilution_fails {ι : Type} [Fintype ι]
      (μ V : ι → ℝ) (p α : ℝ) (hp : 0<p) (hp' : p<1) (hα : 0<α) (hα' : α<1)
      (hμ : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i=1) (hbad : weakMass μ V p < p) :
      ∀ᶠ n : ℕ in atTop, dilutedMass μ V p α n < p := by
    obtain ⟨b,hb0,hb1,bound⟩ := finite_dilution μ V p α hp hp' hα hα' hμ hmass
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1
    have hlim : Tendsto (fun n : ℕ => weakMass μ V p + (1-weakMass μ V p)*b^n)
        atTop (𝓝 (weakMass μ V p)) := by
      simpa using tendsto_const_nhds.add (hb.const_mul (1-weakMass μ V p))
    filter_upwards [hlim.eventually_lt_const hbad] with n hn
    exact (bound n).trans_lt hn

  let cubeAtom {ι : Type} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
      ∏ i, if x i then p else 1-p

  let load {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → Bool) :=
      ∑ i, if x i then w i else 0

  have cubeAtom_sum {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) :
      ∑ x : ι → Bool, cubeAtom p x = 1 := by
    classical
    let f (_ : ι) (b : Bool) : ℝ := if b then p else 1-p
    change (∑ x : ι → Bool, ∏ i, f i (x i)) = 1
    rw [←Fintype.prod_sum]
    simp [f]
  change p ≤ weakMass (cubeAtom p) (load w) p
  by_contra! bad
  have hp : 0<p := by linarith
  have hp' : p<1 := by linarith
  have nonneg (x : Fin k → Bool) : 0 ≤ cubeAtom p x := by
    apply prod_nonneg
    intro i _
    split <;> linarith
  have hα : 0 < (4*p-1)/3 := by linarith
  have hα' : (4*p-1)/3 < 1 := by linarith
  have tails := eventually_dilution_fails (cubeAtom p) (load w) p ((4*p-1)/3) hp hp' hα hα' nonneg
    (cubeAtom_sum p) bad
  obtain ⟨N,hN⟩ := eventually_atTop.mp tails
  by_cases hu : ∀ i j, w i=w j
  · obtain ⟨n,hnN,_,_,win⟩ := h₁ k w p ha hb hk hw hnorm hl hn hu N
    exact (hN (4*n) (by omega)).not_ge win
  · push Not at hu
    obtain ⟨n,hnN,_,_,win⟩ := h₂ k w p ha hb hk hw hnorm hl hn hu N
    exact (hN (4*n) (by omega)).not_ge win

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  classical
  intro h₁ h₂
  by_contra bad
  obtain ⟨p,k,w,ha,hb,hk,hw,hnorm,hl,hn,hfail⟩ := normalized_failure bad
  have lower := weak_of_cofinal h₁ h₂ w p ha hb hk hw hnorm hl hn
  apply (not_le.mpr hfail)
  simpa only [OMA.S_arxiv_2606_30287.probAboveMean, mul_ite, mul_one, mul_zero] using lower

end OMA.R_arxiv_2606_30287_R2_H2_R3

end
