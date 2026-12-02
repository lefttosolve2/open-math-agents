import OMAStatements.S_arxiv_2412_05503

/-!
# A one-bond obstruction to the all-sites two-point asymptotic

Take the range-one spread-out lattice in dimension twelve and mark the endpoints
of a bond. Raising the fugacity by δ raises the contribution of the single-bond
animal by exactly δ. Every other contribution is nondecreasing. At the two
window coordinates 0 and 1 this gives a difference of at least V^(-1/2).
The proposed two-point asymptotics at these coordinates have the same
infinite-volume term and would give a difference of order V^(-3/4).

The original all-sites quantifier is explicit in Liu and Slade, Conjecture 1.5
(https://arxiv.org/abs/2412.05491), and the scaling formula is Conjecture 1.4
of https://arxiv.org/abs/2412.05503.
-/

open Filter
open scoped Topology
open OMA.S_arxiv_2412_05503

namespace BondIncrement

private noncomputable def steps : Finset (Site 12) :=
  (Finset.Icc (-1 : Site 12) 1).erase 0

private lemma one_mem : (1 : Site 12) ∈ steps := by
  rw [steps, Finset.mem_erase, Finset.mem_Icc]
  refine ⟨one_ne_zero, ?_, le_rfl⟩
  intro i
  change (-1 : ℤ) ≤ 1
  norm_num

private lemma symmetric : IsSymmetric steps := by
  intro u hu σ negate
  simp only [steps, Finset.mem_erase, Finset.mem_Icc] at hu ⊢
  obtain ⟨hne, hlo, hhi⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hne
    funext j
    have hj := congrFun h (σ.symm j)
    cases hsign : negate (σ.symm j) <;> simpa [hsign] using hj
  · intro i
    have h₁ : (-1 : ℤ) ≤ u (σ i) := hlo (σ i)
    have h₂ : u (σ i) ≤ (1 : ℤ) := hhi (σ i)
    change -1 ≤ (if negate i then -u (σ i) else u (σ i))
    split <;> omega
  · intro i
    have h₁ : (-1 : ℤ) ≤ u (σ i) := hlo (σ i)
    have h₂ : u (σ i) ≤ (1 : ℤ) := hhi (σ i)
    change (if negate i then -u (σ i) else u (σ i)) ≤ 1
    split <;> omega

private lemma adjacent (r : ℕ) (hr : 1 ≤ r) : (torusGraph steps r).Adj 0 1 := by
  have : Fact (1 < r + 1) := ⟨by omega⟩
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨zero_ne_one, Or.inl ⟨1, one_mem, ?_⟩⟩
  intro i
  simp

private lemma finite_increment {V : Type} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    δ ≤ finiteTwoPoint G .animal (z + δ) u v - finiteTwoPoint G .animal z u v := by
  classical
  let Animals := {H : G.Subgraph // IsConfiguration .animal u v H}
  let instAnimals : Fintype Animals := Fintype.ofFinite _
  let bond : Animals := ⟨G.subgraphOfAdj huv, Set.toFinite _, by simp, by simp,
    (SimpleGraph.Subgraph.subgraphOfAdj_connected huv).coe, by simp⟩
  have hcard : bond.val.edgeSet.ncard = 1 := by simp [bond]
  let diff (H : Animals) := (z + δ) ^ H.val.edgeSet.ncard - z ^ H.val.edgeSet.ncard
  have hnonneg (H : Animals) : 0 ≤ diff H :=
    sub_nonneg.mpr (pow_le_pow_left₀ hz (le_add_of_nonneg_right hδ) _)
  calc
    δ = diff bond := by simp [diff, hcard]
    _ ≤ ∑ H : Animals, diff H :=
      Finset.single_le_sum (fun H _ => hnonneg H) (Finset.mem_univ bond)
    _ = _ := by
      simp only [diff, finiteTwoPoint, Finset.sum_sub_distrib]
      congr 1

private lemma smaller_scale {f V : ℕ → ℝ} {c : ℝ}
    (hV : ∀ r, 0 < V r) (htop : Tendsto V atTop atTop)
    (h : Tendsto (fun r => f r / (V r ^ (-(3 / 4 : ℝ)) * c)) atTop (𝓝 1)) :
    Tendsto (fun r => f r / V r ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp [tendsto_const_nhds_iff] at h
  have hq : Tendsto (fun r => V r ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp htop
  have hh := (h.mul_const c).mul hq
  rw [mul_zero] at hh
  refine hh.congr fun r => ?_
  have hp : V r ^ (-(3 / 4 : ℝ)) =
      V r ^ (-(1 / 2 : ℝ)) * V r ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add (hV r)]
    norm_num
  rw [hp]
  field_simp [hc, (Real.rpow_pos_of_pos (hV r) _).ne']

end BondIncrement

open BondIncrement

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_05503.main) := by
  intro h
  obtain ⟨a, b, _, _, hwindow⟩ :=
    h 12 (by decide) steps ⟨1, one_mem⟩ (by simp [steps]) symmetric .animal
  let z := criticalPoint steps .animal
  let δ := fun r => volume 12 r ^ (-(1 / 2 : ℝ))
  let T := fun (r : ℕ) (w : ℝ) => torusTwoPoint steps .animal r w 1
  let B := fun r => infiniteTwoPoint steps .animal z (representative (1 : Torus 12 r))
  have hz : 0 ≤ z := Real.sSup_nonneg (fun _ hx => hx.1)
  have hV (r : ℕ) : 0 < volume 12 r := by unfold volume; positivity
  have htop : Tendsto (volume 12) atTop atTop :=
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall (s : ℝ) :
      Tendsto (fun r => (T r (z + s * δ r) - B r) / δ r) atTop (𝓝 0) := by
    apply smaller_scale (c := b * profile (a * s)) hV htop
    simpa only [mul_assoc, mul_left_comm, mul_comm, T, B, z, δ] using
      (hwindow s).1 (fun _ => 1)
  have hdiff : Tendsto (fun r => (T r (z + δ r) - T r z) / δ r) atTop (𝓝 0) := by
    have hh := (hsmall 1).sub (hsmall 0)
    simpa only [one_mul, zero_mul, add_zero, sub_zero, ← sub_div, sub_sub_sub_cancel_right]
      using hh
  have hbound : ∀ᶠ r in atTop, 1 ≤ (T r (z + δ r) - T r z) / δ r := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hd : 0 < δ r := Real.rpow_pos_of_pos (hV r) _
    apply (le_div_iff₀ hd).mpr
    rw [one_mul]
    exact finite_increment (adjacent r hr) hz hd.le
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdiff hbound
  norm_num at this
