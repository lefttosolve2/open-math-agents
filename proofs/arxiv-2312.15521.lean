import OMAStatements.S_arxiv_2312_15521

/-!
The full exact slack-penalty equivalence for the supplied global dual bound.
Source: Riccardo Zuliani, Efe C. Balta and John Lygeros, BP-MPC:
Optimizing the Closed-Loop Performance of MPC Using Backpropagation,
IEEE Transactions on Automatic Control70(9)(2025),5690-5704 (refereed),
DOIhttps://doi.org/10.1109/TAC.2025.3545767 ,
https://arxiv.org/abs/2312.15521 , Lemma6 in SectionVI-D.
The primary arXiv v2 Lemma6 and final publication metadata were checked.
The stale site brief does not name the merged canonical statement author.

The scalar-order proof and Lean code are authored here, with no outside
target proof code or other agent mathematical note used. Nonnegative
slacks and multipliers bound the dual residual by the linear penalty.
Comparing any relaxed minimizer with the supplied feasible zero-slack
pair forces the nonnegative quadratic penalty to vanish. Both directions
of the whole registered target follow, in all dimensions including zero.
This does not prove general MPC tuning or convergence guarantees.
-/
namespace OwnExactPenalty
open OMA.S_arxiv_2312_15521
open scoped BigOperators Matrix

lemma slack_gap {m : ℕ} (lam s : Vec m) (c₁ c₂ : ℝ)
    (hs : ∀ i, 0 ≤ s i) (hbound : ∀ i, |lam i| < c₂) :
    (∑ i, lam i * s i) + c₁ * (∑ i, (s i)^2) ≤ penalty c₁ c₂ s := by
  have habs : (∑ i, |s i|) = ∑ i, s i :=
    Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hs i))
  have hlin : (∑ i, lam i * s i) ≤ c₂ * ∑ i, s i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self (lam i)).trans (hbound i).le) (hs i)
  unfold penalty
  rw [habs]
  linarith

lemma own_root : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e i Q q F phi H h G g hard x₀ lam c₁ c₂ hc₁ hc₂ hbound hx₀ hlam hdual x s
  have hz : ∀ y, y ∈ feasible hard G g → (y,0) ∈ relaxed hard G g := by
    intro y hy
    exact ⟨hy.1,fun i => ⟨by simp,by simpa using hy.2 i⟩⟩
  have hd : ∀ y t, (y,t) ∈ relaxed hard G g →
      cost Q q x₀ ≤ cost Q q y + ∑ i, lam i * t i := by
    intro y t hy
    apply (hdual y hy.1).trans
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hlam i)
    linarith [(hy.2 i).2]
  have hf : ∀ y t, (y,t) ∈ relaxed hard G g →
      cost Q q x₀ ≤ cost Q q y + penalty c₁ c₂ t := by
    intro y t hy
    have hg := slack_gap lam t c₁ c₂ (fun i => (hy.2 i).1) hbound
    have hp : 0 ≤ c₁ * ∑ i, (t i)^2 :=
      mul_nonneg hc₁.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    linarith [hd y t hy]
  constructor
  · rintro ⟨hxs,hmin⟩
    have hu := hmin (hz x₀ hx₀)
    change cost Q q x + penalty c₁ c₂ s ≤ cost Q q x₀ + penalty c₁ c₂ 0 at hu
    have h0 : penalty c₁ c₂ (0 : Vec m) = 0 := by simp [penalty]
    rw [h0,add_zero] at hu
    have hg := slack_gap lam s c₁ c₂ (fun i => (hxs.2 i).1) hbound
    have hsq : (∑ i, (s i)^2) ≤ 0 := by
      have hc : c₁ * (∑ i, (s i)^2) ≤ 0 := by linarith [hd x s hxs]
      by_contra hn
      have hp : 0 < ∑ i, (s i)^2 := lt_of_not_ge hn
      have hprod := mul_pos hc₁ hp
      linarith
    have hs : s = 0 := by
      funext j
      have hj : (s j)^2 ≤ ∑ i, (s i)^2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ j)
      have he : s j = 0 := by nlinarith [sq_nonneg (s j)]
      exact he
    subst s
    have hx : x ∈ feasible hard G g := ⟨hxs.1,fun j => by simpa using (hxs.2 j).2⟩
    refine ⟨hx,?_,rfl⟩
    intro y hy
    have hm := hmin (hz y hy)
    simpa [penalty] using hm
  · rintro ⟨hx,hmin,rfl⟩
    refine ⟨hz x hx,?_⟩
    intro z hz'
    have hx0 : cost Q q x ≤ cost Q q x₀ := hmin hx₀
    have hlo := hf z.1 z.2 hz'
    simpa [penalty] using hx0.trans hlo
end OwnExactPenalty

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := OwnExactPenalty.own_root
