import OMAStatements.S_arxiv_2407_20169
import Mathlib

open Metric
open scoped BigOperators

private lemma grow {ι : Type*} [Fintype ι] [DecidableEq ι] (a r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (gap : ∀ (s : Finset ι), s.Nonempty → s ≠ Finset.univ → ∃ i ∈ s, ∃ j ∉ s, |a i - a j| ≤ r i + r j)
    (s : Finset ι) (hs : s.Nonempty) (b R : ℝ) (hR : R = ∑ i ∈ s, r i)
    (hb : R*b = ∑ i ∈ s, r i * a i) (hc : ∀ i ∈ s, |a i-b| + r i ≤ R) :
    ∀ i ∈ s, |a i - (∑ j, r j*a j)/(∑ j, r j)| + r i ≤ ∑ j, r j := by
  by_cases h : s = Finset.univ
  · subst s
    have hp : 0 < R := hR ▸ Finset.sum_pos (fun i _ => hr i) hs
    have he : (∑ j, r j*a j)/(∑ j, r j) = b := by
      apply (div_eq_iff (by linarith : (∑ j, r j) ≠ 0)).2
      rw [← hR, ← hb, mul_comm]
    rw [he, ← hR]
    exact hc
  obtain ⟨i, hi, j, hj, hij⟩ := gap s hs h
  have hp : 0 < R := hR ▸ Finset.sum_pos (fun k _ => hr k) hs
  have hd : |a j-b| ≤ R+r j := by
    calc
      _ ≤ |a j-a i| + |a i-b| := abs_sub_le ..
      _ ≤ _ := by rw [abs_sub_comm (a j)]; linarith [hc i hi]
  let d := (R*b+r j*a j)/(R+r j)
  have ht : 0 < R+r j := add_pos hp (hr j)
  have hd1 : |b-d| ≤ r j := by
    have e : b-d = (r j*(b-a j))/(R+r j) := by dsimp [d]; field_simp [ht.ne']; ring
    rw [e, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (hr j), div_le_iff₀ ht, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hd (hr j).le
  have hd2 : |a j-d| ≤ R := by
    have e : a j-d = (R*(a j-b))/(R+r j) := by dsimp [d]; field_simp [ht.ne']; ring
    rw [e, abs_div, abs_mul, abs_of_pos ht, abs_of_pos hp, div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left hd hp.le
  have hh := grow a r hr gap (insert j s) (Finset.insert_nonempty _ _) d (R+r j)
    (by rw [Finset.sum_insert hj, ← hR]; ring)
    (by dsimp [d]; rw [Finset.sum_insert hj, ← hb]; field_simp [ht.ne'] <;> ring)
    (by intro k hk; rcases Finset.mem_insert.mp hk with e|hk
        · subst k; linarith
        · linarith [abs_sub_le (a k) b d, hc k hk])
  exact fun k hk => hh k (Finset.mem_insert_of_mem hk)
termination_by Fintype.card ι - s.card
decreasing_by have hh := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h); rw [Finset.card_univ] at hh; rw [Finset.card_insert_of_notMem hj]; omega

private lemma projgap {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (hc : ∀ i, IsClosed (I i)) (hn : ∀ i, (I i).Nonempty)
    (hconn : IsPreconnected (⋃ i, I i)) (s : Finset ι) (hs : s.Nonempty) (hne : s ≠ Finset.univ) : ∃ i ∈ s, ∃ j ∉ s, ∃ t, t ∈ I i ∧ t ∈ I j := by
  classical
  let A := ⋃ i ∈ (s : Set ι), I i
  let B := ⋃ i ∈ (s : Set ι)ᶜ, I i
  have hA : IsClosed A := s.finite_toSet.isClosed_biUnion (fun i _ => hc i)
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion (fun i _ => hc i)
  have cover : (⋃ i, I i) ⊆ A ∪ B := by
    intro t ht; obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    by_cases h : i ∈ s
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,h,hi⟩)
  by_contra! h
  have dis : (⋃ i, I i) ∩ (A ∩ B) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨i,hi,hti⟩ := Set.mem_iUnion₂.mp ht.2.1
    obtain ⟨j,hj,htj⟩ := Set.mem_iUnion₂.mp ht.2.2
    exact h i hi j hj t hti htj
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA hB cover dis with ha|hb
  · obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by by_contra! hh; exact hne (Finset.eq_univ_of_forall hh)
    obtain ⟨t,ht⟩ := hn j
    obtain ⟨i,hi,hti⟩ := Set.mem_iUnion₂.mp (ha (Set.mem_iUnion.mpr ⟨j,ht⟩))
    exact h i hi j hj t hti ht
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨t,ht⟩ := hn i
    obtain ⟨j,hj,htj⟩ := Set.mem_iUnion₂.mp (hb (Set.mem_iUnion.mpr ⟨i,ht⟩))
    exact h i hi j hj t ht htj

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x r hr H
  classical
  let R := ∑ j, r j
  let z := R⁻¹ • ∑ j, r j • x j
  refine ⟨z, ?_⟩
  intro i p hp
  rw [mem_closedBall, dist_eq_norm]
  by_cases hz : p-z = 0
  · rw [hz, norm_zero]; exact Finset.sum_nonneg fun j _ => (hr j).le
  have hpos : 0 < ‖p-z‖ := norm_pos_iff.mpr hz
  let u := ‖p-z‖⁻¹ • (p-z)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hpos.ne']
  let a := fun j => inner ℝ u (x j)
  let I := fun j => Set.Icc (a j-r j) (a j+r j)
  have bound (j) (q) (hq : q ∈ closedBall (x j) (r j)) : inner ℝ u q ∈ I j := by
    have hh := abs_real_inner_le_norm u (q-x j)
    rw [hu, one_mul, inner_sub_right, abs_le] at hh
    rw [mem_closedBall, dist_eq_norm] at hq
    change a j-r j ≤ _ ∧ _ ≤ a j+r j
    dsimp [a]; constructor <;> linarith [hh.1,hh.2]
  have conn : (⋃ j, I j).OrdConnected := by
    rw [Set.ordConnected_def]
    intro l hl v hv c hcv
    by_contra hc
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hl
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hv
    have sides (m) : a m+r m < c ∨ c < a m-r m := by
      by_contra! hn
      exact hc (Set.mem_iUnion.mpr ⟨m, hn.2, hn.1⟩)
    have left (m) (hm : a m+r m < c) : ∀ q ∈ closedBall (x m) (r m), inner ℝ u q < c := fun q hq => lt_of_le_of_lt (bound m q hq).2 hm
    have right (m) (hm : c < a m-r m) : ∀ q ∈ closedBall (x m) (r m), c < inner ℝ u q := fun q hq => lt_of_lt_of_le hm (bound m q hq).1
    apply H
    refine ⟨u,c,?_,fun m => (sides m).imp (left m) (right m),⟨j,left j ?_⟩,⟨k,right k ?_⟩⟩
    · intro e; simp [e] at hu
    · exact (sides j).resolve_right (not_lt_of_ge (hj.1.trans hcv.1))
    · exact (sides k).resolve_left (not_lt_of_ge (hcv.2.trans hk.2))
  have hg (s : Finset (Fin n)) (hs : s.Nonempty) (hne : s ≠ Finset.univ) : ∃ i ∈ s, ∃ j ∉ s, |a i - a j| ≤ r i + r j := by
    obtain ⟨k,hk,j,hj,t,htk,htj⟩ := projgap I (fun _ => isClosed_Icc) (fun j => ⟨a j,by dsimp [I]; constructor <;> linarith [hr j]⟩) conn.isPreconnected s hs hne
    refine ⟨k,hk,j,hj,abs_le.mpr ?_⟩
    constructor <;> linarith [htk.1,htk.2,htj.1,htj.2]
  have hh := grow a r hr hg {i} (Finset.singleton_nonempty _) (a i) (r i) (by simp) (by simp) (by simp) i (by simp)
  have he : inner ℝ u z = (∑ j, r j*a j)/R := by simp [z, inner_smul_right, inner_sum, a, div_eq_inv_mul]
  have hf : inner ℝ u p - inner ℝ u z = ‖p-z‖ := by
    rw [← inner_sub_right]; simp [u, real_inner_smul_left, pow_two, hpos.ne']
  rw [he] at hf
  have hb := (bound i p hp).2
  linarith [le_abs_self (a i - (∑ j, r j*a j)/R)]
