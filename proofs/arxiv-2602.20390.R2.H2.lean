import OMAReductions.R_arxiv_2602_20390_R2
import Mathlib

open Filter Topology
open OMA.S_arxiv_2602_20390
namespace PivotFiveDensity
noncomputable section
abbrev I := Fin 5
abbrev QStage := Matrix I I ℚ

def Strict (A : I → Stage) : Prop :=
  CompletePivoting A ∧ ∀ k i j : I, k ≤ i → k ≤ j → (i ≠ k ∨ j ≠ k) →
    |A k i j| < |A k k k|

private def scaled (A : I → Stage) (t : ℝ) (k : I) : Stage :=
  fun i j => t^(i.val+j.val) * A k i j

private theorem scaled_strict (A : I → Stage) (h : CompletePivoting A) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) : Strict (scaled A t) := by
  have pos (i j : I) : 0 < t^(i.val+j.val) := pow_pos ht _
  have ab (k i j : I) : |scaled A t k i j| = t^(i.val+j.val) * |A k i j| := by
    simp [scaled, abs_mul, abs_of_pos (pos i j)]
  have strict (k i j : I) (hi : k ≤ i) (hj : k ≤ j) (hne : i ≠ k ∨ j ≠ k) :
      |scaled A t k i j| < |scaled A t k k k| := by
    have hv : k.val < i.val ∨ k.val < j.val :=
      hne.imp (fun hn => show k < i from lt_of_le_of_ne hi (Ne.symm hn))
        (fun hn => show k < j from lt_of_le_of_ne hj (Ne.symm hn))
    have hi' : k.val ≤ i.val := hi
    have hj' : k.val ≤ j.val := hj
    have hk : k.val < 4 := by omega
    rw [ab,ab]
    exact (mul_le_mul_of_nonneg_left ((h.2.1 k).2 i j hi hj) (pos i j).le).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ ht ht1 (by omega))
        (abs_pos.mpr ((h.2.1 k).1 hk)))
  refine ⟨⟨?_,?_,?_⟩,strict⟩
  · simpa [scaled] using h.1
  · intro k
    refine ⟨fun hk => mul_ne_zero (pos k k).ne' ((h.2.1 k).1 hk),?_⟩
    intro i j hi hj
    by_cases ei : i=k
    · by_cases ej : j=k
      · subst i; subst j; rfl
      · exact (strict k i j hi hj (Or.inr ej)).le
    · exact (strict k i j hi hj (Or.inl ei)).le
  · intro k next hn i j hi hj
    have hk : k.val < 4 := by omega
    simp only [scaled, h.2.2 k next hn i j hi hj, pow_add]
    field_simp [((h.2.1 k).1 hk), ht.ne']

theorem strict_above {r : ℝ} {A : I → Stage} (h : CompletePivoting A) (hr : r < growth A) :
    ∃ B : I → Stage, Strict B ∧ r < growth B := by
  obtain ⟨k,_,hk⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hr
  have lim : Tendsto (fun t : ℝ => t^(k.val+k.val)*|A k k k|) (𝓝 (1:ℝ)) (𝓝 |A k k k|) := by
    simpa using (((continuous_id.pow (k.val+k.val)).mul_const |A k k k|).tendsto (1:ℝ))
  obtain ⟨w,_,hw,hwlim⟩ := Real.exists_seq_rat_strictMono_tendsto 1
  have he : ∀ᶠ n in atTop, r < (w n : ℝ)^(k.val+k.val)*|A k k k| :=
    (lim.comp hwlim).eventually_const_lt hk
  have hp : ∀ᶠ n in atTop, 0 < (w n : ℝ) := hwlim.eventually_const_lt zero_lt_one
  obtain ⟨n,hn,hn'⟩ := (he.and hp).exists
  refine ⟨scaled A (w n),scaled_strict A h hn' (hw n), (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨k,Finset.mem_univ _,?_⟩⟩
  simpa only [scaled, abs_mul, abs_of_pos (pow_pos hn' _)] using hn

private def stages (M : QStage) : ℕ → QStage
  | 0 => M
  | k+1 =>
    let A := stages M k
    let p : I := ⟨k % 5, Nat.mod_lt _ (by decide)⟩
    fun i j => A i j - A i p * A p j / A p p

def rationalStages (M : QStage) (k : I) : Stage := fun i j => stages M k.val i j

private theorem update (M : QStage) (k next : I) (hk : next.val = k.val+1) (i j : I) :
    rationalStages M next i j = rationalStages M k i j -
      rationalStages M k i k * rationalStages M k k j / rationalStages M k k k := by
  have hp : (⟨k.val % 5, Nat.mod_lt _ (by decide)⟩ : I) = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [rationalStages, hk, stages, hp, Rat.cast_sub, Rat.cast_mul, Rat.cast_div]

private theorem limits (A : I → Stage) (h : CompletePivoting A) (M : ℕ → QStage)
    (h0 : ∀ i j : I, Tendsto (fun n => ((M n i j : ℚ) : ℝ)) atTop (𝓝 (A 0 i j))) :
    ∀ k i j : I, k ≤ i → k ≤ j →
      Tendsto (fun n => rationalStages (M n) k i j) atTop (𝓝 (A k i j)) := by
  intro k
  induction k using Fin.induction with
  | zero => intro i j _ _; exact h0 i j
  | succ p ih =>
    let k : I := p.castSucc
    let next : I := p.succ
    have hn : next.val = k.val+1 := rfl
    intro i j hi hj
    have hi' : k ≤ i := p.castSucc_le_succ.trans hi
    have hj' : k ≤ j := p.castSucc_le_succ.trans hj
    have hp := (h.2.1 k).1 (by dsimp [k]; omega)
    have lim := (ih i j hi' hj').sub (((ih i k hi' le_rfl).mul
      (ih k j le_rfl hj')).div (ih k k le_rfl le_rfl) hp)
    change Tendsto (fun n => rationalStages (M n) next i j) atTop (𝓝 (A next i j))
    rw [h.2.2 k next hn i j hi hj]
    have he (n : ℕ) := update (M n) k next hn i j
    simp_rw [he]
    exact lim

theorem rational_above {r : ℝ} {A : I → Stage} (hA : CompletePivoting A) (hr : r < growth A) :
    ∃ M : QStage, Strict (rationalStages M) ∧ r < growth (rationalStages M) := by
  obtain ⟨B,⟨hB,hstrict⟩,hrB⟩ := strict_above hA hr
  obtain ⟨k,_,hk⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hrB
  have approx (x : ℝ) : ∃ w : ℕ → ℚ, Tendsto (fun n => (w n : ℝ)) atTop (𝓝 x) := by
    obtain ⟨w,_,_,hw⟩ := Real.exists_seq_rat_strictMono_tendsto x
    exact ⟨w,hw⟩
  choose w hw using approx
  let M (n : ℕ) : QStage := fun i j => if i=0 ∧ j=0 then 1 else w (B 0 i j) n
  have hm (i j : I) : Tendsto (fun n => ((M n i j : ℚ) : ℝ)) atTop (𝓝 (B 0 i j)) := by
    by_cases h : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := h; simpa [M,hB.1] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
    · simpa [M,h] using hw (B 0 i j)
  have lim := limits B hB M hm
  have sep : ∀ᶠ n in atTop, ∀ k i j : I, k ≤ i → k ≤ j → (i ≠ k ∨ j ≠ k) →
      |rationalStages (M n) k i j| < |rationalStages (M n) k k k| := by
    apply eventually_all.mpr; intro p; apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases h : p ≤ i ∧ p ≤ j ∧ (i ≠ p ∨ j ≠ p)
    · exact ((lim p i j h.1 h.2.1).abs.eventually_lt (lim p p p le_rfl le_rfl).abs
        (hstrict p i j h.1 h.2.1 h.2.2)).mono fun _ hn _ _ _ => hn
    · exact Eventually.of_forall fun _ hi hj hne => False.elim (h ⟨hi,hj,hne⟩)
  have nz : ∀ᶠ n in atTop, ∀ p : I, p.val < 4 → rationalStages (M n) p p p ≠ 0 := by
    apply eventually_all.mpr; intro p; by_cases h : p.val < 4
    · exact ((lim p p p le_rfl le_rfl).eventually_ne ((hB.2.1 p).1 h)).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hn => False.elim (h hn)
  have above := (lim k k k le_rfl le_rfl).abs.eventually_const_lt hk
  obtain ⟨n,hs,hn,ha⟩ := (sep.and (nz.and above)).exists
  refine ⟨M n,⟨⟨?_,?_,fun p next hp i j _ _ => update _ p next hp i j⟩,hs⟩,
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨k,Finset.mem_univ _,ha⟩⟩
  · norm_num [rationalStages, stages, M]
  · intro p; refine ⟨hn p,?_⟩; intro i j hi hj
    by_cases h : i ≠ p ∨ j ≠ p
    · exact (hs p i j hi hj h).le
    · push Not at h; rw [h.1,h.2]
theorem density : OMA.R_arxiv_2602_20390_R2.H2 := by
  intro A r hA hr
  obtain ⟨M,hs,hg⟩ := rational_above hA hr
  exact ⟨rationalStages M,hs.1,fun k i j => ⟨stages M k.val i j,rfl⟩,hs.2,hg⟩
end
end PivotFiveDensity

theorem OMA.solution : OMA.R_arxiv_2602_20390_R2.H2 := PivotFiveDensity.density
