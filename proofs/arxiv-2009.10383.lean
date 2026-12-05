import OMAStatements.S_arxiv_2009_10383
import Mathlib

open OMA.S_arxiv_2009_10383

namespace OMA.P_arxiv_2009_10383

lemma iter_mem {M L1 L2 : ℝ} {g : ℝ → ℕ → ℝ} (hM : 0 ≤ M) (hg : InClass M L1 L2 g)
    (y : ℕ → ℕ) : ∀ t, iter g 0 y t ∈ Set.Icc (0:ℝ) M
  | 0 => hg.1 0 ⟨le_refl _, hM⟩ (y 0)
  | t + 1 => hg.1 _ (iter_mem hM hg y t) (y (t + 1))

lemma le_supDist {M L1 L2 : ℝ} {g h : ℝ → ℕ → ℝ} (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) M) (k : ℕ) : |g x k - h x k| ≤ supDist M g h := by
  have hb : BddAbove (Set.range fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hg.1 p.1 p.1.2 p.2
    have h2 := hh.1 p.1 p.1.2 p.2
    simp only [Set.mem_Icc] at h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact le_ciSup hb (⟨x, hx⟩, k)

lemma iter_diff {M L1 L2 : ℝ} {g h : ℝ → ℕ → ℝ} (hM : 0 ≤ M) (hL1 : 0 ≤ L1) (hL : L1 < 1)
    (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h) (y : ℕ → ℕ) :
    ∀ t, |iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L1) := by
  have hD : 0 ≤ supDist M g h := le_trans (abs_nonneg _) (le_supDist hg hh 0 ⟨le_refl _, hM⟩ 0)
  have h1L : 0 < 1 - L1 := by linarith
  intro t
  induction t with
  | zero =>
    have := le_supDist hg hh 0 ⟨le_refl _, hM⟩ (y 0)
    simp only [iter]
    rw [le_div_iff₀ h1L]
    nlinarith [abs_nonneg (g 0 (y 0) - h 0 (y 0))]
  | succ t ih =>
    simp only [iter]
    have ha := iter_mem hM hg y t
    have hb := iter_mem hM hh y t
    have c1 := hg.2 _ ha _ hb (y (t+1)) (y (t+1))
    have c2 := le_supDist hg hh _ hb (y (t+1))
    simp only [sub_self, abs_zero, mul_zero, add_zero] at c1
    have tri : |g (iter g 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1))| ≤
        |g (iter g 0 y t) (y (t+1)) - g (iter h 0 y t) (y (t+1))| +
        |g (iter h 0 y t) (y (t+1)) - h (iter h 0 y t) (y (t+1))| := abs_sub_le _ _ _
    have e : supDist M g h / (1 - L1) = L1 * (supDist M g h / (1 - L1)) + supDist M g h := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left ih hL1]

end OMA.P_arxiv_2009_10383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y ynext
  have hL1' : L1 < 1 := by linarith
  have h1L : 0 < 1 - L1 := by linarith
  have key := OMA.P_arxiv_2009_10383.iter_diff hM hL1 hL1' hg hh y t
  have mg := OMA.P_arxiv_2009_10383.iter_mem hM hg y t
  have mh := OMA.P_arxiv_2009_10383.iter_mem hM hh y t
  set a := iter g 0 y t
  set b := iter h 0 y t
  have e : f m g t y ynext - f m h t y ynext = (a - b) * (2 * (ynext:ℝ) - a - b) := by
    simp only [f]; ring
  rw [e, abs_mul]
  have hy : (0:ℝ) ≤ ynext := Nat.cast_nonneg _
  simp only [Set.mem_Icc] at mg mh
  have h2 : |2 * (ynext:ℝ) - a - b| ≤ 2 * ((ynext:ℝ) + M) := by
    rw [abs_le]; constructor <;> linarith
  have : 2 * ((ynext:ℝ) + M) / (1 - L1) * supDist M g h = (supDist M g h / (1 - L1)) * (2 * ((ynext:ℝ) + M)) := by
    field_simp
  rw [this]
  exact mul_le_mul key h2 (abs_nonneg _) (le_trans (abs_nonneg _) key)
