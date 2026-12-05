import OMAStatements.S_mo_235697
import Mathlib

namespace ColorSpanningBall

/-- If an anchor lies in a feasible ball, the closest representative of every
color is within twice the radius of the anchor. Trying all anchors of one
color therefore gives a factor-two approximation in any metric space. -/
theorem near_anchor {X ι : Type*} [PseudoMetricSpace X] (S : ι → Set X)
    {o a : X} {r : ℝ} (ha : dist a o ≤ r)
    (cover : ∀ i, ∃ p ∈ S i, dist p o ≤ r) (q : ι → X)
    (nearest : ∀ i, ∀ p ∈ S i, dist (q i) a ≤ dist p a) :
    ∀ i, dist (q i) a ≤ 2 * r := by
  intro i
  obtain ⟨p,hp,hd⟩ := cover i
  calc dist (q i) a ≤ dist p a := nearest i p hp
    _ ≤ dist p o + dist o a := dist_triangle _ _ _
    _ ≤ 2 * r := by rw [dist_comm o a]; linarith

/-- For finite color classes the nearest representatives exist. The anchor
can be chosen from any specified color in the input. -/
theorem finite_anchor {X ι : Type*} [PseudoMetricSpace X] (S : ι → Finset X)
    (color : ι) (o : X) (r : ℝ) (cover : ∀ i, ∃ p ∈ S i, dist p o ≤ r) :
    ∃ a ∈ S color, ∃ q : ι → X, (∀ i, q i ∈ S i) ∧
      (∀ i, ∀ p ∈ S i, dist (q i) a ≤ dist p a) ∧ ∀ i, dist (q i) a ≤ 2*r := by
  classical
  obtain ⟨a,ha,ha'⟩ := cover color
  have nonempty (i : ι) : (S i).Nonempty := by
    obtain ⟨p,hp,-⟩ := cover i
    exact ⟨p,hp⟩
  choose q hq best using fun i => Finset.exists_min_image (S i) (fun p => dist p a) (nonempty i)
  exact ⟨a,ha,q,hq,best,near_anchor (fun i => (S i : Set X)) ha' cover q best⟩

/-- In one dimension an exact optimum can be sought among intervals whose
two endpoints are input points. The condition tests colors independently. -/
theorem endpoints {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → Set ℝ) (o r : ℝ)
    (cover : ∀ i, ∃ p ∈ S i, |p - o| ≤ r) :
    ∃ l ∈ ⋃ i, S i, ∃ h ∈ ⋃ i, S i, h - l ≤ 2 * r ∧
      ∀ i, ∃ p ∈ S i, l ≤ p ∧ p ≤ h := by
  classical
  choose p hp hd using cover
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨p a,Set.mem_iUnion.mpr ⟨a,hp a⟩,p b,Set.mem_iUnion.mpr ⟨b,hp b⟩,?_,?_⟩
  · have h₁ := (abs_le.mp (hd a)).1
    have h₂ := (abs_le.mp (hd b)).2
    linarith
  · exact fun i => ⟨p i,hp i,ha i (Finset.mem_univ i),hb i (Finset.mem_univ i)⟩

/-- A candidate interval covering the colors yields a feasible ball with
exactly half its width as radius. -/
theorem midpoint_cover {ι : Type*} (S : ι → Set ℝ) {l h : ℝ}
    (cover : ∀ i, ∃ p ∈ S i, l ≤ p ∧ p ≤ h) :
    ∀ i, ∃ p ∈ S i, |p - (l+h)/2| ≤ (h-l)/2 := by
  intro i
  obtain ⟨p,hp,hl,hr⟩ := cover i
  exact ⟨p,hp,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- For any proposed factor less than two there is an example on the line
with a single anchor 0. Red offers −1 or b and blue offers 1 or b. The greedy
choices force a radius of at least 1, while [0,b] covers the three colors. -/
theorem sharp (K : ℝ) (hK : 0 < K) (hlt : K < 2) :
    ∃ b : ℝ, 1 < b ∧ b < 2 ∧ K * (b / 2) < 1 ∧
      (∀ o r : ℝ, |(-1 : ℝ)-o| ≤ r → |1-o| ≤ r → 1 ≤ r) ∧
      |0-b/2| ≤ b/2 ∧ |1-b/2| ≤ b/2 ∧ |b-b/2| ≤ b/2 := by
  let b := 1 + min (1/2 : ℝ) ((2-K)/(2*K))
  have h₁ : 0 < min (1/2 : ℝ) ((2-K)/(2*K)) := lt_min (by norm_num) (by positivity)
  have h₂ := min_le_left (1/2 : ℝ) ((2-K)/(2*K))
  have h₃ := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right (1/2 : ℝ) ((2-K)/(2*K)))
  have hb : 1 < b := by dsimp [b]; linarith
  have hb' : b < 2 := by dsimp [b]; linarith
  refine ⟨b,hb,hb',?_,?_,?_,?_,?_⟩
  · dsimp [b]; nlinarith
  · intro o r ha hc
    have h₄ := (abs_le.mp ha).1
    have h₅ := (abs_le.mp hc).2
    linarith
  all_goals apply abs_le.mpr; constructor <;> linarith

end ColorSpanningBall

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  intro c r hl hr
  have h₁ := (abs_le.mp hl).1
  have h₂ := (abs_le.mp hr).2
  linarith
