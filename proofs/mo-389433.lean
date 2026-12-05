import OMAStatements.S_mo_389433
import Mathlib

open Set OMA.S_mo_389433

theorem OMA.solution : type_of% @OMA.S_mo_389433.main := by
  intro M _ _ C hC h x g v hv hg hloc t ht
  let D := fun s : ℝ => dist x (g s)^2
  let F := fun s : ℝ => D s - ((1-s)*D 0 + s*D 1 - C*s*(1-s)*v^2)
  change _ ≤ D t
  by_contra! hbad
  have hn : F t < 0 := by dsimp [F,D] at *; linarith
  let k := -(F t)/2
  have hk : 0 < k := by dsimp [k]; linarith
  let P := fun s : ℝ => F s + k*s*(1-s)
  have hp : P t < 0 := by
    have ht0 := ht.1
    have ht1 := ht.2
    have h1 : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg t]
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    dsimp [P]; dsimp [k] at h2 ⊢; nlinarith
  have hc : ContinuousOn P (Icc 0 1) := by
    dsimp only [P,F,D]; fun_prop
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0, by constructor <;> norm_num⟩) hc
  have hneg := lt_of_le_of_lt (hmin ht) hp
  have hs' : s ∈ Ioo (0:ℝ) 1 := by
    have h0 : P 0 = 0 := by simp [P,F]
    have h1 : P 1 = 0 := by simp [P,F]
    exact ⟨lt_of_le_of_ne hs.1 (fun e => by rw [← e,h0] at hneg; exact (lt_irrefl _ hneg)), lt_of_le_of_ne hs.2 (fun e => by rw [e,h1] at hneg; exact (lt_irrefl _ hneg))⟩
  obtain ⟨r, hr, hm⟩ := hloc s hs'
  let d := min r (min s (1-s))
  have hd : 0 < d := lt_min hr (lt_min hs'.1 (sub_pos.mpr hs'.2))
  have hdr : d ≤ r := min_le_left _ _
  have hds : d ≤ s := le_trans (min_le_right _ _) (min_le_left _ _)
  have hde : d ≤ 1-s := le_trans (min_le_right _ _) (min_le_right _ _)
  have hab : s-d ≤ s+d := by linarith
  have hm' : Minimizes g v (s-d) (s+d) := by
    intro a ha b hb
    exact hm a ⟨by linarith [ha.1], by linarith [ha.2]⟩ b ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hj := h x g v (s-d) (s+d) hv hab hm' (1/2) (by constructor <;> norm_num)
  rw [hm' _ ⟨le_rfl,hab⟩ _ ⟨hab,le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr hab),show (1-(1:ℝ)/2)*(s-d)+1/2*(s+d)=s by ring] at hj
  have hl := hmin (show s-d ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith [hs.2]⟩)
  have hu := hmin (show s+d ∈ Icc (0:ℝ) 1 from ⟨by linarith [hs.1], by linarith⟩)
  change P s ≤ P (s-d) at hl
  change P s ≤ P (s+d) at hu
  dsimp only [P,F,D] at hl hu
  nlinarith [mul_pos hk (sq_pos_of_pos hd)]
