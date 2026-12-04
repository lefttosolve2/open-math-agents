import OMAStatements.S_arxiv_2605_29186

namespace OMA.X_arxiv_2605_29186

open OMA.S_arxiv_2605_29186

noncomputable def prm : Parameters := ⟨1300 / 3, 12000, 5000, 100, 1 / 10, 3 / 10, 2⟩

noncomputable def act (t : ℝ) : ℝ := min 1 (3 * t)

noncomputable def uu : Grid 3 := fun i j =>
  if i.val = 0 then (if j.val = 0 then -20 else -10) else (if j.val = 0 then 20 else 0)

noncomputable def vv : Grid 3 := fun i j =>
  if i.val = 0 then
    (if j.val = 0 then -2391988989660 / 119537529709 else -1074243295946 / 119537529709)
  else (if j.val = 0 then 2293801322460 / 119537529709 else 29017559256 / 119537529709)

lemma pe_eq : peclet prm (1 / 3) = 5 := by
  have h : Real.sqrt ((12000 : ℝ) ^ 2 + 5000 ^ 2) = 13000 := by
    rw [show ((12000 : ℝ) ^ 2 + 5000 ^ 2) = 13000 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [peclet, prm, h]
  norm_num

lemma base_eq : baseline prm 5 = 7 / 30 := by
  norm_num [baseline, prm]

lemma pe_eq' : peclet prm 3⁻¹ = 5 := by rw [← one_div]; exact pe_eq

@[simp] lemma prm_d : prm.diffusion = 1300 / 3 := rfl
@[simp] lemma prm_bx : prm.betaX = 12000 := rfl
@[simp] lemma prm_by : prm.betaY = 5000 := rfl
@[simp] lemma prm_k : prm.kappa = 2 := rfl

lemma act_one {t : ℝ} (h : 1 / 3 ≤ t) : act t = 1 := by
  unfold act; exact min_eq_left (by linarith)

lemma act_zero : act 0 = 0 := by norm_num [act]

lemma u00 : act (score prm uu 0 0) = 1 := act_one (by norm_num [score, value, uu, prm])
lemma u01 : act (score prm uu 0 1) = 1 := act_one (by norm_num [score, value, uu, prm])
lemma u10 : act (score prm uu 1 0) = 1 := act_one (by norm_num [score, value, uu, prm])
lemma u11 : act (score prm uu 1 1) = 0 := by
  have : score prm uu 1 1 = 0 := by norm_num [score, value, uu, prm]
  rw [this, act_zero]
lemma v00 : act (score prm vv 0 0) = 1 := act_one (by norm_num [score, value, vv, prm])
lemma v01 : act (score prm vv 0 1) = 1 := act_one (by norm_num [score, value, vv, prm])
lemma v10 : act (score prm vv 1 0) = 1 := act_one (by norm_num [score, value, vv, prm])
lemma v11 : act (score prm vv 1 1) = 1 := act_one (by norm_num [score, value, vv, prm])

lemma appU : applied prm act uu = fun a b =>
    if a.val = 0 then (if b.val = 0 then -1459000 else -202400)
    else (if b.val = 0 then 2178000 else 16200) := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [applied, activation, pe_eq', base_eq, u00, u01, u10, u11] <;>
    norm_num [value, uu]

lemma appV : applied prm act vv = fun a b =>
    if a.val = 0 then (if b.val = 0 then -1459000 else -202400)
    else (if b.val = 0 then 2178000 else 16200) := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [applied, activation, pe_eq', base_eq, v00, v01, v10, v11] <;>
    norm_num [value, vv]

lemma act_mono : MonotoneOn act (Set.Ici 0) := by
  intro a _ b _ hab
  unfold act
  exact min_le_min_left 1 (by linarith)

lemma act_lip : ∃ L, LipschitzOnWith L act (Set.Ici 0) := by
  refine ⟨3, LipschitzWith.lipschitzOnWith ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  unfold act
  calc |min 1 (3 * x) - min 1 (3 * y)| ≤ max |1 - 1| |3 * x - 3 * y| := abs_min_sub_min_le_max _ _ _ _
    _ = (3 : NNReal) * |x - y| := by
        rw [sub_self, abs_zero, ← mul_sub, abs_mul]
        norm_num

lemma act_range : ∀ t ≥ (0 : ℝ), act t ∈ Set.Icc 0 1 := by
  intro t ht
  unfold act
  exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

end OMA.X_arxiv_2605_29186

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) := by
  intro h
  have key := h 3 (by norm_num) OMA.X_arxiv_2605_29186.prm
    (by norm_num [OMA.X_arxiv_2605_29186.prm]) (by norm_num [OMA.X_arxiv_2605_29186.prm])
    (by norm_num [OMA.X_arxiv_2605_29186.prm]) (by norm_num [OMA.X_arxiv_2605_29186.prm])
    (by norm_num [OMA.X_arxiv_2605_29186.prm]) OMA.X_arxiv_2605_29186.act
    OMA.X_arxiv_2605_29186.act_mono OMA.X_arxiv_2605_29186.act_lip
    (by norm_num [OMA.X_arxiv_2605_29186.act]) OMA.X_arxiv_2605_29186.act_range
    (OMA.S_arxiv_2605_29186.applied OMA.X_arxiv_2605_29186.prm OMA.X_arxiv_2605_29186.act
      OMA.X_arxiv_2605_29186.uu) OMA.X_arxiv_2605_29186.uu OMA.X_arxiv_2605_29186.vv rfl
    (by rw [OMA.X_arxiv_2605_29186.appV, OMA.X_arxiv_2605_29186.appU])
  have h00 := congrFun (congrFun key 0) 0
  norm_num [OMA.X_arxiv_2605_29186.uu, OMA.X_arxiv_2605_29186.vv] at h00
